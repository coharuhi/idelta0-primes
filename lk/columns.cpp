// Lossless transport for the ASCII proof. No logical rules are interpreted.
// Store the instruction bytes followed by the columns in table order.
// Each column has a decimal byte count and newline before its binary data.
#include <charconv>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;

static void require(bool ok) {
    if (!ok) throw runtime_error("invalid proof encoding");
}

struct Column {
    string data;
    size_t pos = 0;
    int64_t previous = 0;

    // Consecutive reference numbers are often close, even across sign changes.
    // Two low bits record the sign of the difference and of the literal.
    void put(int64_t value) {
        auto magnitude = value < 0 ? -value : value;
        auto delta = magnitude - previous;
        previous = magnitude;
        uint64_t n = 2 * (delta < 0 ? -2 * delta - 1 : 2 * delta) + (value < 0);
        while (n >= 128) {
            data.push_back(char((n & 127) | 128));
            n >>= 7;
        }
        data.push_back(char(n));
    }

    int64_t get() {
        uint64_t n = 0;
        for (int shift = 0; ; shift += 7) {
            require(shift <= 28 && pos < data.size());
            unsigned char b = data[pos++];
            n |= uint64_t(b & 127) << shift;
            if (b < 128) break;
        }
        int64_t step = n >> 2;
        previous += (n & 2) ? -step - 1 : step;
        require(previous >= 0 && previous <= INT32_MAX);
        return (n & 1) ? -previous : previous;
    }

    void write() const { cout << data.size() << '\n' << data; }
    void read() {
        size_t bytes;
        require(bool(cin >> bytes) && cin.get() == '\n' && bytes <= 500000000);
        data.resize(bytes);
        require(bool(cin.read(data.data(), bytes)));
    }
};

// All instructions have fixed arity except keep, stored as length and list.
struct Row {
    string op;
    vector<Column> fields;
    Row(string name, size_t width) : op(move(name)), fields(width) {}
};
static vector<Row> table = {
    {"w",2}, {"|",2}, {"and",4}, {"or",3}, {"cut",3}, {"E",2},
    {"all",4}, {"ex",4}, {"=",2}, {"c",2}, {"eq",4}, {"id",1}, {"+",2},
    {"<",2}, {"pa",4}, {"*",2}, {"refl",1}, {"S",10}, {"G",10}, {"v",1},
    {"sum",9}, {"ind",2}, {"R",2}, {"keep",2}, {"wide",9},
    {"end",1}, {"0",0}, {"1",0}
};

static void pack() {
    Column instructions;
    string line;
    while (getline(cin, line)) {
        auto split = line.find(' ');
        auto op = line.substr(0, split);
        size_t code = 0;
        while (table.at(code).op != op) ++code;
        instructions.data.push_back(char(code));
        auto &fields = table[code].fields;
        const char *p = line.data() + op.size();
        auto end = line.data() + line.size();
        size_t count = 0;
        while (p != end) {
            require(*p++ == ' ');
            int value;
            auto parsed = from_chars(p, end, value);
            require(parsed.ec == errc());
            p = parsed.ptr;
            fields.at(op == "keep" ? 1 : count).put(value);
            ++count;
        }
        if (op == "keep") fields[0].put(count);
        else require(count == fields.size());
    }
    require(cin.eof());
    instructions.write();
    for (auto &row : table) for (auto &field : row.fields) field.write();
}

static void unpack() {
    Column instructions;
    instructions.read();
    for (auto &row : table) for (auto &field : row.fields) field.read();
    require(cin.peek() == EOF);
    for (unsigned char code : instructions.data) {
        auto &row = table.at(code);
        cout << row.op;
        if (row.op == "keep") {
            auto count = row.fields[0].get();
            require(count >= 0);
            for (int64_t j = 0; j < count; ++j) cout << ' ' << row.fields[1].get();
        } else {
            for (auto &field : row.fields) cout << ' ' << field.get();
        }
        cout << '\n';
    }
    for (auto &row : table) for (auto &field : row.fields)
        require(field.pos == field.data.size());
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    try {
        if (argc == 2 && string(argv[1]) == "pack") pack();
        else if (argc == 2 && string(argv[1]) == "unpack") unpack();
        else throw runtime_error("expected pack or unpack");
        require(bool(cout.flush()));
    } catch (const exception &e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
