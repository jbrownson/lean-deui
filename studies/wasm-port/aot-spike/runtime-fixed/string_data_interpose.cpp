// Exact original string_to_list_core + lean_string_data, with only nil fix.
#include <lean/lean.h>
#include <string>
#include <vector>
namespace lean {
std::string string_to_std(b_lean_obj_arg s);
void utf8_decode(std::string const & str, std::vector<unsigned> & out);
extern "C" LEAN_EXPORT lean_obj_res lean_string_data(lean_obj_arg s) {
    std::string text = string_to_std(s);
    lean_dec_ref(s);
    std::vector<unsigned> tmp;
    utf8_decode(text, tmp);
    lean_obj_res r = lean_box(0);
    unsigned i = tmp.size();
    while (i > 0) {
        --i;
        lean_obj_res new_r = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(new_r, 0, lean_box_uint32(tmp[i]));
        lean_ctor_set(new_r, 1, r);
        r = new_r;
    }
    return r;
}
}
