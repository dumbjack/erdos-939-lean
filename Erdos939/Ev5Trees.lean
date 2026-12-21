module
public import Erdos939.Ev5CTree0
public import Erdos939.Ev5CTree1
public import Erdos939.Ev5CTree2
public import Erdos939.Ev5OT0
public import Erdos939.Ev5OT1
public import Erdos939.Ev5OT2
public import Erdos939.Ev5OT3
public import Erdos939.Ev5OT4
public import Erdos939.Ev5OT5

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def ev5C : Nat → SearchTree
  | 0 => ev5C0
  | 1 => ev5C1
  | 2 => ev5C2
  | _ => SearchTree.empty

def ev5O (k : Nat) : SearchTree :=
  if k < 97 then
    if k < 49 then
      if k < 25 then
        if k < 13 then
          if k < 7 then
            if k < 3 then
              ev5O1
            else
              if k < 5 then
                ev5O3
              else
                ev5O5
          else
            if k < 9 then
              ev5O7
            else
              if k < 11 then
                ev5O9
              else
                ev5O11
        else
          if k < 19 then
            if k < 15 then
              ev5O13
            else
              if k < 17 then
                ev5O15
              else
                ev5O17
          else
            if k < 21 then
              ev5O19
            else
              if k < 23 then
                ev5O21
              else
                ev5O23
      else
        if k < 37 then
          if k < 31 then
            if k < 27 then
              ev5O25
            else
              if k < 29 then
                ev5O27
              else
                ev5O29
          else
            if k < 33 then
              ev5O31
            else
              if k < 35 then
                ev5O33
              else
                ev5O35
        else
          if k < 43 then
            if k < 39 then
              ev5O37
            else
              if k < 41 then
                ev5O39
              else
                ev5O41
          else
            if k < 45 then
              ev5O43
            else
              if k < 47 then
                ev5O45
              else
                ev5O47
    else
      if k < 73 then
        if k < 61 then
          if k < 55 then
            if k < 51 then
              ev5O49
            else
              if k < 53 then
                ev5O51
              else
                ev5O53
          else
            if k < 57 then
              ev5O55
            else
              if k < 59 then
                ev5O57
              else
                ev5O59
        else
          if k < 67 then
            if k < 63 then
              ev5O61
            else
              if k < 65 then
                ev5O63
              else
                ev5O65
          else
            if k < 69 then
              ev5O67
            else
              if k < 71 then
                ev5O69
              else
                ev5O71
      else
        if k < 85 then
          if k < 79 then
            if k < 75 then
              ev5O73
            else
              if k < 77 then
                ev5O75
              else
                ev5O77
          else
            if k < 81 then
              ev5O79
            else
              if k < 83 then
                ev5O81
              else
                ev5O83
        else
          if k < 91 then
            if k < 87 then
              ev5O85
            else
              if k < 89 then
                ev5O87
              else
                ev5O89
          else
            if k < 93 then
              ev5O91
            else
              if k < 95 then
                ev5O93
              else
                ev5O95
  else
    if k < 145 then
      if k < 121 then
        if k < 109 then
          if k < 103 then
            if k < 99 then
              ev5O97
            else
              if k < 101 then
                ev5O99
              else
                ev5O101
          else
            if k < 105 then
              ev5O103
            else
              if k < 107 then
                ev5O105
              else
                ev5O107
        else
          if k < 115 then
            if k < 111 then
              ev5O109
            else
              if k < 113 then
                ev5O111
              else
                ev5O113
          else
            if k < 117 then
              ev5O115
            else
              if k < 119 then
                ev5O117
              else
                ev5O119
      else
        if k < 133 then
          if k < 127 then
            if k < 123 then
              ev5O121
            else
              if k < 125 then
                ev5O123
              else
                ev5O125
          else
            if k < 129 then
              ev5O127
            else
              if k < 131 then
                ev5O129
              else
                ev5O131
        else
          if k < 139 then
            if k < 135 then
              ev5O133
            else
              if k < 137 then
                ev5O135
              else
                ev5O137
          else
            if k < 141 then
              ev5O139
            else
              if k < 143 then
                ev5O141
              else
                ev5O143
    else
      if k < 169 then
        if k < 157 then
          if k < 151 then
            if k < 147 then
              ev5O145
            else
              if k < 149 then
                ev5O147
              else
                ev5O149
          else
            if k < 153 then
              ev5O151
            else
              if k < 155 then
                ev5O153
              else
                ev5O155
        else
          if k < 163 then
            if k < 159 then
              ev5O157
            else
              if k < 161 then
                ev5O159
              else
                ev5O161
          else
            if k < 165 then
              ev5O163
            else
              if k < 167 then
                ev5O165
              else
                ev5O167
      else
        if k < 181 then
          if k < 175 then
            if k < 171 then
              ev5O169
            else
              if k < 173 then
                ev5O171
              else
                ev5O173
          else
            if k < 177 then
              ev5O175
            else
              if k < 179 then
                ev5O177
              else
                ev5O179
        else
          if k < 187 then
            if k < 183 then
              ev5O181
            else
              if k < 185 then
                ev5O183
              else
                ev5O185
          else
            if k < 189 then
              ev5O187
            else
              if k < 191 then
                ev5O189
              else
                ev5O191
end JSP000780.Finite
