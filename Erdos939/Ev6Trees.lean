module
public import Erdos939.Ev6CTree0
public import Erdos939.Ev6CTree1
public import Erdos939.Ev6CTree2
public import Erdos939.Ev6OT0
public import Erdos939.Ev6OT1
public import Erdos939.Ev6OT2
public import Erdos939.Ev6OT3
public import Erdos939.Ev6OT4
public import Erdos939.Ev6OT5
public import Erdos939.Ev6OT6
public import Erdos939.Ev6OT7
public import Erdos939.Ev6OT8
public import Erdos939.Ev6OT9
public import Erdos939.Ev6OT10
public import Erdos939.Ev6OT11

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def ev6C : Nat → SearchTree
  | 0 => ev6C0
  | 1 => ev6C1
  | 2 => ev6C2
  | _ => SearchTree.empty

def ev6O (k : Nat) : SearchTree :=
  if k < 193 then
    if k < 97 then
      if k < 49 then
        if k < 25 then
          if k < 13 then
            if k < 7 then
              if k < 3 then
                ev6O1
              else
                if k < 5 then
                  ev6O3
                else
                  ev6O5
            else
              if k < 9 then
                ev6O7
              else
                if k < 11 then
                  ev6O9
                else
                  ev6O11
          else
            if k < 19 then
              if k < 15 then
                ev6O13
              else
                if k < 17 then
                  ev6O15
                else
                  ev6O17
            else
              if k < 21 then
                ev6O19
              else
                if k < 23 then
                  ev6O21
                else
                  ev6O23
        else
          if k < 37 then
            if k < 31 then
              if k < 27 then
                ev6O25
              else
                if k < 29 then
                  ev6O27
                else
                  ev6O29
            else
              if k < 33 then
                ev6O31
              else
                if k < 35 then
                  ev6O33
                else
                  ev6O35
          else
            if k < 43 then
              if k < 39 then
                ev6O37
              else
                if k < 41 then
                  ev6O39
                else
                  ev6O41
            else
              if k < 45 then
                ev6O43
              else
                if k < 47 then
                  ev6O45
                else
                  ev6O47
      else
        if k < 73 then
          if k < 61 then
            if k < 55 then
              if k < 51 then
                ev6O49
              else
                if k < 53 then
                  ev6O51
                else
                  ev6O53
            else
              if k < 57 then
                ev6O55
              else
                if k < 59 then
                  ev6O57
                else
                  ev6O59
          else
            if k < 67 then
              if k < 63 then
                ev6O61
              else
                if k < 65 then
                  ev6O63
                else
                  ev6O65
            else
              if k < 69 then
                ev6O67
              else
                if k < 71 then
                  ev6O69
                else
                  ev6O71
        else
          if k < 85 then
            if k < 79 then
              if k < 75 then
                ev6O73
              else
                if k < 77 then
                  ev6O75
                else
                  ev6O77
            else
              if k < 81 then
                ev6O79
              else
                if k < 83 then
                  ev6O81
                else
                  ev6O83
          else
            if k < 91 then
              if k < 87 then
                ev6O85
              else
                if k < 89 then
                  ev6O87
                else
                  ev6O89
            else
              if k < 93 then
                ev6O91
              else
                if k < 95 then
                  ev6O93
                else
                  ev6O95
    else
      if k < 145 then
        if k < 121 then
          if k < 109 then
            if k < 103 then
              if k < 99 then
                ev6O97
              else
                if k < 101 then
                  ev6O99
                else
                  ev6O101
            else
              if k < 105 then
                ev6O103
              else
                if k < 107 then
                  ev6O105
                else
                  ev6O107
          else
            if k < 115 then
              if k < 111 then
                ev6O109
              else
                if k < 113 then
                  ev6O111
                else
                  ev6O113
            else
              if k < 117 then
                ev6O115
              else
                if k < 119 then
                  ev6O117
                else
                  ev6O119
        else
          if k < 133 then
            if k < 127 then
              if k < 123 then
                ev6O121
              else
                if k < 125 then
                  ev6O123
                else
                  ev6O125
            else
              if k < 129 then
                ev6O127
              else
                if k < 131 then
                  ev6O129
                else
                  ev6O131
          else
            if k < 139 then
              if k < 135 then
                ev6O133
              else
                if k < 137 then
                  ev6O135
                else
                  ev6O137
            else
              if k < 141 then
                ev6O139
              else
                if k < 143 then
                  ev6O141
                else
                  ev6O143
      else
        if k < 169 then
          if k < 157 then
            if k < 151 then
              if k < 147 then
                ev6O145
              else
                if k < 149 then
                  ev6O147
                else
                  ev6O149
            else
              if k < 153 then
                ev6O151
              else
                if k < 155 then
                  ev6O153
                else
                  ev6O155
          else
            if k < 163 then
              if k < 159 then
                ev6O157
              else
                if k < 161 then
                  ev6O159
                else
                  ev6O161
            else
              if k < 165 then
                ev6O163
              else
                if k < 167 then
                  ev6O165
                else
                  ev6O167
        else
          if k < 181 then
            if k < 175 then
              if k < 171 then
                ev6O169
              else
                if k < 173 then
                  ev6O171
                else
                  ev6O173
            else
              if k < 177 then
                ev6O175
              else
                if k < 179 then
                  ev6O177
                else
                  ev6O179
          else
            if k < 187 then
              if k < 183 then
                ev6O181
              else
                if k < 185 then
                  ev6O183
                else
                  ev6O185
            else
              if k < 189 then
                ev6O187
              else
                if k < 191 then
                  ev6O189
                else
                  ev6O191
  else
    if k < 289 then
      if k < 241 then
        if k < 217 then
          if k < 205 then
            if k < 199 then
              if k < 195 then
                ev6O193
              else
                if k < 197 then
                  ev6O195
                else
                  ev6O197
            else
              if k < 201 then
                ev6O199
              else
                if k < 203 then
                  ev6O201
                else
                  ev6O203
          else
            if k < 211 then
              if k < 207 then
                ev6O205
              else
                if k < 209 then
                  ev6O207
                else
                  ev6O209
            else
              if k < 213 then
                ev6O211
              else
                if k < 215 then
                  ev6O213
                else
                  ev6O215
        else
          if k < 229 then
            if k < 223 then
              if k < 219 then
                ev6O217
              else
                if k < 221 then
                  ev6O219
                else
                  ev6O221
            else
              if k < 225 then
                ev6O223
              else
                if k < 227 then
                  ev6O225
                else
                  ev6O227
          else
            if k < 235 then
              if k < 231 then
                ev6O229
              else
                if k < 233 then
                  ev6O231
                else
                  ev6O233
            else
              if k < 237 then
                ev6O235
              else
                if k < 239 then
                  ev6O237
                else
                  ev6O239
      else
        if k < 265 then
          if k < 253 then
            if k < 247 then
              if k < 243 then
                ev6O241
              else
                if k < 245 then
                  ev6O243
                else
                  ev6O245
            else
              if k < 249 then
                ev6O247
              else
                if k < 251 then
                  ev6O249
                else
                  ev6O251
          else
            if k < 259 then
              if k < 255 then
                ev6O253
              else
                if k < 257 then
                  ev6O255
                else
                  ev6O257
            else
              if k < 261 then
                ev6O259
              else
                if k < 263 then
                  ev6O261
                else
                  ev6O263
        else
          if k < 277 then
            if k < 271 then
              if k < 267 then
                ev6O265
              else
                if k < 269 then
                  ev6O267
                else
                  ev6O269
            else
              if k < 273 then
                ev6O271
              else
                if k < 275 then
                  ev6O273
                else
                  ev6O275
          else
            if k < 283 then
              if k < 279 then
                ev6O277
              else
                if k < 281 then
                  ev6O279
                else
                  ev6O281
            else
              if k < 285 then
                ev6O283
              else
                if k < 287 then
                  ev6O285
                else
                  ev6O287
    else
      if k < 337 then
        if k < 313 then
          if k < 301 then
            if k < 295 then
              if k < 291 then
                ev6O289
              else
                if k < 293 then
                  ev6O291
                else
                  ev6O293
            else
              if k < 297 then
                ev6O295
              else
                if k < 299 then
                  ev6O297
                else
                  ev6O299
          else
            if k < 307 then
              if k < 303 then
                ev6O301
              else
                if k < 305 then
                  ev6O303
                else
                  ev6O305
            else
              if k < 309 then
                ev6O307
              else
                if k < 311 then
                  ev6O309
                else
                  ev6O311
        else
          if k < 325 then
            if k < 319 then
              if k < 315 then
                ev6O313
              else
                if k < 317 then
                  ev6O315
                else
                  ev6O317
            else
              if k < 321 then
                ev6O319
              else
                if k < 323 then
                  ev6O321
                else
                  ev6O323
          else
            if k < 331 then
              if k < 327 then
                ev6O325
              else
                if k < 329 then
                  ev6O327
                else
                  ev6O329
            else
              if k < 333 then
                ev6O331
              else
                if k < 335 then
                  ev6O333
                else
                  ev6O335
      else
        if k < 361 then
          if k < 349 then
            if k < 343 then
              if k < 339 then
                ev6O337
              else
                if k < 341 then
                  ev6O339
                else
                  ev6O341
            else
              if k < 345 then
                ev6O343
              else
                if k < 347 then
                  ev6O345
                else
                  ev6O347
          else
            if k < 355 then
              if k < 351 then
                ev6O349
              else
                if k < 353 then
                  ev6O351
                else
                  ev6O353
            else
              if k < 357 then
                ev6O355
              else
                if k < 359 then
                  ev6O357
                else
                  ev6O359
        else
          if k < 373 then
            if k < 367 then
              if k < 363 then
                ev6O361
              else
                if k < 365 then
                  ev6O363
                else
                  ev6O365
            else
              if k < 369 then
                ev6O367
              else
                if k < 371 then
                  ev6O369
                else
                  ev6O371
          else
            if k < 379 then
              if k < 375 then
                ev6O373
              else
                if k < 377 then
                  ev6O375
                else
                  ev6O377
            else
              if k < 381 then
                ev6O379
              else
                if k < 383 then
                  ev6O381
                else
                  ev6O383
end JSP000780.Finite
