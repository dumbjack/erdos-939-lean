module
public import Erdos939.Ev4CTree0
public import Erdos939.Ev4CTree1
public import Erdos939.Ev4CTree2
public import Erdos939.Ev4OT0
public import Erdos939.Ev4OT1
public import Erdos939.Ev4OT2
public import Erdos939.Ev4OT3
public import Erdos939.Ev4OT4
public import Erdos939.Ev4OT5

@[expose] public section
namespace JSP000780.Finite
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000000

def ev4C : Nat → SearchTree
  | 0 => ev4C0
  | 1 => ev4C1
  | 2 => ev4C2
  | _ => SearchTree.empty

def ev4O (k : Nat) : SearchTree :=
  if k < 49 then
    if k < 25 then
      if k < 13 then
        if k < 7 then
          if k < 3 then
            ev4O1
          else
            if k < 5 then
              ev4O3
            else
              ev4O5
        else
          if k < 9 then
            ev4O7
          else
            if k < 11 then
              ev4O9
            else
              ev4O11
      else
        if k < 19 then
          if k < 15 then
            ev4O13
          else
            if k < 17 then
              ev4O15
            else
              ev4O17
        else
          if k < 21 then
            ev4O19
          else
            if k < 23 then
              ev4O21
            else
              ev4O23
    else
      if k < 37 then
        if k < 31 then
          if k < 27 then
            ev4O25
          else
            if k < 29 then
              ev4O27
            else
              ev4O29
        else
          if k < 33 then
            ev4O31
          else
            if k < 35 then
              ev4O33
            else
              ev4O35
      else
        if k < 43 then
          if k < 39 then
            ev4O37
          else
            if k < 41 then
              ev4O39
            else
              ev4O41
        else
          if k < 45 then
            ev4O43
          else
            if k < 47 then
              ev4O45
            else
              ev4O47
  else
    if k < 73 then
      if k < 61 then
        if k < 55 then
          if k < 51 then
            ev4O49
          else
            if k < 53 then
              ev4O51
            else
              ev4O53
        else
          if k < 57 then
            ev4O55
          else
            if k < 59 then
              ev4O57
            else
              ev4O59
      else
        if k < 67 then
          if k < 63 then
            ev4O61
          else
            if k < 65 then
              ev4O63
            else
              ev4O65
        else
          if k < 69 then
            ev4O67
          else
            if k < 71 then
              ev4O69
            else
              ev4O71
    else
      if k < 85 then
        if k < 79 then
          if k < 75 then
            ev4O73
          else
            if k < 77 then
              ev4O75
            else
              ev4O77
        else
          if k < 81 then
            ev4O79
          else
            if k < 83 then
              ev4O81
            else
              ev4O83
      else
        if k < 91 then
          if k < 87 then
            ev4O85
          else
            if k < 89 then
              ev4O87
            else
              ev4O89
        else
          if k < 93 then
            ev4O91
          else
            if k < 95 then
              ev4O93
            else
              ev4O95
end JSP000780.Finite
