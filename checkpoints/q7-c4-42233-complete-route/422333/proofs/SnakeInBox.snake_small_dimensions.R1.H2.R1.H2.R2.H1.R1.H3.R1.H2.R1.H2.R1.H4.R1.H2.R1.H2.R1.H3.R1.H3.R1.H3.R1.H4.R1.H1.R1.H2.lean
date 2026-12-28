import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s1866955 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 119856968712216) (lf 548883) (lf 548883)) (lf 7084346957107568115856) (lf 48934106603593) (lf 16712016057)) (node (node (lf 84672462880915) (lf 16912449594) (lf 84672462880915) (lf 84672462880915)) (lf 106115557138589) (lf 8265136760400524181660) (lf 3449251)) (node (node (lf 2214846487) (lf 16644882534) (lf 2214846487) (lf 2214846487)) (lf 117111747322053) (lf 13208364209916567142438) (lf 3424597)) (node (lf 26940786663461) (lf 15906480325) (lf 130307900350637) (lf 13422862408))) (node (node (node (lf 1613957) (lf 119858042454056) (lf 1613957) (lf 1613957)) (lf 4094074917) (lf 136903762026649) (lf 140754468831420)) (node (node (lf 7822230220957683957892) (lf 123158724870216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 69823216705567) (lf 123710025195735) (lf 3260687)) (node (lf 53328528793625) (lf 98530627489893313900199942) (lf 136905372803303) (lf 3440993)) (node (lf 129204361732267) (lf 14966972619) (lf 1957999) (lf 16912523388))) (node (node (node (lf 7379454313395251101828) (lf 125356405981236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 31339772715033) (lf 120960977551514) (lf 2105473)) (node (node (lf 7969822186296669536392) (lf 138552693194836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 96718788228421268288176160) (lf 123710025212113) (lf 3244331)) (node (lf 2886000675) (lf 7969930299079227113608) (lf 9150634525732254580904) (lf 3285391)) (node (lf 11879686309) (lf 123709085573321) (lf 9372026984762097385646) (lf 15704580202))) (node (node (node (lf 927837191354318982) (lf 15704342582) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228341787) (lf 123709890978005) (lf 141304224751841)) (node (node (lf 4093911069) (lf 139652607492186) (lf 4093911069) (lf 4093911069)) (lf 1450199766641705027) (lf 1603340847951945764) (lf 3391811)) (node (lf 125906229469349) (lf 981897982156300482) (lf 68726792478821) (lf 3539325)) (node (lf 16040468655) (lf 119311307415701) (lf 9445818464107210014896) (lf 14362001425)))) (node (node (node (node (lf 1597575) (lf 128653061865496) (lf 1597575) (lf 1597575)) (lf 8855301943827363070096) (lf 48934106505241) (lf 136904835801273)) (node (node (lf 83417800140907063963435012) (lf 117660629778496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 139100905971885) (lf 53332690034775) (lf 3383707)) (node (node (lf 6375858207) (lf 16644915306) (lf 6375858207) (lf 6375858207)) (lf 7822338331541218279556) (lf 57731273498697) (lf 3408215)) (node (lf 128104984289447) (lf 5436465227) (lf 132507057823949) (lf 15033171973))) (node (node (node (lf 581639) (lf 128654135607336) (lf 581639) (lf 581639)) (lf 846777897163456660) (lf 8265118743802991411352) (lf 70927023726687)) (node (node (lf 47832447000599) (lf 131954818023496) (lf 47832447000599) (lf 47832447000599)) (lf 140200686117039) (lf 122610245099727) (lf 3522841)) (node (lf 53330676293657) (lf 1646665) (lf 136904835915945) (lf 3391845)) (node (lf 128654404575394) (lf 16040845519) (lf 62129856897103) (lf 442375))) (node (node (node (lf 1679517) (lf 16644472884) (lf 1679517) (lf 1679517)) (lf 106115288703145) (lf 68725987057755) (lf 70927023743073)) (node (node (lf 50031738724379) (lf 125358687682646) (lf 50031738724379) (lf 50031738724379)) (lf 141300197744829) (lf 141302345490649) (lf 3424567)) (node (lf 93469629776035) (lf 8560262142083443753096) (lf 1630363545496281162) (lf 3457393)) (node (lf 15906218149) (lf 132505178579145) (lf 62129856946225) (lf 2031751))) (node (node (node (lf 663569) (lf 17046683702) (lf 663569) (lf 663569)) (lf 35738222026797) (lf 121510733455565) (lf 141303956250849)) (node (node (lf 10805813403) (lf 131956428636256) (lf 10805813403) (lf 10805813403)) (lf 111063963566275) (lf 128108474179749) (lf 3424585)) (node (lf 56627600613411) (lf 6241787981) (lf 62129722662957) (lf 3441023)) (node (lf 16040452263) (lf 118761551593620) (lf 9445818463007429755056) (lf 15435874321)))) (node (node (node (node (lf 873787397950718084) (lf 139648178307096) (lf 873787397950718084) (lf 873787397950718084)) (lf 434195) (lf 136903762043093) (lf 1711438235534458972)) (node (node (lf 117108525670547) (lf 126456722931776) (lf 117108525670547) (lf 117108525670547)) (lf 1564735) (lf 53332690001951) (lf 3195149)) (node (node (lf 14966595743) (lf 138554572243056) (lf 14966595743) (lf 14966595743)) (lf 8412670172896167501956) (lf 57731273269289) (lf 3539287)) (node (lf 8560118009301034123428) (lf 5302214727) (lf 139104127590605) (lf 15436128358))) (node (node (node (lf 1630343) (lf 12080037940) (lf 1630343) (lf 1630343)) (lf 103366241058964) (lf 1558297154291458074) (lf 14093889002892771967038)) (node (node (lf 963857191810515078) (lf 117661971955796) (lf 963857191810515078) (lf 963857191810515078)) (lf 139650863194270) (lf 9371950412022486253726) (lf 3277083)) (node (lf 123708011454621) (lf 99135754527523827993837576) (lf 136904835899593) (lf 3408231)) (node (lf 3288703013) (lf 62128917192783) (lf 69826438291503) (lf 13422878792))) (node (node (node (lf 9961593105864873607174) (lf 12885426230) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 136901614280873) (lf 51133398294557) (lf 70926889525313)) (node (node (lf 120407060603027) (lf 16644751446) (lf 120407060603027) (lf 120407060603027)) (lf 7121298999747529801888) (lf 123709622460577) (lf 3309885)) (node (lf 55528894308389) (lf 12175256455500821782594) (lf 130857723322570) (lf 3187075)) (node (lf 3288719399) (lf 8855378520966094717072) (lf 111225898279995991730552880) (lf 12080783412))) (node (node (node (lf 1712273) (lf 14362001466) (lf 1712273) (lf 1712273)) (lf 68723570860061) (lf 139103053766813) (lf 9482770506747171569856)) (node (node (lf 10805813397) (lf 126459138850916) (lf 10805813397) (lf 10805813397)) (lf 55530505183301) (lf 1062977070777794724) (lf 3244363)) (node (lf 56628540137507) (lf 14027432139) (lf 68726792429613) (lf 10201636888)) (node (lf 62126769446959) (lf 1540282755513507910) (lf 2089191) (lf 16912449553)))) (node (node (node (node (lf 565253) (lf 105564391079976) (lf 565253) (lf 565253)) (lf 483363) (lf 136904298930389) (lf 141304224653533)) (node (node (lf 117110136316053) (lf 138551351017536) (lf 117110136316053) (lf 117110136316053)) (lf 69823350956079) (lf 69825364451407) (lf 3326221)) (node (node (lf 12819095703) (lf 139654889193596) (lf 12819095703) (lf 12819095703)) (lf 56630151028807) (lf 62129453998121) (lf 3490139)) (node (lf 1400875) (lf 14027448523) (lf 8855504637150434525356) (lf 16107217008))) (node (node (node (lf 79791760533807327459983364) (lf 116560312827956) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1515577) (lf 122060556427466) (lf 141304358756543)) (node (node (lf 119307817394325) (lf 126458065109076) (lf 119307817394325) (lf 119307817394325)) (lf 35738356260913) (lf 106390194929471084095537232) (lf 3227943)) (node (lf 8265006124671624773776) (lf 119311039013061) (lf 136905372803241) (lf 3539303)) (node (lf 11879686315) (lf 62128917192777) (lf 140203907735759) (lf 15033491552))) (node (node (node (lf 1695879) (lf 14630469686) (lf 1695879) (lf 1695879)) (lf 136901614182553) (lf 68725987057741) (lf 141304358969585)) (node (node (lf 1286173) (lf 126458467762266) (lf 1286173) (lf 1286173)) (lf 9445602264933327044768) (lf 9445746397716005126304) (lf 3408193)) (node (lf 99517413499043) (lf 129207314784459) (lf 130857655943338) (lf 3416479)) (node (lf 7449600047) (lf 1531274456747122708) (lf 141303419314385) (lf 1187898))) (node (node (node (lf 221203) (lf 15435874362) (lf 221203) (lf 221203)) (lf 68723570810925) (lf 139103322218701) (lf 3195139)) (node (node (lf 14832345237) (lf 138553766936676) (lf 14832345237) (lf 14832345237)) (lf 125907571876035) (lf 61029942616135) (lf 3260753)) (node (lf 1035920284480454790) (lf 14027432133) (lf 132507057873101) (lf 475141)) (node (lf 106114751783085) (lf 1540282755446259734) (lf 17249018089) (lf 105563317338136))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123155503644696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8855234388183685070992) (lf 48934106603545) (lf 16711884985)) (node (node (lf 1220629) (lf 17046683706) (lf 1220629) (lf 1220629)) (lf 139101174472885) (lf 9298154428528259072156) (lf 3482023)) (node (node (lf 4228128799) (lf 138553901154406) (lf 4228128799) (lf 4228128799)) (lf 125907840344261) (lf 1612349146650951718) (lf 3473749)) (node (lf 89462576903014139050622984) (lf 15906611405) (lf 139104127639757) (lf 14227767301))) (node (node (node (lf 73735) (lf 123156577386536) (lf 73735) (lf 73735)) (lf 4094074901) (lf 136904298930377) (lf 140754468700348)) (node (node (lf 1237015) (lf 125357748158536) (lf 1237015) (lf 1237015)) (lf 69823216672799) (lf 123710025195727) (lf 3326223)) (node (lf 53330676293663) (lf 113812943986883) (lf 132506789404873) (lf 3490145)) (node (lf 129204227498147) (lf 16040714443) (lf 62129856929895) (lf 17046741118))) (node (node (node (lf 630829) (lf 126455917625396) (lf 630829) (lf 630829)) (lf 35737953542185) (lf 122060489179290) (lf 70927023841393)) (node (node (lf 7969822190145161576584) (lf 139652204838996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 96718788228421268019740704) (lf 141302345490653) (lf 3309867)) (node (lf 319523) (lf 8560226109437932765320) (lf 9150666052579047833768) (lf 3375473)) (node (lf 12685025453) (lf 132505178595529) (lf 9372022478413690945710) (lf 16107044871))) (node (node (node (lf 139273) (lf 16107044918) (lf 139273) (lf 139273)) (lf 11584834534455803985946) (lf 123709890977997) (lf 141304224751809)) (node (node (lf 6241394717) (lf 125359358771296) (lf 6241394717) (lf 6241394717)) (lf 13356277955) (lf 1603338648727093284) (lf 3342663)) (node (lf 125906229502117) (lf 1053955576194228418) (lf 68726792478765) (lf 3359103)) (node (lf 12819226795) (lf 121510330671253) (lf 8892402629997261095088) (lf 14362484822)))) (node (node (node (node (lf 1335443) (lf 131951596797976) (lf 1335443) (lf 1335443)) (lf 450613) (lf 53332287332425) (lf 1153058409375531192)) (node (node (lf 99516071190675) (lf 119859653066816) (lf 99516071190675) (lf 99516071190675)) (lf 139100905971869) (lf 69825498701915) (lf 3211529)) (node (node (lf 10805829787) (lf 138554169589866) (lf 10805829787) (lf 10805829787)) (lf 8412634141899923931268) (lf 57731273498665) (lf 3424599)) (node (lf 128105521160359) (lf 5436465223) (lf 132507057823917) (lf 15033475168))) (node (node (node (lf 1122439) (lf 131952670539816) (lf 1122439) (lf 1122439)) (lf 103366442524836) (lf 1794139) (lf 1720445434923434078)) (node (node (lf 47832446984211) (lf 16644636744) (lf 47832446984211) (lf 47832446984211)) (lf 140200686117023) (lf 122610245099679) (lf 3162395)) (node (lf 87045020344130017658339344) (lf 44535120453701) (lf 136905372803301) (lf 3424613)) (node (lf 128654538793122) (lf 8781650092566125297862) (lf 62129856897071) (lf 1105974))) (node (node (node (lf 1679533) (lf 138550545711156) (lf 1679533) (lf 1679533)) (lf 106115288703129) (lf 53332555816989) (lf 70927023743041)) (node (node (lf 50031738707987) (lf 126458199326806) (lf 50031738707987) (lf 50031738707987)) (lf 106115691389105) (lf 123710025179297) (lf 3522871)) (node (lf 1351717) (lf 1663051) (lf 1630363545496281130) (lf 3482023)) (node (lf 15906349229) (lf 132506252353741) (lf 111225898279995991999184976) (lf 16912539772))) (node (node (node (lf 1187977) (lf 12885426234) (lf 1187977) (lf 1187977)) (lf 68723839311931) (lf 139103053766869) (lf 141303956250817)) (node (node (lf 10537361557) (lf 16644833376) (lf 10537361557) (lf 10537361557)) (lf 1613893) (lf 130307497435301) (lf 3490121)) (node (lf 30239724216359) (lf 7315529805) (lf 68727060930637) (lf 3473791)) (node (lf 16040583343) (lf 120960574849172) (lf 2089209) (lf 15704342545)))) (node (node (node (node (lf 73733) (lf 98967321215016) (lf 73733) (lf 73733)) (lf 483383) (lf 119311441764505) (lf 1711438235534458940)) (node (node (lf 117110136283283) (lf 128655746220096) (lf 117110136283283) (lf 117110136283283)) (lf 35738356244535) (lf 69825498701903) (lf 3244301)) (node (node (lf 10671579287) (lf 139654083887216) (lf 10671579287) (lf 10671579287)) (lf 1630279) (lf 62129454227529) (lf 3359067)) (node (lf 8560118005452542083208) (lf 6375989323) (lf 139104127590573) (lf 15704342533))) (node (node (node (lf 1122313) (lf 12080070708) (lf 1122313) (lf 1122313)) (lf 31339772698647) (lf 1558296054712582170) (lf 14093889002892771967038)) (node (node (lf 1253401) (lf 119860995244116) (lf 1253401) (lf 1253401)) (lf 1144019871287591070) (lf 1843297) (lf 3277089)) (node (lf 123708011454617) (lf 99135754527527676485877768) (lf 136904835899561) (lf 3424615)) (node (lf 4094042157) (lf 53331750395977) (lf 132507192090855) (lf 14227767303))) (node (node (node (lf 1302673) (lf 13422362678) (lf 1302673) (lf 1302673)) (lf 136901614280857) (lf 53332555767885) (lf 70926889394241)) (node (node (lf 120407194820755) (lf 138552827412566) (lf 120407194820755) (lf 120407194820755)) (lf 9445602264933595545776) (lf 9445746397716005191888) (lf 3277119)) (node (lf 55528894341157) (lf 12175328513094859710530) (lf 130857723322538) (lf 3219847)) (node (lf 4228259887) (lf 8855446076609906966672) (lf 111225898279994892218925104) (lf 442385))) (node (node (node (lf 1812111379) (lf 14630469690) (lf 1812111379) (lf 1812111379)) (lf 68723839311925) (lf 123709890928845) (lf 9482770506746634698944)) (node (node (lf 12684894365) (lf 128658162139236) (lf 12684894365) (lf 12684894365)) (lf 55531042054213) (lf 127558718357668) (lf 3342667)) (node (lf 56628540203047) (lf 13758980293) (lf 110016382146554406048989228) (lf 12080685108)) (node (lf 62126769446957) (lf 1540282755513507862) (lf 2089175) (lf 92369177608216)))) (node (node (node (node (lf 1122437) (lf 109962437656616) (lf 1122437) (lf 1122437)) (lf 483347) (lf 123709622493337) (lf 141304224653501)) (node (node (lf 117110136348821) (lf 139650862661696) (lf 117110136348821) (lf 117110136348821)) (lf 69823350956063) (lf 69825364451359) (lf 3162383)) (node (lf 14966579351) (lf 56630687899719) (lf 132506789404901) (lf 3318163)) (node (lf 58827831877675) (lf 14966989007) (lf 9298240007368015970476) (lf 2031621))) (node (node (node (lf 110512261243017) (lf 117659824472116) (lf 110512261243017) (lf 110512261243017)) (lf 31339772813353) (lf 999920078253801626) (lf 17114718399)) (node (node (lf 119309428007061) (lf 128657088397396) (lf 119309428007061) (lf 119309428007061)) (lf 35738356162593) (lf 106390194929471084095537184) (lf 3375401)) (node (lf 8265006124671624741008) (lf 128107132035269) (lf 132506789159081) (lf 3391851)) (node (lf 11611234469) (lf 101553310987325458780586000) (lf 140203773485263) (lf 15301927012))) (node (node (node (lf 1433759) (lf 15033172022) (lf 1433759) (lf 1433759)) (lf 864792845361676440) (lf 68725987057693) (lf 141304358904001)) (node (node (lf 1946378261) (lf 128657491050586) (lf 1946378261) (lf 1946378261)) (lf 9445602263833815416992) (lf 9445746397715736690848) (lf 3440961)) (node (lf 125906229436579) (lf 120410416439491) (lf 1941613) (lf 3441021)) (node (lf 11879702699) (lf 1531272257522401300) (lf 132506789224625) (lf 12885426193))) (node (node (node (lf 10134659219) (lf 15704342586) (lf 10134659219) (lf 10134659219)) (lf 68723570810909) (lf 139103322218653) (lf 3219847)) (node (node (lf 14832607389) (lf 139653278580836) (lf 14832607389) (lf 14832607389)) (lf 117111747289283) (lf 1612349146718330950) (lf 3342673)) (node (lf 1035923583082487942) (lf 14832771277) (lf 132507057873069) (lf 1089594)) (node (lf 132504104607919) (lf 999917878962077846) (lf 17249018073) (lf 109961363914776))))) (node (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 8855301943827497320592) (lf 53332287348809) (lf 141303956185305)) (node (node (lf 46731190542357) (lf 109964048269376) (lf 46731190542357) (lf 46731190542357)) (lf 139101174472877) (lf 9298167940976408625308) (lf 3514795)) (node (node (lf 4228112411) (lf 139653412798566) (lf 4228112411) (lf 4228112411)) (lf 125908377215173) (lf 1908841) (lf 3490133)) (node (lf 89464347826474012186542088) (lf 8707854109071898132676) (lf 139104127639725) (lf 14362001413))) (node (node (node (lf 188423) (lf 125355600674856) (lf 188423) (lf 188423)) (lf 101716973625493) (lf 136904298930329) (lf 139104060407996)) (node (node (lf 47830433718291) (lf 126457259802696) (lf 47830433718291) (lf 47830433718291)) (lf 96111964126363120197550110) (lf 140202833862875) (lf 3277077)) (node (lf 53328528777241) (lf 8486466157489772093574) (lf 132506789404841) (lf 3514795)) (node (lf 95669055742114) (lf 14966972615) (lf 69826572574827) (lf 10201653272))) (node (node (node (lf 9887797121271134814212) (lf 128654940913716) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 35737953542169) (lf 1810525) (lf 70927023841377)) (node (node (lf 7969822190145161560200) (lf 119861129461846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115691421881) (lf 123710025212065) (lf 3211569)) (node (lf 11208532131) (lf 8560262138234951729288) (lf 1925227) (lf 3408241)) (node (lf 15906250925) (lf 132506252353743) (lf 1974385) (lf 16107233392))) (node (node (node (lf 270353) (lf 2031670) (lf 270353) (lf 270353)) (lf 1548349) (lf 139103322218715) (lf 141304224686305)) (node (node (lf 4093878293) (lf 126458870415456) (lf 4093878293) (lf 4093878293)) (lf 13624713411) (lf 130307766132933) (lf 3375433)) (node (lf 8412490009117514285188) (lf 7315497035) (lf 68727060930661) (lf 3383707)) (node (lf 16040452267) (lf 120960776315076) (lf 9445818464107209818288) (lf 15033171985)))) (node (node (node (node (lf 1597587) (lf 16644243480) (lf 1597587) (lf 1597587)) (lf 483381) (lf 53332287332377) (lf 2072701)) (node (node (lf 117108257235091) (lf 123158187999296) (lf 117108257235091) (lf 117108257235091)) (lf 864795044384964764) (lf 53332690001999) (lf 3227913)) (node (node (lf 10805829783) (lf 139653681234026) (lf 10805829783) (lf 10805829783)) (lf 8412670170696942895236) (lf 62129454243913) (lf 3473751)) (node (lf 97318121808009) (lf 6376005711) (lf 139104396091597) (lf 15301640197))) (node (node (node (lf 1237127) (lf 138549740404776) (lf 1237127) (lf 1237127)) (lf 103366442524820) (lf 52233044189259) (lf 1720445434923434046)) (node (node (lf 47832447049751) (lf 138551887888456) (lf 47832447049751) (lf 47832447049751)) (lf 105565935485086) (lf 140202699612367) (lf 3195163)) (node (lf 123705863954589) (lf 48933166948361) (lf 132506789388489) (lf 3457381)) (node (lf 1417261) (lf 1712209) (lf 69826438324327) (lf 475143))) (node (node (node (lf 918828892453732484) (lf 139650057355316) (lf 918828892453732484) (lf 918828892453732484)) (lf 136902151184565) (lf 51133398294605) (lf 70927023611969)) (node (node (lf 10404224882845128286226) (lf 128657222615126) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 141300197744825) (lf 123710025113761) (lf 3359035)) (node (lf 55528894275619) (lf 58829979623499) (lf 1630363545428901930) (lf 3252619)) (node (lf 8707709976289488486564) (lf 132506252353737) (lf 111225898279995991999184944) (lf 17046757502))) (node (node (node (lf 1319057) (lf 13422362682) (lf 1319057) (lf 1319057)) (lf 68723570860085) (lf 121510733455517) (lf 141303956119745)) (node (node (lf 12684861595) (lf 138553498501216) (lf 12684861595) (lf 12684861595)) (lf 55531042021443) (lf 129757943210180) (lf 3539273)) (node (lf 56628003282983) (lf 6241755205) (lf 68727060930605) (lf 3506559)) (node (lf 8781505959783715651750) (lf 52232775721031) (lf 2040039) (lf 16107044881)))) (node (node (node (node (lf 172037) (lf 11274731560) (lf 172037) (lf 172037)) (lf 450595) (lf 136904298930391) (lf 1711438235534327868)) (node (node (lf 99516339658901) (lf 131954281152576) (lf 99516339658901) (lf 99516339658901)) (lf 69823350956091) (lf 69825498701855) (lf 3260685)) (node (node (lf 12819095707) (lf 16913465468) (lf 12819095707) (lf 12819095707)) (lf 47833655337027) (lf 62129454227497) (lf 3391835)) (node (lf 8560118009301034123400) (lf 7449731147) (lf 9298240007368016167116) (lf 15704563818))) (node (node (node (lf 40134926082057) (lf 105565196386356) (lf 40134926082057) (lf 40134926082057)) (lf 4228309031) (lf 122610379350219) (lf 1720444884026638398)) (node (node (lf 18143619768341) (lf 123159530176596) (lf 18143619768341) (lf 18143619768341)) (lf 139650795946142) (lf 53332690051153) (lf 3227941)) (node (lf 7084274890716363292816) (lf 99135754527527676485861384) (lf 128108474212521) (lf 3457383)) (node (lf 4094009381) (lf 62127843418185) (lf 132507192090831) (lf 14362001415))) (node (node (node (lf 1302663) (lf 14227767350) (lf 1302663) (lf 1302663)) (lf 136902151184553) (lf 68725987057749) (lf 70926084087873)) (node (node (lf 86871888846994) (lf 139652339056726) (lf 86871888846994) (lf 86871888846994)) (lf 9445602264933595545760) (lf 8302034753247350751392) (lf 3350935)) (node (lf 88253503491431971867082756) (lf 12175328519692063703115) (lf 1071986469458493610) (lf 3375485)) (node (lf 3154468903) (lf 1744981) (lf 132507192074417) (lf 1187894))) (node (node (node (lf 172051) (lf 15033172026) (lf 172051) (lf 172051)) (lf 68723839311917) (lf 139103322218709) (lf 3162371)) (node (node (lf 14832378013) (lf 131956697071716) (lf 14832378013) (lf 14832378013)) (lf 55531042086981) (lf 129757741613220) (lf 3178833)) (node (lf 88858040197222780681601030) (lf 14832738507) (lf 132507057873125) (lf 442373)) (node (lf 62126769446953) (lf 1540279456911376406) (lf 1892567) (lf 10200989720)))) (node (node (node (node (lf 1220741) (lf 116559507521576) (lf 1220741) (lf 1220741)) (lf 1482805) (lf 136903762026697) (lf 141304224522429)) (node (node (lf 7822122132367603810436) (lf 116561655005256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 69823216705591) (lf 69825364418639) (lf 3211535)) (node (lf 14966841503) (lf 56630687883331) (lf 136904835916005) (lf 3375457)) (node (lf 58827831861283) (lf 16040730831) (lf 9298226494919463764140) (lf 2031749))) (node (node (node (lf 6198790635083801870468) (lf 119858847760436) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737953558569) (lf 122060556427418) (lf 17114587327)) (node (node (lf 6789122479188201341064) (lf 131955623329876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 96718788228421268288241712) (lf 106390194929471083827036192) (lf 3457321)) (node (lf 8265006124671490523280) (lf 128107668906181) (lf 136904835670185) (lf 3457387)) (node (lf 12684992683) (lf 101553901283135817486237712) (lf 9372026984762366017742) (lf 15436144742))) (node (node (node (lf 1695903) (lf 15301640246) (lf 1695903) (lf 1695903)) (lf 4228358203) (lf 68725718556749) (lf 141304358772929)) (node (node (lf 4093878299) (lf 131956025983066) (lf 4093878299) (lf 4093878299)) (lf 4765294659) (lf 9445746396616225063072) (lf 3522881)) (node (lf 99517413531813) (lf 129207314800843) (lf 62129722712165) (lf 3473789)) (node (lf 11879702695) (lf 12544200349672429617172) (lf 141303419117745) (lf 13422362641))) (node (node (node (lf 10403094675) (lf 16107044922) (lf 10403094675) (lf 10403094675)) (lf 95507501207548606221221916) (lf 139103053717709) (lf 3227907)) (node (node (lf 1302559) (lf 128658296356966) (lf 1302559) (lf 1302559)) (lf 125907840311491) (lf 1612349146718330918) (lf 3375445)) (node (lf 1035923583015338118) (lf 15906513101) (lf 139104127639781) (lf 12885426181)) (node (lf 132504104607917) (lf 1777753) (lf 17249018041) (lf 116558433779736))))) (node (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 8855301943827497287824) (lf 53332287348761) (lf 141303956185273)) (node (node (lf 46732801155093) (lf 116561118134336) (lf 46732801155093) (lf 46732801155093)) (lf 139101174472861) (lf 1826911) (lf 3547567)) (node (node (lf 4228112407) (lf 131957099724906) (lf 4228112407) (lf 4228112407)) (lf 125908377247941) (lf 62129454243941) (lf 3359063)) (node (lf 89464347826477860678582280) (lf 1695823) (lf 139104396091621) (lf 14362386518))) (node (node (node (lf 319495) (lf 126455112319016) (lf 319495) (lf 319495)) (lf 103915996881045) (lf 136903761928345) (lf 2089087)) (node (node (lf 47830836387863) (lf 128656283091016) (lf 47830836387863) (lf 47830836387863)) (lf 96114251527134608856825886) (lf 123710025195679) (lf 3375385)) (node (lf 53330676293661) (lf 8486466157489704943750) (lf 136904835915977) (lf 3375461)) (node (lf 128654538801323) (lf 16040714439) (lf 69826572574823) (lf 12080701492))) (node (node (node (lf 1417373) (lf 131953475846196) (lf 1417373) (lf 1417373)) (lf 35737953443865) (lf 53332555817045) (lf 70927023841345)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 106115691421857) (lf 123710025179345) (lf 3309873)) (node (lf 11476967587) (lf 8560262142083443769480) (lf 61030211084363) (lf 3441009)) (node (lf 12684992677) (lf 123709085556937) (lf 70926084202605) (lf 2031623))) (node (node (node (lf 401425) (lf 16912449590) (lf 401425) (lf 401425)) (lf 35738222026805) (lf 123709890977949) (lf 141304224555201)) (node (node (lf 6241624093) (lf 128657893703776) (lf 6241624093) (lf 6241624093)) (lf 13624729795) (lf 130307766132901) (lf 3408201)) (node (lf 1368103) (lf 5436448837) (lf 62129722662989) (lf 3408255)) (node (lf 12819226791) (lf 120960776315028) (lf 9445818464106941382832) (lf 15033573472)))) (node (node (node (node (lf 1597603) (lf 138548666662936) (lf 1597603) (lf 1597603)) (lf 434211) (lf 48933972287513) (lf 70926889492573)) (node (node (lf 99516339626131) (lf 125357211287616) (lf 99516339626131) (lf 99516339626131)) (lf 1135012671898615964) (lf 69825498701911) (lf 3178765)) (node (node (lf 12819112095) (lf 16644964464) (lf 12819112095) (lf 12819112095)) (lf 8412670172895966150788) (lf 62129454243881) (lf 3490135)) (node (lf 101716705222793) (lf 7449747535) (lf 139104396091565) (lf 15301910628))) (node (node (node (lf 1368199) (lf 139649252048936) (lf 1368199) (lf 1368199)) (lf 101167217803412) (lf 1558297154291458122) (lf 1720445434923302974)) (node (node (lf 963857191877664902) (lf 139651399532616) (lf 963857191877664902) (lf 963857191877664902)) (lf 139650863194286) (lf 9371954918370892693662) (lf 3244315)) (node (lf 123705863938201) (lf 99135754527527676485877828) (lf 132506789388457) (lf 3359079)) (node (lf 3288703019) (lf 53331750412361) (lf 69826438291535) (lf 1105978))) (node (node (node (lf 647199) (lf 475190) (lf 647199) (lf 647199)) (lf 101716973658265) (lf 68725718605909) (lf 70926889525345)) (node (node (lf 120407194837147) (lf 131955757547606) (lf 120407194837147) (lf 120407194837147)) (lf 141300197744817) (lf 141302345490593) (lf 3277117)) (node (lf 55528357437477) (lf 58829979607107) (lf 131407411765419) (lf 3449251)) (node (lf 3288719403) (lf 8265082710607389065360) (lf 111225898279995991998988336) (lf 10201735192))) (node (node (node (lf 1450129) (lf 14227767354) (lf 1450129) (lf 1450129)) (lf 68723570860077) (lf 139103053766861) (lf 141303419248833)) (node (node (lf 14832345243) (lf 139653010145376) (lf 14832345243) (lf 14832345243)) (lf 46734412161093) (lf 129757943210148) (lf 3162443)) (node (lf 56628540153895) (lf 7315497029) (lf 68726792429645) (lf 3539327)) (node (lf 1450033) (lf 48934106488855) (lf 2040023) (lf 2031633)))) (node (node (node (node (lf 303109) (lf 11274764328) (lf 303109) (lf 303109)) (lf 450579) (lf 123709622493385) (lf 14020102025498287898684)) (node (node (lf 117108525703317) (lf 16644571200) (lf 117108525703317) (lf 117108525703317)) (lf 69823350956087) (lf 69825364451415) (lf 3293453)) (node (node (lf 14966579355) (lf 17047683198) (lf 14966579355) (lf 14966579355)) (lf 56629748359235) (lf 57731139051561) (lf 3440987)) (node (lf 8560118009301034107016) (lf 6375989319) (lf 9298240007368016167084) (lf 16107044869))) (node (node (node (lf 79790579942186610048679940) (lf 109963242962996) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11437260579666835849238) (lf 121510733373595) (lf 17249067199)) (node (node (lf 84628054252200188107210760) (lf 125358553464916) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1581121) (lf 53332555735073) (lf 3309861)) (node (lf 8264866511433774596240) (lf 128106595147973) (lf 136905372803273) (lf 3506535)) (node (lf 7315365933) (lf 62128917192781) (lf 132507192090799) (lf 14362402902))) (node (node (node (lf 1433735) (lf 14362001462) (lf 1433735) (lf 1433735)) (lf 136902151184537) (lf 53332555767837) (lf 141304359002305)) (node (node (lf 119857371906203) (lf 123159932829786) (lf 119857371906203) (lf 119857371906203)) (lf 9445602264933595480224) (lf 9445746397716005191840) (lf 3375425)) (node (lf 99517145063587) (lf 120410416455883) (lf 129758144315562) (lf 3391869)) (node (lf 4228243495) (lf 1531274456747122756) (lf 132507057856689) (lf 475153))) (node (node (node (lf 188435) (lf 15301640250) (lf 188435) (lf 188435)) (lf 68723839311901) (lf 123709890928797) (lf 3187075)) (node (node (lf 12684861589) (lf 16644866148) (lf 12684861589) (lf 12684861589)) (lf 117111478853827) (lf 1892455) (lf 3211601)) (node (lf 96218610196643) (lf 15906480331) (lf 139104396091627) (lf 1089590)) (node (lf 91880723694654925561987088) (lf 12617996333166656798742) (lf 139654621610198) (lf 10201022488)))) (node (node (node (node (lf 1351813) (lf 117659019165736) (lf 1351813) (lf 1351813)) (lf 3825639461) (lf 119311307448473) (lf 140754468831452)) (node (node (lf 7822230218758660702340) (lf 117661166649416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 69823216705583) (lf 69825364418591) (lf 3244303)) (node (lf 1318945) (lf 56630687948871) (lf 128108608659657) (lf 3408225)) (node (lf 10994520702001000833058) (lf 13893198023) (lf 9298240007367613317292) (lf 16912449541))) (node (node (node (lf 7379382255801213173892) (lf 123157382692916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737953558553) (lf 999920078253801626) (lf 140203773386943)) (node (node (lf 7969714099905612644488) (lf 16644735060) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 96718788228421268288241696) (lf 106390194929469984315408416) (lf 3522857)) (node (lf 2617548835) (lf 8560262142083443769540) (lf 8855486620552901755048) (lf 3342701)) (node (lf 15906218155) (lf 101553901350691461298487312) (lf 9372026984762366017710) (lf 15704342535))) (node (node (node (lf 1695919) (lf 15435874358) (lf 1695919) (lf 1695919)) (lf 34638710399019) (lf 68725718556701) (lf 141304224751857)) (node (node (lf 2214830101) (lf 138553095848026) (lf 2214830101) (lf 2214830101)) (lf 5033730115) (lf 1603340847951945796) (lf 3547567)) (node (lf 125905692598437) (lf 129207314768067) (lf 68727060930667) (lf 3506557)) (node (lf 12819243183) (lf 121510599237829) (lf 9445818464107210014928) (lf 14227767313))) (node (node (node (lf 10403111059) (lf 2031674) (lf 10403111059) (lf 10403111059)) (lf 106115557138605) (lf 139103053717661) (lf 3350935)) (node (node (lf 2214846491) (lf 131956831289446) (lf 2214846491) (lf 2214846491)) (lf 125908377182403) (lf 1612345848116068390) (lf 3391829)) (node (lf 1384489) (lf 14832738501) (lf 130307900350669) (lf 13422362629)) (node (lf 132504104607913) (lf 53332287348821) (lf 16712016089) (lf 117657945423896))))))
set_option maxRecDepth 524288 in
private def p1866955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ba34bc0450e361a5a546c55f0c252a2e22488b2951317841be85e6950f044416c46798cf2000a542c53d1507109c3054a81875a0c4c1a34a7f8ec6173253ec03b084e030a53dc16703211b4e4af89e28b53267c309417182e213f2153c5a90b56014436982a694f316b43154a058626281253bc10b01d204da502c3ad06811cbe502872e94eb19bc1e685e694e7173430989878eae1d122cbc30309d9162e2c589868b2b1654025859694e3169c27e4a6f8a2a277a536c9290c5a29ae14a885094d30124023859892db11ac31182b1887a10e40e580ed12920132157c2b100b60aba383c23f0252278c15f896d0e0d299e3ad872108b6185407084ba94cb0a8c24f862e94c702a420483f48e9f1cd431647338e661d3c3b4862c94c311fc23e804c891b11e423d804c8717123425e838b07e1297e1dc85a30a1a157c2e54a5d87fe0f5a52dc22f045603dc04e4a5990f609ac449495192a200842794a5786fa0f3a52ac52b14a72174109887694a320cc527c213106129364378a4b84262152524c86d148f084c429497192e229163bd82130eed25ce01789729487102c4ee4a418416213a3a8c0ed08811a6e3a8869a86c70b941b14a3f89f6263c26f4a3d803a00841f54a3b87ae1c0c2714a39944e0fc251bc50705e60cbc4b183d6946b052c1154a33816a0f62518c5610c2128be0fa85d29247137c395c9230e5528b63088a2b92fe0f5a380c74f0e0128a63a7872a8e6b1cd43b546898aca1a244be46e98e9e1ba2365c6df0d95289e4a2870c944b141c4be89eb0c5d288e4f5862a944309cc30a4a1f8ed617443a4c74b0e9128761dc832e94370a543164a198b4e0c6c4cb862a8d3f1a7c0284a17863628561f8870d0e6b1d2c39a84fa92eb25d425d47238e4a1c8a509c55f0c21284609489e3141612ea507c2650c29283613686149417264c38e46898e5e1a243aa86109413256c3aa46818d021ccc27e4a078b961d8e3b18a058eca1d0a501c5c10aa1280604c80c493ff267c30a49fd8c2227ee4cf862a93f3168c27d49f782a213824fac1810b9927ce09484ba93e305bc27e49ef88160ee425c49ed8ed21b263a786c88c6318c427e89eb8ed227a63a7873293cf0c6c179893f87e224fc1eb49e588020c6c4cac99507b1278e05483f293c31bf405486890e0e0fca4efc1f50b99277617983d693b71694315499d8c9a26724b3c4650c451b7614a89668d0f1a1c36e49d98636275e2d684fa93ab16944e9c48f0c552486490872a93a30ee42e549cf8b5a13f249ec2f109bd1d4e2b086128cf31d4c33c467b8cf60bb449e4935926a01421b2c54d0a960d941a847d98faa084c3ec468f810e0f6a342c68f008919de04383d88ceb19dc33a434f86360fc21a6c75f0d0a0f620cec2f309be1c0c1eb40cb83360674218842f0192032c1a7834d125d273632582950c611bbe3a886ee93970b941b9830e9393188c310847f12e1271e30a87550d121d8c4944705850e1c124e2c37d06f213b24e0c9c1138711e42c8861e938325ac30f862108f61c122cec383009a11ec2ce49bf86fe0c224dec8e3082a23224ddc37f061d1f8e32085ef0f0e1f8c46a88c50c92191446789bb11a526e64da85910b2626e24ddc9b50b1e16344dcc939009a26de1438622936b187c3108285127126ce105820d109d145e4d888a50a2e209a4d8c5090a16206a49cc471127126be2f481e10bbd26b62ad84ec93570a744bc49a9838e01324d3c2970c59269639385a70d121d8c31a49a38d121c1c1f849a18c22267e4b087548b9f156c2e7499d891e266e14b862e9333123c4bc899792be0fc2385c74f0e15265649f83f093271d943834991838e08ba4c7c95b0e4d0a9602882a50da71a843a086d2931b058429784ee871f0c6c27d438d871a0e3a351c3e304610f7600c801507b919fe028867f0d45262e2d7862a93131a243b1862e930f162402649858506188a35fc6870d7d260e4b087268e5b1cb44ab49818032005c27149718b1a25c24bfc9210e0125f62d384fa92f70c6c27f4979891e18ba4bbc62b12eb258438e497383ce018249dc93b0ec50e3e1c7862a8e531d6439449718b1e01324b7c30107c925b63b286d68d571d4435546ad8ea61ab235ec26b0c291a0e34186bc92d7164c02643dd88aa0f723abc7590ead25a63ba82130ef1259e245862e92cb118421e469d8d3a16c40284705850a0132342c6850e091cb61ed87038e5a1d2c38149638dce1bfe3ac86fe92c31d943b146b98e9a1ae2366c6890d99195e32b861e8dd71a14375495f8e161d3c3b4495d888a10ba4adc7650e5d25661bf804c92af0bcc271495584fe01324a4c3751291073e0e7819e92a713cc27783810b1601324a8c4f309de0e04184494f8aba152a4a6c5610a91252e13986470c2525261bb861e928f02b40558172928b1d2c39a417382e205cc493c9270005250e04183d892831a0c396493f92761c1a49ec679000524ee34486fc927311bc02649378aa615640e58377009924d634e8691808a19ec34849338b4613f233ac675000524c61af8556925f000c02286750ea21a3a2c1c5850b060132496c35d125712b421c4929853a18b2493c0510cf21d4c34e49258d3a0142491c61112431a043ad491f85ca154248ec09907d1246e45f88d107fe23aa029c01d00fa03ac06a80530099) (ReplayFast.packedGroup 6 0x2bf6014802507e92bee02286fa86d7157426f4247848e0daa22dc45b04e2185257cc26f0ada184a519c70b0e0228cc1f949f5864e15944fa84e095bb1da43b687010e161c8c1ec8add07e5287e50f862c95ef091c09482c295eb0b94579c37306151f4614a87d095e30c6c197468d8d1a0f4a133c267065d0c5618a83f095df11ac1f34aed89de13d429883088e6b16bc18c87351315099e4c986e48487099c1214aeb852a18ba574c41d15b52b9657284388d6715d427640c988960322095c4bb0972040409583b70d65091614a826704890326064843095cf00d41984ae5822e1102571c4bd06d212ea570c57d0c49124e4a28500829f15c40a7436b852a2b7a14fc62f053e0a8430a86110972124c137836b12692b7e13587d182520afa36ac7d1000a002400386d495bb02d425d4a8b88aa2a2a22cc99f0c5d040e0838103016d0ece22c83b295b70c141f24ad985fe0f92566c1030975265e24e89971315124e2498acc95af211c2d3884295ab188c310859312712b4e24783f295a30bac27949b7936e160c4da4acf91360a4c4344acd871a12e2565c5a711212b2612b87f4936f11c44db4ac78346154a51ec567076e172a158c6230562187a4b6c5830c411d4623586230c3e072c51e896d0ea215f42c8804d01da03dc22083eb07420d8a3a8c46b0c46187c0e58a3d12da1d4407b804d1292110403e87b88ea3072c2358a3d07ce0fac20e8381061601341728750958b103433b4ac3842621921d9c3b3097127164e28200958324a442d4abf82de273a55ec21310d12aee109885a9573241c1dc88a6956f1bbc34249778b4e25dc4f74ab5956a22d420088a0956b0ffc202889c9567257c3154ab18426219a557c6870edd2ab629584ee848707d412182bc9557147429888a49553095c3054aa793c6218a552c2a1053e24d2551c5ed10bd2a160348065097929f6143847f08fa160c3828620949f293c538c9b3106529ae1098856949f08345274839841a20e252fc20d1075295e440820d10951ab635680cc850f187c31182870b0527de4a482e907020dfc30f46b387a21aca4f3c45305ea0f5a4e0c87f041a212238bc7010e2d1ab6356892491c3238446288d7092e231a462c48b091e2312470c8ef11aa122447049bf87360e941a349bb81360a04116497d81520fda4a3c8610ac221723e6c1e503d205223e5ca910aa1156602f83a10ab206fc0d247c58fee1eac3fa47af8f8a1eba3e4c295053a21423e2c62f0f5629aa3dbc7b70f8324342b088fa8f7b1eac43189db10c11eee2d185488f73045c06a47b789be23ea3d8c56109bd1ebe435899b109d1e763ce89070ac223d23d5c29d0c5d1e9e1d485c10f4b016c25747a380b20154257406b85ee0d0200dc06b00351e863d08815047e1fca3d0c247047a1fd23cec55f0aca23ca3ccc20d10611e561f480f907c91e4603781c50f1f06e42a9478780161e1a3c5c04901a91e1e0498781845e08b40e3801e8ef70d7c1ac843506160f923bbc293047a0af23b9c35f05d106fe2a881bf0ab11dc648f830706c215420a7c14f09c10f3e32183ce8ecb199c4e047598802279a3a6c64513a51d06283897c80231e6400847258f0e1d6238cc7770e991c563d087408e271e2c392470f8f3a1c6237cc7a30e291b863ca87128dbf1e0438746d58ee61be235ac7710dc101863c886de807f1e3c36a402b8ef61ad200dc01b005500f600d803c806f006c01f401380c6004a011c063006d004e0118012806f008c01b400980120182003c00700c10016002806080231f1400847598f6e00423a6c7ab00211d063e580108e4b1ee400847198f92004238ac7cd00211c4e3e080108e1f1ec400846f98f4e0042370c7a500211b7e3de80108dab1eec00846b58f5e004202bc0570021015602a801080b3016400840458daa0112028c74100a10f463a083d08d531d0437c40038e9a000a350c74d0d691a363a6868c85c31d6417046998eb21c5234ac7650e251a4e36f86a88d131c9438c467d8e4a1c3a170c6e105c101463508050808b1a6402243d38d2601121e8c6950089000e33e8002879f141c34442a78b4e0a9a0cec50903390efe012894682e7009c0b943bd8c9e297a1ddc25915090c9e2838a70864b096453e43218a1627da095c065025507de03381f682ab005c0aa4175804e05d2188c029064100e603483ba8027004c01c4037802600da186c069077d082603483bc81130054044407180e2295a010c021137d081e01089ba806300c4193420380620c92020c021061900ae0158040840301c41e741cf80e20f4a04fc07107a1007600e809e813b007404e40a1803a0282037c06f040506be037820082f701bc103413580de0822036c06d026904ee036813a807b00ac01e413d80da04f201fc02b007d04de0d781ce815f01b409b402d805a02ba017c02f02f502c601680b086130084184420580de081209cc06d027105e6017817882fb00bc0be430f80420c3a185c021061505960108310803f007c0b24a7780da29da1b1c37306c5272e01089ca848b04a412282be95430d7421c4a9f86ba155a54ec7630c592a6e1d4839b0bcd2a6619585ca952f278c3fe474b86ba0eaa39ec74b0e791cee3ac873a952b03a416a4a93860613c2548c5790af6013234dc69b00a12a3e22d827b0c290a8e151871b892a)) (q (ReplayFast.packedGroup 6 0x2e0e460891915a6234a5c0c45514b9296e005815b14b52dfe0518ad296fb191430846e384d61b8a5bdc95f12f92de61268a4e96ef19ac5544b75828e007a5b9c699085d2dc622a892284eb09d4309413f827e13825b7c9ff0c592db622a861096d70f3c0ea834695a70ffc5694a358ac21d4c270826514692da614b850b16cf05bc39984fc953b169454e8a6e8d0305bc3404b6593c62d8e385876913392d8624b834e96bf18bc08383f284ef09dc5aec45f0c292d6e22e82ef07ad29160f88a4496b30c6c4d186e496af029c24f83f296ab0bac2764b538ed21d9c380875707ae26b630882eb135925fe4bf868c96a309ac3094b4f86be10e2090c121097517262ad85c90c4a099415e4b4d8ac2138257dcafb04111bde37b8208924715944914b4b88aa28b62af8a2c9693113c3084b47928a1dac3a64975825225d25a2c45514252d0e28689d096830ef422a87458e8a1d5c5094b3f88aa102c0ce4b3d8a1a1f5203dc0c5018601ec0584b3b81320f9a59cc34703aa0d2259bc03105ce154259ac26b109d2bce48f8af29667213c4418abf10f52cc63b7868705792cbe006809c965708bc11580f716552cb6117822b09de13cc07b83811657072c0264b2984a2094c01e4b27885200f41a14677880619da49ec65114e51f562048a16882310441f24395870603ec02640518d3210bc218862f072a041403980db03b2014434f86b10006086406647cf8b060a2c3114417879a105c26943af8ade24f2070c3b3097212ec1d780e112691c663ea8007000a002438c473f842e08540014573808a1cfc2b946b78d6e10f235ac7cf000e002400286b488a70edc22989f4964b049c22b84ba9647084c4384b21867a0082522c1f312690e36522838c92ab29144aa4397948a0e5a4b5ca4512d51456522851492db29144b64a7d948a29f2190ca4506410ac652282b095ab291456a49b7948a26da4daca4513690a1e522828680af291402b47a3948a1e8a3e5ca450f950156522805480b3291402c4a61948a29822c5ca450b151236522848c952329145484a5b948a296a4e4ca4513911676522859c937329144dc4765948a1d92382ca450e0924e6522893892a729144a9404d948a013249bca45126d160e5228582963f0e041854b1d8b46285a58dc4970c552c661b983609627070c1024acd8376069254cc02b04261c624fcc22d0462094400f4285948a0a124fac48f09710a16333828493c3108c36749cd8a72182a4d4c49713b5262e285831b05e62b9a24ec49d1315256601c80109297059c0c94941892e0fca493c29b12691fbe24b862e8fcf11541eb479b88720ea42a841d783ae074415e47898806278a3bbc44f0c291a3622783d880471a3401147478b4a18b23a1c10d01611c6e17680028e27100c33b849713c11b3e33585370c150b1611782c504610d4616f835086d3124456642bf815a0fca13ec3d10d9e09f2150c2a10e35038e1b3836907ad037e38982bf01c6037c1ec471381ce03941ec411f8146047c05e46f58b4e29ca371c1f50eed1b4618d89f88d8f0d3c50589ee8d8b0bd4176892e8d6f0e8422046938c9a123c3d74683839208aa0a9c15309c114562c0857f009912d612982bb813208b20c3c3f5144e13fa05bc16f01520c6c288803514c61c3438886830d261b2c0c380b7057608da1e7c53706910ed618e831f124d0e5e144828b00990e36310861f05120a2c4ac432b841621a2190c6210c3e13bc07d89a885c70f341a341d585c600c20cfc5a10bc105060ea8141033d0c460b084ee85bb14542d284df14de0ae63948744846b28a427041f78c9627343b18a6e83a7044403641b38fce001c0028712821309e42b886128073190c2b285070b4e0ed4316862b0212074c01c84fb147e0f3c39889e900320db439487570e8e13843098aff0b96173407381b50d2e1a141c682b90d8e1b4434d81f7064209f414e87a88073190c2d383b50c5a074c31585070aca00e43a38745145227a43ab84e109be260419386110c260db407381b5036608d43e941b380520caa01cc6430b4e0ed43158397036600a431681d30212141c2b28aff0b961a6c33f86f50dc60b7426f89410eba18441b484b500710b761cb82dd06ce0c442478038876b169c28386430aca1da43b3876b145227a43ab874909c2137c4c0832713ea18443098aff0b9a06d409f836d03a2039c34886970d8a1adc0fb894b02a906ce2d385070c8615940d9862b0ed21dac51487491532137a0d9c31b03661f842f787ee8367121c18d85a70a0e190c2b283b50b9617340d983ad077226043c487850e4e25044b0875d0c5a184430982b90f3611143be841516250ed601485a70a0e190c2b287470e8a1d0c514875712c2138426f89810c22184c31681b505e2039c0e9832b8d222c620d9c0290b4e141c32185650b9617341da832b09be1c9c4a089610eba18b4308861303a62c6407381b30d21074e2d385070c8615940eb81d3064e1cbc2e64b19872e042449249559376255258bc4e709d20e1224cc49913152c560fe85e4962719b42694b118eaa1a542174b0f866e0b8c1854b0d88c20f9a585c47b0c452c264f4838e960f18ac4ed85a711f90a16143847b05092c164c189da9607020c1ed425f84be18b2580c15103092bfe03480670ba125ae2c8896a850b0a1c4b682850919) (q (ReplayFast.packedGroup 6 0x35462482b49897137c3088c11982222da624c4ad087d276647988c911e2276445142cd921223dc3d8891485970b3416585e49883310448a4c47921223dc4808915170e260c3d84c4591e616b44784c438ed228a427188f6988319144754be984a22fa2617c8ad185e244261fc79d1752307415c8b070ed228a44f484df11e6232447886d1114530f6128822a857323bc457890d120a1edc15c83bc97531e7448988ff120e23d44678c25175130ee48c88d3091e23b261ccc370072304e60988c8986f239424788ca86570cac4264c359226233c24788e898670c6c4664c31920a224447288cb104e23f440385bf155e2bda617c91911a6242c4768903177e1b42616c8cf1857244c47f8907184a30a62d68a14984f23bc45788c3120a11543634b3d915a2444469890b12062cf44074c2591fe0c6c4544c23805e0522610c9111232234c48588f911da157426f89830b7d307e60e89130c8a23a260ec6430c9e23ba60dc9130c8e225260ccc1911a92d2e5e6891512362d2c4874c1991de2e044614b4b921222fc5a588ea982f234424788ea982b260c26f4c13891e238a608c45511c5303e328864f111930366068c0f0ffa101c45a4c0f87fe100c4014c0d918e22c420687fe9817214c431886110be0ef442d4bcd979a24524acc959007d30261c18550980f01341ac87ca9617240c22788d88453058412482288ecb199c58587648df3001c37c4c058512163c3104c038d6e0d8c2204c0188d62b5430f857d12d603b407b86b708820d8c1f54af38f962a445794127809a2fbc04a4023824e04a401144138132104a5ffc26d15192ff622283e497f715943084bf983be179237cc00500121be25fbc5e70bbe07140d746a18d420f4a5fac35f03491c960048005000e1c92102c195032607041024bf3809a0c1c1f2406f838201ba58bc22f045a1e0458b8bee97e3058c59584f4812b02541164433889e10ca5f7c28104fe013250ec3810099074e26e81d309a527264e48a1d0c42187c23e839697db0a0c1158621130a07241c1859895ef195457b4beb853a215a511c5ad1446273a57bc1f515ed2fa60ab822a96472c8c42b4be78c46187c50ec58d072d17662ec84d68fb30bcc50e43958fb20e52594c7d916512cae3ec8b2a964f1f645934b2d8fb22cb2142c7d905090e363ec838c92ab1f644aa43978fb20e5a4b5c7d912d514563ec851492db1f644b64a7d8fb229f2190c7d906410ac63ec82b095ab1f6456a47518fb21d424dac7d913690a1e3ec82868f971f643e540078fb2001a002c7d9000900263ec800894c31f64530458b8fb2162a246c7d909192a463ec8a9093931f644e4459d8fb216724b8c7d912e126e63ec89b88ecb1f643b247058fb21c1249cc7d91271254e3ec8952807b1f6401e40378fb200da026c7d9009924de3ec89368b071f642c1427d836e09f25f2c7d908da11a4026448989120d3a209c41307d12f8e07982ba97c31f641cb8621039208c25efc7d914c2166a5eec7d902c20c44279838116552f6e489829711292f664ad8bba97af216c0b788e497ab135c26d837b013d2f4e07d828e97a3072c0e48228979f11545184b6d8c8a2db25e6c8eb0c9e243a133c26707e92f2e3ec847308ee01325e4c405069d2f1e32582970c6506962ab855103ca0692015c7d9000e0014004802a978b18ec2a84bc383c606925e0c7d908de11c41cb896c8f9f1f643e7861e936f1f6433189b681c71da4390848f0e9a191422a82a3093a16c425c8a670c2a184449280e3036e1a4256dc7d9060a2b6c27684f30f2a0e0c0e4804c977f1cdc33e8405177b123c1a74bbb82de144427f49cd84aa19ac4e64bb9863610243688a2707ed1a4e2af88448a7714ec3494bb780760d02515c40114552ed622a848f0eb20ffc3b487670eda1c0438587570e460f5c1ec83f10c2218544fa82f501ca0c7c2b88afa96d72dac0c7c7d9031e00f233dc92504320f5c10d867a976718444cf899a976300e442344cd8fb213340988a910bc92ebe51984ba975b286c4cf8b50975719141fcc9fb1461041e24f862f020e0fe25d4c5ad147d2e9e5a88a75933e2baa36ac5ad16d118a63ec84230c8e190c41a88470a6e1b3c53a825704aa07ec01e89bf0da9183e17984010636142430787090e620d3c31484fa8c1f1ca437f84df0c1e0f5a5d2c2f317470c6c2848a3e974314dc211833e973f0ffc24484b8973b21dc0a88816973704641564b99808e12125cbc23f05262b7a5cac5090a0e22a25c9c20b10bd2a2e27d850b0a0e20aa089ca8b116a113c46b407f888610e4089807f01de03525c8c11300fe03525c7c39906e2073a5c6c9cb088610e4077837f090904ee09c813b01e200ec0604b8b87fe141c18d82f30772099c1a74b898416219a4eac4230a7a0cfa38ac7d9000e002400287148d2700ec0ca40b7881202da16ec55d05b9172615b86928b7f19244ea45bd8b7a017c2df412b950a04aa2e3c5c70b911c1e2038706927b159449e40b7847a02da1dac02907691bd632186f485bb192c16e4a33880628ca59ec5a31679262e201898a848f193412347d18c9a1f4256fc65315bd1b8e32886e2848b19341224559875215620a7c50b029d1b4628686d0970f16b43164a218c8e2882566c147159901863ec8007000a00240304b85841a21ba4b9c7d912e5) (ReplayFast.packedGroup 6 0xa441758505172631ec08e8459001214bc25184a90a6e149c60f8c2118b62f0a22cc487088a0a4428284590a6e14f42938c57190e24441b589a51205321e62d8291178632163218c8390fa31661098862988f209c62c88f088b324540ef81eb00be047424384450522311c25784c30bca316c639861108b2245a623c2910a0a12842fa883f188d31ee0c48c559396081c0068bff9542110a5e1c6110eb61d54514896118d2137c622862c97270034550863d08852d2e39487570c220daa550c0ef0caf045406a42c78a6e149c2e0418998aa0b1c62882b518aa0b1c0c4863d18a210f432b80d5008e2f0c2a9863b0569195e55080048c5310e421e8af5125a195a165c1eb0aa10b1e16582c70c52187a424c87f121224544878bff10912b9e453882911fa23345738808859b2e1c5c942c796960b2c16682c709d20ad402f836318f6110263fcc1f18fa18bc3b4876713d21d5c63a8c7f1903242c4338903157e20b263fc61508aa22ec54688bc98fb307c4868919118622bc4898905168223ba613c32b184e190c52b4c7b925a0b161628a4e966721e4599881698f32af4441470f800a1c3a638cc71118531ce639891486e70dcc172830898ef21e42d3887c96970b2c16682c709d22d2c1838c03125a17ac63089c096970bac2f985eb0c7a18dc21c836306e60b941cc8309067a14b42698b4a98eb23a447288e710b61e2c4114c6197de08c2165c2cb055d306e60d8c610ca2226a52fca5f10e131c6457840111a92c7648688af1226235458e890495cf0c6c5734c6d922e242445588d112022e1c18d8c4193d6275a5cec90d0abe244a165c63d059524ae4358871109e21b443c8817016e1fda21dc889110a22443688894859b01741b1843a859710f421c811506c6017c15642c982ba30f2163c2c718aa0b2c3128c030c3e24b41648aef067a2bd421c8639055d0b2e1638c55052224ac16582b518822e74166841918d90b3628282eb090e245463982cc973b315415a805f095e17bc5ce42b992320ae44894b9d890e0bac60f82910a0a0b32264cb9d10650b2e1638c5512560ad40f58c410596077c2648c6c981f0c6c51f42cb981e24ac1638c55056a017c0f581df18e20f841654c7198aa31b61f3892d1805318e41f82cc8993131c26485e4989b21dc44788fb104a238c4028aaf955e2baa620c05f06c610e2165c2010bca0b2c164822d149d303e157892b8c7a24aa499cc0f112a194c474424f849e08b2100c33b06f20802495c2c718060454496843906e60b94631440b8816231a3c5c16f12650b3662682cc858f0b1c4e5843b056a272c4958441001200143c5830e8f3b047415a452f890e128c48b8c410c5e1d9c3ab88bf11ee242448a8bcf11d50b1e163852f136a18a616486248a5f272c21c82c7055e18e430f42c780b6272c0c48441125a319c19e8439090e07ac632829105d61414636863d18e21e74293853d18ae317c3208c1f09ba0b1c09880d5001a0c3c02589f918de190c29786288f3b121c48a879d18e7245c321890e8f3b24543ce8c72925b01f44964c7385220bac28289170c5e1da451484df11ed31c64e584390c7a0aba637cab1110131b602d8c6703be07ac632829105d614142f286410c72148c29b8c46983f307c48c89110c9223b259fcb3f0c5e1da43b38a290eae0dac3ce8c4a86d723e4485836b122131ae3ce86128f83246444d87c118d224845a84b3f91f6230c4578919120a1f0459f88ee98d31edc48c4c6780820594006878a98cb0cec1bc816498930124025828e92e72464488864b113106260c48c55000e078c4b98c4909d205225dcc0a91771315608e8c54955f2abc1234c5b8f3a316c47c4c4998a2016c624800f0016300c06a892d0092318e32b830a85bb121c62b8c5f18c223e4485882d12220b7444c4c618c86306a62fcc5711e618bc3b48a2909be1e7462dc90b0aba244232ec8f309c6316c393890b0cba240a479c82511e223cc42e8b8718bb27ac55f4c5b89c61c9c4b08c5b18b2209a62dc039170e241a62cc8ff11fa0b744484c57905e2464482890d122621a43db816f0e4e256c4994c4f9176215444388b7117a22e440e85a516d131260c48c4f09d231241b18c51000e0474628800718ab045421e4c538c5e18b461a85a7186d31460f581e30aa5313e007830f139610ec024800b01aa110249ec82f123223ec4828883121a226c48981f50b4609ac49e466f8cde1792623cc47122d313639389610c5e245a624cc490877047408a843a9893001c4b981e30291308e02e897b80be0ad2496c0eb01a9062602e805f03120ad241fcc41122d19764b08b8687572354482897b115d069e41f8645109906261d5805f00ba002c256892d08721adc1ab80d5008e03ac07680e9034e062432bc33d07cd14be106887c8313003c18584e90a5e17c42f581890a85062e421883b108a1b4441b4189829218dc0c5818905b60ab2297c52f0a36308a1d5c05f00ba003c1758c4d09d20eac1ab835d07320e845768309067a14b415a85f30cae134c32e82ac8caf2d2c32b82ac8143030406180f10141309e43e820d108d2f5e5eb88228757017c02e83ab056914d661388d487573134274805f00ba003c00584ad18920354024804706120cdc19d851f0a6a0eac2dd81a71845313602f805d001e002c18789cb0092)))) (q (q (ReplayFast.packedGroup 6 0x1a840aa4a3190aa0a4c4434a2d842621e2506c4a7087d256622a88e483cb15440f285568e2b1be42d388630f5621f237cc8790f56217a0d0c0050e2a018400389590df105de0d0805702ee0522067c05b0b82033a4bdc43906ba0f9c314897b00b6170221fc43f09aa042c06a49d382ba08aa4c1c85d0072218a4b9c039112913064c1864e822f1304601811707cd1e76282879d122d068e4358297109d034e0d18556819f033c0698973009926e644d888913a622322d9c439022e11022a0caf50a8216cc2a849a5837606f44c3c231149d25ee21e862900a601f44b9cac700a924ce04d8a4e9093234c481834f115920e646688e70c6e25e241bc29d10a9045e08b892c8f3b21fc47b8909122a21942b08c150f551e1e440829d10cd193e31f829d0c9d1d0e06287870e8603023a5c8fb121a2464634892114611c3e19e833b09a519c644089031216219c2d689288c9f193c43b463f8c7e2172327c7b110f518fe4a384de8c7b21dc14a888e8c772bd4185837f087118e62d68a1a8c6f21ec14a88928bef11ac10345f3800a03522ddc461040d130621c862900ba0d8a22cc97b0c2a28c452c43fb87f6169c2d288fc87f723fc2d68906866f093411642ad8a5614dc18541cd917e2424455890f11a224542008a2c83670d742e0418b80b217020c4c8610abe218a01fc18906fe00fc274818b18a218dc0d981cd055a2bb2159c20b106506ce00781b30ab2047400441cd8c6e062c628879d03990abe21a8551075217020e6c637031600fc62884e903120734156c3e30559078e3a68870839b008459083370a3e0ad408c83fb0bed06ce006835f17fd062e01f84e903120dfc222829105d6116408e81b305f20bfc31b82b30a5614742f784c10946119c2328009009a078c0ef81cd03162fbc15744c1823a2692167c66313710b1616282cf11d2192c44642cf8c92193444a42c591de244c32a889a856718dc01f81b305f2003c22c811d031213a41bf82c50b76130449c8465095e017c15981ab13721c1416781cc89830a4428285f3023a0abc61182b5095e07ac0ef84c10cdd16ee31b803f08b204740c484e906fe16ec5278189007e06cc17f837f08b2128424284e909590b1631b803f03121164274837f0bea270408e82af18460ad45f784af03c6077c0e6822988ce01320d9c459023a06240d984610c6e2e4c31b8189036611ac01f830508c20a44282883f0c7231b431b8639031206cc230846b07c600fc182845909d20dfc25482010452047416286708c7318dc0c481b308c2116408e85f5134918de31e84588b7724e415782b513721c1416781e3039911660c4863708b1062e613818a859b306c4b9418b94ae0b340c58a5f080221b41068836859b20e4437418b8c720f5c37e870112c2256c3ad818b0b760b3443d4639921a28b448945439176150c46145f398e631b22ddca0d108e284c42245b98eaa258431689168a872e1c45c44ad81f203ec11842298a8608a4157445997f206240d983e3007e13a4156422984522f34484891511d622ac480890f1092261c1de443790e202a43fb418b8316211a165c90b115a234c48186d1122108a65f78228836700fc27481b303110b1e5f7822a855b0b1415742ab839a0aa61cb8a4e83670dfc5768656807f062422c81b3023a10d4165803f123e0ea4004403f88b206240d98435059604741548be505560dfc175850506160cec15682b508d6118408e8445095a00fa156c11d056a047431c863f162a0ab2154c207001e156400441b38b7211640c482eb0be631541f18be505ee06cc15484371266017402d8119022a0b1c5638ac2886f11842358c1f088a141429742ab83462a7c00342a98a6e148c2fb41b3831211642f98c5505ee2f941f1833b06fe2c3c21b82ab055217ac2dd403f8e2a00140d9864f007d16ee31d85bb000e1c3a31dc74b158e1c3a21bcbe50c7610da136c26d04d620d221bcac7178a314421b82ad17362b0a5fcc5eb0cad2b0e040805492f721dc35e888e8caf2b0c43f45f386fe059457a830b08da110c00686568b7317cc22c81890b72047421a82cb056916e622c818906fe2c3c2dc833d07f60464499cc51056916e61bf816515ea11b41ef893288b325ec0c485b908b20f8c1bf8c2092f7141417582910b72062422c846b12f6121c2308c628ce30acc33881eb17f125ee2dc818908b20f8c1bf897b1843293c157824d17de08b25e1cbc311da193444c4bc38c8e1914446497b8b7206241bf8b0f08b211b41ef897b05d611ac23085050522318c5a5cc17122d2a863358b1492f724cc1fd8363023225ea499c3fb1722110a2dcc63d0b71193e008864f12451b6662d89330c22196c3ad86d91452137c43b885d111e23d437188248b7306242dc8637801a0b945ff45b988b22f0c0c48be508d611841bf82eb06160cec31b8c210bd6111428282ad0b722a8232dcc5b169516e632d85b9162930865e18363000a2ffa5e1c05d022a0d8c22146378312116419d846b08c2111417581eb03be141431b85eb0bca2a865e6852f91ee2454491890e88b306241bf82eb1396081c0068aa108b21194221811d0c7a14bc5c9c5ef134b25ec257452f8c7a047415a89390a0a14bc32089b5055d14be24381df03c60a441578705039a052c48b8c430c5d11660c4837f02ca081c63289cb088a) (q (ReplayFast.packedGroup 6 0x9ac44a8891077a221209ac11706d60b9400682eb026a3194255833d0a7a149c16e8641059a1374098843f149d0b76282844109520b72255c05b18cd04d61b582e5001e003427482fd0a66147425585bd08821ee402381a9026a30fa255c2c7149d12a633687b9152a03a430484dc822f0dac02d805f022e17bc257411785fe106408b436b890e0bac28289ef183e280c2548a0d065e14f4294836b12c6097459f44a9895212ac0044a0d8a660cbe60f832e940727bc17582ff05ee17bc28285ed140527be25184a7001110ee21d889293b3216c22a885492b32834473432f85d614142f6832f18fa14c462b432f85d614142a087690ece1db451489e90eae1c8c640832f18b6312a197c50513d231d417582f908160cbc47f8aab117225644f747c1945227a426f89d885bb315c62382dd061623e401c8b16848f091c3e043e18cae0104006800f05ca14e429b852b07c2059402487b908810f8602c860907c21e045274a95952a1ee25e1cbc3123223bc329889a98cf319c220440f881e1ffa635c40108061fea634c60f110917662ec84d48f831f044414c3f82f207b261cc917112e19344754c318636100450a4b05960a137a4edc62f1862276c58b45e587360ea42f24c319126266c430479b95ca1e6c0f28008963b31c458e4c259192228c47d89d9177e238a600c8fd121a229c46688e707f623ce5df838e86d723cc1fd862b0ed21d9c514875718d60daa479c8fb121a23cc48c454187f618aa292c5230a4a150253fc9db0b4a29fa5edcbdb120927ee1fd89fa97b723fc5e28c3096e3241441788af11aa21a444d80b710212d6647f864312092c5e5ed886295cf09cc5464ab5914e23f45ac8ae6817708c405d822a941b115445d48f38f6224843a9463d9196207c44488cd0daa215a2fbc55103ca1702020c041004217dc4e78656861718f447940cf957621d2020c6570bda195c02080210616033a3d2c76913d22cca2d9c05f0f490c2e29b8af50b660ab2123cbc3048e078c41c87af0b5a30da067c657008200840678af5061616ce1bf85b294070ae46178ba9187230fa2d9c5ff00b316cc1f3405580ae016402a81a0819f293c32b8041019e0f8c4bdc3a117c923e648188f9122220b444c88670f47169c5b443a18c02280c0e3822c867700e443b40cf867a01041f380cf06c5091e33887690ede28a44f486871666091c3d8870e819f01041808657067a0f9c04d804d0126033c0108bf912f617bc3d187a7158d033e32b804108322c3401085bb019e051e57a85b2819f293c02083010cae1064586803f01360134067824d17de19b416981c10455033e32b804108322c3404d80210b762cec19d85f903a50106527865700420104293853d0a6e0c3c1038bf90a0a033c17589cb028e093432e8c1f074216cc116470f90ba0a7447943a184ca0e8462d867107f6184c36cc75b0eaa28a44f489610c7e24a4599465d983e23ec48c891311862dc447741478096312460f8c690296007c0a38557127a19c432e86d90f922f22067c65700420104293853d0a6e0cf41878049139631941038bf9007e033c21fc53d049a19b438785b308822c5c00587b8819f081c4e5830f00960124624813518d2007c0a381450016155c506843f0b7a128c0f681a08043195c06780210bf23002121c863102a090c4284021819e195c2988021139f17e430f432f8dd227a463a832f13ae273c55a8c25119d2ad64f486e915862ad40b7831b103d033e32b84e918da033c1f18a03149d28265048a129807307c6178c7907f6078c3b387571835280e300822e819f033c52743638b66300c1b1805d1259033e63683070cae13a406782c7849a0b1a067cc6d0cae14742958bf9019e0e845014c0b84262182501cae518f50e860f2879b1405033e32b8bf909d214ac28e853118da0c1c2998505019e0d8c02e83a1073217bc60583e10c1208ba605c2cd07ce2cec04d806d09aa30bc63c83fb03c61da43b589e90e922ccc1098c0a98f7300c49685ff07cd033e1ae809f0bfe17bc2fc860107ce2cec115809b019e0a3c0e9843d037a1e9c2a94c6d8cae13a4576853106e600842748c6d149e14c41b984e9049a16cc1174c6d9892293c634c5b30461318e49084de98ab084c42e4c4384261c6255ac8a70f16206a51dc3ff1475258e205886d110221d443c886f10fa258c438440b956a227c20588b09867256445c46a18d42234a613ca4b08aa2aea4acc9591205308e118822b04a6027253aca750d79308635e899f143509b630a826d110620cc510886a85970b2c60dc6150c2229642af887d0d7a225260acaeb159618aa338cc8113d619c231cc8e510ea18e4446424790f6242c47388931052091c40445db8bb60b625ffc41b167526e62af85cc8f7b1ef44dc887a8d271a4c4234bcd986e1be2567cacf11052f26440887508aa21ba5e2c879052a22425cdc74d10e92e4e38a862a9373276c43e41e39372286c44081e310e91e6e1ae879a9643123c4384acb95962252067c0cf12592ae61ae84a308710cbe47e88a7157230cc1974b159196278c4034b0f919a278c404480d91a222fc201880c92c70ee418d87e712c60cba561c85310b6215c1dc8ac2952b03b454a4af190a60d3c42f4ac390a62bc442f4a9f917222c445a8bc911391f9654287e48d43231c22a88b082ab) (ReplayFast.packedGroup 6 0x5ea28ec4550c2a1d6c3808a4280c71fa403187dc8a37256448544e990f221c41a7886c89cf22e4458838f113913361af879a839b011c0e641d1928a1d242d584fd03a21732095c12b07e50e765c781cf073a1542262c09716190926124828313a624e2261cb210c7113060418be089572f043e744a997ca0f92079c0f101e608b2238c463078e134a22cc8bd0072230220fc8cf0072234a1aac41f16750b8618e82e0862f07ec2db84cc84f71ce40d6c6cb046d053644f848f1141039e46687850fc2039a080c77f0fba229c073c5ad0c56039c62040e1863611145f281ad029a1da43b3876d0e1627a43ab8723071e0fdc30a84bb0b620404070414d86361cd431780690e120fc2034c7290eae0ebc1fc406380d2018c3f0831b0665042617987290eae255c0da810904f6053434283d30dde0d541088003062e0b821fcc26f07f10f861e583e084df15c41378612887f003c5fa443b90f21af44484435872e188a1a8c29906a10e160a7892104e9019e2bc835907920c04234838480cb019403382c2882f0e5c31243f988b62a921f0c579007e0f8213ac57104e905b60b685b109f90f862bc835908c60e12013c029004e13fa13dc27b16b90db60dd8b7486a309dc49341b585ea15bc26f40e78c561d9c39d87570ed228a41fc8b4d0f621d4c4a6836d036a039c1c88ab706a10f7e394875714690e36230841686cf05445a6433d80962fc2197c8790b5a21ea186c09307d50c26184816312722b82184c1c70afa056c1cb835903490bfe43e892910c50bf639e876a81df0d7c1148b4f088603bc28a42e9883e247216ec4e70afe2caa168c5a710bd073604d81cc857319fc37d82b88337066c34242b986620ccc1b3830c8043139401042ab8c5e18ac58b85a71789092e44e8455114108a61af82e90aa20e9c2fb41f9934218b20e6cbe507d506e612581268357118c114417b86ba16d42a84165838e2f9208bc04b173100fe01085ed007d01061268780807f00842f88117007e119417e8021022e00fc23584650bea246c22282eb122e2d2c16e403f8042045c222803f0082059448f85250b4231cc48a8917121e23dc2b2886510fe184414e85b882cb0dfc2fa844505d60594230883f16961e720b2c2eb0a0a05942918c730a5d00fe17f80210a3631cc28f81f9022e0dfc222803f05d60dcc184800d088603bc02680d5021617d448a817b123e24c42d081bd03720ae416889c10496203448b88bf10ca21fc1eb893b125105ee63981cc804300841978656817f0c2c47d40218cae17ac05f811706fe00840b286570a7a0e34187800d067a31944e581f9088a0bac2828b8d0886119c06a805d021617dc26d86410cda1d2c33883fb0db21162010c6570bd6045c1ef80bf004207e432b847105ca110c1bf838d059614cc00680d500b605ec007805d127213a42fb81ab05550f7e32b85eb022e0dfc0fc80bf00420b9417c8657071a17bc299800d088a00fc282844301de0354026848500ba042c2fb83df0cda2f5430482d503860b621efc2cd18f219c460d83fb0eb61d544f489610876286c59943bd8bfe17e45ea42d78f922b3a05dc39701750ae645f88ab10fe225c4688a2b0d790ab640f88cb13e2215a123c81d02de215205fc6570bd602fa100c15d045d02fe32b81f9022e0bfc2f78461017e0ef4235846d088a0bac2828041001a0b9417b844301aa01742fb8c2f1752248c21f40bf8cae07e408b837f0a5617bc156800d0a6e14e400d8af508c211ac5f283e308da0f7c175850508860ae45c880d500ba016c08582010b8602fc5508bc3048d0ae632b811706fe0ab45f283e3134a24c20fcc11706fe195c16b81f90a3a149c0b241f98cae17ac08b837f0cae0b5c1c682b9007e0ef41f08165061e14f40fc43e18cae0ae408b837f05ae0e341de803f09d214cc0fc8aec877b307c16582c483f3003c320843508ca119c25184c513de0b3402685f70b7a07e21c6c52b0a6e059216bc2b90cae045c2358461071a17bc16b438d8a4217c460f42d78cae17ac08b846108d62f9415c86410cae10d401f8bc3183e16cc0fe85e5040212bc55081110b860b5c0de85568573195c2f786570bd60ae21b5c86d10ea21bc36388788573195c15c832f949e17e41c642cb8cc626d215cc36b0cae045c243837f05960ef42d982b9061e059429e8527055e0cba15cc6570bda0ef408b804105ee0b2c1b58487088a0bac28287a707c230bc15c8c0107f60fe421fcc2511e10f8648f8040877b0b2c1b58657022e10d4243837f088a0bac28285bb08c227bc0b281e50a4e1d2c2a0865b0ecd0b2e1b58657022e10d4243837f0a3a14cc29882cb0f4e154417f832f06110bfe17f80408597195c29885330a3a0dac08b8435090e0dfc222803f0a0a118423384a3094e130c2628309009a17dc004800f163a16f42a087690ece27a43ab82cb03f307e416b8179037a07b21b5c1170cae14ac1bf853702ca2f941f183a1149d0bf632089b518710b7645f887f10ca0f5c14e89890df9045e02082e50cae273c08b8438858f108459d41358832176208bc6570bd60f84243804105ca1e6c32b803f05d614141b58117026a307c16384ab0a7a149c32e8c5f0ce213042a042c78a0a13a417c851d0a660bf452782c718fa307c33887bd0ed21dac4f4874918ea2ccc3e48c7f14b2))) (q (ReplayFast.packedGroup 6 0x169c1ff87ab13fa271c3b4876d0ada09c4385872313c604aa070c627183e107c22c80390f2e1fb44748c350542218a034c5290cae17ac63c8c6f0cae17ac29b8539003614ac08481350bde03845e180691826293c0d38c4c80d32f0c29c852b0a6e14140348871102e21b443a831b091e213c29787ae80d32f0c00d8a4f034e29ac034881b110a22840a68aaf0ff501a626b840900d109ee2478aae834f026412984210e85038632b852b14a6195c29b81090bde04d42f5853901c219144508875118e0c6c13d820d034d09ee4118505075e2f5c42d880309fe0a7413d40e18cae14dc08485ef026a14e4070881b114221b444f8a4f075e214c3fd829d02de02a412089ab058f27b411b40e18cae042409a853901c221c443a8405091e293c18d8817075e213c3fb8bbb144e25f2070c6570cd60b1c08481350a7214ac527824d075e29ac18d80e1102a1fcc4118409091e2dec4d540e18636146c20480e1053a14960b78bbb04f702a4120827a81c314143ba87d30f52216c24780e1087a149421c8a77022a0d644aa82d480d30c6c10989970eea1f4c3d4885b091e1dfc57880690e11146e18d88030e1e1fd21d7c099084225ec59d41098cae14ac29b851b0bde042432383af111e221c233cc6911110ebe32b85ef0a560ebc43b85370a56228c464831b0a72209442e8119053a05bc0d68804875f195c29b85ef075e21c4437860f10d90ebe29b8385948e29ac18cc60f1495042632b852b021221dc2958c54835b298c0548241035a1c42084ca4f058e195c28d81090a6e17bc29c801b0a0a0c644278871102e21bc436886b02de02dc18d82f30802061c27f87f701461cc4129842501821bfc58143198cae14ac29c82c70a3614dc2f781090a0a292453587c90cd2292c3d884010b42119c06f81078426205206fc40106361f2426b898b04261b9c37286ed0eea214439486ff12c2256c4c986870f420e141d780df020e0c6226bc2130fe9119e12984250f060a3c233812f09ad042632b85370bde0f842a285390036141421585db0ef21f5c438881710de1eb4436831b0802265c396883302121b9c384873113160fd45dd87f701462b24099842501851cb61268bef0e59176e32b85370bde0f8429c8505081e293a08cc6690a6e14e400d82570266109406184db00f604642ed440f8cd2006c1268bef0f0a291c3c18793081e22c23c9c40108121ff23c2c133084a030c03d811905a91e0e525872d85e608b4115808302961cb23c0cc110e4f223c6098a748a37195c29b851b0e4e191445088b50c1e17bc463477f86362662393c6570a6e146c2a180170d3721c4437886d10ea2f243db40178a6e171400b877f0fba228444e889f029a214c150cbb50f55005e29b840b15760a8400b875b0e162ef459140178a722aec29b840b0a0a1c9c3848016854314dc205869b0e61005e3b38017177a1a8200bc45b04de18442b782a10032005c3c28a3b0f051c9e29b840b0d351c3e4d5852f93d62eea150c2a1063220544d5881e8633009c0b6852f06360c643f089348d371bfc109885513b227722a1c5ef0cad14be0138bbb09f61f4c2d789348a37295432b41e3907216b40f142c78a5231bc5fc82c718f10bc61c783df0e610b1e28286570a6e14ac29c8bf90a5e146c2a1842b0bde0404387887b0f261efc3f588cd11ce101424786450e6a038452782c70c8a23342478405063620a43f587bf0f26202455a89a305e21c9c3aa814f07f2116c4bc86850ed21c2c4f483f702da029c34d470f8856141432b85370a5e14ac29c8bf90a8617bc08085610b5a1c0c3878bc303c62eb43b48b0911110406450814d0c8a0402387c5ad0a0a195c295853917f214bc2a185ef0e061c3c3a9c64515751c3e2d68a4f049a0f7c398838f05591c0e438838f128a1dac5cd451b8a5e2fe432b852b0a6e141428d88f111ca241447e88b9114a240c322856105e6318c5e7451b8a3631ba2a1c8fb10ee238c322870e8a37141432b852b17f214bc29b85ef0a86146c45388af1142228c1258781029a2eaa28dc40b0a3623ec46487531826285a28dc2f30e061ecc46688e70a361ede24787588f6715842d687c1181e1d6c3508b7d118d1c0e60c87030f6d150e45a88b110de1e0c3ef87b3113a22dc461874b091e1d3432287350ece01a42a1480d8eb6184a3dec64717591ee6605887a8f37193c3cd479d8bde232a297cbf90cae14e429585370a0a17bc09a87bd0c9e14a209ac46112ca106409a852f07cd193e3dc8c790f3a29243c3838f0e621ca432787e905e6294a3f4c83710dd1ef6465879b913e234c46688b111921e6c2b082f309be1c9c4ad82ac8f7331e43ce8a4918de1ec61c789450ed618b4526860f14a51e7619785ad18151e6e46a85ad1199150e1c78731128a1ca43b5862d0a860bcc3db4781914e16b44574753988a23ea3a5c8bb0b5a230a39ec9e9071e292237dc59108de187a36cc3bf09fd0d6e02e800d06b6035422146cb838e03b4026467190b621544188ac50fe9197620b83590aa1196e0d5843c8a47148c2a9463986ba06fa314cc43005517ce18f85f1863a0efa147c937037a0a3a2f2c8ff11e230cc5fd45d986b23022292c6290a4916e61c1843881d3042c07485f28a5f042c496452990f2149e109885e8a4b10f449683ea8a472b3427a451f9522) (q (ReplayFast.packedGroup 6 0x21bc441888110ee213c0cc8874887f2aec5e1833d157a0e741d583bb083f2f0c55887270f920f6c20f8a750d7a123c3b087ff0d0e08fc56f441f91121df43ed8bb513550f6e3ba87d310ae21445da85c887572f0c1ce80d106790e7646088c31162221c1adc48f14e9035606a833c84f71de43eb827b10e10d0e47188ef1046223447386d510b50d0621380d0867b2f0c43c8903120a30dc53a889081ab033c5e180d5084e049c3bc87d710e221bc13dc8831102098e43b884f033321ac5da899c824f2f0c0938ab1157a1f245358979091e29d4626877d0fb62ed2093c8c11186207445887fd04f6221a06ac0d5110603a634d887681ab2934068c21310d2214c42b87b710b901065bc8055008207fc03b8127090901de1c180d08083293c02a8077018e12141c1837506f6110c2ef85e903c2170c02e892d01aa002c020407780aa01dc0ff825501d2049e07d80f505b503a6548848501a30dec2f44077949e015408b824d0bde182c5c68077084e00f40638a91090a147c21f83c900620d0a063c28101f208b203bc3fd0bde093408b84450856006c2148127009215e41ba85d90a3e06940f28557088601fc2d0800b01d206645ba80c7184602f4132808301a221e4481890510be01dc47240d1867a033c06885171146144441240d184c603444388beb11a903461ec86fd12c2256c4c983410e9a0342131c26311a6232444f87e30a39098e1ec86fd12c21b344c983410e9a098c44143419876212219ec8c110de22d4461885500ef19144e340558cae015403b875108d618141f3843d07ca03ac01f858306c501de32b85eb00ed0cd62378939072e072431040ed81da10f203bc0550cae0bec03b430d85d2293a17dca4f0bf20ba2178c3fb058a3004034876913b629b426142e995aa1bec1cb42cb92ce11943828949087101de03b8a4e80671c04374870b0e460f6c0198334851f08344384249913a22c445a8bbf09cd080e43a864d10d5047e46188b50c9a221a03bc0550cae1414133820300ee14f41288543081608a443c88b9120a23c4472885f114a232c61b8649053a0bcc1dc89790ed21db438086e90e161c8c1ed8335162a00ce56984bd010600cc08f422981a608cc124822880ef01dc29442038cae080c02a42678cc211944b3861f072e0ddc2dc4229984a0b1411442498cc609244c24233840612ac4db86410cc2102c11488a311f6304c50c88c88453102c11488d5115e230c44d88ef10d22b3c179831b07721f6451b82670dce1b9437684450e52256c34384df075613ec11985c68453169c0a6887110da23cc43a414d8b4e102c536876914521ba438589e900c6139c27d84fd130208a40a6889f10a617cc1f942298dd20bcc1098ac28407034c43e80d318b108062478b8a80ef195c02a80d30a7e320c0d98201058a17bc03b42018cc2108c4b38471072d06ce1658663049a0a0c4c28683127105de438888310ee205c43a887b10d6123c0fa855d14fd01de03b888302d321dc40b884f0f4621aa03bc07711c623bc411885b0f46223203bc5050202041c62a807718f2169c0878b6910ad043e2d3848f03ed01de62a807711aa1e8c42b40778a0a15a42b3821310d221543ba87d30f52169c3e48a1b091e0ffc3188a150ed21db40b4831d0e161c8c5698077164a24ba080c89b1112214440c8acb0f92123c0b7863081a7197c602893917cd015602a852881a30e3c45740bf9222169c48c40af8cda0b4a040c3830b3d015652786570bd60152034c9e90e7a0ab202ac65701a2015401084d70a6201a42f78081015e18241268bfd180502be02a802101a2195c2ff833d0951015632b85eb0cae02bc128853d01a201a428280550b2a00fc26b85ef183e10ac6128c01185e02fc1fd810105e2107a05fc913115e235418082f080ab195c128853d00d2015457a863b007e10e417d859f07c62f4202ac6570a7a17bc1288069039a02fc087805502ae2fa42ff83e508d22f945f78b2b02ee034c0d9828e821f0c34049820117c902fe3b9835b040502be32b85eb01a2195c034853f083a14141148595007e073426b82e907ca307c2348be5017e09345f785f90456070416982db021e02ba05fc93d017e0fec47c803905fd0c061fd85a3121908a6034853f0cae08a401f83010b3e07243008b2a845301a42a186570a7e107426b82e907ca0fa401e846917ca024c30084f504562cac0de839d0452155c1a0835d006113d60e481590452015226bc46108b310641f240d197f203421ccc31b0a4903462a180d085ff241c415886318ba0bfa150cbef04bf03cc16a40d198de034432b82a10a620084034850501de14c430085f90bfe0cf40d5843909a60e641b8809e81df31f460f80ef07f630042af824b0e062aec12f8b411161097e32186d10e6225143ab873b0ed62a3412f854a81df102c4678c351855034632b82a100d217bc040c6570a6614c400d80210c0217fc077833d05ba13d40ad81a506ba0d6422c804d00b6015c079808f01a201ec016c02d0101092e0a6824b13f911662e08522854331bc1508a52875f0d6423184388543195c2f582a086771cbc4f842a180d20a84084c10911050a8663c803918b109c62f58882826b084c4284109867621f2070c627183e042407087808213189c60f82b701c21e3447a88b711c6304460988c910ba) (ReplayFast.packedGroup 6 0x2fc315876913d2219c4888bdd03ce20b2095c0550082293c2f5807f183e04ac46586a1119e231c46a88570b4e21c449487690ece27a43ab8b7d0ab60c440f3881e8257031c02a804100fe29342f58c1f02560ccc43a412b8a4e008c2f5807f183e29340638c83067e02cc15b85a703821da43b3876d0e021c2c3ab872302562aea1a0c8b1181a2a5a0adc15b165904ae57c845507fe123c1ee845b02550cfe606833f10f221d443e884f0fee123c2d386d30c550cfe606833f11ca217c61b8b1512be26aa19fcc0d18b2169c0e087690eda1c8c10987f510b627642478bae818f17ac63c407f80aa01040118a4f049a17ac03f80c70b1612141bf84ec86670ffc22a848f16a61c543a641c18e9a2b02011c02318dd018e21280d4804701040118a4f0bd6018c1668055038221e4435888310fa213c2d382970c5a1da44f4819f03e7205c0f3c50f13e1070609a80550082008c52785eb00c60b340cf8c79149a149c3e482130432086c62c87750fa61ea440a85a70a1e2eb4610874f0ad615b422f86850cea0c7442b40638bd60154334806304f606640cf892b00d3067c5b887c900d2224444488510ff222141cc881880d3067c5b880690a4d067e0b08251165901a63d0819f0426302c52488150b5a1444034419f852a191c13586db0eb61da415e8b510c5a07bc2ad819e83331094129860a825f241447e88ff07f6157c5d640d584b2182a031c66908460f3430584db09a6079c09781ab12a6162c0e085e8804731bc2948199081617ac5e180d5004621bc43a8bc910e2220c436887d091e1b1a011cabb008206642f580d500c62f0c01140d5949e17ac0cc840b0082015413d81f310ea21c4441848f01aa257c27441f380aa01040cc85eb03e50a7614a877e83e7102c03181f3157509ee2ba84ed09de0dcc0b1815b034907ce22a8bc3053a1af43ad827b0e0215d45aa87e680c72f0c20588b51162230c44e8a310efd008e205805514d604d422a86bd0eb61d743af87010dd21d2439183dd0fce0bac276855b1492316418d83b90a1a2d6c1998a2f0ba612fc03181f300450cf60ad895086330dcc0f2c1e5159a155a0ccc04100aa17ac5e18a4d033221d45e4888305cf21c424783ff16a61eba0ccc055008217ac5278a4d0332109c129860b0ce62aec5e182e711120ffc14e42e788aa2f0c35e875b04f61c042ba84ed05d6297453541998bd62f0c02a8041149a06646068abb08aa0a7435e87550ec225843438b9710ae1724434429d88aa2224428889b16a626aa13dc75512c2084c06a88688333200c3fc87ff102211541ad410b82962b42020c04118dd037e336842515510106529804101be21e42f5810881bf149c0208c590bd600e463c409d93960cfc173839f0061010604e8b790bde010404e8a4d01be21dc427810b10d621c443c80550fee066443684230bd6079a0ccc40305e60c6c05b8a63102e1c2412886ff0d1e20ca06fc52718aa010404e819914d6293408580550bd6079c55e8a4f04260944429881513620c6406f41e78cd20f3426d84d301ea06ac036805d00b62dac2f485e70af6170a0ccc041013a29345358423084a12cc2f58abd149e084c1288853102a26c40f380de813b010433480550c16108c20a8425006e027443c886f10ee1fdc438886d0636142413d886b10f20ff40cc884f102e02a40b7818684f719a4305842310da105443884250fee00dc1fe884f0a120c6c0548a63016e061c384881702ce1ca413d819283d319a43058415084a108c01b84b3033214a40f3c1e9070a2af204ec09d0a52015402086690c1610942118037033217ac25981e703d326f442e8805114623ec412829d0731079e02a80410cd2182c2128423006e066420a85eb13621e6c52783af081d06660ff8195032e05140be81e903ce179c26882d8813b010402a809d0a4e3154334860b082a108c52585eb157a191c233409d98aa010402a8a4b0a4e19a43058425082a0ff452785eb033210f42228abd0426215c42887750fa61ea404e427b8296255a131c50d114501062f5804083c704d443540418082307c0f189030bca1d544b085ef179a24120f1c5ef18de010408480e181c22af2020c041019d027635e8c2114ea1d6c2d785b1093e1c0433d404180822f0c04e8903120a30cc5e2843b0eaa25844bc879c813b17bc04e419980fa08b41178c490d9503ae0e3804c813b31bc04e8c271791027602085c5013903565e181e2813b2f0c06a8c79013a1de43eb826310e10276393821307b501060208a4f00ff19ac02a824d0bde182c21e843901d601fc5f7835906ee0dc404e40eb885201f41168bef06b20ddc1e4809d86ae177c2f481e10b8501f603e80eb013904562f7834080ff08b405c892d022a0b52020c0410cd6066403f80ce833311142f7833c80ff17bc03f41278e02045e4a1822c80ff1714020866b088a190403f80d504f6035420f8abc80ff1714020866b024e01fc085c253149d01fe020866b149e045c5e98055045a08ac07c848507060dd41bd807f088624b402e805b02162b3406185570b86178c0c681ae824f111432080d504f611141d540d5873a21ba020c4450b8a015402080d50bde2f0c19e8199067a10fc55d8a4f04a6049a1d5cbc3073a0cf455e83ab084e107a06acbc30c1617bc19e80d5087e06663bc87d710e2))))) (q (q (q (ReplayFast.packedGroup 6 0x267c3d543719022278c4344363884e00ec29e89bf095e046c08883248013001400480070dbd0c4618888d486b714cc30541538ad2054a028c64500a10d46323835081c70ffc07142f198e20bc21abc62718a50d0e2ae8a9c867f194457342338c9208ca13ac64704e90c66284838e862f143c3c541c18b8a0702186c665180a12345f3429f8cce1d944e1870480a32a1414f4015802a0142184c64507f1038e1ee80e2860319145da42f1983a14d2160c4050efd0ac618f89968233046406f429d8c8e3082133c64714e9068600481a084c7191c5d3424980962f8211fc647176508ce1ff84528403133c18b416d8a1605b20f8c3e306c5075e2238b9e83a3106c26241c588020d3a0e0c4f70601062e1c18bde82bb10142444123879a2e82076c46b07c9031e1728b188177072c1ca409d8afa13ba045c49100af048c25d40558b56075c27e4033891e29e2011c02300aa17bc01940558cc2119415840338bd6008c05d89b70382015416280c700ae102c0458a4f013a03b443c88b911ca232c5e28c37114a23c40ae83b918a6144c17982530ed200cc3b640ed8382008c05d85eb018e015c02a808b149e26dc162809d01da05342868232829b228c5ca814c82bb070401180bb136e17ac16280c700ae027402a808b038903b6437887510e221b41008876813b102c07688fe811715f4276831909dd015e05d81c10bd6008c02a8a4f0956049c0ae8253013a24e430e8619045a08ac04581bb02b224c42a980570315057602a80230176293c0938329018e17ac4db81c1181a05740e2887910ea21c443587f7109e169c24786d3178d071660682c505ae02946298c3710be1da43858b14814b303416b8a4b14d6169c536876f0d0e1db439187690ed60cfc09a8abb0e162bf44f485a7091e2b4c2298457150a0fc44b4831f063a0c34094821316ae029442e850704320ed400181f103a20f4c0db82c082bb303416288e910fa1e5c3e188ff117a233c44a880b186a23d40948aeb0ed21db4380870b0e46279c1f88219043612f41c5831d0cf21bda093c57d061213ba05dc5ef017503b6474887d119e225414e88a8817714a40e08055004617ac05d86410cc619840938a4f18f20fec12980ed1906057411f8bdd038a21d4438884f10f6205c247816f04cd071653687670e76071211fc15d00aa008c2f581c10176198c3308127149e31e412980ed047e058403e82f0847f10e41b984f10b222caa0e2c4390696302c3dd855b0b2e105a0aec055004607042f580bb0cc619840938a4f18f2320c0768263013b109c21c8b8f0139049e2f78023017619840e085eb024e057444141278bd6049c01180bb0cc2198c32081c105ae2af462987690ede1c2c3438177038a222446387ff14be08fc57b8265103e058461e41c58bd6070401180bb0cc2190433182d7157a314c3b4870b02ee1dbc3438c0d024e015452782130cc2198c428885b0fea2bdc247881515e20584128822b0c362a4c1cb4177981a233c4058c35154d049e2f780230176198460685eb149e03b433186410382015463c83fb02ba049c02584170392071462c8c5514da1da44f4876b02ee232c31e832704a229ea0bbc70b02ed0576606887510e221f43fb884f10f6123c36985be824f07042f580230176198c63c83fb0cc2303432082d714da1da43b5876f0e161a1c093826502ba08fc124817782ee30dc165cb1510bd092644788e310ba2014609870682ef1d242838aff02ed08fe44488c710ae1ffc11f87d082ef27a43a080290a0e28a44c0870b063e0c74109821904361fd4430867916ae15740e8892482bb23a44678895101630d43838862824f070401180ed0c4a10e41bb859881db008c05d86610cc619040e085eb00aa111449c861d149e03b412985ef024e058c115412784a6049c43c89d302ed049e293825318f20b2c1fd8a6d0ed227a412481270456057462a863d07fe0d0a093c25318f20b2c1fd8a6d0ed227a4093824884c70d5c283826286af08a41784249917222dc1248c4f064e057401d894a85970fec474887d117a233c44a83ff1436049c3b440ed949e02ec01186191272015407682c982c613ba076ca4f0176008c0e085eb0bde187449c84450cc2198c3208c7901da21e4164817681db0fec60680ed059629ac19fca6d0eda1c8c3b489e90e162aec2478ad313ea2a1425d83f112d20ec4186812913c62142186c8070fea201428385f109f90b2e60688b51162221c3fe88bb091e25d42df40ed91d222544058c3512ea286a05dc02301da02ea133c50f144503b6232826712ce187c0e582cb01da0a3205dc0bb0562008a05dc023061a008c2378055067e293c12983350176182a124c8b911861d2c45b8b9504910cfe011893908de11140e085eb149e0cd41cb8c3d036617bc19f42ff922623fc1fd82fe867f0b146068bdb067e05de162887710fa141c0bb433f867e31641808c7914da1da438084c107b10cfe62788c28623222432688c68383008c095c0d3149d008e2f7802280ff22d432288c280fb01f4288850d105501f6454850f1035010643d888310f2067c4278817052e14443d28b868047010402a8023149e093403f866d01be182c211807d17de118c21c837306ee13b203ec22b045a058c03e865a80ff01540208a4f004609342f5807f183e04ac48189191876) (q (ReplayFast.packedGroup 6 0x34205ac023094e128c0d9824d0cda129424380d3034202d445c88cb120a23c4481885f11fe2d642b286f90ed21d9c38587570f12184c403826502660b6c0ef82d4816b06cc05a40e79306219a069c5291496008c25180a503661294126866d094e121c21580d311aa234c4648725113e142407080e70f3614e40f440e183f616dc10082db17de0f8454440d38046128c05281b3094e121c109886710ba1c6442981fb038a0bcc28484010e121cb450b872900920f2c2d0863f152219ba034c42500f5010601184a500d221e4419886f10d6220c06980ef11020104243887110d6191c43e85a70c561da438581c510da14c442787890fee094c4f48bdd03e5010601184a51106034c07788810c8e128c29580a510da09ec02040d380461294441886f10f221c4251848710ee038406984650cc2187c43e8623109e156c2d3864b072e0a5c19d8ba507020df4512881710da0c4c4ea40e190f221dc44187d70ef221c43d688810c8e0424052886d038a1d6428487090e16117439a87570ed209d41a8862e814b14dc0744069804612942518487149e029407780e11122241448182950c8e099c131862f088a156c3b7868700d223fc09784cd0bee0d6457681610203209c371885e80d301a4077c66105d103860348023090e038425284a3149629ac07782cd182a1da438581c50ece1d5c1098c5910a21dd43e987a910ce214c10d82190d7a2d4413b8af90a6211742ad83d309da17dc00182eb06960b82077c2cd182a1d9c3ab821310a2219c0c48b5080d3008c25284a30cd214ac0cc80e904f601a463740e98cd2108c1e6860b16522ce2070c023094a2af2052c527149e008c2528487149a029406984650cc2187c31187cf0ab629a41cb838106fa31e41fd8a6b05ae18d43b4870b18b2071416b821310a22174429864b144a07dc2118313020e2edc0e940a594d6008c25280a5016902fe4b9888e816b316455e821310ce00e442e40a5949a008c25284a3094e121c16b8c79014a2ac43238134814b18bc109876910a21c64433870b04c607142ad838b10a501fe22a86ff0eae26b45c0402182c2056c0cb819303ba05f200bc657014a14a40118487149e06cc2f58017004221c41b5886e804306cc2f58017183e008c243802111a62304476879f0fe2246448880bf10ce1e1c1ff862b05820ac43b488ad0e1627a45c189e307e202b4055880f063a05cc1b184fd0a1e20b2010ca6b0bd6008c00b87a70366307c2d9848701c2293403f85050a62008420580b518b203bc29185a71432156c12540b585e2244a03fcabd06662aea00bc5eb0366008c243801710e221d44408bc9110602d403f884e816b191443783ff0cd60934295860b16a600cc3a6862f10f61684148857504f6034419c84ec80ff220c438886f10ea0ffc440864505621f5c3bc87ad0b8a21dc07483010a6e0ddc3a68a65070a1fdc2d8869f102e02a40b7850b030e0c7439f4017804617ac08084af07520e6c03f866b0b6606cc24382b501a202d446a88c711a6215c46486450f56005c3b385df0eae156c5b640b5836602d463740d18a5619ac12685df0b120a842c540b58202008c2f585b3056a12bc1d4839b074a01fc335824d090e034429583850c162a6c2ef81fd0b1206e405a40d180fe17ac088853701a1044603f8101004617ac2d982b5095e0ea41cd83a50cd6093424383850c162a6c2ef81fd016a033c22a8114816b0ff40a68b27016a0e04132825f0099040603f866b0bd606cc1268023090e047408d811105aa0b64132828117de09fc0c8810111aa231c46986a110ae19141ba86148203040463741918a56162c276830306e60dfc572410183fe008c24381010a0a14dc2ea8c070c9d0406335860b07fa053408040d1819e1154068414d8ea62af2080c0b506ee033c00d8455017a1854041834c816b2aec22a86150eb61d543af87010e16258439183d907e60dc425d80b50f8901fe2f581b3118201fc4618023090e1fa442a862f0ed21c2c54f83770681029629489b3014a20cc438886f10ea0ffc43587d70ef2008c243884f020221f432a85eb1106169c14b86330ed21c2c4f48ad313c613a41f887f7063e0c741b183bf102e143c27e410190e221bc43a886b0fae1de401184870b8a034c4408bc90ca617ac44187af060221dc29582e6814b29ac55d802314960eac2f58a4f073e0b14243842b07fe029417d812718b231e40e082ab05621da43b3876d0e161cec3918c0b15fa0fc43f2823312d20c74080410f90320c5c42841018436086410980030cea21443788b2503360d92052c0a500460eac2f58a4f073e0b5c3d382c50b66315462c85070202041c0a6810f0ab60642087c10f18f10646157865c829b31e40e0834316d22182052c3ab0bd6293c1cf80a504a2008c2d982fb02c2056c0be8191162608aa052c023075617ac527839f058a316405282290a1a053445740a586c6029463c439f8bd60e7c01141178dfe1d5c50781168757008c2f5812b073f121c558821310a221a44ec82668677141c19d8a6e873b095429e860a8733257c0e240d58a72035212dc25b0c150e5646a8643119d0e2e3348537079a26ba1c2c66b04aa07fc54d84af023a2a1a038c5e700e217821b5c87d10ea220c32485a707fe22045e481090e9a0dac2988b5286ef095c21386ce86eb) (ReplayFast.packedGroup 6 0x12c25a81cf032208ac4e981c9007a18842fc8b38832313dc06b809b0492012c0e78b290c022ce2035c4f701ae026c1248093096a01ac54c8be9007a0564115824d058a0c8c23583e311c206442fe8620832313dc2ad8585032631e40c88a0505fd0c8e16284f70c46189435b86070ab61614470819318f2064454082ff89ee1ebc1fd876b03421d2462c85070b950926530804d0c4a0e041f2406b89ee035c04d84b505ee0c8c1f28a6100d608ac4e981c9007a18842fc834480d70bdc27b824d04a22ca4162834500d6141430383ad0c4225b42ad82ff038231e4503824481af12d4116823115de0f9c1f48b2914c211fc17b824902b2181c54c8161005b017406b802c8673201c48288cb1172217c19c88e486e70f941f3838100a5011e02380f913f10dae12681e284f3158c13c8612857300d415c407d8b4601f21b1c5830c490d363408768868f28e428043419282125c559433b889e2d4a19cc0a916c62b4a174c5370bda016a171c48f05d10b8603f87088447108c29b82e280f711d41f3405b884200ec1dd825900f6017402d8b390bba14ec014c029032d046625988d3101e101c5e182e0802b0bb400a862a81eb17bc06f8133023201a402e83bc80db2ce402e89bf09a6136c07a806c81d317bc2f684230a620f3433480e901a6017c1268b2917ee0e9c1a340898cda108c1ce40758eae1bfc3bb861107ae06dc072836f07a21a9403a8223011100060008073086610c41c983528667123c197cbf910d10c2e2d3850d05f505e624b8a18823705e426b40c38236030a17ec52b16ed0bee5a3838e846b08d440642f188322c32174c40716c90b9e13280b485c3203c44c8867123230ec369899a85b32164109887285a7214459a886683472b3c16b81a2859f21ac32388808597251c4334237842610dc11b42c390b20a5c44542c18ffe231c4f98888857f22642278886856b21443238866835b1fdc4368871035a205a157c26b0c2d0ab643e88770e8221e20d8c1b110b5091653681a30c5906c641887f510a209144274181888a1042046c421011903be22580ee827f13842e6813f036206040aa42ab8226237c476844711810a864ef876314d90a56026896b0b2d09fe5fc84ae84f709344dd426d8a6209a620e8ada818b026c129842117c6031212fc2830cc61882100c6610c42187c23c839683b7085c10a83f503b60ed20f7c7af133e09b20bec55d1609057e2bd878f0bc105160af8952805305140be4025805200941fa87b483db239447f8903168a23f20edc491057d01960328a450d2209a415e41d590ea0ffc43841b386260fc20d4c1db159906964368877063221c20bcc4e5007d04e648488f70ac2245203dc13900f505860ea81e8827304e407880f507cd023604683e8826302ec0e486a281c321c4437884f0f121fda008c011110d03460798138816b27fc31540a581be19b42118347073a00f2011c54905fa18b2003c007033e129401140418cd214e40314007833e00142508022800b067c00289b30046010452884a30cda09340d980a501a602d400340af859a058203ec50f13bd018616689031232244444c882d10ce242c10089eb062d00ae428864b10c5004644488510f121fe2002c19f000a19a44d980230082294424384a3094e093406880b510e221e4437888310da00ac43b84010a1203841978a16801316a43174005833e26cc0208a51000a02d40d9800790ee21e4441887d00722202002c19f13660104528824d0cda008c25384a3090e0b3c14a803714b6008403e8a4d000e097c1fd8005167a002400881ef015e0a4431a87690e1627a41568c6b04f62bc43c482cb157e1fca008c25f0022233c46683950abe29fa008c25f07f631ac6168643160e1da43b5870b0e9226e413d4009949a097c1fd85bd00fa05e4132827f035200240f781ed052218d43b487670e1627a43ab82ad18d609ec61686431519002612f80091196233c466855f0de9002612f83fb18d630b43218b0714e61da42af870b04f5001e00380090022077c62882db02621452008c2d505a604c40f081db0a2a154a004c2b50b821e44169400797de09fc1ac857f0349001625384a3090e27bc00280070e4a002403087190d6a00445dc86e0852b037c12b8133084a01ec299801a80d3095c0998068850303c416d427b917623f40e288a684bf241445789130a1a2c72125c037032d08ce32181f8817f02fc448422987f618b210cc4f3039213b2100c3fb134d07f643480e710bd07ee0d98a4e83ef210c426884b176221020f9c9fb16f907ae1c1859a835f17a42ef81e1035d07a61a3834506f2073a0eec1f5020d0686435881710ee2da4427419f8bde005a010c53304a2008203ec07d11fe209c28c88a483230fec0c887690ed627a43a48a8b112223f447f88270aba29ba0c8c191178a064453c863683371c041eb8217042a1c6a0b0c1611209064e47888f511f62094287830a83230fec31941878b12165a024c049008e166a0b9c04702c6254a0b0c89b1232244c4868869105e2e740e0850f062e1cbc4ef414d8a66067a097c5311505049622282bd0586099425b85cf0c49047618e84fa822b14ac359411188ae03be09284ba81a7108c298860a81a3008c25384a3049a19b4252852b014a182c13d84cb098e03440fd82d903d6179a068c5c3056a))) (q (ReplayFast.packedGroup 6 0x1a1c64185a7020221e2004c57d001614542ba855b0bde007422280bb01f212b411684eb049a180c16681a318f21e546418c6f001207e42d38182803b002c2c085150afe15f42ba855b003a0b7459584eb032a03cc0a685ef012a2fbc0dc806f0cda23841558c0d0c8231bc30880770eb62354385837080ef0aac47080c517262d4c03b406f85b601bc16a40c586ae0aac4d040958bde0b340d18c7918de002424388e1012a0eb40628c82812b13642fd84d4801317bc5c980090ed21d9c132870b0eae02540708b51002100760a685ef0afa002c28a85750ab6094c1268b290c0618042fe82cd034631e400e837f014231bc06283ad00da134c26e82210ab204b425840c5818a21e40c182631121028645e80a111b903162d382450ece1dac3ab8749149a172c5a480c38a1e208200ec57d0aea0b3463c81a30ab6046464183570ece1d5c59180cf0a520c2c5b68a4904d22932005c5150016293c00e80c3033e0e2c0e6809b09d60f9c301822e818717b400e409f85220b5200eca4f17f215f42ba800b183e14542ad809f003a2fe4480890f122e21fc47588650b4e24a43b3876b0eae1d245b688bf039a0c145a188aa803b027c5fc8a4f0afa15d40058c1f0a2a15fc2ad85f5122e21fc4758865182e1eac3b3875716da22fc0e6809b09d6318400e409f8afa2452048c88310da21d418588708017002c32b401d84c6225a005c58103560074005809102a1007628a809f003a17b4003809b05e1027e2c0857f00a60bc40a8401d8b0206ac28a843d090e17b400381d105e21454078858103562ae45fc857f0afa15d42ad801d15d2106404f84dd0cda0cac4d9884b106a098c41940b18506261431080f9066a25ac0e48583070616740c5848080df077c0374097892e0e643f7408d812e11b41f340698bde095c0998069018603d200cc09904a6006c06280190bde069c18382bb01d608ba00cc01904a61084500810d011a104c058418d88920e520c3c16f0476142c580413b82762fb20b5c421023e11ac577809706c501c629c8255139a19ac0ff841d0052017c038416584a2108404c8b3b049e05941174119823223b20abc85b0666215a08fc11f02a317b4003413d8e8e20e208fc751023e17ec076412b81ee071c113828c823f1d440f885fb15dd03ee27b88351026213456b829716cd03465ac8902817f02fc44c40bd841607f2051c27302a208d2016ca4f0cbe27245268a4f005a028c32f824d050606a431040b98e2e10ba051c5eb005a14dc52480a302560b62051ca4f014604ac01685370a42141432f85ef03c60c344708c7907aa102c05c88e5118e0c6c3ac8323088a1f3c47340b9888e290c32686fd12c2264c36e84e8814705ac52940778fd2230a016c65f005a2f9c527405d836221a2025c311058100b6016897101f2163c530816b0aee167405d84450b1a156c2f585ed0bde012c5278047012a08b402e80a3001e00f4301830f079d012e016858f14c217bc0b585770b3a17ac2f6897101f202ec222855b009601dc52780a3881602541168a4d14a60dac19c819d149101de01685ef02d617b44b880f901760f0c03b8a4f008e0254116800f007a180c018834480ef293c02ec2510459012e05d8207001e011c527402d8bda17ac32f861f0c4203ec0c3804b129201dc23c837b0bbe0784527825f035e094430583fd18f200b4068813d00ba02e42e181e5045d00b62f585ef0bda00b45168aa2805b197c30f846f08f2238412f81a30b4218d43b48b230e161c04128825f0c3e11f4237847911c2252431080fb088a0fcc1a783f101460c4c4fb802d01060f6408f889d0736221a016c1e1045e07940ab818d0b862a6405e802c830f197c15486208307232c24b88d882d7161c295865f0325022e325834280cb14b40c34013847a0a4c0fa871d0d761b5c0eb808b07620edc032868b124a004c0b581828277198c1418287027625b2140c7cf01ae02ec10040638cc2018a110c00f0679087e2988155026e0a2c04a41e98cc208040ba828b12d506a614189710bae0a0411641758c42188c2c9848c811f023c54c41558b260b2204ac2530129050e2ba8aac827703e419b41378a620a52065c5df0bc20f1406381a90aa903062da85b70c5102a658886108143202c43188cf0152100c1bc40278bde303200cc42104a60264060400d884e00ec29e80a1064a003409d805d006207a2001c2ed05ea00644f483270b4e1d04013862b02861d9c3b586990e761d24218842f15fe01e41c880030d821bc41a9855d14fe253c065813680ab050c283844d08a204fc1e986c50d72138c0aa822100a904fe28381530ad204fa02ac14302aa082c10f805502e90e7e2d38b1a873722d422283bb0bde1ff46068855142222c21cac645091627f21c5c46d000d024620c838b07ce2b640488a98872725fc5a4438b97962fca1c2c4ef09da058c183804c86ff026c23b83e6803f072400f437d90b2111c42d419581360faa014c539084200dc014819486f31fbc4af894086ab2f941aa437588ea188a0ecc62b03b218ba191c49718510c864348b1b10ad0bfe434885105a6068c598824484930934336860a839f06645ff809907422f2a0c9c61f09da0dfc190419190c62174283885e81af188c23d896c80d717ac27b80d703220174496806a832313dc06b809b0492) (q (ReplayFast.packedGroup 6 0x6439486bf106613240c3832d09c50256006805b10ea19a400b84190bde21c4441807b03461ebc3f7815280f714dc031c249149d013e43c884f02de142c4f484ff07da0fbc18d804f012a21b202dc84f0bde21c443b800d10f2220c00b848f00c621b402d88170a1605bc05589e900f613fc20383ef0fee043402740ab802e220c00685ef00c621b420e8871091e1da43d7809596f21b3a03dc879109e05bc28588711106123c3bc87d70e1627a40b6807b06ee013c10a80ad01560ed427f407b90e21de43eb843703b5016e29b841d0966213c43889cd00b621ac17187f680c717bc4388883091e213c43c88770ef21f5c284831b080a1cd4031870b13d20fdc18a86d880c7220c43c800d005a220443b85090bde21c417d85b10b42123c39a8405063612cc42780170ef21f5c3d687210ed2299c1d987af054601c449288170d222eec4c7814e809f21e4427816f110621ac0d187af047a0b1a006c88310f221f408485a71102003443980170ea2198443a864103f621ac43c884f034202542f787f705c621c2006c87902122204441887d0b4e21dc2838017009e0ff4031887509160034324862b0cc629f43b4876b10f627a43a4855d166627441ce886c801b220c43c81091102013c1fe806310fa169c435813b001a21d43fb84070315018e00b84750cc201ec1f286230c3e03dc0e58a1c809f220c43c8109110221f42d3804f10ea0334435813b00c617bc4278871086e0d02031c86b027621e403181a0819b0a14042ca4f00af198407c404f910621e4084888110fa169c43b8507002e122c324862b0ed21dac4f48749009e198c53e887b0aba2744436841d073a2cca027c883091621e443e85a70c9218ac3b4870b009e1fdc2f7887113c6213a027c87d10f2042444088830b4e1924006c00d0341010e24584470a0e19241cf87690e02000c1eb4017909e04443fb886f01ca21e40038873009e220c088887710de1fdc00b80dd0ef21f5c3d68a4f008600b4066888110d6113c02b861104ee09d42b783d30d22066c3b484990f5e091424d869c808703743fb888310de21dc3bc87d70f5a21f408485070b4e2204330812110d609143d187690ed61dbc514870113d2085c3a48687064e05c402a83d907ae021402186c481bb220c4378641027621ac06e81091102293c090c28501f309345f640e58806062a06ec877149e03362f7824d10e22784072886c802f21d406686490c8a005a066c875088e122c206812310f21de43eb87ad019a0a8c24c81d917261a7c016819b11021d6c06e8a4e819b103424584470ed21d9c3b6819b0d32085c39186af086203e409080cc824721d4435820312ea1eba088c5ef10e2213c43c887710de001c439804f110603944368427092e0444435813b1336082c419825302462204016800d02d2320a091c88310ee1de43eb8109007214dc43a86690c15044643988771106043443680e50315043612b8377021222043318111149d039624b85090eb230c422785a7002f04cc440400190f212cc000802d0a560ddc4408b770bd617bc4368421110621c400b88e110de191417081c4800321e443e80e510de001c1388873088e095c25986490b4e122c086862b10da1da43b385ef025e1c043ab869903aa198c000888081cb21f443c85eb04da02462f788830c9221b4259887101221014440817903f621ca039c0730bd60032039c2711102018c43a886b10fa195404a887304b221e4313848b00e603943b4876707fa108438087570d320004437400d90d6220c09d806310ea02544398879005a01cc3b4870b024617bc438815d10da09b410f800c824721e4435888302760254439806310ea00b4039876913d221f42d38877055a0c9c18981670bde018c12c8879034a00ec213853d068a058402f820480c721ac43c804110fa17ac441813b0b4e048c440866100c609142f783bb0a661da44f481a48247183402088810bd6042407fc84f029a0aca04ac09514e10236210808d04b2047c0b5846b01da2bbc02c858302560a3401f81c3013a065c01d8af481cb2204339835b021102560b2800680e7122c04a400d90de12cc2f782590bd621c40068b7f110500063bc844707b2185407283d70c220dbc3eb81b70d0a1bbc3558431085e01cc16f80cd0002041407f854709761c744b086331106013e2f5887e800310c42178001019a013c1a9405790de113c2e2875b0eaa1d7c380870b0d2a1c8c34683d705d60bcc17a886d032610c4217807301b6048c43a8057097203341c482090d521ac2091c5ef024606cc43840dd856e113c10e87790fae1854308856f04fa039406e83d90dfa1a5421881938bd6220c24b818b8bde21c20a9c873090e0e32090c495024101d637f80750d1904fe435827102770adc167887f0c9604ce016887c825b14541c240138caa004a021c043027d049632a8124823319140f9405b86ee016a088c02d027504363248976807300e4180410180820ba2013c3d5004d03e6206811081eb141c0a9400597f20012049c093153103ce410844f103903ae15f888a80af111c02b40c5881205e204ac62b182a31da03bc009149d01be3d087f91032090442840098bd60022005c24d059a068c63c8c6f00160074526844f11ba208428788dd104221cc44585a70541007658588b8801718440fc87611596) (ReplayFast.packedGroup 6 0x14c42a081190ece17bc2af807f1199005e63c8c83015e033400b80610c86113c509875512c226a42f7883b04160c82030ca57002f31e40668c830a6217b4129814d025e005c47680df00c1005e32083d50abe113c509801700fa1d6c33689e910b60c5c41140cd990602bc29888e71216033406f844f112618dc5b78273108a17b40a6807c81bb320c05785310c92122c22380e10bda17bc06e8541121623341ff8b5281c3212c349818c81bb320c32484b30bda05342a087690ece27a43ab8b4503da20b42878c8081ab11d4330845906ea08041c083968077216442a867107fe0f5c0eb842700760bac1d683488043113c010894081a3320c2d287b8815f17b405740cd8c8617ac48640af990603341fd80ae819b17ac0e040af8bd62412056c39f13d60c9a011c843106a204c31388470c96143c056401d815e0fec03e80f301d600740fa80cd089e215412388bb052e288c2af842d0045033642c88db13721cbc55f407d819a214440a885f10c206243a2807c819b03345e282970c6e282408740cd87f608a411987690abe27a447e81e7105102de000821303f902b642180fb106102ae13587610d0e320c32881dd0579016e3b18b1a806f016c01b885d10c202ac06685ed0832217c4e6803d102a142c2f588690b5a02b442983cd04460f3c18982eb147d02b63fa80cd0832273440a85ed10be142c01e80ad0bda217c2d68409016e2e8c39b82eb0cfa135c5b08858819b17b4335885f019a14242858853102a10741ce40cd90be216c0668815139a01c42f7841d0bd6168442b885305f621a2066c85f10b603345fc88690c8a0342066c85b10be035442987f5019a191419740d58bd610743678869049a191441880d10e520d9a068c7670bde00cc42b40cd819a215c0ab8bf910d216b43ea40cd8e521d5c26f861105d6060205bc5ad13ae0e3c189822310a502ce33484190c1502ae4288861006e17ac2f6886910be16b4051c7bd0001025e40a850b1545016e01b885d10c2016c04b83770bda17bc42f81010a16205204bc53706ee21442f588690c8e025c334885b015617bc0808857102a028c41883df15461d9c01940ab84b2094c05540978842035430585ed102a094c42f850b012d0256039883080b7214c42e88610bda217c284805b0cb219a404a40ad8bde215a055c815012f028c418405b90c2217442985ed10be142402d8851084200dc06a85eb0032205419588310c8e028a02dc5eb00b602562f7886910b6215c2d682fa812314dc1e684230bd2182c0c7806c807f00fc26b407b8dd61dac24e82b880eb2bec25e4073841a0002034c44f1329018e4af874c806f183401b8138809f127c5af4037859600d610980008043045c38440178bda001c2f785eb120a240c068801d07f6060c4fe400d89360a6c31740018bda003400b886f000e21cc000844f088e220443a801b83d2293a000c00110d6008400688790bd6220c2d3813b14e2213c122876913d2079c0a688168003003400d85310002108c0314001802e21bc00087f710ea1034010800710e621e42f585ef110621c4470864915ba0e7a000c00d003614c401a80df000221d201ac017000e21cc0c9884f10d600842e28073102e21e428785eb1106169c09d834d13350086006801b002e001c439886f0ef21f5c43e802d032622042278021016617ac1bb884f110621ac09f87af047e07bc3b3855b0bde01d44c680e903a900862f7884f002e21bc3fb802110ea001c439802d1102064c43c87d70f5a21c407087090e161bfc3ab80e304e1008600b800710e621bc0168881089e003400d8531084619a42f785eb0c1621c4441884f0e2620cc12880e88037006c435886d002e001c439886f10f217bc43885eb1106068c09d8096803721b400b886f000e21cc0068879003621f4016852b1102213c22780350bde037c43884370fee00dc200831b07ea1c2438686ff128a19dc41980211776205a01ac00d002e21d400080350bde10a201ac00d003621f4335852b0c160934538401b801a006c43a80010069006e006803501be1094299801a806b213c43c85ef056e005c0068037006a0084159403590da1fdc40b803510e20c6c43784010a1a1f5c3d6816f04822f6453181ad0d4e1c3408182a70925005e00b8817009e21ac4278a7110f20034136886d00321fdc05b818a809f29c443c8017102e013c43e850f109e05bc006806904da1fdc436807b083217ac12485ef1106046c43885a710e60c6c2048497068d01ee006826d009e21f443a88790bd60242034c017001a1084000826d003621d2027ca41106600342958879002e205c427816f0bde09b4438886d0032144418d87f7048200d42048bd90d761b940c2810b0661005e07f800d8bd6005c441800d005a22042f78871109e013c32282cf10ea10644e6881700b61fdc1058833049214dc43684090155016e20c89cd06ee006e00d8068809f213c006801700b621d420c8669009e14e430582510565013e006805b10ea19a400b8419109e17bc43c881702de013c055853700f6025430581a30ed2082c11c86c91066094c11b40ab90f2005c20c884f0bde21c4441886d06362eec39b867d16c221cc58684d708c2051a027c87910ee205c285801700b621d420c884f0bde21c4006804f0ed20254436831b08122eec3fb87310e72)))) (q (q (ReplayFast.packedGroup 6 0x190c073826d10a60c2c42d841900e620c40a6837f00321fd4062885905e2135c08d812d03e1001e2f58c790c1a17bc42b8aa30bda001c42a8859089e125c034885300de00240738863002214c41cf85a7029a1d9c05a883100fe09cc42d808910a1002602580350bde17ac63c85ed000e01a4429806f10ae216424b8855089e1dd455180131062005442e80090562007442d8039041a18bc0ec800d054a013c5058368803b215c42a80090a6e001c03788590cd20f3400e87f500b6021c1898393014a156c048401d80820ddc03040098a6e0ffc201885b0fea19a4020837700110056009883100d2214c29b85ef0bd631e42f6800700de215442c844f10ae00543b38b530eae01fc2018a2110b61fd406f8850802b17bc42b85eb18f2216424b8aa30bda2c6c53c85a110c2045403b805f05d6154442d8a5d069602e2009c5ef0bd631e42f6800710ae216424b8855089e008400e8850801b012c01a82b1092e113c58d862f14f20764006867f0de6004c4ca83f1127e00543844013809600d424b844f09f20c740098353015210bc2b886890ebe0d42010c04b006a01a442985370bde17ac63c85ed000e01bc42b8859092e2154227877515460adc1bb8031049a1fd442d80270562019442e8039022e008431781d90e3e029c07784bb054a28cc3ad805080cb0ddc33585370062009c12685eb18f201940b98b5317de0134317833701e2027a037c60d0c860ad4322806f10c6216c4188537006101a62f788570bd631e42f6800710b2125c42a844f0c1a1dd4551831b08021d640e289e5127e2174384870b01060bac17787570d321da421880db00d2190c15a807d10c620c4295833709da16245f740698096125c0bc86150c2229e4034407d90aa17b4003860d0bde215c55185eb18f2321415a864510b601bc429831b0c1e016c42e842505f901be322885b0c1a0ad464283770a6e0f3402d8313014901b642d88510caa194c431802d10cd01a60db857280bf19a403b81150196050a01ac0350f8d002e330800a806b00d43d4405b90ae1fd442a8859010e100c24b806880971f4c10987d680931984140404790a220544e6853904aa07fc210841d049500965f2846d0289008e572827f087100761338000802f05b42d882990e65004e2b7872b0369004663c85310022004c00e8017149e09342f781510bda009401888e10556008c60685410ed21d9c385875702ee284c58788608063108c12440258c82034c60f4023905a2444460890b101e237c469890310ce125c3c48a27062d00760098a4f0a6209340ad85ed00ee13bc276816306060be45f780230099004e2f680130022000400382cd18f201bc63781351906007441380f30b4e0a7200ec1f504260b4417f4013802214c400b85ed00ee001c00e84ee8023293c2988011024e047a008c53102aa04dc1458011045612b42fe8622802314c40aa8137051603640a5801303d214c4023821f065217bc0084013849a198c058822c802331e40688001006201bc0d180a1181a238409e80cf0ed21dac3b6876f12c21c2c3a487230d0e25a45258011004a004c223812503ea2082009c8e1150a12ec0258129020e1fd40098800808f02742be801d83ca13b4063830305f2017c566801c807b094c00383550132264415d4031978600b41624023811e0cda00fc3cb08e6074a00ec5530aae0e8c1b04009801200741008a4e803b108c2f68009003a0f041e3860b00c217ac00f800704da135c17881fd05ee31e4018820b004500c61bf8225012601340188ac703e100c63e685c0803f17ac63c8061190601842f584230bde17b4004801d0782182c00f85a101a2169c59b855110be031c276834504162ca40fb401f8bd6018416685ed003a0eb400f888b1042236416181f50a1e287a00fc0610bd60b342f785ed003a0eb40188899105a240c46981f50a1e007a018c061084617bc2f6860b0062008c01e8b2304a601842f582cd163600d40fe88550fea100c19d403d80c217ac13680b6806317ac03085ef0bda00c413680bc80630b341478b1b0ed227a4018881910a2079c44840318ece1d5c13987771709007e02d85d0801301b4004400b8ea2001a004c55b003a0f1c211860b00c217ac00485ed04b610d405b826d000e002a004c0bb007a00741e084230c1608e403085ed04b617bc00483450062007c10c807702ea07aa00fc00f017611142ad85eb008e007c1188b2f034611d4166800118f231bc05f80ab055d00262f680bb078e17ac03e80490b7a002406b830f0262020203ec0bb001e0be417b8047003e2cbc11840498bda012406a81e9040d01261e083c700fa09b403b80070092120a03ec595010216ec1b081be803b108c036801c80c319a429b806100db06645274061879a19a429b8423003b00f42f685ef00d9005e03e83d5002e033403e801718f202bc030801d0312028c428406187aa14c42f680df000e17bc08988d7118a018200ecc79190601f41ea8017015e03742f682cd000e007406188d881bb17b40a68007107a236c070888a819b054446f407d80fa09b4460407d8a6201f406680df18f209b406e40e18c860a5c19f899f0c59037664180af1176221c2af80a2819b09b445a407d98f2320c057826d02a2230445988bb0abe063200bcc79002e122c22380dd0bda2e24030cc830c92) (q (ReplayFast.packedGroup 5 0x2443180370bd631e432285ef02ae17b41338851002e293c00a827b1522155a00bc071139a09540ff85b7083a00a200ac5eb18f2293c1b6827b049a1f2c11585a105cd003e007800d10ba001c00488630bd631e4009885b0c8a18342f78857154600542d0874d0ed21d9c4f487570632214c20e80170032008a00bc0010096001c006801d002e00244318037002a153c1af85ef10ae21742d08aa30026216c2f58c790e9a1da44f4831910a6019c3b687230ece1d5c2db864502ae1dd42f6820d04de116c4188093013600f402687f502b2101c0a48167005e140c0bf831f008e04a45718074803b001c0048863001a00542f7885710ba1684551801310b617ac63c874d0ed227a418c8853083a1d9c3ab86450c1a0066222861500020b4c10686cf049a20c200ac015001a001c0048863006e154c2a8835906be00640268ac7037606f44c38093149d0066003800910c6003401b80150aa211b4499801787d60f9c20e8af4802b0034003800910c600dc2ad8a91000217ac63c80130bde055c003826310a209ec527400f800e0024431800d006e16d400a817b0a3e18e41ae857908da110421c805306e60fac2ac841d001e2c7a00ac04b006a001c0048863001a00dc2da83870bd631e4009885b0c8a17bc0ab885710b2112400a87cb0aa203642ad8b7d0eaa258434a897903b210c41308079020a1ab200ac0350096004c42d8859089217bc006838710ba17ac63c864502ae215c3ba834b085e02a434c86890ade1d9c3af897906120002006c5ef0026055c42d800910c6001c2f58c7910ae2a8c2f6826d10a6101400a886100ee00340bd85b510b215445b0844906962dcc384400d8bda005443080770012218c08a800704da214c295801310b617bc42b8aa30bd631e44e28017149e053400682c9013611b413d81af0bf60f9a00bc40510b21dc45b085a100c50056025801310b617bc42b800704da214c2028aa306360024431852b0bd631e432281570eea16b401982fb0ed21d9c3b685110e1627a43ab873b0e4620540ae83150a060ecc0a68859106200941068a8f04f21a5c02286c30de605042a6836506960e1c0114013812a00244318669000e10642f58c790bde215c551837f039e1fd400680371522004c2828537007e214c42c8409092e2d843ea87090b421a643e58af30696257422c4013809600d40048863000e10641bf800d006e2a4442e8669039e1fd425985eb18f218342f78857154617b4059824904a20ad44288091003e025c40a8853009a005c18d840902be168406084fb01fa1cdc4a2807a801b14ac2c583848013001c30685ef10ae2a8c2f58c790b8a) (ReplayFast.packedGroup 3 0x86c02a4009800e219c01685ef10ae17ac63c8859092e17b40008b930ece1a643b4870b10c62a8c259815d0192214c006885d001220c4007885507fe010a007c00710ce00b455185ef001e1074144839714c225ba007c41d00d5003642c85ef10ae001c433802d0bd631e424b85ed17261da43858aa302ba214c259876d0e461c041368531002221540a6837d00750026431877510ba064402580350b4e0e7c3b4876b145227a4107874901ea04741088a3d125d001e2f788570bd631e4009885b02ae191400788590892001c1a5842f0d321a243b3875f12f2185412e8000800f0004009885b001e2164224800d000e))) (q (ReplayFast.packedGroup 2 0x23412140038bd631e40038867005a218c001802b0c92216c142829f0109000e004885b000e219c00d80010f32012c01a800710ce00b44318aa30bde215c2f58c7910b2217405685ed0322002442d849700022e4c3b786870ed61d243b489e91452169c3ba804901aa015c430885510a20b5c0be808b0006) (q (ReplayFast.packedGroup 1 0x218c2d38001000600140fd811f001611ac3a8806d14da17e42fd876f01da016434382e50012049c007877b0c75002600081fb05ae01b4016883100ba) (ReplayFast.packedGroup 0 0x32b8001042617ac63c85ef0bda2a8c0038867005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866955 : (runProg 6 (evenMask 217) (s1866955,get4 s1866955 0) p1866955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h25 h60 h91 h93 h123
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u89 := (R u25 Z1216 25)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u25 Z2918 25) 57)
  have u59 := (R u57 (R u25 Z2922 25) 57)
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866955 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4023,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1210,Z2225,(R u123 Z3087 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4088 u93 93),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1519,Z2377,Z3333⟩,⟨⟨(R u7 Z691 7),(R Z4155 u60 60),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1730,(R Z2619 u59 59),Z3710⟩,⟨Z952,(R u70 Z1950 70),Z2786,Z3916⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4039,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u25 Z1274 25),Z2265,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z472,Z4105,Z472,Z472⟩,Z1550,Z2409,Z3386⟩,⟨Z746,Z1768,Z2678,Z3760⟩,⟨Z1034,(R u71 Z1999 71),Z2806,Z3936⟩⟩,⟨⟨⟨Z190,Z4056,Z190,Z190⟩,Z1383,(R (R Z2327 u105 105) u125 125),Z3264⟩,⟨⟨Z577,Z4121,Z577,Z577⟩,Z1611,Z2463,Z3521⟩,⟨(R u1 Z804 1),Z1847,Z2697,Z3823⟩,⟨(R u70 Z1095 70),Z2042,Z2857,Z3970⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4072 u91 91),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u25 Z1440 25),Z2356,Z3302⟩,⟨⟨(R u6 Z647 6),Z4139,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1661 u41 41) u49 49),(R (R Z2563 u49 49) u58 58),Z3623⟩,⟨Z886,(R Z1900 u69 69),Z2758,Z3879⟩,⟨(R u71 Z1146 71),Z2158,Z2907,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4027,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1215,Z2232,Z3098⟩,⟨⟨Z442,Z4092,Z442,Z442⟩,Z1525,Z2383,Z3341⟩,⟨⟨(R u7 Z706 7),(R Z4159 u60 60),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1741,Z2650,Z3718⟩,⟨Z984,(R u7 Z1962 7),Z2791,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4043,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1316 u89 89),Z2271,Z3219⟩,⟨⟨Z484,Z4109,Z484,Z484⟩,Z1569,Z2419,Z3439⟩,⟨Z758,Z1799,Z2682,Z3776⟩,⟨(R (R Z1055 u69 69) u93 93),(R u71 Z2004 71),Z2812,(R Z3949 u91 91)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4060 u60 60),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1412,Z2332,Z3272⟩,⟨⟨Z590,Z4125,Z590,Z590⟩,Z1617,Z2467,Z3575⟩,⟨(R (R Z840 u89 89) u113 113),Z1851,(R (R Z2721 u49 49) u61 61),Z3829⟩,⟨(R u70 Z1102 70),Z2049,Z2863,(R Z3974 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4076 u91 91),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1483,Z2360,Z3307⟩,⟨⟨(R u70 Z661 70),Z4143,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1687 u105 105) u113 113),Z2583,Z3654⟩,⟨Z902,(R u6 Z1920 6),Z2766,Z3883⟩,⟨(R u71 Z1155 71),(R (R Z2167 u105 105) u122 122),Z2911,Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4031,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 (R u25 Z1226 25) 57),Z2252,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z454,Z4096,Z454,Z454⟩,Z1534,Z2389,Z3373⟩,⟨⟨(R u71 Z721 71),Z4163,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1745,Z2657,Z3724⟩,⟨Z999,(R u7 Z1971 7),Z2796,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4048 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2299 u41 41) u61 61),(R Z3235 u61 61)⟩,⟨⟨(R Z526 u91 91),Z4113,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1583 u91 91) u93 93),Z2434,Z3446⟩,⟨Z781,Z1823,Z2687,Z3786⟩,⟨(R u6 Z1069 6),Z2019,Z2824,Z3956⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4064 u91 91),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1416,Z2336,Z3279⟩,⟨⟨Z613,(R Z4129 u60 60),Z613,Z613⟩,Z1634,Z2479,Z3603⟩,⟨Z860,(R Z1874 u5 5),(R (R Z2747 u113 113) u125 125),Z3866⟩,⟨(R u7 Z1116 7),Z2060,Z2884,Z3984⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4080 u93 93),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1491,Z2365,Z3313⟩,⟨⟨(R u70 Z670 70),Z4147,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1705,(R Z2590 u113 113),Z3665⟩,⟨Z913,(R u70 Z1935 70),Z2771,Z3904⟩,⟨Z1172,(R (R Z2191 u41 41) u59 59),(R u123 (R u121 Z3036 121) 123),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4035,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u57 (R u25 Z1234 25) 57),Z2261,Z3198⟩,⟨⟨Z463,Z4100,Z463,Z463⟩,Z1543,Z2396,Z3380⟩,⟨⟨(R u71 Z729 71),Z4167,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1752,Z2666,Z3739⟩,⟨Z1004,(R u71 Z1988 71),Z2802,Z3932⟩⟩,⟨⟨⟨Z163,Z4052,Z163,Z163⟩,Z1375,(R (R Z2323 u105 105) u125 125),Z3247⟩,⟨⟨Z566,Z4117,Z566,Z566⟩,Z1589,Z2456,Z3501⟩,⟨Z789,Z1836,Z2691,Z3792⟩,⟨(R u70 Z1086 70),Z2028,Z2840,Z3964⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4068 u91 91),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1421,Z2343,Z3295⟩,⟨⟨Z633,Z4134,Z633,Z633⟩,Z1638,Z2485,Z3615⟩,⟨Z876,Z1886,(R (R Z2752 u113 113) u125 125),Z3875⟩,⟨(R u7 Z1130 7),(R (R Z2140 u41 41) u58 58),Z2902,(R Z3988 u93 93)⟩⟩,⟨⟨⟨(R u25 (R u1 Z385 1) 25),(R Z4084 u93 93),(R u25 (R u1 Z385 1) 25),(R u25 (R u1 Z385 1) 25)⟩,Z1499,Z2369,Z3319⟩,⟨⟨(R u70 Z677 70),Z4151,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1722,Z2600,Z3692⟩,⟨(R Z948 u91 91),(R u70 Z1944 70),Z2782,(R Z3911 u93 93)⟩,⟨Z1191,(R (R Z2196 u41 41) u59 59),(R u123 Z3083 123),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4024,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1212,Z2227,(R u123 Z3088 123)⟩,⟨⟨Z421,(R Z4089 u93 93),Z421,Z421⟩,Z1520,Z2380,Z3335⟩,⟨⟨(R u7 Z694 7),Z4156,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1731,(R (R Z2620 u49 49) u59 59),Z3712⟩,⟨Z972,(R u70 Z1951 70),Z2787,Z3917⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4040,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u25 Z1275 25),Z2266,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z474,Z4106,Z474,Z474⟩,Z1553,Z2410,Z3390⟩,⟨Z749,Z1773,Z2679,Z3762⟩,⟨Z1037,(R u71 Z2000 71),Z2807,Z3938⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4057,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1386,(R (R Z2328 u105 105) u125 125),Z3266⟩,⟨⟨Z578,Z4122,Z578,Z578⟩,Z1612,Z2464,Z3524⟩,⟨(R u25 (R u1 Z806 1) 25),Z1848,Z2698,Z3826⟩,⟨(R u70 Z1097 70),Z2043,Z2858,Z3971⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4073 u91 91),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1452 u61 61),Z2357,Z3303⟩,⟨⟨(R u6 Z648 6),Z4140,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u65 Z1670 65),(R (R Z2565 u49 49) u58 58),Z3651⟩,⟨Z889,(R Z1901 u69 69),Z2762,Z3880⟩,⟨(R u71 Z1150 71),Z2161,Z2908,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u25 Z1220 25) 57),Z2234,(R Z3104 u122 122)⟩,⟨⟨Z450,Z4093,Z450,Z450⟩,Z1526,Z2385,Z3352⟩,⟨⟨(R u71 Z714 71),Z4160,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1742,Z2651,Z3719⟩,⟨Z986,(R u7 Z1965 7),Z2792,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4044,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1317 u89 89) u122 122),Z2276,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z490,(R Z4110 u60 60),Z490,Z490⟩,Z1570,Z2421,Z3441⟩,⟨Z760,Z1800,Z2684,Z3778⟩,⟨(R (R Z1056 u69 69) u93 93),Z2005,Z2813,(R Z3950 u91 91)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4061,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1413,Z2333,Z3273⟩,⟨⟨Z599,Z4126,Z599,Z599⟩,Z1618,Z2468,Z3579⟩,⟨Z845,Z1852,(R (R Z2722 u49 49) u61 61),Z3830⟩,⟨(R u70 Z1103 70),Z2051,Z2880,Z3976⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4077 u93 93),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1485,Z2361,Z3308⟩,⟨⟨(R u70 Z664 70),(R Z4144 u60 60),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1693,Z2586,Z3658⟩,⟨Z903,(R u6 Z1921 6),Z2767,Z3884⟩,⟨(R u71 Z1156 71),(R (R Z2168 u105 105) u122 122),(R u123 (R u121 Z3026 121) 123),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4032,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u57 (R u25 Z1229 25) 57),Z2253,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z457,Z4097,Z457,Z457⟩,Z1535,Z2390,Z3375⟩,⟨⟨(R u71 Z723 71),Z4164,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1746,Z2659,Z3733⟩,⟨Z1001,(R u7 Z1973 7),Z2797,Z3929⟩⟩,⟨⟨⟨Z141,(R Z4049 u93 93),Z141,Z141⟩,Z1330,(R (R Z2301 u41 41) u61 61),(R Z3236 u59 59)⟩,⟨⟨Z527,Z4114,Z527,Z527⟩,(R Z1584 u93 93),Z2435,Z3472⟩,⟨Z784,Z1824,Z2688,Z3787⟩,⟨(R u6 Z1071 6),Z2022,Z2833,Z3957⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4065 u91 91),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1417,Z2340,Z3280⟩,⟨⟨Z619,Z4130,Z619,Z619⟩,Z1635,Z2482,Z3610⟩,⟨Z863,(R Z1875 u5 5),(R (R Z2748 u113 113) u125 125),Z3868⟩,⟨(R u7 Z1118 7),Z2061,Z2885,(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z4081 u93 93),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1494,Z2366,Z3314⟩,⟨⟨(R u70 Z673 70),Z4148,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1707,(R (R Z2591 u113 113) u122 122),Z3670⟩,⟨Z916,(R u70 Z1938 70),Z2776,Z3908⟩,⟨Z1178,(R (R Z2193 u41 41) u59 59),(R u123 (R u121 Z3037 121) 123),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4036,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u57 (R u25 Z1235 25) 57),Z2262,Z3199⟩,⟨⟨Z466,Z4101,Z466,Z466⟩,Z1544,Z2398,Z3382⟩,⟨(R u71 Z730 71),Z1754,Z2674,Z3756⟩,⟨Z1013,(R u71 Z1993 71),Z2803,(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z187,Z4053,Z187,Z187⟩,Z1377,(R Z2324 u105 105),(R u123 Z3255 123)⟩,⟨⟨Z569,Z4118,Z569,Z569⟩,Z1595,Z2458,Z3508⟩,⟨Z790,Z1837,Z2692,Z3803⟩,⟨(R u70 Z1089 70),Z2033,Z2846,Z3966⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4069 u91 91),(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1422 u91 91),Z2345,Z3299⟩,⟨⟨(R u6 Z638 6),Z4135,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1639,Z2486,Z3616⟩,⟨Z880,Z1889,Z2753,Z3876⟩,⟨(R u71 Z1139 71),(R (R Z2141 u41 41) u58 58),Z2904,Z3989⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z4085 u93 93),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1500,Z2371,Z3320⟩,⟨⟨(R u70 Z679 70),Z4152,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1724,(R (R Z2615 u49 49) u59 59),Z3696⟩,⟨(R Z949 u91 91),(R u70 Z1946 70),Z2783,(R Z3912 u93 93)⟩,⟨Z1198,(R Z2218 u105 105),(R u123 Z3084 123),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4025,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1213,Z2228,Z3095⟩,⟨⟨Z434,Z4090,Z434,Z434⟩,Z1522,Z2381,Z3337⟩,⟨⟨(R u7 Z700 7),Z4157,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1733,Z2647,Z3713⟩,⟨Z975,Z1952,Z2788,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4041,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1309,Z2268,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z478,Z4107,Z478,Z478⟩,Z1555,Z2411,Z3417⟩,⟨Z752,Z1797,Z2680,Z3763⟩,⟨(R (R Z1051 u69 69) u93 93),(R u71 Z2002 71),Z2808,Z3944⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4058,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1387,Z2329,Z3267⟩,⟨⟨Z579,Z4123,Z579,Z579⟩,Z1614,Z2465,Z3546⟩,⟨(R u65 Z821 65),Z1849,Z2700,Z3827⟩,⟨(R u70 Z1099 70),Z2045,Z2859,Z3972⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z4074 u60 60) u91 91),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1481,Z2358,Z3304⟩,⟨⟨(R u6 Z650 6),Z4141,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u65 Z1673 65),Z2579,Z3652⟩,⟨Z894,(R u6 Z1915 6),Z2764,Z3881⟩,⟨(R u71 Z1152 71),(R (R Z2164 u105 105) u122 122),Z2909,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4029 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 (R u25 Z1223 25) 57),Z2236,Z3158⟩,⟨⟨Z451,Z4094,Z451,Z451⟩,(R Z1528 u93 93),Z2387,Z3353⟩,⟨⟨(R u71 Z717 71),Z4161,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1743,Z2653,Z3721⟩,⟨Z989,(R u7 Z1967 7),Z2793,Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4046,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1318 u89 89) u122 122),Z2278,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z493,Z4111,Z493,Z493⟩,(R (R Z1581 u91 91) u93 93),Z2422,Z3443⟩,⟨Z769,Z1814,Z2685,Z3780⟩,⟨Z1057,Z2011,Z2817,(R Z3951 u93 93)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4062,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1414,Z2334,Z3274⟩,⟨⟨(R Z601 u5 5),Z4127,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1620,Z2470,Z3589⟩,⟨Z854,Z1860,(R (R Z2726 u49 49) u61 61),Z3854⟩,⟨Z1105,Z2054,Z2881,Z3978⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4078 u93 93),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1488,Z2362,Z3309⟩,⟨⟨(R u70 Z667 70),Z4145,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1701,(R (R Z2588 u113 113) u122 122),Z3660⟩,⟨Z905,(R u6 Z1923 6),Z2768,Z3885⟩,⟨Z1158,Z2175,(R u123 (R u121 Z3027 121) 123),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4033 u91 91),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u57 (R u25 Z1231 25) 57),Z2255,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z459,Z4098,Z459,Z459⟩,Z1538,Z2392,Z3376⟩,⟨⟨(R u71 Z726 71),(R Z4165 u60 60),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1748,Z2660,Z3735⟩,⟨Z1002,(R u7 Z1974 7),Z2800,Z3930⟩⟩,⟨⟨⟨Z161,Z4050,Z161,Z161⟩,(R u25 Z1333 25),Z2304,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z528,Z4115,Z528,Z528⟩,(R (R Z1586 u91 91) u93 93),Z2437,Z3491⟩,⟨Z786,Z1825,Z2689,Z3789⟩,⟨(R u6 Z1074 6),Z2023,Z2835,Z3959⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4066 u91 91),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1419,Z2341,Z3284⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z4131,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1636,Z2483,Z3613⟩,⟨Z866,(R Z1876 u5 5),(R Z2750 u125 125),Z3873⟩,⟨(R u7 Z1122 7),Z2117,Z2892,(R Z3986 u91 91)⟩⟩,⟨⟨⟨(R u25 (R u1 Z376 1) 25),(R Z4082 u93 93),(R u25 (R u1 Z376 1) 25),(R u25 (R u1 Z376 1) 25)⟩,Z1496,Z2367,Z3317⟩,⟨⟨(R u70 Z674 70),Z4149,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1710,(R (R Z2592 u113 113) u122 122),Z3689⟩,⟨Z919,(R u70 Z1940 70),Z2780,(R Z3909 u91 91)⟩,⟨Z1181,(R (R Z2194 u41 41) u59 59),(R u123 (R u121 Z3039 121) 123),(R Z4017 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4037,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1269,Z2263,Z3200⟩,⟨⟨Z469,Z4102,Z469,Z469⟩,Z1547,Z2399,Z3384⟩,⟨(R u71 Z732 71),Z1760,Z2675,Z3758⟩,⟨Z1022,(R u71 Z1994 71),Z2804,(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z188,Z4054,Z188,Z188⟩,Z1380,(R (R Z2325 u105 105) u125 125),(R u123 Z3256 123)⟩,⟨⟨Z574,Z4119,Z574,Z574⟩,Z1609,Z2460,Z3512⟩,⟨Z791,Z1839,Z2693,Z3806⟩,⟨(R u70 Z1091 70),Z2034,Z2853,Z3968⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4070 u91 91),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u25 Z1429 25),Z2346,Z3300⟩,⟨⟨(R u6 Z641 6),Z4136,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u1 Z1644 1),Z2487,Z3619⟩,⟨Z882,Z1892,Z2754,Z3877⟩,⟨(R u71 Z1142 71),(R Z2143 u58 58),Z2905,Z3991⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z4086 u93 93),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1502,Z2372,Z3321⟩,⟨⟨Z686,Z4153,Z686,Z686⟩,Z1725,(R (R Z2616 u49 49) u59 59),Z3707⟩,⟨(R Z950 u91 91),(R u70 Z1947 70),Z2784,Z3913⟩,⟨Z1204,Z2223,(R u123 Z3085 123),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4026,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1214,Z2230,Z3096⟩,⟨⟨Z437,Z4091,Z437,Z437⟩,Z1523,Z2382,Z3339⟩,⟨⟨(R u7 Z703 7),Z4158,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1736,Z2648,Z3716⟩,⟨Z976,Z1958,Z2790,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4042,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1312,Z2269,Z3211⟩,⟨⟨Z481,Z4108,Z481,Z481⟩,Z1558,Z2412,Z3432⟩,⟨Z755,Z1798,Z2681,Z3775⟩,⟨(R (R Z1054 u69 69) u93 93),(R u71 Z2003 71),Z2811,Z3948⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4059,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1392,Z2330,Z3268⟩,⟨⟨Z580,Z4124,Z580,Z580⟩,Z1616,Z2466,Z3550⟩,⟨(R u65 Z824 65),Z1850,Z2703,Z3828⟩,⟨(R u70 Z1100 70),Z2048,Z2861,(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4075 u91 91),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1482,Z2359,Z3306⟩,⟨⟨(R u6 Z653 6),Z4142,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u65 Z1679 65),Z2580,Z3653⟩,⟨Z898,(R u6 Z1918 6),Z2765,Z3882⟩,⟨(R u71 Z1153 71),(R (R Z2166 u105 105) u122 122),Z2910,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4030,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 (R u25 Z1225 25) 57),Z2238,Z3172⟩,⟨⟨Z453,Z4095,Z453,Z453⟩,(R Z1531 u93 93),Z2388,Z3372⟩,⟨⟨(R u71 Z720 71),(R Z4162 u60 60),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1744,Z2654,Z3722⟩,⟨Z994,(R u7 Z1968 7),Z2794,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4047,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2297 u41 41) u61 61),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R Z525 u91 91),Z4112,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R Z1582 u91 91) u93 93),Z2433,Z3445⟩,⟨Z778,Z1820,Z2686,Z3784⟩,⟨(R u6 Z1060 6),Z2016,Z2823,(R Z3952 u93 93)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z4063 u91 91) u93 93),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1415,Z2335,Z3278⟩,⟨⟨Z610,Z4128,Z610,Z610⟩,Z1622,Z2471,Z3602⟩,⟨Z858,Z1869,Z2742,Z3861⟩,⟨(R u7 Z1113 7),Z2059,Z2883,Z3980⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4079 u93 93),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1490,Z2363,Z3310⟩,⟨⟨(R u70 Z668 70),Z4146,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1704,(R (R Z2589 u113 113) u122 122),Z3661⟩,⟨Z907,(R u6 Z1924 6),Z2770,Z3886⟩,⟨Z1163,Z2179,(R u123 (R u121 Z3028 121) 123),(R Z4009 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4034 u93 93),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u57 (R u25 Z1232 25) 57),Z2260,(R Z3182 u61 61)⟩,⟨⟨Z460,(R Z4099 u60 60),Z460,Z460⟩,Z1541,Z2394,Z3378⟩,⟨⟨(R u71 Z727 71),(R Z4166 u60 60),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1749,Z2663,Z3737⟩,⟨Z1003,(R u7 Z1976 7),Z2801,Z3931⟩⟩,⟨⟨⟨Z162,Z4051,Z162,Z162⟩,(R Z1347 u59 59),Z2311,(R u123 Z3244 123)⟩,⟨⟨Z552,Z4116,Z552,Z552⟩,Z1587,Z2450,Z3495⟩,⟨Z787,Z1828,Z2690,Z3791⟩,⟨(R u6 Z1077 6),Z2025,Z2836,Z3960⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4067 u91 91),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1420,Z2342,Z3294⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z4132,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,Z1637,Z2484,Z3614⟩,⟨Z873,Z1880,(R (R Z2751 u113 113) u125 125),Z3874⟩,⟨(R u7 Z1127 7),(R (R Z2138 u41 41) u58 58),Z2898,(R Z3987 u93 93)⟩⟩,⟨⟨⟨(R u25 (R u1 Z382 1) 25),(R Z4083 u93 93),(R u25 (R u1 Z382 1) 25),(R u25 (R u1 Z382 1) 25)⟩,Z1497,Z2368,Z3318⟩,⟨⟨(R u70 Z676 70),(R Z4150 u60 60),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1721,Z2594,Z3690⟩,⟨Z925,(R u70 Z1941 70),Z2781,(R Z3910 u91 91)⟩,⟨Z1184,(R Z2195 u59 59),(R u123 (R Z3050 u91 91) 123),(R Z4018 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4038,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u25 Z1271 25),Z2264,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z471,Z4103,Z471,Z471⟩,Z1549,Z2401,Z3385⟩,⟨Z739,Z1763,Z2676,Z3759⟩,⟨(R Z1025 u5 5),(R u71 Z1997 71),Z2805,Z3935⟩⟩,⟨⟨⟨Z189,Z4055,Z189,Z189⟩,Z1381,(R Z2326 u125 125),Z3257⟩,⟨⟨Z575,(R Z4120 u60 60),Z575,Z575⟩,Z1610,Z2461,Z3515⟩,⟨(R u1 Z795 1),Z1846,Z2696,Z3817⟩,⟨(R u70 Z1093 70),Z2035,Z2854,Z3969⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4071 u91 91),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1430,Z2348,Z3301⟩,⟨⟨(R u6 Z644 6),Z4138,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u1 Z1647 1),(R (R Z2562 u49 49) u58 58),Z3620⟩,⟨Z884,Z1895,Z2755,Z3878⟩,⟨(R u71 Z1144 71),Z2154,Z2906,Z3993⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4087 u60 60) u93 93),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1518,Z2374,Z3328⟩,⟨⟨(R u7 Z688 7),Z4154,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1727,(R (R Z2618 u49 49) u59 59),Z3708⟩,⟨Z951,(R u70 Z1949 70),Z2785,Z3915⟩,⟨Z1207,Z2224,(R u123 Z3086 123),Z4022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866955 ok1866955)
