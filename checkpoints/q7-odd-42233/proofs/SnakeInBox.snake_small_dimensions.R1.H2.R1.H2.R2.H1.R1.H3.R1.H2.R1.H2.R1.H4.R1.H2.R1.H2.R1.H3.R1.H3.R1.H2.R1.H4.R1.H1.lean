import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s1691683 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1744981) (lf 3473749) (lf 9518817198302440767492)) (node (lf 6715326495144419672198) (lf 52232909938767) (lf 13422878792) (lf 6715326495144419672198)) (node (lf 1499317) (lf 68727060930667) (lf 1499317) (lf 1499317)) (node (lf 1564831) (lf 8389615707) (lf 1564831) (lf 1564831))) (node (node (lf 1237127) (lf 122060287959238) (lf 3441009) (lf 1237127)) (node (lf 14832345237) (lf 7181475939) (lf 14362484822) (lf 14832345237)) (node (lf 1499191) (lf 1957999) (lf 1499191) (lf 1499191)) (node (lf 55530505183301) (lf 1818814) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 1302663) (lf 119311441764505) (lf 3391869) (lf 1302663)) (node (lf 55528894308389) (lf 16040927431) (lf 55528894308389) (lf 55528894308389)) (node (lf 66524279021593) (lf 974965) (lf 66524279021593) (lf 66524279021593)) (node (lf 8560262138234951729288) (lf 3514795) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 29139004497941) (lf 104576584825608357357961290) (lf 14228168788) (lf 29139004497941)) (node (lf 8560081976655523119240) (lf 16712016101) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1531963) (lf 7852433461) (lf 1531963) (lf 1531963)) (node (lf 14027432133) (lf 3375413) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 1204359) (lf 102762974708232082422267924) (lf 3408215) (lf 1204359)) (node (lf 84628054252196339615170568) (lf 1827031) (lf 15301927012) (lf 84628054252196339615170568)) (node (lf 1532087) (lf 68727060930605) (lf 1532087) (lf 1532087)) (node (lf 104466222547104) (lf 68726792364093) (lf 104466222547104) (lf 104466222547104))) (node (node (lf 9887797121271134814212) (lf 1777753) (lf 3391859) (lf 9887797121271134814212)) (node (lf 14966579351) (lf 1876069) (lf 16107315312) (lf 14966579351)) (node (lf 12819308727) (lf 16175194287) (lf 12819308727) (lf 12819308727)) (node (lf 7822338331541218279556) (lf 70926889590897) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 1187977) (lf 136903762043081) (lf 1105925) (lf 1187977)) (node (lf 30239724216359) (lf 15973531814) (lf 30239724216359) (lf 30239724216359)) (node (lf 12416639145) (lf 1007699) (lf 12416639145) (lf 12416639145)) (node (lf 58829979623499) (lf 3195149) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 83418980840616371454885892) (lf 122060489179290) (lf 15704563818) (lf 83418980840616371454885892)) (node (lf 1400875) (lf 16175145161) (lf 1400875) (lf 1400875)) (node (lf 68723570860085) (lf 2039929) (lf 68723570860085) (lf 68723570860085)) (node (lf 6375989319) (lf 3522869) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 873787397950718084) (lf 120960776315028) (lf 3391835) (lf 873787397950718084)) (node (lf 7969822186296669536392) (lf 14967038159) (lf 16912539772) (lf 7969822186296669536392)) (node (lf 11363464596172608667668) (lf 139104127639725) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5033746499) (lf 114852675792889672121417788) (lf 5033746499) (lf 5033746499))) (node (node (lf 1286277) (lf 66526426882121) (lf 3408249) (lf 1286277)) (node (lf 2617548835) (lf 107598678076773038304280612) (lf 2617548835) (lf 2617548835)) (node (lf 31339772813337) (lf 1974385) (lf 31339772813337) (lf 31339772813337)) (node (lf 14430052551) (lf 3219847) (lf 14430052551) (lf 14430052551))) (node (node (lf 1543675923) (lf 14564368537) (lf 1089553) (lf 1543675923)) (node (lf 1384489) (lf 62129454227497) (lf 1384489) (lf 1384489)) (node (lf 136901614297241) (lf 8121131109) (lf 136901614297241) (lf 136901614297241)) (node (lf 1053962173398221003) (lf 3326223) (lf 1053962173398221003) (lf 1053962173398221003))) (node (node (lf 1237015) (lf 68725718556749) (lf 1187847) (lf 1237015)) (node (lf 15906218149) (lf 15638012073) (lf 15906218149) (lf 15906218149)) (node (lf 16980091037) (lf 113643491687329514818043960) (lf 16980091037) (lf 16980091037)) (node (lf 5839167571) (lf 3522871) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 1351813) (lf 103367511432038939215151174) (lf 3391845) (lf 1351813)) (node (lf 4093878299) (lf 14967054497) (lf 12215001142) (lf 4093878299)) (node (lf 11363716799950764670996) (lf 139104127590573) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1613893) (lf 16980345020) (lf 1613893) (lf 1613893))) (node (node (lf 9961593105864873607174) (lf 48933972287513) (lf 3506553) (lf 9961593105864873607174)) (node (lf 29139809902627) (lf 129757943210180) (lf 29139809902627) (lf 29139809902627)) (node (lf 66524279136281) (lf 111225898279994892218925104) (lf 66524279136281) (lf 66524279136281)) (node (lf 40136939708425) (lf 3350935) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 1220629) (lf 14564270233) (lf 12080685108) (lf 1220629)) (node (lf 89464347826477860678582280) (lf 66528037642313) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 136901614280857) (lf 8389566549) (lf 136901614280857) (lf 136901614280857)) (node (lf 6241755205) (lf 3178785) (lf 6241755205) (lf 6241755205))) (node (node (lf 47832447049751) (lf 16980353229) (lf 11275395112) (lf 47832447049751)) (node (lf 16040452263) (lf 130857723322570) (lf 16040452263) (lf 16040452263)) (node (lf 12819325111) (lf 16712007896) (lf 12819325111) (lf 12819325111)) (node (lf 5839151171) (lf 3162443) (lf 5839151171) (lf 5839151171))))) (node (node (node (node (lf 1204357) (lf 102762974726248130400632900) (lf 3490133) (lf 1204357)) (node (lf 7895918115861830975622) (lf 52232909938719) (lf 14228185172) (lf 7895918115861830975622)) (node (lf 1532085) (lf 68726792478821) (lf 1532085) (lf 1532085)) (node (lf 12819292335) (lf 8389615675) (lf 12819292335) (lf 12819292335))) (node (node (lf 1368199) (lf 122060287959190) (lf 3457393) (lf 1368199)) (node (lf 4228128799) (lf 6778806339) (lf 14630920282) (lf 4228128799)) (node (lf 11437512784544570728486) (lf 16175194347) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 55531042054213) (lf 15973728446) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1433735) (lf 14564384969) (lf 3416479) (lf 1433735)) (node (lf 125906229469349) (lf 15973810374) (lf 125906229469349) (lf 125906229469349)) (node (lf 12416639157) (lf 958563) (lf 12416639157) (lf 12416639157)) (node (lf 8560262142083443769480) (lf 3547567) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 46731190542357) (lf 104576584825608357357961242) (lf 14362386518) (lf 46731190542357)) (node (lf 8560118005452542083208) (lf 15638241481) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 11585104751533025091626) (lf 8121147479) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14832738501) (lf 3391797) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 1335431) (lf 102762974726248130400518164) (lf 3490135) (lf 1335431)) (node (lf 84628054252200188107210760) (lf 1827023) (lf 15704580202) (lf 84628054252200188107210760)) (node (lf 1499299) (lf 139104396091627) (lf 1499299) (lf 1499299)) (node (lf 104465954111648) (lf 114852675792889672658419804) (lf 104465954111648) (lf 104465954111648))) (node (node (lf 1286289) (lf 48934106603593) (lf 3473779) (lf 1286289)) (node (lf 14966841503) (lf 57731139018789) (lf 16644186232) (lf 14966841503)) (node (lf 12819292311) (lf 1958123) (lf 12819292311) (lf 12819292311)) (node (lf 1630279) (lf 3162371) (lf 1630279) (lf 1630279))) (node (node (lf 1319057) (lf 136903762043033) (lf 1089543) (lf 1319057)) (node (lf 10846892702916925472774) (lf 1908841) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12416639129) (lf 811091) (lf 12416639129) (lf 12416639129)) (node (lf 12175328513094859710530) (lf 3244301) (lf 12175328513094859710530) (lf 12175328513094859710530))) (node (node (lf 117110136316053) (lf 1810525) (lf 16107217008) (lf 117110136316053)) (node (lf 3288703013) (lf 16175145129) (lf 3288703013) (lf 3288703013)) (node (lf 16980091067) (lf 113643749955258445950943320) (lf 16980091067) (lf 16980091067)) (node (lf 16040845519) (lf 3359031) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 1089541) (lf 118761551593620) (lf 3342687) (lf 1089541)) (node (lf 7969822190145161576584) (lf 14967038111) (lf 10201735192) (lf 7969822190145161576584)) (node (lf 11363716799950966136868) (lf 139104396091621) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6644392003) (lf 114852565098911132447113276) (lf 6644392003) (lf 6644392003))) (node (node (lf 1417373) (lf 48934106505241) (lf 3424633) (lf 1417373)) (node (lf 6644097059) (lf 107598382910851810972958756) (lf 6644097059) (lf 6644097059)) (node (lf 66524279136309) (lf 62129722499121) (lf 66524279136309) (lf 66524279136309)) (node (lf 14430036163) (lf 3227907) (lf 14430036163) (lf 14430036163))) (node (node (lf 1812127763) (lf 119311307448473) (lf 1187973) (lf 1812127763)) (node (lf 31338833174565) (lf 66527500738633) (lf 31338833174565) (lf 31338833174565)) (node (lf 12416622761) (lf 8121131093) (lf 12416622761) (lf 12416622761)) (node (lf 7315497035) (lf 3178773) (lf 7315497035) (lf 7315497035))) (node (node (lf 47830433718291) (lf 14832853205) (lf 1105937) (lf 47830433718291)) (node (lf 7449485359) (lf 136905372803273) (lf 7449485359) (lf 7449485359)) (node (lf 139100905971869) (lf 113643749955258445145505848) (lf 139100905971869) (lf 139100905971869)) (node (lf 6107603027) (lf 3359035) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 1613957) (lf 103367511432038939215151126) (lf 3457381) (lf 1613957)) (node (lf 2214830101) (lf 122060556337312) (lf 12483436602) (lf 2214830101)) (node (lf 12685090997) (lf 8855504637150434525356) (lf 12685090997) (lf 12685090997)) (node (lf 46734143692867) (lf 16040845503) (lf 46734143692867) (lf 46734143692867))) (node (node (lf 1302673) (lf 66526426865689) (lf 3187075) (lf 1302673)) (node (lf 55528088969251) (lf 129757943210148) (lf 55528088969251) (lf 55528088969251)) (node (lf 31339638497305) (lf 1085498367919390896) (lf 31339638497305) (lf 31339638497305)) (node (lf 99135754527527676485861384) (lf 3416479) (lf 99135754527527676485861384) (lf 99135754527527676485861384))) (node (node (lf 29138736029715) (lf 16711884953) (lf 12214902838) (lf 29138736029715)) (node (lf 89464347826477860678565896) (lf 66528037642281) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12416524441) (lf 8389566517) (lf 12416524441) (lf 12416524441)) (node (lf 7315628109) (lf 3162407) (lf 7315628109) (lf 7315628109))) (node (node (lf 100615582834835) (lf 16980353181) (lf 12080701492) (lf 100615582834835)) (node (lf 62125695688745) (lf 130857655943338) (lf 62125695688745) (lf 62125695688745)) (node (lf 1564859) (lf 16712007864) (lf 1564859) (lf 1564859)) (node (lf 5839151123) (lf 3457357) (lf 5839151123) (lf 5839151123))))) (node (node (node (node (lf 1335429) (lf 102762089264516544363790356) (lf 3539285) (lf 1335429)) (node (lf 7896026205551489900678) (lf 1576312102422429726) (lf 14362402902) (lf 7896026205551489900678)) (node (lf 1482915) (lf 59930565189709) (lf 1482915) (lf 1482915)) (node (lf 12819292319) (lf 8255266907) (lf 12819292319) (lf 12819292319))) (node (node (lf 1630343) (lf 118761685827734) (lf 3482023) (lf 1630343)) (node (lf 2080595991) (lf 6778806307) (lf 15302008932) (lf 2080595991)) (node (lf 11437512784544570728470) (lf 1974511) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 125908377182403) (lf 15973728446) (lf 125908377182403) (lf 125908377182403))) (node (node (lf 927837191354318982) (lf 16711885015) (lf 3441021) (lf 927837191354318982)) (node (lf 6641602578041397330052) (lf 130857454583974) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 101717107974297) (lf 958547) (lf 101717107974297) (lf 101717107974297)) (node (lf 8560262142083443753096) (lf 3383707) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 46732801155093) (lf 122060556427466) (lf 14630821978) (lf 46732801155093)) (node (lf 8560118009301034123400) (lf 15638241449) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1548349) (lf 8121147447) (lf 1548349) (lf 1548349)) (node (lf 15906611405) (lf 3473717) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 1597575) (lf 121510599237829) (lf 3539287) (lf 1597575)) (node (lf 6789122479188201341064) (lf 1826975) (lf 16107233392) (lf 6789122479188201341064)) (node (lf 1499283) (lf 139104127639781) (lf 1499283) (lf 1499283)) (node (lf 103366442483872) (lf 114852675792889672658419772) (lf 103366442483872) (lf 103366442483872))) (node (node (lf 1417361) (lf 66526426882133) (lf 3252619) (lf 1417361)) (node (lf 1297054836638056464) (lf 59930162274341) (lf 16912621692) (lf 1297054836638056464)) (node (lf 855785096552431766) (lf 1958095) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 47833655337027) (lf 3187075) (lf 47833655337027) (lf 47833655337027))) (node (node (lf 1450129) (lf 14564368585) (lf 1106053) (lf 1450129)) (node (lf 12282306727) (lf 66528037642341) (lf 12282306727) (lf 12282306727)) (node (lf 16711622839) (lf 13651140118578578866258) (lf 16711622839) (lf 16711622839)) (node (lf 120410282221763) (lf 3211535) (lf 120410282221763) (lf 120410282221763))) (node (node (lf 7822122132367603810436) (lf 51133398294605) (lf 16644087928) (lf 7822122132367603810436)) (node (lf 7315365933) (lf 16712016073) (lf 7315365933) (lf 7315365933)) (node (lf 16980091061) (lf 113643749955258445950943288) (lf 16980091061) (lf 16980091061)) (node (lf 62127843434569) (lf 3408183) (lf 62127843434569) (lf 62127843434569)))) (node (node (node (lf 1122437) (lf 120960574849172) (lf 3514795) (lf 1122437)) (node (lf 7969822190145161560200) (lf 14967087321) (lf 11275477032) (lf 7969822190145161560200)) (node (lf 11363716799950966136852) (lf 139104396091565) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 13356277955) (lf 16980476124) (lf 13356277955) (lf 13356277955))) (node (node (lf 1679517) (lf 66526426882073) (lf 3449251) (lf 1679517)) (node (lf 1351843) (lf 107598678058756990325784612) (lf 1351843) (lf 1351843)) (node (lf 31339772715033) (lf 111225898279995991999184976) (lf 31339772715033) (lf 31339772715033)) (node (lf 1646665) (lf 3293443) (lf 1646665) (lf 1646665))) (node (node (lf 10134659219) (lf 136903762026649) (lf 10201636888) (lf 10134659219)) (node (lf 22542605918217) (lf 66527500738601) (lf 22542605918217) (lf 22542605918217)) (node (lf 12416622745) (lf 8121131061) (lf 12416622745) (lf 12416622745)) (node (lf 5436448837) (lf 3375385) (lf 5436448837) (lf 5436448837))) (node (node (lf 47830836387863) (lf 16980353243) (lf 1187975) (lf 47830836387863)) (node (lf 4228243495) (lf 132506789159081) (lf 4228243495) (lf 4228243495)) (node (lf 9298010295745849426076) (lf 113643749955257345633878072) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5704933443) (lf 3547567) (lf 5704933443) (lf 5704933443)))) (node (node (node (lf 1105927) (lf 103367511405016791359471638) (lf 3506533) (lf 1105927)) (node (lf 6241624093) (lf 122060287901856) (lf 13422960712) (lf 6241624093)) (node (lf 12416622757) (lf 9298240007368015970476) (lf 12416622757) (lf 12416622757)) (node (lf 55530236715075) (lf 1949918) (lf 55530236715075) (lf 55530236715075))) (node (node (lf 1433745) (lf 14564384981) (lf 3219847) (lf 1433745)) (node (lf 29140078370853) (lf 127558718357668) (lf 29140078370853) (lf 29140078370853)) (node (lf 66524279119913) (lf 1085498367650955440) (lf 66524279119913) (lf 66524279119913)) (node (lf 119310502125765) (lf 3449251) (lf 119310502125765) (lf 119310502125765))) (node (node (lf 46730922074131) (lf 9150562459341049888920) (lf 12483338298) (lf 46730922074131)) (node (lf 101716168335525) (lf 66527500509225) (lf 101716168335525) (lf 101716168335525)) (node (lf 16711622825) (lf 7852564565) (lf 16711622825) (lf 16711622825)) (node (lf 100344827939109294114947140) (lf 3309863) (lf 100344827939109294114947140) (lf 100344827939109294114947140))) (node (node (lf 118209782161559) (lf 9298154428528259072156) (lf 12214919222) (lf 118209782161559)) (node (lf 62125695672361) (lf 1941613) (lf 62125695672361) (lf 62125695672361)) (node (lf 1564855) (lf 16711876792) (lf 1564855) (lf 1564855)) (node (lf 6107586627) (lf 3375445) (lf 6107586627) (lf 6107586627))))) (node (node (node (node (lf 1597573) (lf 102762974726248130400632852) (lf 3359063) (lf 1597573)) (node (lf 7896026205551422750854) (lf 1827035) (lf 14630838362) (lf 7896026205551422750854)) (node (lf 1482899) (lf 68727060930661) (lf 1482899) (lf 1482899)) (node (lf 12819341497) (lf 8255266875) (lf 12819341497) (lf 12819341497))) (node (node (lf 40134926082057) (lf 122060220711062) (lf 3359091) (lf 40134926082057)) (node (lf 6375858207) (lf 7181459491) (lf 15704662122) (lf 6375858207)) (node (lf 11437512781245968597014) (lf 16175194319) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 125908377215173) (lf 15973728446) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 1187857) (lf 14564384921) (lf 3383707) (lf 1187857)) (node (lf 1368103) (lf 15570878630) (lf 1368103) (lf 1368103)) (node (lf 136901614297269) (lf 974931) (lf 136901614297269) (lf 136901614297269)) (node (lf 1663051) (lf 3178765) (lf 1663051) (lf 1663051))) (node (node (lf 46732801187861) (lf 122060556427418) (lf 15301910628) (lf 46732801187861)) (node (lf 8560118009301034107016) (lf 16712081641) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 33539064504365) (lf 7986667575) (lf 33539064504365) (lf 33539064504365)) (node (lf 5302214727) (lf 3506485) (lf 5302214727) (lf 5302214727)))) (node (node (node (lf 1597603) (lf 120960776315076) (lf 3359067) (lf 1597603)) (node (lf 7969714099905612644488) (lf 14967070927) (lf 16644104312) (lf 7969714099905612644488)) (node (lf 837769598329962642) (lf 139104127639757) (lf 837769598329962642) (lf 837769598329962642)) (node (lf 4765294659) (lf 114852675792889672658288700) (lf 4765294659) (lf 4765294659))) (node (node (lf 1679505) (lf 48934106603545) (lf 3375481) (lf 1679505)) (node (lf 1319065) (lf 107598678076773038304280644) (lf 117659958689846) (lf 1319065)) (node (lf 1515577) (lf 1958063) (lf 1515577) (lf 1515577)) (node (lf 47834058006599) (lf 3195139) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 1712273) (lf 16711885013) (lf 1187845) (lf 1712273)) (node (lf 11745419427) (lf 62129454227529) (lf 11745419427) (lf 11745419427)) (node (lf 136901614297257) (lf 8389599349) (lf 136901614297257) (lf 136901614297257)) (node (lf 1053955576194228418) (lf 3244303) (lf 1053955576194228418) (lf 1053955576194228418))) (node (node (lf 7822230220957683957892) (lf 68725718605909) (lf 16912523388) (lf 7822230220957683957892)) (node (lf 15906250925) (lf 16712016041) (lf 15906250925) (lf 15906250925)) (node (lf 16980091053) (lf 113643749955258445950812216) (lf 16980091053) (lf 16980091053)) (node (lf 16174948553) (lf 3506487) (lf 16174948553) (lf 16174948553)))) (node (node (node (lf 1220741) (lf 1761367) (lf 3375461) (lf 1220741)) (node (lf 837756402579759250) (lf 14967087265) (lf 12080783412) (lf 837756402579759250)) (node (lf 11363716797751741415444) (lf 139104127590605) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 111063963566275) (lf 16980476092) (lf 111063963566275) (lf 111063963566275))) (node (node (lf 918828892453732484) (lf 66526426865737) (lf 3473785) (lf 918828892453732484)) (node (lf 1351717) (lf 107598678076773038304034852) (lf 1351717) (lf 1351717)) (node (lf 66524279136297) (lf 111225898279995991999184944) (lf 66524279136297) (lf 66524279136297)) (node (lf 44535120453701) (lf 3318163) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 1237139) (lf 16711885001) (lf 11275378728) (lf 1237139)) (node (lf 89464347826474012186542088) (lf 57731139051561) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 16711622837) (lf 8389566565) (lf 16711622837) (lf 16711622837)) (node (lf 6241787981) (lf 3490073) (lf 6241787981) (lf 6241787981))) (node (node (lf 47832447000599) (lf 16980353237) (lf 10201653272) (lf 47832447000599)) (node (lf 16040468655) (lf 58830516477995) (lf 16040468655) (lf 16040468655)) (node (lf 1564735) (lf 136904835801273) (lf 1564735) (lf 1564735)) (node (lf 6107619411) (lf 3457353) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 1122439) (lf 103367511432038939215052822) (lf 3539301) (lf 1122439)) (node (lf 14832345243) (lf 120960776274080) (lf 14228267092) (lf 14832345243)) (node (lf 846777897163456660) (lf 9298226494919463764140) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 46734412161093) (lf 1949886) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 1695889) (lf 136903762043093) (lf 3375485) (lf 1695889)) (node (lf 55528357437477) (lf 129757741613220) (lf 55528357437477) (lf 55528357437477)) (node (lf 66524279119897) (lf 1085497268139327664) (lf 66524279119897) (lf 66524279119897)) (node (lf 8560226109437932765320) (lf 3482023) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 46732801122323) (lf 1794139) (lf 13422862408) (lf 46732801122323)) (node (lf 6789194545579406164104) (lf 16175145189) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16711622809) (lf 7852564533) (lf 16711622809) (lf 16711622809)) (node (lf 14832738507) (lf 3457321) (lf 14832738507) (lf 14832738507))) (node (node (lf 118209782145171) (lf 1826911) (lf 12483354682) (lf 118209782145171)) (node (lf 8855234388183685070992) (lf 62129722712165) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1564847) (lf 8389615723) (lf 1564847) (lf 1564847)) (node (lf 6107586579) (lf 3391829) (lf 6107586579) (lf 6107586579))))))
set_option maxRecDepth 524288 in
private def p1691683 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xefc20082a9045200bc016831b072a09ac12b824f093a127c0d181f583e2080a0a7c04d0092053c28640e787a20f82072c1f1040d035620982b081a70134024812f02720392058c2750731026e16581be80d3026c255806902ba055c24a80c1092d01a605b80690776026c25580b101aa12541f6804d0096062c0bb80d301ce03ae0be849881cf048c09a825b0925034e0bb80d302fa091412d8499094212ec24940d5809a012406a40b1813612ac05b804d009202c424b80c101d6125206ac2ef01cd02c60ab80b1048a1282058c04d00960d9c28b409b80d20eec2188229016e0134025809b0162125406a83650932052428a40d586a20354097837101e70b2c166819c81ab0134025804901ce0b2c1b8818d02da146424b40b186a2013402580c105aa125c0b6851102da013402583650932050c0c6409b816e0aa4017802d095a0c7c05884950182026c24b836501a3040424c40b1809a0124058836501a102c61a8833f009a01241b8836b025e0ea407382eb0951026e1a8804d00960b541b8812f026e145a034c0b1092a0c14060849700d205542494069849212ac1a8822903ea0d8c058849505aa0c14097837108720f041eb842f078a0fac16b82010182125c05d8429094e0a84238844f020203cc24c81f903f601dc0938001067203541d5808b075a026c0344339825e08a40448027049a1272182c2d7049212ac0fa8363042e02c424a82d506a2030424b80b704520ce4249814106e210bc21c83c507820fac1eb8305023e040402c849900ee049c06a8088860b092425583510162125422084a702ca0c141da84ad06fe0c0c1c943b581820ebe0b68496860b059405884950182125c12484ab088209ac0b683048673012c024803b08ea01ac04681070202021a182c3510552129c027804d009600bc01684ad063e0dfc15683a909520a6c0c5839b06750b5e12484ab03ea02c424a83510182125c21484a705420ce424f41f58942091c20c82490162125405f80bb09420b5c24f83ff0926125425582d506a2129c114804f0096090c24e81a303ea09ac144829a85af08f425042ad86060e32082c105020e00420fac2a1055e0814101830503e9092605884950182125c05d80bf085210641ff84a7054208a415683af09420924125823f093a124c24f82d706ba0abc17e8303060a12b41ca826b040a080c0fac1f505a50ebe25382ab05420d7419cc1f101e50ab615682f184ae1272079c10101e60d9c24c42d388e2113c023805d00c612e2156c1a30557093c24f41b985ce148a0d0c387069903ce081834d070e126a058c0b7009a012405884ab01d70bbc0ae80e6816310642538351016203ac079819d8a4612a2079c35105420bfc16682ae81d70a8416582eb055e0bfc25440b1816e129c02680490a4a149c25480b101a31264066814901bd032e21e83ae816308a4155835106ca0dac21c83c107ae10cc1de8421085e0f1420383eb055a034420c82a107a60bc424e82d30342067424f8251047a124c250813900ee049c03b8471089e011c05883b5043a06dc0dc8339066a022404580eb01e6026c0658029096e0f6a1dac471089e07ec092800101ea0ed406583b707b90f4e0cc80b70452013c026804901c2039c06383d28a4f02dc0cc82ab0a4a08a4027804d00920bac07080e7018e0334097849906820d9421783c507d6101c1e9c3d30346127412c8243037e124c25081ab03e201dc10e43d3893e04bc128823d0926128403b812680d30f4c03445258852149425482eb0a4514961a884a705420aa4017802d06620ea418d84ad072a09dc13a8295093e128c282849906ca130228cc04d00961462291c04f009a132a19fc04f009a0b2c166833e86e70dcc21940e581ca033424c452183e2019410342d385a6068c15744df89be0aba28fc1ab033206fa28dc51b00ca147628e8438867f0cfc254451d89c2081a28dc04d0096131c09785198266145e24c851582fa062a289c04d00960e4c0b28169031205ec24d451186e204bc0c6408180ae0202287c1490a1b033407244e382e2138a284c5090a1709e418b83948a130c641ca839704f6138a283c04b009e1284122829c8a0b05f41d0450382b612fe0578092882712fc1b543f7884a0fda1e8c447080d0ee6209803907720f4215bc16d07310ace1598343056d140614884ff865a0e7227ec2e706f1051e0a3837c89f7055c1be43e388860f8a27cc443083113de20a83d6868b0ef4219420b86ca13da102c205068a082a27bc34f06dd13d61b1836e89e70efc1ef4319863200da278c2ef02ba0dea277c325073d13b621884eb88861102274c3bb08820e3a273c24506f113960ab837a87d308f4144822287870f0c1f444e382de00da270c3c10805137e10484dd8836109420044db8806136620a83e689af110c1ff44d5897a0f9221ac433086a1082269c10d0217042c00844d1834e0712267c1430991133617182c689970c9419e44c982da0632263c35506e113161ae81a30569130e12d837c89830e140f9834c897f10642218430897b0efc20d44bb80ee04921e4c21b040e101c1e283fc876300a41d883c88973000401483ab096f10ec1e344b588760eaa259c44707d50c3e188830f006d0f3601c83af087a0f321bac3cd00710dce1c583bd08890d061ba834106e512c61a882cd06d9) (ReplayFast.packedGroup 6 0x1c40298277093e0394101805901320964046849d011606dc1ce83a106420c94254833505fa061c1cb4099820e127a029c4a303ee08a41b1842f088e101c10d82190862110c2148411088201ec0b18471008e113c13584ad07020e2c1c7826104c6074c04c80ed03ce06440298029078e10ec1d583f90002072c052c2a7069901ee25181f7009e01340c780a5059601ec25683a9099612a203dc2cb04520154026804b009209ac13b808b01a2127c24e84a904b20b6c24984950a1e0e8424c82d700ee063419c815300f5063e0978519092e06840c5c02b005e05d613e8251010a124a052c16306c6128c0fb822900aa00ac0178371085e111c20380a5095a09f41d482510952124c02b8499064a05f41d240a583ee08a41b1816306e210bc2238407043608641f58431088610a420883ff00aa09ac13b849f01ca080c02c8051031e029424e8259020f041c24940a580e20d8c1b481f7042e11c40258049008e113c0da81af04ba02341ce83a1065605dc253838504c6056c282817b014a125424c849b028a048c00080c90799058e1a78353095a09dc24f412b86ca141424c40d386e2131c1a88497094a05b4189839681a3013c02680b38596132a040c03b08ea04ac04040a38282034c24a408b85960b640ce406f86fe0c041c5405b834a0ae4160819680ab015402d84aa80c30134025817d029a062a02ac0b301a2015414484a100de022c2548061095a0d3c059816302ea124c051842f078a101c1f58433077a11141b1827f04d601340258057027201dc1a4838f024a05940bb818881470d8c026804901460dac09c814105961264287849482eb02cc02a804b009201ac0aa82950129058e0258049045208d4249806b02aa0252059c49704d60184256806f069e02cc21883bb088203a424d817b00aa01340258273094606241c08165071d03a61c18169071d02ce03084ad069e0a24250808b095201bc02a80a3015b04bc28c40a386c6013c02484f509620db41148231094a0b2c16e408b80de018414484a104d612b4027804d0096028c24c80ad0116062c0c6839b02f6059419e833b09360bf41c1839108820eec21880b305ce12aa059c2cb06ce0d3c1b5836d046204dc24e82f50929022e0ab808b095502b60518499095a013c026804b005a00ac277839b02f60cf40ba818d011612ac1bb84fc811709fc04582870945028e256804d009605f40c58189025e05340a581650956124c1cf834f046a0c8c27a84a708620dfc274406f80c212b414484a100aa09fc135804d009600b4015805b09560d8c1a783a9095209cc25181f700de022c24c817d031204240a1817481170e040fb812f069e0d8c027804d064a0cf404582cb05d2101c24e83c5046210bc1b8408b825e0d3c1b1804f009a0cf419d82cb05fa0ba424e823106e2015c2188493077605542208513092d01be1c0827f009e0134025818b031a05dc1cd817b02ca0cec24d82fd072610fc1e283f3081e109c0b18261069a03a417b81c705f6129a02dc05500b6093c1be405b80c212b402a824f00b5018613b805480b70a24250805b06ce01ba02dc05506f20a24250827f04d609cc251806f070204bc0ae84fb02be125424b849306b6016c176849c80b701dc0fb8471089e011c11980270436101c204840b078a0eec1e083d5082210a41f78089011609841a68127024a016c03080a3032602cc0568001096a0f62179c34f09620c1c1b942dd89a21272120c04b009204bc0998139092e124c120806b012907ee026804b0a2901561448054838b0d4c11d80650a3a0dc20d0c04d009604bc2644147809a012c2674145854e068205ac02d08a602d4062410d881610541f74083859607ea03dc065092d015614a849f094201ec255822d06c60d4c02a827f04d60134025802f0056020c2498107050e021413e8371021a125c032833901ca01dc2018499078205f41f3818902ca0452086c2cb009e0134025816d031a06240a9839b092a0cf41854107845a0d4c0f8842f08620f141dd840707fe015c072849900ca024e0808496810b0134025812f0272145a041c22d06c60d4c0f8804f00960124049808f02aa056c0978059092e125407283fd07fe0f141dd84070862086426381ab05960b74179407b86fa128424f827f04d601ec0af849280f7055c24b836103e208bc03280e507fa0f14203805700df053424c405786ce0c1202ac071093e12840f8827f04d6013c025804900aa125c1b0805709560d8c116821b0672101c02c8065078a124c1fe842f012a080c0978199098e0b2c0e2849d05ba056c24a4057893e09ac13f8055007611d402b8085021a020a02bc04b009200ac229805700f60544037809480af00ec23a8057010d015602a81070096012401d84750106021c0a2809480ab01c4250803b08ea016402a8087028e12ac116833983e20d4c1b183c886170b6c254430580ee086a179c1c309390bc61b38077078a101c10d42d7845e05941a9836302fa05b424c8497027201dc032821b01cf039c08a42d5809e0134191830b06750aae114804f0096095c14d849d04d6068c10141fb85e2129c150806903f612b418182b108360efc2008229009e012c127849f03e2068c10182a984d609bc2518249850e0a6a0fdc069094e0a840fd82b105fe12a4179849d098a0aaa0fdc2e70836)) (q (ReplayFast.packedGroup 6 0xa6a0fcc31706310206040804b009e015414f416f82e2092c0b78162835b06b40fc821881fb03f41848336856b125c004800d0016074a156c00b036d044e005820c81130f9c27b8088817b044c05e80b909710aae135822382ca0e620b3c46308aa057c11140bd82ce02f408942a783e2086a14ec00d0012008a0ddc027037509e606082b284970c3c1cb422384960df20ffc4d5022d00060ff8000834b01f41114197834a065a12ac25504f10a06176837884fb128c0068009001606ca13cc15f06f905c61ca839902e20c3a067c0cf059104760128021044902a600c811c810f02a4043427588da12ac01b42638006001408742478032005c08f4243804a008c16440e986ba03a2076c3a901d9063e1bf818e802311ac008424188c6090211bc461046d088622d8220843f11bc10f420d88da08320f3c46903cd077622f81dc83a711640e941cb88aa072a0e2c467038906de22b81b6836b11740da41b388ca06ca022c453008906c622981b0835311440d4401f802a007a00ec44b0039068600981a0808b1134022400d801a0112005c00b008900260048044802312340084241890a004211bc4830021088623e8010843f1244008420d891e00420f3c48b00210776240801083a711ec00841cb88ee00420e2c489002106de23c8010836b11fc00841b3890e00420d8c475002106a623980108087010c008404180820042012c0250021008e0118010803f007c008401d803a00420d0c449002100860108010800310b4000410b8886042a0cec4430821066e20a840a832710940c9419588560d320c9c3fb03b900a61e5802880030ecc00040e9854203a2076c34f01d902961ae80a483230ea4179417586ce05d20c7c3570559053e177814e80db005c03640ff809a03fa043c021010d062e11a805682630dbc0c58430821b0d9c03b8131024e043410f40cb819600020c5c44308820e320c3c1ef067905e61b18365095d05d603b82330439058e13c827b006d047600d82bc821710a41a64105802e006c10940e98346130415784bd0855037626a8112818b005c00d8214814b080c26e82b481070dfc181838a801f003c02a80d2801f0294037812b095a003c17084a506ae020a007c12b095a0154016802f06f6148c18e839d001e0d5c1ac84a5093e083415c400f80de01540168453005e093c24f81f104ae03a425282b9057606a408e800f032a031406e82c681d3095c24e80b309ba0aaa037c06f09560154283406f894201bc2548055020d01be01c8273007209d4037407f88a611d4269406f893e01bc114805504d612b41218247093a124c074809305b20ea41a9813f00ca0d04218844307fe081c1a3807e81d312741d4849f06a612641b280ed094e034e195839c80ff0d4c1b5843108861104026804b0202125c28d80e90692126c1c7816502f20622037c06f00aa088c03f822108a611d40d9810a80df04ac25683a9069e034c02a826b09320d940b1822103621274037836b06da08dc120849e80df08840d98499086210bc221844708820fac0378133020a125a037c3a9069e01bc253807102ea1262082c45308ea04120bac36506560e9c0bb812482c70154111412b84ea00e2069c2d901a61272083c3250739034e0278049059606c40e140c9884a108a01cc039014b0154040c04f00960a7201cc4a300aa00ac01780390942141c11e84ab04fa034c192826b045208f424f8243093a091c249816300aa07cc04c80c9094a0e8404584a9020e0c34253838502ea125c0c38431086e110c21283ff08520f7c10182070332067c0cd812b03161254052802701b602dc15e82c10102089a052c0fd014a0b4a0c5c0c305ca0af20c3c12b06e105d609581c4820f091c2498099047a127c114839702ca041c24b8065040e051620184d90229041e0b6839681a701541ce40c98452068c1018401084a106c1ae839d01670c9419584a9094e01a4167805385fe014201cc039095600bc015824f04fa127c02983610166125a029c0390956096c249802f0056093c13e849f0452015413583a102ee018424c80b3092e04c402940b3809a012c0ab84c880a701dc1b3806501ca049425983fc8073128c02a802b005e09ac0b1805305020a0c059803904f9014615082b080730e7424f81f70452034c12c807b093a022c1b1847100960124023844f06e210c42178443088e0ffc21483eb01ca080c02c819b06560e8428284a702ee05ec24c849b028a0494091807100a20234000815b0766125421680c9079e00e2069c49f06d207dc10b849304ba02641b18229009e013402480d30952041c16582db092a143c1d0849902ea01dc1f683f108860fd41ff840d0406147c10e410781320d8c026804b038a041c1b840d381320d8c114804d009603440e280d3020f125c217816d088e06241f581748167128c0b1822900aa013c026826b049a094413b8493095a0e04083818b075212a4059836306e210bc22383eb02ea0c941d1417582ee05f425d8498820f0d8c027804d020e0c9419e833b05960bf40a3c37306d5041e1ce8363093a12a4076832b094d03b616c806f09da0daa04cc139027e12640a3849680a700ac017805302ea01ee09785190342125a029c07b02c60d8c25181f704520154025804904d613d42188437085e110c212844707fe108c20382190436) (q (ReplayFast.packedGroup 6 0x5fc0c0832d0089000e0038003021e0e641d0828b051a0a5c02280f70311001e003839e802b02441cf401383aa075c0fa4007800602440878063048d00160f5828d01b9000e00380050006087c00a81b500260e0400d40138006001c002821f002a06d4084845b0206074c009820d026602a4230805d00220ea41b28019086213ac06d834f071609bc00dc1b3002f05ec14383a0802b001c00280030026083402e80110752029400a8017088a0d141a080190452006c1b2836308aa088412082890349005e1c1816101b6001c00280030026083402e801107520d3c018838b04d60314230826f03660a1c1d082670302025a00ac38301b6001c00280030026083402e801107520d3c0978015086213ac1c6816502d202aa00ac005000e000c0978013041a017400883a9069e029400b8015020a0884080807d03a60dac09f8094820b00140038003025e004c106805d00220ea41a780a5002e00541b2813906d6025604a845481bb0cbc02240878512141200dc007000a000c009820d0036005c114823b010d01f60028003000e04040e98013041a04f422b813f08aa04bc1b182410122033403e812c812b08a404a40a9800e0014001805d0022004c106801b002e041410a8273045209ac13b81b3043e0d3c1d480db04160e041b940a5800e0014001805d0022004c10682cb059a029200cc007000a000c02e80110026083400d8017003212c4054846704520af410982cb08c20d4c1b640db800e0014001805d0022006c00c82be8157091c22c4087842608da031c007000a000c1ce839f04fe02ac0bb8129012205fc22d8155008a072c148806308c50176003800500060174043810102aa116c0e58325073a0e7c13f80ab02ee05fc031804505220902054c007000a000c009820d06de0d041a882cb014b02a4233405d80ba021e043809182f605f4131408982fa13ba043c39f07420ca4193828d0089017602e8289020d0176083846300ba040422d8017002a000c13f808700c6115404882990119018e00380050006004c10683650036005c03b8139024a0fbc0cd818b054e07dc11b81b304e6085202ec17709dd004e02e84590026091427d405d8026139c0dd801300ba04bc122837c80bb0bb422f8013047e118410b8167047201940d182cb00060014003805d043e018c04481a306c2131408b834b02e1018e1b0841d083e13841e181150556081202ec007000a000c02e8121002608fc23082f308ce068c03180db00ba0b2c1b08217000e0014001837d01ba059c0ae8065047206dc05280c1071207fc15940dd802608fc23082f308ce068c06d805d05960d84003800500060b9c008830705de06dc06080dd04f102961b081a3040a10141e1811701130304177845680c70914009405d89ce004e00380050006118c052821f01b6017423081f106b2004c0e98063039608bc03282f308ce022423582e706f20dec12b845f0346082420283c302ba0b7408b40898112000c0028007014a087c183801303a601742308063039601941ac80db09e20de40db825701820b4422f811703460f9425e82788113000c0028007014a087c00981d300ba118403181cb00ca118c117835901b6049c0b481b50212116c03b82ef05da06dc22f80c1004e022408b4127800e001400181450346048617681dc80c7057c2614013802e0054009845504b6056404a405d849e0412009c1570006001400380a5043e040c22e83830202116c06d846306f60df4114824f04ae118422f81f1024e0ff40dd835903e20b2c1b384510896001c00280130006068c17782e7036e004418382d305460a9409082b3017e08240fa806300ba09c425c41278202116c03b836709660f44092805702ee09fc1d0412183e201dc1b384510896004c20b841d09660f44270812501ea015c0ba8209024e017406540db8006001400380db08b2040422d84fb04b6072c09a822a81b704bc09d84c308a902962318007000a000c05280c5073211840b280db06f60df412d82570396117c09082210202074c0a8813b827608ae278845682a30d840a281a3037504861cc8121021d039e1b081f1045e0194073805681b70534052810f073102960038005000602940ee82570501029613b846108c6000c003800505ae0bcc233835d025e07c4135822b0346080c1fe84b3014a0de412d829503960e840bb812908b60d9c25d40a588c609dc230822b00060b5c179846704d6005c00a8377014a09fc14b80db08aa0544043808e814b0b5c165826b08c609dc23081f10456000c003800505e6119c0d182ef036e029415080d303cd02961ae8203080212f415780a505fa03041cb811b08b10bce00d801905c20af216bc37d052a0b5a0ddc2e108cd036e0f8835d0346080c20083f709e612f41fe83d10596001c002800300ae088417782e7020206dc00881d3004e06ec09d80c104f20ccc06d42dd818206da16bc3a102f605f4131810f05ad0afe17e8307057e119a16bc157048d043e002800302da05ac087423f847e04120a2c1f1045e01940a28208832b0cd421a836c80a70d7c150819500a50b4e0ca82ae824f07a4053837481eb049407a81268583002c0068020812b02bc04a42a7845a0a9a15dc2d100a509ee13d839880a70304029417189b608220b7c17104f605ba0cac4bd032901be025804f00de) (ReplayFast.packedGroup 6 0x7dc13f8007095a093c255834f00720d8c00a802b085e0f4402b8499043206ac126849d086213e4016802f05920cac059831d03a2129402d807e802b003c24f8081047a128401d803d007e09f40fb8007095a013c02580230536093c2558363069e0944249827f045200e4068836b085e0f4400a40398046003c24f8007095a013c025803d007600fc0408229049e094411e84ab092612841a78363075212a404280d106e210bc1e88045053609f413f81f70029008e007849f04e600e200ac05701121262007c00f000e12b41ac808100de08a412d825903e212ac24e83630046005425483a905b203b41b584a7086213ac0ce8007095a00f401d803f06560e7413f828704fa0e04130838b038e0bf417c4015804601bc007808104b612ac1b18259093a08a400384ad06b2013c026802d005e148c165832505be0bac19d84a5063e12540d1801503ea135c218837102fa04dc24c4023800e12b4027804b0551003e1008007095a013403782170046020400784ab04ba0ea425482e9064a061a007c08100de124c00384ad009e012c00782570536127413f81f1045e0d6405480610932015c20484d7040614840d18497094a0b84272402380de008c1b18367009212aa011c49300de08bc00384ad06b2008c02184ab010a13d2021c08100de07c4249822f000e12b4027804b007a00ec01f800f04ae0a6c022849d04fe02a413e80430812015c024c0610931010e1c081f1045e0d6426b84eb04060e2c0cc81a305fa129417082b88047013c025804304fe0a6c007804304fe013c025829b0072141424c806f03e2124c117842f07a2097c25984ab0272008a021c42f07a210c426b806f03e2124c1178007095a0d64027804b00ae1264024829b04d6010a024c4d7092601bc1178007095a0d6405480438a42024a015c36b059600aa011c471008e01dc02b80f50976008c05383b9050900ae05184f480270c1c1668146800f04ac1cc806f007600f401f812b008a09f40fb804f00960a6c03284ab01560bf4040800700f61294079835106c609fc1148371086210bc27c84b307a208640d58013094e01a40284013802a0cac16480c702fa05dc0918498800f02ac037803b007a00fc095804504fa07dc03284ab06c6013c025829b04fe0204114802f06260c3425481d1000e09441268493093a0264045816d056a010c2638197085e0f4402b807f0931001e055830d094e0c4c2548065095601bc1b1803b007a00fc095804504fa013c025829b05fa09fc0408229093e0d4c0158259093a022c003819b087201ec1b8400786c60a9c0d6807b00e2022c1a9816506c611c40258049008e00f401d844f007e0dc421883e302da0ad4003805900be019c046801302b6125405e816b0935004e21884d7086e004c0e4826d033e064a015c49f00560eba032c0ab009e012c095829b04fe02041148245049e095c12d8493073201f40b281b9095205b424f84a103e2127417e803d007600fc15a836100ca02b425281a3059e137a056c49f007e00f401d82b506c21284170837b025e02b415e8199028902b624f803f007a00ec15a8065094207c405b80b50222053c1f082f1093101f60b28493093a127c25082fd007a00ec01f834300fa1294170837b025e046c15a814501ce066424c82bd029e02d203ec49f03e2124c11481a30542129c16a8015065612a4167807d082e0f4402b80ea80fb124c15980b700fa125413c83ae80fb08a401e803b007e0bbc0a7807d058612640b680c70356043415a40ab82560e52054c03d007600fc137828704f901be250828900dd02960358210800307f400040a18a0202540488293013706041d04095865e05fc1cf40918932002c004800d0441023e249800b001a00240e5407d809a0124070837701bd000e00182c080db000c14e404180060102010c0030041018e001811c804b000c012405d8006090a02ac0030a11014e00184e2800f135c072826b07c6001c2518045809e012c124400784d6001c02984ac80570804017802d005609d4021803f007600f413e81f700aa09fc056822906c60d5410b804f009209742498065008a015c24c805d037e066410484d708620dc416d8495029207ea02ec065015a0d8c1aa82cb06e210c41f1805384460452022c04f009210240cd84d7087208241b881990135010e01f803b007a09f40fb805504fe02b4114836306aa06ac10c840903360f8c21c83710596022c166849d094a093412c81bd093e124c15e839900ca02dc0b28118806f094c04740338006014c0b68043006600dc0a980ff01de0e5a01bc0030066014c0b6804303620adc1cb804501de079407f803706360284061811e806705b41cc800302da01740c681b10066092c029839703f2079418d80f1023e02bc13b806c80bb000c0b681b10066092c0f3805d00a60044097815702a605540a1820d036e072c110836505b60e5c0fc81c505420d440bd81b5070e02c413b81b3046e07cc11d810b08620dc2019c003036200cc0b182b680bb05b40c482b7052e0e82029c16d00a60c541cb405382da0e6400181b102c5011600181b1061e05cc1888163073100c6001816e804708740f4821a8037000c011802505960b1a00cc17d029204b200ac32b073d001e0f9826f040d001616880528007000c0808505000a0052001c0070006)))) (q (q (ReplayFast.packedGroup 5 0xd540388083015e10c4022803707c6016401781c1010a0304171806c80bf0034005800900d2017c035826b04ee09f4109803d0702069c03e81c4805f069c0e280c1005d01be114800b001a0024012800300de06dc1128083845200340058009003e000c02882350a06023a037c12f0452002c0068009003e000c0a084bf011d00d602382290016003400480250006089401a406180160034004802500a500fe1a7806f003700340058009003500d6005800d0012009400f806503de0ba40e14017850e034c041803f050e005c03d800d001600d2021c00d0012002c0f3403f850e0cbc1ce40358012010c01f8009006a073a020c05505420b340204013801a004a020c10b086201ba01dc2e10075004e004800b03ce0dfc01280150662004c03084cd00d900d601a81cd0082025a042c355022d020e14784fe81030b9c024c3250091014e029805a80770b1c01d82c2804300940108226808709a4021826680ff0024006800b03b90136026850b0095018602a806080630154018402d80aa00b2007c055001d004e02a801280fb01540c8407b851a026a03bc055098d01ce02a837080e301541b6406f80aa0daa036c00900d9019e0ec806680db002c00681c480d3094c052404580120112033c1db055d017e139805e808f0024023406580160034004805104620772030c01103ba03b40f3405f84a2029202ec301066d016e01180cf00b9013613d804c80af07840f1829e80ab01541b280a102f1015602d8363010e01541ce828b00ae014202ac18500a9016e1b18087065a0cbc028818507420d8c043832f065a0a34028405783060e7a02ac28d074d014e01d82c680a30034004800b0481013e13b839880630d3c1d482db0329001e00380308017001c0054009800e0022006c0070019013600380548097001c0294049800e0054004800d001600941624047800e00340894045800e0034156404383be073a01fc26904ca027c04b4003800e0024001403d800e002c0068009043d00ee07c8015800e0052009c357002500e61af82ba805f0d7c08b40138752004a016c34f026100ae1ab8082804f0cac1644023800e0024006800b00b90056005806c801f0b341a882a105fe0352003c023009e012c14d8287001e127c040823d0942093c2558363000e12b41a7824d093a0944249804f0096008c14d827f045200e42388047007a00ec227803f04fa07dc00a84a900560b6421b842f09e60f4402b821b043206b424c807500e606bc01680c7019a12540a0802701ae036407d810106ea0ad405c80ca805b003c24f8081047a013c0258023053600fc01d8251092608a4250803d04fa) (ReplayFast.packedGroup 4 0xd540998007003601dc218810b001600340048025002a009c163804305ca0a840e24007802e09f4006800b00120e041c2821f000e010a007c00b00120034008801704fa07dc00a801f0066054c01e800f01c60014023802f0016002400680110752005c13e8381069e009400a802705ca010c02081c4801f0014023802f0752002c0068009004a005405b80c3038a003c0138042806b0bac0244005800600340058015001200d427d82b506f20bbc02280050096088201ac06106ee00d4028824f04ae000c00a803701220d9c00b827d059601fc005800d001208dc0408011004a0054013803b0086071417f80e8800b00d40288367001a002c0048025007607140408011002a005c013827d008607dc0024035848a00d2025c14d006f05f40964005870a0012017c037005e012c03f800900160034114806300a208cc12a808e809700bc1148280806f08a4005800d0012007c0018237006e0144117808f097e002c004800d005e08dc01b8051045e057c0474037845200d6006800b0012018a017c00b0012003401a8011008e08a401783a9043e018c028822d046a08dc047804f04ee02bc0258057041d00be0058009001a08a40128003044a011c037800b0012003401a8011003608a4012801f00060144032822d046a08dc047805f056a)) (q (ReplayFast.packedGroup 3 0xf4411b80fd00ba0fa41d880fb00a20dd40fb8283043601e403a8221011e052c01b400180160024006801f0022006c00b827d004a00540138043070a00640038045000a011c02a802f0352068400e835105420bfc039843109f213ac15880bf0176003c01e83a90056063c04e806700520004085400f800e0114005800d0012009400a80270086007c008801b000a011c1a88019005e01cc21884f90072003a00fc325004500660038045000a011c001800d00160054004812f026e00dc1104007800e0144006800b00120a24010400f80660ad2003c005008e01540178003002a005c00c827d012207dc01a800f056a) (q (ReplayFast.packedGroup 2 0x25403d832d0001000e1cf839d02fe0a2c1468001800201b4005800d0012000c026821e80070004036800d0012002c012805305c601fc02d8321003e004400d801704fa00540138043070a00640038045000a011c02a802f0352068400e8003075200fc1808013006200b421b842f013a09bc0eb81ed0192) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1691683 : (runProg 5 (evenMask 217) (s1691683,get4 s1691683 0) p1691683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  intro h89 h96 h112 h115 h127
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u32 := (R u96 Z1587 96)
  have u48 := (R u112 Z2435 112)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1691683 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2117,Z3712,(R (R u1 Z18 1) u5 5)⟩,⟨Z521,Z2393,Z3956,Z521⟩,⟨(R u121 (R u89 Z1246 89) 121),Z2755,(R u121 (R u89 Z1246 89) 121),(R u121 (R u89 Z1246 89) 121)⟩,⟨(R u127 (R u96 Z1570 96) 127),(R u57 Z3111 57),(R u127 (R u96 Z1570 96) 127),(R u127 (R u96 Z1570 96) 127)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2217 u105 105) u123 123),Z3828,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z677 70),(R u57 Z2493 57),Z3996,(R u70 Z677 70)⟩,⟨Z1322,Z2806,Z1322,Z1322⟩,⟨Z1705,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z1705,Z1705⟩⟩,⟨⟨(R u71 Z308 71),Z2253,Z3874,(R u71 Z308 71)⟩,⟨Z860,(R u115 Z2626 115),Z860,Z860⟩,⟨Z1395,(R u57 Z2914 57),Z1395,Z1395⟩,⟨Z1849,Z3337,Z1849,Z1849⟩⟩,⟨⟨Z433,Z2297,Z3918,Z433⟩,⟨Z1000,(R u115 Z2675 115),Z1000,Z1000⟩,⟨Z1428,(R u57 Z2956 57),Z1428,Z1428⟩,⟨(R u70 Z1944 70),Z3563,(R u70 Z1944 70),(R u70 Z1944 70)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2141,Z3718,(R u65 Z25 65)⟩,⟨Z551,(R u127 (R u112 Z2414 112) 127),Z3966,Z551⟩,⟨(R u121 (R u89 Z1255 89) 121),Z2768,(R u121 (R u89 Z1255 89) 121),(R u121 (R u89 Z1255 89) 121)⟩,⟨(R (R u96 Z1637 96) u128 128),Z3178,(R (R u96 Z1637 96) u128 128),(R (R u96 Z1637 96) u128 128)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z2223,Z3835,(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z730 71),Z2541,Z4008,(R u71 Z730 71)⟩,⟨(R u89 Z1349 89),(R u127 Z2841 127),(R u89 Z1349 89),(R u89 Z1349 89)⟩,⟨Z1741,Z3275,Z1741,Z1741⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2257,Z3896,(R u71 (R u70 Z342 70) 71)⟩,⟨Z903,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z903,Z903⟩,⟨(R u96 Z1406 96),(R u57 Z2924 57),(R u96 Z1406 96),(R u96 Z1406 96)⟩,⟨Z1860,Z3373,Z1860,Z1860⟩⟩,⟨⟨Z446,(R (R Z2328 u105 105) u125 125),Z3930,Z446⟩,⟨Z1004,(R u115 Z2679 115),Z1004,Z1004⟩,⟨Z1488,Z3052,Z1488,Z1488⟩,⟨(R u7 Z1976 7),Z3570,(R u7 Z1976 7),(R u7 Z1976 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2166 u105 105) u122 122),Z3735,(R (R u65 Z34 65) u69 69)⟩,⟨Z577,(R u127 Z2425 127),Z3976,Z577⟩,⟨(R Z1290 u25 25),Z2788,(R Z1290 u25 25),(R Z1290 u25 25)⟩,⟨(R u1 Z1653 1),Z3182,(R u1 Z1653 1),(R u1 Z1653 1)⟩⟩,⟨⟨(R u70 Z274 70),Z2231,Z3859,(R u70 Z274 70)⟩,⟨(R u1 Z795 1),Z2563,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1378,Z2859,Z1378,Z1378⟩,⟨(R u115 Z1780 115),Z3320,(R u115 Z1780 115),(R u115 Z1780 115)⟩⟩,⟨⟨(R u1 Z370 1),(R u112 Z2262 112),Z3901,(R u1 Z370 1)⟩,⟨Z951,Z2660,Z951,Z951⟩,⟨Z1411,(R u57 Z2948 57),Z1411,Z1411⟩,⟨(R Z1902 u69 69),Z3390,(R Z1902 u69 69),(R Z1902 u69 69)⟩⟩,⟨⟨Z474,Z2346,Z3940,Z474⟩,⟨(R u70 Z1102 70),(R u115 Z2683 115),(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R u96 Z1523 96),Z3076,(R u96 Z1523 96),(R u96 Z1523 96)⟩,⟨(R u57 Z2067 57),Z3579,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2191,Z3776,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u6 Z641 6),(R u112 Z2468 112),Z3986,(R u6 Z641 6)⟩,⟨(R Z1294 u25 25),Z2797,(R Z1294 u25 25),(R Z1294 u25 25)⟩,⟨Z1693,(R (R (R Z3207 u122 122) u125 125) u128 128),Z1693,Z1693⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2238,Z3863,(R u7 (R Z298 u5 5) 7)⟩,⟨Z847,(R (R Z2588 u113 113) u122 122),Z847,Z847⟩,⟨Z1385,Z2885,Z1385,Z1385⟩,⟨Z1803,Z3328,Z1803,Z1803⟩⟩,⟨⟨Z421,(R u112 Z2267 112),Z3908,Z421⟩,⟨Z976,Z2664,Z976,Z976⟩,⟨Z1417,(R u57 Z2952 57),Z1417,Z1417⟩,⟨(R u6 Z1923 6),Z3469,(R u6 Z1923 6),(R u6 Z1923 6)⟩⟩,⟨⟨Z493,(R u112 Z2369 112),Z3946,Z493⟩,⟨(R u71 Z1155 71),(R (R Z2747 u113 113) u125 125),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R u96 Z1561 96),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u57 Z2078 57),Z3661,(R u57 Z2078 57),(R u57 Z2078 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2138,Z3713,(R u65 Z21 65)⟩,⟨Z522,Z2395,Z3958,Z522⟩,⟨(R u121 (R u89 Z1249 89) 121),Z2758,(R u121 (R u89 Z1249 89) 121),(R u121 (R u89 Z1249 89) 121)⟩,⟨(R u127 Z1578 127),(R u57 Z3112 57),(R u127 Z1578 127),(R u127 Z1578 127)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2219 u105 105) u123 123),Z3829,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z694 7),(R u57 Z2496 57),Z3998,(R u7 Z694 7)⟩,⟨(R Z1344 u25 25),(R u127 Z2834 127),(R Z1344 u25 25),(R Z1344 u25 25)⟩,⟨Z1707,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z1707,Z1707⟩⟩,⟨⟨(R u71 Z309 71),(R u112 Z2254 112),Z3875,(R u71 Z309 71)⟩,⟨Z886,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z886,Z886⟩,⟨(R u96 Z1402 96),(R u57 Z2916 57),(R u96 Z1402 96),(R u96 Z1402 96)⟩,⟨Z1850,Z3339,Z1850,Z1850⟩⟩,⟨⟨Z434,Z2299,Z3920,Z434⟩,⟨Z1001,(R u115 Z2676 115),Z1001,Z1001⟩,⟨(R Z1450 u25 25),(R u57 Z3002 57),(R Z1450 u25 25),(R Z1450 u25 25)⟩,⟨(R u70 Z1949 70),Z3564,(R u70 Z1949 70),(R u70 Z1949 70)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2143,Z3722,(R u65 Z26 65)⟩,⟨Z552,(R u127 (R u112 Z2416 112) 127),Z3970,Z552⟩,⟨(R u121 (R u89 Z1257 89) 121),Z2781,(R u121 (R u89 Z1257 89) 121),(R u121 (R u89 Z1257 89) 121)⟩,⟨(R (R u96 Z1638 96) u128 128),Z3179,(R (R u96 Z1638 96) u128 128),(R (R u96 Z1638 96) u128 128)⟩⟩,⟨⟨(R u70 Z271 70),Z2225,Z3839,(R u70 Z271 70)⟩,⟨(R u71 Z732 71),Z2557,Z4010,(R u71 Z732 71)⟩,⟨(R u89 Z1360 89),(R u127 (R u115 Z2843 115) 127),(R u89 Z1360 89),(R u89 Z1360 89)⟩,⟨Z1746,Z3317,Z1746,Z1746⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2259,Z3897,(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z921 u51 51),Z2647,(R Z921 u51 51),(R Z921 u51 51)⟩,⟨(R u96 Z1407 96),(R u57 Z2926 57),(R u96 Z1407 96),(R u96 Z1407 96)⟩,⟨(R Z1875 u5 5),Z3375,(R Z1875 u5 5),(R Z1875 u5 5)⟩⟩,⟨⟨Z463,Z2329,Z3932,Z463⟩,⟨(R u6 Z1069 6),(R u115 Z2680 115),(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R u96 Z1511 96),Z3073,(R u96 Z1511 96),(R u96 Z1511 96)⟩,⟨(R u71 Z2004 71),Z3572,(R u71 Z2004 71),(R u71 Z2004 71)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z2167 u105 105) u122 122),Z3757,Z35⟩,⟨Z578,(R u127 Z2427 127),Z3980,Z578⟩,⟨(R Z1291 u25 25),Z2790,(R Z1291 u25 25),(R Z1291 u25 25)⟩,⟨(R u1 Z1659 1),Z3183,(R u1 Z1659 1),(R u1 Z1659 1)⟩⟩,⟨⟨(R u70 Z277 70),Z2232,Z3860,(R u70 Z277 70)⟩,⟨(R u1 Z808 1),Z2564,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1379,Z2875,Z1379,Z1379⟩,⟨(R u115 Z1786 115),Z3321,(R u115 Z1786 115),(R u115 Z1786 115)⟩⟩,⟨⟨(R u1 Z379 1),Z2264,Z3902,(R u1 Z379 1)⟩,⟨Z953,Z2661,Z953,Z953⟩,⟨(R u96 Z1412 96),(R u57 Z2949 57),(R u96 Z1412 96),(R u96 Z1412 96)⟩,⟨(R u6 Z1915 6),Z3412,(R u6 Z1915 6),(R u6 Z1915 6)⟩⟩,⟨⟨Z478,(R u112 Z2356 112),Z3941,Z478⟩,⟨(R u7 Z1120 7),Z2690,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨Z1526,Z3077,Z1526,Z1526⟩,⟨(R u57 Z2070 57),Z3589,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2193,Z3780,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z644 6),(R (R u112 Z2485 112) u128 128),Z3988,(R u6 Z644 6)⟩,⟨(R u89 Z1296 89),Z2802,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z1695,(R u127 Z3257 127),Z1695,Z1695⟩⟩,⟨⟨(R u71 Z301 71),Z2239,Z3866,(R u71 Z301 71)⟩,⟨Z849,(R (R Z2589 u113 113) u122 122),Z849,Z849⟩,⟨Z1389,(R Z2909 u128 128),Z1389,Z1389⟩,⟨Z1825,Z3331,Z1825,Z1825⟩⟩,⟨⟨Z424,(R u112 Z2268 112),Z3910,Z424⟩,⟨Z977,Z2665,Z977,Z977⟩,⟨(R u96 Z1418 96),(R u57 Z2953 57),(R u96 Z1418 96),(R u96 Z1418 96)⟩,⟨(R u6 Z1925 6),Z3498,(R u6 Z1925 6),(R u6 Z1925 6)⟩⟩,⟨⟨Z503,(R u112 Z2371 112),Z3948,Z503⟩,⟨Z1170,(R (R Z2752 u113 113) u125 125),Z1170,Z1170⟩,⟨(R u127 (R u96 Z1564 96) 127),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u127 (R u96 Z1564 96) 127),(R u127 (R u96 Z1564 96) 127)⟩,⟨(R u57 Z2080 57),Z3675,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2139,Z3715,(R u65 Z22 65)⟩,⟨Z525,(R (R Z2406 u48 48) u63 63),Z3960,Z525⟩,⟨(R u121 (R u89 Z1251 89) 121),Z2759,(R u121 (R u89 Z1251 89) 121),(R u121 (R u89 Z1251 89) 121)⟩,⟨(R u127 Z1579 127),(R u57 Z3122 57),(R u127 Z1579 127),(R u127 Z1579 127)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2220 u105 105) u123 123),Z3830,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z697 7),(R u57 Z2497 57),Z4002,(R u7 Z697 7)⟩,⟨(R Z1345 u25 25),(R u127 (R u115 Z2837 115) 127),(R Z1345 u25 25),(R Z1345 u25 25)⟩,⟨Z1727,(R (R u127 (R Z3262 u123 123) 127) u128 128),Z1727,Z1727⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u112 Z2255 112),Z3876,(R u71 (R Z314 u69 69) 71)⟩,⟨Z892,(R u115 (R Z2643 u113 113) 115),Z892,Z892⟩,⟨Z1404,(R u57 Z2917 57),Z1404,Z1404⟩,⟨Z1851,Z3341,Z1851,Z1851⟩⟩,⟨⟨Z437,(R (R Z2323 u105 105) u125 125),Z3922,Z437⟩,⟨Z1002,(R u115 Z2677 115),Z1002,Z1002⟩,⟨Z1481,(R u57 Z3003 57),Z1481,Z1481⟩,⟨(R u70 Z1951 70),Z3568,(R u70 Z1951 70),(R u70 Z1951 70)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2154,Z3724,(R u65 Z27 65)⟩,⟨Z574,(R u127 (R u112 Z2418 112) 127),Z3972,Z574⟩,⟨(R u121 (R u89 Z1258 89) 121),Z2784,(R u121 (R u89 Z1258 89) 121),(R u121 (R u89 Z1258 89) 121)⟩,⟨(R (R u96 Z1639 96) u128 128),Z3180,(R (R u96 Z1639 96) u128 128),(R (R u96 Z1639 96) u128 128)⟩⟩,⟨⟨(R u70 Z272 70),Z2226,Z3854,(R u70 Z272 70)⟩,⟨(R (R Z763 u32 32) u48 48),Z2560,Z4012,(R (R Z763 u32 32) u48 48)⟩,⟨(R Z1373 u123 123),(R u127 (R u115 Z2849 115) 127),(R Z1373 u123 123),(R Z1373 u123 123)⟩,⟨Z1748,Z3318,Z1748,Z1748⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u112 Z2260 112),Z3898,(R u71 (R u70 Z344 70) 71)⟩,⟨(R u115 Z933 115),Z2658,(R u115 Z933 115),(R u115 Z933 115)⟩,⟨(R u96 Z1408 96),(R u57 (R Z2929 u25 25) 57),(R u96 Z1408 96),(R u96 Z1408 96)⟩,⟨Z1883,Z3384,Z1883,Z1883⟩⟩,⟨⟨Z469,Z2334,Z3934,Z469⟩,⟨(R u6 Z1077 6),(R u115 Z2681 115),(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨(R u96 Z1520 96),Z3074,(R u96 Z1520 96),(R u96 Z1520 96)⟩,⟨Z2017,Z3574,Z2017,Z2017⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2168 u105 105) u122 122),Z3763,(R u70 (R u65 Z62 65) 70)⟩,⟨Z579,(R u112 Z2462 112),Z3982,Z579⟩,⟨(R Z1292 u25 25),Z2794,(R Z1292 u25 25),(R Z1292 u25 25)⟩,⟨(R u65 Z1670 65),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨(R u70 Z278 70),Z2233,Z3861,(R u70 Z278 70)⟩,⟨(R u89 (R u65 Z826 65) 89),Z2565,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,⟨Z1383,Z2880,Z1383,Z1383⟩,⟨Z1799,Z3325,Z1799,Z1799⟩⟩,⟨⟨(R u65 Z396 65),Z2265,Z3904,(R u65 Z396 65)⟩,⟨Z954,Z2662,Z954,Z954⟩,⟨(R u96 Z1413 96),(R u57 Z2950 57),(R u96 Z1413 96),(R u96 Z1413 96)⟩,⟨(R u6 Z1918 6),Z3432,(R u6 Z1918 6),(R u6 Z1918 6)⟩⟩,⟨⟨Z481,(R u112 Z2358 112),Z3942,Z481⟩,⟨(R u7 Z1127 7),Z2692,(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨Z1532,Z3078,Z1532,Z1532⟩,⟨(R u57 Z2072 57),Z3620,(R u57 Z2072 57),(R u57 Z2072 57)⟩⟩⟩,⟨⟨⟨Z88,Z2194,Z3782,Z88⟩,⟨(R u6 Z653 6),(R (R u112 Z2486 112) u128 128),Z3992,(R u6 Z653 6)⟩,⟨(R u89 Z1297 89),Z2803,(R u89 Z1297 89),(R u89 Z1297 89)⟩,⟨Z1696,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z1696,Z1696⟩⟩,⟨⟨(R u71 Z302 71),(R u112 Z2250 112),Z3868,(R u71 Z302 71)⟩,⟨Z856,(R (R Z2591 u113 113) u122 122),Z856,Z856⟩,⟨Z1390,(R Z2910 u128 128),Z1390,Z1390⟩,⟨Z1827,Z3333,Z1827,Z1827⟩⟩,⟨⟨Z425,Z2273,Z3912,Z425⟩,⟨Z979,Z2667,Z979,Z979⟩,⟨(R u96 Z1419 96),(R u57 Z2954 57),(R u96 Z1419 96),(R u96 Z1419 96)⟩,⟨Z1926,Z3505,Z1926,Z1926⟩⟩,⟨⟨Z510,Z2380,Z3950,Z510⟩,⟨Z1176,Z2753,Z1176,Z1176⟩,⟨(R u127 (R u96 Z1567 96) 127),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u127 (R u96 Z1567 96) 127),(R u127 (R u96 Z1567 96) 127)⟩,⟨(R u57 Z2081 57),Z3707,(R u57 Z2081 57),(R u57 Z2081 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2140,Z3716,(R u65 Z23 65)⟩,⟨Z526,(R u127 (R u112 Z2411 112) 127),Z3962,Z526⟩,⟨(R u121 (R u89 Z1252 89) 121),Z2764,(R u121 (R u89 Z1252 89) 121),(R u121 (R u89 Z1252 89) 121)⟩,⟨(R u96 Z1614 96),(R u57 Z3123 57),(R u96 Z1614 96),(R u96 Z1614 96)⟩⟩,⟨⟨Z161,(R (R Z2222 u105 105) u123 123),Z3833,Z161⟩,⟨(R u7 Z706 7),(R u57 Z2506 57),Z4006,(R u7 Z706 7)⟩,⟨(R Z1346 u25 25),(R u127 Z2840 127),(R Z1346 u25 25),(R Z1346 u25 25)⟩,⟨Z1733,(R u127 (R (R Z3263 u123 123) u125 125) 127),Z1733,Z1733⟩⟩,⟨⟨Z315,(R u112 Z2256 112),Z3881,Z315⟩,⟨Z898,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z898,Z898⟩,⟨Z1405,(R u57 Z2921 57),Z1405,Z1405⟩,⟨Z1852,Z3372,Z1852,Z1852⟩⟩,⟨⟨Z440,(R (R Z2325 u105 105) u125 125),Z3926,Z440⟩,⟨Z1003,(R u115 Z2678 115),Z1003,Z1003⟩,⟨Z1486,(R u57 Z3015 57),Z1486,Z1486⟩,⟨(R u7 Z1971 7),Z3569,(R u7 Z1971 7),(R u7 Z1971 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z2164 u105 105) u122 122),Z3733,(R u65 Z33 65)⟩,⟨Z575,(R u127 Z2422 127),Z3974,Z575⟩,⟨(R u89 Z1263 89),Z2787,(R u89 Z1263 89),(R u89 Z1263 89)⟩,⟨(R u1 Z1644 1),Z3181,(R u1 Z1644 1),(R u1 Z1644 1)⟩⟩,⟨⟨(R u70 Z273 70),Z2227,Z3858,(R u70 Z273 70)⟩,⟨(R u112 (R u96 Z784 96) 112),Z2562,Z4067,(R u112 (R u96 Z784 96) 112)⟩,⟨Z1375,(R u127 (R u115 Z2850 115) 127),Z1375,Z1375⟩,⟨Z1751,Z3319,Z1751,Z1751⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u112 Z2261 112),Z3900,(R u71 (R u70 Z345 70) 71)⟩,⟨(R u115 Z937 115),Z2659,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨Z1410,(R u57 Z2947 57),Z1410,Z1410⟩,⟨(R Z1901 u69 69),Z3385,(R Z1901 u69 69),(R Z1901 u69 69)⟩⟩,⟨⟨Z472,Z2335,Z3936,Z472⟩,⟨(R u70 Z1099 70),(R u115 Z2682 115),(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R u96 Z1522 96),Z3075,(R u96 Z1522 96),(R u96 Z1522 96)⟩,⟨(R u112 Z2054 112),Z3578,(R u112 Z2054 112),(R u112 Z2054 112)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2170,Z3775,(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z627 u69 69),(R u112 Z2465 112),Z3984,(R Z627 u69 69)⟩,⟨(R Z1293 u25 25),Z2796,(R Z1293 u25 25),(R Z1293 u25 25)⟩,⟨(R (R Z1687 u105 105) u113 113),(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z2237,Z3862,(R u70 (R Z280 u69 69) 70)⟩,⟨Z845,Z2567,Z845,Z845⟩,⟨Z1384,Z2881,Z1384,Z1384⟩,⟨Z1800,Z3326,Z1800,Z1800⟩⟩,⟨⟨(R u89 (R u65 Z408 65) 89),(R u112 Z2266 112),Z3906,(R u89 (R u65 Z408 65) 89)⟩,⟨Z975,Z2663,Z975,Z975⟩,⟨(R u96 Z1414 96),(R u57 Z2951 57),(R u96 Z1414 96),(R u96 Z1414 96)⟩,⟨(R u6 Z1920 6),Z3437,(R u6 Z1920 6),(R u6 Z1920 6)⟩⟩,⟨⟨Z484,(R u112 Z2367 112),Z3944,Z484⟩,⟨(R u71 Z1146 71),Z2719,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨Z1534,Z3098,Z1534,Z1534⟩,⟨(R u57 Z2076 57),Z3656,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2195,Z3783,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z668 70),(R (R u112 Z2487 112) u128 128),Z3994,(R u70 Z668 70)⟩,⟨(R Z1321 u122 122),Z2804,(R Z1321 u122 122),(R Z1321 u122 122)⟩,⟨Z1704,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z1704,Z1704⟩⟩,⟨⟨(R u71 Z303 71),Z2252,Z3873,(R u71 Z303 71)⟩,⟨Z858,(R (R Z2592 u113 113) u122 122),Z858,Z858⟩,⟨Z1391,(R Z2911 u128 128),Z1391,Z1391⟩,⟨Z1848,Z3335,Z1848,Z1848⟩⟩,⟨⟨Z431,Z2276,Z3916,Z431⟩,⟨Z998,(R u115 Z2674 115),Z998,Z998⟩,⟨(R u96 Z1420 96),(R u57 Z2955 57),(R u96 Z1420 96),(R u96 Z1420 96)⟩,⟨(R u70 Z1940 70),Z3512,(R u70 Z1940 70),(R u70 Z1940 70)⟩⟩,⟨⟨Z516,Z2382,Z3952,Z516⟩,⟨Z1212,Z2754,Z1212,Z1212⟩,⟨(R u127 (R u96 Z1569 96) 127),(R u57 Z3110 57),(R u127 (R u96 Z1569 96) 127),(R u127 (R u96 Z1569 96) 127)⟩,⟨(R u57 Z2083 57),Z3708,(R u57 Z2083 57),(R u57 Z2083 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1691683 ok1691683)
