import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391779) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 116558433779736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1646665) (lf 66527500755017)) (node (node (lf 1695889) (lf 3424585) (lf 1695889) (lf 1695889)) (node (lf 401453) (lf 125358553464916) (lf 401453) (lf 401453)) (lf 14966972619) (lf 1957999)) (node (node (lf 963857191877664902) (lf 3375481) (lf 963857191877664902) (lf 963857191877664902)) (lf 136901614280873) (lf 136903762026697) (lf 2089175)) (node (node (lf 2080595991) (lf 12080021511) (lf 2080595991) (lf 2080595991)) (lf 139650795946142) (lf 122610245099727) (lf 141303956250849))) (node (node (node (lf 73733) (lf 3522857) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 119858042454056) (lf 127005338427555) (lf 127005338427555)) (lf 128107668971721) (lf 128108608659625)) (node (node (lf 1712273) (lf 3539285) (lf 1712273) (lf 1712273)) (node (lf 4228243495) (lf 123159932829786) (lf 4228243495) (lf 4228243495)) (lf 132505178595533) (lf 110621361578709332567638062)) (node (node (lf 119307280490633) (lf 3408255) (lf 119307280490633) (lf 119307280490633)) (lf 855787295844155546) (lf 14899962058) (lf 136904835801273)) (node (node (lf 2214846489) (lf 15435874311) (lf 2214846489) (lf 2214846489)) (lf 111063963566275) (lf 1585320401457348688) (lf 3482023))) (node (node (node (lf 1630343) (lf 3522869) (lf 1630343) (lf 1630343)) (node (lf 128104984289447) (lf 126455917625396) (lf 128104984289447) (lf 128104984289447)) (lf 120410416439491) (lf 9150666052579048063176)) (node (node (lf 46731190542357) (lf 3375457) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719401) (lf 128658162139236) (lf 3288719401) (lf 3288719401)) (lf 186922681532436) (lf 9372026984762366017742)) (node (node (lf 102815008792731) (lf 12482723845) (lf 102815008792731) (lf 102815008792731)) (lf 95509714816837451367415836) (lf 68725987057693) (lf 8389369917)) (node (node (lf 2617548835) (lf 12080021521) (lf 2617548835) (lf 2617548835)) (lf 125907840311491) (lf 9445746397715736690848) (lf 3211535))) (node (node (node (lf 1417361) (lf 3547567) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (lf 114362968260804) (lf 8389533803)) (node (node (lf 7822122132367603810436) (lf 3506535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 169328817643540) (lf 139654083887216) (lf 169328817643540) (lf 169328817643540)) (lf 122610110881991) (lf 132507192074417)) (node (node (lf 6241394717) (lf 15704342533) (lf 6241394717) (lf 6241394717)) (lf 4228341791) (lf 69825364451415) (lf 141304358887647)) (node (node (lf 55528894341157) (lf 15435874321) (lf 55528894341157) (lf 55528894341157)) (lf 56630687899719) (lf 1612349146718330918) (lf 3277079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227941) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 125354526933016) (lf 56627600613411) (lf 56627600613411)) (lf 12101424440460528091144) (lf 62129454227529)) (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 136353669906516) (lf 11879686315) (lf 11879686315)) (lf 16040845519) (lf 62129856929839)) (node (node (lf 13745439023113) (lf 3473785) (lf 13745439023113) (lf 13745439023113)) (lf 136351858458792) (lf 123709622395033) (lf 25233924200)) (node (node (lf 10805829787) (lf 13422362631) (lf 10805829787) (lf 10805829787)) (lf 4228259873) (lf 140202699612319) (lf 1157564758855909600))) (node (node (node (lf 1122437) (lf 3309867) (lf 1122437) (lf 1122437)) (node (lf 1035923583015338118) (lf 128654135607336) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8560226109437932765320) (lf 136904835915945)) (node (node (lf 1812127763) (lf 3473751) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 131956025983066) (lf 11879702699) (lf 11879702699)) (lf 123709085556937) (lf 132507192090831)) (node (node (lf 119309428007049) (lf 1105925) (lf 119309428007049) (lf 119309428007049)) (lf 4094124085) (lf 122060489179290) (lf 1024091)) (node (node (lf 53328528777241) (lf 16107044871) (lf 53328528777241) (lf 53328528777241)) (lf 46734412128323) (lf 1585320401323032608) (lf 3178761))) (node (node (node (lf 79791760533807327459983364) (lf 3473719) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521225897) (lf 138550545711156) (lf 128105521225897) (lf 128105521225897)) (lf 981897982156300482) (lf 9150666052578913616040)) (node (node (lf 83418980732527781374738436) (lf 3490145) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7583703081) (lf 139653278580836) (lf 7583703081) (lf 7583703081)) (lf 118761551593620) (lf 9372026984762097385646)) (node (node (lf 120409073885339) (lf 14227767301) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021037) (lf 105181121517887267174711324) (lf 17181941948)) (node (node (lf 11476967587) (lf 13422362641) (lf 11476967587) (lf 11476967587)) (lf 125908377215173) (lf 6778560549) (lf 3326223))) (node (node (node (lf 1417373) (lf 3457347) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 119860189937736) (lf 129205167038635) (lf 129205167038635)) (lf 7449747535) (lf 7181475917)) (node (node (lf 1677910035) (lf 3309933) (lf 1677910035) (lf 1677910035)) (lf 103916265447573) (lf 123709622509781) (lf 132506789224625)) (node (node (lf 10805813403) (lf 16643981317) (lf 10805813403) (lf 10805813403)) (lf 1040447) (lf 105784551419033653416149022) (lf 17114587327)) (node (node (lf 99517145063587) (lf 16107044881) (lf 99517145063587) (lf 99517145063587)) (lf 56630687948871) (lf 16040927463) (lf 3490073)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 3154436131) (lf 136349643374616) (lf 3154436131) (lf 3154436131)) (lf 128106595147973) (lf 57731139051561)) (node (node (lf 1187857) (lf 3211601) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 123159664394326) (lf 12685025453) (lf 12685025453)) (lf 62127843434569) (lf 69826572574799)) (node (node (lf 1261025489527685140) (lf 3187075) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4094124075) (lf 8265118743802991411352) (lf 25233924200)) (node (node (lf 10671579287) (lf 14362001415) (lf 10671579287) (lf 10671579287)) (lf 175926021586976) (lf 8265145767599913156766) (lf 3195139))) (node (node (node (lf 1105927) (lf 3244337) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 139649252048936) (lf 57727649128487) (lf 57727649128487)) (lf 1663051) (lf 132506789388457)) (node (node (lf 10403111059) (lf 3391835) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 125359358771296) (lf 11745452199) (lf 11745452199)) (lf 8265082710607389065360) (lf 132507192058031)) (node (node (lf 7969822186296669536392) (lf 1089553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064504349) (lf 53332555816989) (lf 1040443)) (node (node (lf 88521357631641) (lf 16912449543) (lf 88521357631641) (lf 88521357631641)) (lf 55531042054213) (lf 141302345490593) (lf 3326217))) (node (node (node (lf 7379382255801213173892) (lf 3440955) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560081976655523119240) (lf 117660227125306) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6241787981) (lf 7449960491)) (node (node (lf 99516339626131) (lf 3424613) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849705) (lf 138553901154406) (lf 132503030849705) (lf 132503030849705)) (lf 118761551593620) (lf 7584210993)) (node (node (lf 120409073868947) (lf 14630469637) (lf 120409073868947) (lf 120409073868947)) (lf 851282596235411612) (lf 69825498701915) (lf 8523735135)) (node (node (lf 29139809902627) (lf 14362001425) (lf 29139809902627) (lf 29139809902627)) (lf 8412670170696942895236) (lf 15571132580) (lf 3178773))) (node (node (node (lf 253969) (lf 3342661) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 128656283091016) (lf 129205167022243) (lf 129205167022243)) (lf 6375989319) (lf 7584129069)) (node (node (lf 5838675991) (lf 3309935) (lf 5838675991) (lf 5838675991)) (lf 101167217803412) (lf 123709622509769) (lf 1085498367650955440)) (node (node (lf 12684894365) (lf 17046683653) (lf 12684894365) (lf 12684894365)) (lf 8523341871) (lf 123710025195727) (lf 141304359002353)) (node (node (lf 125906229436579) (lf 16912449553) (lf 125906229436579) (lf 125906229436579)) (lf 113812943986883) (lf 1908841) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 102265856147496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 114912455598217) (lf 66527500509225)) (node (node (lf 663569) (lf 3391829) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 131955757547606) (lf 3288719403) (lf 3288719403)) (lf 62128917192777) (lf 61030076833839)) (node (node (lf 101715094462601) (lf 3309947) (lf 101715094462601) (lf 101715094462601)) (lf 103916399583387) (lf 1794139) (lf 16712016089)) (node (node (lf 14966579351) (lf 15033171975) (lf 14966579351) (lf 14966579351)) (lf 1450199766641705027) (lf 53332690051153) (lf 3326211))) (node (node (node (lf 581639) (lf 3391797) (lf 581639) (lf 581639)) (node (lf 10920940888539839889416) (lf 117659824472116) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 129206509478091) (lf 136905372803273)) (node (node (lf 29139004465171) (lf 3162463) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452263) (lf 136354475212896) (lf 16040452263) (lf 16040452263)) (lf 1744981) (lf 131407411994831)) (node (node (lf 50029725442067) (lf 11274616837) (lf 50029725442067) (lf 50029725442067)) (lf 8389107765) (lf 53332555767885) (lf 13946306041454304903226)) (node (node (lf 1008894837821505680) (lf 10200743953) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 112713432342723) (lf 1153045214564909264) (lf 3260685))) (node (node (node (lf 630801) (lf 3408193) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (lf 761933) (lf 130857655943338)) (node (node (lf 117108525703317) (lf 3359079) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080961228892078224) (lf 138554169589866) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 188022797295638) (lf 62129454063665)) (node (node (lf 1286173) (lf 15301640197) (lf 1286173) (lf 1286173)) (lf 1135011022027194524) (lf 53332690001951) (lf 1720444884026638398)) (node (node (lf 55528894275619) (lf 15033171985) (lf 55528894275619) (lf 55528894275619)) (lf 47833655337027) (lf 1892455) (lf 3326229))) (node (node (node (lf 647215) (lf 3260743) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 139651399532616) (lf 3288703019) (lf 3288703019)) (lf 14027448519) (lf 8389435437)) (node (node (lf 87421443301523) (lf 3441009) (lf 87421443301523) (lf 87421443301523)) (lf 20804255766) (lf 136903762043033) (lf 2089209)) (node (node (lf 2214846491) (lf 1187975) (lf 2214846491) (lf 2214846491)) (lf 105015844126878) (lf 140202833862871) (lf 141304358904033)) (node (node (lf 125906229502117) (lf 92369177608216) (lf 125906229502117) (lf 125906229502117)) (lf 8486430125394151096454) (lf 57731273498665) (lf 3244321))))) (node (node (node (node (node (lf 286739) (lf 3522851) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 117657945423896) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 40136939708425) (lf 66527500754985)) (node (node (lf 1302663) (lf 3457353) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 126458065109076) (lf 4094009381) (lf 4094009381)) (lf 16040714443) (lf 62129856929895)) (node (node (lf 963857191810515078) (lf 3408249) (lf 963857191810515078) (lf 963857191810515078)) (lf 136901614280857) (lf 119311307448473) (lf 1892567)) (node (node (lf 4228112407) (lf 12080701492) (lf 4228112407) (lf 4228112407)) (lf 1144019321196232862) (lf 140202699612375) (lf 1157564759124410608))) (node (node (node (lf 172037) (lf 3162411) (lf 172037) (lf 172037)) (node (lf 783718705347707014) (lf 123156577386536) (lf 783718705347707014) (lf 783718705347707014)) (lf 128107668906121) (lf 132506789404873)) (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 125358956118106) (lf 7449468967) (lf 7449468967)) (lf 123709085573321) (lf 110621361574202983892762670)) (node (node (lf 119309428007061) (lf 3441023) (lf 119309428007061) (lf 119309428007061)) (lf 103366643761306) (lf 14899962010) (lf 1153058409375531192)) (node (node (lf 53328528793625) (lf 15436144742) (lf 53328528793625) (lf 53328528793625)) (lf 1613893) (lf 1585320401457348640) (lf 3514795))) (node (node (node (lf 1122313) (lf 3359031) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 128654940913716) (lf 128104984289445) (lf 128104984289445)) (lf 129206509461699) (lf 9150666052579048063144)) (node (node (lf 46732801155093) (lf 3408225) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703087) (lf 131956697071716) (lf 7583703087) (lf 7583703087)) (lf 1531274456545656852) (lf 9372026984762366017710)) (node (node (lf 120407194837147) (lf 12483338298) (lf 120407194837147) (lf 120407194837147)) (lf 103916399665325) (lf 68725718556749) (lf 2097405)) (node (node (lf 2885984291) (lf 12080783412) (lf 2885984291) (lf 2885984291)) (lf 125908377182403) (lf 1153045214162190496) (lf 3244303))) (node (node (node (lf 1679505) (lf 3359043) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 139650460008506) (lf 129204361732267) (lf 129204361732267)) (lf 1695823) (lf 7584178253)) (node (node (lf 7822230220957683957892) (lf 3539303) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 169328347742228) (lf 138555109113976) (lf 169328347742228) (lf 169328347742228)) (lf 14967054551) (lf 141303419363505)) (node (node (lf 4093878293) (lf 15704563818) (lf 4093878293) (lf 4093878293)) (lf 8523341883) (lf 52232909938719) (lf 141304358756543)) (node (node (lf 88253503491431971867082756) (lf 15436226662) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 47834057990211) (lf 1612345848116068390) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 126454038577176) (lf 3154452519) (lf 3154452519)) (lf 12101532526851584983048) (lf 62129454227497)) (node (node (lf 1695903) (lf 3195211) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 138552693194836) (lf 11611234469) (lf 11611234469)) (lf 8781650092566125297862) (lf 69826572574823)) (node (node (lf 18143619768329) (lf 3506553) (lf 18143619768329) (lf 18143619768329)) (lf 136351858458776) (lf 136904298930329) (lf 25233924200)) (node (node (lf 10805829783) (lf 13422878792) (lf 10805829783) (lf 10805829783)) (lf 4094042145) (lf 140202699579599) (lf 1157563659344281824))) (node (node (node (lf 1220741) (lf 3457327) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 131952670539816) (lf 1384489) (lf 1384489)) (lf 8560262138234951729288) (lf 128108608430249)) (node (node (lf 1234000593027235859) (lf 3490135) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11879702695) (lf 136354072559706) (lf 11879702695) (lf 11879702695)) (lf 132505178579145) (lf 132507192090799)) (node (node (lf 6789122479188201341064) (lf 1089543) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094124077) (lf 53332555817045) (lf 1024059)) (node (node (lf 6509830173) (lf 16107233392) (lf 6509830173) (lf 6509830173)) (lf 55531042021443) (lf 123710025179345) (lf 3211529))) (node (node (node (lf 79791760605864921497911300) (lf 3506487) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289417) (lf 139650057355316) (lf 128104984289417) (lf 128104984289417)) (lf 1053955576194228418) (lf 1925227)) (node (node (lf 86321931657363) (lf 3514795) (lf 86321931657363) (lf 86321931657363)) (node (lf 91882494582086001678942224) (lf 128658296356966) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14497259668) (lf 9372022478413690945710)) (node (node (lf 102815008776339) (lf 14228168788) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021021) (lf 1826911) (lf 2072764)) (node (node (lf 11476983971) (lf 13422960712) (lf 11476983971) (lf 11476983971)) (lf 125908377247941) (lf 1603338648727093284) (lf 3391763))) (node (node (node (lf 1679517) (lf 3490115) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 123158724870216) (lf 102816082649251) (lf 102816082649251)) (lf 5302214727) (lf 7181475885)) (node (node (lf 47830433718291) (lf 3342701) (lf 47830433718291) (lf 47830433718291)) (lf 103915996881045) (lf 119311441764553) (lf 141303419117745)) (node (node (lf 10537361557) (lf 16644087928) (lf 10537361557) (lf 10537361557)) (lf 8523341871) (lf 105785658228184424664121374) (lf 140203773386943)) (node (node (lf 125905424130211) (lf 16107315312) (lf 125905424130211) (lf 125905424130211)) (lf 98530627489893313900199942) (lf 15638257831) (lf 3522841)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 138548666662936) (lf 56628003266595) (lf 56628003266595)) (lf 128107132035271) (lf 66528037642313)) (node (node (lf 139273) (lf 3260753) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 125358687682646) (lf 12684992677) (lf 12684992677)) (lf 62128917192783) (lf 69826572574767)) (node (node (lf 1261021641035644936) (lf 3195259) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11584834534455803985946) (lf 9150593986187843240088) (lf 17249018089)) (node (node (lf 12819095707) (lf 14362402902) (lf 12819095707) (lf 12819095707)) (lf 175925887369248) (lf 9371954918371161194654) (lf 3219847))) (node (node (node (lf 73735) (lf 3260721) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 102266661453876) (lf 26940786647049) (lf 26940786647049)) (lf 12175328513094859710530) (lf 136904835899593)) (node (node (lf 84672462880915) (lf 3195229) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226795) (lf 126458870415456) (lf 12819226795) (lf 12819226795)) (lf 8855378520966094717072) (lf 140203907735759)) (node (node (lf 7969822190145161576584) (lf 1187973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723570860085) (lf 51133398294605) (lf 876635)) (node (node (lf 123705863954589) (lf 16912539772) (lf 123705863954589) (lf 123705863954589)) (lf 55531042086981) (lf 141302345441489) (lf 3178765))) (node (node (node (lf 7379454313395251101828) (lf 3277117) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118005452542083208) (lf 119859250413626) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 663629) (lf 131407411765419)) (node (node (lf 117108525670547) (lf 3457381) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 139653412798566) (lf 132503030833321) (lf 132503030833321)) (lf 1761367) (lf 62129856913457)) (node (node (lf 837756402579759250) (lf 14630821978) (lf 837756402579759250) (lf 837756402579759250)) (lf 1135011022429913260) (lf 53332690034719) (lf 8523735103)) (node (node (lf 55528088969251) (lf 14362484822) (lf 55528088969251) (lf 55528088969251)) (lf 8412670172895966150788) (lf 127558718357668) (lf 3195157))) (node (node (node (lf 385041) (lf 3162439) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 131954818023496) (lf 837765199746654370) (lf 837765199746654370)) (lf 7449731143) (lf 8389533773)) (node (node (lf 5838659603) (lf 3342703) (lf 5838659603) (lf 5838659603)) (lf 103366241058964) (lf 123709622509721) (lf 1153054011731607728)) (node (node (lf 12684861589) (lf 17046741118) (lf 12684861589) (lf 12684861589)) (lf 8523341855) (lf 140202833862875) (lf 141304359002337)) (node (node (lf 99517413531813) (lf 16912621692) (lf 99517413531813) (lf 99517413531813)) (lf 118210990497987) (lf 62129454243941) (lf 3326235)))) (node (node (node (node (lf 1597603) (lf 3424553) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 109962437656616) (lf 96218610196643) (lf 96218610196643)) (lf 128107668906181) (lf 132506789404901)) (node (node (lf 1187977) (lf 3424597) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 136353804124246) (lf 3288719399) (lf 3288719399)) (lf 101553310987325458780586000) (lf 69826438291535)) (node (node (lf 119307280507017) (lf 3416479) (lf 119307280507017) (lf 119307280507017)) (lf 105015911211163) (lf 6376104027) (lf 16712016057)) (node (node (lf 14966841503) (lf 15033491552) (lf 14966841503) (lf 14966841503)) (lf 13356277955) (lf 53332690051105) (lf 3350935))) (node (node (node (lf 1122439) (lf 3424565) (lf 1122439) (lf 1122439)) (node (lf 10920940892388331929608) (lf 119858847760436) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 120410282221763) (lf 136905372803241)) (node (node (lf 46731190509587) (lf 3277151) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040583343) (lf 138553498501216) (lf 16040583343) (lf 16040583343)) (lf 51132995510293) (lf 131407411994799)) (node (node (lf 10404224882845128286226) (lf 11275378728) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8389107757) (lf 68725987057749) (lf 2072701)) (node (node (lf 1008894837821472912) (lf 10201735192) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 117111478853827) (lf 1013431976446263456) (lf 3293453))) (node (node (node (lf 630829) (lf 3440961) (lf 630829) (lf 630829)) (node (lf 58826892337187) (lf 128655343566906) (lf 58826892337187) (lf 58826892337187)) (lf 14027432139) (lf 15772237994)) (node (node (lf 117110136316053) (lf 3408231) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482805) (lf 139653681234026) (lf 1482805) (lf 1482805)) (lf 188022327394326) (lf 13577312605488242360368)) (node (node (lf 2214830107) (lf 15301910628) (lf 2214830107) (lf 2214830107)) (lf 1564735) (lf 69825498701903) (lf 17249067247)) (node (node (lf 29140078370853) (lf 15033573472) (lf 29140078370853) (lf 29140078370853)) (lf 56629748359235) (lf 57731273252903) (lf 3162391))) (node (node (node (lf 9961593105864873607174) (lf 3342663) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 117661971955796) (lf 3020251173) (lf 3020251173)) (lf 14966989007) (lf 13429734147099646853164)) (node (node (lf 118207768879251) (lf 3457393) (lf 118207768879251) (lf 118207768879251)) (lf 20804059158) (lf 123709622493385) (lf 2040039)) (node (node (lf 2214846487) (lf 10200743943) (lf 2214846487) (lf 2214846487)) (lf 139650796044462) (lf 123710025162911) (lf 141304224751857)) (node (node (lf 6641602578041397330052) (lf 98966247473176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8486466154191170060422) (lf 66528037642343) (lf 3277089))))) (node (node (node (node (node (lf 548883) (lf 3178789) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 119856968712216) (lf 1368103) (lf 1368103)) (lf 44535120437257) (lf 57731273269289)) (node (node (lf 1433735) (lf 3490121) (lf 1433735) (lf 1433735)) (node (lf 368677) (lf 128657088397396) (lf 368677) (lf 368677)) (lf 14966972615) (lf 69826572574827)) (node (node (lf 1253401) (lf 3424633) (lf 1253401) (lf 1253401)) (lf 136901614182553) (lf 136903762026649) (lf 139654621610198)) (node (node (lf 6375596055) (lf 12482723847) (lf 6375596055) (lf 6375596055)) (lf 4228358193) (lf 122610245099679) (lf 1157564759124410592))) (node (node (node (lf 303109) (lf 3195179) (lf 303109) (lf 303109)) (node (lf 1035920284480454790) (lf 125355600674856) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8560262142083443769540) (lf 132506789404841)) (node (node (lf 1543675923) (lf 3408215) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 126458467762266) (lf 7449600047) (lf 7449600047)) (lf 132505178595529) (lf 132507192090855)) (node (node (lf 101715631349897) (lf 3506559) (lf 101715631349897) (lf 101715631349897)) (lf 104466155389082) (lf 122060489179290) (lf 1040509)) (node (node (lf 6509830175) (lf 15704342535) (lf 6509830175) (lf 6509830175)) (lf 46734143692867) (lf 12986944728738600452128) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 3408183) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 131953475846196) (lf 128105521160357) (lf 128105521160357)) (lf 129207314800843) (lf 9150634525732254580904)) (node (node (lf 46732801187861) (lf 3440993) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703017) (lf 136354743648356) (lf 3288703017) (lf 3288703017)) (lf 119311307415701) (lf 8855513644349823500462)) (node (node (lf 102814874558611) (lf 13422362629) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665309) (lf 68725718556701) (lf 17181941948)) (node (node (lf 1306066984232058915) (lf 12482723857) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 117111747322053) (lf 1876069) (lf 3260687))) (node (node (node (lf 1286277) (lf 3391811) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 116561655005256) (lf 102815948431523) (lf 102815948431523)) (lf 5436465223) (lf 7584178221)) (node (node (lf 7822230220957885309060) (lf 3178861) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1387141674136010772) (lf 139654620758136) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14967038103) (lf 141303419314385)) (node (node (lf 6241361941) (lf 16107044869) (lf 6241361941) (lf 6241361941)) (lf 516143) (lf 69825364418639) (lf 17114718431)) (node (node (lf 88255274378863047984037892) (lf 15704342545) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 56630151012419) (lf 13208364209916567142438) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 128653061865496) (lf 56628003282983) (lf 56628003282983)) (lf 12101532530700077023240) (lf 66527500738633)) (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 139652204838996) (lf 12684992683) (lf 12684992683)) (lf 1712209) (lf 62129856897103)) (node (node (lf 18143619751945) (lf 3539321) (lf 18143619751945) (lf 18143619751945)) (lf 136351858360472) (lf 136903761928345) (lf 3080313)) (node (node (lf 12819112095) (lf 14227767303) (lf 12819112095) (lf 12819112095)) (lf 175926021685296) (lf 140202699579551) (lf 3162371))) (node (node (node (lf 1351813) (lf 3178801) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 136350717116456) (lf 26940786663461) (lf 26940786663461)) (lf 8560262142083443769480) (lf 136905372803301)) (node (node (lf 10134659219) (lf 3539287) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 138553095848026) (lf 12819243183) (lf 12819243183)) (lf 132506252353741) (lf 140203907735783)) (node (node (lf 7969714099905612644488) (lf 1106053) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094124061) (lf 53332555817037) (lf 1040491)) (node (node (lf 6509830169) (lf 16643981319) (lf 6509830169) (lf 6509830169)) (lf 46734412161093) (lf 141302345490649) (lf 3227913))) (node (node (node (lf 110512261243017) (lf 3522871) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 109963645616186) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1679437) (lf 909419)) (node (node (lf 99516071190675) (lf 3375461) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524526761) (lf 131956831289446) (lf 97318524526761) (lf 97318524526761)) (lf 118761551593620) (lf 1974385)) (node (node (lf 120407194820755) (lf 14362001413) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971885) (lf 53332690034775) (lf 17181941948)) (node (node (lf 93469629776035) (lf 14227767313) (lf 93469629776035) (lf 93469629776035)) (lf 7822338331541218279556) (lf 128108474179749) (lf 3424531))) (node (node (node (lf 1679533) (lf 3178821) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 125357748158536) (lf 129204361715875) (lf 129204361715875)) (lf 6375989323) (lf 8389533797)) (node (node (lf 2080579607) (lf 3162479) (lf 2080579607) (lf 2080579607)) (lf 103366442524836) (lf 136903762043093) (lf 1153054011731804368)) (node (node (lf 12684861595) (lf 16912449541) (lf 12684861595) (lf 12684861595)) (lf 8523341855) (lf 105785658223678075989245982) (lf 1153061708313116862)) (node (node (lf 99517413499043) (lf 16643981329) (lf 99517413499043) (lf 99517413499043)) (lf 98531217785703672605851654) (lf 128108608413863) (lf 3162395)))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 6912532515) (lf 139648178307096) (lf 6912532515) (lf 6912532515)) (lf 119311039013061) (lf 66528037642281)) (node (node (lf 270353) (lf 3342673) (lf 270353) (lf 270353)) (node (lf 846773498580123812) (lf 126458199326806) (lf 846773498580123812) (lf 846773498580123812)) (lf 53331750395977) (lf 69826438324327)) (node (node (lf 1261025489527685128) (lf 3219847) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105016045559979) (lf 9150562459341049888920) (lf 17249018073)) (node (node (lf 14966579355) (lf 14630469639) (lf 14966579355) (lf 14966579355)) (lf 1597507) (lf 9371954918370892693662) (lf 3227907))) (node (node (node (lf 188423) (lf 3309873) (lf 188423) (lf 188423)) (node (lf 10920688686960707141640) (lf 109963242962996) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12175328519692063703115) (lf 136904835899561)) (node (node (lf 1220629) (lf 3277149) (lf 1220629) (lf 1220629)) (node (lf 16040452267) (lf 128657893703776) (lf 16040452267) (lf 16040452267)) (lf 8855446076609906966672) (lf 140203907735727)) (node (node (lf 7969822190145161560200) (lf 10200743941) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094074925) (lf 68725718605909) (lf 876603)) (node (node (lf 123705863954585) (lf 17046683655) (lf 123705863954585) (lf 123705863954585)) (lf 97926090784102505085681668) (lf 141302345441441) (lf 3195149))) (node (node (node (lf 237585) (lf 3350935) (lf 237585) (lf 237585)) (node (lf 8560118009301034123400) (lf 123157785346106) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6241755205) (lf 15973834954)) (node (node (lf 117110136283283) (lf 3506533) (lf 117110136283283) (lf 117110136283283)) (node (lf 797232803100295312) (lf 131957099724906) (lf 797232803100295312) (lf 797232803100295312)) (lf 52232641372183) (lf 62129856716849)) (node (node (lf 981871590655615122) (lf 15033171973) (lf 981871590655615122) (lf 981871590655615122)) (lf 1135011022429913244) (lf 53332690001999) (lf 8523604031)) (node (node (lf 29140078338083) (lf 14630469649) (lf 29140078338083) (lf 29140078338083)) (lf 8412670172896167501956) (lf 15369535652) (lf 3227925))) (node (node (node (lf 647185) (lf 3211591) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 136352864600136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7449862223) (lf 8389533741)) (node (node (lf 5838725143) (lf 3375473) (lf 5838725143) (lf 5838725143)) (lf 4228177943) (lf 136903762043081) (lf 9445818464106941382832)) (node (node (lf 846764701413228692) (lf 1187847) (lf 846764701413228692) (lf 846764701413228692)) (lf 140200551866543) (lf 123710025195679) (lf 141304358969585)) (node (node (lf 125905692598437) (lf 17046683665) (lf 125905692598437) (lf 125905692598437)) (lf 127008023060679) (lf 66527500755045) (lf 3178785)))) (node (node (node (node (lf 873787397950718084) (lf 3457321) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 116559507521576) (lf 127004935774371) (lf 127004935774371)) (lf 119310502109321) (lf 136904835916005)) (node (node (lf 1319057) (lf 3473749) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 138552827412566) (lf 4228259887) (lf 4228259887)) (lf 101553901283135817486237712) (lf 69826438291503)) (node (node (lf 119309428007063) (lf 3359103) (lf 119309428007063) (lf 119309428007063)) (lf 104466222637226) (lf 12765570287955624935450) (lf 16711884985)) (node (node (lf 8191210140627843104918) (lf 15301640199) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13624713411) (lf 53332689952801) (lf 3416479))) (node (node (node (lf 1237127) (lf 3473717) (lf 1237127) (lf 1237127)) (node (lf 10920940892388331913224) (lf 123157382692916) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 129206375243971) (lf 132506789159081)) (node (node (lf 46732801122323) (lf 3318163) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 139653010145376) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 186923151433796) (lf 140203773485263)) (node (node (lf 10404368998033204142098) (lf 12080021509) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389107741) (lf 53332555767837) (lf 1024093)) (node (node (lf 1008894837687255184) (lf 11274616849) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 125907571876035) (lf 1153045214564909216) (lf 3326221))) (node (node (node (lf 9887797121271134814212) (lf 3506497) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 131953878499386) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13758980293) (lf 130857655943338)) (node (node (lf 117110136348821) (lf 3424615) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538661720085) (lf 136355548954736) (lf 33538661720085) (lf 33538661720085)) (lf 1540282755446259734) (lf 141303419363561)) (node (node (lf 2214830101) (lf 15435874309) (lf 2214830101) (lf 2214830101)) (lf 516155) (lf 69825498701855) (lf 17249067231)) (node (node (lf 55528357437477) (lf 15301640209) (lf 55528357437477) (lf 55528357437477)) (lf 47834058006599) (lf 61029808136231) (lf 3211543))) (node (node (node (lf 1302673) (lf 3375433) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 119860995244116) (lf 3288703013) (lf 3288703013)) (lf 16040730831) (lf 13429788193594112835628)) (node (node (lf 118208171548823) (lf 3482023) (lf 118208171548823) (lf 118208171548823)) (lf 170428463366166) (lf 136904298930389) (lf 2040023)) (node (node (lf 4228128799) (lf 10201653272) (lf 4228128799) (lf 4228128799)) (lf 139650796044446) (lf 140202833862863) (lf 141304224751841)) (node (node (lf 8412490009117514285188) (lf 102264782405656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8486466157489772093574) (lf 62129454243913) (lf 3293473))))) (node (node (node (node (node (lf 548899) (lf 3195173) (lf 548899) (lf 548899)) (node (lf 2751782947) (lf 123155503644696) (lf 2751782947) (lf 2751782947)) (lf 12101532530700077023300) (lf 66528037642341)) (node (node (lf 1695879) (lf 3539273) (lf 1695879) (lf 1695879)) (node (lf 499757) (lf 131955623329876) (lf 499757) (lf 499757)) (lf 16040714439) (lf 62129856929871)) (node (node (lf 18143619768341) (lf 3449251) (lf 18143619768341) (lf 18143619768341)) (lf 101716906541208) (lf 136904298930377) (lf 2039929)) (node (node (lf 6375858207) (lf 12483354682) (lf 6375858207) (lf 6375858207)) (lf 4228358177) (lf 140202699612367) (lf 1157564759124345056))) (node (node (node (lf 565253) (lf 3244331) (lf 565253) (lf 565253)) (node (lf 1035923583082487942) (lf 126455112319016) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 7969930299079227113608) (lf 136904835915977)) (node (node (lf 1812111379) (lf 3424599) (lf 1812111379) (lf 1812111379)) (node (lf 91277957943850287122169894) (lf 128657491050586) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 132506252353743) (lf 140203907735787)) (node (node (lf 119309428072601) (lf 3539327) (lf 119309428072601) (lf 119309428072601)) (lf 1548349) (lf 14698496154) (lf 1024107)) (node (node (lf 2214830105) (lf 15704580202) (lf 2214830105) (lf 2214830105)) (lf 55530236715075) (lf 1585320401457250336) (lf 3383707))) (node (node (node (lf 79790579942186610048679940) (lf 3424567) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222793) (lf 136351522422836) (lf 101716705222793) (lf 101716705222793)) (lf 129207314768067) (lf 9150666052579047833768)) (node (node (lf 83417800140907063963435012) (lf 3473761) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7583703085) (lf 138553766936676) (lf 7583703085) (lf 7583703085)) (lf 14497259716) (lf 9372026984762365821102)) (node (node (lf 120407060603027) (lf 13422862408) (lf 120407060603027) (lf 120407060603027)) (lf 139100906021045) (lf 105181121531399715726917660) (lf 17181941948)) (node (node (lf 11208532131) (lf 12483436602) (lf 11208532131) (lf 11208532131)) (lf 125907840344261) (lf 7047258149) (lf 3293455))) (node (node (node (lf 1417349) (lf 3424579) (lf 1417349) (lf 1417349)) (node (lf 129204227498147) (lf 117661166649416) (lf 129204227498147) (lf 129204227498147)) (lf 6376005711) (lf 8389484645)) (node (node (lf 1237015) (lf 3195245) (lf 1237015) (lf 1237015)) (node (lf 1387141674136010772) (lf 139654889193596) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 999917878962077846) (lf 141303419314353)) (node (node (lf 6241624093) (lf 16107217008) (lf 6241624093) (lf 6241624093)) (lf 516127) (lf 69825364418591) (lf 17114718399)) (node (node (lf 95119098552483) (lf 15704662122) (lf 95119098552483) (lf 95119098552483)) (lf 56630687883331) (lf 1612349146650951718) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 6912548903) (lf 131951596797976) (lf 6912548903) (lf 6912548903)) (lf 12101532530700077006856) (lf 66527500738601)) (node (node (lf 927837191354318982) (lf 3178833) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 119861129461846) (lf 11879686309) (lf 11879686309)) (lf 53331750412361) (lf 62129856897071)) (node (node (lf 10330320810210796666888) (lf 3162491) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1531963) (lf 9150593986187843240136) (lf 25233924200)) (node (node (lf 14966595743) (lf 14228185172) (lf 14966595743) (lf 14966595743)) (lf 175926021685280) (lf 9371954918371161194702) (lf 3187075))) (node (node (node (lf 1613957) (lf 3211569) (lf 1613957) (lf 1613957)) (node (lf 26940786663433) (lf 138549740404776) (lf 26940786663433) (lf 26940786663433)) (lf 8560262142083443753096) (lf 132506789388489)) (node (node (lf 10403094675) (lf 3359067) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 139652607492186) (lf 16040468655) (lf 16040468655)) (lf 132506252353737) (lf 132507192058063)) (node (node (lf 7969822190145161576596) (lf 1187845) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8389107771) (lf 68725987057755) (lf 1040475)) (node (node (lf 87046200935750735069642768) (lf 16644104312) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 55530505183301) (lf 141302345490641) (lf 3260681))) (node (node (node (lf 6198790635083801870468) (lf 3391803) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123428) (lf 116560715481146) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5436448837) (lf 7449960523)) (node (node (lf 117108257235091) (lf 3391845) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 136354877866086) (lf 132503030849709) (lf 132503030849709)) (lf 14295793812) (lf 7584211025)) (node (node (lf 120409073901723) (lf 14362386518) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971869) (lf 53332690034767) (lf 2089087)) (node (node (lf 1351717) (lf 14228267092) (lf 1351717) (lf 1351717)) (lf 8412634141899923931268) (lf 15571132612) (lf 3522835))) (node (node (node (lf 918828892453732484) (lf 3195205) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 126457259802696) (lf 129205167055019) (lf 129205167055019)) (lf 7449731147) (lf 7584129101)) (node (node (lf 47830836387863) (lf 3285391) (lf 47830836387863) (lf 47830836387863)) (lf 103366442524820) (lf 119311441764505) (lf 1153054011731804336)) (node (node (lf 10805813397) (lf 16912523388) (lf 10805813397) (lf 10805813397)) (lf 8523341883) (lf 123710025195735) (lf 141304359002361)) (node (node (lf 125905692565667) (lf 16644186232) (lf 125905692565667) (lf 125905692565667)) (lf 98531217821735768159698950) (lf 1071984270166769830) (lf 3195163)))) (node (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 98967321215016) (lf 6912598055) (lf 6912598055)) (lf 128107132035269) (lf 62129453998121)) (node (node (lf 401425) (lf 3375445) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 128657222615126) (lf 1433647) (lf 1433647)) (lf 62128917192781) (lf 61030076833871)) (node (node (lf 1261025489527668744) (lf 3277179) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105016045559963) (lf 9150593986187843141784) (lf 17249018041)) (node (node (lf 12819095703) (lf 14630838362) (lf 12819095703) (lf 12819095703)) (lf 4765294659) (lf 1843297) (lf 3260675))) (node (node (node (lf 319495) (lf 3375413) (lf 319495) (lf 319495)) (node (lf 10920940892388331929636) (lf 116560312827956) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 120410416455883) (lf 128108474212521)) (node (node (lf 29138736029715) (lf 3342685) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226791) (lf 131956428636256) (lf 12819226791) (lf 12819226791)) (lf 8855446076609906933904) (lf 140203773485287)) (node (node (lf 1269787) (lf 10201636888) (lf 1269787) (lf 1269787)) (lf 4094074909) (lf 51133398294557) (lf 745531)) (node (node (lf 725166411895472272) (lf 17046757502) (lf 725166411895472272) (lf 725166411895472272)) (lf 97926681079912863791333380) (lf 141302345375905) (lf 3244301))) (node (node (node (lf 368657) (lf 3375425) (lf 368657) (lf 368657)) (node (lf 8560118009301034107016) (lf 125356808634426) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 630853) (lf 15973834922)) (node (node (lf 99516339658901) (lf 3539301) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080961229026328720) (lf 136355146301546) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 188022797295686) (lf 7583965233)) (node (node (lf 981886983818403986) (lf 15033475168) (lf 981886983818403986) (lf 981886983818403986)) (lf 1135011022429847708) (lf 69825498701911) (lf 69826438225983)) (node (node (lf 55528357404707) (lf 14630920282) (lf 55528357404707) (lf 55528357404707)) (lf 1630279) (lf 127558718357668) (lf 3277077))) (node (node (node (lf 647199) (lf 3227975) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 138551887888456) (lf 1417261) (lf 1417261)) (lf 14027448523) (lf 8389435469)) (node (node (lf 84023517438318590189256710) (lf 3408241) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 20804255782) (lf 119311441666201) (lf 1153054011328954544)) (node (node (lf 1302559) (lf 1105937) (lf 1302559) (lf 1302559)) (lf 140200551866527) (lf 123710025162959) (lf 141304358969569)) (node (node (lf 125906229469349) (lf 17046839422) (lf 125906229469349) (lf 125906229469349)) (lf 7896134315035445444742) (lf 57731273498697) (lf 3211553)))) (node (node (node (node (lf 1089541) (lf 3506473) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 117659019165736) (lf 127005338443943) (lf 127005338443943)) (lf 128106595131529) (lf 128108608659657)) (node (node (lf 1450129) (lf 3490133) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 139652339056726) (lf 7449485359) (lf 7449485359)) (lf 101553901350691461298487312) (lf 110620845065368920025317422)) (node (node (lf 119307817394325) (lf 3383707) (lf 119307817394325) (lf 119307817394325)) (lf 104466222637210) (lf 122610245001371) (lf 141303956185305)) (node (node (lf 1318945) (lf 15301927012) (lf 1318945) (lf 1318945)) (lf 13624729795) (lf 53332555735073) (lf 3449251))) (node (node (node (lf 1368199) (lf 3506485) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 125356405981236) (lf 128104447402149) (lf 128104447402149)) (lf 129207314784459) (lf 136904835670185)) (node (node (lf 29139004497941) (lf 3342687) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (lf 186923151433748) (lf 140203773485231)) (node (node (lf 10404369013426501156891) (lf 12080685108) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723570810909) (lf 68725987057741) (lf 1024061)) (node (node (lf 1335331) (lf 11275477032) (lf 1335331) (lf 1335331)) (lf 117111747289283) (lf 1153045214564843680) (lf 3162383))) (node (node (node (lf 1286289) (lf 3522881) (lf 1286289) (lf 1286289)) (node (lf 10994736881380318609451) (lf 136351925076026) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14027432133) (lf 7584178277)) (node (node (lf 6641530511650192507012) (lf 3457383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 169328817643556) (lf 138554572243056) (lf 169328817643556) (lf 169328817643556)) (lf 1540282755446259734) (lf 132507192074449)) (node (node (lf 4093911069) (lf 15436128358) (lf 4093911069) (lf 4093911069)) (lf 4228341807) (lf 52232909938767) (lf 17249067199)) (node (node (lf 55528894308389) (lf 15302008932) (lf 55528894308389) (lf 55528894308389)) (lf 56630151028807) (lf 1612349146718330950) (lf 3227927))) (node (node (node (lf 1433745) (lf 3408201) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 123159530176596) (lf 4094042157) (lf 4094042157)) (lf 13893198023) (lf 13429788190295175299116)) (node (node (lf 963853893275631750) (lf 3252619) (lf 963853893275631750) (lf 963853893275631750)) (lf 101716973658265) (lf 123709622493337) (lf 2089191)) (node (node (lf 6375612447) (lf 11275395112) (lf 6375612447) (lf 6375612447)) (lf 1144019321196232862) (lf 140202833862815) (lf 141304224686305)) (node (node (lf 8412526037914533249156) (lf 109961363914776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8486466157489704943750) (lf 62129454243881) (lf 3359011))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83c1b48bb897e314145f84c21895e1a943764b5f8f3a20e45af4c1f9236206260ec2c906d20e325b6cb6d09ad229e48388a69837247c4514c1981b6132a60bc2c9047930562f8862d1165301e0788c0691672fe44ac47c18f8222ca609c5fb18230f842ef4c07929a301c4b4802500461c044b887310e4a25044b6870d12061e7441c82e3180224f25d4c02500462ea25d5c1f7175522e648888b88f9322fc3cdc07b0f361f22603c0f1180d303e3ac8c0d87221b542d34c0b8932169a604c8d9123e21f2603c6fd1299301644c891b1185300e24c840e98030d1c3a54bff8be21bda410c7a51041206e483881a973f2e7c5aa4bfd80de2fee1e585d497f3009c01285ca97ef1a2c2ef4bf587c2178a5f9c6d7081d2fc65dd894897df1a2c2f985e097db0adc047479f8f3e23125f5cbe710b12fa6485870c97cf246c41c4be58c021c3a467c91b119d2f8e48587e991961fa25f0cbd70e152f7e1e284c697bb210c48f885697b71e7c48247ed92221fb25ecc327071d2f5e482890710b52f56368839097a7066c1c047ef922a1fba5e8c347063d2f3e17585d4979b07dc31b85d0979724245e4cb1d0bc12f1e3bf8742978b13044a4481d8f4220725e1c7730e852f062c08bbf888a14a25dec3bf098d2eee013802309812ee6012802305c60bdc5dbcb0b106d2dee5bd881c976b0d1c3a24bb385ee2ec65ba8842975f07dc2e84bad974e0b7a420c7a510812eae31885d0974b2e9444c4ba985c62e9e41c8ba58f3a240c3864ba38e1e240c48d883905c52e863d1889e973f130444ec8d311fa22725cec8cb107d2e6e43f8b99923622625cbc2e30b962e565a4883c97270f242eb4b918ee61d125c7c901171b247c48e4b8b8e222e262ef8b8796ba24025c2c027004a2e0e2e58b8196a21c3a5bfc3df0bbd2df64418b7b91fa24225bcc7770efa25c4392896c96ef24745bac7a712021c32409c8ff10252dce012802305c52dc61e4842e910b1e8c4424b6f87d2135c23a85de96db229c483892296d71f0c43bc8ff10ed2da62af83e909ad2d9e1eb85de96cb1e9c5b1c9010e1d2d863878b4f969e20e25afc33305bd2d7648f88d896ab0ec42e54b2584e219720dec1bd156a1c9c55d874b16ba06f455a87331542148c0de8ab50e4e2aec1a589db12ae0d240378b5d16aa1cb455e87331542266c18b81510eda1be437f87710a422ae45598ab708761a0c592801c96bb06f455a872715761d0c0de8ab50e5a1d7455e4b5b8be60b2410781df16b3178411b88d9123e205a5abc3170e8d2c960de8ab50e4e2aec193834706322c9451e4b55837a2ad43968abd0e4e2cdc55d4b53874612f25a8c8cf169f246c4814b3f81ea03cc5804b2b85ee1784590c849163b23f446f4b1b863614a20decb1d157a06f45a78a7e837b2cfc55d8b1d157a2c8458d826f04e209a44ed899b12ae1d2c3a18b2b06320c541a5801d00de10e422e808f099e1d7405680cf037a067258ecb1b164209bc13889db1336255c3978b1d1542111c222801d011e05445a64b4f967e2aec5908b1b04de09c413489db1336255c5a7832716560c641a58347003a01bc51e8439011e1be455c870d12061e7441c82e1016a030c05980f9140d2d3e59f874b15752cf63d98b3c969b0c7c0cd8522967f2c6c590826f04e2276c4cd89570e4a1ca455e8aa1088e2cfc00e8b4b82a2148a5a4c7a111a52d1e07882f8968b0ec425e4b43841e0bda599cb3311452cf6338805c96372c8413789db13362cf458d8abd0e5e2a840a7808f16531954244852096372cf44ed899b16522aec3948aa1029e2c6c32a4b2996522d0632a875b0e892cf632a899b13b62ca459e852915421cbc55e8b1b06ee0c7a59ecb290a4e2a843978729157a2aec32a87610e892ca6590826f13b6266c18c8b29157a2cf455d8729154214a459fc5890b0e023a59ecb2916722af259dc79d10720b8259cc655166f1d6c3a14b35817a12fa596c3e107622cb425e8b338f4e225a598c5d50b9e18d40fd4b2f8f4e2cb645184d6962300240f08b1096532c8418c872f0a4e2a82590c99b13b62ca455e8b211636195a590cb29157a2c841bb83249657276c4ab8447087a2a843948abb06960d240374b299642196c1918b1d8e4a2aec1a58b1c9643276c4cd8b2902da2c840a7865716362af458e865a96432c84594c31d0cae064c4ed899b0576023c593c4830cb52c86550872915761cbc55e865b13b6266c4ab832702da0d241a3806f147a10f421c8b210296007432b86810d4e1adc55b8ab3164a1be455c4b258bf62c8e385890112061e9c3ce88d91072178416f8205039e0732590caa10e5e2af44ed899b011e2c7e35f8656963b276c4ab87250e5e2aec5508349087e01ba58dc6bf0d7a023a3e0c9150fed1ed63e0879380ba1e4c3da4b198d06178258bc78f017a1e363c68008962b111c32d4b1380122c4602e878d12221eca587c2f7161b2404585c91f10852c263df8911111d2c1e1a4874a960b1114581c5870a410fc61f8844107412c0610a821715ff002403d8791122a1f0257ec7c100f52bee1ce865495f3073c2ea4af78c0e1c2a57ac3c90b9d2bce06d84cc95e317ec3844aef948217ec5224aed950617ec5434aeb95d62b1456785f315b92bae5758abf0bf62b0a575c5f50c0e2b32574c02b015e05ac0a9807d00dd) (q (ReplayFast.packedGroup 6 0x2a1a6d0c65f1509367e3368a8a86fb2a1c1be8a8a91bf23f434088df0bc9367665689009b370f1c2e74d9980f61efc3d44873922221ca1bec66d15010dee1be808906f5365e30083e10e1232c426e4d95856a09d26c9c5550b4e119426b4d9180d601b41a84d8f8bea36363858d8b970e178a6c4c2f105da05cc0704d8786ba0bda595c20f16552fb601f8bec9b0b00ac01784cc9b070a441a84d81855a1bba6bfc2ad0de535f64d7808e9af71be43808a9a8f7f24443df4d79873a112a6bbc02b005e133a476c91111d935d637f89f69ae7076c6b8c33505bd35be59082f6973717cc1d88407173612f26b6c1ad071d35ae2ab8cdc9ad31a2c66e4d678e4a351a686c0a101360f5c1f08d0c91eb23d46b2c2c90db5336e4ef80a1013e336a6b1c2710cb53586050809f1abf1a943784b718a022dc244dc9071135357622386549ab719b44f948d1920e234244fc4bd113e232c41f82de8fcf241c3f34881920e220264fc3d7193d356634a8cd0909b21844264c47988e278a6abc0a505f135561ae89c696fb2df42034d3f9a7e27ca41cc91b1072030c6a9c33905c1327e64f86549a7f1c0467848438e12240448f884301ce34fa6a8c70113ed353e0ef82e29a9b0f846a5c4d70bbe2c744544d498142026c4bc8081085a10bc1dd83fe9a8f1be44fb4cf98142027c67c4d458caa33aa6a1c12d13753506050809f0cce1bc435289e699ef277c3c08cf69a7f0da417c4b718c662dc269ec3a311a50fd6050809b0be217ec1fa842c9a771e8c26b4b718142026c5b84d39884e0f5c26b4d3791fa23ea69ac5fd1a670f84698c499080d34be30988d29a5b1534667c3e1199e33f426b4d2b8c5e2bd2694c0a1013e1dec66d4905920e24143864d2783ee18842e94b9d913e2e741704d258c1a348e1d888d391a612f244cc0f119360da444c82f89a4318842e74d1f85f22cfc17b47c38f8601ea68ec72913e51ab634086ad1929346e1f084da9a330f846334d178c36173a611cc23071d345637f89e297ff028404f8bfe9a2712640d685a89a23153464d4b6596ca210a3cfc1ad0f3e168a451c8a30c022d92687cbb105f1232646588c89a1b109c4e54d0b81ce0be2684c70113a5341e37c89ee9a0b0f8426b87a191521e8446f85e29a07041c1704d018eca195267fc0e7016533f660d88c099f7083c17d4ca99952279a67cc6810de533de33689ea99eb33c44f94cf38d921952678c72513ed33be06d813499db184c3854ceb8cbe279a674c6830bbd338e05a8ce299cf0c341784ce58612036c1864ce387461332670c6dd0ca9337e5bb8cdd86d21d6266dc62d0ded336637e89ee87eb0fd44f14b6b96d601ea66bc61319ab333c3cfc79f0e11334e06182e299a3083c2f04ccf89321682423c907108d333649188dd920e2372665c1df05be2e545aa4cc987ae2cba663cc9b1906226645588cb10950476091811d01651e763ce88988f671ecc335805c998b1c34657ccaf1201330e61f870c998306b438685a30f3f1e7c4824cbf8e4a27ca65ec1df0b9532ee164823a997303c40d684d90f4f228c3d388c10b4532de61182e0996b13645bacb75114532ce37d89e29963306c48047a38f4622aa657c0f1195b1e9c45184d8993b32741704cab8142027c654c6a70de5329e39689e6994b15cc2df4ca3893232862a685a0993f1a042ef4c9d983620da64dc0f109b12e063068b8116a932661738c97864e1d2a0d1c1a30b4d325660889e299271dc43a24c918ee21d0a42fcba705cd1e963d2885e991f03c44dd4c038762300a646c5f50e11322e2f887089913183c3844c8785ee08b41c64c85874e0f642054c8381e232061ae82f898ff1dfc3a64c7d841e178a63dc70f161a0be263cc11518ef210c48f87e298eb1dec3a14c738ede1d0a638c4db0806044a637c1a7017e0442636c00910221e4648a879098d706b41c94c6983561ed63da807a98cf03c426d4c61850609f41c94c4993ce31846244c639812101a630cc6113ce1cb46314c65834a0d9c1c84c6393ee1dc433389f298c3279c333874313e5317e2f088d996ca236262ec0bf05c1316e06184c098b306b42d34c5786520e3a62ac32905bd314e62489e698a3278c35686f2989f1ecc02e4c4d83be2d52625c0a1013e1bda624c65f13d5311e35686f08f1f030c25f478d8f1e1e32622c3e109ad310e38480c3187f30fc4854c418c0e27aa61fcba1097d30f606182e0911324444444355873a11741e9435386aa01a41a94c3b895a1bda61cc45f0b9d30de2f8802d005e251c3088c358ba6256a619ca9f09da2a32618cc3114de18445134c318bee17e450d4c1f983e20e2617c6f7185b0abc3764c2b83d617423cec79d1186168a614c9030e15309e4918c2597b61c22441c8fd1105305631286f097e3234c5dd4bc58a9a168a5dcc35d040a0bda5bcc29f072124765cc890291a7227c3d1c70b0f46242a459c969180e24d40128023123a1bf437d86f9129a25744b887310e4a25044b68bb5127a0b8c41b883d107e1e9c3d087a311b2234c44f8bf116f21c8c2f88c15116625944a2868b18212de61828bb9127124764b48c07126a009c012802316f2255437e86fb0df21c544a6895d12e21c941b4855712da1dec4b2868b0eb224743d38837112e0b8c49e8c19178922ce2f886331165308e19387449773) (ReplayFast.packedGroup 6 0xb244a94009876e00244384e2d8e1a2aaa715c65f15bd056e0bd80a902b604ea714c7311c4f1cdc5574e258fbe1f0a711c5391c430ecc25e4bc9841e2f2270fca3b0a9a28e270ec32912f9386e398872f14a5386670c8e1b154215845484e1b8aa2155c5474e19957a2a7c2a68aae9c2f098c32c447b88f612142164e15892e124c3da4e13882a106c3784e119196199c4834e0f81e21372706c19502a9382e022823c9c132af42978aae9c0f2b243078a309c0b0ad415c81cc9c07199c56b4e0184e2195a6ffc4810ca937f6395872714b537ee0cc81009bf311ec25b4df7890a0ffa6fac7290e4e2a9a6f8c19502a536e656d86671591268e4d18ad50cce2b0a5fbca3118fa2b4a5c2c4890d92164e04485948b1f164c045858e936f021c041859493671cac3928a62935f0f1421349ab8776109a4d3c60b0c2a2b12029c09b00a5268e330866d1581267e0788a0493371ca43958a52932f0a2432b4987802e261a4c9c66d147d263e035815292c707244b1498b8c2a1c2a4c3c0d513070bc4177829303f925fe223843f079e131a4bec1df05bd25e61ae838c92ef0f0c4b7c4470741258e14581fa92a70d7410782f717ba0e32499c20f0476326c024492d8be62fda494c5f5170900764b3801c9233253c48c49179296245a48ac96f1229244e4ab8912922325ac488490f92e6243a483c963120d23fe4a388fe91fb24fc47e48ef926e23ba473c95f11cd232e4ad88ca917b24ec45e48b1928622c2457c953115d023e499808e915724cc45548939262224a01dc029007500c6495803090ab007c42a491f805a36e248dc2a91be1014e0148052809f00a4027405180520142024c0930091011e04980468097024c025404980660122023c033008d012e019804a811f24b40474015802a023a009c013011d0046008808e803b26ac00e49199326007248bc98f003924564d9801c9227266c00e4911935e0072487c9b70039241e4d3801c91ff262c00e48fd93060072477c97d0039239e4d1801c9197267c00e48bd92fe0072458c987003922be4cb801c915725e400e489392ee0072042c0850039020e041801c8083010400e403f807e007201dc03b003900c6018801c90ab24a400e4087810e007201ec03d0039017642a805c80132154004480d90aa20323d8c8550f611f6642a87d88fe721543f9407b917a01ea3fec8bd0ff91ee647787b88f3323bc3cc479791de1e5a445c8ef112521e64778878906723bc41947af91de1eba3cac8ff0f29202647f88088fbf23fc3ef47d591fe1f523d6c8ff0f59218e48a886290d724544734869922a222a412c9151049201e48a88068fa724543e9482b922220aa411c9111045203e488880e8fb724443ed47ff920e1ffa3e2c9070f89200648d8800838b246c0e240ab923602aa433c91b1161213e48d884e8f9b247c3e647c7923e1f1a430c91f115d1f2e43087ca8f7b21843de47eb90c21faa3e7c8cb0f9d219646588aa873323f41cc42a791fa0a9a39cc9170e71218e48987389057243c39c480392321ce21ccc8690731200643283988fff219c1cc47cf90d60e623e6c86307310a9e41582a6838b20040e247cb900607123e3c7ff038902ae3e580aa8f8b1f3405547bd8f9e02aa03dc7c700f51ee63e2807a80bb1ef402e47b78f6e01723ccc7b900b900263cc80088f2f1e5c00447958f2a0022665c61119952cfe01a8b3e960300dc5804c138d06304a6dec3051b7936c61828db097ff1dc45ff40f7806a03da165c097059506be04a81ae8193008c06441e3804a078a0f2c02503c9086601b821887d700e41f543ef80720fba1f6c03907d90ede01383b6876b009c1da449b8132126a024c0210091011e0108046893f026424f449d81321272025c0210095031e01180c69b730a2c6dc4df1813e37c26b0c61b1ac132ae3b88caa896f028425b43ff80820ffa1fbc04107ed0fee02083fa87fb01041fe43f980820fe21e8c02f07a1014e01d80528963028425844b5814212d2259c0a10965037e01580de81c300ac07040e38056038a16ac09f05a90b6604f82d8836f02740db41bb813a06ea027c03b009d014601d8050820300f408040ff807a03fa113c03f044d088e01f8222820700f408143cd805e0f32072c02b01c90b5e04f82d6840700b410141b9813a06e2112c03f044908a601f822887a700bc1e943cf805e0f3a1eac02f07a90806016820083fb00b40fe41ff805a07fa0fdc02d03f535e622e8d7886ab00bc1aa4df383d207cc13a4df185120b5a6f7c06d06b137b622285209bd7111432a4de98dde11f437b4de78d021bba6f2c2051765378e22286b90ca93786026842c9bbf11142454ddd8a9616ea6edc04d02693766486870c9077241c41d4dd78caa11742e74dd5832a0c7a6e9c26906391efe3df807a9ba3177417b4dcf854a0a8c17b4dcd817e0cfc17047bb80ba22f43dd4dcb8a5e29f247dc3a3080d231e47d88fd118d37263308a8a8f231e440044dc7853a0a6c17b4dc584de0c726e1c1cf0bad3706193831c9b7f0c9c05a82e090df24544374dbd8c7e36ee28687229b7307241004db7809a04aa6dac3d7085936ce0e5831c9b63013428681329b5f0a2c18e4d9d9b3a1c226d6c667150936ae10a85e09b530f1c2eb4b09961201ea6d3c271063936960e782de9b470ef42e74d9f9b3e))) (q (ReplayFast.packedGroup 6 0x313c57e8113016e1e341cc846d09bd043e05f81a7021d20c619c87ab0f5a1e4c41881a705960e4a6f3cad313ea26d4518820f03be17e476e88cd11ae2d74585882117ee178417d823907c20fa46e780f501e23d3a65bc6fb15a61c6c38b8cb715ce3ecc1828a31041e3e9c19c82df107a207458e85cf159217e433682370bc22b8415f8de69f5705b41ac4cb78df61bf454f871b0e2e1c7465b8faa9f5b03c450a4fab94623e9c569820f0e8a173c1938ac905be17e441e881d163a08e47d58bf6996f1bec56986fd153e1c6c38b871d060a32da7d3c1cf03be3ed265bca1501e23e9c65b87e5108a0be47d68111070e0b8265bca151f4e2f9c65b4fb785f22cee59d88449f6b174c5644fb38e3a28547d386fd153e03c437d8ad30e362b9c7d68d529f630d745314faf863e0c9414683589f5b20dc41f8c1b0fd2136c0898fab87ae0f84021842b14f13ea618f828d06493e9e05a80c3099a2a327d2c32f12a53e8e0c485ba9f430b2430a86da867b0cf40d383929f3f0be47c683670f7d3e762658ef912fe149a7cdc18f036d3e660de873714a93e5e3958f95837a29527c9c9db002600444894b1183b22c427c8c0390f263e3e238818715f93e3617c82a105f53e2e1ec84da9f1302dc1704f878c6e01342154f858b9a11827c1c3c51e593e06009801500792e4e3178b929eff18b42e74d178796345a7bec40b13113dee04c8093081e27227bcc0c31db13dde5a782e084f7070c13d825c9eeb079416f4f738c0e28927b8c0bd0f293dbe3f588ac9edb198456b4f6b85860e327b4c65f152d3d9e3e485689ecb0e7c23f83f69ec7237460847fd83ca06bc3fe880a9ec3077c11c4f5f8132025c36d4f5d813a02842df4f5b9d4a077c4ee4f59875a101a7abc02b005e13444a54f55813a02842e14f53805a00bc2ea4f51807200d426d4f4f8f7e1ea40244f4d8ade16f27a5c05d11292c5e1718b17189d3d2632f8ac49e8f13ec7654c87990e3b0a749ce9315f93d160d683909e8708242f04f41898e3cfe1ce8f3988ba0f3a76dc6710f253aa62918ef9099d3a2e30f8af4990f3b6c6434e1d8cda2b22643c73114623a2c5738c870ef62b8419482c91c3a28c43bd8ae105920ca479c8a3106520b7c0e78ea892f30b244bc4e1d95923ce470e4f3d8cde19c479dc7ad0f6d3ce65f3885912f13c7678e84069e6f16840bf85a8990f1cc45188ae506521c344818be718aa0d746434f3587b2135a799c1ab02ca168a798c3c91e593cbe32f8ada9e5b13ac2634f2b814a03da794c4ef09953c9e77f81ae9e4b19b45584f2388ba149a790c5d10baa18cc1e64f1f8cda282270ac0991c293c7660d887c9e370ca471e4f1987ae0e82780cf010a413c5e3ea80c89e2b0a3432b4f138baa3c464b1865a9e1f14f4786c0c5097d3c2e24b85a09e1305ec17c4f0791d219fa782c65f15ad3c0e1948d6c9e0306542934eff8f721fea77ec5a708a2168a77dc4590b413be60b580af01bd3bde05a8ef5992e0b8262ece6f15f90cc61988c5c9de7011c2064e8b861e26cc7454ef1891e0f742064eef81a605d2776c6031dd7083c587cb0f0e153ba622d84b09dcf0cbc6b64ee5875a103a771c9c30022005400988fc9b9739842f041818a76372a054c181015204f2770c0e719f53b7e0c3855515f93b762fc85ca9db70c3c4d94ed9974e0b8276bc01311793b5600989109da71c344d64e339c660322768c0a509b13b3e24785a6980f008c0108c0702253b3641f87e902253b2e1e484c69d9307445894ec78786131a762c47309ad3af63df8ebd15f93b0e3988a4a9d8329143458a409d7f1efc57e8e6f198612f41d983ab189e02ec3c84ebd989e0ea43c84ebb8aae136275cc73115793ade0c282f89d6b1cc45734eb39cde1e3a758c7bf15fa1f0c3ca8c4f1cde0ea20e5c1cb04e53abe40c82369d5b012411c4eab86523a6a754c5d10c5a1874570895315a53a9e5ce84be9d4b024c04b823c853f0a7c15182369d471c344818b991d45130e3df8afd189e39bc1d984c29d471efc3e18afd189e39bc1d487951d4302f466143a9875212f2643c901121a2c2c3d28c869c4b0be46e78e2501ed3a7e1d185d49d3b02f42604e9b818635b474ccbeb05c13a5e13386569d2b0ca4749c1a5071d3a460f2866f05953a3e1988e8d818a0b82745c7310e862b9a744c015002200fa743c8f10d9a1a7a742c9630cad3a0e022840e9d03186c2e84e6d83be1a747364e7f958a39f632f8adc9cf7077c3078e7996c20b7a73bc4811af138862998e209ceb18742e74e738c3a18b4559868b156d39c61d18af89cdf14f429c87929acb12646b24e558a723952728ce510dd939b62e58afd08ae1e4a735c67d00ba23aa734c65f1551399e4f089a10f69338e0ef8ce29ccb18645364e638cbe2b82671c8cf17ce172c67182e29cc308341048afe9cbf12342d04e5d8f7e21b272dc4ef098d39660e78c549caf14b472ac4950b41394e1d185ce9ca330e42584e4f90e621b2726cad5093229c2725c889189d3326664870c9c932cbc4804e4791921682664ccc9120139161db80c70fb221c2721c0c30a5612fa720c1cf0ba138fe31685d09c7b0b241c64e3b8fa2032271cc3c90c66173a71bc61f0b9d38d633287929c671f543db4e3188b2313a717c099012a169a4ebc9d7002a004400988ae92a7) (q (ReplayFast.packedGroup 6 0x17c41188251127540c65eb838e9dff11bc49b902d0a12251c812894b001e003400589110b2e24c449583690e1a240c480890d17322c2c60d87a505f23fec07a9031206e40d41c7838d035e371c77f50378aca0f7426b5035864e002c006800f0e4a3f7a818c00b001a003c392891505b60da4812894b001e003400589110e1a240458582f901ce00ac2378937005240b42da812b061208ac07a890d0f4a2e34484888312062e6428489470b2e1dfc00e9007200240c4819c2c31fed40c67fd89311256007c57e87bf0f521fd402381af071e0cd4772c7931ffa3b92817c19f025940b616d846f126e134c7f58309001e00340058911045640944a584d308de24dc498892b005600a400f800b0e1a240c480890d17ce2c2c60d87a5205a40bc09680e7020640ac7c682fb09b2136c0bb832708e20b8416f87c3017a07044098cb70431315e1ae8c56a05f067c3a58327071e0da45e18972a05b40944a5870d121a1e944808c1b1616242458e890317ce11bc49b82db126224ac0338065005600a4007800d003e002c48a835906720b8416f80c5205604b40cf838f072631841b4836506ce25cc37f900511ce2dbc57e87bf0f2620b433982caa057134c007800d0016039c081819105f2065c1ae9027863e22c2812c46f126e13fc6c24feb805600a40058131026a31c60c5810288df31c44ab800b001e00342378911204a24547f58917204e253c0788339126224ac00f870d120624045f38b0b18363e2416f82f91f1a0bec0e08d8509b6326c27d8f8f128e40a67c58790a04f00bc01584e909914096005800f001a11bc4888c7112ae325c498892b0056003c006801f00163de448b8d851f5613ec4a7870d128e03c4481890117ce2c2c60d8f8905be0be47c682fb09b63e2c64d81c10f223e3a7f5c3391ef131c6007800d001611bc48882db020a0c2c014802d035a1c34480890b121a2c2c3f487a518e20bdc1c88205057e093445e822f022e030c7f5502397321e3a638c00b001a003c1b489731aee252c63890218e02246280fc6f912e53fb619c80c30a763a9a7abcfed12ad3b3e2aa8ece88df002c007800d08de1bf448c446f88de255c007800d00163fac638c0f1035a24c400f80c302221f943f18b9917ce2c2c60d878f05c20be47c684d909b614e429e8749866a3e42237c00f001a002c37e894f01e231c43be8f5701861d2464e82e108de152c41f88ff0fd2141c088819f0b7931c637e894f01e2003c006800b122a0ce480f84fd0a0e252c4a3846f818611bc1708837107e306c3f48c70a03f002c006800f122a0ce437e894f01e200bc01584d11296030c64e82e10a9620dc41f8b0b0fd20be40888369033e25cc3bb85bc8e93003c006800b064e0ce448a877d0e9140763be8742a03718e47e15019822631dc17d501783b61e4a80ac02f005a17c42e950138e1a32c665884daa02318dc2eb4fe1805e00b431885d690a71e644294c37805e00a42f88fe1186d403e1ec8afe9eaf003c006800b122e13f47ab500d90ee0fb2805c6610039402607a84d8a00f17c4017802d0c0e30d2802c00f001a002c37f8fe711cd400e2c485209fcf00bc0168fe69797083c5e5898a9d2b0d8474a50018d2215943ac415f8722057c1c64fff8586373c36d4ffd889e114425e4ffb9ff20e3c0b0815d097d3fe60b38163097d3fde64b838c9feb325c1c74ff3921623244848d370db60e242d44fbb805e00b47dd4d7183c235c27f8c2a3050a1ed27f7c26f0cad3fb6007800d001614ec7f5cd77122d3fa61b482f69fcf17d47dc4fe589760b8a7f1c70d12213f86257842e9fbf1d1448a4fdd8afe023a7edc0e7033e04aa7ecc1ad1faf0e3c7eac90510b53f4e1648fd1841e08da4bec33912f93f3e2df871f0b753f3639589149f970f846744c9d8186327464d4fc98cbe00723cec1ad0f3a1e3a7e3c08d06f13f1639289729f8719b400e4fc1966a07840ec8fbf818a3ef61d983ab16253eee3368fb98baa256a7dac4810a4d3ece0c781b89f5713a42654fa781b60bba7a7c32705e51e863d084da981330242064de7841e03c41f08605008a319c45488ad103a1fac426823b022a0e2417e4cb787ce0fa457f4b9d869a0d3c03747178e662b6a087c10f0e2e1d0a087ccb70df62b4c37e8a9f0e362b9c0878ac90ba22e7450a81cf07460ce423782df151a20dc1e48c1b1e9d2e760878ac90e3617440e78ae705b61bec56983051462258c107833905be20dc58582f706b60d745318325063a20c61498faa88df030c5ce84c0873312bc216410f95ce19b437d86fd153e32dc1d18de7060a2854078833915a6043c1cc82e1106e2c2c7c68be710b2306c0f0822b13ea25c433b883108de3d3e68c8a7888df1bec37e8a9f196e0e8c6f3822b0802012c2374ecd87360ffa237c6fb0dfa2a7c65b83a31bce0c1450a80f106723b34170446d895e170a1ccc1e103b203c44fa89b512e202fc05b846d109623847c682f90cee171c1b387b70f261e5457e83e70bbe11bc23a83991152137a236c0f113ea26d44b8846c9c1f1554707446d90ca199c33b805d0f6e22343ca83e709be1f3c23687290869043e54f80f115ce0ce41158ad3074627d44da897105be20f441b883f17ce2d245858c1b0fd221642e582fb1f1a0be433686790cee17dc2ed821506ce20c4025810f0f26) (ReplayFast.packedGroup 6 0x74341902103b240444ad5021975a1f2c19a825e8f8f00bc01686cd0c7a1a842e9865112b607643e3501f8e1a242458e84d5081240142f1501781fa253c0ed89570e1a240c5f38c3512022c2c2da890d0f4a306c5cc89311256007c17d84d909b6153476f85550fde1f0c09f88770f5e3f7c25e839716020fb27efc931003e166c7378d23866a2f6663082de8f7b24c400f82e11fbe12fa3d7c0bd0f79102637f895e87df067c0dc818d07b306247f3423181fa253c0ed895708de24dc498892b001e0034005835d06520f6448b83ef0a0a140c48889470e1a3f5c4818909120224340d581a517ce220c58587a505be0b8417b82f9071a029411682311b8e03243e887d70f7e1ebc0238ef087df002c007800d0df20fbc48843d9801e00340058fcd07b20fbc4b582db00ce019418783510ede1d121f7c2db00ce0194187835106520d7407e894f08de24dc01580290e1a3f5c480819f161640ac09643d987b21c3437c896a87b31be4194890317ce0b7c07e894f06ba240458582f7038208142da8c35121a1e9460d81db12ae12e4498892b0052003c006801f001600b4488850f071a0afc13e8dc7045a3a8c49d855504a2135c31583e911cd03f62378937001e00340058bd909f22444386890d0f4a03f44a1835d0652315c0cf8d2281fb003c006800b08de24dc0ed8957081221e44a583ef0312053c457852b203e003c006800b08de24dc5ec84f91222076c20480fd10f2252c4ab8ea105b600ac014812b061208ac386890317ce30d448687a5121623244808b0b1212220c5cc84f7128e05dc26982f907b20bda1f7c409001e0034005901703360ddc4b9872f0a4622ba1ecc3d9066a0fba80bc31f064e405c80fc3690e0225ca80bc46f126e076c20488791296003c006800b17b213e448889570e1a240c5f382e1017a0b7c48687a512022c2c0bb84d31262007c7f382f9071a067c07b827d07b239bc3ee4fe7801e0034005838f18ae0c9c8134bd988de24dc20480fd005200ac0968189031a067c007800d00161c0437e897312220da4398870d1162243418f87a517b1308e27784cc881311bc49b800f001a002c2048879122d102637e8c230e0225cc1b481db12ae01940dc84d308de24dc16d802b0052003c006800b12223a84661870d018a240c4848901121624345cc8883161623243d282f905ee0f640738335025a04ac20484f706120e2c4a3822b0b4615741f74c238016003c006870112e60da40ed8065037211bc49b802b00523f9c09680e718460be27f3c00b001a003c7e289150e0225cc1b481db12ae11bc49b89311256007c27c89110e1a24044868b8d16161e947f387590aba166c2ad838f07220cd46e38c5c9fcf0da448687a503b6255c26990171fce06947fa50178d361c0c4af4fe792022c2c6e7890317ce0da40ed895708de24c4495801f1c4a2bf405e8e6f066a0b827efc3351cdd3f163808fc49dff3cec023487989de3612204c70709a6076c4ab846f126e0b6c498802b0052007c386890312122404485890d17322f9c4418b0b11921e9417c82f70722039c0d2812d025613dc184894704560fbc00180bd1d421304171853907621edc40481e487df24c4495801f01ee1f743f08e6f0f261ebc43c84951caa0eb41d480470f22102410a847107dd3b9623885de9a47134c0ed895708de24dc498802b0052003c006801f0016348c17c80e7025a13e4277891112961c34481890d17ce1e9416f82e1071e0e341ec827d014a069473787dd01ed348e007800d0016308e426890d0dfa3f8a1ecc1db12ae0e3c0d2838d09a611bc49b82db005600a4007800d0016039c096812b09f213dc27783091222251c4a5822b0e1a3a84481890101ee2f9c58587dd05be0bdc403827d038208c469181e483b7076c1ec897283b7002c006800f08a20f644b9836908de24dc005800f001a076c48c84f3005600a4611877d0efe244400e90070e1624044868b0b0f4a0be4073812d033e3fd2611c3d912e60da423789370016003c00681db123213cc01580290dfa1c0c48888e71fce1c2c480890d16161e9417c80e7025a067c6114ec98f4a315a746c2bb07010f66005800f001a40840edc1db07b2407a706c26f06ea0c923fcc5731c190f66007800d00160f64228c72512290f6680e81dba04a252c2cb846f126e003c006800b122240b428489471dfe25cc228870f120624044868be716161e9461a85b503b60d946e38391035e1fdc3fc87ad07b116d61b380f505f1076e812894b001e0034005891108de24dc816850908a21c3c4818be7186a240460d89091106251c16d8931125600ac0148e8d0f562bf41ee84d709b6119c07380f3080e10341d683a5008e08ac184812b0b6a076c16f832706723f7a0edc9311256007c0ed8ec89d1b40944a5800f001a002c488846f126e40b42848eff12e61144387890317ce30d44808c1b1212220c4a389311256007c1ec87a90f5a1efc1ee84d709b6119c0798407075a0e943db8791066a075416f4c35866e3a321ecc70f12062e64007800d00160f64193833917222452228c947005e00b42f8860d18690f66387890312122f9c44182e105be02f4498892b003e0f643c881d103aa011c77243d99262007c1d283d9097a101c2058451202e011a814c92b003e0bd40e0902884630afc1028029005a)))) (q (q (ReplayFast.packedGroup 6 0xc9c48687a5071a0e3c16481ad12760bfc49b4065801600340078067127e0d7445883d9122a0da44b9835b00ca0fbc4b387c70d4e21743bc81db0eda1fe4706485d801e002c006836912e61bfc47383ef00ce24fc1ae88b107b224543e38f5312b6192c380894f08de2444802870d121623244808c1b12122c741b38365126224ac00f89571eae19e433b8b6f0f7e01ec4478c4f11e206ac35085a90bbe0f8424e41db8ef2076c3b647c7801e0034005802f005a175470843ef801e00340058067127e0d741f747bd8b521d2636b839288df023c033893f005600b438e82f087df22c41ec8fbb12290f66015802d04470d1c17940fd91de03c417e408f80ce24fc017802b001e0034005802d01fa0d741b488b112e60bcc1a389151f72003c006800b0cda199c3948967120e22bc35382230b12161c0478e0d04de147c32c42238cae0c6429141db8afa3f7207ec067127e00ac007800d001600b40ed88451092211c4268b99163a216c486870d12d60bc4179830106060c9c45e88ef071e0e3416082c9058a06840d681a712ce255c07e8c370df6239c111895b0e9224c4495801f0bc617842398afd0f260ecc118c4590979088e017802d0c5a174a0edc00f001a002c0ed885b17b63f8c07e82f683b70bdc0ed80fd12d5076e38382f905ee08140738067127e00ac014800f001a002c01682f105e60c9c1c7838d033e0afc09688ef061a03c40d682511232255c0ed8915068e250c007800d0016088c39b88ae844700bc016856f1e9a139c2dd87030efe104c2ea864083b7002c007800d1f8a246207ec067127e00ac007800d001600b41788301117a083c37d895e80cf08c44b983690446019c07e89270f4a0fba07ec22308de24dc014802b01fa253c118897306d2019c17c80e7025a067c2da8feb03b6255c2ab89311256003c006801f00161d646e783ef10b621746bb883b114e2f6c464894b0e1a25ac6c985a3060a2bf445e8d731cdd019e111806701fa253c0ed8957046225cc2ab836908de24dc032802b0052212c423886510b6136407383d90259088e07e894f03b6255c11889730aae0da42378937126224ac0158029003e088c3de870d12d61414286894b128e1f1c422884b108e2e645f388651192216c4918ffb09b240dc72a90250eb2039c07a879302562bf40cf8b788f8f076c2378937044608c44b9806706d20194015802905f2039c095819f037206243e389270f4a3f9a3e3c1db00ca088c015846f126e00a407e894f046225cc1b482f901ce04ac0dc8189033e03cc17b85b512ae1ef4386896b0a1a251c0338557126224ac007800d003e002c39887591162373c18f8fe7064e216c41d88a705be40dc26b81c1201d1ef6033823112e60da40ed846f126e019401580291202243458587a505f2039c09583d9833e0f640dc422381fa253c0ed8957046225cc2ab836905b6003c006800b04461c7448883090e1a24045c68b0b18361d6417b868109ae1ef41eb85dd0f8e257c12485ee97b323442e54223846225cc1b4820505ee2134486870d0e3a25aa033c23112e60da42378937005600a4007800d001636140448197031a04ac033820504460bdc182884d1bb22442033cd85031a11bc49b80290056065c095808903b603f44a7823112e60da44ab855700ce003c006800b17b20b54182824912221c344808b8d1616306c3ac82f709ae1a042ee83d70bde257a5eccd85031a11bc49b80290056065c0968bd9025536160ed80fd046211bc49b8065005600a400581b902060e04096812b055a0adc5ecc7c70e3a1ef607e81db0f791f1e07e894f03b6255c11889730aae0da4237893705b600a4007800d001600b4286891106121c3412889010c562e345858c1b11ce1d6417b85dd09ad1ef66bb850e84631be4118440989321b6a118c4090016003c00682310e93361448b42318016003c006823103b6255c48880fd129e1c344808b0b121a1e9420483ef0f8e306c4818be7173224c4495801f186a2f6417d84d909b6405c76f87bd1fbe02f425e9029075a1d2416f4bd981fa253c005800f001a08c445881db12ae24443868901161624343d2840907de0d6c3e385b51216232460d890317ce11bc49b8931125601940158029003e039c17a812d203e067c0dc81891b26168c18f8afd064e2f6473743ef83b611bc49b8065005600a417c80e707de04b23e3c46f126e00ac01483651b8e3e341c880e7205d102607e894f03b6255c007800d00162444386890b1192240460d8b0b08de24dc16d8d771296102411583090f8e3f6c1b2820b05ed3f6e07e894f03b6255c386890317ce35cc61a8901161616d448588c9173224c4495801f15fa3a8c7378793040e3ff417d901f0b411f1e01580290aaa364c7ed84d88813003c006800b12221c344808b0b0f8e0d9417b821708111f1e49d80fd129e076c4ab800f001a002c488870d12062f9c6bb894b186a240458585b5121a1e943e382f905ee03cc8129027042a1022815c3750639409e3868901183624c4495801f1d46155426b8cb718db0f8c6368218a04b0cd416f827d84fa0e323e3c0fd03b635dc2878401129e003c006800b12221c344a58901161616d460d8909163a2434118874f126224ac017801f005a405c07982f5203e135c37f88e7196e0fa457e807b104a23c480285e10f8e) (q (ReplayFast.packedGroup 6 0x1dfc2dd89eb0a9635a27c0c5f50e16363c48483e1163a272c5f7863d13d53ab61a3831c83a7240458582fb01e603c417b818312122c7440e85e107c2373c65b87bf03a61ea47564f578eaa15aa79ccafb1e7119ee3938b990a7612f459a80c50cf53d4e5318d5914b53d3e1768f4d86860d140374efb8f3623ca58fc26f163d3bae5ae85de9d670c04181804e9d1316140a685229c6312bc27d85b89bb3361c5304d8997ce2e6419c8b350e4e2eb40178c350cf70a14495845700ba23ac33d4d859f6a148a602c0c519ce301425f4d779376004c00a801111dd349e24b85391261339e0d5853d0b4532ae3418a42994b285c5208a4512a628ca620cb4315292ffe5ff8c4098a70b1c3da4c498746133c0d6870d12161fa405a8238986f0e5c26b4bfd8da225ce3a58327072520962f8871112161fa44818be7173208ac2008973137613dc41289d2973b171416d80a1013e026c5ce86ff13c617d46468d8f1212081458e82510bbe247c34086570de2314a5cecd15013602841eb84290746171404f80630bea32344818909121a233c58e87a50b96073c6248251195608144f585e10d021b4457d83d30e96140c1938c6b1375002e0058b9c97e7002c7c04b7980163a22598c00b17f902160058084936f002c4db40838016020a01ec00b0079021e0058086807f002c01f404180160102588c00b1b11257e0058b3080df002c03748258e1a240458585b51836242458e8903173224344ba8091125e17c4315863d13c627ac5b78ceb0c962c441f38d1f06ca0d7457e882510c614ac01588d31d420bd44af9021196d2c463868909163a240460d8b6f161616d448687a512062f9c5cc8975012224bc2ef84db1b1e1a3c17a8215204a3afa4b9c091125e25ae06181ad0342045c75987ab0095259e050809d1949257e7e084be92b70f3c26749578d0635324a7c50301bd252e281812c928f1174224494385220b5a49fc16d02a524ee1458272926f159c1b687589263155c2d0492b87660eac5884879801600fc02085f10bea21e248ec1b70b7d21e6473885d8d4a17ba24fcb6f07ce10d43e7446f88de0a7c24f47c789b611c426c449f9cc22bf411b82810f250a7e106829f0bc111be0ee81d316250b160ec82e2847303c408841db923a13020d3c6bb1fdd068619a81e105cd05861f0810b8a9a135a07ec0ef0ac61362074c2c503ba08da047c48d0851019e25386ec80cb06b4088402f8e7a234a016c78d008e0f6c205402b8a9a1362014c53b0979007e2448654801b0a84006400f83820b7a006c29b0719002e0ed8967003e256c0058fe11275002e007800b001a00a4473801f12b601942378911202a3baa014c01f12b6076c4b3802f005a186c2e9401f801e0034005846f1222076c4b3806500ce24fc014802d0e1a24044868b0b0f4a1f1c1c6838f057e042c47f849f129e007c31e816104ae081417f80fc803f0194007800d001611bc488808f0e1a24343d287c7071e042c47f849f129e240458580e9071a0a0448588c91836240c5cc89311256007c45e802b0582252c0d381a1126e14244ab81a504721f0c3db855508a63bea11cc00f001a002c23789110e1a240c5cc89011616306c032890d0f4a1f1c1c7838d0502042c47f80e9093e253c45e82c10056252c0d381a10c1e242440e80671256007c3d687d50092031c26085c9075608e4103879483430194498892b003e03c40d08c9b05fa136c23882070f7e38c475e449f811e003c006800b09ee13c447781ad12ad03a6032800f001a002c04782f901d203cc49b84f71231069e007800d001611bc488870d121a1e944818b9900ca3fea015c46f011e019c49f802b005a140c6734161805200b431e82508217003c006800b08de2444032870d12022c2c17b89310216116400f8065001e0034005846f12221c3448687a50f8e0e34140838f02c21e4c448882f0c1a242444181db0536069c165894b045e0ec4207840b0b3e0ebe232849e82170194007800d001611bc488870d121a1e943e3838d050218341c78901161624244418067127e00ac016887910ba0ebc229840f045e24ec17882ff11de042c17c485d801e0034005846f12221f1c43c860d00ca1c3448687a5071e0e34484888310ba069c48b4879801e0034005846f12221c344808b0b00ca0bda0d3c931003e069c3c9882f005600b4033893f05e2076c237808f05360b2c115830d09fe21e40d28956834f023c0d581a712ae13fc49b4879805600b4033893f05e2076c23789311256007c62787930f7e1fdc41782cb045608bc186810510f206bc778894e90bb003c006800b08de349448847f997322d123e3c067127e00ac0168f4e87df06b466083d98b52119c24e41db83b6255c007800d001611bc4888065011e019c49f802f005600b480382f105e61c441938909120224344418b0b0f4a0be41c6838f059224ec17f88ef01e2042c48c84e909e2252c4a383d912be349c4ad83b117e50f66047800f001a002c2378911200e1c444818b9903b6255c033893f00ca240458582f9005600b417882f3064e24343d2838d059224ec17f88ef01e22464274894b071e041c278894701d2069c16382f7042a003c006800b08de2444498892b003e330c2608455074a2c4a0edc00f001a002c237891100ca019c49f802b005a401c17882f30e22) (ReplayFast.packedGroup 6 0x314a3fec96707ea27cc3fe8d3f0eee27bc3bc89eb013a31440508fc50b7614244e586130e12240460d8909163a14d43a7859707c2311426d81850bbe25d40488ceb0d1e15aa628cd0d18a2345269fc9d309e634e2686c9670eee2e944f74c5192ce1ddc4f7877913d617ec3fe83a318a234e468687089a73028404e89d30af216ea686c9011836240c5cc809d0136343425f84db016a039c0964c5192ce1ddc4f7877913d617ec3fe8091125e13cc284870913a6272c481890912020f841d28b99163a306c26b84db097e06140528b6f18972c042f149678ffa027404d8f551a72142c28489ef1396312c4b389eb0c2634bc38483a30762240c48089df1732306c25f80b50dfe278c1f084db01ce04ac2e785d5048a191a4b3c0a1013e3144050809f12ce1bca625c3f513e6028404e8fc50b7d259e3fe8f550a12272c69c83e1189617c428589ef0d022e2a3fecd1d13ee1ff41fa89f300fe01f40408967191d34761fa8cbe965f0f84597887c917f3b8c061833916763f022b5c79b117e15aa675c4751d891ff63fe89bb07ea27cc2cb8975012233ac39289f70eee27bc38689011616306c0788c9b1f1a2d1c3e387c9830e1f247ab4c178c2e011460b4ceb87ea34724adc53509791ff64e98d3f07eb1d0c3bf877d13de1dcc4fb809d01420fd42a585bb0ffa274c279901513751ff604e80a10e861df44f787730efe0fd42a585bb13ee27ac03f807d010215844eb87fd13be33ac79389cf09fe1484223895a9e4f1d0c3be89ef0ee61dfc1fa89f70ffa277c4f586070e1224343d28903173215942b385970e960c9c81a810506d23c9a81ac7430efa27bc040807f00fa1dcc4fb874b0e62271c1a38ee3064e3de44dd502f888e1482816c2c907252ba63038709121a1e94803495b813a02842dd806309f62ba44ad47fd813a02841fa854b0b761ff44e784ff09d21c344808b0b1376274c4fb8fc186d22d1a3fec3f513d627dc2cb874b064e0da43868903120224345f38b0b0f4a0e341c782c7059205fc19385c500fe01f40408731138e0d1c7f48ee3001e3de45d68c350ff93c9e4ba8091071a0e3c7fd82c31e4d0fd64fb836907e9340e06189ba87eb27dc4f58d0313763f044918bdb07e93f0603f807d01021cb43ac89e70e621cbc34089c713ae195c3a583190a4616b42b7820713a50fd61fa89d3040e1424388861313950fd62798ced13960fd43854d038142027403f807d0102340c4e990150b7615bc7e04d0380fe01f4040870d120624044868be718361e94398874b09b2271c1938347071e340c771502996162d1a80ac07f00fa02042749015139d409e0df88aaa0433b6c57e501f835a405e3a485a6a02b1d2c1938731138e0d1c7bc8ee2a01f0a041c650078da23fda802c3e90bc23fae59f84d8982723646094fe782a20c8a7f1c33305c13f8638489ee9e973d2c24e4fdf912212727e2c07f00fa020429d853513b615cc4eb4fb58a9615347e24f818e8632fa7aec1510a4d358611482509a9323e446e8cd09953028404f86671951350e35389e69a8317f46a64d3993a615e47ae4c8f8e52275a57fcd4113e5081e6a489e31a86323c30d89eb0c4226fc2f88d611a72272c4ba8091125e03d4079871112022e345858c1b040e3e0479a8fb515fe3f6e1b886930eb1081e1038fe89f6b306c81b4c8f9a8617c46b08d391396277c38489031732323a6a1cd391396358438689031732350c4ef8c8f991e273c03f807d0102018c39787250e621cb44eb89f3138e279c26383cf073a149c32d8e5386321d2a647c0e7013a026c1d88c8e9a8732fc6b080e70e1a240c5f38b9900fe01f404085cf0ba20e8c0e78e531dc6350c4e784cb193302d464c4d43813a026c26080b50186350a729c5d10b9e0e8c073809d013607c472989cf191f130405a812d191d394e1e188ab01aa132a6cece53097935867c084d91a72272c6a489e310ca242c384860d0c26277c4f58ca79ac2329a69ccf811f6a17c43848901183613646a48d9d1f6a17c438489011836240c5cc88cf01ce278c31589bf0be23e044ef80a1013a026c07889bb025a3f6c1d18d389fb702d403f807d010213044e780db197a3b8a7dacf810142026c664842c9c9339243864dcb826604d405681029b3b35244f180a10136187c21683d716ea028404e84d70a96155c2dd89da974b2e9425e4d4989a625d4050809b012224bc7da8f811fb6240c484890117322c745c68c1b1b3a3f744e58d49139e136426b83d707ce0fa4686842d074618dc31784c1137e27ac768868b0eb2060c6e54fdd983631126a4c5d909a6352431783c913d634343458eea9fb7134c3848fb58bb2028404d80810be218047dc89ca9f03155c4ed809d0a9602842dd4d9d93be3ed44ed855713be3ed44ed8c8d1202306c4818b99119e134c3a7808100fa16542fa85d9012201fc4978fdd13763f6c26580db1dc6367459783e707c20fa468689cb074635242e581df137e2cfc7c04d9d8bea36727dacfb51ea93f764ef8c8d1202306c4818b990e9e134c03e808113b616547ed84cb020a01fc03e80810e5e275c65f8ae980c2018c3a5852315d20d1c77c4fdb80fe01f404089cf09ae34341d18355097a14ac7e2c52113ad3f0639789d69f7708741284fb58bea1c247da8cbe9f7310b4766842e9f6b24045c680a1013a))) (q (q (ReplayFast.packedGroup 6 0x26ec4ba809d01360244497865f0cde19c462487b7189e02d405e812d01ce0bec7cf82150d1a1e54633c3e50bbd018e050809b00c633e2601c3f513b6242444185c702be27dc02f877113d62bfc1f78091125e0ec424c840f1e7a011a5cec15f13ee171c02f89ef15fe1c244818be7186a0fd44ed82db061208ac48488830ee227ac1f78091125e19bc33887930f56011c4128c03139520960af89f700be1cec4f783f513b620945ce4bff82be27dc2e3805f05b60c2411589ef15fe1c244808b0b1212220c69b890317ce1dc44f583ef13760fd44ed897501222ffc1938e7918ce132c277850313a6272c2da84991ffe1724203840f07ba30566cc804697ff1d2c02fc9f30cda27bc4f589f317fe2bfc388890312122e6458e8c15137e017c31189e3195231f267fc503099530565cc89f313d62ffc31e805f93e627ac33389e70b8a171c5ff86dd19c23ce44e5805f07de26ec39e8b45139e22ae06d84ce80bf171c4f589f317fe1b7433389e70cae338457f89ef00fe01f4030805f01023b8c1ac83390e22240c4808be716161ca439582e113ae271c2238271182a22ac18f835b05f202d467f4bff82be27dc050809f0cce350c3784aff93de057c4fb85f10bea181c5ff89e315fe27aa2e3c7430b8d32a61078909163a1784239815f13ee25d4048892f03a63422624cc3507ea276c0af8091125e068466185390a562ff63dd88028b8f27cc0af89f70cda32a44f543ef87de057c4fb8d450b8e34744f18bfd13d636fc3ba89ef0bea0fd44ed8b83189234226e6c3391cf136fe4f9815f195227da2e3c1cf17fa34744f1810502be27dc1fa89db12ea02440d687010df2274c4f780f10bea1c24480890b121a306c3f487a50222318405a85c713860bc4179830d064e08ac7eb83931ab60a741b3882d1aab1efc1f48e0e8b8f2ff44f5815f13ee35144f98ca90eea27bc1fa89db0b8e1c2448687a512062f9c33b8679035a024449781df067237346aa4d5b871e0e4c14e82ca9aab0e3c1c98793053a20bc1654d4597fa27ac0af8d3f992227da1f7cbfd13d6057c4fb8c9117fa27ac0af89f713e60fbc3ba8ca887df273c1fa89db0a762ff468e89e3012224bc4f78c8d1206242c5cc88c90cf219dc060879311222d141f740c18182330a5fecd5b02be27dc5fe8c7313dd2ff61fa89db1a3a278c646890d0f4a2ff40d6874b064e0d1c6aa838e97fb0fd44ed8d1d13c6323448687a500fe01f40408ee31a7e06b45fe4d3f87ea276c68e89e30be63234484866f163a177c2f0890d0f4a242c46487e9012224bc338874b064e06b480b800d1ada3e4417a8c6e9a770f5c1fa89db00fe01f404089d307fe135c1cf8fb499f333e421746a39df61a8a69cc15f1a8d34760af8d7499f310b41cd83d296470ecc46949ab88b2114c2d4471d8f560122105c2030399057e1fa89db12ea024449783690e3a26fc5918cf713c61bec4f78c89120224345c68b0b0f4a26ac3ac8fe913d6156c2ae820b059219bc3df815f167933de1b485f9165532fe34589eb0ef633e2591cb2313c61bec4f7871d137e183c65f807f00fa02045d98ee303be325664b8e7897671cc460089c6964732fc38e89bf06d21a2c10789eb19f21dec5d989ee8ffb1c64263471d8142027c38e89eb0ffa1a0459189ef0c761bc2629c25704aa071c1004b238e3a27ac3fe86810e1a2404585890317ce2c8c4f1869513ce32fc03e807f01021cbc4eb83690e9e0e0432a8657088e305439882f9138e039c1388bd111563b8c0598dbf063d305603e805f182a005c1388152982b01fc03088ab02a209ca607c39f07f12c8e050809f18291ff638e89eb0ffa27bc5bb89ab86d201fc3a7807d0702020439287590e5a1cc439789f30a96279c4e389d70a42148c2238151115609c47568657063a3b8c352832713c617d459147fd8e3a27ac3928c7513e51c76115836907ea276c050809f01361ff44d589ef0dfa1bec4e989e30aae17cc3ac892311ba30444968bef13960f5c102863f085a1c7412a49ab8d9a0fd43a7870710271e247c047fd87ea276c3a78975012201fc03e80810d0a1a44349868b13ce278c37d870313de165457b8901121624345c68b0b11921e9439787310ffa275c4e387c30a42148c7f48813088e054481382188ffb0da42ae81a5181d1dde1b488ad114e1e944628923181d0fd63fe89cf0eee272c62989ab13de0fd44f98b7119ed26ae69f809d01421ff44e78777139613ec2dd854b013634e44d583d7192a10bc2f88d3a992b314c3bc89eb013a02843fe89cf0eee272c27d85bb0ae61d84040806307920eec64a49ab98a61de44f5809d01421ff44e78777139613ec2dd85730ec2026c0408063084e26ac1e48c95889235144ef4c67816a0b8406d89c28eef314c6338d1d13ee1de43bb8d3913d627bc309870912122c7437f8c9491db23b46274c6798a6319c3bc8d3f9a3a27da686c2a315f9319e4f58d0d18ce27da69cc7fd139e274c2748d3898cf3424629877713de184c384890118361ff44e780a1013a1bfc3ae89e30b760f8427f8c67137534364f58c5307ea1d3c3458cb30f05331600b815298a71ff44e78f5509d2274c27e89ef09fe26ec050809d0b7e152c66247fd87ea27cc3fe8cf098a3150c1d684bc815b027404d805f026a04cc05680e28ffb1ff468a49678586) (ReplayFast.packedGroup 6 0x27de59d8b4693e7017c0098015002224524f7c04d04ad27ae026825493cf0ae404dc05f0135205e40b8ac693c708ac4f146c380be05ac03746c18d820234361467b804619ea4f1c74f190d24ae012892a93bf00e465b49db806e39824e9c6831a81273e3008c129397257473349c7891237fa4dfc5fd1f950ac601c8f8e821f1be408741cb8562072a4ddc47f181d24ee0e4893a93272b2c3308acc913f017c0098011002a239a429c9931489205e7158ad887eb39f456b40a1819e02ca04ec05f17d9026e0098b78810314ec469407d95ce3aec54e405f813a272c02f89df00fa17c431986370c5e187c4f789bf13d6278c1648af1121220741078237039e17541d183c90836028203fc1fb0ba901f642989f300be277c1fa89ef0e1a240c5f385d1010201fc03e809b1dc602b60e789748143020403f807d01363b8c4f789cf0e1a240c18480a1015a340a1fac05f13be39041fa89db00be277c42989f3010201fc03e809b1dc602744e58b71139e205c4dd80c3035a334c41f87e9022203c44f3481780be277c04e89cb16e2026c28680ad060a26fc659805f13be34a44f582c90bfe083c11b8c73102e27dc5858fe890a7020403f807d01363b8c02f89df07ea276c19c8aff0ba2173c4e78813839e0e8c29d889e8eef18545e547758792133a050cb990981026e4e389ef0dfa271c4f786fb00be277c04e89cb1026248c5ed8853114e226c1fa89db0142026c4e98d3b0eea10b44f9850d1a5226ec4f587771a8d271e5bb881290a702744e5805f13be17c43198fe09027204c4f783f513b6017c4ef809d1396214c4f987250e1a27dc48189090dfe2e6440e89e30eea17c431b862f137e27ac164820f046e073c2ea83a3079200a44e74853902627bc02f89df10a61c3448687a50ba2017c4ef81f7137e1d2c1938347138e1cc44bc89f7192227aa57fc05f13be027457a89ca90a7204c4f7805f13be02744e585f10c6e18bc38889bf13d624343d2874b064e0d1c4bc89c68eeb02744e5805f13be173c3ba83c9139d204e37e89d307ea276c37c8d670df627dc4f989e30aae0da465f87588eef03c40d685570eee3aea3bac05f13be0fd44ed86ad8a76367204fc33905bd027642989f3013a027c4f788130eea33c204fc09f13a61c044298cf4813f214c4f98cf1013a017c4ef80a1013e2bfc3848909163a1ab4378861b13c60f842f18aff0e12242458e805f13be027404f80a10d5a1bc431889bf0c36083c4f146ad8d5a027257fc09d0142027c2f88601188d214e04e8d3f1766017c4ef809d1a5227bc429870912022c2c03f807d01023b8c57f86310c3626fc4f18b6786d22d0a57fc05f13be027469489ef10a617440e78c9492eb325c16f485380be277c04e8d2913de180465389e2813b214c1fa89750e861e2437d89eb10a627dc4f1868b0bfa02741fa89750e861e244ed84990746270c4f3c6fd13a5270e1f084071dd621f24bac85319e923d63c4874290a7214c68348ab87be2bf2429c6ff13c627ac30983f513b6126404e83a30e02274c1f08b7d0e1920960d28c689027017c66d45c7973212f21a0c3391759081e4b1831c813b027402f85cf13bd027602f89df0be202744e9820713de18b431a861d13d626fc4f18d4707c20fd44ed84990d163bac47a420787ea02744e9840100be277c38383410c42171c40989e70dfe27dc103850f0a2e22ac4b185e90cad204e3968d748b8f017c2ea89de8683017c4ef85d50be20d0402f89df0e0e100432381f7039e020403f807d1dc639e4193874b067227ca1a0c09d13a6278c1f085f100be277c31889bf0e22083c6c5415f8e223f74480409d813a057a13fc01701bd057e02f89df13d618b44f785f10c36278c3878901161618c44df820f1fd2354204eccd907ea1c1c3668701102627da031c2ff05e10186141827f046d017e69c806300be1714030809d06820d6c1ae89c702be270c1a38ead05da0fbe0e481fc82bf057c4fb85c700be1dc44f5809d137e0b244f78aff0e12242440e81df046e083c68a434182be27dc2e3805f13de2bfc384890d0f4a1dc44f5809d137e03261648ff6813b03244e3809d104a270a04ec05f068208144f7806315fe1c244808b0b12062f9c1f789bb013a026c17d80e71dee04aa1a0c0c9138e018c4f78aff0b8a027c04d807f00fa020412681cf06820d6c4128ee3123e370473c48259802017a1a0c09b013e018c12681cf0192271c02f89ef15fe1c244808b0b12062f9c1f789bb013a0be4073812b016a0b8c1a040c980be27bc0318aff0e122404585890317ce0fbc4dd809f013a026c1ae82f705f20814073824d0256073c62a89c305d61d2a031c9ef15fe057c4fb85c700be1c2448687a512022c2c4818be70ee227ac1f789bb07ea276c04f809d013601fc03e808100c6271c1ae82f705f208140738853137e0bfc7718c550652315c0e781d905c200340d58251016a029409680c9104a300c4e540c98b8e057c4fb805f0ee20fbc4dd85c5139e032428187d10c82203c2ec821890a724343d28c9712f1018e02f8063068330044e1409190a60d02031c30f13de2bfc384890317ce171416d830904562ffc4e78c35173a300c4e580630c5602444f1492f96ce109a048c15f13ee171c02f89ef15fe1c244818be7186a24045858909163a1dc44f5873b07de)) (q (ReplayFast.packedGroup 6 0x1cb40de8d6d1419435e86b8a4aa1bf023485d50dd8e4a2b4286dcdb915cd43665c18ac8a1af2b945188ac921ab077c5c150d385aa1e1437950d186020bb2867cac715a228bc4108a48a19b2b9c54e8557157542968528a92a1972acc2ab8a94a1932b8454c8557156d090612090bca18f0f8454b49d393a62a7a862c72d1595430e34a8d4aa1832b341f08a7293a729e45708adb13a62b4a85fc65f159542f6046808b070142ee11381cca1731c943938ada9edb3db456e50b795ce42d63968ad8a1672af40148a8ca1631734046801b0a42148c381843706360f34857c1cd0c6e089a856ca9b0aae2ae2855c5eb039942a62b890a791ea205a852c5571561428e29d8ab0a1430bb417982ff01c1427e5408a850cbe2a1a7b4ca931ed22a6284eca0d0cbe2822120c587213a1be4120509da13610dc7c7509b8a4a425e18b874a8483425c2e6909b1b0a0f241e5831b062e052437f8647039a01bc1208294a137425c2e68587011a1bfc84d8637044e073418d8522a137006c1e6845d0a41426656f8ae3153a29dc56889cf15b117b65718ad11dda28ba245c5cd00360f3422e845f0a4a122c18d83fb0bda073284bd097062e361284bc6ff0c86190484b8d85078a0c6c0a4806f03ce0a5412081cca12f0d5484acd63102d424e42289030e1228445a38a9a902f268c40b5091948a336e66d8a42a11f2b14846cadd0cda2b8a845c34b00dd422620a845f0799421e0a481730645421639588b0a1072c0417b44e582921bf4291858509ca138c0088ec521060e0418f5083802200ec1938e6102e205cc77184cb025a245c7bc8d76a1032dac83fc72513e541f67e188caa0f701bc684c43f0ca906467308d0881630644058810298bf17d462f5055841a1a642f04b6b802641520e9c20f12122c742f0847312022c2c0e982fb05ee373c1f5818316d541e66c28d790a4d41de3a18ae50d9a0c9c482885b1db20f2453c87890c26315c385890312022f9c58582e1190202d408384cb09fe285276cc4cf016a3b6283ac6f30dda0aa4144863105a93ce679c8654a0e713bc60c5071835606b477f4c2381b6308a837c355085141b60a7889ea0d719944e550698786173a833c8351ab541962d684c6a0c73da45494dad951636b454050618cc22a7282fca991e9e2a4a734caa31cd22a9a7e4c8cb1f92241a82ec339071d415e8299056a0b719b45735051a0a22b8282cc5ad0b561bca82bc19b09120aec82ac011002a243a829c48903360aec009505195b6197c564504f90121eda826c667157d412e2238d66a017402c4835049802a00440098918a08f0cb470a4be18c2a2f847f043af88160ebc20750458cda2b425f1c25504a60a3c16b411380de0f2c2634045808a1c445f18112a08729c43308a728edf1dbc549504189fe132a81fc1f105e140f60fc85d49a6315d4698503b8d560b44378503981e22e727accffd1eb132c66588708a06f1b9c14a50358a56330a813c5230a42052480ac43f00dd2fae1c68beb05bd403e1a48dd29f37170c7cd85b89fff1cd43998a529fc30b247a2426d84da004a5b0cb6118a93f7639b8a509f8b1cc454f4fb58cc22a5a7c7c74b1f030d2c7abc34900dd3d563968a969e9f19b454e4f4d8cce2a72405c2ed19ca0bca3b7c65f15310a0e143900e84fb0a0c13e41578a06131c1e284cb0d8609dc79e83bb11fa3b2c51f80d9074628cc0ab81531be21d0c04585211af2099c3a58657064e3d344058a470ede3b0a405ca3d037e270449e873114961a9c35b8a4514822bbc5c1895306ba078c7eb880b035619bc3dd4f4d8a06131c26583c50d862c1c51987430ee63b0a7a5c6a90d56004279ec0cf19fd3ace7598a250c062afa759c5f50c1e289a02fc05f1d653c9e02f8f4e8017017c0054b3180be2cc2009c05f0025004602f8010802b017c00a404f80be013a028c05f00a101be02f806e9e3b0b7c17185cb02c6115c3db4ed780be026c0088015002601042f74ed582e23e9a100c29304013b1602f80151da935f602f85870b1235f273ecd730f25399e1b48ae09cc3017c7a64e2b8b423ccc7a54e0f80be01bc21d85209bab017c00a8ed691af07dc17848cd83363752410c20f0bf2077c2e588cd11ae2c2c410884105ee08dc1c282de9bff132c26784fb079d376e48a8725121d36fe2ab88989b3b362c5738729155d362e392872f155935d656f872515c1359e32d8655056a09ca6a8c05f0026004400a88b09a8f1d9c32a4d4596de350e1ae8d1e9a8323844328557188934fe10786050bc534ee23f839f089134e600d844304e934c602f843f00de050c2914d2983d63812609c191182534760cd8cf89a2b18341d884069a1305241914d0784d2195a681cca7148927ae31e89ea994f329c51f4cf98326148a67ac04d049933c65b78d1e996f32dc5224cdb8cbe28fa66cc20f042a078a19dc33b058e0e3265fc04d0a2532de32f8a4299670c146ed4cab88ee3ba2654c28905a9329e3368a4898fb0a4c18e4c698d2a33da624ca5703be2862623ca5d0cda295a609c0b102a5303e3048c03876234c25ffc5f70be629ca5f9c05f00222fca5f6ca45195629020c0c18114fe14d45504bcb88ee116c25a4bb386aa14825cec0c300c92de60dc81bb02de01340984b7782e60d625b8c2b30cad2cee2f983e10762126457fcf1d1889) (ReplayFast.packedGroup 6 0x2b4c5708a4b1eee2bc284dca570e562b1a4c7c35522160dec5948355131e149a805c06d1acd0dee15d8654856f027415b85cd22be0dec8b9900b0e861d2c1a4834b00de117484d87630701402e04e82b706f6402c1e1907902a246068c08914a017027415b85cd06f645cc8af91830c5a18cc8bc900b0701462e3968906a0173d745818015201627ca8c1c09d056e17341bd9173230546265a591210a41460e2f8918322be0e028b9c08d05660ab46bc8f5d0a4e021418b8149078245ca8c3c01109023d728c1d15f07460dd48c185870ae635f400a8011230b27cc7c98081122d460e1ba915f16964484581801513e646063938906a2ff1c2c572517d95b629e45708ad3139e2a7a8bdc73114b145b68b68ae28237046c1264f5394b23d4c50c517988ba0e741e6517794be45d63988ae49883310450f4fc781023e4a1bdcfc706f545ce14a806ea2e33ad4530516f8e6229424abcadb14f22b8454f895715a545b63308adca2d7438c5725169980e24d27e3cfc70ec6459e3a19128a2cb402c48a516394a2326c4fe5161922a245c48980811221457e0458d79221545766438a62a2472b6c3308ae09f8f148c29081931f8e35e215bc2b7013a41e40a89121062e1d2c68e90b706ea2c0c00a913ca24335e41ce8086856f448c68e82b720f21d0c89884cb08363cfc8908520a2b73124519515994ae455e3988ac887370e6c1fb42b7856e0dea8aacad90d2a2b4289fd12d0de61c7c3c242b7813a41e40c982b70b0e1dac3b18573225a44fc15686f3102d454e5288a59137e29328a3c2ff05dd44b620b845f09610ade8919079032644c4290845d073a0ada891d12306aa451c84d87430ec644b48858380a2a3306c396914f94e2428e8518acaa29b004400e514ba0fa24528a3c09d225a451c85b51499c2224528a3c35522162c0c89f5133841e2c62896d12306aa0dd429383170e9642da873c70b12062424480890b17ce220c5c688c91ef644cc89687590e5a439c54281e1228330d47355133806a2b245468adb157a2e0c3358ce703b2313c3c680a521e931ee899872d18f62b5a899cc7b15c9448e1aa910b013a448c8a091330705451652d914394ae197c52e513386aa442c581898f226614928a0c35522160e0c1aa8b03131e122c89fc015002244f670889f2931f0054008898f07a5448e1aa8521224644cc1bd513b927e1d2a89cc16d182544de89b87310e5a296a89bca630e6a2b6a89ac16d0e9544ce3b18742a2470d542909123102d44c60579106a25337f4530873515b13db67b68ae2a2470ab415d83d50de644863b1837a87ab105c22f83d4848301ac0368356813b090468e801316e2027288ec339147d027604e9079062e1d2c1208d1d2241082e0f38294813b090468e80130566027410585cd0399138627083f6a13337f484c510994ee2b645688a9d139e2b7a105cb710112082c00d801720f2054c883806b056f43fc1e7420b8482006c884820b0b9a091415b8013029e066c2928d79087e09c41e686570c3e18bc36442b7856e2d5e13581cc848b0dd41bb801284174424120801b07460f4c1aa83d100d601b46b1841b083e448c0cd8013013a09ac1ba9129048a18fc31c911d1802082a122c19b00260dd4135809d0a96358c00b835b0be244ac60080e3039a073c10182450c7a2d5c081813120a244b4385912f95362264508512d920624044678b8d0b96439c3ac4b578ade149c3c48b56a257358c85b512984d618ac0e68203224f300485b512595ba3c1456251239ac6426c292814f2243004c1ba90b6a23b436c88f911d2169447e3968ac0a23b19b485cc72d15a942de85c90b6a21b32245185109848244342e691091af22dc4009819b16e233e4009511b990e1c4452f5117936643ce3988a60a127424c5cc8be721e62a2462d8a10a1e71c44170890d0f4a43cc88b80c322333bb450e51179dda27e2887ca5f149e3de44fe4b7185762dc2884d109222e066c88751178a4a050c887c013013a0acc0e6510d8482443420b801b07a60d54885806b00260aec32a910f06f544565739111a2222b22889cae7222319b4570510f802e054c2928013055a0aec3b186f30e86205a886c01b079a01ac22e9109a212442e0cd81930a49442600b81530a4d440e8818c87188d441e0b58152a20b290451c8a3d1496291451a8d4121f9440e6438a60a2032a7c5698bf514f143fe20d84caa1fb290451c8a43137e28d2120c24121f702340458378a1f3289c52c8f1b148137265428dc9150d3ed67da8a9ca1ef198457150f583b61c22099c131026605bc07150f3956629645208f03141543be5718adf15b228bc56890ed8d061dda875ca87148a316c50750a3988a2a5a6c2d0a31501122e2c38524848302341208d850636122c2e686310c3642ea245c2410036122c31c83cf08ba2c0c6b18d85062e43b2858c5cb0cce290c0ef8a288917122c6c283170e96090485890ef0902358c87550f18e4a42d2877c2410916361418b90b10a421114876c74b21d7436c85c90b4a1d32b5c562866715c5439e5608695157d42c66c281490116006c2c38b03086e11dc1e7841b083e18f438090b121cb1de42dc50b180de06e42658ce51b963be40f68f2689170904046808b21ca0e0431785870d6642c424550e586aa2c0c85e50e38e5a2b5a870c90d0f4a))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc14a8327245248ac33682e1149148ae1708a3ea4530b84522522781a6483e90792258d7e488e89f8084a443132c06a80dd00de483c35f8e97010937c61e9835500d601b42938df1002e359a90fc1e7039948766239170a43706e44a5521981121b2290bc72b14b9485635f921384c6195a908c14d0105483e4f9907d802641f25d9d2050a46148488192091952190420d8bb3078a132c8c791ed0d8602bc34086530106079c906c1cd040a423c6238ac718be2b42904c62b1bc63cfc1e791d30caa149c03586bb032a4722881d20519521924321841b240e1c0c1e292090dfe440c26580d501ba17a44db920b9d2e01ba904d20519521924321841b240e0f1426585e923d9481e6f183d306aa01b432d8f0104da359a902cca9102d480e0f982eca4031e0c2df8189036d47fe2418d78a3b715d42b880129953476c65491b90c7a01ac22e91d30a4e3c046f88f4b0ca947e65318ae50e120d74481884f062532a68ed91ef083632a43a1874b0dba47e41e284cb001605cc78a8350a0370da480d51f986aa195289fc26d0cad41660cc80b2995332a48ed91f9237218f4035806d08ba0f448e9852723e23c046f880171e96196413984cb011a0b4482c913ea3d73c0421f808923fa148c0cc8575016647ac86951fd828605348f5806ea3f7083c62f51f9a3b647bc3118ca91366471a8fbc9b314c12d465a88edca3eb0cbc4f951f380de09cc0698084a3e314848eb8526a3df3cfc32291e18d4a1952197c0111baa35447628ee311960cbc73d4ca9a3c218f420b841b23b61a9c32a8657087e0d5426591ed0eba1bcc1548ca8a3db148c8c786c3015e47ae74b8082a3d344c417951e786ba3bb28f0c6ff0be2474c2a5858323c2479652f91e38e562b8a8f0c7091202306c8ee872b23bf29345288c4514b1477654e8ad1188a29da8edd1cd226d476683c84cb23af06548984c71826a261c6388130a3ab106c20b85b8a38b14848e28354a3a73cfc29051d186c629828e7c1df149147366489128a397161c2c486e0a39300440a951c794c20d742f651c58a42463c0458d78a3872b145408d8511a547065428081156946fe8df868b0d0a2b2a8dfcacd0d2a2b528dec62d0c720f3a885c39d0cb62dc457d831b0a52066c88551bb84d2196a8dcc6310c7a0f3a8dbca970aae2ad28dad1a5159546ce32d844523631c945b551af91962e0c48851ad95ae1c9c57151ab953a2d1c5094ddf8b0e1af46ef51a984d21a9c32b51a796e209a432b865b088a1b228d2ceed1451468e24c89c2a3331cac8cc51a196e20de28cfc8d3122d1e7655e8a8d14961e7450a4fc7810a3f1a8cec72d151943f687e8a44a3372b6453b8a9d15a226fc56f519991a6293a8cbc1cd0109465652791918e622a328c6ca5f22371cd456b510b8912005280dcc87223629444fe902912013c8e0098f22988f1cac6234f258166020a791c9f3002241f2708c72b14bd35fe3958a5696930aec6bf48d59e4a2aea370c9f30707005400980111c210dfe46a8b491742242438484bd15110ade54588d315c5027604e82b706fe0e0c2e68b711f863c8c1e18d1d1f9a1b848c38dda8dc33f345b88b4b204e148c0438269062e195c14a86e10bd21b227e6c769204e09a43b386569f871d2c1a4834b062a01bc22e865a9e470adc1c18b7106fe02747918fcd0336461c7e183bd1bb53f0e7e6819b056e2dc479191791f853f3679182b706fe02748178f459696376a791c76906fe0ddc15b838316e2173404e835b205e2d2c2908087087e45e437f8f210c6e227c7628eed1179271e73082f287070dfc1c1874b06920d2c18b8f2300dd0e0e7a283831a3a0dfc4e3918d230e0adc04e8fcd0776376a7e6cd1d1e7e3f0e32a848920fe415a7a2c3831a3a0dfc4e3918d230e0adc04e83a30ec61dac2c3857315f619548968f3f08361d0c46589f3203627cc465835b1e8937b63929110938f34741bf82b7013a40bc5a5852311960c5c3a589c7121e0214043907e938f027415b837f169640bc04280871a3a148c18b874b13e6409c134902f0cae1a9c7e1438386fe0adc04e835522163d7429083830caa1dac82b8489002a114432d83150e95189e31c86270d910e0e15d8afb01090dfe15b809d07062dc48c883c31a3a37b41bf838323220f0c04e8d1d056e2dc46f689c7002224548c88d1d056e0e0c5b8809d078637b44e391929bdb2dc42918ded02a622c40b6874b1f99464615b8b712322066c4e3919513e60dfe1bf8742a32b066c8c9c72b1aa13f1e0088ec5002a245c2b98fc6a3230adc1c18b71013a0d6c1d185f1205e402c20d84170c6e18cc3178cf91bda22f4488801d23221d2c193871117ae38f26f6cded002146461ad8917122a021c45889110e12234c486853b0f4a3e4c2dd819f065e0e3a805d17920160f324c7d02f122e021c2e683a30be21484291843f22f2054c790841b082e05a448885bb1f8d0e0e15b898f1a3a46341c18743231e0dfe3b1837e8707463468e8383231a0adc68e8b0513e6027415b898f1a3a463458280150022232c1ad83a3231e1dac3b18573225a3ce420d8f452037406c4884f45802a3e4c00885f117061c2448687a50cda0074379863d057e22f40ef8ee318323d14477518f8a42148c79f913121fd46365b882b6a30745cc385890317ce1cc41708a32a2e7) (q (ReplayFast.packedGroup 6 0xf8438589051be2242442d80b511062c74265840b080e13fc50a810d07261b542ef44118e861d2c0e883270b9a17c432386dd0efe338432b845d22f20a340058b3102da05cc29184cb22ee1c44480890d18361e946438a4d14aa2964531841109de27f41b48d6c8823152c6228a5083a30c9c39d83a30be2146420d8411082e0f2430f8637078e18bc0058789248645dc2cb91950e1624343d281d122061f04345926321f11f06881870b121a1e944808b8d121234dc4818b990e6228645288a3311a6316c5b182c9126e3e841c98ffd035e1f042a341d18e1624343d289011836240c5f3919513ea25c45318ae115a628c454f8a4b1e3643d416f82c906c20d7c05e81d10726277c0cf8ddd09ad3d4e6438f530e2148f61f0923ca4df1cc452f523da47a1c3a936c4ff183149ae56c8ab500522a128e0d1c115b149a62b78520a4cf298c3958ae69ea72e1c7a9526594c2295429d8a4ea4c70d8c52c50ada15a2b928bed17d15c949862d685ab24bf41d432b525d8e621c945304b29888a2ca292cc26d2125007e222801ea49f29542ab8a50a43b166436d51398ade13a489c500ba2f20f3480586550cb648a40358017243a022c36452438ade44e28d1c11b22e326cc8b851398a4644e42735197970a1482863c4450ae21482849c65713ce465c364411b82ae046c3a1874b19222f0c92c924324b61c043ae852108ba002c37f83a30be2424c863915394ba1cd456a50c7a18e2b5c56786832345431e386924f1212220c58e90c70e6a454a863cacb14e239348638406a1270e8c2f8841b083e0f2431b9092a4b7148c29385871af1424e1938ca502da44c405881b92125496608d87430eba046c3a587430a4614840b6845d00de0a3492bc75b0cad468e53a8ab9159e2a6c8d18adca4ab2d7460852539be2101c17b80a507be0f6c580510f80a20c2c1265093825a443c1ae9092a4a32a5464d8a0aa49f295439a8ab4a47348e452a524d85021b6a925c14300dd400e3958a508237046c2c48157131e490c37f8089011617341d185f12006148c22e8189029a47f404186810ca61c043ad81cd2176081431b84b30b7e4934386924b12122b7c55d8ad1153a29dc4418d32a49b29d455c8acf15362b7424c83e118c61792925c70d12122c743958a4d14b229441f085e4a493304452852438b12022c91acd790a41263e2c4808b2006148c22e8d790d4e47f208dc157013a263c1e583c9023615cc29191311f5648d45829243248f00440a39245a42a01ba91ac5730a4248d437f9098a46b15cc3bc8fa30d4e1db208dc157131e0f242e6809d225248d437f87011a02046c32351f3803a244c48c891111fe239c3848b7d893204761f08b7c82372c143c5924300221afc90a91f30cae1db40e584cb1236147c28b811d023602ca921d225247d49065b9893c97130f845c45235931e44a4582912d02ae17343538657246a148c3ae9074a46b1a9c32b913f04e648d4598523f9aa21cac4f9523d92122c7469f412b861204aa91dc3e11a7d413e528835d1881263e827857302ae263c89451859d8a004c8c25199950629ec6228a64a09f055c1d185f10dfe44a4582904f230618dc8cc498f960a460c1e38523131e1d6c89f865704e601bc91ad215239109ce0348147010a09ca913c0c321e9482671789d8a333471c8cc8a5f145a2b3c7d28adca3334814904853b233148263958a54a40b1cac52751ed952214ec53d498f960a02743b686bf0022004c4c789f29a0334042905183a2f2402c9148012a09f18bc353913f20153f1e2c38fc712293e8e6bc91ff0b0e1db2654d10f14652ece5c1867103c7413c0f14b63a1ea05944694157976632a45b18f011e7e106c20b874302ae1e242ba8fa30a45055e5d98b631e020d5479f841b099602d40458d79087e1d2c193800b02ee17c42c486ff0e02148c8f6814d1df21a040418157037e37c44b489ed14be2b3c54d82e1107a20dc58e8b0b0bc2177c640912f842e3dde07989de9be33ddc3854b63976632a42f892351be248145b1874b0e86463c19385ad099602d48f8843f001644bc8c19176a25f2ecc5b1874b246a37c48c787430b5a132c8f8843f001615c41939209244e00440098ee31d8a375473d88ca96c737c49028bb30be20f4c1e8835500d6106c20f85210a4e47c4609854b0ade1d0c2d8812d16c644bc5724b6396c6306c8b18731153e481e64d8a149be348d45d98ca9240e190420d8df10e960f142658743231e002c0b9878906a21d8478a4df186aa37c4290523986ba0c4a903d2351bc6481c8c792378e061bfc2ca52359766471491a85730ae215bc6bc852723e248e491b8704a47347642d68742a46f0f4c1e8806b00da106c20f862b02a6304c00b87430e9616c41a8812d13070c344c1523597664714654923111e948ce64e8a109b43368454052318eba1d0a917c53b156548760a9826d091214925d9cca91766481490e51f3a45210fc89f865704c647ca914c655056a196a913c6bb227e195c13191f3099548863988a56a40b15cc8e985210a46106c20b83550b7606248c74bb399522ecc90e51038e622972614c263245a02125d9cca9211e17c4654920522064824320841b0822105c6ef8bb30b1237c41e29221099602d4913806f245230a2916c21b039948a604e8be71e461afc1668263057a) (ReplayFast.packedGroup 6 0xc9208fce611b5e271a022c0450e32047c26580d506fe043402281271802027416b91d30df21bf44db8045021a047c6008127013a132c16b8f3f0df244aa16bc0d501ba049c16b437f823e011427e84cb01aa037404e926d021a049c60082d71e7e0f3c22f837f22961e047cd437f9802358c7cd8781102d0b5e1e2863906fd049e2e683cb0e363c9a022c10d1802047c1d18045083613140938f3f079e474c7ae806d08be0b5c1c1850f22923c0460084e30dfe145c2f48595011a14540f480628a2b434c324450f9e02378c37f84e30b290e0e2a585f10c8a0e0c28781cf03d246ba287c64500c6145c2c190b68707358c48888cb122a244c5c181cf00c623bc39e879e85af047c022841b021a131409391d30a963cfc7808f5d180249b4274857105ae0e0c31291ef0ae642da1c1c5f10c92460448888ef123232bc38442d7823e0434022841b098a049c274926d1e7e3d748e98c0124c644ac2a59094824f17341e589c6808b047c26580dd008a02740868c01024e0b5c06a838323a63cfc780850f010e48da287cd6324f50e0e1e28e6100de0c7418f826504d209840a78915010e0e0a16bc5cd079618846728f26824f047c26580d501ba30640868c01013a049c287845d078a3c04290854b05ae24440428915010e23bc8d888e7010e021447f87012112412216bc10d023e02746008c190996037406a81270a1e11741e280510c8a3c0416b903f1ac62c0c85b450f9cc201bc18e826504d24522093c5cd07962cc4730812685af143c1e58e6100de0c74134826522c9011608f84cb01aa037405a8c19021a300404e85f105ae145439086230c4a3cfc1e791d31e0249a422f922f122223fc47788bd123203c4022522f8ae249dc3738f9a8e430274086811f1802145426582d701aa1c8479f864923a63c042b985711bb646060f4821d16ad1c8626582d701aa03741e28e6100de0c7413482651f91145626582d701aa306428a87211e7e191402891d31e0249a42a58571207e425648888ff11de239c48c908981e2365a81fc1e9002609ac10d82d1063a0ba412647218996145406e8417078a4394730806f063a09a485b451585ae035406e850f8c820f141bfce6100de0c74132914a85af035406e83cb1cc201bc093c31d04d209948c0411f813a04349178c011eba0dfc20d908907a20f3403684e305ae187430d86210a1e145416c92710e421bfc3c19165023e16fc2b89276823f047c093903e8e43378c32a86b724e90b5e086809d245e0dfc20d84e305ae1c6428744e389c6148216bc37f08360f442e6810d013a48bc7ae82d70e42142c58842d7813a0434917837f08360f441e6806b0b9a01b41d182d7212a498c893527f811a089a931c5730a41425660092711eba358c939808724e90b5e934851518023d742f8864705fe018c05a812105ae498a1fdc9cf120d0b5e6b19229007e0b5c126437f821a02749178f5d18020fec1e8837f0c72425293cc53b150949de009822104d645862f482bc86ff0434600809d245e3d741d185f124ee45846b1837f216d0f560098b571c0a0aac379437f87f60274086922f0be20e8c6008f5d24ee49e48b083d51606263c290837f039e49fa1bfd1c30b962e0c1bf8a8915c614ec55c527f80261ad45ab82ab24fb1d7437951c3a3862b1a93bc3fb021a30041ea809d245e3d7493c90e524ee42da93cc10d013a48bc1fd8c011eba425684a914aa4e3053c2ba852487f7043404e922f1eba30041fd862d0c3a1be493843fb821a02749178c0107f649e493dc6ff216d49e62f4865496af2d5c0095275a45242021fdc10d013a48bc60083fb24ea42dc7ae92779ac6376a93ac98f0c5e0f3422f85cd021a3d741d185f10a421d942c3875d1f8e1bcc83a801305560732872c57321c949ce353907a87f70434600809d245e3d741fd9271a16e43b66b180871bbf195491486c887f7043404e922f1eba300487683cd00d6117c1d185f10e020fec9388ddf230b3db4384890312122e64441926b0e4e10426efcddf2452358c0419184a4e302749178f5d0c8e17348508c01074617c42b985250b76053c18c81b70cb6018c05a9263a4c649c43308ae321ea2a2a938cadd21ea2a1a931cad721ea2a12876c5cd0c6e0f1c73089c7063a0c7c361826904ca244445e890711ce43b400e522f88ba0d5473085cd063a0c7c4e381510d8609a41329120a3f3295c50c882114b1164e0468592a3db47c4265507795a22b1c56f8a2f0d1633da7d2cfa515cd043683b810d23471c4c3a1519594c62b4c57089531461460e6688a16a0ef41dc8b85139a3e241e46bc808b226143e65208905142d33ce9148b2919e53e965318ad315c23e9451850778df20432805cb0b1209235646a8ab69bbb47b454e4d33a45e2b4260ec2f305da0c0c0704905841e361a208cad1153a2b7c55d8d3314ed0746041923e82af1cac08dca1914b21ddc52e410d823644dc08d9177021a055c310861b0236468c3a1874b03a217c43c4874b064e10441e5800b07f2298c5709077149510466f191792306196c2ba82590a4a04dc8fc83f98e1224343d287311432307452e410d82ae046c8d187430e9607441d185f1082218c480583cb22ee1d0c3a5878916520fe489c800b064e04343e0c731149a296452e8a510d162e24578410d95c22b4c53c8a9f1496))) (q (q (ReplayFast.packedGroup 6 0x24444738b89917a48f447f43d58492138c3a58b290b9a0204121810d013a0e8c2f8864707920f544c7cddf09cb147c18f44e381020924086809d09c618bc4c78b3108ba147c8bc81271662147c19284e504d20664041806f16a305cc05944e59662147c594832504d209bc329806f230e13940b989b724c2132a598c5270632196a4c7cb290d4e15cc896875d24bd138e2e680810492090c086809d074617c4323841b082e0f241e38f8116520f546ef851f024e2ca4192826904de01bc272817102e61e0c2e189b720b216521eac589083e0f547e3441f8b120544706918681030924121810d013a148429190271e4a117422282690102107c8dc831d04d2053c5a582932126053c58f8f22883f02040228249021a409c1348523029e14842228243013a0e8c2f8831d16960a4c1e983d59c02381400943d3922223f446588e7117a1c440ef8b508103092408682430be2173404086310c6e14842228523029e409c134865713ce1a045a58c29243e424c762889f003a23fc3808af117122462040c249021a14842228523029e409c134865713ce17347928b4b04860e8c2f8902d122224541e983c90c5e245c84980810eb6475448943d3810a195c32386a7236509261248243131e138c086809d0be20f4c2a58e770a4e3c0420f83d50c7a1d2c3a18319178e1b743738caf00261604598916b0e1245444804b3196622b92657c21b05792cc638589011836242458e8a7915a625c44fa854b0b2a2a7c88084631b2e3cd459f43d5931e0f5402285f10746435c87187111206233c3968ac1148632f4514441f931e42da1e9c2490486263c08684e307aa011404e83a30be2474c844863d04ca0c74193834921b6447c86786670a2909261ea88170e96043404e804504860f54271898f07a639dc29381490c823c0440b834900de0f1418c8327083e106c3608643074623d400b80e30a9617c42b8856f0026086c05882bd049204cc0db862a931f138c1ea810d013a496c0a78b31131e18f479f8b0300261ad4135821b05a20af24c7cb31021a138c1ea8243008a02743228417131e324492d814923961ad4135831d06b231f6167927c931f043404e908904ca31f44c74b31821a496c0a4814f09c6005c1ea8243008a02741d185f10c82106c20f870107a6152c2c38573002609ac18e8327102e0d2403781b9078a038c315c0b1212204b43158a8924662a6a315c70b12062e648758da11ef242721e9c3d32111138e08691891cee3d744838f45021a0f548c48e771eba138c0428c912395138e8c48e771eba3f221eac243021a01142f885cd0c56005c7bd86310c5e014c4c783d5178e1d2c193834906962cc48448fb322f2038c2938f010632073493f85950612138c09a90a721c632bc38850a7a1522b921eac2430b9a18ac7bd8631131e04348538e771e021c149348581225a1e141ea50ab82920d62854ca4b151a3de450a498f821a263c85385870ae61d7489683d4a14f14848448d7904ca437a7bdc10d04863dec85b88f50e960d2484490958ade1c12844c5210a4611740a4806e9ef7043431585cd0486011404e83a30be2496c0a78f7b0a42161c2b9875d16ae004c3a1821b0c8e0f247b690ef0e4e47027bdd25b02921c040df85cd0b8a0e8c2f8845d1af201bc046846304ee099481690bb063a08141158637064e0d247b6870b121224044418b1d161643f417d8e79006a0bdc0f28183100a3dec81fc3650f7d18ae08691891cee3d74483862b1e8a324439389148c5704348c48e771eba241c3158f458e5a243a315c10d2312090c1d185f124b616242c1815102922464488801d11ce241c4e788ff07920f1c7e383d1960e01ba121c10d013a090c6f181a707a23d1431582710026053c1924f458c4618948f7462b8486043404e862b0bd21d2c8078655069611740374f25821a23be58390268c571bfc1e8810d11de18ac64ecf3f0bd523be12186ff07a2043404e8649083623bc2f485eb0cae11741aa851f04d201bc2658173063d23be5a5914a87a3090c08683d10bd238021e8c243021a069c37f861f0c42014c30d8de3008a0f443a5874311ea0c9c1a4834b0612409c037854b0b5a16c42b785750796461c77190491b96245c64e88ee87a3090c08681a70dfe378c04e83d10bd6117428f831f064a0a3403781732102066479245eb9eba376a1e8c10d0dfe3d12121c10d008a17c42f582430c46189479f83cf20f23d74036820307a249ec3a5831921551c6e5c186670e41145656b8ac11486145451443d187461c6a121c5eb021a02741e89079029e054437f8fc9207e18ac8e990a7043a15c4009822104d6090c8b0503fa0f2052432483c500de0f4e132831d0692205a1e8c5eb021a01141e983d106aa01b43158f5d1e02148410186ff1f9242a4110cb570442004a2f5c10d0bd641e41e5814900de1bfc58390b6a05b09940e645eb8c3e1884029810d0c36173402283cd22f201ac7ae85270a42038c2a586ff0e0617ac85b87430e9623d42d685b1064e0c641848135039a23bc48b88fd193a24626d7cac9146220845254ce595a628c453c8a9f1bce2852657c36921c108fe11f82bc97e342fc55f4721a39e28ba38dc91111fa232c86a88bc8a2b077c73c450f9ac6452a1fdcbf112910e0e1fd801c86ff3de450542d795aa40b4514412784e2) (ReplayFast.packedGroup 6 0x35645908fe8a2a3240486ad1510e5a46da792c325057a053c009498f8c6243141b490d48643011419090b7237a46e479291b3121e2d2c00f898f16e2066c5b551b9a372007c8e0898ea387398418f51c196e2066c8a451bd9ac609c48d8843f088a195c0f7806f0d9205245b88126a37346cc5a589109e4b42dc19091b9003e263c5b8819b20fd263e00f8ddf088e10fc792898ea37342dc19080450be2322c4848b1d1aea1c94568868b0bc208148d98b4b122a09c40e681ef204d46ce22383a10caa121c6ef51b19ac609c40e684450cae0ae43644bdb97b6322a1f9c3f3074146be2918521029210ec037519f9cf223f28c2c1492151253e267894f098d0fc61f88086884316fc21085bc864317c431790b721ce43ac1908b6b15a62b9453c912d0a9616148c0c15f153d44b687390eb22c22daa190c321216e44b42c28704864342dc87590e7064245ae8a49161829e148a8a4c0111d890c8685b8045064217540fc9026a25b43ac873907e86430c8485b512b8cae09a481350eb8d563fba6e2cb711b8937361b887be86430c845208ad1008a17c42ea81cf1b990c862f8870912022c2c318804521ce17540e789630e4a195c5178a490d56083c73c89f305ee0c9c0a7835b0641439e22286a90ca9438626384cf01b6145a220c441010d437e22080149b2b365483a50d9863e0c8c1598274a1ab1cb48d250d3921a1e9414150a985260d62853c015029e14a2851ca79157a1024570509d8e4a2b8a849d11f159120865678a2d10422b1282cc6b50ed9402e1b78fb08257014c0954fc9943e334454a4fc79d8a004c8cf4f7b841e28727abcad711a62a127a7c29105793d163538afa9cc7086c90f4dd395a628c456d8a6322662c844824ccba42e2b7a65ecf4f153131a65628c6914591e8e384900b1201027691e8918808b02748d180448c93199c55a462b8b02161400a44e3a4f22ad2022c045073a020404e83d58df242da125c66714ed0276022839d013a1482124c93f23d1087e14a90370dd216fa04ec045073a006404e821f0a4e3c0489d424386ba295a10fc045013a0e74040912881c7353454d409d808a0e74293814904860f54780809d01c6161c00a86ff1922190432183b900de0d24166874d0ec20922071c2430f4623d4121809d008a0e7404084e30a4e05241ea83b90f461d2c18c8327074631ec600801901c63c042b8856f002a17c42a586410c92087c60087430b5a16c42f482bd049618aa3d1c045073a149c0a4824307aa300404083a30be21e8c312874b064e435c3968514993b28dc0ef8a1c98f71d2c1df8f568f471b34022839d0a4e052412183d518021cec0408395074617c4271844d07720efc3d18327178e45ac2a5870b1216232463d89f512e226d456d8a8d1592292c55e90d919ce19ac0ec87b71ee237c263dc72d148625841b490e718f51e8e3a5824289c701141ce852702920f4412143d587820f42121c045073a020429381491e02090c2c385830ae6005489683d5102e01141ce85270292020412185830ae63c042c38015225a1bfc27144e58672332a271c3d50a960e8c2f884e309ca0ee43d18ae318fb1c24614c901183647723d1d1c31c06173633383d289cb1ad463e806e89c70f5435a83bb077e191403782cd24f90f561d183bd07860f0403783d50dfe17c48c243d58d6a31f21e9ca710f46428a124c261047e0a52121c045073a42dc040cf01165248a400a40458102468c02242218e5a398c564410d9a823042022c0810df242dc040810d049201145a585210a46409c0a7831905261be422e91bd088a0434121822124b1090e22e91bd088a02141e98656808b02048d1809d021a138c1218249013a043427184e50b9a139404e810d008a147c1aa8f3f08360f52313c1731f5d139604e810d010201143198b3122f2147c38c83d59f5e05cc265424384920204086862d0c723cfc29383190cb21a9c36e874304850926086809d0e9609246e9902687a71b24313861d1e7d092604086f9049202740868da707a613942e643d38492027408680810c3a13946794249813a04346d380810e961be4121c0810c5a043431c8c9c81030924086809d01020f541e98243166211747c084e31e4a107c8a545cd9eba452a121c24307aa0f4c04e810d049202042718b290b9a3d746ef86550ec21d348a545cd813a0434272808087a7027408682490102138c2e683d3237211747ae85270632196435386dd121e1d0c22843d38b9a027408682490102138c1ea8243008a17c4322841707a5138e6b1851f024d0f4e1d18b3108ba3e042718b310a3e0c94134826f0ca601bc0b983d323d6461a2e6c3d50102152c1248243021a02741d185f11b4e17348dc863d08ba3d74780874b12222154449808511ce23fc48a88cb010e1c2c48489011106306c392890f0b0615cc824891307c2365c79a8d8f080e123c59f45cd84860f540408249021a011404e85f10e960e8c65e84e3883e0f4a1eac0810492090c086809d074617c42e68b2907aa18c431b8c29166211747c08b310a3e049c2718f259662147c093832504d209bc03781731bb641648c34c299e4a263c271c5830ae6107c8f943d58b9a02041248243021a02742f884e30e960f543178c291e4b09c46d981cc98532ca46148cbd89ca17aa614c6a70b12160c20f913f1232)) (q (ReplayFast.packedGroup 6 0xa7c5248ce71c46434c8e891cf887e12ac23050d392022e34398890d0f4a1d64869869b1d250d8e07185f10e16242440e833f0c8a47bc1b151419cc241b618f831d029247aa1b1c36310d71c9454543638be21c2c4848b1d23d2240c4678bf9095e46dc32586cd0e4a0a7c52491d11dd90776071833f0c8a152c8e781dd06c645ec81382690692439c6e2906d06450d8e2a5836310d61cc450c486ba04e09a41a48fe721ce3714191814f1ba90d8e2f8870b0be22f1c1b18a7f139a1cec32586cd06d2434c8a0886aa3ab403c813514194fe155c53d854b1d7e280427b91409d7f242c46481ad135521ae2ae8909163a47ec8f4855b15fa1d5e435867c86c724343d28363012a025c4b943638be22f1c20086cd1d7e240c4678909163a47a45fc890d0f4a20745cc873b0c960a7c141875706c628f275fcbc70be2100475f8f958e623e521b1c363180229520eec1dd21b946de02291b883bb07748d9c725145d07762f88709236e473c07181dd0c890a0624e85a883bb17c4484881d08021c944f88a8b15763afc0ee82811fa13afe4848b1d23f647a448188cf17f22e642ab855b0aba3afc8d987c2a36f17c438480e30c8a12bc8e7833f0be2242440e8b1d008a47548dc91ef0e4a47ec8e891b6a3f7083434e85e0a3a30d6c8e88e61063a369c18f826903fa1b0c17951b792122c748f48903119e2fe448687a51732152c86991b7153a15945458a9d23e6159c7fd87b4a3e72a2c1d98459056d47be04b80930be208ee107823aa3d709a403751d58be2242458e91e91206233c5fc881d0c961b348ea872514920a7c54551e9807200dc2f151d59eb627028e7c54b01c60cfc2f88abf144a1c244808b0b237a47044828a56a383409c1348349162a3f9c4658da721ce43ac1918193002546f63928ac6a37310fc23051b789e245028d9c87704110cfe19f872d216e1cc46008a5aa33f13ec2634e938f26024474943ef85160fba3abc55d0ab61d5c1b58f431d7e1f0c0ee8281050e1eb411e8c6b009145064808b0b12122c7410785e305fa0f5c07384e69d7f157475f4209800e08241f585e29ee339bc64cc1ab0b510cfe07186cd0be20cfc39d872d13ca26944b08ac11596290c51481df0e1601144818be719320a7c5424f1d8cfa23a477987ba853f077c3858903119e172c22b8909163a207414f890d0f4a2f9c78e869b1ee20db414191409ee31efc4728d710cf93c760ef870b1206233c2e583ab12122c745f38f431ae63c747b882e2993332642674ef3818a0cdc1734e6d831205a40db4373899e140c77c433f81c60cfc5688ac7145e45548fd433f81c617c47798a2914861c2c4848b1d1206233c5608679159625844d289e50a2a46d419f8cd106e61a6c7364ef3a09a1c444848b1d0d2a199c6688a24960713a426343f993262b421b7c43b0109038e1b78ae515a62c0c02283f915c23bcc07185d514c6073c7c28a4b15e22d3e5a78c548f83035426743f986de2b940718ad30c6228c453185f10f450dbe071926f008a2c0c77985d506de038c2f883f90c6e07ac0fa8d670e961d0c3c4843f00de05b4291856f0f810fe6581836f01c617c43a5832707f143b63988a4ea12b1cc451950158aea148a1b7cb03008a038c1b78ef30baa3e160fc81f11ace3d4e3a5843f00153bce071913686df2c0c0718631008a17c41b785d5131e1d0a1b7cf5306dd2c0e0718b0324cd3b162b784f109cd3a1633a86730baa1e4c0f581f502b240546b34af38a062bca6accd5900dd36563d68ef29adf03742674d59828e148a581c0e3222d0dbe5678ad7145a297c6ac820f06de35ba374cd750e4a35a456845258a4a1e0c2dc850924010c861b48ae4844b29dc532853b14d50276317863101c601142f885d5064207c4112837506ee0274245d18716950276220809c844b01142ea832103e207e431780e30916398437486e508c208943ae8522844b398421b81f102a2053c18c82248dd3038c37483251b2a116c29346e982a2053c18c8441044b18bc31885f1044a027435a8085057a10ec3748f84813b005444f8ec51baa23fc380809c8917436418e8151029209d4220806f010a10ec1d0870107f90c8602285d50c62038c4b18e8503f60c8424590a902921d7c192448b83f6005c4b184a106ea0c5c58182d509161acc23b86f289434614192432189420c82742c63112c6038c14981ef1fce110418e8b0386b60dd41bb8e84888311045814e85913e3b147768dd4992b29dc1f08a9c89431d7c18e432186460c740a48375048a01bc16a86b309421bca071c0450642038c2ea8c010e86263c8d991b90e960d2c037843f1eba43b24c7c6310dba3a12071c0e315ca0c8402285f10baa073c60086c1992a292a071c98f237e0c8402285f10baa1b0456790950c6e07ac0fa8a750e8623d43a5834b00de46f44888b4b0a9615bc07150958d822b5c56785f1236d1b0619080450baa30040e7898f0be21b040f581f50e8623d43a58327069601bc8de919f212a2d2a8ded1af087616bc7c246c1864201142ea8c01131e1b042f8864712c646f40f781c711ea1d2c193834b05b201bc38584a9121a11843d284371e4a0d6c3968ad51c7a28a24c7c321008a17c42ea81cf1802263c5258c9515c946f62ea8c0103f646e6149874a931f18c42f8898f159e2b5c8dbca2d041e) (ReplayFast.packedGroup 6 0x1cec4f28ab5150a2e041428c690a7a14e47354c6992062e64417872d168a2a12417c72d14e118ae228862b105e49ba5a4c045219646ca417c0451f1e10fc8dc8f5d0dbe3572315cc6908a207740718b490c5648840228f8f00d601b48dc86df20f518ae31e862b14de45ec4ae89e1008a192c39d86cd0be230047448a4115661c24481890b119e2e64464882f15061d2c2678327016a37c2417ce55184d18ae022862b0e961d0c26783270dca05cc8dc91b300de0d2476c90948c57192c39d863d04561b342f8862b0e6225044e28a4d24c6293a315c5f1008a3a24384890312122404485890d119e2e645f38b1d171a306c46487a523d2482441791990b0a496c64f91870d563d2c3158916993f10fc64f8f5d122d461e32a8447122e461c1378f811fcd20be7448f950be22fe4325873b0d9a388c613882f0eb20d6c8e086dd0e854706845900f00d641ea417c69b0d3a3004366882e984f2d145aa853d184d20be51a8d71186a1e4c4178afd05963192865c43f08c21b943a14e898efe46dc63ecf810e992d26634845103ba038c86585f10c7a31f4325873b0d9a2f1c38489031216233c4648bf924121cc47ca8b49149a293c1d88b811caa3a225a4c63d18fa2d2287fcc4511fd31a663484510a9640bc2918521087e11143a186dd23fa496c8a48911028e484c0374c6981c611440ee8c690a96432e8e09220a13b0ca41c64c698a9631a463ec0450a4614843a5902f0e86133c21f86dd0d8647f41a4913098d317c431e804518d231f45e390ca98fb17c43848909163a220c4818b99119e192c39d863d0d9a2fe45e38c7d24ee1d447ca8c1114f60ec45c08e231d132d8c6134c7d94ce155c5354c698a9631a42918521098e133c21f84ef23663be2634c54b0e12240c5cc88cf0c961cec3668bf916921cc45268a4f138a0ec45c08b4516c61164613c2851cd52f0604c80950b512d268fd902706920b4c134925918d23f9c48b4451a16e114484e4b03967e178a228d1170be2309c22881dd0c7a17c43928ad10e1224244808b1d1836011464f91dd160643fc48a8127029e496a581cb030e4a11442f887091202306c0ee863d15a201144848b1d193e47741ad87590d02380448a878502a22d2c7448f5d1782461c21f84b116912c0e934845103ba18f40228b030be21c9463e52778132024c4e883e1081949a6934909ca4eb0f6c400527188e611a468a51b7895a46da934c64b01c6077431e86cd0be21c944b689f1158e29dc545926387622e04384828512062e645a28b6308b239aa930c2170bc1114684e8451216d480e1a19202875f199c33b874113ca25845388a85076215147bc87930f56224402383aea4bf148c290843f0d86133a92dd0e724b6004a825c01b2095496e355913e88a3114488b4c9f888e327c1d0525983ce099c14a5237808e103a919c72b14b148be3958a4c88a3038c22891bca43f10fc6b15201922e14ec48951d1a3a206428fdc44721ce43ac85351d1887e196a0c8c19100dd114686e854b03ba409c2a58269162a2d2c22881e71d2e0734340820518bd441e875801298d30a547f381cf03ce2e0447f493986860b4c13481f30529208667383218b421e4c2328891067d077607181dd159e0c846348ad6864324e402281dd01c619148e783210e96133c0b9873100de0d2452f432183ba24e40718645008a473c8d98a47220e10043668bc7157228b456281df15122b3c4f68969064220841078cf705ee0ecc34d884510962f9c46482e31ae612ec71551078a962f1c856804507e649bc813834904d23f9c4888da71d2e0c8c0a78e8c9abb38046ae8910a1ff05445a58bc1064a16141378010834701743c988950345406e34d83e90bbd068e57e849d034524e60ee909c86c7439c00a433f95fa12740d285a483bb0d8c0718645067e077478e901b23663e3c49c501b81c60d8c8de43f3888e0fca1b1c0e30c8a0cfc0ee8f1d0be20d8c022874b2366131c79684cf0a0605cc03783492035434e6b780dd21fd0d8e86e833f03ba441c022836301c6191478e86cd0be2192c3928f9512da27c45178c8912122c748fd90d314921c8476e50d3945e322448687a5121623244f889b112da0b6c8e88af3142633040d68efd071e059c8695107808a038c8cf864486c70d8c86e4f1d887e288e25583c508c10d8e392875119ee28ba14fc095012e0e42143c523205e1f0426791fd220d077619f864b01c6191436685f103ba27844ae8a27157e2a0c86e873b008a473c5e38ab30e12240c5cc8be71c4646cc52081df175a0a1c78e41dd83ba038c19f864506c601148e7829f0e623e3c52b4939990e295a14fc045239e17c45e3829f143a288c38489031732388c8d98939142d37560088dd492731c2448588c912062f9c4de89390e76192c3668ce7193b35c4735429f978e01148e7873b0c961b342f8829f139a25248d98a37193a3b766448903119e2f9c16f8d731dba0cdc22b8e6a853f3e54366870912162324904829ea3df11942ef429f8e12242458e91fb23d2240c5cc8e23119e2fe448588c90e76192c14f8ce706d2434a845d06d201e422a8d9c00b0e950d8e07191bd06c646ca435c0af05e50d8e1b181dd01c60cfc32285f11912242c4648045241221ac6448909163a47ec8f48903119e2fe448588c91732192c36687251f2a)))) (q (q (ReplayFast.packedGroup 6 0x1142288f8122f61c243458903121224044678d37163a2c2c5fc8f5f17de24b41eb92430e62294480d83e706d22cfc17c48e990860774071802d0c82011447a84511f02440a45bc5f10d16011449748438e9607722a2c1dd005a23d40ee85450e960d1c89b454581c600b4320854503b91ba621b843b07fd151602285258e96002c228c4a92371109e1ad8eac882f12d421341dd81c600b40ee91148827404c1f383f396020bea060c54501810cfe2dd8417233d0a7602e88b70a8d077601680e3211e19040ee829d237a0cfc8228acc867f1c9456f8af11212240458e8b8d161624b41eb86e90a9643343aa84eb1a16139a14ec0e3237a038c01686430c82423c0ee829d046617c46cf8709120624244808b9917ce34dc58e8b8d0e4a2b7c4968abb0d1619bc5248c5f13e226c44b68c351ae2313c19f90cd197a1d6480d89371b990cfe20084d30dd21a2c337855b0aba1efc19f82c324390a7611985f107e6152c14e43f3a37a17c43928adf0e1224244808b1d171a01145f790f307e6433437443f3840a43c41f98b4b204e452c0f9826903990cfe25f88d307560fac43a887b10e61e6c10987910ce202ec62741dd805a038c32081dd008a467a0eec02d01c617c40ee854b211e0a763848901171a1ba20eec02d01c608cc07191bd222e077401680e3211e17c46cf8b4b053a32f438489031212233c5f38d37163a2fe48f48d7521e21c943458f5f125a2fbc81791f314920f9c102914b037e09c40e68d71186a073c58b429d8be2038c01686410f06423c27885b90826210c7624233959a411455f41dda22e038c01686430c82077473083450952149421f881683bb077440b422f829242820eecb4b205e452c0f482712142421c179402d83ba1144572802d0e960c9c022822f1db2292a117c451005a1d2c3a18045099e1dfc373822f0c7a0cfc0ee8bdb05d61f048d990e101b60ba48f885810b0a0144126843b16d6086c01f402d83ba08bc31e8a790456114419f854b01c62b245698ae5136a25c44fa85f1151a0ec45e38abd17021c24484890b110623246738e55050a313c3db87ad0466292c0ec90f5017a030c016423381c60774564822f0c7a29e45728a8d0be20cfc2288bc7157a1c24366873b0a96242c4648e5517020a144b889f519ce1eec474867d0c962f6c89b422f83ba038c572833f08a219145e38abd080228c42a58ac915a626d44fa85f10e16240c4848901121624344678b1d18361fa446487a5008a2d2425c84cf0e963cb426380b5064e2a7c2818a15035a3f646358efd0b4e045c0888183053a08cc11785cb0bc230dc2348e5d07692d260ee84511b722d248ae4db983ba038c57286450be21c2c546840117b639ec5254bdb980211460ee8ae7136617c40ee80e315920cfc2a584510c7a29e45ed8ae50e122b9c56987851202306c6dc8c45153d36e63338adb0b0216145b582d10d5609bc3798ee90cb12f6e0ee84510c7a29e419f854b15ca2b4c2f8856f230111460ee926701c6191420081dd14622b9c19f854b15922b4c572897113ea1b342f88bdb221a2314481890917ce2c74022867908a22af46dc846f142a2bcc4be8a4a88df33040d6853f0a8211bc2d34db98a9625c44fa8a8d0cee14ec67385a108df1e4c448849d08d247ba228cae5159244344818ae7233e15c42ba8b6b0d9a17c45468db9236e11bc730845088df2b245f38a3115ca26d44b889f51496435c2378d8888a346dc13783230322147c2284e7b959228c40ef8ad31206233c2e583ab12122c744da897113ea074c5fb4c278a063062410c1fd0392474219fc1dd01c62b247448821067e0c9c57285f121c6292c73d8df1146202d402284cf0be21c2c481863d14f22e64467873b12e227d43668a8d226e192c5e38abd1e9614e461350e39d120cfc5a4cb49226d0cfe4108e8903ba038c569833f1d1220841a583491c1e07745a5890f1f0201141a380e30a46253c290874306320c5c0a78645086e1b743738caf16d50cfe7c0834b0692383c5a5890f243e0d1c19f8bc71579432e62787930f7e22440d282809e972a345318a4b06523d2a410c74b1d110cfe52585f115922b6c572870b120619ac5f389b512e227d45468669067e14f462788210c7a29e41d88b8103b243d405e85210f1a10c493a482194962b2451890d708df077c7f2433f95ca2b6c2f8870b12062b243348a4b0cd6242c4648909163a20745f38b99136a25c44fa86cd0ff22cd453c863d1462435c0ef9055075620847798209989e1e4c23788730f1a224419f85590411208634b85df08e220823a2c6dd0e893a260ee80e315923a245738667225a2b6a7a5c5f114961c2c4818b9917ce2d1416f8a7903be18f45184e8983ba499a5edc1dd17b62b925cac5cb172a0b7a159c2b3063d327e130831c98d312bc21085b9031214240db462b802a3e4a228c6ab1c2d077631590e301c618ac22881dd18d2447c89b863d0be2327c0228c010e960c9c3968ed91485327e38486cd0a962404417890b1192306c48188cf0e761cb45fc89e5150a453c5c0856f050a327a634c62b01c6447c3158c69226d327e55a8e550cfa1fe4474853d0f7531a622885f101c6077431e862b169631a42918521178e052479f84c7099e300406f870909de4542634c63d0d9a17c44178bc70e121cb448188cf17f2) (q (ReplayFast.packedGroup 6 0x29dc1d882b68ff340dc3fc8ad9148627944d289611b122a1281bc95913ba26745638a811b1228fa3fcc66715161fe453b4fc7816a3e4e3728f370cce3d2e5588a930916282279bcabb153a122c50946e58dca2a5a744c90d0f4a240460d8b0b12122c743bc87710be23a247628f158cce2b4453b8a9d1dd3242458e864d18213a265658a9714e23a241f085e305ea346a762c727158d3a265658a9716de351a73dc7010059351e5608acb15b2290c4f289a512c22ad482e867705ee085c4124c698c9a3342589cabf188a2a4a435c02d192221aa4beca8314f63044532492fa1be112a489cac1150a2d14538486b832244a2210c5730842148c0b48c6888df2b2c4b08ab5141a19e4237476995a22a2c5b78ac70cd227c44d8896d14ee47741f08c11076219ac2ac85e305462d8c3da46e78976172a372cab5141a122e0d68238865f0ca476c423f9c0202120ffcd470a4506460c8802d0d4e17c411f87010e8607fc3b4863d010244ac2a585890ae6107c92d870911fe224c47e89130062232c42a8919122a240c480890b06722f9c60d88c905be37c46b886771e6a07647998ed1162507fe016819103fe08fc37280810b12496c2b9858709161a9c02286e70c7a47d492d8353010202141978ec524e51b9e32284b10de60b4491f46e5805a24bc11fc1ff008a064401686a70ee21b944be835310d6191473d85870b121d8c92d8081237248fc042823f00de034c267423f8dce3a24131823e9cf725f437281ff008a00b4353902f0a4646e473d4ec5828e034c26481750a0606ea744c263206d39ee8fe8d47a262133a435c02d0ee206444be863d10d525f601687710be21da431e88bd0a9616242c1925b0e12240460d841f010223fc4738c45123122f6353912a8ed3064401685f10e2239ec481902717ce107c040858924b623f446588bd12fa2452245c06b1d8907fe0168c91005a122c380876903fe18f42f887091202306c6cf80fb125e152c744492f8d4e1db46a3865716e210fc223892e89171da40ff863d005a17c43b887091202306c07d848b0a96160c6cf8e899a02397e6228ad09a0331149194081888e0202245c6a721ce195421f84470a4647f4923925b091531f668d92328ed300b46488191005a1a9c36685f11a021c2448187691c021db42c385890ae643ac00a89f3002231f23b4d1a90ed2409a680c6a70d9a17c43bc8709120646a4700865704de409c2c38589083e00544f98c7da402224c47e8917006221546c441ff805a32440c881ff10d7471c395915b068228ca0ffc645008a00b40ff8771239e31f20ffc1910be21c440ff890b119200b493981490d4e3404873865721d6148c223827105aa152c2c48573083e1d7437989f31f26480472f41ff805a07fc3538657051a324a0ffc02d1cf607fc197c6a71d2e01b468090e70cae48548e38447125e21ac19741ff805a39ec1a986a71d2e07fc036903704c61a9c3ae90e7238e40bc29191fd065d39ee8d4802c832306440228e7b1ade00b47448ec580da49ca744c06f12721a9c6488f1503e63a5c32a82f3088e03542454e7b8322191478e8e7b21a601ba73dc02d03221a9c78a86570516202a6e6c0d7228d2d26008904921fe227a435c5890ed906460168c910d4e17c40c8886b00d601a482586570e12240460d8b4909160344139848b0a4602cc2a5858301ce13646cfd00315392d2692d858923fa148a435c191005a2d249398c910d4e3a5c0f990e70cae195490a828d10d52d2601686a7008a19148e7806f1d2e064464890e70cae195490a828d051621ae223848b10d600442c48522925f1da4497448ba10a24520c8cd9f005a324435385f1169201ac034814922820644706835b06ee1954138848b088a111c48a891711ce00c442a88931196480438487011212240448c8fc7163a2c2c60d8cf1875633c25a4c02d24e624e40228645239e01bc01686a700da3a5c1348343169241b458a88e7117a0d6c7764db986ee091400a8011122d03ee9178a76807b03ec01e4d9f805a46dc3bc86a70ae61db46a38b710cae111c497c92f0a4532f69028a8a925f47f418d83788f63036467f449f8662313a228c49f0f190fd617185c90981038e34786cf1e6e2bf2016c0e3005a24ba0eec0bd1255038e07183f5159200b45708f2f07ea038c0168ae503ba1904022919f08a22a348d98a4b197a28543d880c314c60ca48b94cbd95c22b4c02284512366292c578890d0f4a2404585890317ce467c5468597159225c44fa81050f62298c7478d710cde1e4c3fb8c57190232de0bd81ae91d347c426743f581c600b40ee83f50c8223d488f873114ae1ec602284511f1d0fd601683f515ba23a478245458f6221c21fac3f50a8a0774071802d0c82011447488f5233e32dc3a58327197a3de4685c72d150932f63968a0c91d3038c016864103ba15141fa804511d2114447a48e991ea467c3a583271f0223a25edcbcb096a11f432a4b4984d23f9a474c7311951210e1f38b3e87eb00b447483f5005a210c49748b78a06131a421c02d11d242e485f80e3005a190428488430c8623a485c804d03ba197c5788909163a22dc39884a91f02296a58bc36b1c2923a60ee80e3005a1904474884311ea01142288f8124dd23a601688e9125f1e243a181dc91d3038c01686410a1223a442181dd0be2) (ReplayFast.packedGroup 6 0x3fec00383ab11a62ecc6b8829c86af195c1468356867f02746234191813a19042a0852309f606440c4833e832301140c84541813a1e2a29fc521087e148c81791fd08dd132621f91fc88df463c0ff424b802a004483e41918a4613ec89884c8813b00b40c8824b08de324429f8d7d21d6027229fc02d032211bc648824b0a7e027435385408a7f0644016853f08dd150658f91fb0cae452413884208a7f3244873809c88df092c52f81910c5e29d43188a2d159e11bc0164515920a2b3a237c70115360f844828b211a7d092e0c8802d0be2092c648846f0a96161c2c485830e12240460d809d0c5e43ac8838015169111be2f8802d032218c4317824b013a1a9c58f91fb0cae439c1388701084241240088b89113d10865a58082849700b4648802d0496064431785830a9618c42f884210e12240460d80fb1a02367a210cad1145e29dc91e8a9c849700b4648802d049610843b686a7225105a629185bf031205a48e44421a2520644022802d0baa1b74380862f0c6217c432b8655131e24ec14581c9088e49cc042827301a202cc8e3870901ce240460d80fb18fa367a125c191008a00b4125912887a706142b5433d886e01ba199cf7b05ed0ade77183331aa1092e353820d96e2082632b893b0ba906460168c91032200b4104820d1afa43ac874421f9afa1ad420f8d5c841b0644016820915c62b1410f8b4b041a1b746ae8e02843f00b40c8820906ea0ddc8a48ae3158a439c70142098e360822106c76d0d4e380a104d1e5032321ac1048c0103223b14016821f122608342108644841b0644016821f0b2e21ac1048c01041a1c042f885190c7a1c2415b890911060894333896d151631a453b422593c249dc4e44191805a21ac10f891304123004106870103221b343a785f115822b2c4f28961150a2a5c3848ad91212240458e8c1b0cee2dbc112842114e108961f08c110762178c15186a116c619e4476421f805a21ac1048c01041a1c042f88709121224044858b1d1836232410f863d044a092c762854b0cce48247a6896d13622b445458abb145e47cc26c8ce720aa19ac5b782c181ea1ed2125c225043e18f4106802d1226082416d886b19223b1401685f10e020c3c3338709121a1e944808c1b12122c744818b991e9a25b44d889f115a22a2c55d8a2f23e641543358cd116de1a043b6835b1ff63a4a112c21f0c7a100410685f1005a1c240c88c911f8d087e10685f1005a1c244808c1b1212220c38081910a2a087c6488ec4843f17c40c8802d0e02083438489091106240460d8515163a32443b4420d8412244c435802d041a15cc2918e3124da14840a781490c8a06dc2df86df08b61db4730806f063607cc10f420d841a00b4489874304121c041258ec50be21c2448587e9008a2bcc26786670449092e02290e0844b02d479b420d805a244c3a182090e02064436685f115822b2c4f289a512c22ad454b8ad90e1224244858b1d0fd2232402290e1080218f45798a2908de283433c85590aaa06b4112853f0a82133c3c980b515fa044410684d50bc508960d68679121a1e9448588c91d7e16a424e888f11221efc3c982c106790826016870103221b342f883d30496152c2b98225080218f410443af802600544654209875e324410445cd8cd61e4a1d7c70912162324904890315822b2c5218961145217340ef873b1db908962f8802d07a6092c2b9854b0e0206443668c910449092e016891304961084125863d0e3610041e9802d0e02064436685f1075e08263fc8209158d1c6e648802c84131c4448588c91202306c4848b1d103a240c5f387f90e3625b44d889f115a22a2c55d8a49153a28bc8f983ab0cd641546a78b6f017a12ec0628208875f17c438889030d9a279464885cc84970f4c016870103221b342f885190c8a08ac5898597075e3244762824b056e199c4b689f1151631a68f983b10cd62d8c14e43af95822b2c52189e512c22a145388a970e122e041d883e1120624240f08f5716c62e644418f59075e0a7228acac115962ad45428a71152e453c1f083b11a2a16647ab43d38be20f4c31e89130e86064428a43d3805a244c3808743032217c41e985730a423cfc78a8ad9148630a619c8ed887a700b448987010e8606442f887091626152c1e9872718512c4e2f8802d12261d0c38081911e2a1c2448687a512022c2c4848b1d15822b2c56c8ab514e22a5c60886810cf21db41ad8c690aaa351a3fcc6670e12240c6c290368b9b2b6452189a512c22a142718d88844b1c244808c1b12061fe41128ddd1626173472f4e898d2e2c0a634c9011836453a489c02d0ee21de40c885f11226100431e8c691d12322c3808fc71d8a00b44848b1d0c7a10043b885f10cce25b44d889f115a22a74517820f0bc60f9c0e94fc792122c745608acb13ca26944b08a851452138c7ab83ab041e074c2f14e89808a1de43b88c8b15e6242c3f487011f8e133a634c9130c7a00b43b881910be2145628a871112122c74762866715a231a4517451595b2290c19c8514922700b43b880450ef206442f88e89208a322c481890912022e6458e8c1b0e02244c7628769856e377433387691575244e2718912a08b00b438090e089c7138c56c4e89805a1dc42f881910e023a2478acec51e2a1c2a744c7710be22b0456c87090cf23a2215bc6671516))) (q (q (ReplayFast.packedGroup 6 0x3fb450a48999132284a7abc72b15153d4e52c872b15a13d367cb8aba9e2b1cac75a4bc9957a1cb455a4b9b8c0a28924e1d0cd23b925f61f084991735046e5e491a30235221e4438d8490d71a2c4be886b1e2a0ec424c89c322dd21ae4aa89d914d621ac5484f158e6229324beca6514f629fc6a0897c9dbb1cc45694e939d261d0c3be8887a2b23b7454f8a79151a2af47d883e1180621f44438b5d0f4a3c1680385de9dbb1a2c3988a51149a043452a4e9398ea297463a8e7a9d2346e48d94e858e6228c273dc73115c1397e47c86da9c071be48b84ddd8022232a6c2d10315c135764b689f115be2b1c53b8a9d10d6351e56f868b15cd3516561868b159134fe0459218882f010404384169a0346fc3418ada99e313f42634c8b83e2175263ec0132299302660485de98e323746088a7a98d30ec453c486b8762304446d86710cde21aa62ed07715cd0ebe00883ae9793046c37c8bc924cd312e3958a62984b036c181850518e12e7e1d882ef05da02d40e78b9e979f071c01f4bc982361be488b4bb989fa0114263486b973212f443584c0966f2b2c8268ad08c93192455d486b82ca0a720abc499159e1a0c4f689ad12d22a6c60883e111c223746a58885119223e42ac8555081a1b6c331924d20e20b0c62e85a88237046c8c68157008a046c52f809d15ba2b3c59b85d51f0a291c194886b12a628b2435c5d510d607ac6b3843f10592cde08d91e4858339bc59a415782ae0b0459b802c976740bc90885228583046c562809d15ba0b047824b89818a07725a4c0f3017a3eda160c02d0a4210fc2918b05205e046c8fe87692291055e08d8ac5013a423208dc09d02ae0b042f8811b0e222404585873506e5214662a8a42904f133c237cbcf0e95108e566890514550dce56589051451070e3a585d505260d420abc02d02ae148c09b809d05822f0c1b98e7b008a17142f8822b0c6e070c0fb85d485332a5c5a38a0c84fb2ad40d68a0c84bb296452e8a4d14b63f2c52841c384120d743848c2512062424104885110b62f9c58e90fd0652315484e827d06261cd40e1829903ca0974411880486e70274321822b058219040ab802d0be20dcc16d87010e1224044858b0b0fd2108c8a287350e122404585890317322b0456a8acb13ca258455a8a85104e0d745b18e2305ee08545d94423a38a11bc26384cf184e022421180b511da1d2c17582e912862ee41264b139fb2283a4c7ca950d062a62476ca5514a2122c4fe48278e12240460d8b0b12122c740138ac1159627944d28a85152e0eac6a24373813a190c11582c10c8200b42f891c50a4604dc1b98701228a1cd441388ec92272a0c4c689cd1a3e29ea476c735148522ae51f865f148920b63a58523052605b403742c182ae02741608643008a17540e78f850be21c44484881d0ff22404585890317ce315487c47f994b2297450c82c90ff10b060ab82c1008a21ac2ea81f70e960d440b685228583055c0168bc3058120a621f8520858300b41608b3702ad209e385890317ce24343d2890118362c2c4848b1d109e2e64413437386e6131a39cc49308e2168229fcd0923650b06645815704561f3448687a51202306c5858909163a240c4278be7173200b40ab853f0c961cec3a785f10a321ce43808655088a10fc223852323fa04dc32588291dc60a5c1ae82c0905304dc325882786ba0ca484e82c105320c4a160d241053e22ac13e8827147e29044c08a3d146e28e47118b6f1ff60b0417c482784fa0a7c84e8329071e37c4189815d03860974414882710461eec404882d1d2122ae14f8c55147e29044c08a37147233c45c147cd9ea6148239ccbe71732295c4a089c514aa293c51987391c4635c461a879884db121c24183a1010d055e0ab91288413296452e8a4d14a2273c52d41918fee06ba0abc26d238e0644340809d04da055a0c8c191041201143e64209805a064458280450caa082421f844711231da4291433f9a621482136c02d067e0644022886b205e22442908523087e34c40378147247e02140f5826d24592246022808d0d7a0822208c777145d0cfe8948191082218dc19f86810be222445688a2f0e222f24484489183220cfc20886370d0202740ab47f99fa22862208c191008a027432388910be20cfc73d8411008a00b435e86bf013a191c2f886810e561fe40bb8d509123497c435c1f50ba91fe63958f971282261452c8a5d138a29343848499121234dc58e86db0bbe178414d8e851155104653b8ad1153a0f8455d89f112da2a2c3848cb11212240407a80f311062c7460d84111cbe0e942aa8c4a8237046c52c8a5d0d06296a19fd12903220114016809d067d1f3604482088ed344fc9238084867f1e2c106876c832300b419f8ad1158e06442f887091202306c5858909163a2a2c53089f1136225b43808a9d16de14842188d4307560f9c3e64191867e298401685f103221a043848ad113e226c44b685f11212240458e8b0b0bbe1c0454e871b87d20f9c6a14191867e29840c8809d0c8200b42f887010eda2a741ad870912022c2c0228b471426140c57984cd149202d4322c3291be115061f48842832317c4384833f15a22b1c016854103222a2c53089f1136225b404e8adf0b2e190c11585f10a32240c4848901121a2e645f38b1d1616306c3d28701153a47cc5b7835d1a86) (ReplayFast.packedGroup 6 0x25f6168897ca3a31a2c50751cf8ba224ec32b51c98cea38524abc9571dbb296437c8edca3831e3c50a5151802200548e0495783ba152c8a8895714a2297437c8a630d1627144a0836919ba248c42388a70b6a0bdc17c84d7042e08547bb4eb581ea3aae4318afc92af07748a891911366152c16d86f91d6a321c755818f1f8a3aac0828731157a2b8453c895716762b248d190be831f1434026863f08f616540cc818f1b613aae16d87311d5547160088015002623fa8e0c013122d464637c91909e7738542d3497d8c761bba0eec1dd12fa21ac52f8bc322e9378628484af1bc108363bc86a70eda1bb432a820d095e45e24bec86b23c9221e71186710f2639bc78641dd90d6297c395886b159e2a6c52f82db110e29d41f0851915722a244d689ed12d2046c57191c115ba3cec2fe864b238a0ec4607897d10fe2e6426080bd02ca07728e2d0bf158947064358a5f192245d20e9c5f903a538ae0118e2aa37b180460851b9809a486a8d4c14d2351415e04a9056a36f17dc60851338bfe44ca680c6cd1a01420e17c80f501e6420a0d1ce2f0345453604a914c9c5738bc7154933988a24ca489c9491225105e01d8416a3532c149235199a3b2131a838c0151e45415e0109070980b14f460249e385b6278a08fc06d023d32862958ca0847f1afc11f4d018bb2340220fc41f169509ce0a48272a0170c3c80544e1890a138269cc08d1a711dae3b59056928f0e744a3518f8f26313c57e82130f19130e22b83b683af130c3e181d70f2945661b081a51fad3d36578890317ce31540e7890d0f4a3a544848b1d0bf60ca46f880c5017a26444e8894d0ffe319c2e88a9298cf17ec6b881d90cde3a8c627868d18ce1e32601c095012e0e4a443c887180621ac08d8a891572291c1948f3b1e9a453e062853d1d4d45360d2859d1fb13f1e2ac8f57834a168a109c68f042617827a6c64b0a32466441f4ba1a31e173a41fcadd06522a2454d8acf13da26b44b48aeb158a077405e82e1107a20dc41f8be7163a306c5d0885916de3a5433887ff0985077619481dd107a20dc41f8be7163a306c5d0885916de388c74a8671189e1efc3ffc68f001a17820eec32905c20b7c0f081d903ba19bc1948c4f0f2622243c683e70ffe216c74a87cf11c2178c2ef800d193b1a3457e47cf90ca1f3c26b855508691ffe1f388a711ba1ffc5b78434980721ac08d8c0314b2297c5278a6124ca297451985fb11a60e8c6238dc30681300e43591e31e9a44a465e8fc70c96046c28c83290e1a1cac48189091202242c568896d136227c454e8adf17322f9c58e8c1b0bf631541708e8f039e300c228c0bd1c4635c40ec81dd00ba313c4468450910f21ac08d86cd193a3d5c648914d14be293c52a8a511466298c38685571206242c5cc8be71192339c4e289410c961cec4438a57015a174234ec36b0d3a1d628a6c86b193a3d5c64886cd023645d48c88eb91d86192c39d870d12062e645f38c5516e63a3c0e785d10e6227d44438ac89fe317d47118d7116de313c3df86998d3249827abcc9d192244da79dc86b2235380e39a8a84993b1b344358e03193a44a2701c9c514be293c530898514aa49945198cc30e1a240c6c2c67b068132764358f571e9a3f1c32586cd0236478c386872b120625b44f88b9917ce315461a81cf110e300e2e88ac6910f388c64e486b9c06407437e91511c06453c37c88871806146408d873b217e36148bd922117fe21aa601ce0322a2046c8cf88870df21cc48a648878df2453c8a88e0302362a7c5468ad312e226d44fa8abd15c2221c8b78ac90be63cec8ac8a790a7a14e41f08b3b180615542ac887f10fa233c5ae8b5522023fc46084f3b8236380c8a7888722de4544200907d1e7545be7c285d09e771be450a915115c22af45468a9f1acf2b240d689f512e2298c7d88c8301e22114425884717321fa442d8e23022a3fec1c78fe11e75221e37c8e03229e454408d915d22de467c6b386f922a22b8408d8e0322de467c53c8ad30bfa221a8cfd07d2333173c2e8918f878e20b24abca9f15a626d44fa8adb157a2b8453c86830bfa0f844df849912ae302446e85550ab223e485182c90586305283ec50d0a422f2c83e408f87ae023a6d4cda90015463651e89fb01e23aea8c3ca7b190628028c0c74b02da0d428b9ca0b141217cc42185e0a2df2a347558a62a2b32a348ac8ae09d572a7c4b889b513ea28545258abd1d562b828accac9153e2b4c55e897d14f1374e56485f31ba5454663a8e02a29f1be489b514d94aa2944531912d9b7e27f288bcf03221b2f745a351078c0a28ba881d1030c0a17f4515510394e617fc50d50ff83e21742638c68b0bfa31c24fbc0c313ed32ce2868cb2a1f335e42e750d78a16435a879c50b06061c8a871ce4105bd3c462e785d122f23c424d9c6f91365435e18287229d570ca40d680c31d5630f4753836106be20dc41f8be71836232442c8d9307262bf41638e6e9acf173c2e8917903ea07ac6b350d3a2f2173a85fc5d10b9e45e4846d2291276196a773cee717ba320a843c50720994216290852306aa02c4283804d1b6216dc217507d86aa10941cf847f07fd41561eb848d084941363c084af0b710b962e482e49e77012c1958f3aa08b0a4c037503788ee1bb2070c0af02d603827ecc9df09ad3f1e3958a489f6f)) (q (ReplayFast.packedGroup 6 0x68c2f98fed1dba01f438381dd1a06210c44e871d0aae1a2c60288b3118a4824596471d90fe100438e489d977622745fc48b38be6234440d8bf9116624c67ad89bc9167211c2f985570d1640846a5471d8be6340c39d830f0a3225c44fa8a3105921c7442d88c511f224c432588b30aaa156449a868f15fa19bc33886cf1cde251664c8792926b0b242f986db0b3a25ca459cc050cde19c45fe471d83be17cc44d881b1076353c443823d01861c72421cfed034617cc6818edd1166210c462887f0aae1a2c6028b3b24122514596487f8be6340c4b889f514f22cec46385550ab221fc43e8b9916ba221c8808d0d236d210e2f988d11102229c46e8bf9044a2dbc4638a791d7624b44218bee918f0f8460748b39fda068c2f98d03136e3b7403e87070802231c42d88c511f2446c7b785570d1630149048b2d11663bfc49a4f6f845617cc681897113ea285406181ad1ede15542ac90230d1e2bf43df87a90096045c3f28b99110d408e0d685f31a0619bc338902321ff14f43dec3370f79408e2ac8555035a030c62787930f7e1eac161804b0db6045c2cc90230fc93dbe50a8f2f81e23bfe5ce8f6f09b124c647c85f31a0634047af8f2f0aae1cb460289611659231e200822b0be623444538bf9223624c42ab8ebb0d16229c2f988dd16de08ac2ef8eff1c5e231c7af4eff91ba37b48b9493193ea37b450a41a39fda3b7403e89b7034628ac55b90c9180a27a44b28ae1159a1cec77f885b118a1cb473382831cd6114c22c89309dff17e40ef89e912ca234442388dd0b96406c1d58f14834726dc76e8fed156e43246028acd13d22594570822b21fe216c4628923034643045ff8a7309ae0ec472a88a51152233c5cc888316aa316c20582851dfd068e4db8edd21922b34570869d1352259455b807d0802399c3ac869b2236283c0d68d6d1dfa0cd40d1511b8c7e063c8cf50ff93d22594859c847114e429e26b902187d23f127f6c9b71dba29ec5418a7f15022a34543868b0aae17cc4e6894919ba248c42388dd125a406c7e2c3e71e2b0da48414edd98e601f26f6c89b0fce20ec4b54d03807200d401b87a080fb26dc68189b70df223546f68a9d15a22a2c4b689b113e2351c5638adf15ce43342f98c051a962cb41f483e7114e237403e8eb9967e2fba749c9f31d0b0ddc6ee4db99b7237741d7823f847e05447064ddd829e049c6594db986ea09141bb80151bb932ce0448589084231de22390a6847f1afc137823f088e19725bbc3751b712cb62f98d4b07d223144918d270d3a24dc81049b798ea1be474289b70df232cc57390e721e126de37c8e850e0e077437c8c770b2a06540cc819b165a2b9c87881271e02111c4db88cd1f522ddc0594c778df231dc742ca491cf71c945254c778df21c1c0ee8cb3153a2b9c56890cd21e227c44b68369169640bc48a81bf1b32248c63b87589bf340946274d99908e229c2da82f705f244bc26b4cb38df22cb63928b2c98ef1a047004b2d8d9a2b4c5648a8d157a3fb450a83390a7627d44da8971153e3a9c8a78c77118a3f1c33c8b2d0cee313c2aa87bf042e0d9417b884517ce19ee33d82de965b02d45968a790b42168c229819f1c5632cc2348465146217e46a54c77951a2af429d8ea713ea26d444d883b21662e265c482de92a7111c138808292672a2c435c72515191f363e6886b0ae647ca02fc7810a0e12bc391805f1f7120fe31a8bae8f9b40748f1886a8d5b2e6435641dd907e297c0ee91748a2b07dc155d0ff04a50a9e7c291f522dd077641f81dd148e2a246cc8ae319220a9c55c8add1536297c56789ad13da0aac2f8811b008a152c6be8297126628b431b8a751bf2055c7488ad68557297c8b7911a84a7095c12982ab04510a9e41f81dd148e297c6cc8ae30e6a2b5c153854b0f990c460d68c8318ee08e2153c83f15122b1454d81dd148e297c6cc8ae319222b7455c8acf167629d439a8ad70e86331c50882a7145a1f342c385890ec20c44066913f01022442188c2ff0e960d3c0058fb3087e36dc0588526854f0d7456789ad13da0b2428a89531266083c42483110d1e0a9a6e9c0f501e619c48c74d999c2220fe76e883f14a229544e2894110d6152c4d98a5d0df2298c34583690eb2248c45388dd1d76326c8ef84d713fa0fa41f3818f167e28642ff85e0936731d44d98a60907f1be47e281dd0df23b0c6cc883f234645bc89b4d6787ce420a41fcd6703ba21ac41f86f91d8636645c291571cf63a1429f8dd31a0233da6b3c1dd107e1be47618d991d26359c75c4e93860221ac2c991a303ee43fc114824f12860bb26b3c86b232220fc37c8d991cf6359c74985fd0e6229e26b3c401031e1cc46b38a149b331be478a4957967e2c62499c5ff05922414424884b108e207458e886510b62dbc4998c651b3120fe37c8c751e2907764ab81dd107e15cc8bb483f92ae2a6c52f8acf13da25a40ee854b22ea0ca42c385891afa0a5c41f873515ae1afc89f921520962444051835d23de20dc16f81cf23f717448fac0450ba947be5858c1b0b6a0bdc26b821513bd20fe4ab8a891572297c0ee851922ea1cac5718c910a96301439a883e92af07744ab857323de47ce531901d24b947be4ab901d23dd0c1e183872288db141c23651ef83ba255c8f1c5731e2947660878722985f1e0431c84af185d) (ReplayFast.packedGroup 6 0xd9416183908097012c08a892306d735ac525404b80fa045449181a300960dac37c86928f1f0ce42e888130b9d1a4e2fe86350cf611e419c872515c23dfc40985d08cf731d457090c91cce1d621b5c6f90096045449181a306d61a4c0d680c301e208e477f87e31616306c3c784da86d7068c03e8635022a248c1b588a110821eac03e81151246068c1b588a110822dcc44b8c1b1616231463a867b0aae446c53c478f8bb6135417d467b8c6a38bc26b84d907ae0fa41f380e71e2a220453c404b8346045449188f900961be433d45458932151233dc67b24aa225a33dcf0f021a27d44da83e10802304446d88e111c62f9c4428865109a3d6462285b50aaa10bc3668c7508f20ce429d867b1d4d10be4fa89b512e22b844b390a28097068c03e8635022a248c47c804b0df210bc45088411ad629e43c787ab88f20ce4871478f98ea446a217c07d0346045447c892300961be41b5cd6b0c6a29e4286836b15ce31d4217436b80520e8c1b5454592ce1b6a23ccae7219a3372025c22b0df21a4c06181ad08f2225c4508b5d18361fac42086d91ea2301c5ce811701d6012c3d4878d0bc2070466944798d2606b4061822b0b8a151445488ad163a1fac36c84788a8b2eec11585c50d26030c0d6878f18b614e41d18f7f0f8a23843f481170126012c2a287ab186e39bc2cc924d21911f160d680c30456171436c8545076e045c43887e5101a2f9c6d58c3d19a60cd40f246939ad6285208ac8a700fa1a4c36686f9022a28f452585571d76311426b80e7146a0f5c319889d0bfe1f1450b489d8d9a23748c188a7147a155c6228a350c66135c1eb8ebb01ce1f16440918c822b1c1c0ee81bd0d261f142ff81a30df2229c423889b1776045451889bd113911e63c78c5b022e14e42a2411583461a4c3e285fd0d9a1be403e847902292206182804d0a1a36c47c3842d16f20f1c04584b488f317c444d888114f21434217c42f0746130405a8918885f01347c3842f08f230e425a41158d261f142fe85ff0df2229c7a8888113ea045450a4881914e211c2ab8fe90bb6135a3e2c7c510d71c1c0de81dc8f8b23740d186f900fa1c1c0ee830f0a32220460888a71ea2226c5dd8f0f11ba211c2e285b51b56234429c87c5098202f4459886b041e3fa44fa48b3946226f4499488191ba304403e81a30df21c1c0ee88b3061e229c7a8889b17763c3c46e8881108e171428c85b51b56234429c87c5098202d448c822514f224ce2ab83691b312466182804d031e143429180b102611f1646e8dab0db212ec1db800910da03cc3e287ed027d234646e8dab114e3d4444d8bbb0b8a12f459a86d910fd22ce3f39039116515160258545076d22ce44d8bbb114e211c50a89b9113b155c8534115835a229c42387e701e2326c26d87c7022a15642ed804b05fa40fc3d4487f8f1a21b426148438cc22ad411f8b051d0a18aa36cc3e70bbd1a4e37c884303461be44538847113601f45dd887f0db2229c423869290ff226c39d802907463dfc6ba486b91ba3d0c423820f0b6a179417b836513bd210e55e8ab718ea1c9455d46d998ea27a457090c9214d1a4e4f88ae7219a429a1b5c6350b9d068e38381dd1506068c34989230db229fc0d18d6b06d51a4e0d186930e0e077454186d98d160dae1b58a8c8d271c1c0ee81a30d2624cc4218a7f15062a342ff8a1d1ad6249c3d28925119231c453285570d9a28dc4c689490db2446c50046d9835a169c36c839307220cd419b836d162d210e38381dd0d262a3446e8847150627344a4901b1f8a177a349c1a306d731cc5458661150a08fc5828b771bba45420d1ca8718ea2a2c37c886a80fb26dc76e807d1382260449e8a41147228dc51e8a3f148a292c2f98ec10aae352c0d188c519ce2cb20d1c3e707d224f44e081a280fb26dc76e807d15922afc8528d4506d6248c66e436b952627744ac90b3157d06a60d485a28347229c46e8eb91d7501f67f689b71dba01f40d1894d13a2264454a8a91153e2a642f9868b06d6126433786711086234462686929087231447c86db05861c742ae855b15fa3dc44b3471d924623e4462889d0b4d1a4e1d884990be6234444d883b11022d54607840f03b20f6c25e853d1cde1d2c62787ab064e1e347c4804686d726dc0d18edd06d63fb22cec43f243e1c721b5ca910d26248c42188f9118a216c54c836b035643fa1b5ca91153e156c2ae8a99152a17cc345866f132227444a689670db616743388e1506d60e42421ca99152a35a454f471d9eba2462349ca99152a17cc4e8894d103620ec3388693143e077c164866f047a3bcc3c987ab19a60122349ca67045618fc349818f20f91a4e54889d1129a37b450141a39fda26dc76e807d03461c744ae89a115662b4c2ab8c051086289c305887f0d260ec40ef8bd890ff289c5698557180a27844d0895d10fe1a4e4628d2711661a4c34886710d9e272c49ac1a50b4d22ce49188f90c160b242ab89370eb21b6c1b586711c2921fe30582c903be206c41d866f1a9e08f406180491cfa1eaa421cab315a6155c60289a112ba08ac42184990c1221fc46288f91246349c2d381a5113a1a4c3488671139522763ac83890db521fe1d888d1113622044538c5b0982103c79a80bd008e1ea43c681d916a9210e5598ad30aae29bc88d8f2f14151c7638381dd037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x435c5e381b3117e129c4db41b392322032087c10f1495047e54e8a8b149227dc50940ff969603fc0ce81b31f5d0386406890f0f0218b449c85710aea1454490895f124a280458b814901c2047c03784ad185a30ea58bc31f064a39841548c3a924b15d43168781060e16ac4928e8d055a1bd2490c515101a24e42ba85710a96243c316878121e63c44490892514033a346c04925978e24940a485d12152081a492d0d30a4d1456487880d178e24e42ba85710f0218b486b80510a2a22fc49289c39d1a25f2492c90f101a2f1c49c87810c5a435c02885150aea15c445f82d1187624940a4878112fa0ad4192428985120a4418e49b78b7e39b429149399272243a4b9cb4b04d609848d78084923b39841a284ad1239257e82491c5113e35dc6f38dd4927318b42e791790a412496168862d00de25f40fa89e704a122fe4f9904922a22dac45f8d7692432dac00a8011002641248e2889f1baa241c1f086052185243e406890f0f990abe15782a90cad243e490880d203a243a490c80d203a42dc40689250aea174c67991790a3e2482499cf1f141d2496406901d22c2249440b8b4b218e409c49380131b8a0a4c8d84925901a40748b090b7124a174c5a5906d228240bc6ed8127029242a4790490f8a32165c4874927a05e452a490c921124b2dc41c04921824e45047d4895e9233053c80a490f86fa24645688ac717fe243a48cc7251c3a35d2487cd5d15a1238e471814f1696049c04148e38112022c63b48d192c226944f287b4916725644ce89dd0f69227658a914a85670acc191489b95162b1c53b83b1219d226644a849c912f10b4215845f0969108e2118a5c9103197c1b9486b82e61d2a28ac63506021452421c74b08c23e02072c17301c903361b480cc907710ec7c048218b9e1d2c1e08f80901b1bf400f42038526080a324c2931b89068e2fb8b9e822b1114293404b8fd632cc824401f8df2007c54f804b0e0e077460081a2803f1be408a8c75003e42da23cc64915610d8e5a591af120d045600f8115102e1c1c0ee8c01009503368df8758803f1c1c0ee804b003e07f437c80cc83fb09c487586570d52004c0a78323243e3982068c72508f10336025801f022a1c1c0ee90eb101a0d8c0a8882101a2033441d81fd169920ee793843f1eb9203638381dd0096007c875830112720d8c410880d21a23c9c21f8b309043439c008480d82a2033440682eb119a409a406c151016637ec5a540cd819a03e405943638e0e077400f90eb18ea376c223801f1e020d8a00fc6f9003d1fae11f8013048a37723c7c8cd070107f60a88e6105d210fc0598dfb0a5103461f781fd05263f9a00fc1150e0e077400f91b10e0e07740258115003e07a40f68820803f1c1c0ee804b18021fac00f82ed05e60c0c0708323063e09a413783810f1e022c04186c901a241ea00fce61087e1e3c8a581510a52007c6ef47eb8e0e07743f581fd07de0a4c8d3831c8fd71c1c0ee81f3204e007c2ca8ddf119a10fc730478f888e33ca08ac6f9022910862c484208d2b19ec55b45eb83f217422cece6100de052486c44099eba243a08ac1150e0e0774893804a822b1c1c0ee804b180204543168f7f21d617440f88409228239848858381119a1082204c43f078217aa08ac04b0e0e077441f8c010ba645041ad8409037a04545438a1d140244347f04115822a16745698a0b0aae32e22cec6950aae167465c91d08d2b2b8450a8a3101e2083c7f08bdd05f916762ab859d1972283a204c3030811174e21f8cf28b3b155c6b58cb9199e248450989ff0c661ab2204ce611e4e0bbc0fc80d700dd04563c38d330a76351c86684791246229c64d89c3142618cc1818dba80971be40258a9f022a068e3928a9c822b012c54f870703ba3d543a580810b3a3e0203ec5fd0811012e0d1804b14821be438381dd15a601f486e868118ea46fc32a843f1f1d01f65698ab321ba2b4c63a8acd0aae30146b5836912462494493883b108e229c46487a50b6a0bdc17c8d27204a03cc81989e112ba1edc26b89a113960f8c6c987951fee0e2c007404b80fa1c1c0ee804b022a174c37c8abc8cf7210c55d45d38d021a2c7398695156e2ad487385d121d6195432b862b0516053c4a9907b22c223340cc8b50822b1be408a442f9c5e168423483cd9df61a821b5c3351c29063e4418d950f8504560d1870703ba01f4025811506d6063c3928a4b15c218b43c7418f8e0e077403e804b022a1a046a38ae7219a18b48aa8dd71efe439c87585d115f6195c4f983cd12c645840c7889886d71b34347868d0d16351c5258971136a27d419c836b113620ec4238f0f00520e8c16f85b5039e2bf42e986330c6a29e45188c511cf90dae29d833913ea26d44b888c51f8e2bf433a8673229e1e4a08ac68118ea31cc1b58ae1022a46fa1b5cc730d02340408ac7eb0caa195c8bc826904e2257a025c04b10d504367d4827480971be408a892306d601f402581a3022a248c47c88c5101a10041f0867b021a2b9c51883390a7618141078fc70bca453c46d8d4d17321e3c2aa8c510c5a10ba086c725220e043233dc40118ea19ec8818499021a1b6c1648a30901b068c08a892300fa203423c8d6b14f218cc3c748139f6e2b9a406c11500fa1c1c0ee89231ad629e43f5c6330f8b173c3d5c3c71f1d012e37c804a8d27) (q (ReplayFast.packedGroup 6 0x25cc75680df09de1d8c41d80850baa173c0f586468ec70dd46e08b2c857b06944b3411d823a324437c82bd21d21be408e86ff013a1d8a15ec11d0dfe1be404e82bd0ec71d943ae811d0ae6161c72842bd823a0ae637f86f9013a1d743b286ef1922160c2a582b905a2472a15cc2b90e12242444182251202306c58e81b3057a2b444b68a9d14ee2b641f086011b2e304479a8e88857b199c5658a9714e248ec5144209802609ac122831c823b1be42c186ff173642645cd8b510df2160c2b986ff2332145c5cf83a3023a29d454d8ad715722b7456783e10bfa126463189be823b1be42c1857316a22e6c8cc8517173e41e42c4913b0df2160c2b98b511736466428b8b9f20f20f2c1d187430ec21d8c2c485870dfe051c008806f0e960a3414882bd040a2efc104873515962a5c5388ab51c9a17ec08e8af0977f2b3454c8a73218218046c64bb58c2629ba5cfd0e1099e03640e14b9b96a21be49188f6d1736011473b83c3079641e47ae814900de45945cec1ef0ba12e6e37c92310dfe160c2b98b6da1c21c344848b1d233630a487e4b51a462205a598d0e115d64494384820912122c7419790fc965b2bac8928709120624245f38b1d05c243f258bc61314d918263048ac49623148404680891af207fa50dcbc3102d20ee3a5883b1085280616986f093ef2b1c88e922a93cf18343078a1a93870b3c25886f0936f0d744fe497d83560e3a45fc8bf15bd257e3658dca927306b44fe49339d9a225a493c5870b120052492c72715a9248605a84ca91fb004400a803a8d9706e40b784ca884308fc21088fd1dc60544365491d8022005400e490f86ba3542166c263059a0af247fc0cf0999214e530835d10a522fe5078ab715321bd452e489d8b0e1624838489b99fa169a429ca611576284c5249117153920360d680f10ded1f3618092028e8f004c89e46f785f22f7482e46f586ba3b9a36fcab11412295c1888a928d97161c5df410d829e0ddc08645d38cbe0eba086c089021916de26b8a98821b043419245b195262d1c5044515953e2d1c50a450f824a013a272d1c1151912860358dee87df1bec07f437d9b3601ba183c08d0116437c2904247969614848c4804100762f2c21442278aae2db46b54207878e3e0207fc6f901fd047e3c0863b21ad03fe37e805e81cb3c9418e8325052242aa02fc80d00be1f32070c9331425017e40680e10a0e039431c80ff00be15c482640ff901a038428380e50c721e0439184af210e15c47dc80ff0c72091c37b40ff860e049423640e5901a039408f80ff216e1df45da40ff81fe203208fc11f01ca081c1f783471cc231744d1843f1eba487c040914a840f03940708633040e17442e781f103f20f1c2ce42078ba6450208fc0e5101a0384283863f06021c8c41f877d023e205c07fcb7101fd047e072880d01c2141c41f863f06021c8c3be8817101a450421f90c71bbd0396406901d216e03945b8880d01ca03fe48c838081cb039440680e1044e03fc88a90f101ca089c40680e101fe445408f8327040e09bc6d38fe71139047e82f837d023e24cc1b489f710a5089e1038089011a0394070880d044e128462e91110e4a3172250c5070c7e013486b83051f7216dc6e54227a03a2032103c80d01c2081c07f80e5044e205a08fc369023d089e40680e1040e03fc072851520e215c42228b4b0a1e20342b8902e840f0394070880d203a081c11388170a2a41c42b88b4b09ca369c13884a1039913962b88926840f203431f804d21ae0c145f1908523b608a207fc5070efa1d1c1a58f8109523e6a072c0e5101a40740708633040d039627280e10c6603fc04481010b62054405980e5056516c6044808d1b46021410d81eb16ad03fe070880d09ca407431980ff117e15c42d5cb4b18560fc41de808681ff40742ba814f01fd14562ba88e289cb203407084e50c664074103c515040e174228ac5d10943258c25044e58c662034283804d21ae0c1427280891b9616c45a58103026513965f1822903d636cc4a1825681c3203407087cc857330c415c8a6c83672a4c5368abf24762892070c90f101a2f1c0708515101a243c0708bc703650fbe18f831d029205441f78c1c85732e6c55f41b39fde42da0d1c06f059e1bba070c90f101a2f1c3c082b90366038436f85aa81c3203448781a301c22f1c15c81b309ca12b425389190702004400a801316d645048c544e58f021b2c1c084e48d971e04272818d1f9d139614486f281c320344878bc701c2068c44d8725151a29e45648a4b09ca28c22d5c9b70a1616e215cc5710aea42020d9c1b31a3a0e020d9c80d121e1e0415c90f303460a2437781b31bd2257a15cc1a301c2243c40687810b56339415c916107010ae614486ef0d0206cc6f482b88b57068c487880d178e03843c0850b0e46226c392810e85130a2416a42b99baa0ebc67b889e8367022c47186ca8347243c4068bc70f0218ec86b8051034615c42ba908105a206cc180872304aa16ac15c86f48367243c4068bc70f0218ec86b81a30ae215d4840805113862f1c3c081b28347243c0d1880d178e20343c0897d0a2b1aac85b41b385a218ec4be8089011a0ad44f38325063a461412841a3901a243c3c0863b21ae03840d9830122c22d2c58881f303d246bc465891711fe239c48e81a28367203448787810c76) (ReplayFast.packedGroup 6 0x40bc2908523087e050c0a6806f173a2442172c6ff0df203ec5678ac5049629d456e8ab9093217f4031870123a62a6c87083e1148e0ff434091b70cda236c4708ae317ce2214267874b080e02d419382e487fb037c03182248497037c58280df04961bfc38083fd12ee1bfc031841f0236037c37c80fb22921afc6eb8890883f03ec06f86f9047e074658281699d0a452207dc06301be1bfc37c8523160a40bc290843f01f61a9c04e8225225616fc3b491ce81f7037c03180fb205e148c37f8169083e12cc08d84c90966037c0318521087e40bc582852303a21afc3b441d181be2c14031902f1786004400981d08967037c0318521087e3f348a0441f82d2037c03180fb205e148c37f841f023612cc264c33f029a2e7404144b38dfe018c20f811b01be05a407d8b05178612cc35f89f31aa23b8c2e8870d039e2d7c48144b381f6018c290841f0a462f0c06f8b05087e40bc2598769232512ce3b489f2883f018c06f902f160a148c37f9027047e107c0a787eb04d2227c8e2801d0cae1c0408e8af10d021d8a0b4c0df01f62c140318521087e12cc817852304960224742833f029a05a4041826724ad0fce53b8bf51539092e03185bf01be2c1411f824b07e503ee03180df0dfe1be407d86a7013a1324112876521ce173c6eb85d10cae3d1429187691275089681782248ecb03ec26480630b7f474c0ff44c981be018c45e43f380c6037c813823f160a2c1c749437981e23e346aa429b8932493403e8c5f0cde177c14d8c4f07be1efa112c5210992148a07dc7010b7e089407d86ff0b7e08941bc8f53023a1a041f9872b0e12242458e924887e71bfc2df822506f23d4c08e870912122c743408c1115390de62df82250df21e2c1f980630eda33e41bc42258dfe018c08d80df0e86148c8178521044a10fc2f6c75b23f916fe06f8063204e2c1c1f986f90f1616fc08e85ed0d021af47428701238a1c243b1c909163a304482445ed81be018c89545bf81be1bfc2df86bd1d0a227a2dfc0df00c61bfc3b683771bd6227a1f9c6f90dfe018c06f823f02361afc04482250f162dc43b6431b88aa101a112c1ff23a60f2c41685d080c71be406f8063044a087c64891e4844b037c03186ff1922160c2a5831b1ea6089491782032005090615f8392844b29dc1018a9c80c71be42c185730dfe161c1fe854b01be018c53a8d7d15722b3c54d8add047e1afc1f085fd09322cbc20383a3099e131c4b791f10a2e10fc06780d924160212031c5730b061be411290e10dfe037c91883f31ea603ec2a5876515f616fc031851723da25fc0228bae80c7036c8a38063048207dc1e745bf8c021c244808b0b0406413a1f9c6f90b0615cc2c4858701be1bfc11f87eb124e18ac00891c5113e412400e860107c212645788909110623ec870422587e648c42c185730dfe037c18d8f5301f6152c1d1822487e71be42c1857307e6145c26343f381be1bfc2c1858707fa25bc2c49231063623a421f83f3099e033c06c806f1d2e48540e843f38d7e0cbe6a8832f1dc50c6e2c485870b06152c11f91c5113e080c82442258c021c244848883044a24343d289011616240c5f3924104062a4454c8a511472320424c8e9506ba0ca492942038c02057a06fc70101bd04762fd860114e5037e06f8bc30df204748d6416b9532320c507411d81be2f0c894811d01be2f0c37f831b2212410c37f811d01be0c6c0b5926d04062b2c54b8ad5141a2bc448083839836346218dc523029e14843bc831b095a129c22590df06ea416218dc7790a4643942df84ff1cd905ae06f816b0dfe080c565896113ca2a5c5388ad5148618045788339120624244808df117ce2c745858c1b016a16d426584ff141a46f40788f890d1a3e2c1f942038e4e05ae37c811d01be2f0c29086ff15a229dc8848601013a1c2410185cf02d5037e06f86f9235a037c08e86ff0df21d0c3b885230e0229d45678add0bfa2b5c3418ab9093227b44d68a9b07c226fc33286631812238446e8885119223e4203807d1aca0e8c161905721c2133c2d38ecf1df215640828c14862f0b4c0f98256841723cc350416b95a22a7453b8ad90bda3ba206fc70101be47340b540df8dfe1be40b5809d023a148406f82039e7e46240d9cb9d2111037e37f86f902d602742e786f902d63244870811d0a42037c291814f21be05245a586ff0706080c1ad831706361d1c21b844100de06cc169820a8bdb17d43008a6c83671c344848b1d036617b433391b487071acc3a342038df2324408e85210a46053c86f814916961bfc04e8747086e11dc220806f04ca280418e8203217505ae38080df023a148437c816b0f160e0c3b18fa322be0de23b1c6ff023a0e0c08d816b0b9e205a1c1c6ff02d61be406f811d0a42148c5a58149029e437c8b28013086e01bc5b68f3f008a2e720b5c6f9023a148c29086ff02d6046c1c187630b9d20ee2fd8bb48ec7117489a84b780de1d2c14985d087073cfc598416b823a037c29185210dfe2d2c0a78e53212e437c18e8f81086e227c82491c500260e0a06fc70101be1bfc37c809d19220474290808d1af2022429190e103fe1ad40468375029225cc18e83590942270a06fc7010df2037c08e8521011a35e437f8b6c81bf023425b811d0a4235e404485230dfe1be426784c703fe02d40b580af06ea))) (q (q (ReplayFast.packedGroup 6 0x18c1dd808500d2324410d912920f23be403486b500c616242c38c91041205241ac82cf04d7384c265421b848641e403183bb010a39dc28191ed00c6140c03486b50b12161c2c18c910df20dd4104814904d60d647d980e5008a0b3c10d86f1061210646e5424380d2018c6958242825f46e4184812e850f3b14560426792622702121c583099e02d403184c70a0601a437c8c9121d21c34481890b17ce1fa44fb81439e6e199c3724069828615cc031852309f601a405784ca80d301a40a185730a4210fc0318f471786148c8178b0509f6483c0c485ed0b79050e0318143078a090c03482870835090e37c806302860f2414386ff04860f141dd8069160a46cc211868107e23a1404184b304ce07b490643f18286090c1f88063079201a41e291b3160a41c2211c14304860a1c1f8806900c60eec1e291b3160a0f2483880831d2e12ca1f8c06900c60eec582808924490a1e121806302860f1403485830b0e16241f880d500221afc79e8dfb0166147c0a38e1700dd028607c80a08487050c031824300d20a1c1e2841ba352148a1fec60f1455090e0a18063079201a42c382870b12004411f83fd0df2160c20d86ff15d6423c3848901161622fc121866d10a5106e0318f3d050d0ff60348587050e1624008823f0b06152c00b814300c61be479e86ff08360f2457583a30e16240c5f3874b008a0c9c1fe8423083a24841704423921a1e9448588c9148a28f480f89fa87fb2bac18583fd08372ae45238a5f153628441ae911687fb1d2c193820104a6329420d91f8850f01a458286f900c6050c1e483f10dfe0eec03483fd08463a14041908f093e1c04143449f80d2018c0a1842307fa3a141f886ff0df21c0424f4287878a12cc13b817707922bac3848903121224045f38b1d1616306c1198e970d02178401b82868967492c291449f82360f2457583a30a0624cc026908f0e22240c467909b0b96456c395872088470ff4031814307920eec907806887fb018c0a183f1078a0eec03487430a4617b41fe441b8e12240c4808be716160b7c121904f03be320c4fc43fd87e2148c0a18063078a44d40378b0702a50fc6034814300c60f241dd92310b12161c912889c86f3177c56842b7960a3a140084287988e2b7c4b689f115762b1c5308a9d142629241bc866f093d0536185824e8287050c03480630df22c1481785210a4610fc0a68c271ade1f0479684cf00de02d415b831103fe020c37f81ed04ce17540e6820523660a1c34086df01f6317c7a943118df2053c2599148856f022411f8152829b0d0c0a1c14d2462160c03480630dfe0adc6138d6f0f82133c8f88447087e2f2c1fe806f207a16242c3806900c61be40a18f23010a098c73142b7829a48c42c485870df20c446be89f31dc60adc76c431180d21afc0a684cf23e210fc22385890b0e488c069924481bf037c4768fe31e6d05362c485870b06152c03486f9047e1fac6be89270022412400e86ff00d208fc44f8af11202306c03184c70a06326c6bb40fb9572297c54d8311142101a603480631e8e286a034c0630df2053456b8add00d20f247a440698df2053407d806914be1be40318af314222ae479684cf15360b9605a8310829b018c0a683c900d20f148d98816829b03ec0a682e50dfe046c2e742e5902e018c0348af301f61be479684cf016a1bfc4138aeb05c901a603186f907e20f24892806900c60fc41e4881680d3018c1f883c901f644e40a686f90a46132c2908b1119fe13ac20e841b1af24604045806902a6005c37f8aeb0e1224041858229161645141218be31102108a1f8c14d0687018c123c8b71d5103ee37c80fb18023db40a6862701f6018c1e487631696148429184cf029e091c03683430ede0fc44974247829e1b0c21b8c8b235e0d8c04288e7003a091c34186370eee37523b7c375193d189e31388168ed325cc8154627980203ee0a6806301f60f2431343f1811a018c1e483f10b9e07bc13290ae8ecb07d480847639d16018a313c523169605244a744c99cf2292207dc14d102e018c5a580fb1f1d112e68f86830db105365a884c9029a1be456b876515b90536264862716a21be403183c90b0e133c8f887630032112c0a68f6c8ec7018c2c387628c4f1be42648add15ae2d4431387658eca43da313c6f9099235f455c8add00c62d441e48ecb099e140c05a8ef914220acc19386f90b062a6c2a581ad04721f9c42d88c5202d13265a886270b061d940318ecb0a060f2426780b5099112ce3159049096635da264c70d09921c3448587e91e6e198455b8a990916283a3b2c0630792209a313d2310c4e44a23b1c3c9099e3b2c2818ef90a4e253c07d806908962bd42ea801b0c6e07ea313cb5100c60f242678ecb0a063be429387632462189a3b1c5890b0e018c493801101f6112a313c0630792133c76585031df20dd42dfc627063d132648587e90dc912ce3868455835a242c3f48238883f398410442e58e22242c3f48f4b0dca23b4172876e87fb0e7c6fb42e58cbe2adc1888a0e8497115422785a08487090c2d8414d9b221d2a0a1c643009e10a207dc06b078a253a06fca3d1472122c4fd40638df203ec0318c9115c6107c70840638dfe018c20f811b01f6037c37c824b02861be407d814d1786423a0a6c6f901f6107c37f80630236037c12582e50287) (ReplayFast.packedGroup 6 0x27a44d48965156e2a6456a8a45159a30143868903121224044858b99163a2c2c60d88c909ae13641f482990bb616d4079825b852a277c57e825b04d50a662c18a9907ce0fa40318965135227a454382970a962cfc14a86510bc10a561f48b99180a16d407989df15fa07140ea826b9cde1e4c0ddcffd0b41054e2c181bb02a6099654b82498e6a29420a9c6ff0376054c2fd81ff84822b2a0a9c1bb0dfe018c0ff854b0e12240c484890112162e6458e8c1b11922eec26b8f5124122c2c0a98acb0e36296a0a9c54b183613640a982418e6a29620ffce03149d06ee37f81bb0bf6264c0ff41bb8b061bfc2a58709121224044858b1d1836232490481bb127a2fb45208a390db24014775421b87d23faa0ddc0630a96160c384890b1192482448687a51202306c4818b990dfe0a5c0dd8a85156a2a5c5658f0f09ae13641f4821b156a26944b084e315b2087e2d08fc72391086e2c18a97134a25840318a85061e0a5c3a785190e762f9c415880300f63f1c0c185391bf106ee2c181bb0cc248c454e41bb8dfe06ec38489031732240460d854b09b2135c5dd890b119248244848b1d02a619840ffd23115a106ee031854b0e12242c46492091202306c4848b1d0b06252453d81bb1505050e57581f322a6336c384890b119248244808c1b12122c744818be71732050c5428961134a2ad454b8ac11596296c4288f0f065211446f841438cbe050a0f9c70912162324904890118362c2c4848b1d12062e6414b81f3150e26a44b28ab715322b545228ac3159a3c3c7118b6f0cd6313c2da87be83e7336c187870912162324904890317321d3c0f98a8512c22ad4560866d1e1e19c47118bfc83e71c2448588c92412240460d8909163a197c4ac8a93157e06ee26b81a389b2054e2a08b1882871cd452b40fb8e6a297206fca7b150e29947e58a8280d32acc5358c451521018e031806901be15cc3bc8e3081bf03ec582814301be01a43538225192227cc8c980fb01be22f4034414380c6050c03480df0a4603ec81786a7047e02248988f1d09960c240a38152828703ec11f808903fe037e2c485870b06152c37c806300d2086c07d86a71922037c0a18d7d124e3b5c5f9862b13e6004c47e8df7034635dc06d85030d9604b20d1c01311fa3b5c66081ad0e1a242c48688c90f4a169c24684291f721d041208e12828703ec06f86f900c601a410d8f1d0d4e1d740d180dd1ade132c20a86ec81bf037c0f98069192216242c3923e81bf01a464881f306a6018c0a183bb0b12160c07d86f9043e037c55c8a5f1536018c03483bb04921be450886a71c260b9426540df8b12018c03480fb02860eec12481bb192207cc2c180df00c601a407d8f1d2489092679e8152843f3c74167925b00de02143d881bb049107ce031814307760f241d185890b0e160c2a586f900d2086c07d86a70c96324428c821f047e1fac15b8db908423b5c31589f32092227c42a80311126323443c83391202242c6f88e791836232433b86791e663b440ec8c4f11121e341f387ce8287050c37c85890b0e07cc1978d7c83e701a403180fb1e3a07cc92240df86a61c34481890b17ce1fa406f80b502ea147c9144249828e3bba0f9c0fb0286162403484cf23e2034c2238153a4b602120a1c5890b0e152c37c806300d2086c07d821f047e1fac15b89270c5623f4020870d085210ac485848d0a06232462c8d76825f17d412882050bc22e1c64640fb825e050c37c806300d2086c2908523184e03ec13291390996107437f91391af2022c03183c5079201a437c8153061a0bbc4c3893e82a735e4046808b02a6051c89081e90491054e037815303e60b4c00b8d6084cb1be409780630286148407d8d7900d212948ff83c5043646248448e6103da280440540fb825e018c61381430a461be4034821b1922133c79680b504ca1ad4359831101f5099609784cf016a018c7968c270df201a410d8c9104ca03ee2e780fa84cb018c37c80690436173c0a1812f00c635bc3e08c270a421be4034821b04d61294183843708fe021c214806f1cc207b4132804f05a60a52135c523029e133c05a80631e5a309c37c826b06ea3b5c14c426b8a46053c26780b500c63cb43e08c270a4201a437c86ff05321da41358e61009e12ac3748428853335dc1d791490c56412444f8455191909ae4b9876905a232bc1b78e60841301344a5412f825e4734034412f80c608241dd83c9028601a4648812f23fe1ad435985291696053c3a3412f8286018c10483c907461be40348c91043614842918d7908fe1bfc0a78149094a1c04058812f1df209ac1ad82991572291c5718a9b101a284214cc70d12022c2c2d891ab0cce0a62135d089231209940348063063a0a44135412f8a0604bc21680b5009a433c8748eb30e16240c4678be7216227da097c1b90a0604ba104c3430287018c03481430b0e162400882090d6a39dc1e290791eba47b40a3830980de0b3c7094243809a094210dc623013908260a187c10485050e2c4858700d23244031814307921b840a182090b0e162403183c50776021420f91390df241e4613893f04920bbc0f4830c828701a40318d2b0412133c0318af30b061be40348c91043503ee36f80fb0e1a242c3f48142843702d4874870d12161fa47c942098b12161c0348c9100c6090c1e486e10486)) (q (ReplayFast.packedGroup 6 0x295c7118eda84970e7c29040698df216242c380690026249c008862b0b064124031854b1afa1bfc1a189f3240200260319151113e004c008804111262154018803b0e1a330c48189091202242c5cc8b1d1836232401484d9188a135c7688ce70b423f1c1d18c37049647141f4848d085217c404e801d059e00241db82131cb90d0e03485870b121bfc44f8d7d0b0e1624009892700220d0c648801c8687249c2c485870022004c2fd8af112122c7444988550b0641242a589011836136407984d707d20f9c07a8b011632241c58580311a8635443a1874b1f021d8468442cf87d22bc44848b1d12062e642fd834280d31be4034421f95e2240460d84d707ce242458e85fb16de136419783f080d3018c2c186ff059e152c034823f03ba087c135ccbd1b3e1b3414b826b1ea6080c01c83e907ce1c34481890112162e6458588c9177648246a1426b94aa26144e28a5914c249943868903121609ac5cc88c907d20f840148fc70b421e6c1258898843f0a5c7a982bd043e17ec665421f8e12240c480890b04d62e6458588c90072367c1f483e7177648246a18bbb14aa2974530926519ce087a15ec2bd14f50b3e6488069047e160c03186ff03ba0b3c2f88aeb22de17445778419839e0c463a5832717590b3e16786ff062214643a780630a96160c14b80690c9608fc0ee873b0e12240460d890b119248241868b0b0832259454c8acd06ba0fa46b34419807214643a780630a96160c14b80690c9608fc0ee873b0e12240460d890b11924824186890d0f4a2c2c4848b1d1a6e240c5f386bf08322a544a68a9119ce0d7417b82f9209e177403e841b0a7e28e220dca67129a0ca416f82e11d2a3d340528c670c6e2a4a20cc0390a321d3c031854b0b060a5c034864b047e077439d87091202306c48588c924120c34585890317322eec190871b0e12242c464854b19ce240460d84d912062e645dd890d0f4a2c2c5f386bf052e0d7417b80f301ea105429f8a40882b00e419490251e36003c6368ea2864300e438d8ab2862314643a780630a96160c14b80690c9608fc0ee873b0e12240460d890b11924824186890d0f4a242458e85b709ae2a541ae8f04861b261452c8a5109ae13641f48eb4859f01a411f858300c61bfc0ee82970a9629ec54182bd95da293c12dc9cd12920d7438889011616306c17b82f9042a03cc07a8fd8840709ac386415397322eec330830d15a101a637c82032252054c64891ad02a632442c182ab00c6054c648806908021bfc04e86cd0a96096c15e870d1b5a0a5c481890112162e6460d88c91776135c26c8f5124120b3c3938ab51582138c67386770cf20c82167c29715b22b4455d8ac719ce19a41f480f50b9a2bf215ec5890b0e366c2f5841f0b39096e38680630a96054c3668c91057201a42008297120624044858b991836232426b84d91ea248240de825b0a7600a42d085a30496119424e817b1611096e37f81531922018c2a582b912062e645dd89011836135c7a8890b119248240de84d916160a5c56c8a4915a230141f483e701e603d459f825a85732a143938a8a85572a5c3938a9c840732440a9406982a632448d6870d02a60aac0318c910a96160c37f8203013a240c4808c1b00d2160c2a586ad23b90aae0a98c9121d20ae40a94203951229ec541820314c909ae4808c1b09ae367a0a9c6f9059e160c37f815300c6152c188826b152a25344e8899114f62a4454b8a99131e2bc42fd8909121634dc58e88c919d201f48308a67152a2bc44848b1d0bf63f240fb86371b521d2a03ecce70932395403e83df057909ae18885830dfe054c14b854b04d617c41558acd023a180c51581f7159a25944f4870d1202306c26c84d7193603d40798a0f13be0bfc02681bf04a50aae2f885fb0c2618545378a2703ee1c344808c1b24a20bfc02682aa84d7054c18885c50dfe0b6c03182970a9609ac5428709134a279455a8415159509ae18885c50dfe054c16d8063052e152c1358a8713d226a455b8acd0e121056484890112162c7460d88c916de136426b8c4519ce0f9c1f8c709121623244808c1b193603d40798afd0fa621bc06390f504960eda135c5830dfe09ac2a587091202306c48588c92412240c5cc8bbb12122c741888153052e0fc438489011836135c26c890317322eec4848b1d061a1004384890b1192240460d89091a6e0b6c559925119ce105424986871f421b6c51382bf03ee18dc17f89ee882b1c244808c1b09b203cc07a8c9b1ea2135c57e87c30fa621dc06383ed186e43d21f8c4d709b201a407a830d06df339c5378e5507ba41aa135c6ff00c6152c541868306b20fa41f38af1139a25244848901163a306c13543599dd6240457843118b063da4031854b0dfe2bac384890b119248244808c1b12122c744818b99213e2eec26b84d91ea20c4456a8ab515962b046738b6f0687388c197c3e71ba50c460a983111586199c56f8c0101f50c4637f8aeb00c61c244808c1b0a96427c26c84d712062e645dd890b119248244848b1d0cbe2afc186cb6f07ce255a184ca5916de255a15ec2bd0b4d0c1e39a914285cb1cd452a415382a60b3e56b8add0cc248c457142b787ce0fa47cf82150b6a21b44ef84c31d390a663418d4b07ce0fa44f68969114a236c135c95709b1054e2c186ff00c60a5c2a58153150e) (ReplayFast.packedGroup 6 0x134c37f81f303ba050c14c8069023607fc578890312022f9c58580470e6a09740e7885103ee0dca12ec08d00d248d42eb404780c6134c37f804703ba2bc44808c1b1ea2240c5cc8bbb12122c7469b85fb0b8a0a5c4e2825d14b610043418b6f0db2127c18484d88533134c03181dd00d2046c5598a55156e2bc4481890912022f9c58e8b0b053245bc2e88e5914790a6655984d300c6077455b85fb14aa27644aa8ab5064233a20a1c0470dfe134c03181f303ba0a5c3a7851915d61c24481890117322c2c60d8bbb1ea20c1c0a189e9159a29746c382cf0436135a0a1c06309a61bfc0f981dd15d61c2448687a5121234dc0a18f5f138a0d7480341438a320a5c03184d30dfe011c0f980690236077457581430e9e0c1c39d864b05320954384890118363d444818b9917762c2c18685590aaa01ec16788028253018c32a8bcb06aa111c21f83ff001610842128513024204a417742cf8aaa0d746a18005059d0f4e1d587ce861b14643a7829700c6134c37f804703ba192c384890118363d444818b9917762c2c39d830c84ab1c244808c1b1ea224343d28b0b121234dc4818b9913c2296455f8e2306ba320c6c382f91416081407a80f3059e135c1a1849307ba11cc7d086db14de289c15f804d05fe09521a1cbbb06862bf2183c7091202306c7a8890317322eec5858909163a2acc4ec8a550642135c6588b6f07a50a66384890317322eec48687a5121623244808c1b16162f9c10f8299082a0c1c04a89c118ae2712183c5550ab21c244808c1b1ea2240c5cc8bbb00f62bf4401841d060e28fa20ec70912022c2c4818be71d1e31541428ea3042a361a20acf5109a64824186c4d70e360c3214cc7091202240c5cc8bbb121a1e945858909163a276452a8a3d06420d742ef86d12139087e4f08ab314b229041ae8d870b6a0ca47478b49059e105426b414383e6454c37f806309a6011c0f981dd15d61c244808c1b1ea2242458e888312062e6414b851917e22dbc14c89e5156a296c5608e23118e050c10f855908372bf44818b9917760c1e1ae841a843f0b6c4f2890118363d444818b991776242c464829719ce087a0a1c4d315d61c244848b1d1202306c5b78f5112062e645dd8297083a050a14cc30703e7011c37f8069047e07cc55c8acf15ba2b5c73f82990bfa17fc53a835914590a6616c8acf047e2b5c26982970532156422a8a2d0966236c89944b3948e28b44d6896917322f9c78782c90d0644cc6b988dd1c2a397a22acad704560d640ab8a7485330b64523823f15ae1a0c4f689ad12d20a5c6a58d4d053230141f48a7517ce0d64516845515fa44cc6b988e11c2a39bc72344558b6a2c8489942d9868e1da20f9c6ff03e60b641b7c36f023a17ec301835914550dbe56686130c2a29bc1ac8a2685b307cc1ba806905b20ad47568681008e08fc18786ff052e14643848903121224044868b991a6e2c7460d8bbb1ea20dbc22a86d9096627a455b8a450ab215542f08c111e1e1ee42ef8a730fe213541ac813f0f5e276c51544b38e12242469b8f5f163a1b644808c1b1ea2240c5cc8bbb0b8a0a5c6088b6f037a127e2ac879b15fa21c426188d30b3249347374455852e27845658ab3159a29042ac85551e1e107c5378359144e3e843328e14883f198c2a2436f8dfe011c384890118363d444818b991776242c4648b0b12122c740f9837500d20b6415a8ead0d0208fc14b84d909ae48241b785b51b563dda1b7c70912022c2c5598acd148216d4384890b1192339c565890317322eec4848d3717ce0a5c1b78359144e35cc70a8fa085b30dd40468b4b0ed20d2c1a489732112383c2ea8085038e3c940f582d883e7011c37f8aeb03e510764f28ab515aa2b045218559110e2bf20f9c7091202306c7a8890317322eec48687a512122c745f3823f061e1cec14b806900c61d3c28c8b4b0ed20c9c7c0834706960d24291844d1c1e04dc6018085037e07cc20e8b6f037a156457e8863083e2b0c52284519e1e3fc220fc29719d213544ef87af115510765658ab3157e29042ac85550cd63c3c3da41f389a607ca023c6ff00d2107c08d80470d6a068e3b88d810839011e031841f0dfe01a408d8a7f034615545448aed008e11440318a4f22de174451b81cf16c111460318a8715122bb45278a83131a27344a48a850d06108e388890912022c7458586d91a85011e0318a890dfe2bb420f8a4f00d2046c53f81a30aaa273414b898d0ab21f0c3d68a831292134c0468a810e12427c48489010d7e220c585918706ba24146418d430666011c1ca8c8507fe2994026865508432f2c837441f80c61bfc5418a8900d208fc1ba841d15da427c031823f150a0dd420e8a870d061c244e7890914ca2c742f080631ef60d6631b87c48347068c37f806315062a24269829719220af20d1c6ff00c62a0c544806906ea10745768a87047e2a14341835906ea107454389cd12922a24384890912022c7460d81a284370f9c10d441d8d6a1dc43b6441b920624345cc87a51c460d0e7fd8342859f15542ac870d120624044868b99109e2c2c60d87a517763d447fd829f0f722bf43df87f1027a0b3c17b827919060e7c627427986560e3413c8312873f1ee43eb870d12062f9c5cc805b0a72330c75e80c7038231521a1c29f12ce1e4c195838c859f1c344818b9914ba)))) (q (q (ReplayFast.packedGroup 6 0x1c344808c1b049207cc4818b99177624343d2890b11922c2c4848b1d17ce3c3c1358651052a085417a90251d450a565cc8bbb0bc6135414a425b99222b3206fc06319222a1a03ec6ff00c601f45428961134a279455a8a9715961c342fd8903120224345cc8b0b18361e940f9824901be296c1ae842319060bdc6a18dcf1ff60ab4002839e84930fa415c40df861e1c344808b0b15962ad439d874f0a32037c120c21706ca0bda06fc901183607cc4f289a51d5501f637f806300fa092406f829704ca0b9412081118e12242469b86831ebe240460d8b1d16de1b6458c89cf12062e645dd8217167e0adc26c40df8d9a25244e6898d14fe2a0c5278aed0d06108c03c855504b501f636686ff00c6011c03480df129a27444c88a7b1522263c54a85fb15e224244858777163a1fa450f8ce91632081410b866506e6118c03e8a39068e418c0fb822305da02d417f8a03035a04440768afd1cde330a03ec6cd131e2a542fd8a9100c629ec57889090cca2c746d58777143e240c5f3899113a225340238069186a197c751807d15250dce8b0904880fb018c53d8af1121a1e9448588c912022c2c4848d37132227444a6817706ce319482482f9057e03b40c28a0300fa299c31b8243169607ac22040df9802037a15bc65f093d037e37f806906e6011c06f85fb0c2618545378a2706f6458444f40df8dfe01a43868909163a2404585837301be06f460d834312062e642e28d37008e0adc231864d079a1c344818b99121a1e944848d3708c6240460d8ffb1ebe2eec0f9866312ce3fda1e6cf5f177607cc1d6853d1e1e12fc52080bb0db22c0458c43ad9ebe2eec0f9836515fa198c71a437b8c6e16aa15bcbbb22c2004c0088015113e3b8c44989cf0d0633a436c8b1916de085c15b40df8d9a018c5418aed2266037c1ac8a1c86e7018c36686ff15d63684031870d1202306c1a183fb1616242458e8d3712062e64023806906e6118c1bd83ad1ebe197c55f8a3f139e33a436c8b1906ca0ade59f82b6875b1a0c5f8437b8e1a24343d289011616242458e829f0cbe112c55f4373a2c2174a1a1c039006a136c4c842d98f7e1e3407987c6859b3a7c87a42b98aaa135a156c35d1b9e33ac1a14265807200d4658899084970eb446942458cc61ed2119c377048a24720ffc3b10c1a2e0487a81cf016a088a0a9c3b121e9050e0a18add07fa2b0a0a1c9a71ee628b2097c12f15ba2b0c3068a72825f09943048a74808f1be409780471af504be0978153008e1c046cf412f8e0201a40a981430466011c35f80630dfe046c0ff8aeb14f62a4454c8a5115262a54384890906ba240458582f705720b6412582051dda287c44182cd055a0dec1aa8a670932303c1d8840f1702177402181cf025d0d561aa8bcb084232fc21242cd8d7e1954166843f1ab10b66817808485730224046913e8497023412583fe82871bfc0a142978bf60902143c35d14a908ce380823284cb181c58b423382a6011c1324153808e08fc0a987010555054e3808152840734f42e7415380d20b640a980470dfe050c10181bd0e1a242c46489011616242458e8d3712062f9c11f8297129a27444c88a9714722a644c785fb0bbe3f2461a865f15260d64533849900fa198c1ef924d1f223adc20f42038dfe011c3808a9482a7018c023870114f5011e034806309a6011c37f815303ba08fc7b6809d050e43a20a9c6ff00c6011c034851902a6046c1198cbd1ea6080c140cf970e1a1ab4481420389a60a5c4f8896d13622aec530835d0e1a240c480890d1732213c5858c1b0f4a320c6c382f903e63fec10a80f313be080c2aa87bf0f720e7c3f88c4f015302a413c426b9962177417d42338dfe054c2698063008e0a5c3a78519050208cc36691290c9609ac7a982b906430c842fa8d7e86433e5c6bf870912062e6401483b3076214ec25f890118363d442ac85551776242c4648b0b12122c743958679138a432c3cd80bb111a068e0d18412857327c44b689b11576298456385550ab217d41e6842284670a0437f8153008e0a5c6238aeb0e12240460d8f510466242458e8adf13e22aec5308ac703e62dbc20d428182a6018c0238cbc82a71bfc0238069047e0ae40a9809d05020a1e04690f90a410a0611f8281166e17d4143430d8e4e2b02140c23f0d9a0a5c031870912062424480890b17322c7460d88c9166e47a45b7830d13ca2ad493584e315b22b041d883b31f8e19e43cd88d1112a06ac140430d847e2cdc39387091202306c4848b1d16de47a44818b9917761b3414b89f115762b1c0f9879b15fa1efc44a83090cd639ba184c70912062b1c33489f117322eec48588c911a60ec424e85a903561eca0a9c0470dfe08fc0a983f90bf60bbe1778ad482a7011c37f823f05721c2448183f91202306c7a88b991776242458e8d3700d20dd440b85c5052e1e2c3b686810db21a540a989e515aa2dbc60885e10bbe127c10d41538e12242458e83f90db2240460d8c1116de177c0a982ef8e4e2b7a0a9c7091202306c7a8890317322eec4848b1d1a6e3d7c24f815309b10ae6023823f0533018c15c425d8ba207d403741f38ab24022023c0690dfe050c02341a38ab2135407985e307a62c020a1c6b5013a068a023c6ff00d207cc08d814303fe011c8a941ff8112023435f8dd7242a412c448404780c6) (q (ReplayFast.packedGroup 6 0x4420dfcacd04aa087a0d1cbbb086a19c472541578e12240460d81f31616242458e89c514b2092436c81a31a3d04a6031870912122c7435b8681129227344c68a4f1506177c1f4842280531c244808b0b02ae2aca004c5190e9e018c002807d00d21bfc64886550236111c1ff8047001205dc5d981bf0052473c575870912022c2c21882651206242460d890d0f4a04440ab8883103a1cec3258129038e0d7414f41c78e12240460d824912062e645dd8b0b03460bdc21182170bba0b3c26b412999221bfc5758655088e0ffc08d806314ba295c4638a4d02520d548ad87f883470d741b28eaa82af0a1c122830682232e645dd89e115662964566835d157e2e647fd884f1c46012c1d588011fee0f8c4b3404b85f203cc3cb80fb0fe204f413c4029886225244e68a7f1506293c576835d0e22240c4808b0b05ee0ccc17c821701e60af44ef8555122620041d185cf15020d541d38a648013243c6a891510022004c315889f003a215401888930e1a17ec4818901121a2e645858c1b0f4a3fec6418d8705f209240f9821701e6108c1cf82ac800b01f402381d100fa011c0028b050095001603e8069038e1d9c002844516361972002c1c706ee0d6c03181a3008e01f437f8b7713e6004400a80130c56227c900800910aa00c444980290e1a155411989091202330c2fd8b1d1616055c347800480530ddc4f9806316ee1c344818b9900520e8c1ad890d0f4a3fec4808b0b198600440098015112600c442a86cd013a361408885cf1b71071e03e8b05034601a45a5807d11c6018c02386ff22a227cc00a80130c56227c42a80312402224c004912b0d021a9c00e90710b8a17ec5788909163a36ac36c8903173212fc46981c7017646f443f41c78bf62bc44848b1d0db234dc22b8901161615542ac854502ae0d9424f41a380d201f43a190270ebe403a09fc5fb0bc104360e3822881f71edc627879505b203cc7c6407d80fa46b403e912900fa0aac03e80fb0dfe0bbc04e8299027e1d3c38689031202242c5cc8c1b11920d0c08681bd0a7600a40f98cc307462f043938acb0492068c3018a291b0a290c0fb85d68347330c05a870d12062e645dd89011616242458e8d89148609042e28afd0f861e6c43788f30d421b646d5879501e646f417d83b7041e113451481f7138d04360348ad915a204340d186030c0228bc2d58a76848b085c17b40058e1a240c5cc890d0f4a3fec4808c1b03e609245dd8b0b17ce2bf43e98d1f168e001400380c7204a3ac20d1c70d1202306c55d81f3049227c41a1890317322eec4848b1d00d21a6457e85cf0746234c73782772111043602389f3021a053c1bb83250392174209fcb370a321c344808c1b068604fc0d185f50619068e386890317322eec48687a5121623244808c1b1616242458e8b6f08f214ec0148cc30e4e27945608d891c4619e41d88e2b034608be7fd811083471c344818b990a7619e471189e51986240460d81f31616242458e890b06ca3b7c46888690176068a09fc70d1202306c1a1890317322eec4848b1d166e01a44f88abb15b22b1c12481f30bea1a6457e87bf027e223c56385f515b227c41848e6f0a46148413b81d782920cf209fc04700d245844f941119732388c33c87990fae0be45a380f3018d03ee03e86ff022203ec89441118d9a17ec1fc40fb80fa3ed4031807d0e1224343d2890b1192240460d8b0b12122c744818b990dfe1b343c580fb1b920fe41328bbb0222279455a84e315b249ac1248fc7074604fc1ad8ffb0676055c34788d10752347a0abc6d91a3d04fe56c804700d22d2c3b686c504da17540e781f10682290a088c1110cf503ee366881681bf0a2c13a407d80fa037c6488adc81bf01a402386ff00fa018c0ee86cd22d6118c54d8acf15ae2ae44f689ad12d2037c3f28845114a236c47b81f3226628b407d8a47068e055c1a3868319d21a646d586d903ae277c0ac80a32142420c6f9842681f72b5c56789bf14ea44cc5168ab900c62a240f98069008e1b348b5846313da26b44b480fb1142210461a813f03af199434c824481f7118c366806901f604fe1bd8aea81f73c3c0f98683075a03ea06fc06303ba037c09f415795d607dc11182ed016a0bfc2458a10827f300452340fba1060bdc0028007042e199475840df8d9a018c0ee8acf00d2037c2ff85fd15d603ec51640df9732118c56786831536018c5448ab913da26b44b480df115222b458e884d0cca33a434c8dab0b6a277c1608afc81bf2a6c0318a8917322ae42318acf03ba26b40348f4901be28b40ab80fb86f629d206fc20f22662c84787868316320bdc46e88f9075901f603e80df19222b5206fc07d01be324454c40df80fa037c64880fa81bf011c37f807d04b6037c0de870d1202306c1a1813f19220dbc575413f8e1a242458e86990e1a240460d824903e6240c5cc8bbb121a2c2c4848b1d00c6075c2f086d919a232445cc830f0a3227a45158afd167e2c043f782f901460d6c09f8a45068e3ab45e88df3045d04fe787813f0f5d075e64889e9052a29141a389e9052a29143868901183609240f9890317322eec48588c91616242458e890d04d6194432780f1141e075c10785dd167e28ac40082ff07560bb40fb8ac283af03cc07887bf0fa22eec2f183e707c213544ef8ce70f96031c0eb83f0852b) (ReplayFast.packedGroup 6 0x2ab2047c9031202242c5cc8c1b119212f408585a10746023a09ac0dd0606141476a8134848b1bec37e8ce4847f083c5ac42338b2e2a7c70c8cce80c70c04087401f8b2e23d42cb84d3003e140403184c6843f298c52584d306520d740e8420d8b2e134c5578e190a5e32e20ebc219102220543c8807b0aaa0f8c26b41d18a2a2854423885b1ad9071e2628e911df106fe3bf8e3083473fe41704169878e12da0abc1f3153d046e0be8f0881cb001489b40c1951a31a45644069a1722b82031c3c51f1d012e3858047971e3372017c3271db1001637c8047160a00bc00287430095001601780050ee6012e5718e11005e011c11f8168805f011c5828047009600bc03180050ae61bfc034811b242e1a9c3b680a9067e4682054c9970ddd018e0028573008e1bfc03180a900d2046c01787010b2e1d3c28c8adf13e226c45688a61153a471c386902f1212240410683ff163a2c2c60d8ac7190632046ec85f5142603d410b8b6f1bc215ac8ee4069815200142b988bd00d100be02387010152030400286ff00c6146401740c18d9a02a4034404b808e2c14025409d802a31f2025c0050ee61de402380690dfe332c03180050ef21dcc03485190e0200be2cb874f00961cac386890118362c2c4848b1d0b2e1d3c4a08985138a294452c85fb16de00bc17b82f92106085c07a83e70ad6135a017ca59240a1c344848b1d0bf629444808c1b138a26145b7881d0b2e1d3c1b383650f7e15ac3d484d9188a135c8ef91631936012417a83d70a1219b46bf8cbb14323e1c1d1802e80972b4454e8a8b13e225b44d88a610bf62bc41ae8903121224044868b99109e2c745858c1b0f4a3fec6ec82f9042e085407a80f313be135c2b58ceb0db2012c22b845911a501a6031823f0dfe1fac74289f322a20054008889f11262154018801d0bf61c043859049121224044868b1d1616306c3d28b6f0cda19cc017873f0ffe01f41b3806915fa1a044378c11043d01f6841838d0da21b62034c0050ae644aa023c0050ae601f4023809d00d22b74359876d21f601f404e806915ba011c3598005094e06fc0ab874321d101a603e806915ad011e03e8047229202740d19166813b01f456b80050ef21dcc8b6407d81ca1cec894870103a201f402381a3045e1bfc072809d15aa19d45658ad50bf6018c5428a970e1a24343d289011616242458e890317ce2e6423189a30ce61cf439f81c719861ffc1b380c111a1071e7fd82f7042e075a0dfc0050ae606fa04ec005013a071a03ec70100f908be00a80110026241a03ec0e51bfa039403e86ff03a22b2c0318a85152e00143bc8ad515e224343d289011616242458e890317ce17ec231873b102e19d4339873d0e7e330c3ff80c103ad087e36c83b6818302d40608c3502ba283452182d703bb0bfc46b41d793ca26944b08c4f11a203d47cf41d18e4e039203ec0050ef2011c2b985970a321bfc8b0904900220054009889f003a224c42a8031120e1c342fd8683121224045c58b1d1616306c03e40e58e0203920abd1fb051e1bca072c0a92252011c0ab80a90dfe0014072809d034627cc0e3c4a70d661bb20dfc52103ae148a0d1c0050ae64582072c6ff01c9055e00287790ee61bfc38080e595be2b6456886830bf61c244848b1d1202306c5858a9d171626c44b689f1000a165c28c807d8bc20f9c1f4869904361f2468f4069815243da023c0691bfa011c002857306ea1db435a8069124a00142b983750eda0ad4192831d02da1ad439d8661102e47ec03e90a903e20d8a034c069225202a65e1800480d3011c002857306ea1bfc3b687010d6a1d0c8778ae30dfe1ad48848817000a15cc5a58d29010a46bc1de8764808f00143b991290eb601a400285731696011c8fd80050ae62f3c03e91ae808f0dd400285730ee62d2c046804700fa46bc042897303e2039203ec2930edd01a600287790ee6205a023c375000a15cc044808d16ae02148d7876f04c23d3a004cc8d120624045cc8be7183635c47878e23049207cc3da40058df21c04002806300121bfc0ee402997322f9c5c484bc801301f45828029001200146cf86ff00c63d4c034811b0a3232f41408abb01522982014c0630012001403e864b008e1d3c28c86ff005104a634792608053367c7a98cbd005232f409480a98e1a240c480890d1732213c5858c1b0f4a2eec1a1824903e60d746c3829f1ff60be410b821515fa03cc3f780a91d6100a655885f5005104a652a8941130a271453092651aa2295c38681770bea330c48189011216234c60d88c9076619e4124815702520d9457e879319ce19b419041578cda3612094ca5512822714530926514ae1c344818901121a330c5cc8b0b0f4a08ba004c07d160a00240028a5100fa01a4094870d12062f9c37f811b054e174472c8a3882530024549806900fa001454880472092018c6488a990c0e1c244848d3712022c2c37f8a9502362c744418a5102ee29ec4c889d1129a0d746c38c41205e0ffc0948a6706aa2ce2094c607181e0ec42ee8b63053504465a7870c801301f4034800500c6002435b811b022217445d090be822301f40348c9100121adc57580050252099408d86810c961d3c28c873b0e12240c5cc8bbb0052055c4808c1b03e624343d28b0b17ce0d746c3829f1ff6071c5668abf1c4606fc03c82110346))) (q (q (ReplayFast.packedGroup 6 0x2abc5ba8d1081df2af4077874b00d60c9c7c082ad03a103be0358a9f157a08ac4fa89b512e209cc525870d120624044868be71616306c3d285b50e960c9c7c08a6305363204006800f01dd09ce035800b1b99098e0338784844b116c32a40678c4a1a94033836b044a12b4378422595ca019c3bf8ae70c4a1a941b785af0b66129c25786570caa1c344818b99070a0894817913f0a4609cc008826300dd0e1655789470b9e131c54680c112b50dbe033836b0c4a357a1b5c77f05a61a941c282d10022378c6ce40678c4a1a941b782d106d6019c008436b86de0b4c3528625073e0e641b9836b0ca90e7e25686ec87330dbc16986250d4a0e6432b86550dda1d340e5845b1f010e6635283858caa34c46ce436f8c4a1a94377436b9a6234ea1aaca9f09ca2ccc903433d8d621abc008432f8e621cdc54f8005151d08be5408607150d0536121814c82c736441e7415b83b2000c16282df02c638ca04ec035006e0bea04dc63715e90106368839280630eec263401d8eb21cbc3458aa8802b2ffc2f040139c1639c47414011803a227c00886ff16d5004683f83ad0022004c00a874f00621a0404d4031875a0dbc4808b8d002a004c008873119ba1cbc458854b11de22ba00ec36b229200746ea860300622dac388890116162d9a018c36b229200746ea86030e1e240c00289d7067a2f9c00a8013002200c4465836b229200746ea860300823b8c38781df05be2424480881d1616083c17b8385046d010600a8013002200c4465801d1baa0dac8a48c8912022c2c00e8dd5002200540098905180222c2018c00513ae00746ea836b2292180c00a8013002200c448b8709120624245cc881d06aa2454020820f02b618ac29584bf016a08bc1a38223039e08dc1648c93013908be0098015002200c448b800513ae00746ea836b2292180c0ad862b0a56234c1d18733045e3c4c2ea844900da07ea0adc013002a00441aa815a80830054008801311620dac8a4801d23ce3752018c03106aa27ca01dc20f12122c7430185e080631d0c00a8011002600746ea836b2292180c3888901183600ec8e2800513ae1dcc3158161006100760208b6b0dfe227c1b591490e1a0074020803116d500764808b0b003a0bdc10a821705f2306c0208b6b002a004c008800513ae224c42a85b501e6277c08587290c56056e5e1891481df03cc0eb401d80822dac00e80318e02412200ec04116d6004c00a801101de245400289d709a60d6c1b5914911262154018835d11620d941b38733045e1bfc44f870d1212240458e8c1b16d20e7c00e83990e861dcc315810b005605842a6821b07ce47142f0815b0a560cbc48b803b075d0e7e3b886a70eda2f1c12a40ef80820d545b54041a0fe0dbc4808b0b171a242458e839f0c56010444f80ef178e0272077c36906d6452400a80130022224c018868b0bf6337417c872f030a2e2c2f0847109aa085c7b3404186de24045c683cd00820e9a04dc72f01de22ba020c74f070217a43a78013002a0044020809b0bde1a0436387030e62337482488b10a9615848079027115d0f3600980150022010404d8373075b1cb4117439f873e1a041d3c74f002a004c008872f0e5a22bc11780ef9a1203ba1cfc39f06d6337c8a4439f8e9e005400980110a96154445783810e4a2454398872d1162475411741db97ca030c0ed439986d645242fd86ff113d0df65b485fb07c22c0c68d437b9146346a1b9c62510b90dbe1b5870d22910dae37c8b6b06c618ac0098011002a1c9480e891486c71be437e859704aa2dac00a801300221c94397872d0e622454457822f11de22c21aac005191d0d0e283863907310cfe25489ae81df0054008801316d61cc445883810e4a1cbc48a908b115d00ee7a38d2b010e020c04283c9007601ac036837d1d1617542f886370c66227c6ea81fb229230043d188b08077021c041808507923cb4824801d0c560104449803b10aa12d420b84290a02140c2f8861f0c6e45246bb889f005a37544eb84490e2224244808b1d1836042c0158b6907ce03ac07789db163208bc2ea884321190cbe315800513ae0cbc19ec72913e50cbe19e8909163a1bfc44f890118361c04824800513ae00ac5b480110026005442a889302160f9c59f85e103e615343a7830f0c9600c4197815b0d1e324404e415b921623242d085a31206219c2178afd092e1fbc434815b08661472197c855112600c4298852d19220cbc00e433d802a004c008860710f20272199cc650d260dac1c9432186d20be43ac80e70a962e2c1eb84e6861b0f846a0892c821b14140268dbd060a257c04580891f721bac4f5810d04ad0af615e8a9c86132a3429d8ae6860f28546638a6285df3ee423d85b885db020420442e593aa00144fa42d989fa132a16bc3ef1b390af615e8a12859f281c6418a5485730ab455e8ae7153e0ae450a42c19c122b9a15ecdbf15cd0ae67738a62856f1cc452942b59f2a2af2156c3691f610aae4cf8a8e8537402c17b418982e206240dc42999496354c573429786523a6462b42958e5a1cbc553428f9c36389c53142818a0a23fa13cc66f167909de306870a84eb229c68c426d99f62b4a135c4b90a0a3eb461941a98a6206a2132c19904a9096e2608a8c84ab16440028594805b00140164181830212fa047c52b0a9a023a0c0c1810a56) (ReplayFast.packedGroup 6 0xc9c5c88a62815b2984386890317322f9c0d18941138a165c5298005226e02b452b8425084e0fd414e81e11fca2e0a1fac70d1206001489b8be7015a295c5318b99138a261425f8029064e1d34211882907e9109e22c8b22884b17c430385f50c1a297452c8a4d0efe3082056c0ad23f5068e06281a288331cc41fa8a4e86431a2c19043f5a4ba386c398901d14be46cc519841914ae1dfc52e8af712062f9c61a86711732165c4a089c5130a1cbc392866f07ea0a7464b802888471cc492e877f14ba2bdc4808b8d0b2e152c2114419883247ea0e3c73114ba1d3c89b8e1b24ba109452a874b0e86071c21391fb079620b411085ad0995109e3a583270e86020452b8607084e37fc26585ad1051109e05a91f11be210fc8d98a32838f133c263906509fe16cc0e38522884b165c92e874f0e0e23d2211ca5524ba2f1c1b48759084628cc92e8e1b14ba109c2128a56884f47ec3a581cf064e2fac3698e78884b0da45744423a4ba386c3a7913719ba1a0429f44218a86115c5d2407d980601f220ed1e9231d007e63a801e830312e40c040d18e9e0342176c00505d908360028cf282ab1c9410641298be604a202fc00500bd035635b865480cf03540334145828a019a0a5c14b00cd032e0658066819f033c033415182a2019a057c0af00cd028e0518066802f005c0aa441b8a563d5a125c5330495105e299844f11a510562b1900888272a2c3948a7c88132ab455d854d15390ffe31a8af487fb0da4573430986122af20a3c14700cd0dc60f5922c8607049c8298b248207134c2cb854d02064322140c3711b9e1d620c5c87307d904d606c84ca82632b7c3948d7502070014554405381b60c0c029813502061bf461283cb1f4e4114178410382620c0c2828cef03160a04611810287f317e467143f7841e17e47b041938112064a074cd73183e03a21f8c4c7099641e41e286c287a706ac2d3439f8a0a306219ec33d0bdd0af615e8aba861b0da4525422182e60a4c175835083730f4c26341b3873e001485b913718ea30041f787430efa06f40dc84ed0a0a1c7c28086fb04421cb44e9854b0a422d2c754912103663cfa110cad515b62a5c5658a711c9a46fc2ab85fd1ec61c720dcc39f000a42dc89b8c010e861df40de83ef18ea131c26583a320f202d40a48151029e3be40dc83d304421bf437d801f0e5a2b545608a9715960c3453881031b6108861e7822115aa2b0451481df0c162e5a1e9c3cb1f1d0f3e521872d14950eb66fa83ad15b10e7e37c8295852a0e7a1e6d09514950ebe3998a84875b1ccc55643a78d7a1afc008413382662a321cfc717155d0e6639b8a4e870b1cdc4fe432f865e2942059c0b300cd0e067ff8a5b0e6e2a9a1b0c62f1b350cae1af83610656411a1b9ca391c3e155c0028a4a86df066c12a423f859208fa1aac57d06a90dae244825486ab15fc00842d189fa1e048ec429b928e120c32b42998d521aac00842739a623c02131c355149508ce31e814c843f2c9c32b41318a0a0c0c06d813080270b2430b8012803f2b8455e801914f22b4c00f8a8d031b03fc11981338a562aba00fc0190a0a2a7c53c8ad307c22b842fe8abd0932131c1d1840710fa2d7460d89bf02162b6c557874309961c4c06c8cf308ba12dc79f40198c7e04cc525826300322a3437e850123b21dec13986fb003e01344af808b1266131a00fc019151a140431f86fb0266292c8ec877b15c21bf454f8263157a28540c6801f043d09ce099810e831b2af40d68a9f01e226d44b88aaf1c32344465c88a5115a229c2988be7109a1e944628f8d0b6a348c79d401980c612e41f786fd0c7e04cc52582631c320062099c133151a14043a58bdf001504ce6008a630df612e407f8e28803312e437d80ff155e1bf454f863f1496098c55e852b04e636f43bd801901ce136445288ad114e213446282f90b460e1c0c640198a1a013431f81331b6200645bc808b07fe225a139caaf157a14ac25c879c84c71df428391d8844b19b455141978e5e292a0c9c323063a064c1c0418d93ea26d45cc84bf17ce00a416f8ac9039e18d42e841138e5e2b6a07cc58d002103be3998ad481af13f408984cb1d8e034e0698066814340bc5a58066810f2b4c518890514c50216138832281070374265406b9546181c55440678106021c0428010807f00fc31286a50dda01ac5738c4b044a1a94312803f0dde0b4c037806b15ce2b9416882bf0dda019c55e86cd13ea26d432b865508ee32ac00881410e1a240c4868be70f4a035c18f8327068a05cc1c98a4b053206b46c28a15151a140c05084d112a6251a06bc35b032e06341c68391067206b45258a1505fe035c6db406b8d4a189401f86ef05a61bb403385d915ca195422d806f0e0603ba01fc2630d4a1954033862515ca09cc65586f1057e00fc035829b14961c3448687a51f1e03e214dc06b236503e653182ad213900fe13186a50c4a019c32a827319561bc416982bf207629e43818a9f15ca195c037907b1bae10f421c8e190b1e2b243a583f7002209dc19383731202243410e81cb18361e9401f8e53062a0e4c0cf819d01f2481a139c0670e062a7c57282630d4a195c55e86250bb203bc1398a15009a0a6c1698d0705160ab46f2824285372a7c32a8ae500de41ec22e845b1c323324214427395ca195c3a5828d20f6)) (q (ReplayFast.packedGroup 6 0x2f9c57383391b4a0bf68fd8d9c857323d4889429b8aa6106a144c29302e601ba122c1eb03ea01bc0a38522821f17444b185cf01d30a6c32d405380a603a431981b30ba2043c1228c011f0a0a22122ca31048a2b8402980e90c66043c16485d1039e173c1e38a4b1f1e11ea122cc75021f03a40298e3905ad03a6029824514961bec0748501021e31d431c8ae706722b245698a310bf2077c04f8b95107a0e8c40e8b1d07ee2fdc02183d70855043e02980e90a022b2437d8ad3146217e41228a4b15c20b241fc40e98df603fc0878abd02662a34569824505722b9c63a8ae114620b2456485f91496077c4fa8971136a36bc1078b5b076608dc074881f1192113a15cc73b05ad091637d86fd00a609141308d9d18020a26714830484c3309c07f4245953e28c4569820f1592014c0878abd009e2854078815501fe14041228ae7057219b4570828909561294730826106b60bf442587e91242122a130d06d063a0c7c1f88261029e0042144c63901fe14047dc842d011a42f424382890de1091663a8c010e960c9c8ca4155942a2a7c55e8e1902aa0c1c6008ae680a7091453c8a31090614140298a4b09c631d457384a30c22077c19c8b950746131a251c1b30906138c5648053149628c437e8c7515ce2a7c53c86fb1c7e2b4c0e789630c0a083c1f084a3013d138e087848300a6292c51885050dfa2af453c8a9f15c206cc30b849905921bec569820f07c20fe456484e30baa47ec1d18e1915fd138e51882c90c2e073c4b182370cae206c34088f91ac9136e26584c701b231ea251c65711be20f2241c6fd021e100c55e8a7915c21bec0c6ca8d031a2b4a1fcc20f03be0fe4757447b860a0ab429d440398ea0b5a168cabd18162b82087ca31021e29e424186fb15a618141688053142a1bf428342d19496120c23d8ae10df62b4c168862d159228c40ef810f14f2181427e8c7515ce0ce41fc8b951032236c1fb840317ed120e37d847b15c231d426d447b89461c542b985590a1e006c36681b308f62b2480e810f09c60fbc1388d630cae0bbc8bc8483094239d46e286c88ae71b340d9901d0ab2143c37d857312c63e946b1865709061b2415d8dc51062049a2b9c50f003606cc23d8ac923f617541e5857304e20bba2b9c47b15921b342e8861d203a3e922acc50f094611ec56481f10e261742287c1b3203a143c2ac8d9d07de020406745599b3a132c1f7450f821e0912271d01d22e1128e0878a79094613f437d8ad30dfa407451886170a0e28540298a4b09c64762283ca9f01e20f8410787a08947407416b447b8cda4074573410f821e1e04570847b15921df482d410f88f6043c31c8743222911ee319810f0c661bec5698a310efa1e045738ae1059217fc2e78e390ba20e8c07f8a8d039e2abc29a820f046e171c40c42ef8cae196c2418448824b1be480e8d9c821f407428386fb024a128c254872305de1be423d80ff1c72043c23fc72520ed057e70286c8821f06cc7d2810f1cc2057c6e2801088f71be46ce41258a0e1c8c09285c10a1e10b42ac847f090e19540d941258a0e1c8c23d804f024a170a23dc50708f6156628386fb0dfa3ee2177c2ef0a87141c31c87810e4612bc23685b9024a06d423d8c2f00210bbe25787810c72141c02786fb0dfa0bba2a0caa90d0a2a9a29dc32917d514ce6808ad28a4b1a9432b403f8b8a1c1c70385f5007e2b4a284c15f0566148c29384810021057e0a78b4c823b04740af41fda28207f421f85270102054203fc4e500fe11ba272c4cf00ff0f2c8d9406d80da01fa0cbca1709ca291c0cb8a410a6614ec51d85091492139429289fa8a7f1c0451c45259786291c51e87010a4914ee0cb8a4109ca291c50b80050a670c3477645098e5228ec0028e7a832f142437f81968a4b28e40788a17005621944858c9113162912284c4e5148e28ec2848bb113f600147e08a4a8a131c0c51c44e58df6139407f8a3b0df2065a272ca171482083c02789fb0a1228fc2fc84e50df21bf4525830d147203c46df82fd147a212458e85e30bc20f5c1a18ec089cb285c52084e513f5142652089fb1c72139651a8de70dfa28e2271cbb91b39136e07f8d9c89871a3c64e44b58e620c12259c78109fa1c8a07cc58b01f112b61658390894f1cec39290db000a0eb224fc741071911e6643830488b70d543b644558b42168c2298824889f1a34367894501c5112e34d8b7e888312fc25e8b351f7d10d62e881f903e2035a217c55d12690c1637d8304870329442a69162860b29641828a191366297437c8a630d1617fc1c043058dfa294421786f914c60c1489644258a5e1092217c0ad14a910962a687a702c1108e3978a62860b1be41824419949a0584528430594c6386c00280ff07ea47dc148c505026a0c143a584c7099647b41108351008a0a442e88257009a3cfa1fac39f01fd0e061b48b2a815b0a9c05680e581ca0e02153ca6122e200144cd40ad87ea386c80e8a5f0e861dfc0e3874b083228cc05682a714ad02b670d901d14be1d0c3bf81c70e96106451991b3087e293c21280ad11a60e8c1d884610952293220cc2db1b221062056c459084a1cec4a089c50b2e1c2448188cf015a2d8c2e58285053a1cbc1facbc314c502b61d183b109760fd40568a3287eb29343a1877314c6149470d40ad884a1cec0568df10e5e) (ReplayFast.packedGroup 6 0x26e41fa874b0a0a0a447c084cb09b6487c06740938126274402a89ed012e1d0c3be89d91b7e0b9204bc055012e27b204cc05513da01d407f89d5012f1be439789f48127015437e89ec80eb015409240739ba21d62038c4cf0796002c179405580aa3f5414f40599f022e4202ac05517d1015e0a2806e80ab23241b489f505ca1c044e8805517861ca44f8405593b215349044041812627b4038807300ae01d402a80590082272c301870912122074038807300ae01d402a80590082272c04989ed0c06043a049c15500e201cc02b807500aa016402089cb012627c463a89e90d1617fc6a48f5e8127024c4f4807100e6015c03a805500b201044e585ff012e026409a88f90db61a2c0c64135812627a4038807300ae01d402a80590082272c2ff81348127024c14f836902ab1be44fa409380e201cc02b807500aa016402089cb012e024c42d881b026a17e44ee8e3f039e083c11a4135903601c4039805700ea015402c80411396043e04b8093047502a6384852b187d025639289f08083015c03a805900e60154038804111a21bfc39689f48083010405489f10df627b404a89dd021e27a42e78e810746073c09a8619139234ac4e68ba50e1a14d448682e50f4a0552087ce41021d025637d89ed0c1e025437f89f4831b1ca4172415586d20a7a087c615021e262a09ac70b021f2dec75240a981522774020810f180204ce2e885cf211a11748d9410f8456010405489dd0b9e17444e0810f12c6146432d82e508ba278c4e28fc3211502a605481258df627b2054c0a913d2325c09240a9808208ac63a89ed0c1e02a43b889f5012b025c04a870b121a1e941b4839081531a9432b86ef01520aa416a412595ee2f5c601404180ae0164038807300ea015409288b30be21bec38189ed13a204cc4e4862313d21c2c484890d1a6e1e947af866d13e21d2c04a8327008104ce02b805900e201cc03a8055116608ac04980990e1e2424485881d11061fa4133840f07460ec44e684cf012a02d406d82391371049630e861f139217c44f6809301321c3c484881d11063a94738840e807f00fc3038ae0813f484480a406387b2168a029cbdf00dd007e0a485088033014c00f801905ae014c00f801915ce018c57083ff1c39007e04f82d7203a007a06bc0d70ba1027e04f8125003d018e00f84fd00a61e0431d80630e45027e04f8ac900a6007c8fd80d783d607d406b409f803e33c427e85c503663cfc8f68d6305d9007e37d8133003e014c04f8ac90c6a17442e781eb03ea0f0c1e5806f01a6132a04fc6fd15a604cc04f81b315c2007c029822b0b8a17cc09a801914f205542638f3f0a42149c8f68b8502922c9463d815082ab2a7c1f08ae1157a12644da89f5155e38640e881611a9606940d688a90d1e1a340c74135813e444a099c6fd0df6014c0998abd003e0fbc5578a8d013e06cc5708a9f1c3204d40c68a79009a00645738e1d0d5a173c45283c702162f6c6da41338df61bf402983ef1c322af4099809f15c2063453c801915ce19b4564883f04c504d604f8ae1157a014c31a863f0c522b2453c8b3b15a5027e2018c75216e31d46ce8053003e2af426580b5013e298c8f6843f088e04d450a81ad052e292c06e806f0df60c040f382c0826b31d41cf8135019e0d4c03782d324b1027e00f84cb157a027c50a8081165243ac067836304e2053c68e8324813f007c26580b500a631d45738abd0dfa2a7c24587e517ce354c52580dd0f9a07f4813876b20f5007e37d801f0a0a055404f8a4a83a32af45578e1902c233f4168415582aa1c543a14155957a007c2828a15035a2b4c2808a79097230cc0298ae7084a2abc0aa81b30dea09d453188c50f9a409c2a582d082ab2b9c029863b003e1404282805106020c5c55e84b9186629e450a81ad15a6109455784ed03661bd4531902703fa164c5e9401f957a014c546801f09ea143400c881314961bec07f8154803f074427c82d700a61bec00f41d18dfa144204fcad3142a2af425c84ed0a0209ac6198a790706230442b88370fc621f40e881ad013e315c5738a6318ea06cc168854b11de38620e8c3e1142a2af4029822b12e226d44fa81ad091631bc6308ecf05ba07441c9836506ce01ec57e88350f260b2c24a85fd0636344a184c73b1b3903a612c80e8860f0edc72783ec85fb1c244818b99166a234c7878fbc83cf001463a80530a022af41698ae70c761bf454f810d142a03c437a81ad14c61f3452586f706b63ebc77c84cd077605440f3902d04ae08140218c7905f50b0631d839f00a20c5a031c06300a50ae60a88322848b001485b417f8926153c2d04045848a47ea016cf0104aa1482009c01311ea2b84573866d159229e45728045151a0c246ce817f0406187c016417f8be218545188baf14960ce43868bad1206073c5cc8b530bad0116573866d15923a2c57a802d1b39004e47a8ae715ca2b8430982b91592448c1838a4b05fa2b9c33a86610ce62af43098709121623244848883103a34dc24c89f512e226d40e781f714620b246b28013046e1a041518a15040a0b04022830919ae16a4227817f08ea1a8a160cae70cea19843398abd0c261c2448588c913ea25c44da8aaf0582335c22785530a9e1a8a022c0db0802195422284cf20e60e6c1d18045153e101c2f783e115a50c1e57287091206))))) (q (q (q (ReplayFast.packedGroup 6 0x240c480890d17ce2c2c3d282f905ee0cec15580f5042a085c0ee811f1476201c19c8f74866717d4385890912022c7458582f905ee07ac07a82170db20384479866d0d410236046808904a90b9e05a82e6865702bc783423b8356069411d432380ce132a18dc1b504f1040e0818a9883bb036c0ee431780f620d416543018faa027a096c03d02590bf684685d485db06940fc42e58a06134216cc1ad20621c4216bca3b1d5a294a16acae51592317c56942d382a2149a168cab9153642b42a68005155501066d5818f0bbd007e37c801f00823672113c43d0ca9010663a801f0df200643978aa90dfa2a3c37d8aa500823e5470c868b12a20da466e822712460f9c1f4884703d50b3e55282c1988a29a215ec2cf15210ae619b897c8563049402f41e396aa0a140f142a981fe017a153c5db19b2172a020d01d0df2007c6ce40338066010417e429f808200cc227429d8066010422a4297808200cc220429180660104261428b80660caa13cc04104f1056e020815a851301041be4275808200cc351427380660cca135c0411605099e01980411f79075e019804103ad078e02081e28437010410d40fb8066010407d4263806601047584261806601042b54029808200cc014400980660104004423b8066010420f4239806601042a2423580821072106c0411cd507f60208f1483f700cc020845083f300cc020896681c700cc02080e283eb010414e41ef808200cc6a141ed808225aa0f5c0330082347a0f3c04100663d9a0e9c0330082074a048c041012107460198041125506d602080331f3d06ce02082b0831f01044ef418d808239ba0b7c03300823a8a0aac03300823af20a3c0331c29051601980411c4904d60198790824b00cc3c6411f8066010457e410d806601043e140ff808200cc3df40e1806601043cd40d7806601043dc407b8066010403d40d180821e62057c0410f750176020805c813f01043db408380821e4a02fc041189d013e02089da808b010459f401f803e011480e83d4808b007c02286fb0dfa431c02f84fd05b21be4027808301020834033843f00de07b40af8e96809f007c37c80190e620c1437d86fd218e017c48c801104de011416c901d0df202041068b711b8a195c21f85bf0512057c05740458dfa1bec02f84fd19e201145dc8ec7079638fc06b843512c6027a022c6fd0df6017c27e8045023e18ec259814506023e72022c6fd0df6017c67880450a8603fc79c40458dfa1bec02f8cf1218e3b3402783431e7e3c04016c2990ca9007e37e86fb00be00b4280801f0df22f7c8d9801904c2034200fc6fd0df6017c016850117be1be400c801f008a1bf437d805f005a38e437c8019021a23543c3905f1b7a0382086c6fb0dfa1be402f802d008a18fc08682bd0df21c9400c40d18e4a0af2022c6fd0df6017c016850117be38e437c8019008a11fc00fc4b5003e0f42022c6fd0df6017c0168501099606cc71c86f918ea321c18281350532053c68e85be805b011401680d10dfa1bec02f86f9003247ec0e781f9024a173c3168719220a133405a90d5106e0b8a092c04501a247ec149828b0df2006409283230969049637e86fb00be03441e1804523f607d40f781f90df2054423c4045805a034437e86fb00be1be400c804520f20f2c0378149096901163fe85ce805b034437e86fb00be47ec0aa8081165200b421f806f008a03740f88125028e099429140458dfa1bec02f80d102aa2ca4016843f010247ec022806f0df207ec23c902702920dbc093415581a247ec37c81f503f20a2c0f78293162a0ae423c40d182de1a040aa86f900321bf437d872515a22a745638a7701a233348db416f831a19540b786fd0df6017c6558f3f098e1c5438c86ec826b1bf437d805f1a0e41ec0a485270a1205cc09a418d82aa1be400c84a7216905be0aa881702aa1bec37c88d50dfa417c00c805f02de1414070cdbf01c105be37e86fb00be1be42638f391e7e465a0aac6fd0df6017c63a81b30e861c542638f3f0419007e1a5801e826b133c26585011e7d011602281f503d6099428f806f01a602ca04fc2ef0cae0a6404f8b9d04e503fe14c850b0f0231d437c81b50b7a15d46ce409d93ce3994512409981320a9a01bc5770af60042019c03700661bec4d0403999762074484898a806700cc4808b0b013900ce0198ed2806f26b45d8809c806b195c1388356806700cc37e8990806700cc4ca8035007203fc01b84df115a213404e40ff935a00cc4ca80ff0e5226c207fcd030bf626a407f8c91136903fe019872f132900de2b086f9003100ce01989ad006a00e48094033800a26d42ec8037006600e407f813509fa33c41d1815513521a2c0b785e511c2221480e89b10cda26747658f7c82df17cc2fe899d1d9626220aac0ff05b202d463a89b102aa49b44c0809d176e354a0aac0ff05b202d401b8033006a40644bd41458f0203fc16c84fd095e11b40b78f9a826b00144da813511522c740a289a918ea1c944d84145806e00e434585e6826b00144da89990aae00d401c84dc824b051c059410f815a02664cd87371559025e39485df154902561bb831d063e01545a0409386e628f203ac5f10b9e2baa02ac27104d2052c0a0843d00dd0086020802100661ed2020c05513da055404a807500aa27b402089bd0132025c4ea81b30126) (q (ReplayFast.packedGroup 6 0x7d206ec8d30b9607840fa40b78cd619a402f4047821e2ab41778191155e1c04547827b003e2aac0238a6901ba28ec0878aad0672184c385840f12062f9c6a98e7912022c2c4848b1d1a6e06442cb895100ae090413084910d1a02dc36d410f83220ada06ec191155e03745518bc3062503760c88aaf008e29a400f8aab17862ab408783ad08062aa4309870b1212207453e81bf027a175417983cb0786037415d413d808e29a453e81cf03ee288460b813c837f39841e585d505d6133a0c8c05904d62a8c3368aad032206fc51d4191803e2aac1b4805904d62a8c57b866d155a165c4a880a70ce2294c083c74b12022c2c17c890d0f4a240c5f383271f020e3c170840f089a041c0ae819084d7011c534801f155601643098a7d04d628ec053870b14a6240c5f38725155a1d2c1938f8105be0f2c57c426b8e4a2ab40dfcc011c35016655482ef089d011e53e804706362a9402c8aa9037e09aa02cc01f155613ec57889011616034c55780590e022a3c1998a53014e320c09e8a3a86671a043418aa7064713ec700865704d200c202cc01f155617ec5788909163a2abc5c58cd10bc20f5c510821706421b641f48951003e2aac5788901161613ec557832103de294c60d859703d60d9c1308c9b140a013419f8059155a19b404d8aa286431c0454740d3803e2aac578890116162e342fd83690d16012c5c582f90172135454740318062034a18dc31b14f90c4e1898aac86373a2c551831b095e2aa43368aad17862abc18d84af15523a2c551866d155a12a43988f8f14a50c6e00f8aab1d162a8c27d804706362ab40df85bb0b722aa40cf877315ee2abc48683690f4a3fd218dce8b15460c4e33682ef88062aa2023c04708062ab45e3804684d7100c556405798363cd41f08eeb09ba1a34135404785de2ab402b8aaf008e1cac529875d06c50bbe02b82b797862aba02bc725155a2aa400f8aab00ae2a3c2a585970882240c480890d17322e343d2872d154e0adc53e8cb506d23f6c66e902901ea40047fd80d70ff606bc5ea42b78e62294c0238e0100ae2a3c3a185ad06d2132c8148a0509b6033a121c24314d1015e02b85791b162aba02bcbc70af22abc15b8579155e00dc023854b05de015c4808b8d19ba0c4c13785408627337432b8540808f011c1898aaf06aa1ad435f8aa9154e1d0c19943139b161d0c023c7611b3a1dfc557828f0d02152c0238aa9003e2aac38585f10c2601ac7c78d9b14d10bbe55482c1803e2aac2fd870315490aee8f582ee83370aec0cd84890021015e00f870b15550156137826900aa004421c8d3900ad09ee37f8aa484872a94745806a845b03443fd41d7977a0c8a0bcc0f3031d04f69368a0481db03b407f40e986ce047a05cc5fb064102de161801f15562bc44808b0b12122c742fd81cf12a203a405280b9016e0dec5028a690592288415f89011616242458e801f155617ec4a885e10bbe08141f482430c6e0c6c55140e98bc2177c0e085b5031d029e1ae844112062f9c62a81cf06520b8448687a512122c7442781d7061e0e3c1c68f1b14420b0c39a80e5045a2a8c2e885d50be2188431b8aa514d2029c0748312814f05740bc80a7027a1fc43f780d705222dfa116c15d06522544116827b062605e4053813d0fda09e2116c951104609e20ebcaa906520c3c228835d0882240c480890d03ae103c5f38b0b0f4a31541708d87190240941c6800d045a029408382c088a3007c555870d1d92243218bc003017209e40f241d794a6240c48687a512022c2c5f38329003e2aac36681d7051e1bfc2288aa515420d7420782411dda1554812831707191146529872b089f2f1c55641d794a61cac55681d7178e2a820ebca5303ae007c55584d30e1a294c19486cd120624044868be716161e9462a82e11d2a0d746c38c81204a0e34781822d001a0294160c0f7059620cc3f041d7803e2aac19482db06ba2544547870d22b2240c480890d17ce2c2c60d87a518aa0b846c3838d039e3b4410281c1045a003415f8a2103ae08cc16044038806266a220c01f1c590bc600f8aab03ee0bc405a873d198510d65518005159110b607a82f9030e32d2123c54b048e3862069c4c709960f14069806e80e301c426285d4884b1a2408f441f8e1a2b8a20ec3471925106e041872912a1103e48687a512022c2c1b3811b071d05f63688291071a05f41c944038e7636746fa87790d4e0d8a1ffc83914f90fe64c5890d0f4a0b2424f4191810606421fbc90317ce0b8448687a512022c2c81282f91ada027c0528f1687eb03b40da42738b3e0e4c0b3827287e301ec41a43ef82960c7a1ecc66f01050f5624d805d11290f461ce85ce873f0d9407f410382062ada1cdc0bd018a0ac21c1c6cf1a290df61e58ed886eb01347dd43738bea37c21b7c60f03be2e8a1b1cd9d075a07747f7845a86af03fc13c43538e862ab21a1c5c905c50cce3308aac8557226c62241dd8e7636741d6899b06ee0dd400886bd08c61ca41ad89510e4e362c00f86ff0e021d7c5558aa5151e3bb4510833315460aac0988af103ba240c480890d08262e6458587a505f20bdc0f5833b1ff603cc07a8215042e0f9c13182611c910aae31890370ca90776394873b1b161c9c4a8835b1b3a266c1bb83750022118c00f8aab0dfe2a943808a8f06662a8c7768a2115e2) (ReplayFast.packedGroup 6 0x2aac6488aa90bf608ac55386ff154a01245568063147611044848b1d12062f9c5cc801d1542254458c866501aa29f410a86631e1e171404f880903ca25d206ac049155a007c55580631476029c52980978e960c9c1be8f8080c70124556801f1556025c06a806314421c34484881d02b22aa41648615037e078411141bf81aa018c510801f15561c344808b0b05e6294a0acc0d502ab01246488aac80c7035400f8aab003a2a840318a7d00922ab416d89510e1a240c480890d17322c2c3d2815902aa12f426085390a7a355c0328327071e0e3464881ad1552031c163830082b3035404b8049155a0b6c1ad835d06ca0d9c16b8a53068e088c0fb8159083a39a20acca530e9e0124556864b012a09bc43189d708c6047a0aac01f1556018c53e801d15421c3448687a512022c2c06a809700922ab44a882f901ce0194193834700160e3c1c68fff089a067c0d681ab0e8628143b882ff1b6e2aa453482c707620caa06ac049037e2ab204bc049155a06fc0318a7d016a007c555801d15421c344818b990982012455683a308de2a8c1d88a69121a1e944808b0b18021d2c529832705d208846c3835d012e08141c7838d035a0afc67a8a04812f2884032801f15561c3448687a500922ab4193834714a625e4035c7430ee22aa2032c0490e962ab2031c049155a06fc190801f1556018c06d870d12161fa44cf806480c70074550801f1556012455684cf0746139460091b3051e03941e2845d192229a406a8aa9044a01ac5be8aa480931cf40aa8aa5012e28ec00f8aab0092018c30185f502b22882031c0490d9a1cec6ce8701151e0074550801f15561c344808c1b03e605545528b0b0482242458e8903119e025c51d87270e4a2dbc07f807b100a21b447886a100762e2c2f086d9182228845d58aa30cf2018c15382f10769012615b873b1b3a1c04547801d1542007c555870d1202306c0f98155154a2c2c1208909163a20740ee809714762544554878b0bf619b43b68b6f1546152c07f8cc119aa0b3c26b821b0f5201245e68cbb14410ade39d8d9d0e022a3c00f8aab0e1a242458e8155154a025c51d8df50d021a9c01d8aa9144217ec3368c1115462f34534429d81063f7a0accbab1545018e07f888f023e0074550801f15561c3448588c912062e645a286791c46018c0d5841a82ab1cec37f8d9c812f1cf400f8aab003a2a84386890b119224045858909163a0ce45d6873b1b3a1c9c3928951050a025c0aa8a6902b20a74207827b0c02090406b807b117623c42b68c110d4219cc14f429d812e007c555801d15421c340aa8a6902b20ce45d68285121623244808b0b0e4a254414e8241056d056600f8aab003a2a84386890b11921cec6ce848f0b421c042aa8a8e812f0ce400f8aab003a2a845d6870d12060a1448687a5121623244848b1d17ce1cec6ce8df50d021adc35383a7154a2aa40bb866d0bf61ffc04b85e1001e1ce407f8805041e07920aac339003e2aac00e8aa1175a1c34481828517ce0b8448687a512022c2c5cc873b1b3a266c4a8831302b20d6c1bb905d05720e346b689d7034a371c17b8d5708c6003c0aa80ff1c75056639d8d9d064237d44cd801f15560074550870d1c020b6c32b865500aa0ce45d68285121623244808c1b1616073c39d8d9d12a23f1c37f8faf154a0564120831b0a9615543b680ff0f16017c210867714fa2e4c551431b8b42135c232829c862737d47f7899a8613116402f42f3920a09ea11ec61504790bc622686770cde2ab4554800b19250bbe5a2806300920e2c11e4065803a2a8405a80db00ca2812160c3cb005f00bc3a542b784f62aba135c56d01ae22ea121c5030061038e34680e2845b015432a4225803e2aac5548ced0e122bc412140d383e22fec8d9401d84d6007202cc70b12062f9c61a40478ce20ada00ecaaf044a007c55580590e1624045858b8d12122c7402384d30d9a165c1b482f9045a2a940698241003a13c40c28a690896079a15bc3b11a5e11640fa426b8e02011a116c703008d089602382c100b106861d190f4808f011c51d81a1155a2f0c0dfcc01051d011e0538a5303422ab4023813d889a3e3a023c047003e2aac02c8a8f0e1a240c5f3890d0f4a04f4812890116162d1c2da8b991ff62e340d08aad0b2e254404187f7035e0e440fc9001056d068609e801f1556011c02c84b90b2e25443868903120224345cc8b0b0f4a3fec19d81a114760be421083ff20ba08b465b41a18342007c555804700b21c34184890d0f4a242440e8903173204f40df8a2105920fe471e84bf064e02d417981e1839e08dc107827a837f007c555804700b22a3c3868901161619b4551813d05e20bfc5a38a0483430c2400f8aab03c2016209ec05903422ab4112813d00b21b3400f81a10f062aac0df81e18bf609ea0c3c183030e13620dfc1bf03421cf455641bf83422ab402c813d0d9a007c3c18aab008e1c345d283a3037e28ec37f8aa5121220742ea81cf03ee3f4c51041bf95f20d020d0c13d0ee60da4557413d827a0d4a0c8cb63018a0d0a09ec73b008e007c5558059151e1c344808c1b12122c74366859712a21984553873d174a266c1d18d9d0e4a0d8c37f8681074e01d45528b8b02ee0d942f08b6f04c2086a087cbe7186a2e64467842701ba043c25f8029066a0832087c4bb0342))) (q (q (ReplayFast.packedGroup 6 0x128416d83a1003e1134002801d0e52367401a86b715a22b8c35381310bf625b41d183bf0772104c53b8b6303c501161ca80051b3a026401a83a706ee1c04022819d02e2022a022c01f000a00743948a9d1b3a00d435b8ad115c61a9c09885fb0d0225b42a58c8d1a96317c48083e9008a32b2065c0051b3a00d404c83a706ee0c7c0a08701011701bc002801d0e52367401a86b715a2022c64a83b90741022e00f8005003a1ca46ce80350d6e2b4457186a7026217ec34088d906f101560028d9d006a02641d383770ca60c7400f843d006a006c2e28005003a1ca46ce86b715a22b8c35381310bf61afc3408099064e39844a18a4904022bc462f8903121208145f38b1d05be0de43908701029a325201ac01f000a00743948ae31b3a022c56380350bea1bfc5684035803e001400e872915c61c240028d9d0132015401a865704de03e41aa8655090209541bb8177003a1ca454e81bd087a032c2a5808b158e25b4481890117ce2c2c60d810b09b21bfc8e188cd15a2292419382df03b209040bc40358caa00146ce809900aa032c00e87291c1a03e41aa854b01162b1c01a8481128e099408a4101800a040208ac01f003a1ca45718d9d0dfe2b4405985f5016a1c2400e8729153a02640de890312022e6460d818123ba326c54588b71425032e0028035013201f6116865680ab007c002801d0e52022c5638d9d01961c043b681011202306c5858909163a026432b80350caa015418f832715c61bfc56885f5153a25b46c5864b081e090403e81bd08121e2c0858b6f0d9a086c070820b18bd01f600f8005003a1ca46ce80cb0dfe2b440458ac70e021db40808901161602641208657006a195402a831f064e103c54e8909163a306c48687a500fa240c5cc8ae30bea09bc114825912da1de4098891b022a0dec17d8a77042a0c8c2098e21196a32c428d818f07ce12fc05d867101f5045600f890d15c62b1c2fa8a9d12da03cc08a82f51b1e1f2c0c7407d803e00743948ae30bea25b46ce82f705f2085410b80f501e605e4020810b1f321de4098868d00f9032e00f8657000a026401a865500aa09bc00e87291b3a022c5638ae306b60ddc008844308720aec38086ff153a2b442fa8b6505f22d1c07380cb1425040600f801d0e52107a045c0051b3a1c0400f8005003a1ca45718d9d0132195c01a865500aa09a454e81990746251c1ce845d01160aec0cd86ff063e2b440b980b301ce04041bd8a770486104c5d2851b1969066e00286550332117404c839d0576251c23b819b0cad066600286550132195c1378d9d03320ddc008843908860aec23b819b806a015400f835b003a1ca45718d9d0dfe1d7c568907502622bc44808b0b05f246ac07380cb819602ca0ccc01f000a00743948ae31b3a026432b80350caa015437f8ad10baa173c18f81cf0be20c9c73c870b1492240473081f705d62c2c21e8a2f1dc202ca08ac01f12122c740e78a9d158e2b8c4b680f501e2284c17a8d8f07e60f9c1f0817903a607645178a49009a0bfc12640a18d42020607088f2806b00147008098800b00148b88035010205441388657006a00148b8808102a2053c0a4921f165201bc00886491c0900d60e4800522e214240cd800522e200d46848e60806b00148b8819b1c0200148b8819b006a128400f8115014200143928a4b00320c9c28c8d0700de05cc05980e703320044137832506b60be4422884d17ce243416f917f039e00fc8fd8434806b00140cd917103ba39841a2843f006a0b4a0eec19b000a45c41fe81dd1c02007c57180b301ce343a0eec5bf062a195a0cdc00522e2077432983250336148a0eec529000a45c418182d28393111c29341b395ce28548398a4b037e240c5f38ef7036506fe386801883673ca450a417d8bee3412035c00500d505960d582ec82b3001439b806a81bf072406f413d891211f42dd40a79526328c5364065874e3a32031c1f907261a4c19a82a880930c1452f401980322b9200ec06b00922ab400f801d11ea01ac14a801f1556018c51d80a714a604f45518049155a11044818be700ca0c9c7c082df06c20b040e785d10baa45e46708742827b007400f8049155a01ac47a806314760124556844112062f9c6b880a714a604f4366801d1542018c51d80490882240c5f3890b119224343d2806b155e055439689510419055619b82b905c21d54799406b80d60554554406b80d62a8c32f806b1546007c55586070e9e01240318a3b088224343d2890b1192242458e890317ce007455080a712a220ac43186ff154a09e419b82b903560b843ff839302fa059436b85df03661692071cefd0b46017c0b2833705c103562d083d3061101ae3a780631476029c0248aad00d6192c648882b10c62aa413d801f1556007455085fb01aa28840ac80e3093229a404d8637040629f20acc049155a018c51d844112062f9c0538a5312a21d2c1938f8105be0b842268165050a017a071c01f155617ec220890b1192242458e801d1542038c2d085a90586069408f82911dc9038e00f8aab0bf6110448588c9121234dc00e8aa101c61b6a06ac049155a018c51d8441121a1e944818be7003a2a840538a5312a235cc164874b064e3e041c9844d0356017a035c049155a2a9c37f8aa501aa2884035844112122c7489940d58dfe2a940248aad003e) (ReplayFast.packedGroup 6 0xb0c9268fa1081a101c22b9057181616a42a9854f0a620082021c4990b4e395c0b2403980d600e451a8a4103c2032c38889011836058429f403980c207840658a45009e023c50b80431482083c01c408f80d60994065804d0c6e27ec0d687111202242c60d88c90e02165c51c8093021641542d3404f80c2010c0f080cb0b2e013c388804d121627ec3f481ad022e02d438087750299018603581e1019609941338711009e18dc380890b1192240460d85971472024c085808f07ae28dc2148503091a31644fd404f83c2032c52285970e2224343d2890b1192240460d8909103a10042e28a41127a01ac50b82c904d228e4049810b00562da41f382710a0627ec0d68be118d603f43cf81a901d6169c77e828b009e14bc030809084e328e42cb809301961c4448588c91202306c51b814d0a5640d465088d319ce105c0828ed11c8909a627b819684cf01ac0f080cb04ca2904133870b03c22904484881d148a285c1648a170baa073c7e842678196291403586371d9628dc578808f0a7d099606583a3079228dc29588d284bb114c36d41538c1a054a02cc61300b101f6700807c802f146400b42558a32112200ec52700390946290801c849f148c00e415182a200720a4c1490039053e0a7801c849b10ec00e42458b0a0072121c575003908ce2b8801c845f15bc00e422d888a0072114c5810039089621b801c83f7111c00e41e5887e00720adc1e503f50006000815a805300a4753411d88020472029c4fb00a5082e318825c8047008c1cd4027804e099a01fc03f0031080e11780f883e70fec0bb41f19c0e00620f4cba902ed0796494817683c72bb407c41e195de032a0eec5290039050e3988048803f007c0a141d3803e0b520e6c01f05a1072600f89828027007c0094075803e01d2097c01f025d06c600f82328257007c095419d803e32a20cdc01f22ed066600f917c831f007c47a4181803e28b20bcc01f157105de00f896882eb007c3c4414d803e144a0a5c01f15ad050600f830a8273007c56e4131803e2b8a08cc01f14e9045600f85168203007c54d40f9803e2a22065c01f148d02ce00f8a108133007c382408b803e191a033c01f159d011600f86408083007c562403b803e2baa01acc910009006e14184ac800b001412283ac800b007c0228005003a1ca46ce80350d6e02641d3837700822b1c353813115a21a04571801b00760c7c18e814104d201bc1e085d503ee104201dc01f0036001400e8729008a367401a86b701320e9c0208ac715a22b8c35381310bf61af4524803b0746251c1de83c3078246ec53b841300de076c0a08a130e1e06c44818b99098202d40ba403b800a00743948d9d00822b1c38085d5003e001400e87291492367401a86b715a21a045718067145e00ec0804067839e007c002801d0e522b8c01a8d9d0d6e2b4435381310bf61c3c00f8005003a1ca454e8ae31b3a00d435b83a700822b1c56886a7026217ec0bb868112da240c4848be7163a0b8c2ef8067192a02f404d8a8a8037007c002801d0e520c9c6ce80350d7e011400d86b7045201045638ad115c61a9c09885fb0d02022c52480b312861ddc73c8a2f039e18dc0a640b3803e001400e87291b3a00d435b8ad115c61a9c09885fb0d022e2c3808c948117007c0228005003a1ca404c80351b3a010456386b715a22b8c35381310bf61a0473083c1087a3c645c540678bc2177c6d58217031d011600f80050132367401a83a706ee011409380a3003a1ca435b8ad115c61a9c09885fb02ee1a044b68701153a019c073870f1212240458e8b0b0bbe36ac7c6818e80cf007c0028099003a1ca46ce8035074e0ddc022831f064e049c35b8041158e2b4457186a7026217ec05980b51be2292403382eb059a104a022c0050132367401a83a70296007c0028d9d006a1af404c801d0e521adc1d3837700822b1c6b189471b4e0c9c5688ae30d4e04c42fd85d5039e07c426440418082001404c8d9d006a0e9c1bb8da707de022c18e82690ca6032a020c01f011601140028d9d006a1a9c35b85c50c82100400e872915a22b8c09885fb074e05dc340896d01321c0454e8af718be2e2c48189091202085410b817907d234dc58e8c1b008203fc07c8a491cc2113401580aa81f3007c40280051b3a00d43538131003a1ca45718af712062f9c35b8ad1064e1714321822b0bf625b416f8d71062e37c2055c8cf042e085402a817907d20f9c07080ff10e22254402849b249a09e41538139076a02ec055408b803e00146ce8035003a1ca435b8ad115c61a9c09885fb0d020f5c1bc8b1d1212007c3848ae2808b00146ce8099006a0e9c1bb80450116369c1f7408b864e011400280991b3a00d41d3808b02960c6400f80051b3a00d43538131003a1ca435b8ad10d022b8c646877718be240c517820517ce07340e781e905be2922045c0050132367401a83a706ee049c0518701003e001400e87291b3a00d435b8ad115c61a9c09885fb074e05dc340896d153a32344848b1d00ab04a40204045800a026402a865b2376032c18c8045003e001400e872915c6367401a86b715a21a043538131013201543bb8a2f0d7e006c11485c51286022c730891f029a093c1288119221d022e00f8005003a1ca46ce80350d6e2b4457186a7026217ec340870b1206233c62f82150eee)) (q (ReplayFast.packedGroup 6 0x2b84309805280e3003c27f80710372071a038c00f001604bc0188a4b09fe1d2c1938053924237c2018c031001e013c0e340519e820942027c4ff09b61d0c3a58f810e5e07941608d63019d00c600784ff006206e40724031a0a2002c0079041016a424439682be801f003c27d80310efe12bc7cd85c302e231fa018c00f0016013c00c803100a20402018c0cb016613ec7e0884517ce132c05a803104720b82027c00f09f6002c0298fab1e62013c05a807100621cbc5258ac914c600fc32240719e6206da029c00f09f6002c38689011616014c15580310995014e38689010e5e014a018c74b02e60d2413f803080a72c2c069800f09f6002c2658ef9003a093c1168243002201c402982b281a7003c27d800b02d6131c022c4cb1df2075a007cbc7001e011400c40518e5e013a022c00b0e5e1d2c0298142801f034c09e800f1f5613a426380450e963b1c1e5817300de0a3432d821f04a9011605a805100160504097874b064e05cc13f82010e0601141298df1032d003e069800b0e1a240c480890b17ce2c2c60d87e922d21d2c193872f1496285453c8ae1153e14547c4861301e2036c17d8f8b01d2003c09a413d82d6034e005804f0e1a2404585874b00a601c60e382aa80af05cc0b681d7099d014e7c082cd0e85013e7d5822f1df2093a016c08301d1002e3a58347009e00b4839806b1fba1d2c029800b00e2013c069802d192204bc5e18711068e0394325890112122c740358f9902b201ac2a6894114ba293402b80ea805b1d2c005813d068e0b943a1817502fa0794128801d032a00b209ed26d009d04de247854f0b4d036e388890118361cbc53c8a9f07ba157c26b404f8e96002c0388347064e014c09b806b192204f40278f8301b60a1c12c870c81b7036c0b2870d121a1e941c781ad0709059655882bd161a2bda06dcb13156d013e3a58347026e32440298327001601c409e80db039226dc143812f0e22242c3f49169121a1e94464806b035a0e4c1b3835d149a344c605854f009d036e097844d0e021c4448587e922d224343d289011616242444182bd01b638f41c6838f058e06b40b2905713fe3bc450142599202306c1ae838083930d7452e413d978604de3a5800b068e014c1728743027a05d409b8f83144607240f2413785ca04f43a58347055a01c41938053026e1cbc55e8ac9142a00fc16c41c985d21c3209bc13d05ca1d0c0ba874b00160d1c1568071069e0c9c02981e503c2094400e84cf0996065409b845f022a0b4c662820f04b2072481d85f10e1a240c486884f0f4a48e4168873112720e3a09ec2e50e960d1c005807100a60a8c09e8f830e5e2b24155803f16c904f63a582e505462f1c0058071069e0d1c029812f05d63eac110813c85d71c44174c90116161cbc15542a380160d1c0f281e105450b963a5834701c90b4616c8a14855728545318c83153d0a8e160874283af007473b824e836f1cbc828417d8e5e0b3a0b5c72f0e2d057e2a68551153d036e0b58a5c81a7036c168407f9a5a0f840be82ab0a62352c15181a50d1a0d5a029c0d300fe1d2c1a6834f00a501fe0a5874301a61dcc00c807f05ca1d2c1a3800b0e5e07940f0413d89d2131c0eb8f3f0caa1c0c0af8d3f036e04f2172c77300321cbc26584cf0b5a3cfc12842e38dfe019a069c0d30e8605d416bcc0105ab01ac39b804881a7324400c8c01028501c627280d3068e002c110807103ad0b4e14c865885a30f1417242cf8e6e298a0ccc0190d9a192c34381990cbe3e845648d2114610b361608ef9003a093c22e90648583132c26785ad08ba094215fc74b057e2b040a583270e861dfc56a8df10c261854538809b14510afe5e3814b15aa2bdc4818be70b8a1d2c193873114b6300417090908577154c08f40e986ca03a215bc90d0f4a0ae41fb41179836045a154c70300750a9e037886b09950a962a4829581a222d2147c74f031d0a2e13d8e0102a109ee0fd865484e348a4008824304a109a632a81e500dd099e116823304a109962998ae0847f05441274181879204e4033809b0baa01d40c081cf047d08ee430883684730ca402442138e6601aa0c9c82102a104c63188c2b049e05441e8825081bf0c9c19c874b0261022604480df0325083e12282290021078612891d70039060e2818bde829b06ac0d282a88297053400c872d0295053603587330295013e296804e81fb199433181ab0476020c21240eb8c261c4448588c91816069424c83d300d6395c48687a51202306c4848d370e9e042c1ee823904ea0a9480340398dfe00e2047c3ed018e1f6443d403981d603f4035808f147a00d45228039147e032c57b89011836242458e8a410bea24f462f85df0a7e045e2a6821a81fb01ac0478a3d01fa153429f40fd811e28f401a8a45007228fc0658af7121a1e9448588c9148224f406a817b0306303206ac68f0d1a03fc33886cf01a903ae03580cb006a291401c8a3f15ee240460d808f147a00ac29f40bb95ee242c4648909163a17d481a852b11a60eac14d83eb01c221cc05d827881c30fac43a887b026a084c070408f978600d45228ca7007300d401c40618d2e2dfa01cc00500722f0c51e40438b9e175431b8962804312647d086db058600841ef80430aa604343d6806102ca06b422b923680c316a44d5804f8a6207e2010c4990db6) (ReplayFast.packedGroup 6 0x3c42968531115a017c42681b48163004c0008c91001600e4035800f0e1a240c4848901121624345f38b1d161623243d280b100fe02fc5498a990ce2181c37f8a95129a090406a80d31405035606c81ad01aa169c2ef86d504e503662d185a102fe125c0a640d5835a06a42d380e3028e11941fa40bf801e0004009807f0e1a240460d806b017e34440698a08817f000464880cf0076003c38680bf1202306c058801300fe0354005870d1202306c000806b12062f9c920802b121623245858909163a015206ac0d324a1033e37f8000817f003c005870d1202306c000806b016200e4009807f12062f9c2008c9112ca2b0c6b886ff159a2da405f80d3141d02c6007800b0e1a242458e8001192200e4035810300fe15342a9854f1526146c37f8a950252181c3868671129a029e07f890d0f4a242c46482790cde0a7c15c81ab066e1d247f9407f9f3201aa009c001192201ac007812f002605dc08c804102f2040409c81cd05c6126403f4013814e002c0078001192204bc385890317ce49040358f990e66004c5368a93158604740754013814e002c0078001192204bc385890317ce49040358f990e66242c4648909110634dc01c8d710026299c54c8e5719ae302c29881a501061bfc54a82910041004e385890317ce35c448588c91202306c5858909163a3244035873b0056007c05880130dfe29bc02ac5b501e6035402a40b194e6395c10640a78016003c0008c91025e1c2c4818be7248201ac7cc890b119224244418d370072040c28d854d0aa6029c5338d71093216a40d586ff152a00841ec8290802701ac385890b1192240460d802b0216242469b811d0025007e0d585311789004e60580eb07ba05ec07e40018002007c0588ac90016292c5318329037e240c5f382e1016a004c27584ca8027002c5258a630652003c0df890317ce0b8405a8d71121a1e9448588c900261b348ae822b157a2a7c39b8e95065225c425c873b0996140c50a81ad1e060cc40288d5b06be15541f840b18162007c0a140b1800202c4275800b003e132c05a87310e0628cc52b874b14b20c9c1b940b18e5e002c007870d121a1e9448588c91202306c4818be7003e000425c873b008a0f345b98f950e62294452b874b09b205546b8832701ce01445d682e1033e06b462480b5041227f2022c731249d007e00f80011f063e3a00fc00f008a2b240df890b11921fa44808c1b12062f9c55e80010162007a05fc90b119206b475f81a9053a169a058c15f153e034c903401f953e003c55e89710016292c25c873b003e034c50a81ad01e235c46378050808b003c022808d8e5e00c2022c14b0e5e0004007800b0062034c04684eb008a3cb2046c00f000200c400f800f0e1a240460d8b0b171a1cb454b836909ae16d41408759051e01cc239807b1d0d00c63a18175005f1d2c00e8f80803f002c3a58f81078a091a000c00b001e0004018802f149600645318ac914f20ca40df860d1206242c6f88be7119235c439b8abd12e2292c25c873b011a007c50a854b035a02fc028402f8e5e00ba046cf291cb63cfc0f0402f8062050c00580310002007c0728245038e0f3414c827b0e96058c01740318002002c007873b0062023452581b30162006455e8a79035a1c3448588c9026e2404585890317ce004c3668ac912e235c43818ad304823afc06780e301da06d2067c5530eae047a058c7330061023639780318002002c00784b90e76007c2a58245041e02340188adb149600644b881b315922af453c870d198206b4306890b119219ac0288f3302ce37c2018c00f0002002c00f8245041e0234018814a811b1d0c137817505a601c60f28f8e8063002c0078001003e152c25c873b079e06f4396896114e22b0430682771206242c4868be711921e946b8815500a209f479480b50e960c9c01840518b463bf4152401f80a2093c12884ef1df23cfc26740018002007c167872f003f00040728001009e003c00587430e960c9c00f83511b060a341498071099e131c05a81150242048c32b86dd04ae321c8ad804910be28ca000c04f001e00043a58f81003a023404ec72f0031023600e870d1202306c0468abd14f22a7c0af816115a61a948f08e01044e481c79f80cf099d0236397801d83ca0074029c28b029e0a62000c14b00a62b6c399805315b6002c525800f0e1a240c5648a790cd62a7c55e8971121623244808c1b17ce12e43a583271f02113417080b50996133c08a8f3f020a0944000854b1e6a3ccc76882b080a71cbc005800f0e1a240402780530e96023426584cf022a3cfc0eb8c7b04a206240a7815109c20dac058812b21aa189409a408d801e014c3a58f8106920c9c0278743001602d406c81411e7e075c63d8251029e033c046801106d612143868901006217c409e809c828303642638123024202d43868901006217c404e8c530dd61b8c2308f65049a033c09ed0d5026b08742f740d9822a3be40eb84c680a705240eb84cf098e036408a404f801e063a018cdf1079d007e0b9816d099e3cfc00e400f97862f1c0278053001e002c0188a4b1e8e034c27f800b2082060c26380b501b201bc1dd874b0526033c1938d831be217c401d8375003d034e0c18f8e80a72f1c029804f801e00640a5804f028501c679f865a80a7003c27f800b0e960c9c0388a4b14f2)))) (q (q (ReplayFast.packedGroup 6 0x2b8453c8ced12062e6430989091106002c00a803115a60f847ac89011836346c6228185121a1e945f389710baa173c0e7808b03ee292c02c8c550e96298c193808d005a0e32018c031055a2a7c0008a8d14f233b44808c1b0062061c48687a512062e6430989710b2e023412580c116c61d2c60083271496316c06d81f901e30e4c0d7839f0fe9030654f8a7919da240460d81870bb2242440e8d370c26192c1d185d51a42073c51880db059208dc11e82a1080a09d436d4031800229e4676890d0f4a00c485f8621018100c654f8001151a29e4676890d0f4a184c4b8808d049603245b1874b064e3f5c1c680db006207e2064c3a31a4203060648a30808f003c012c1e52365005607580150b2e298c0008ac9151a2b8453c873b004900b606d81f8804b1cdc3098ced12062e640124015800203ac0608ac9151a2b8453c800b005a00542ec80f1008e0004546861316c6054c2698ced12022c2c4b88c0106ca0d9c5258279244e02f43ed880f01ee2e0417d81c103be0862023c0f1000203045648a8d14f233b448687a51202306c4818b990c2625c42cb8a9f04b62d8c0c380471c423004525867118b6036c06881f90ff62e040d782dd072503c600080c1159229e407e80f0802b2b245708a7919da242458e861315a6177c00a86710cde2e041ed81cf0382054c05a80230446292a07ec001151a184c5b1815309a633b44808b0b12e2355c6008a4b05f209e491387db01ee2e0416e840e81e300040608ac9151a29e467689031732184c4b88597153e096c5b180471c423004525867118b603443fd8b8105ba3f5c01881ae805b00040608ac9151a29e46768909110625c493880f10ce219bc01680f58c262d8a078ca79000203040008a8d159233b4484888312022c2c078870315a637441c140f195922a3467689091106184c54f8b6301e22b4c1f0838281e333b4484888324e2240460d8b0b0c96176402380ed882a373c13a404792e2165c39d804680e31aec35c807104860042075c00b01c7025c05640df83f219c406ac3d50db5009621383b1168a2e045b185470ce2009414a406f80e2341c03740718d761ae4008814f00e20772056c7310159026e2b380f5196901be12881e503f63e04037823f0292021204bc72f011b099c3a5827103ca3e02040c72f00e2003a034c42d1b9e0156040869e8017002c07240459cb2292a018c56302f632d2005c00b0295003e11782508017002c000800f15b60114560872f00610116000800f150a01a45388adb12c2165c39d8045148601643978046808b00040078a8503fe29c2007c00b0002003c3998031845e1d2c128824f1f020c648bc814f044a09343818011047e0dc404585ce801f01a432f90928017052c60080010016292c56d873315b62b8453c86130e1a242469b8883001e2a7c54689710b2e1cec386890d0f4a2404585861300b210b4331866500c6020c0fa87f7188606ba007ca9f14f20f74248840707460662005c00b2172184c417400b8e5e002c7aa91bf0e12242458e872d14e23044565400b80160004384890317ce30042cb873b079e1cb44b08a7115aa2a1402c874b064e3e045d6844d039e17542e883a30c42234c5148d7303e9002e2cb80010e7630040a5812f0e12240c5f3909120a21cbc3969241158229c456a8a85186a011a000c00b000200c40228c91001e0f240a580430cae1a047458180801f00c4005800f0002011464886ff0e02019c08c813902f2032c08081cd188a22944548be71106037c69a83a30baa073c17384ce808b00c400c8143001e0114018808d003101160a58031801600c401c8001008a01541e48e8b1922175404d8075039e1c2c481890917ce207462a87f880ab0114018809701aa0154380883b0e16240460d806b0e6e106452c40d5806200d402280d300d5025e01880d500d5015e24b832a80ab1bfc01840458062002c0228000809f1a046084045812e00e2018c001009e34ac02b817d00ae00c4000804f00161c34481804517ce298c8ae8c550c623902022c00b001e015401880570002013c3a580e3008a36444808b0b22f603ac122820f04521cc4072829909620abc378863114320ab45a140eb9b220c9c127825102da26ec0378c1309ce0a4c277820b0ba20ab464385f105b227f2022c70d120624244808be7163a2c2c60d8b73008a1cc452c8a4d14a218046088f350d3607f2071c00f056903560078f9880af00c404b8000806300c400583cc8063002c525872f001e002c01883ce80ab00040278e81039e015c06a80550222108a06ac0011a2e3e3a02bc001009e345c0058a4b1f1e1cbc02ac61b20d23a0468b8e8b0e9612dc149805702da0a9c29286a5049e13840e585ee80270d7c7b540018002015400982d480ab0004035801300aa033e39b8a5680ab000438080130016033c0078001007201ac38681e9121224044858b1d119200d401d8f9901a61cdc60d8b0b00d6294452c854d00aa00aa069c73714b9004e0008701002502ce0a685a90b4e14c405940bf82522c8412040b381060aea058c7331595004e00780011922004c05881010dfe0104033803b039a324409c8671001e05e403581770166042c6a588ad114e1a3c346884d118a16d406c811f0a5a14c404140b3992204e4338817902ee01ac1f480bf01a602ca05fccb91936) (q (ReplayFast.packedGroup 6 0x34fc0328359011a1d2c7c0834b078e01b400b8126807b011c037804f007901be016800f001618dc0278adb0e6608bc127814902d2173a027d0b9008e002c01684f1218a2bc44808b8d161602e2023c703005900f65708ad3146209943bb402d805a00de00c80ad0032025c0a5402d801e002c0168037007a1c34481890117ce2c2c022861f0c6e021a022ca63026601142e8403d815a00de007802d0c96171400584010b2e000439d808d1802005401b8ad3151a2b8454f85fb15e2240c4848901173234dc5858c1b085a09045b480ff111e23940218681007a19fc24d924c8087195c3d58042806f025c016c0e5005a25c456d8ae1153e1c344848901163a2c2c60d80150a662b4c2fd8ce90bc22dbc34c821b0e66165c2da8260805b000400a91bf218a42e42fd8af11212240458e8b8d16163d5406681f30db215943aa81ea802b003c005874b040e38da007c00f005a0062007c00f008e298c005801505521c2c4808b0b12122c742788c8101ce00dc3818ad30bbe0f5c2738737045d00de00a82a90e16003c156890d0f4a401c01b4047815a003e0078ac9009e2b4c00a8001151a25c4154870b12122c744818be7006e165c09480470ce230045258c3500de0d5c1b3810680df1c2c4848b1d0bbe36ac4818be707ca19bc0118ef4808f003c564801505521c2c4848b1d006e013c569812912e224343d289011616240c5f3868d008e0d5c1b3811b17a9011e0008a8d186a011a027c703002900de570802d815a003e00a8081001d005600a802d003200045648ae10c0e2a7c5468709121a1e944808c1b1616240c5cc85970e7600dc3e386710cde013a02cc46508ce3922027ca6312e20ab47fd8c8301e6020c04f87f70faa1cdc65b81f518ae031c25f4037805a2b2400a8037003200045708607153e2a34384890d0f4a240458589091a6e240c5cc800b0802165c00c860712e20ab47fd842d0cde037a01bc01900022b843038a9f151a1c2448687a51202306c5858903173233ac00c8971055a3fec2168dcf06ad0056000800b001e00b45708ac9006e00643038a9f151a1c244808c1b1616242458e8d3712062f9c5cc89710802165c00a8ad303a6177c36c81291b562dbc10d8671084e10b407d8261034602aa00ac30f003200045708607151a1c244808c1b121234dc481886717ce2e644678971001610042cb8015082a388402780df0abe1f1c724827901e611ac1f18c010fda0494525813b03b20b14373851c809f00540008a8d0a6e12fc60080c5149500de00c8607153e2a3438489011836240c6758c1b16162f9c5cc801912e200dc569868f085a03fc13c81a3008f300452540378c9617640768014805b02b401b81770202016460080471246211c46e802d0076013c033402d805a003a023c0cb000203e40208139001e002c397801500761cbc00a8067008e15941f48d4a808f05dc397801500ce10042cb873b00de211446d804680df24dc3978b9917ce19c461a8357058601bc47c88dd0db219bc0fa8b35046901be12e80d480b300dc09c800f0d1600b40334037801e192c39d8059180200dc4ac8a3f0e1a240c5cc8be7034600f4195804b866a0a145d6403d88ae08c201bcc0100b200f401b800f0b2e181c57b8903121224044868be71a6e2c745c68b0b0f4a01bc4a68a390e5e30d400a8a950bbe01c4238804a80e301c41b68eb70eb101c6038869d0ad222e413c40718c0e079c025406f971a2f9c5cc86070e5e24dc21380150002181c0f9800b0802165c0378a412036037c1868ffa80df181c61a80df0aca012a02cc03d006e003c000894904062a0453d8af71212240458e8b0b0e5e0054541804fa036011e36c81fc807b00dc007800b0d16300401e8047005a2afa023c6910d1610042cb873b0c0e2bdc481890d119e2e643d2872f0ea21d4c00a8a9512ba3b047fd86711c92109c06e809f0756403201ec001005a2a0a01bc00f0c96165c000873b12ca2a1c5618c01148a1c34481872f002a00ec087400f81ca414460080012122427c85c911f02961c344818b9917762f9c2cb873b0c0e19c433781910e5e07d464b80288017002c00780e3003100b6397801580de01c412182331a0e09a4008834b02920aca007c00b000203ac5708a7919da240c5f38015005a003c023874b0e060ab4569832714f22a341a38f811496076c50a80371b4a175201bc4f322f20f0432a92291bbe358c01e8037090e139a023c02d002a03ac5708a7919da240c5f383a30baa173c0e78703011607dc018c9751495003e016800b002a03ac5708a7900621d2c3818ad3009e298c39b8001001e08bc023824f22f205b40e1404f80022a34676890d0f4a184c3a5832712022c2c4b88597011a03d41a3824b1496076c1c6838f058e03443fd8cb705f100c600a80eb15c229e430983a30baa173c0e78031011607dc360403199da24343d280c8805b005400080eb151a2b8453c8ced121a1e944808c1b1212220c4818b990c2625c40058597153e00c45698c451a360f840c28f59005a013c12d8b63080e102c08484910e9607e419380f0809f00b400080eb151a2a7c53c8ae119da240460d800b002a00c45698909163a25c41d282ad05120232016c0eb153e00045708a7919da184c484800b002a00c45698b1d005a45e40278654805b03ac54f8001151a) (ReplayFast.packedGroup 6 0x7400c402380320054001800b00021cec011801d8e6e0072011c09d0c961b343978971151a2af45648a4b037e40d4295803f1206031401488d3066a0ecc106401d80323004211401b8e5e0066017819b002a000c00c802f003a006c64386310e622e9c022401b80160ab4001864b002a1b340008a631282293c52a8a330e1a240c480890b121a2e645f38b8d1616306c46487a5204a30d47f482f9004629443818a591dda090410a8a19003618c43ac90bf0d361004003816f053a10ba00dc70d121a1e9400d401d8e8604cc0128ce08033007400c8143005f00540178002806311d4050401d8006192c00a86cd0016000439d801d12e22a3455e8ac90e1a240c4868b990f4a00c41568a63050600f4711820c807b06ac196838e80631c344818be7173200fc4b8864b0e760c3c6008a4b1e1e35c44018427015d0076001864b002a1b3400580010e7600c400e82ad21da1c3448687a512062e640168f950e62295c0268a32803b0da400581bd0006005402180310c961b3439d803d003a011a026ce2305063c3c106401d80060054029870d121a1e944808c1b16162e3432586cd00462d0c17c824100361d64340827b1c0208fc00e8f81063e0acc3c7401b8ab6157406b807b0fc220d400d81ad0b363cac66140478e1a24343d2890317ce2e640168abf1482388c7879025041900f600581bd000600540298043000200c4386890d0f4a242c464890118362c2c5c6802d0d9a1cec5418a3705f22d0c1418241057200f402880730eb206940d684d70d021a6c0a2827b1c02028a01ec90d0f4a152c2ad85570aba00f406b844d1d7e1f847c080f703ba02140fd80a28087002c386890118362c2c5c680150006010c156864b0d9a3e5439880230e062942021c003002a1a9432a81e504f6014c0d38e011f020c7c5e9823e8063005460082ad0002002c366803121da0b6c39d8f950e62295c4a08a590e1a3bb42fa8901121624345878b8d11921e9410b8427050600f43ac8ce70d360534032403d8ab615740274031802a000c35280250ca9000e001814a800f14e40dd40038006044c399800381ca000c00580150d9a2b6c55a83690e1a24045c68b0b1836008c54b890317ce001c3818acb1802290c02191a48047155c04d87591c9233ac6e7807300a9000e0118007002a002c3968abd0e1a240c5cc803105ca292c787809901ca134c569870d12022c2c1208909163a240c5f38971007a010c518860304da3bb46b98cd106ce1a5c08f810d02de06343ef8cc1000603da021c1310c6230ac107819305660c9c16f81d71b8500f6569854b026228c4301826d19a2061423a826a80631c344818be7002a001c74081cf05ca00c2011c0012339001e003814a801b222c24e40078e1a242c4648001007a2a340058abd15922b6c4b880150d9a010c67382e51496001c56985f50cd219ac0578083106a0034023805f142a28c448687a512122c7436686990596319408f869700c22e2c6d58a7907ae0f9431e84f7009a008c0d0842a80bf242c3f4890317ce2e64061815303d90036546890312e2242c4648ce70cd219ac4808c1b12122c745f38b990d9a2a7c6228249053a169c0d2815a800f1c0c01e82e51496002c0008a8d157a242c464804319ce240460d890317322b2456d8971153e388c39a8e4914c6001c2f881f10c1a29e40ab800d03b20c42006c90317ce35c402f808307ae240448687a518362c2c00a80fb07c6047c1cf8dc705ee0e341028327067a17bc04481b10dc61d32003ca8d1592240c5cc8e2312162324673897117ce2a7c6b8805f10e6392465a85d91202306c4678157001a001c0ec82c517062d5425d83ed00f20c6a006ca9f01e625c44818be71ae2020c02f890d0f4a240460d8b0b17322a3407d802707c6096c5c1811f073e0b7400682f6808724343d28909163a240c5cc8001007a2a340058abd15922b6c4b880150d9a010c56985f50cd2039460083cf1e1e19ac05b80af008e20d434c82cb18ca03fc34b84711715019604880af20cd011e4818b991c46242c4648909103a3c3c1b781df00ba027c0618b83175a22543d6804680871c0c021404789760bba021c03d00022a340058abd1592240c5cc8e2301ca24343d2890118362c2c5f38971153e055c2aa8c0101263c3c6b8805f010603fc0748dc705ee0e44108859b052d00f6021803d002a1b3400580011a161c344818901121624345cc8b8d161623243d280e5037a1cb4673896115820da45658e230eb20a0c140869b1dda02bc0234043807a1c0c2ec80150d9a1c344808b8d1616306c3968a9706d2135c3ac847300d100f6021803d002a1b340008d0b0aba156c3a88369223e1c344818901121a2e6458587a50e5a2584565828319ee0904711804f80f6011e0a688350035010e381803d0aae3d5201ec00b179100de32b865512c645e42ea402d83d224f200bcce700be14e478540158016063a007c5371e19002e5e38037002a00b41568703001602b45698eed1461002e00b80150016003c016870309e2000431b8c2b0e9617442e783271b2208840e783bd096e05c401e819d0086011c2fd8e791d85011e541837f1481010e5438a451ef2283a01ec04d0259005e005800f005a005400b8703026617c431b870b12022c2c0568086802f039400ac00f001600f400a8c010086))) (q (q (ReplayFast.packedGroup 5 0x1a0432a807d22f2117431b8f81063e0d6c00d401f827e00847bd863714c9002e3ee811f01ee3e32004c003006a00240208019000601ac00581790002003401c813900ce03e42958177017e003c00f88c3053605fc1ab401f81f2003c05f817717321ccc0148671166a12f41948279004e0744411821504be0712007c0c5066e3a9a004c00d0016000c000873b001200d4325803900d61c340168903121224044858b99163a2c2c46486ff0076007c007802315622b0c55f852b053605fc1208ea1009622cc0b780d90752092c10a854d01c2178a011c01f0e1a240c5cc8e21001e00ec48588c912122c745f38f991ae214ac14d805d1d4212f401988eb075619f40bf823513960d941088b0e803f00ec53f8a8115062a1c00f870d121a1e9448588c9035614c43de401f8e1a2404585824112062f9c6b8890b1192007c0bf80d90aa6029a00fc70d121623244818be71ae224045858241121a1e9422c851b003e01dc63286d70165007e041890b1192242469b814705221b6c2d3838907160ada00ec52b02fe12f42a6810b194630dc0038306801300340058003007201ac00087010e1a2404585890317320ebc5dd8f990e6600745608a970482002200ecf990e6614ac4b08ac1152e34946618ba51d421c342a680c507660eac0e8890b1c922eb446483351942027c02c900c801b003416b800280374464541400d80061c04001806b003a003400d86ff178600d42e28c01026617c438489031202242c4338b0b183623247cc852b0152234c1d182fd0baa10c40fb808b209e1004085802b194215345e2839702f6029420b851d02ba0edc39b813b0fe621c200ec0030e02000400186ff15062f0c01a8a8715e2240460d8b0b14fe25240358a7b02162da41f381ef1802293a00dc0e5002a006400d800d000601ac1a38c93206a1c3405a8909044620740e781f701621ccc56a8a290bf63f4a00dc001150a084c001400d800601ac60080cf1802002c00182db0002007400d800300d600d47cc87010e1a242c46489031732240460d8909163a007c2ec800c803f2e6425e83ab097e3494069817f065e3444085802b003e03cc047401d9802002c001806b0002006c2958f9880370e64035400d807612f41d584bf1776388460d8d250036003454c817f0ce202ec14f8b8a801b306c2a68d110216328400f8b6f1da2045c0638c5f0fae1b3c006401b9a4a2b3454a817f0ce21534085818b002d006637f8002802b002c03f800280172f0c001c019013a0074001802300320054005800100362a3455e8a4b0e1a14ac4818b9917ce12f41d185d50b9e073c317863105be00dc1938744803b) (ReplayFast.packedGroup 4 0x14ac007813902ee0c3c64b8ea7017a002442c88a511860a6c0bf801100b60b1c031838d06ca03a43f7886902761c0402d806b0a5605fc325859702ee04040e68ca109ae1bfc033914d07ce075421982df04761472004c0030002001c07c8009001a00e45cc8be7097a39c416f4011800e000c035800101f214ac004864b001a00e400785c50e761c040bb810100ae3282005c14b000f001c6488002800f00340018039002a1c344818b9900d6006c29584bd0746242c464829b1c862f9c787924112022c2c4848b1d003200242e285d500ea073c16f8335000e002c295817f066a40d405e829b0482051c0b78ca10b5236ac1c3814480171c3448588c90a5605fc4818b99097a40d405e8e431202306c585801d0016115c04140078006003401c80150e1a240c5f38009173201ac00d852b097a0e8c00c9241003e17540e782df066a0c9c62a80750c9640d405e890b11920a6c78789011616242458e874f159a29741208b1f000e36ac1318463012a0042003c031000e168c2d084690299007e3868903173214ac25e890b11920a6c7878901161603bc0bf80b10e660904025845711a1006e0048001000601ac0068039003200543868903121234dc58e890b11922f9c9208a830e662a140f18a8711061cdc5278c97175a073c2ea85d1003e)) (q (ReplayFast.packedGroup 1 0x2c024832906ba3a9c0048e9b108a21644618c811d2a004c1c6817f021a03fc16387df002e1534795400b8016000c006803900d6000400380f9002a) (ReplayFast.packedGroup 0 0x5000600d40038139000601ac00080f902ee003401c80150a56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h27 h28 h32 h44 h54 h58 h59 h61 h64 h91 h110 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3479,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,Z4021,Z896,Z896⟩,Z1799,Z2655⟩,⟨⟨(R u71 Z303 71),Z3654,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4116,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u71 Z1999 71),Z2806⟩,⟨⟨(R Z525 u91 91),Z3858,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1416,Z2263,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u7 Z697 7),Z3947,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1585 u91 91) u96 96),Z2419,Z3307⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3515,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z4039,Z937,Z937⟩,Z1842,Z2677⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3715,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1127 7),Z4132,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z2040,Z2830⟩,⟨⟨Z568,Z3882,Z568,Z568⟩,(R Z1478 u125 125),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3098⟩,⟨⟨(R u32 Z745 32),Z3967,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2456 u44 44) u64 64),Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3570,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z984,Z4057,Z984,Z984⟩,Z1889,Z2694⟩,⟨⟨Z434,Z3758,Z434,Z434⟩,⟨(R u32 Z1168 32),Z4148,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2853⟩,⟨⟨Z609,Z3911,Z609,Z609⟩,Z1506,Z2345,(R u54 Z3178 54)⟩,⟨⟨(R u1 Z795 1),Z3983,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1725,Z2486,Z3384⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3620,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,Z4088,Z1032,Z1032⟩,(R (R Z1952 u110 110) u118 118),(R u54 Z2755 54)⟩,⟨⟨Z469,Z3791,Z469,Z469⟩,⟨(R (R (R Z1292 u25 25) u28 28) u58 58),Z4164,(R (R (R Z1292 u25 25) u28 28) u58 58),(R (R (R Z1292 u25 25) u28 28) u58 58)⟩,Z2201,Z2892⟩,⟨⟨(R u6 Z648 6),Z3929,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1537 32),Z2394,Z3245⟩,⟨⟨Z863,Z4003,Z863,Z863⟩,Z1754,(R (R Z2616 u49 49) u59 59),Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3491,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z4025,Z902,Z902⟩,(R Z1821 u44 44),Z2659⟩,⟨⟨(R u71 Z311 71),Z3661,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4120,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u71 Z2004 71),Z2810⟩,⟨⟨Z529,Z3862,Z529,Z529⟩,(R (R Z1423 u91 91) u96 96),Z2267,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3955,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1595 32),Z2424,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3524,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z950 u91 91),Z4043,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1848,Z2682⟩,⟨⟨(R u1 Z379 1),Z3721,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z4136,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z2048,Z2835⟩,⟨⟨Z573,Z3896,Z573,Z573⟩,(R u32 Z1482 32),(R (R Z2328 u105 105) u125 125),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z752,Z3971,Z752,Z752⟩,Z1698,(R (R Z2461 u44 44) u64 64),Z3351⟩⟩,⟨⟨⟨Z163,Z3577,Z163,Z163⟩,⟨Z995,Z4061,Z995,Z995⟩,(R Z1900 u69 69),Z2699⟩,⟨⟨Z443,Z3762,Z443,Z443⟩,⟨(R u32 Z1181 32),Z4152,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R (R Z2165 u105 105) u110 110),Z2857⟩,⟨⟨Z616,Z3917,Z616,Z616⟩,Z1516,Z2354,(R (R (R Z3208 u110 110) u118 118) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3991,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1733,(R u54 Z2560 54),Z3390⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3627,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z4104,Z1039,Z1039⟩,(R u7 Z1968 7),(R u54 Z2759 54)⟩,⟨⟨(R u27 Z477 27),Z3816,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1307,Z2250,Z2904⟩,⟨⟨(R u70 Z661 70),Z3933,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 (R u27 Z1541 27) 32),Z2404,(R u123 Z3256 123)⟩,⟨⟨Z873,Z4007,Z873,Z873⟩,Z1763,(R u123 Z2625 123),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z909 27),Z4029,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1828,Z2663⟩,⟨⟨Z315,Z3690,Z315,Z315⟩,⟨(R u70 Z1097 70),Z4124,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z2017,Z2814⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3866,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u61 Z1437 61),Z2271,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3959,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2430,Z3319⟩⟩,⟨⟨⟨Z88,Z3547,Z88,Z88⟩,⟨Z958,Z4047,Z958,Z958⟩,Z1852,Z2686⟩,⟨⟨(R u65 Z405 65),Z3735,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z4140,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z2059,Z2839⟩,⟨⟨Z577,Z3901,Z577,Z577⟩,Z1487,Z2333,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z766,Z3975,Z766,Z766⟩,Z1707,Z2471,Z3359⟩⟩,⟨⟨⟨Z189,Z3593,Z189,Z189⟩,⟨Z1000,Z4080,Z1000,Z1000⟩,(R u6 Z1920 6),(R u61 Z2715 61)⟩,⟨⟨Z453,Z3778,Z453,Z453⟩,⟨Z1196,Z4156,Z1196,Z1196⟩,(R (R Z2169 u110 110) u122 122),(R u54 Z2863 54)⟩,⟨⟨Z625,Z3921,Z625,Z625⟩,(R Z1528 u96 96),Z2385,(R u61 Z3225 61)⟩,⟨⟨Z847,Z3995,Z847,Z847⟩,Z1743,(R (R (R Z2589 u113 113) u118 118) u122 122),Z3412⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3641,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,Z4108,Z1048,Z1048⟩,(R u7 Z1976 7),(R u54 Z2766 54)⟩,⟨⟨(R u27 Z484 27),Z3824,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1319 u89 89) u122 122),Z2254,(R Z2908 u118 118)⟩,⟨⟨(R u70 Z673 70),Z3937,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1552 27),Z2410,Z3292⟩,⟨⟨Z880,Z4011,Z880,Z880⟩,Z1773,Z2647,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z4034,Z921,Z921⟩,Z1838,Z2667⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3708,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),Z4128,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z2028,Z2819⟩,⟨⟨Z561,Z3871,Z561,Z561⟩,Z1462,Z2276,(R u123 Z3086 123)⟩,⟨⟨(R u71 Z730 71),Z3963,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1661 u41 41) u49 49),Z2437,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3564,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z975 u28 28),Z4053,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1881,Z2690⟩,⟨⟨Z427,Z3750,Z427,Z427⟩,⟨(R u71 Z1155 71),Z4144,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z2117,Z2844⟩,⟨⟨Z587,Z3905,Z587,Z587⟩,(R u32 Z1494 32),Z2340,(R u61 Z3129 61)⟩,⟨⟨(R Z789 u96 96),Z3979,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1720,(R Z2482 u110 110),Z3376⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3615,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4084,Z1004,Z1004⟩,(R u54 (R u6 Z1925 6) 54),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z460,Z3784,Z460,Z460⟩,⟨(R Z1215 u96 96),Z4160,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2878⟩,⟨⟨Z633,Z3925,Z633,Z633⟩,(R Z1533 u96 96),Z2389,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z854,Z3999,Z854,Z854⟩,Z1748,Z2594,Z3420⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3647,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z4112,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u71 Z1991 71),(R u54 Z2771 54)⟩,⟨⟨Z501,Z3828,Z501,Z501⟩,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),Z2259,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u7 Z688 7),Z3942,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1581 u91 91) u96 96),Z2414,Z3298⟩,⟨⟨Z889,Z4015,Z889,Z889⟩,Z1795,Z2651,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3486,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z4022,Z897,Z897⟩,Z1803,Z2656⟩,⟨⟨(R u71 Z308 71),Z3656,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),Z4117,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u71 Z2000 71),Z2807⟩,⟨⟨(R Z526 u91 91),Z3859,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1417,Z2264,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u7 Z703 7),Z3948,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1586 u91 91),Z2420,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3517,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z945 u91 91),Z4040,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1845,Z2679⟩,⟨⟨Z368,Z3716,Z368,Z368⟩,⟨(R u7 Z1129 7),Z4133,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z2042,Z2832⟩,⟨⟨Z569,Z3883,Z569,Z569⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z3104 u122 122)⟩,⟨⟨Z746,Z3968,Z746,Z746⟩,Z1693,(R (R Z2458 u44 44) u64 64),Z3337⟩⟩,⟨⟨⟨Z141,Z3572,Z141,Z141⟩,⟨Z990,Z4058,Z990,Z990⟩,Z1890,Z2695⟩,⟨⟨Z437,Z3759,Z437,Z437⟩,⟨(R u32 Z1172 32),Z4149,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R (R Z2143 u44 44) u58 58),Z2854⟩,⟨⟨Z610,Z3912,Z610,Z610⟩,Z1512,Z2346,(R (R (R (R Z3205 u110 110) u118 118) u122 122) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3984,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1727,(R Z2487 u110 110),Z3385⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3621,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,Z4089,Z1034,Z1034⟩,Z1958,(R u54 Z2756 54)⟩,⟨⟨Z472,Z3792,Z472,Z472⟩,⟨(R (R (R Z1293 u25 25) u28 28) u58 58),Z4165,(R (R (R Z1293 u25 25) u28 28) u58 58),(R (R (R Z1293 u25 25) u28 28) u58 58)⟩,(R u123 Z2202 123),Z2894⟩,⟨⟨(R u6 Z650 6),Z3930,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1538 32),Z2395,Z3247⟩,⟨⟨Z866,Z4004,Z866,Z866⟩,Z1757,(R (R Z2618 u49 49) u59 59),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z903 27),Z4026,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1823 u44 44),Z2660⟩,⟨⟨(R u71 Z312 71),Z3663,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4121,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z2005,Z2811⟩,⟨⟨Z532,Z3863,Z532,Z532⟩,(R (R Z1424 u91 91) u96 96),Z2268,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3956,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1601 32),Z2425,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3540,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z4044,Z951,Z951⟩,Z1849,Z2683⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3722,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1142 71),Z4137,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2049,Z2836⟩,⟨⟨Z574,Z3897,Z574,Z574⟩,(R u32 Z1483 32),Z2330,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u32 Z755 32),Z3972,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1701,Z2466,Z3352⟩⟩,⟨⟨⟨Z164,Z3578,Z164,Z164⟩,⟨Z996,Z4062,Z996,Z996⟩,(R Z1901 u69 69),Z2700⟩,⟨⟨Z448,Z3763,Z448,Z448⟩,⟨Z1186,Z4153,Z1186,Z1186⟩,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2858⟩,⟨⟨Z618,Z3918,Z618,Z618⟩,Z1517,Z2382,(R (R (R (R Z3209 u110 110) u118 118) u122 122) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3992,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1736,(R (R Z2565 u49 49) u58 58),Z3403⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3629,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z4105,Z1041,Z1041⟩,(R u7 Z1971 7),(R u54 Z2760 54)⟩,⟨⟨Z478,Z3817,Z478,Z478⟩,Z1312,Z2251,Z2905⟩,⟨⟨(R u70 Z664 70),Z3934,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1543 32),Z2406,Z3257⟩,⟨⟨Z875,Z4008,Z875,Z875⟩,Z1768,(R u123 Z2629 123),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z4030,Z911,Z911⟩,Z1831,Z2664⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3692,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z4125,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z2019,Z2815⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3867,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1449 u25 25),Z2272,(R u123 Z3083 123)⟩,⟨⟨(R u71 Z726 71),Z3960,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2431,Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3548,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z963,Z4049,Z963,Z963⟩,(R Z1875 u5 5),Z2687⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3743,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1150 71),Z4141,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2060,Z2840⟩,⟨⟨Z578,Z3902,Z578,Z578⟩,Z1488,Z2334,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z769,Z3976,Z769,Z769⟩,Z1710,Z2478,Z3372⟩⟩,⟨⟨⟨Z190,Z3602,Z190,Z190⟩,⟨Z1001,Z4081,Z1001,Z1001⟩,(R u54 (R u6 Z1921 6) 54),Z2742⟩,⟨⟨Z454,Z3780,Z454,Z454⟩,⟨Z1202,Z4157,Z1202,Z1202⟩,Z2170,Z2866⟩,⟨⟨(R Z627 u69 69),Z3922,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1529 u96 96),Z2386,(R u61 Z3226 61)⟩,⟨⟨Z849,Z3996,Z849,Z849⟩,Z1744,(R (R Z2591 u113 113) u122 122),Z3413⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3642,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z4109,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u7 Z1977 7),(R u54 Z2767 54)⟩,⟨⟨(R u27 Z490 27),Z3825,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1320 u89 89) u122 122),Z2256,(R Z2909 u118 118)⟩,⟨⟨(R u70 Z676 70),Z3938,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u27 Z1553 27),Z2411,Z3293⟩,⟨⟨Z882,Z4012,Z882,Z882⟩,Z1774,Z2648,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3510,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z4036,Z925,Z925⟩,Z1839,Z2674⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3710,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4129,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z2033,Z2823⟩,⟨⟨Z562,Z3875,Z562,Z562⟩,Z1468,(R u61 Z2279 61),(R u123 Z3087 123)⟩,⟨⟨(R u71 Z732 71),Z3964,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1670 65),Z2439,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3566,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z976 u28 28),Z4054,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1883,Z2691⟩,⟨⟨Z428,Z3754,Z428,Z428⟩,⟨(R u71 Z1156 71),Z4145,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2135,Z2845⟩,⟨⟨(R Z601 u5 5),Z3906,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1496 32),Z2341,Z3158⟩,⟨⟨(R Z790 u96 96),Z3980,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1721,(R Z2483 u110 110),Z3378⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3616,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1011,Z4085,Z1011,Z1011⟩,(R u70 Z1935 70),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z463,Z3786,Z463,Z463⟩,⟨Z1269,Z4161,Z1269,Z1269⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z2884 u64 64)⟩,⟨⟨(R u6 Z635 6),Z3926,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1534,Z2390,(R u123 Z3242 123)⟩,⟨⟨Z856,Z4000,Z856,Z856⟩,Z1749,Z2604,Z3422⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3651,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z4113,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u71 Z1993 71),(R u54 Z2776 54)⟩,⟨⟨Z504,Z3829,Z504,Z504⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z2260,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u7 Z691 7),Z3943,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1582 u91 91) u96 96),Z2415,Z3301⟩,⟨⟨Z892,Z4016,Z892,Z892⟩,Z1796,Z2652,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z4023,Z898,Z898⟩,Z1812,Z2657⟩,⟨⟨(R u71 Z309 71),Z3658,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4118,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u71 Z2002 71),Z2808⟩,⟨⟨Z527,Z3860,Z527,Z527⟩,Z1421,Z2265,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨(R u7 Z704 7),Z3951,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1589 32),Z2421,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3519,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z948 u91 91),Z4041,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1846,Z2680⟩,⟨⟨(R u1 Z370 1),Z3718,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1130 7),Z4134,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2043,Z2833⟩,⟨⟨Z570,Z3885,Z570,Z570⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2326 u110 110) u125 125),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u32 Z749 32),Z3969,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1695,(R Z2459 u64 64),Z3339⟩⟩,⟨⟨⟨Z161,Z3574,Z161,Z161⟩,⟨Z992,Z4059,Z992,Z992⟩,Z1892,Z2697⟩,⟨⟨Z440,Z3760,Z440,Z440⟩,⟨(R u32 Z1174 32),Z4150,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z2158,Z2855⟩,⟨⟨Z612,Z3915,Z612,Z612⟩,Z1513,Z2348,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3987,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1730,Z2541,Z3386⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3623,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,Z4102,Z1035,Z1035⟩,(R u7 Z1965 7),(R u54 Z2757 54)⟩,⟨⟨Z473,Z3810,Z473,Z473⟩,⟨(R (R Z1294 u25 25) u58 58),Z4166,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u123 Z2215 123),Z2902⟩,⟨⟨(R u6 Z651 6),Z3931,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 (R u27 Z1539 27) 32),Z2399,(R u123 Z3254 123)⟩,⟨⟨Z868,Z4005,Z868,Z868⟩,Z1758,(R Z2619 u59 59),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z4027,Z905,Z905⟩,(R Z1824 u44 44),Z2661⟩,⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4122,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z2011,Z2812⟩,⟨⟨Z538,Z3864,Z538,Z538⟩,(R (R Z1426 u91 91) u96 96),Z2269,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3957,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2427,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3545,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z4045,Z952,Z952⟩,Z1850,Z2684⟩,⟨⟨(R u65 Z396 65),Z3724,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1144 71),Z4138,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2051,Z2837⟩,⟨⟨Z575,Z3898,Z575,Z575⟩,(R u32 Z1484 32),Z2331,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u32 Z758 32),Z3973,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1704,Z2467,Z3353⟩⟩,⟨⟨⟨Z187,Z3579,Z187,Z187⟩,⟨Z998,Z4078,Z998,Z998⟩,Z1905,(R u61 (R u54 Z2702 54) 61)⟩,⟨⟨Z450,Z3775,Z450,Z450⟩,⟨Z1190,Z4154,Z1190,Z1190⟩,(R (R Z2167 u105 105) u122 122),Z2859⟩,⟨⟨Z619,Z3919,Z619,Z619⟩,Z1525,Z2383,(R (R (R Z3210 u110 110) u118 118) u122 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3993,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1741,Z2583,Z3405⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3632,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z4106,Z1043,Z1043⟩,(R u7 Z1973 7),(R u54 Z2764 54)⟩,⟨⟨(R u27 Z480 27),Z3818,(R u27 Z480 27),(R u27 Z480 27)⟩,(R (R Z1317 u89 89) u122 122),Z2252,(R Z2906 u118 118)⟩,⟨⟨(R u70 Z667 70),Z3935,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1544 32),Z2408,(R Z3261 u125 125)⟩,⟨⟨Z876,Z4009,Z876,Z876⟩,Z1769,Z2630,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z913 27),Z4031,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1836,Z2665⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3696,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1105 u118 118),Z4126,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z2022,Z2817⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3868,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1456,Z2273,(R u123 Z3084 123)⟩,⟨⟨(R u71 Z727 71),Z3961,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1640,Z2433,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3550,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z972 u28 28),Z4051,(R Z972 u28 28),(R Z972 u28 28)⟩,(R Z1876 u5 5),Z2688⟩,⟨⟨Z421,Z3746,Z421,Z421⟩,⟨(R u71 Z1152 71),Z4142,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2061,Z2841⟩,⟨⟨Z579,Z3903,Z579,Z579⟩,(R u32 Z1492 32),Z2335,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z772,Z3977,Z772,Z772⟩,Z1715,Z2480,Z3373⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3613,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1002,Z4082,Z1002,Z1002⟩,(R u6 Z1923 6),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨Z457,Z3782,Z457,Z457⟩,⟨(R Z1210 u96 96),Z4158,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z2188,Z2869⟩,⟨⟨(R Z628 u69 69),Z3923,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1530 u96 96),Z2387,(R u61 Z3227 61)⟩,⟨⟨Z850,Z3997,Z850,Z850⟩,Z1745,(R (R (R Z2592 u113 113) u118 118) u122 122),Z3415⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3644,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),Z4110,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u7 Z1978 7),(R u54 Z2768 54)⟩,⟨⟨(R u27 Z493 27),Z3826,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1339 27),Z2257,Z2910⟩,⟨⟨(R Z682 u110 110),Z3940,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1575,Z2412,Z3295⟩,⟨⟨Z884,Z4013,Z884,Z884⟩,Z1780,Z2649,Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3512,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z4037,Z928,Z928⟩,Z1840,Z2675⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3712,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4130,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z2034,Z2824⟩,⟨⟨Z563,Z3880,Z563,Z563⟩,(R (R Z1476 u89 89) u125 125),(R Z2298 u41 41),(R u123 Z3088 123)⟩,⟨⟨Z735,Z3965,Z735,Z735⟩,(R u65 Z1673 65),Z2444,Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3568,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z977 u28 28),Z4055,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1884,Z2692⟩,⟨⟨Z431,Z3756,Z431,Z431⟩,⟨Z1158,Z4146,Z1158,Z1158⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2846⟩,⟨⟨(R Z602 u5 5),Z3907,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1497 32),Z2342,(R u61 (R u54 Z3166 54) 61)⟩,⟨⟨(R Z791 u96 96),Z3981,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1722,(R Z2484 u110 110),Z3380⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3618,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z4086,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u70 Z1938 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z466,Z3787,Z466,Z466⟩,⟨Z1286,Z4162,Z1286,Z1286⟩,(R (R Z2195 u44 44) u59 59),Z2890⟩,⟨⟨(R u6 Z644 6),Z3927,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 (R u27 Z1535 27) 32),Z2392,(R u123 Z3243 123)⟩,⟨⟨Z858,Z4001,Z858,Z858⟩,Z1751,Z2613,Z3424⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3652,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z4114,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u71 Z1994 71),(R u54 Z2777 54)⟩,⟨⟨Z507,Z3830,Z507,Z507⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2261,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u7 Z694 7),Z3944,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1583 u91 91) u96 96),Z2416,Z3302⟩,⟨⟨Z894,Z4018,Z894,Z894⟩,Z1797,Z2653,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3489,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z900 27),Z4024,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1820 u44 44),Z2658⟩,⟨⟨(R u71 Z310 71),Z3660,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4119,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u71 Z2003 71),Z2809⟩,⟨⟨Z528,Z3861,Z528,Z528⟩,(R (R Z1422 u91 91) u96 96),Z2266,Z3052⟩,⟨⟨(R u7 Z706 7),Z3952,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1590 32),Z2422,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3521,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z949 u91 91),Z4042,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1847,Z2681⟩,⟨⟨(R u1 Z373 1),Z3719,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1132,Z4135,Z1132,Z1132⟩,Z2045,Z2834⟩,⟨⟨Z572,Z3886,Z572,Z572⟩,Z1481,(R (R (R Z2327 u105 105) u110 110) u125 125),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u32 Z751 32),Z3970,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1696,(R (R Z2460 u44 44) u64 64),Z3341⟩⟩,⟨⟨⟨Z162,Z3575,Z162,Z162⟩,⟨Z994,Z4060,Z994,Z994⟩,Z1895,Z2698⟩,⟨⟨Z442,Z3761,Z442,Z442⟩,⟨(R u32 Z1178 32),Z4151,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2856⟩,⟨⟨Z613,Z3916,Z613,Z613⟩,Z1514,Z2353,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3988,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1731,(R u54 Z2554 54),Z3388⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3625,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1037,Z4103,Z1037,Z1037⟩,(R u7 Z1967 7),(R u54 Z2758 54)⟩,⟨⟨Z474,Z3811,Z474,Z474⟩,⟨(R (R Z1295 u28 28) u58 58),Z4167,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,(R Z2218 u105 105),Z2903⟩,⟨⟨(R u6 Z653 6),Z3932,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 (R u27 Z1540 27) 32),Z2401,(R u123 Z3255 123)⟩,⟨⟨Z872,Z4006,Z872,Z872⟩,Z1760,(R (R Z2620 u49 49) u59 59),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z907 27),Z4028,(R u27 Z907 27),(R u27 Z907 27)⟩,(R Z1825 u44 44),Z2662⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3689,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),Z4123,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z2016,Z2813⟩,⟨⟨(R Z548 u28 28),Z3865,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1428,Z2270,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3958,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2429,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3546,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z957,Z4046,Z957,Z957⟩,Z1851,Z2685⟩,⟨⟨(R u65 Z399 65),Z3733,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1146 71),Z4139,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2054,Z2838⟩,⟨⟨Z576,Z3900,Z576,Z576⟩,(R u32 Z1485 32),Z2332,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z761,Z3974,Z761,Z761⟩,Z1705,Z2469,Z3355⟩⟩,⟨⟨⟨Z188,Z3591,Z188,Z188⟩,⟨Z999,Z4079,Z999,Z999⟩,(R u6 Z1918 6),(R u61 Z2714 61)⟩,⟨⟨Z451,Z3776,Z451,Z451⟩,⟨Z1193,Z4155,Z1193,Z1193⟩,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u54 Z2862 54)⟩,⟨⟨Z622,Z3920,Z622,Z622⟩,Z1526,Z2384,Z3211⟩,⟨⟨Z845,Z3994,Z845,Z845⟩,Z1742,(R (R (R Z2588 u113 113) u118 118) u122 122),Z3410⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3633,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z4107,Z1045,Z1045⟩,(R u7 Z1974 7),(R u54 Z2765 54)⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,(R (R Z1318 u89 89) u122 122),Z2253,(R Z2907 u118 118)⟩,⟨⟨(R u70 Z670 70),Z3936,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1547 27),Z2409,Z3291⟩,⟨⟨Z878,Z4010,Z878,Z878⟩,Z1772,(R Z2643 u113 113),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z916 27),Z4032,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1837,Z2666⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3707,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z4127,Z1110,Z1110⟩,Z2025,Z2818⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3870,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1457,Z2274,(R u123 Z3085 123)⟩,⟨⟨(R u71 Z729 71),Z3962,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u1 Z1644 1),Z2435,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3563,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z973 u28 28),Z4052,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1880,Z2689⟩,⟨⟨Z424,Z3749,Z424,Z424⟩,⟨(R u71 Z1153 71),Z4143,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2062,Z2843⟩,⟨⟨Z580,Z3904,Z580,Z580⟩,(R u32 Z1493 32),Z2336,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R Z786 u96 96),Z3978,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1716,Z2481,Z3375⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3614,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1003,Z4083,Z1003,Z1003⟩,(R u54 (R u6 Z1924 6) 54),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨Z459,Z3783,Z459,Z459⟩,⟨(R Z1213 u96 96),Z4159,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u54 Z2875 54)⟩,⟨⟨(R Z631 u69 69),Z3924,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1531 u96 96),Z2388,Z3231⟩,⟨⟨Z852,Z3998,Z852,Z852⟩,Z1746,(R (R Z2593 u118 118) u122 122),Z3417⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3645,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z4111,Z1057,Z1057⟩,(R u71 Z1988 71),(R u54 Z2770 54)⟩,⟨⟨Z496,Z3827,Z496,Z496⟩,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),Z2258,(R Z2911 u118 118)⟩,⟨⟨Z686,Z3941,Z686,Z686⟩,Z1576,Z2413,Z3296⟩,⟨⟨Z886,Z4014,Z886,Z886⟩,Z1794,Z2650,Z3470⟩⟩⟩,⟨⟨⟨⟨Z35,Z3514,Z35,Z35⟩,⟨Z931,Z4038,Z931,Z931⟩,Z1841,Z2676⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3713,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4131,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z2035,Z2829⟩,⟨⟨Z566,Z3881,Z566,Z566⟩,(R (R Z1477 u89 89) u125 125),Z2317,Z3095⟩,⟨⟨Z739,Z3966,Z739,Z739⟩,(R u65 Z1679 65),Z2450,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3569,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,Z4056,Z981,Z981⟩,Z1886,Z2693⟩,⟨⟨Z433,Z3757,Z433,Z433⟩,⟨Z1163,Z4147,Z1163,Z1163⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2847⟩,⟨⟨(R Z604 u5 5),Z3908,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1500,Z2343,(R u61 (R u54 Z3167 54) 61)⟩,⟨⟨Z792,Z3982,Z792,Z792⟩,Z1724,(R Z2485 u110 110),Z3382⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3619,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1028 u5 5),Z4087,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u70 Z1944 70),(R u54 Z2754 54)⟩,⟨⟨Z468,Z3789,Z468,Z468⟩,⟨(R (R (R Z1291 u25 25) u28 28) u58 58),Z4163,(R (R (R Z1291 u25 25) u28 28) u58 58),(R (R (R Z1291 u25 25) u28 28) u58 58)⟩,(R (R Z2196 u41 41) u59 59),Z2891⟩,⟨⟨(R u6 Z647 6),Z3928,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1536 32),Z2393,(R u123 Z3244 123)⟩,⟨⟨Z860,Z4002,Z860,Z860⟩,Z1752,(R (R Z2615 u49 49) u59 59),Z3425⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3653,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z4115,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u71 Z1997 71),(R u54 Z2778 54)⟩,⟨⟨(R Z524 u91 91),Z3854,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1415,Z2262,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u7 Z695 7),Z3946,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1584 u96 96),Z2418,Z3304⟩,⟨⟨Z895,Z4020,Z895,Z895⟩,Z1798,Z2654,Z3477⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
