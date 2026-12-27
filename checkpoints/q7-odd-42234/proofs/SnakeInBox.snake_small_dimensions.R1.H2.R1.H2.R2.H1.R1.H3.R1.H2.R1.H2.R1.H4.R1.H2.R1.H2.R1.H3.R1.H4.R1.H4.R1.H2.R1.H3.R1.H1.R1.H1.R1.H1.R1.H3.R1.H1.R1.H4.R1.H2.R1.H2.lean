import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2458291 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424537) (lf 155653) (lf 155653)) (node (lf 100616656707747) (lf 126455112319016) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309487) (lf 1826911)) (node (node (lf 9961593105864873607174) (lf 3244363) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234853) (lf 128658296356966) (lf 7315234853) (lf 7315234853)) (lf 98531217785703672605851654) (lf 129757741859012)) (node (node (lf 100615985488019) (lf 3416479) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 15906480331) (lf 15906726117)) (node (node (lf 10671579287) (lf 14228185172) (lf 10671579287) (lf 10671579287)) (lf 101717107974313) (lf 12617996333166656897094) (lf 25502253148))) (node (node (node (lf 873787397950718084) (lf 3408169) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288670245) (lf 109963377180726) (lf 3288670245) (lf 3288670245)) (lf 4094107681) (lf 1144036915530088654)) (node (node (lf 1187977) (lf 3424599) (lf 1187977) (lf 1187977)) (lf 4228259887) (lf 48933166964805) (lf 130857387704486)) (node (node (lf 1269787) (lf 139269) (lf 1269787) (lf 1269787)) (lf 101716973625493) (lf 100949364644900102929465414) (lf 13503584176538450182190)) (node (node (lf 2617548835) (lf 1187864) (lf 2617548835) (lf 2617548835)) (lf 103916399648923) (lf 48934106603593) (lf 140203773386943))) (node (node (node (lf 1237127) (lf 3473717) (lf 1237127) (lf 1237127)) (node (lf 828759099802157192) (lf 136351925076026) (lf 828759099802157192) (lf 828759099802157192)) (lf 15235326147) (lf 1859683)) (node (node (lf 12013707411) (lf 3408231) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 972891882211819716) (lf 1621361843262521384)) (node (node (lf 1946378261) (lf 14227767301) (lf 1946378261) (lf 1946378261)) (lf 105015777091751) (lf 14027448525) (lf 140203773452495)) (node (node (lf 15235113123) (lf 1786001) (lf 15235113123) (lf 15235113123)) (lf 4094124085) (lf 5973286937) (lf 3350935))) (node (node (node (lf 1679505) (lf 3408193) (lf 1679505) (lf 1679505)) (node (lf 129204361715875) (lf 139652204838996) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 15504007331)) (node (node (lf 99516339626131) (lf 3391859) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 129207314768067) (lf 131407411962059)) (node (node (lf 14832607389) (lf 1187847) (lf 14832607389) (lf 14832607389)) (lf 3825655849) (lf 12544200348022960848916) (lf 140753461969072)) (node (node (lf 99517413531813) (lf 14227767320) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 122060556427418) (lf 3162383)))) (node (node (node (node (lf 286739) (lf 3195163) (lf 286739) (lf 286739)) (node (lf 127005875314855) (lf 100067638165556) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866527) (lf 8523604047)) (node (node (lf 1302663) (lf 3211601) (lf 1302663) (lf 1302663)) (node (lf 12684992683) (lf 139653681234026) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 129757741613220)) (node (node (lf 819742003734659206) (lf 3539325) (lf 819742003734659206) (lf 819742003734659206)) (lf 11363464596172608782356) (lf 14832738501) (lf 130307900350637)) (node (node (lf 14966579351) (lf 1785991) (lf 14966579351) (lf 14966579351)) (lf 101717040857256) (lf 12617996332616565440534) (lf 208914457788476))) (node (node (node (lf 303109) (lf 3162411) (lf 303109) (lf 303109)) (node (lf 101716168335525) (lf 125356540198966) (lf 101716168335525) (lf 101716168335525)) (lf 1441185969645944864) (lf 1144036915261587614)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (lf 7449468971) (lf 5436416009) (lf 1071983720075411622)) (node (node (lf 120407194837147) (lf 196613) (lf 120407194837147) (lf 120407194837147)) (lf 828761849185206420) (lf 16040730831) (lf 16040943823)) (node (node (lf 3422871587) (lf 12080783412) (lf 3422871587) (lf 3422871587)) (lf 7010609527555859234970) (lf 8120901719) (lf 140203706269886))) (node (node (node (lf 40134926082057) (lf 3408183) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831894059) (lf 14631370824) (lf 58827831894059) (lf 58827831894059)) (lf 1017924579749298371) (lf 6778806307)) (node (node (lf 801725406134829203) (lf 3178857) (lf 801725406134829203) (lf 801725406134829203)) (lf 3288719401) (lf 972891882211803272) (lf 59930565173291)) (node (node (lf 6241394717) (lf 1785861) (lf 6241394717) (lf 6241394717)) (lf 105015642841239) (lf 5839167571) (lf 16040960209)) (node (node (lf 55528894275619) (lf 15436226662) (lf 55528894275619) (lf 55528894275619)) (lf 4094074909) (lf 136903762043093) (lf 3514795))) (node (node (node (lf 1417373) (lf 3522881) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 128657222615126) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 1876069)) (node (node (lf 810733704834072708) (lf 3252619) (lf 810733704834072708) (lf 810733704834072708)) (lf 3959840787) (lf 5436448843) (lf 1071986469458690250)) (node (node (lf 2214846487) (lf 1105944) (lf 2214846487) (lf 2214846487)) (lf 66524279136297) (lf 119311307415701) (lf 679987)) (node (node (lf 6641602578041397330052) (lf 15435874328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8523341883) (lf 1810525) (lf 3293455)))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 117659824472116) (lf 127005875364007) (lf 127005875364007)) (lf 1144019321196298414) (lf 12913288357382309134366)) (node (node (lf 1695903) (lf 3375445) (lf 1695903) (lf 1695903)) (lf 15906250925) (lf 127008023044291) (lf 7449927719)) (node (node (lf 18143619768341) (lf 3441023) (lf 18143619768341) (lf 18143619768341)) (lf 103916265447603) (lf 1695823) (lf 1957999)) (node (node (lf 2214846489) (lf 15436144742) (lf 2214846489) (lf 2214846489)) (lf 1531963) (lf 122609976533143) (lf 210015244632158))) (node (node (node (lf 1351813) (lf 3178801) (lf 1351813) (lf 1351813)) (node (lf 101716705222821) (lf 139650191573046) (lf 101716705222821) (lf 101716705222821)) (lf 4765294659) (lf 6376071201)) (node (node (lf 5570207763) (lf 3440993) (lf 5570207763) (lf 5570207763)) (lf 11879702699) (lf 110514274869385) (lf 8121016393)) (node (node (lf 102815008776339) (lf 12080021509) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579666835947558) (lf 14966972615) (lf 16040911023)) (node (node (lf 11208532131) (lf 12483436602) (lf 11208532131) (lf 11208532131)) (lf 846779546229620890) (lf 66526426882073) (lf 3187075))) (node (node (node (lf 237585) (lf 3522871) (lf 237585) (lf 237585)) (node (lf 10994736881380318609451) (lf 136352864600136) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042021443) (lf 7181459523)) (node (node (lf 29139004497941) (lf 3457387) (lf 29139004497941) (lf 29139004497941)) (lf 11879702697) (lf 120410416455883) (lf 13355938164705535475754)) (node (node (lf 85837127663781805736280084) (lf 15435874309) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 828762948696850582) (lf 5839151123) (lf 16040730801)) (node (node (lf 88253503491431971867082756) (lf 16644186232) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4094074925) (lf 136354006221012) (lf 3211529))) (node (node (node (lf 253969) (lf 3227973) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 15436824678) (lf 3288703019) (lf 3288703019)) (lf 8412634141899923931268) (lf 7315693637)) (node (node (lf 30238650343447) (lf 3449251) (lf 30238650343447) (lf 30238650343447)) (lf 12148170915) (lf 6241787981) (lf 1071985919098699946)) (node (node (lf 4228112411) (lf 12080701492) (lf 4228112411) (lf 4228112411)) (lf 8120639541) (lf 120960776315028) (lf 2039929)) (node (node (lf 8412526040113757855876) (lf 98967321215016) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8523341871) (lf 761933) (lf 3227925)))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 128654940913716) (lf 1384489) (lf 1384489)) (lf 4228358201) (lf 140202699612367)) (node (node (lf 139273) (lf 3490133) (lf 139273) (lf 139273)) (lf 8707709976289488486564) (lf 8486466157489772093574) (lf 131407143526567)) (node (node (lf 84628054252200188107210772) (lf 57349) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103915996995733) (lf 7449747535) (lf 69826438324303)) (node (node (lf 270361) (lf 16644104312) (lf 270361) (lf 270361)) (lf 11584834534455803985946) (lf 999917878962077846) (lf 1720444884026638398))) (node (node (node (lf 188423) (lf 3277107) (lf 188423) (lf 188423)) (node (lf 828759099802173604) (lf 14631256122) (lf 828759099802173604) (lf 828759099802173604)) (lf 6644359235) (lf 1585318752055656480)) (node (node (lf 5570256915) (lf 3375461) (lf 5570256915) (lf 5570256915)) (lf 11745452199) (lf 119311039013061) (lf 8120999977)) (node (node (lf 837756402579759250) (lf 12482723845) (lf 837756402579759250) (lf 837756402579759250)) (lf 11437260579116744491030) (lf 1712209) (lf 131407411994831)) (node (node (lf 11476983971) (lf 14228267092) (lf 11476983971) (lf 11476983971)) (lf 4094124077) (lf 66526426865737) (lf 3252619))) (node (node (node (lf 630829) (lf 3522875) (lf 630829) (lf 630829)) (node (lf 102815948431523) (lf 125358553464916) (lf 102815948431523) (lf 102815948431523)) (lf 97926681079912863791333380) (lf 15369789635)) (node (node (lf 83417800140907063963435012) (lf 3285391) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691421747) (lf 129207314784459) (lf 131407546245291)) (node (node (lf 10805813397) (lf 16643981317) (lf 10805813397) (lf 10805813397)) (lf 3825655861) (lf 51132995624981) (lf 140753462198480)) (node (node (lf 125905424130211) (lf 12080021528) (lf 125905424130211) (lf 125905424130211)) (lf 103916332548268) (lf 122610379350171) (lf 3244301))) (node (node (node (lf 647175) (lf 3424585) (lf 647175) (lf 647175)) (node (lf 3288703013) (lf 126459138850916) (lf 3288703013) (lf 3288703013)) (lf 47834058006599) (lf 130307497681093)) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (lf 12282388627) (lf 7315628109) (lf 7315742765)) (node (node (lf 6375858207) (lf 12483354682) (lf 6375858207) (lf 6375858207)) (lf 3825541145) (lf 1761367) (lf 17181909176)) (node (node (lf 56628540137507) (lf 116559507521576) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705567) (lf 121510733455565) (lf 3227927))))) (node (node (node (node (node (lf 286725) (lf 3490073) (lf 286725) (lf 286725)) (node (lf 127004935774371) (lf 128654135607336) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309471) (lf 6376054863)) (node (node (lf 1302673) (lf 3342667) (lf 1302673) (lf 1302673)) (node (lf 7315365933) (lf 136354877866086) (lf 7315365933) (lf 7315365933)) (lf 118210990497987) (lf 129757741858980)) (node (node (lf 118208171532435) (lf 3441021) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834789) (lf 14027432133) (lf 15906726093)) (node (node (lf 12819095707) (lf 14362001415) (lf 12819095707) (lf 12819095707)) (lf 136901614297269) (lf 12617996333166656897046) (lf 25502253116))) (node (node (node (lf 1089541) (lf 3424553) (lf 1089541) (lf 1089541)) (node (lf 3288670217) (lf 116560447045686) (lf 3288670217) (lf 3288670217)) (lf 11806195463340117327904) (lf 1004422578034032798)) (node (node (lf 1319057) (lf 3473751) (lf 1319057) (lf 1319057)) (lf 7449485359) (lf 4899528773) (lf 1071983720075411622)) (node (node (lf 1270031589472165906) (lf 1187845) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103915996881045) (lf 14027448523) (lf 13503516619794991923246)) (node (node (lf 2885984291) (lf 11274616849) (lf 2885984291) (lf 2885984291)) (lf 105015911276699) (lf 66526426882133) (lf 140754603065566))) (node (node (node (lf 1368199) (lf 3506485) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 139650460008506) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 6913040483)) (node (node (lf 10403111059) (lf 3424615) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 936859236700815496) (lf 1925227)) (node (node (lf 6241361947) (lf 14228168788) (lf 6241361947) (lf 6241361947)) (lf 105015777091735) (lf 14027448521) (lf 140203773452463)) (node (node (lf 8338730055520019054755) (lf 15301640209) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4094124077) (lf 8120901657) (lf 3416479))) (node (node (node (lf 1286277) (lf 3440961) (lf 1286277) (lf 1286277)) (node (lf 129205167055019) (lf 14631485526) (lf 129205167055019) (lf 129205167055019)) (lf 125907840311491) (lf 15772442819)) (node (node (lf 117108525670547) (lf 3424627) (lf 117108525670547) (lf 117108525670547)) (lf 3691405347) (lf 981897982156300482) (lf 131407411962027)) (node (node (lf 8117414157133615939732) (lf 1105937) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825655833) (lf 12544200349672429617172) (lf 140753327751344)) (node (node (lf 125905692598437) (lf 14362001432) (lf 125905692598437) (lf 125905692598437)) (lf 4228341815) (lf 999920078253801626) (lf 3211535)))) (node (node (node (node (lf 548899) (lf 3244315) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 102266661453876) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833775) (lf 8523603999)) (node (node (lf 1433735) (lf 3342673) (lf 1433735) (lf 1433735)) (node (lf 15906218155) (lf 139654620758136) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 1892455)) (node (node (lf 963857191810515078) (lf 3359103) (lf 963857191810515078) (lf 963857191810515078)) (lf 11363446580124630417428) (lf 15906480325) (lf 15906676941)) (node (node (lf 14966841503) (lf 15301640199) (lf 14966841503) (lf 14966841503)) (lf 136351858475188) (lf 122610110881991) (lf 208914457788476))) (node (node (node (lf 565253) (lf 3195179) (lf 565253) (lf 565253)) (node (lf 92919941079177) (lf 126456051843126) (lf 92919941079177) (lf 92919941079177)) (lf 1441185969377509408) (lf 6376104025)) (node (node (lf 1543675923) (lf 3342687) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 99135164195684672269221896) (lf 8121016421)) (node (node (lf 102814874558611) (lf 1089560) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 13893198023) (lf 16040943791)) (node (node (lf 3422904355) (lf 12214255633) (lf 3422904355) (lf 3422904355)) (lf 855787295844221098) (lf 5973401625) (lf 17249067257))) (node (node (node (lf 79791760605864921497911300) (lf 3424567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831861283) (lf 125357748158536) (lf 58827831861283) (lf 58827831861283)) (lf 1613893) (lf 7181492323)) (node (node (lf 1220629) (lf 3211625) (lf 1220629) (lf 1220629)) (lf 3288703017) (lf 1663051) (lf 59930564976683)) (node (node (lf 4093878293) (lf 1785989) (lf 4093878293) (lf 4093878293)) (lf 105015642742935) (lf 5704933443) (lf 16040960177)) (node (node (lf 29140078370853) (lf 15704342545) (lf 29140078370853) (lf 29140078370853)) (lf 499765) (lf 136903762043081) (lf 3547567))) (node (node (node (lf 1679517) (lf 3547567) (lf 1679517) (lf 1679517)) (node (lf 1053944578930204834) (lf 136353804124246) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377215173) (lf 6778806309)) (node (node (lf 954848892909928580) (lf 3375481) (lf 954848892909928580) (lf 954848892909928580)) (lf 92484965266054652776169490) (lf 5167996997) (lf 1071986469458690218)) (node (node (lf 4228128799) (lf 11274616839) (lf 4228128799) (lf 4228128799)) (lf 66524279136281) (lf 121510330671253) (lf 203416228479026)) (node (node (lf 8412490009117514285188) (lf 15704342552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228309039) (lf 6241820749) (lf 3326223)))) (node (node (node (node (lf 1597573) (lf 3424547) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 14631206964) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1144019321196298398) (lf 122610245099727)) (node (node (lf 1695919) (lf 3391829) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 127008023109831) (lf 61029808365607)) (node (node (lf 31338296188951) (lf 3473791) (lf 31338296188951) (lf 31338296188951)) (lf 101716973740197) (lf 5436465227) (lf 69826438324327)) (node (node (lf 270367) (lf 15704342535) (lf 270367) (lf 270367)) (lf 94902964506261946789871642) (lf 122060287959238) (lf 210015244632126))) (node (node (node (lf 1613957) (lf 3211569) (lf 1613957) (lf 1613957)) (node (lf 97318121808009) (lf 109963645616186) (lf 97318121808009) (lf 97318121808009)) (lf 5033730115) (lf 6376005665)) (node (node (lf 1812127763) (lf 3490145) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 119311039013063) (lf 8121016361)) (node (node (lf 120407194820755) (lf 12080685108) (lf 120407194820755) (lf 120407194820755)) (lf 11437260579666835947542) (lf 16040714439) (lf 17114718415)) (node (node (lf 11476967587) (lf 13422362641) (lf 11476967587) (lf 11476967587)) (lf 855786745484361882) (lf 5973385289) (lf 3195139))) (node (node (node (lf 368657) (lf 3359035) (lf 368657) (lf 368657)) (node (lf 96218878664867) (lf 139651399532616) (lf 96218878664867) (lf 96218878664867)) (lf 55531042054213) (lf 7181459491)) (node (node (lf 46731190542357) (lf 3309933) (lf 46731190542357) (lf 46731190542357)) (lf 11879686313) (lf 129206509478091) (lf 13355929156955920744490)) (node (node (lf 10537361557) (lf 15436128358) (lf 10537361557) (lf 10537361557)) (lf 855785096552431766) (lf 12470386349580669698066) (lf 17248919761)) (node (node (lf 88255274378863047984037892) (lf 17046683665) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4094074909) (lf 136354006221000) (lf 3227913))) (node (node (node (lf 385041) (lf 3342661) (lf 385041) (lf 385041)) (node (lf 3020251173) (lf 15705260138) (lf 3020251173) (lf 3020251173)) (lf 8412670172895966150788) (lf 7315693605)) (node (node (lf 47830836387863) (lf 3473785) (lf 47830836387863) (lf 47830836387863)) (lf 12148170899) (lf 7315529805) (lf 1941613)) (node (node (lf 6375596059) (lf 12214255623) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 118761551593620) (lf 206716306915384)) (node (node (lf 1368103) (lf 100066832859176) (lf 1368103) (lf 1368103)) (lf 8523341855) (lf 761885) (lf 3277077)))) (node (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 136351522422836) (lf 26940786663461) (lf 26940786663461)) (lf 4228358193) (lf 140202699612319)) (node (node (lf 270353) (lf 3539285) (lf 270353) (lf 270353)) (lf 1433647) (lf 8486466157489704943750) (lf 127008828350631)) (node (node (lf 84628054252196339615170568) (lf 1105925) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 99517816152213) (lf 6375989323) (lf 69826438324271)) (node (node (lf 10805821584) (lf 17046683655) (lf 10805821584) (lf 10805821584)) (lf 11584825526706189451290) (lf 122060220711062) (lf 141304358887647))) (node (node (node (lf 319495) (lf 3375413) (lf 319495) (lf 319495)) (node (lf 792726454291169416) (lf 125356808634426) (lf 792726454291169416) (lf 792726454291169416)) (lf 97322144410151951708749891) (lf 1585318752055590944)) (node (node (lf 82814444134824463330082835) (lf 3391845) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226795) (lf 114912455598217) (lf 6778593321)) (node (node (lf 981871590655615122) (lf 12483338298) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091763) (lf 5436465225) (lf 131407411994799)) (node (node (lf 12013854883) (lf 14362001425) (lf 12013854883) (lf 12013854883)) (lf 499771) (lf 48933972287513) (lf 3260675))) (node (node (node (lf 9887797121271134814212) (lf 3277119) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204227498147) (lf 126458065109076) (lf 129204227498147) (lf 129204227498147)) (lf 97926681115943859833552900) (lf 15369789603)) (node (node (lf 83418980732527781374738436) (lf 3309935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 120410416439491) (lf 130307900334283)) (node (node (lf 14832378013) (lf 16644087928) (lf 14832378013) (lf 14832378013)) (lf 31339772813353) (lf 12544200349672429731908) (lf 140753462198448)) (node (node (lf 99517413499043) (lf 12214255640) (lf 99517413499043) (lf 99517413499043)) (lf 103916332548252) (lf 121510733373595) (lf 3260685))) (node (node (node (lf 385055) (lf 3457353) (lf 385055) (lf 385055)) (node (lf 4094042157) (lf 128658162139236) (lf 4094042157) (lf 4094042157)) (lf 56630687899719) (lf 130307497681061)) (node (node (lf 84022336846697872777953286) (lf 3219847) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550824099) (lf 14027432139) (lf 7315693645)) (node (node (lf 86441664369572614550798358) (lf 13422362631) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8120639529) (lf 52232641470487) (lf 140754200232120)) (node (node (lf 56628540203047) (lf 117659019165736) (lf 56628540203047) (lf 56628540203047)) (lf 69823216672815) (lf 121510733455517) (lf 3277079))))) (node (node (node (node (node (lf 155655) (lf 3522841) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 136350717116456) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866551) (lf 8523604055)) (node (node (lf 1433745) (lf 3440975) (lf 1433745) (lf 1433745)) (node (lf 11879686315) (lf 139653412798566) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 125909249589412)) (node (node (lf 118209782145171) (lf 3473789) (lf 118209782145171) (lf 118209782145171)) (lf 33538661720085) (lf 14832771277) (lf 15906726061)) (node (node (lf 14966579355) (lf 14362402902) (lf 14966579355) (lf 14966579355)) (lf 136901614297257) (lf 12617969311018801217558) (lf 25502122044))) (node (node (node (lf 73733) (lf 3457321) (lf 73733) (lf 73733)) (node (lf 89462576903014139050622984) (lf 117659958689846) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1441185969646010416) (lf 1144036915530088606)) (node (node (lf 1450129) (lf 3490135) (lf 1450129) (lf 1450129)) (lf 3154468903) (lf 5436416071) (lf 127008761233574)) (node (node (lf 87421711769747) (lf 1089553) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163571364) (lf 14027448519) (lf 16040943847)) (node (node (lf 6644080675) (lf 11275477032) (lf 6644080675) (lf 6644080675)) (lf 105015911211163) (lf 48934106603545) (lf 140754603065534))) (node (node (node (lf 1630343) (lf 3522869) (lf 1630343) (lf 1630343)) (node (lf 58827026571307) (lf 116561655005256) (lf 58827026571307) (lf 58827026571307)) (lf 15235342531) (lf 7181475939)) (node (node (lf 12013723795) (lf 3457383) (lf 12013723795) (lf 12013723795)) (lf 8781505959783715651750) (lf 972888033719779464) (lf 61030211084387)) (node (node (lf 2214830101) (lf 14362001413) (lf 2214830101) (lf 2214830101)) (lf 101717107859607) (lf 14027432137) (lf 9372022478413690945710)) (node (node (lf 1351717) (lf 15302008932) (lf 1351717) (lf 1351717)) (lf 4094124061) (lf 66526426767385) (lf 3449251))) (node (node (node (lf 1417349) (lf 3473729) (lf 1417349) (lf 1417349)) (node (lf 129205167022243) (lf 125358687682646) (lf 129205167022243) (lf 129205167022243)) (lf 125908377182403) (lf 15772442787)) (node (node (lf 117110136283283) (lf 3506547) (lf 117110136283283) (lf 117110136283283)) (lf 3691405331) (lf 1053955576194228418) (lf 131407411765419)) (node (node (lf 1302559) (lf 1187975) (lf 1302559) (lf 1302559)) (lf 8120639543) (lf 121510599237829) (lf 811091)) (node (node (lf 125906229469349) (lf 1785880) (lf 125906229469349) (lf 125906229469349)) (lf 4228341807) (lf 120960977551514) (lf 3244303)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277083) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338427555) (lf 109963242962996) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833759) (lf 69825364418639)) (node (node (lf 1695879) (lf 3162451) (lf 1695879) (lf 1695879)) (lf 11879686309) (lf 118211393151171) (lf 6913024071)) (node (node (lf 963870385950048390) (lf 3383707) (lf 963870385950048390) (lf 963870385950048390)) (lf 11363464594523139899412) (lf 15906611405) (lf 15906676909)) (node (node (lf 8191210140627843104918) (lf 15301927012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136351858475176) (lf 122610110881943) (lf 2089087))) (node (node (node (lf 1122437) (lf 3260715) (lf 1122437) (lf 1122437)) (node (lf 101716705222823) (lf 128655075131446) (lf 101716705222823) (lf 101716705222823)) (lf 1441184869865881632) (lf 6376104017)) (node (node (lf 1812111379) (lf 3375457) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 114912455614661) (lf 6913040457)) (node (node (lf 120407060603027) (lf 11274616837) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 14966972619) (lf 17114718439)) (node (node (lf 6644129827) (lf 12215001142) (lf 6644129827) (lf 6644129827)) (lf 855787295844221082) (lf 66526426882121) (lf 17249059064))) (node (node (node (lf 756683911430455428) (lf 3473719) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994520702001000833058) (lf 126457259802696) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734143692867) (lf 6913024067)) (node (node (lf 29138736029715) (lf 3359083) (lf 29138736029715) (lf 29138736029715)) (lf 11215841098488869093392) (lf 58829174300739) (lf 61030076801067)) (node (node (lf 6241361941) (lf 15301640197) (lf 6241361941) (lf 6241361941)) (lf 855785096552530086) (lf 5704933395) (lf 17248936145)) (node (node (lf 55528894308389) (lf 15704662122) (lf 55528894308389) (lf 55528894308389)) (lf 499757) (lf 136903762026697) (lf 3383707))) (node (node (node (lf 1679533) (lf 3490115) (lf 1679533) (lf 1679533)) (node (lf 1053944579064422562) (lf 139652339056726) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377247941) (lf 59930162520133)) (node (node (lf 954862087519248516) (lf 3408249) (lf 954862087519248516) (lf 954862087519248516)) (lf 12282405043) (lf 6241755211) (lf 1071986469458493610)) (node (node (lf 6375612447) (lf 11275395112) (lf 6375612447) (lf 6375612447)) (lf 3825639465) (lf 120960776315076) (lf 1859763)) (node (node (lf 8412526037914533249156) (lf 16643981336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4228309023) (lf 761941) (lf 3424531)))) (node (node (node (node (lf 1204359) (lf 3457315) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 125356405981236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1144019321196232862) (lf 140202699612375)) (node (node (lf 927837191354318982) (lf 3424597) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218149) (lf 7896134315035445444742) (lf 13208364209366475784230)) (node (node (lf 48930482233367) (lf 3506559) (lf 48930482233367) (lf 48930482233367)) (lf 101716973740181) (lf 5436465223) (lf 61030076833871)) (node (node (lf 2214830105) (lf 15704580202) (lf 2214830105) (lf 2214830105)) (lf 11584834534455804051498) (lf 122060287959190) (lf 210015244501054))) (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 116560715481146) (lf 101716168319113) (lf 101716168319113)) (lf 5570601027) (lf 6241853473)) (node (node (lf 3422740499) (lf 3514795) (lf 3422740499) (lf 3422740499)) (lf 12819243183) (lf 114912455614601) (lf 6912811049)) (node (node (lf 120409073901723) (lf 12214255621) (lf 120409073901723) (lf 120409073901723)) (lf 11437233557518980268054) (lf 16040845519) (lf 17114718383)) (node (node (lf 12013838499) (lf 13422960712) (lf 12013838499) (lf 12013838499)) (lf 1548349) (lf 8120901717) (lf 3219847))) (node (node (node (lf 630801) (lf 3391803) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 117661971955796) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 15504023779)) (node (node (lf 46732801155093) (lf 3342701) (lf 46732801155093) (lf 46732801155093)) (lf 797232803100295312) (lf 120410282221763) (lf 13355938164155175485482)) (node (node (lf 12684861595) (lf 15704342533) (lf 12684861595) (lf 12684861595)) (lf 855784546461073558) (lf 1744981) (lf 17248919729)) (node (node (lf 88255274414894044227608580) (lf 17046839422) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 103916399665325) (lf 136354006204616) (lf 3178765))) (node (node (node (lf 647185) (lf 3162439) (lf 647185) (lf 647185)) (node (lf 4094009387) (lf 16644784248) (lf 4094009387) (lf 4094009387)) (lf 1630279) (lf 6778560549)) (node (node (lf 47832447000599) (lf 3506553) (lf 47832447000599) (lf 47832447000599)) (lf 12550856883) (lf 6241755205) (lf 7315742821)) (node (node (lf 4228112407) (lf 12214919222) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 120960574849172) (lf 141303956054201)) (node (node (lf 30239321546787) (lf 102265856147496) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705591) (lf 6241820749) (lf 3162391)))) (node (node (node (node (lf 1597587) (lf 3162407) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 139650057355316) (lf 3288670247) (lf 3288670247)) (lf 4228358177) (lf 140202699579599)) (node (node (lf 401425) (lf 3359063) (lf 401425) (lf 401425)) (lf 3288719403) (lf 1646665) (lf 131407143297191)) (node (node (lf 84628054252200188107210760) (lf 1089543) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103916265447589) (lf 7449731143) (lf 69826438291535)) (node (node (lf 10805805200) (lf 17046757502) (lf 10805805200) (lf 10805805200)) (lf 105016045559979) (lf 1777753) (lf 141304358887615))) (node (node (node (lf 581639) (lf 3391797) (lf 581639) (lf 581639)) (node (lf 828755251310133384) (lf 126456320278586) (lf 828755251310133384) (lf 828755251310133384)) (lf 13356277955) (lf 1585318751787155488)) (node (node (lf 10134659219) (lf 3424613) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 119310502109321) (lf 8120770601)) (node (node (lf 1286173) (lf 13422362629) (lf 1286173) (lf 1286173)) (lf 101717107957927) (lf 5436448841) (lf 140203773485263)) (node (node (lf 15235080355) (lf 14362484822) (lf 15235080355) (lf 15235080355)) (lf 33539064504365) (lf 66526426865689) (lf 3293443))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 129205167038635) (lf 128657088397396) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853827) (lf 15772475619)) (node (node (lf 83418980840616371454885892) (lf 3482023) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3557187619) (lf 129206509461699) (lf 130307900334251)) (node (node (lf 12684861589) (lf 17046683653) (lf 12684861589) (lf 12684861589)) (lf 31339772813337) (lf 12544200349672429731860) (lf 130857723101360)) (node (node (lf 125905692565667) (lf 12482723864) (lf 125905692565667) (lf 125905692565667)) (lf 103916332482716) (lf 122610245001371) (lf 3293453))) (node (node (node (lf 647199) (lf 3539273) (lf 647199) (lf 647199)) (node (lf 7315267629) (lf 136354743648356) (lf 7315267629) (lf 7315267629)) (lf 56630687883331) (lf 125909316706469)) (node (node (lf 84023517438318590189256710) (lf 3375485) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12550824083) (lf 13758980293) (lf 7315693613)) (node (node (lf 10805829783) (lf 13422878792) (lf 10805829783) (lf 10805829783)) (lf 8120639513) (lf 47834326425623) (lf 16711876792)) (node (node (lf 88859811084653856798556166) (lf 14631108648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216672799) (lf 121510666272924) (lf 3375385))))) (node (node (node (node (node (lf 548871) (lf 3162395) (lf 548871) (lf 548871)) (node (lf 127005338443943) (lf 139649252048936) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866543) (lf 6376054815)) (node (node (lf 1695889) (lf 3178833) (lf 1695889) (lf 1695889)) (node (lf 11611234469) (lf 136355146301546) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 1062975421309026468)) (node (node (lf 118209782210711) (lf 3506557) (lf 118209782210711) (lf 118209782210711)) (lf 11363464596172608782372) (lf 15906513101) (lf 130307900350669)) (node (node (lf 12819095703) (lf 1785863) (lf 12819095703) (lf 12819095703)) (lf 136901614280873) (lf 12617996333166656798742) (lf 208914457788476))) (node (node (node (lf 172037) (lf 3506473) (lf 172037) (lf 172037)) (node (lf 97318121824421) (lf 14631223350) (lf 97318121824421) (lf 97318121824421)) (lf 1441185969646010400) (lf 1144036915530023070)) (node (node (lf 1712273) (lf 3539287) (lf 1712273) (lf 1712273)) (lf 4228243499) (lf 5436416069) (lf 130857387475110)) (node (node (lf 102815008792731) (lf 1187973) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571348) (lf 14966989007) (lf 17114718443)) (node (node (lf 2886000675) (lf 12080021521) (lf 2886000675) (lf 2886000675)) (lf 102816351084699) (lf 5973401673) (lf 140754602934462))) (node (node (node (lf 1122313) (lf 3359031) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 117661166649416) (lf 58827831877675) (lf 58827831877675)) (lf 15235375299) (lf 6778806339)) (node (node (lf 12013756563) (lf 3539303) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 972891882211819656) (lf 61030211084331)) (node (node (lf 4093911069) (lf 14362386518) (lf 4093911069) (lf 4093911069)) (lf 105015642841255) (lf 941365585509941392) (lf 17248936173)) (node (node (lf 29139809902627) (lf 15435874321) (lf 29139809902627) (lf 29139809902627)) (lf 4094074925) (lf 119311441764553) (lf 3482023))) (node (node (node (lf 1679493) (lf 3506497) (lf 1679493) (lf 1679493)) (node (lf 837765199746654370) (lf 126458199326806) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747322053) (lf 8634112179769926238370)) (node (node (lf 117110136348821) (lf 3539315) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 1679437) (lf 129207851638955)) (node (node (lf 2214846491) (lf 196615) (lf 2214846491) (lf 2214846491)) (lf 31339772715033) (lf 121510599237781) (lf 811059)) (node (node (lf 125906229502117) (lf 15301640216) (lf 125906229502117) (lf 125906229502117)) (lf 4228341791) (lf 122060489179290) (lf 3260687)))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 1204357) (lf 1204357)) (node (lf 127005875298467) (lf 116560312827956) (lf 127005875298467) (lf 127005875298467)) (lf 860289795624386718) (lf 69825364418591)) (node (node (lf 1433759) (lf 3227987) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 127007486173379) (lf 7449927751)) (node (node (lf 963870386419851398) (lf 3408255) (lf 963870386419851398) (lf 963870386419851398)) (lf 11363464596172608667668) (lf 8707854109071898132676) (lf 1067481769849749676)) (node (node (lf 2214846489) (lf 15435874311) (lf 2214846489) (lf 2214846489)) (lf 136351858458792) (lf 119311441649815) (lf 69826438225983))) (node (node (node (lf 1220741) (lf 3309867) (lf 1220741) (lf 1220741)) (node (lf 101716168335497) (lf 136351656640566) (lf 101716168335497) (lf 101716168335497)) (lf 1597507) (lf 6376103969)) (node (node (lf 3422724115) (lf 3408225) (lf 3422724115) (lf 3422724115)) (lf 7449600047) (lf 119310502125765) (lf 6913040425)) (node (node (lf 120409073885339) (lf 11275378728) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 16040714443) (lf 16040911055)) (node (node (lf 87650737709102135901454371) (lf 12482723857) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844155546) (lf 48934106505241) (lf 3162371))) (node (node (node (lf 900799099506311300) (lf 3506487) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994736874783114616866) (lf 128656283091016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412128323) (lf 6913024035)) (node (node (lf 46732801122323) (lf 3391851) (lf 46732801122323) (lf 46732801122323)) (lf 11879702701) (lf 1486230763086635074) (lf 13355938164705535475786)) (node (node (lf 6241624093) (lf 15301910628) (lf 6241624093) (lf 6241624093)) (lf 855785096552530070) (lf 5839151171) (lf 17248936113)) (node (node (lf 55528894341157) (lf 16643981329) (lf 55528894341157) (lf 55528894341157)) (lf 499741) (lf 119311374647496) (lf 3178761))) (node (node (node (lf 918828892453732484) (lf 3178821) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 15302606948) (lf 1417261) (lf 1417261)) (lf 7822338331541218279556) (lf 59930162520101)) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 5436448837) (lf 1062978719843958954)) (node (node (lf 2080595991) (lf 12080021511) (lf 2080595991) (lf 2080595991)) (lf 3825639449) (lf 990910679573102740) (lf 1851570)) (node (node (lf 8412526040113556504708) (lf 17046683672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341879) (lf 6241820701) (lf 3178773)))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 126455917625396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1144019320927797406) (lf 122610245099679)) (node (node (lf 1187857) (lf 3473749) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 8486430125394151096454) (lf 131407143526599)) (node (node (lf 48932092846103) (lf 3539327) (lf 48932092846103) (lf 48932092846103)) (lf 103915996995749) (lf 6376005711) (lf 61030076833839)) (node (node (lf 270365) (lf 16643981319) (lf 270365) (lf 270365)) (lf 11584834534455804051482) (lf 118761685827734) (lf 1720444884026638398))) (node (node (node (lf 73735) (lf 3162419) (lf 73735) (lf 73735)) (node (lf 6789194545579406164104) (lf 117660227125306) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570617411) (lf 1585318752055656528)) (node (node (lf 5570224147) (lf 3539297) (lf 5570224147) (lf 5570224147)) (lf 16040468655) (lf 119310502125705) (lf 8121000009)) (node (node (lf 120409073868947) (lf 12214902838) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579666835849238) (lf 8781650092566125297862) (lf 140203773485287)) (node (node (lf 15235063971) (lf 14227767313) (lf 15235063971) (lf 15235063971)) (lf 4094124085) (lf 5973385241) (lf 3227907))) (node (node (node (lf 368669) (lf 3440955) (lf 368669) (lf 368669)) (node (lf 129204361732267) (lf 14631469140) (lf 129204361732267) (lf 129204361732267)) (lf 97926090784102505085681668) (lf 15772459235)) (node (node (lf 46732801187861) (lf 3211631) (lf 46732801187861) (lf 46732801187861)) (lf 1466419) (lf 129206375243971) (lf 131407546245323)) (node (node (lf 14832345243) (lf 15704563818) (lf 14832345243) (lf 14832345243)) (lf 1515577) (lf 48933972369429) (lf 15906513073)) (node (node (lf 99517145063587) (lf 11274616856) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 122610379350219) (lf 3195149))) (node (node (node (lf 385031) (lf 3342663) (lf 385031) (lf 385031)) (node (lf 7315234859) (lf 17047437438) (lf 7315234859) (lf 7315234859)) (lf 47833655337027) (lf 13134568224772871192612)) (node (node (lf 47832446984211) (lf 3539321) (lf 47832446984211) (lf 47832446984211)) (lf 12282388643) (lf 7315497029) (lf 7315742797)) (node (node (lf 6375596055) (lf 12482723847) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 990910679573102740) (lf 17181909208)) (node (node (lf 56628540153895) (lf 109962437656616) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705583) (lf 6241820701) (lf 3211543)))) (node (node (node (node (lf 1597603) (lf 3375401) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 102266795671606) (lf 26940786647049) (lf 26940786647049)) (lf 4228325409) (lf 140202699579551)) (node (node (lf 663569) (lf 3408215) (lf 663569) (lf 663569)) (lf 3288719399) (lf 44535120453701) (lf 130857387704518)) (node (node (lf 84628054252200188107194376) (lf 1106053) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103916265447573) (lf 7449862223) (lf 69826438291503)) (node (node (lf 1335331) (lf 196625) (lf 1335331) (lf 1335331)) (lf 105016045559963) (lf 5973401685) (lf 141304358756543))) (node (node (node (lf 1122439) (lf 3424565) (lf 1122439) (lf 1122439)) (node (lf 828759099802173576) (lf 128655343566906) (lf 828759099802173576) (lf 828759099802173576)) (lf 13624713411) (lf 1585317652275527712)) (node (node (lf 10403094675) (lf 3457381) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 119311039013001) (lf 1621361843396739112)) (node (node (lf 2214830107) (lf 13422862408) (lf 2214830107) (lf 2214830107)) (lf 101717107957911) (lf 12396576851988690042896) (lf 140203773485231)) (node (node (lf 12013887651) (lf 1785873) (lf 12013887651) (lf 12013887651)) (lf 33539064504349) (lf 8120901705) (lf 3326211))) (node (node (node (lf 1417361) (lf 3375425) (lf 1417361) (lf 1417361)) (node (lf 102816082649251) (lf 136353669906516) (lf 102816082649251) (lf 102816082649251)) (lf 125907571876035) (lf 15504007363)) (node (node (lf 83418980840616371656237060) (lf 3359091) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 3557187603) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 14832345237) (lf 17046741118) (lf 14832345237) (lf 14832345237)) (lf 66524279136309) (lf 12544182333624451366932) (lf 1153052362329948336)) (node (node (lf 125906229436579) (lf 13422362648) (lf 125906229436579) (lf 125906229436579)) (lf 103915929829532) (lf 122060556427466) (lf 3326221))) (node (node (node (lf 647215) (lf 3162443) (lf 647215) (lf 647215)) (node (lf 4094009381) (lf 139653278580836) (lf 4094009381) (lf 4094009381)) (lf 56630687948871) (lf 130307497435301)) (node (node (lf 84023517546408279781031942) (lf 3391869) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 6863008549520194945170) (lf 14832738507) (lf 13429720636300764741676)) (node (node (lf 12819112095) (lf 14227767303) (lf 12819112095) (lf 12819112095)) (lf 66524279021593) (lf 52232641372183) (lf 7315628093)) (node (node (lf 96218610196643) (lf 125355600674856) (lf 96218610196643) (lf 96218610196643)) (lf 96114251522628260181950494) (lf 121510263619740) (lf 3408153))))))
set_option maxRecDepth 524288 in
private def p2458291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbd45e383b712712fce1f0842717ae257420283bb12712fb60cc893517d62e5649883cb178d00064a2811501de00040898bdd06c60dbc5ca893512620f845c04b95883617244a087ab12ba0d5c1b1836f06f224d4498892d16420bb45ca4bab912624044574b958056009c2f685631122224c44a87cd0f861f1448588af12061e4c31f87850f021c4429c83b50de61d74113832488370d5c3be4001928a045420d800092431da42af400180021dda3dcc43d092d00064a281150002106e2e48bec8003251408a80ef0056009c012800112ba066408f87ff0f86224c5ca8b1916fa2502000cbab02ea0f844a280ef1242000448c83e907de0fc449c893501fe0bd45c0834f0ff20d5449883850f7207cc49687e5083602043e68b691216207c4a885970d361dba5d5cb31022a2eac5f6c9410056009c0128199023e1ffc3e1889316f92fae1c1877c9757251408a80ef004e009458c86010f2a242c3e687fd174b066408f41158b5604525c8c13707652d0e385806e822b04542e18958967b195c4aa48238e021d7208ac115173d207e38e8790822f23c44114115967a24d44a28117022a03bc0008919174a05d407f87f90f721f945c883e1170224c42ce892112320fc41f480811272144417a8b43069e07cc1c2892d08361f344858b690f221c745f6441b8052009c012881f1076089420d830e974b00a40138bab12ba2e945c08bea97572eac4988029004e16dc4a08b190c021e5448587cd10762fc61e5830e97df0e143be4bab870616743be4b3d973e251408b811501de2cf41f78b91975625725b7cbe50f092cf62ce8029004e2e444ae8b3d12a22dbc4968b5317d724c41e5842717760c3a5c8cbeb12620b6401480270b6e250458c860117212fae5f58bed967a25425f5c91b1246008c5f4804d125a16742e085b7127a25043be86af129a11ac2b984c906421d4c3444be98b3a2d4a5f3c46b0d012f96552883e97c70bd41d64be18bda2ef45c54bdf954a22525eec3570ef12f6e10486a097b30bd420283ac97af18143ca4bd58c3a2f4e3a087a297a319545e7c48b0d3d2f361048b5897971e445e4cb4f11592f1e0148027004a047c1878bc5907a1ffa5e1c2bf01292f0644a863f177f1f144584bbd91321e143e4890695a32b444854bbb907a21825dcc6090c7a146628c8790907b240441e4bb7920222ea5dac8f5176722d44014bb18b922d4a595cb2b0f252cf62e085b716792ebe1da83ac975b1c4c34a4bab8b6e25045ca8b189753211c486885e974f1f14477480791f2201a5d2c59d0f3e16525d1c3b5084d2e8647788f110c52e7e2ce8776973b062c20b4b9b8f2a147c3c94b998bd217825cbc2ef0759202647d8808972b18544a44b938b9a1df25c8c30b171a20ea5a8c77316a21e525c7c5810a3a1e425c6c7cd12161e525c5c02b004e2e0a5c4c3830ef12e1e0f28682970b11b40374b838a92157a5c0c2ed07060d3a412c3bb0f091f1e3e3882496ff184c26f85e696fb17b42b14b7b8e5a1e925bcc8ed16ef240447f4b75969e20ea5b9c5c90ef92dc6300879496df1ad449e87ab16db172c3bb4b6b957a20ea5b4c6010b292d9e30b859a96cb1c443504b6389c2179a422c7cb10892d863e6890b0f252d7e1858b5d907a1f0c5adc8ed0ee52d66176838106a122fe3e48898912f22fc46e889696af226445a884296ab24044494b53870e1df25a8c8eb169f24344854b4d8c2a166a5a5c90b0f9a2d264758772968f0be417b8020968b0e54429c7cd10a52d0e17a83551246246c201840101292d0616d8b3f8052009c1854b3d928224f459dc48b164d2ce623a8b26966f11ac2644b2f81022cbc3f14b358f62201c0914b338b9a1dda598c7ab12b92cbe3da880902452cb64508b2b91e22442594c47f0b012c9e2e38596964b19543524b238e5a1d8257acaf510792c86176838306a12c7e24585cb0b2d2c76406882d91b220b258dc2db07820c1a58cc5c90b29044616c890b12221f343e2883b10be212c184842702220cca58bc29d04992c5621984eb099e1164589c87f11f221ba588c6850d06142c386806e961f1a14341850b08dd2c062998b00961b1d0c2998094961709943784b098e4a1bc2583c6450dea1b3a582c6450dea2ac43678b0391fa24344664b018586025257fc7ab0f452bf6330802095f719843b74af98cb61dba57bc7330f452bd648088ec95e703e407b8af0918b23744624af183f207ec555caab00192bbe065855c95db0c1c575c1c50d0d2ba6225868095cf102430f87a895cb032c1854ae382c20eb2570c3ad0316178256fc1370bc12b7607a833295b707dc1984ad995a2227256bc50d0dd12b5632e876e95a71ecc0064ad18f9a2242567c2fb05fa0082566c6eb0de20a5c280806e95971f8c564c05b158f1ed43eb47af8f5e0032562c66309c21bba561c6630cca0082560c00d00b61ebc47c87d4957f23ac55ec90d108d2aee3f088f9110d2ae626f8ab78c32177a55ac76d15352ace1fa879295630f2c3c14aaf8916164a556c4db08912aae04087b311f61f8a554c7e301012a9e3c08aa58f8a240a551c441087e1ba2550c48b153f080c3524a9d89162a6e10486a495330d943b94a9783ca1a1254ac37b13e52a4e2d485bf148d2a461b2837114112a3e2d48a64951b2a342da85a914a92a3652f859f14d5) (q (ReplayFast.packedGroup 6 0x1f34456863899c7066431c4ce181aa268266fcbf111d5337607a858299b7224407a87cd113a160a43fc87f0611330e1f08b811359328605380a500c2017c650879099571c443ae4ca98a92156a466c0a501420e1462a487f97e220ea211c38506a109d64d080cb084619a42ce80a7014a018402f8cc30e1e09d44e8887f0ec5225e1c3877890ff27343228423112e26f405380a50eba1eac38889d5033221fa45dc5490ab9225e2ce85c9195226e433b85ed112d21fe4e684230c8a1674302879112161f3445688b90c7218f433b85ed094e26e42e689b48fab064431e427580c2017c334870f139a32ac4ea86451246029c05280970d721aac4d289c90eba1c44637877311d623b43e687c3119a242c45d88ff160e1b443c88677194e1e0421984eb04ea146c0a7805b099e21fc3ea4c6f814a02841ab836b18dd32ae33486ab1955336635589c899af083c3544cd5841e1a92669c0a701421aec62d4897912e158a668c37d0ee5333627285e699932d741874cc38dea273265ec91710d3109c3e5c7cb10d132de27285e48ceb18143c844238b3a071433a87c30ffe21244308cbd13a2332466189a5039a26a465b82ef06520c9406583b519a626f44d08379199a03bc07a89ad069e0f840cc8422996f071466189a5039a26a44d089a5136233440658cd3137a071402f805d06f232dc1ee832488470de408f821f0845334e2ce85cb136a26840cc804906f2047a668c1c506520cb416b82ed076a26b41b083e30662086c2118ccf83322682664ccbd13a21dd46644ccd8b3a332e0cc8118999319a4663c0a51881331607a89a0998702940508240954b2a9445e4cc187060bb41924cbf814a02841c28240997b167433a87c311da071405280a10d72269412083570ee532ee2f485749973153c3d74cb785ae0bb44d68cb581ea2e0e1f183328ceb2e0c4d286750d722742651c2f105e6008233acb83134a07344d488ff11c2224c0e28675194532ce35d89b49963211c48687fc99471aec4da85cd0b9626e44de8549194532be05380a5195b1bcc3b14cab992e2722651c9cd0c8a16742af8ca301960cac1da8ca78dea1e0a651c2d70ed52e0e0e280a501422e0c4e48ca313a208ec12081f304120d5c3ba8387135a26a416c8ca69953172c2e489b508a626e2653c669014e029464b876113aa1c44652c3ef16570cc4595884a99472e0c4e481c5014a028411d8209048219a464b89d506ae26b42ce80a7014a018402f877311d61f3448583ef0f2632863888c94993f0fbc19b4c9d832a034408c47b391f61eca64dc0a70142122c2614ad3833210b23dac7b508a22b4a565cacb0101326623a8584992f029c052806100be1cb464ac70f0eb9324e13f82790859324616c83329707224c5c14c8f8dea2ac2646c7131819322e0c983ed085532261c38240990f03441844b83838a167405280a10d561ab433a824113a226d41c385cd0b9626a44dc89bd134203545c14c85833218f2641c3b7084d32061b88b1a98ff18544e04c7d8faa016a63dc0a7014a1d8a63cc35f0ee531de35b89b498cf18046334c7587960dc4639cc630f0931c655388ee98df08fc10489ac98db1524635c0d50ab931a61bb877298cf177c4e047b187c20eaa3d7c7b10f5d319623d8580917f23d445f855c98c7240c630c7c511de1dca62fc3cb0f09317606a830898b7130c4da487f91f221fa1edc43f09fa11ca1ecc3db00d20f621a2c1b1068a0ca262cc78511fa1f344858ab298af03140844c55841208fa629c5070a061a02628c731189f08343504c2189263082626c50908dd312e2488c490d3e166c398872f020e0252624c01f09221a7c35287310425311e2848472988b1cc43b04c438e5a2722620c05f00c2029c3878762987f294c35d8a7e987b00c4019893f0d6a1aec4a9894f187719543424c3986e6012408f4c3794da17245304c359866293435d8a0098671ab4618c6af13ed30be2ca84b30b3530b6244869e9857117c3424c2986e21dca613c5a3171530964768a989847195454b487b91ba21ea610c72f0d3d307e3798680983b0bbc56a4c1b841e0d4260cc4750d51305e39686a0982b07cc1984c1387ea2f5a608c9550dea2532607cb5511d930361f787929817197434f4c0986ae1dea603c1f306a130163c08c03969e23f2600c72715fd2ffe3e6890b17ad2ff63028bfb87de1e525fcc60517ae2fde596858097eb23c44504bf3800224a25f8c90d1139216e3f388d910b52fb62f4882497c319043b74bdd8cae1dba5cac0e516fb04dc0644b5f8052009c16c8b5e8fd7079420dc657022b1c043414001800225641be81150835146628b85188f8300ac0138b7c8837009c012877311ea1f244018ba4822702043e087ea800303bc00080f5126a2e5408a811308362f7259ec3e117ad2cc61e083968837106c1b789308837106c5c08b2103e60d5c1bc892d041225441f082ed1246246c0118b3d12720eec5f089410b9a013c49e8bed0f9a242c5eb8b3097db217c21482c70d5a09040f2894c967b0f84202895d17ae242c48887cd0f8a22444618b8b1282173449e847b0ede19043568bad167a25325cac00101ea24d4077811517da06645ca489991321f244218bf0972b2e245ca4bed926a2fb43ba8199004a009c08f88010f8a218c3fe87cd12162fcc5c0834f1262) (ReplayFast.packedGroup 6 0x36262ce8caf0bd236244d087ab13aa18140cc8639115e22cc48088b511fe245462f8ca117f626a467789ac917b23c445e4d89814e02943b0872d13aa32bc2f486051a613616189876e9aa72444400c8f1100132be6a98caf13a226f402e80610b9217fa6bbc3ef1af9354e4e087cd137a16546bb80850106259404380611342042462b80c31b0a27543b78d530bce1b843d487a31b0f1e742074d858b2a030c4d6808700c2361c1f083f51b0a26c26c3c595018603bc4d6878d010a020c0438061082e06641b18d8513620eec170842717520cca6c2c7c907661dbc6c1c6e70bcd35f616c8c5f06b235ea6bbc9bd195e27443e6805d00c217fc2e48b190b2604142e48d770efa272402e892712ca021c1c1838501d226942b987b9166e1abc4e2487991e221e2657ccaf137933ae2e38aae995f33ac63b8d7d195d360635b89c4995f17a4693877311da240447f8caf0f0135fe65687809afb1dc43d64d7b920634041994d7981ca0c9a428c86b10a135de57e84911ad935d6077859a98ef01740308c770bfd354e00e80c3199931de05380a51aa62724396875d1aea197434f8701091631dc4e24d75992e19546ba4d538d561ac44e289b50b8e354a6bac76f0f9a0214041872d0f521e8c350879d068e103a6b9c6e7076535c6041805d1adf031c09c4d6d8ede2d1e4938965168d35ae00e84910212166a6b4c2ed0edd359e17a876e9acb114c2b14d63924e2594651876e9aab24046aa4d61833218fa6afc0a70142259404384c70992117424d4d5d85fe1dba6adc0a7014a1bcc37a875d0e4a27326acc2030d41354e3588d529aaf0bbc5ee4d5591fe1e026a9cb3713692f8e1f083ef07d22f8a6a8c3490edd353e0f289a8966f029c0508b36981f303c2ad4ccf85e61dba637c3e90f252bce1998af306611f963f2808095872f2431c480386fe31bc4d247c5916a22ca3cec79d13811f0e40189c88f3b1f1420289ad07c217a43ce876f05de26a41e583590f0a23fc3e18861199e109a3cec05d00c217fc3e28405135a1e743e680a701422bfc4e8836515861dcc2ce85a90b7e26f44da8593091613244e4846b177d2b0e3b685e912ca249c47687c311fe2b0c4e687810f0a1bd41da89c51a9e196c32c83b1026e0082561c8ed0f8623fc3b687cd0bd225944938ac3026e179c3738ce707611f2600e813719991f163d587c90f9a018402e89d10bfe1f14699c7270f511f163e685e91a9e0eac16b82f505de1ea44d689a906ca317c1e589031a661f14065883f0611353e042805f04d207040df876e96072c0c3684d4d864e0cac0f2838c9a97138456283a70bcd349623286808f93017c02e87c905de0f7a3e4c05f00ba1f241ef48038caa27123e4c7ab1a4a26b402e80610bfe0ed43e6808312ca27441b28d4b0196159c07289a10212170c0cc877311ea1f24401811901ea16544de4d4b86ca1f342f48d330f513526379875c9a671cb44e4878511fe1f0c47687730b3a16fc35585731a6626d2692c3b50f9a17a43d4876f0f562744396878511fe1f0c4768d4906ae34926a4c9c9014a02840428965069a06f410a86ab048207944e24d479a8635162d589a09a87333c31c4d4181de161a69dc357198b33141994d1b8b622682620c3c10f091f3669d86010bd21f343d58d1b13a11f3669d8cfb0bd21f344d68c4113a2029c05287770ef21d842e683850e5a26d469ec9a51a731ad44e44c41814e029469e872d0e4e27243b18c410de61e0447f87c311da34e469fc6b1136934e605380a108d613242ce8ceb0ee51f362f48cfb0f9a26f469d8601014e029469f89d10ec21c9c1b280a7014a02843b18c410de61e0447f87c311da1dcc2ce85ad1a7134fe69e872d13921ddc2ce85cd134226d407a819908f618e42c38bf1115934f605380a50ec134ee3e68087010618a2698c0a7014a34c269ccb37136934de2e487769a47020c4b280bd021131fe4848845060d1f366918c7f0c0217a404380830c4e17644d689d5010a020c20b8bfb12161f3447e8785076a0f2c1dd89a9172e26c269ac0a701421ae42648d3388d62712692cd270ee5348e69189d119d63492694cc030f0934966928d2313a234a43b94d318ec61d843798d2f8e2234b63c08d2b98061e42694cd2313a2349e2e189a09a4b31fc69189d50c0217a405380a511d623b43e687c3121623fc3c887810e221bcc3d6875e9a4733ec2e4877d18fe275430085e9010e020c02f805d07060f7c4d483cb0f0a23f43e6890b0f2a0f841f489b105ea189c2ec83ac9a4318e468fc7851a3b2ddc4574d1b91de268268cc2d9060d345e17a83aa9a2b0394195441d883a18e2477c5c311dd344e67b876e8dc71b8c1d94d1183ca09025f1c9b117c626b2687c36b1341343605380a11a17122c2e584c69a13172c3be4d078b6e338a682c23b1342071406a830a9a072444680c8f11095230e47888c299ff19743744cfd8b7a334267dc06100ba17fa67cc05f124e06d40f4484f914a22d44274cf7803600743334cf58caa325a679c89f12022382449c8930f8622bc31c4ad98a9211ec229858115b2156a678c0a70142021c4b28061124e126c23984c295fb2594493865f15f933be1768ced8caa1dba675c37d134133a64e48bbf8d562712477c37d03321dcc31c8bbf11dd339e1da878499cb03d40cc8583113a))) (q (q (ReplayFast.packedGroup 6 0x6be46e81ae8ed7239c3b5481191ca1daa407c8e30ed51fb646f876a8aa722342a947e9911e154a290c8850a4110ee436843a85d720e417547e7906e0baa0d7c815035d1f7e40981ae82f720440bd4151901e054205dc7ed017502063f480808fb71f9c040405b8fbe016a3ecc7d900b51efe3ed805a801b1efc00647bd8f7a00323ddc7bb00191ede3db800c96171994585484786d6211a088c35d0221388e32f8d249bf3197c3404c4b8032312a624c01918912bc601d8af09b7f01146df4d13818e344a6b5c0191ad5371e32b8e229abf17346af4c9d86de32721a2c2f706892eb63258bac9b7b01146de4d3185ee371a628c66118a12d7e1af8b5e985316a46144b0d808a2c3207ec03901f92c2632e8b08859b027416640db804e036a06ec02701b9074601481d083ab00a40ea41d38052074a07fc03901fd03ee01c80fa83fb00ec0fe4481807a120222cc02b08b12c560158b1488af00ac22b445b8056116a64cc661153d037e01380de8a7f027c29f404b804a012a06cc02701b1315e1438df88a0f029c28347b9808a1ee2626c0331899311e0198c468a8f010462b449b808a126a24ac045092912660228498892f011424b42d5814e151a074c02f01d103ae01780ea8337029416a40a38146066a026c03f00990676051819c809f00fc0274b1784e22c5a580c04516010426020810882170104085410f8082043a086c0410219084e021821288df00cc23740ed805e03b20f8c03103e1085e0218216842b010c10a4473806611ca238c03308e107be01881ee83d700c40f541ed806207b20f4c03103d1227627e8d3087b700cc1ed48478b6203d43b988eb121a211c44e8337066607cc3b48c990d4d38f617a8dc89c7706641b784269c7305842ff8e3780da0f7a71ac4df0bbd38ce29a85270ec114a63ad85290ec538c635b8a449c5f19743544e2d8ee6170c4f04e2b86ba2b72714c43d0d49389e5e4863c91a3237446848ff91fe1dca70ac22b09852d2e5a58674919f0c1c41fc8f1107d1f8e48088ce8faf385c38c80810fc623ec3eb8e150df21bdc02d4e2588d21a22711c7070dd213f434048ff91fe23b2710c4910b9d387e0c283ac9c3b033408c4e1b8e061c1403747e18fc2020270cc28b04d1385e2f983d30f0938563c1878107a60f442f8805a9c270abc15683309c230ff4707c60b0f29383606883d30611382e0a683088fbb016c45487dc9c130b1c1204e0785b203d41ae8335109e161a702cb77113d216e42d80808f671ecc0064ac780b62b1c419487191d221c2701c2a1053e0cc2700c263075537fe06583089bfb1da466e4dfb88ea161a6fcc1b303dd37de3b686570cb609a41d54df588ea1a7a6f9c5e90c7137c607a89e09bdf121434f48ff920223fc3c14ded875e0bec1344deb8e261e426f4c53f15772aec0404de784ca0eaa6f2c4830b2d378e0e283069bc3170c08e4ddf88be1a026eec1f3047d376e30085929bb3120c2c94dd78c2a1ea26eac7fd0239374e5da811c9ba30ed43c14dcf8d6229126e6c4690d012b361d983ab02aa2b325a1c70d1685372e04087e1106121d647c88749b9308241a64dc7841e0d52209c18703162c62208c413011e10426e2c903116217cc3c281470c71370e307879499ab198466a4dc181ea16bc2c24dbf892a1494299875c9b7b100c5804dbb857a09a211ac235099136e60c584149b6f167c6544db586520c940ae80ea9b670eec51f4b0f961e36c601986848a0f141c2a34daf86c236b61708dab87c60cc2470c8e10ed51286250849f0c6d36a60ec8682986b30d453c8a4b0d6a27fa5e1c0431785369e39a8da5880e1e926d1c2d10e6a1d826d0c02f006615ca6cfc98901292f165e283089b3b0b6c16c8a1e9b3717242b84d99881a187c3d34d97933202526cac1870b35364e3568a449b1f007400f8d5c9b0f190c3228a808fc323e43f04d438d5a29c2698c43f09c933ee53a85cd149133ce3b58cf30b01330e01780330ae92efe4e48bbf13aa27143ce89d10f9a029c052808501061ae44d2872d192e1d843d4865d0d4208246c34bbf8f3a32bc2f486050f1a1eb46984aa7977e2742485c08101f61f9c46c87fa91670b6c18348a1880a0d52425c3a302711e7667d8caf0f3a27243e685e9121616742e689a1136a11ec42589d50c0a066431c88b1115e22cc4788901116a228447f89150b0e317c5eb8bfb01de330c4d4484b814e02943d587a70ef21d8c1f086f3154e0d5c42586b5134a0e141c389ad13520b6456e490b92162754609c7ab0eed242e2f48caf0f3a33ec60989c90af2357c4da85a7014e02943028d8f0eba1c4433a890b121a22b46a14d8f8de61c044e68713180a19d269dc70f19471d143ae4c138af2304c4e24ca18dea1e02609c9c90d5a357c4da4acf924e2594651479d994219744e08caf0f9a0174493896500c217fc3b782d71b1e2b3c5a389b1135a364c2e6877d0f3a275460983f51222340469d4d938cba15e44b28087092a3646392869e9b1f197427085e71ae20e9c5844823814e029439288228f3b328432e876f0f9a021404187370f461ea43ce833b081d36362e68b369b132f7c2ad489591e222526a3c3a70edd32866c48caf0bd21ddc3d589d50c0a3284485890d115a351a6c5c5ab19c532863d589d50c0a2f5c5fe8ca107d226b432a8d671361) (ReplayFast.packedGroup 6 0x3cfa7a5c54d019e15727a2c5ed1882240c44a87c1120e1f1447e8b4f174e20fc16d83c11e2222cc77e83bd0612265c4e781c7019e3d125c7c60d171d2fde3068bf7103d3d264cf89671e8b3d14789c6091e253d163f08f4515513d1e3228a189e8b31f422787b29e8718147824f419dce31ac79fc54b0a9a1eca79ec0b301fd3cee32a8eb109222c3a79cc7e115521f943db8c7d1dce113a79bc1b904cd3cd6424890f06661e545b4c0ef16d13cce1db8f069e6315245364f2f87c628c2796c30901aa27ba795c2f705f22372794c6bd14a53c9e1bb89d69e4b0dcc4f64f239e42083c2cd86131df13c8610784931df13c7e2db89ec9e3b1abc5414f1b872e3c6609085e09e2f0aa4565444f8a96113c2ad4f159d2602cc1cb4e938666384c74980fc9e27146431b4f118b6a1dca787c123163a093a786c0d512553c2e2e584c89e13152c328880e9e0f035471d8bbb97760c2212dc66504b61baa782c5490b053c0e1db8193084d3c0607a89d69dff15244074efd85b60efc77dc0d706113be600c801500853bde1848141072d3b2e342868103623b2a77ac0ad0245045632a81149de7195c38486869de319543414eef907e2e9c1848773019616742b8413f922e1f2c4878837122220fc16d83e9076e04fa776c141165f0aa45974ebb85b60fa41db836d1d761e5275cc0ad1d713bae296889c917f22fc3b94ee9902a245a773c5ef0bd62b221dec2db07793b9617c876e9dc72d5c2b14ee18a9615343d74edf8d762922635c5b718d53b763008edb81de2c6276cc9c7131e2b2a76bc6bd14953b5648089ee9da70edc1844ed19d1a1dca767c53d0c6d3b3634286811d970a540f44ec998a60b521dec3bd1d8f072c1834e958b3e15244888915112a2fd474a880e9d8b167c2d38a449d872f5c71d8ec18f96245a75fc2e106c20cc275ec2c915953aee488890f122e20fc41b87cb027f0c241cb8e3b084e04fc05681671d73048c06d87f110153ade1fa83329d6b192c3898839121e1e42759c53309293ac632a869e9d5f11ac5294df59bea1602756c6550d013aae29282d49d5329ac753c6b913f53a961fc83f715953a8e3b6834e9d43036c74fc7bb0fe53a763f887d89d37027c04d863c9b3f27046cf4e958f8a160421c863690e711640068872887310e428a855d0ab6033c24f84ef1d293a6616d88389d2f1edc4054e9588b221bc43a87af0c9e1202749c7f90fc93a462f584550ab53a3e35c89fc9d1b0dec745c37113e13a26744836906ea2822744c9f106be27ca493c3b7124d3a1e53b8e858c0a298a741c2e106613a0612b86ec9cff15cc21e85969cfb149c29884c69cf7397422285969cf30f8c73bc3bb08492b361328acc9ceb12e43ae4e7391be223447088d915322de46534e7181ea161a737ca2d0dea28a2736c5bf13ed39ae53f86b9140d39a615e82c10385399e10686a89ccb099470d86ea9cc7386c3744e618de224341334e5f8a6214b42244e5d808a01042cb4e5b8312043a72cc1990c75395e298849a9cab3924729c3e90f29394654486f514fd393e0c281389c9b2a2453f8e4b8776329a724cbfb143d36c60188db09c8f0fd43ca4e45811e18a2721c031005e0ca2720c6650c4b0bc43b746218c4a02443104e3f811a02243144c578cc61dba625c1890215312662485bf0b86277a624c9ed0b8229424bcc98112f12b6632f869e933b26744f9836313ad26761bc836113b526662d58638932b170c4f3499193ca03d4513498d8ae6057c2b649658f9a17e44b24989820a0d3a4c2c2850dd526062d485c313c525f62d4802092c7006c179896292f329ac2d589ec92eb28442d48a1a92e300c4017832c92db011402186a88afb15f419a48fb836623ea4b4c1cd163525962eb85fb121a01ba4b1c0e512970ca4193829303d5249e16d836d039a0c1a48fc65708ca246e2708448921b1ba414586f0920306641bc842c91f70a1c0f448f985c20f8c1b081f706622ea421248f18cbe312a474c65f1891239e2d08ad88043251c01048e39286238a470c93711c1237e4ad88de91bb257c46e48d992ae236245ac93f116922a649988a8914b24ac452488f92a6223a446c94f11192216497888490db24ec436486b929621aa04ac92701292176493885c90b3249442c403f805a00fa01ac91d00692156011885491cb00c462b404d805a0132027c02d009d012e04c80370095025648f80948033006404a4017802e025200ac015012900864c2802091c7260401048e192ea008246fc999004123764ce802091b3265401048b592fa0082454c971004122964b48020911f2644010488d931a0082442c96d004121b64bc802090d72624010485d92ca008242cc9630041022e0458020811302240104045808a0082021c043004100fe01f8020806b00d4010485592360082046c08d00410106020802080b7217402d400d90ba0032040c8a901011ef645487bc8fb723643ed47bf91b21efa3ddc8d90f751fa647487e88f6f23a43db481991d220623fcc8e90ff11fc647487f08fa723a43e9482b91f620aa2a9c8f90aa51f9e47c87e6905323e4414481d91f220723fac8f90fe9203e478880e8fbf23c43ef40bb91e202ea41cc90111c120de48088548fdb24343f6415190d6054240ac86b10b120164358804887722d421d417b916a05ea409c8b51149)) (q (ReplayFast.packedGroup 6 0x10d422d4bc782ea05ac08e44ab8a7611e42554bc582f2180c55448798d5e2a1221dc5e913a6266c4ae82db11660ef418481c70fba032c4178d9b0ae215d4536859d0b9a112c4f78a53019a01247aa854f08ee10ec365839b0c5b215c43c8bf5095618b42c046cb82e2302221dc2a7049e3cf4365843b102110de53082db07821ae453f8437120620fc5d383090ee6032c5a2c59d0b7e3abc2b944378d7229fc5308c410bd210dc42288f70ee620b62ce85bf1eae294a21bc3c114c21ae453f82db0612032c2ba846b1e51001e2ab83e9000e27e421b87e986de275a3bdc017110910de49689a305b60f0477b84370f2a2444487883f16ee20dc459830918820e5c1ca8273034602b42f887d90fba1efc40c882f101a074c0918ca700f6093a21bcef712d6268c16d83c10c16182421b890311fa20fc4298b4f06120e5c1ca8793015a2cba21bc60513f618243058ef712d624b44d183c118821e0c2f8862b00fa1dcc69b8a0480fb0b6c47688eb107a20dc5a788b3072a1e4c1408f16800f0b6c1e08f7b000e0d5c1ba837300fa1e54488890f122a20fc5fa88370f8a0e5c1ca8b7705b60f046208e170f0617c413b89ed12ce1dec2ce8f631d3624a43ec87bf0fe2203421b46cd802e237a03ec60513da3d8c3bd40079ef60b6c1e08ef71bc2001448188fd107e214c5a78b3f11660ef41848397072a2f5c3c98795038e02b4154860b0246202c40687f1105a036c12786cd101e1fa40038f751a6e26ea002cef705b60f0462087830bd217c45a280050f2a24444878915100220fc41b87c5167e0c241cb80cb015a15c42ce8e9b15921f6460488890fe201f40b781671efe036a002cc410c5e18ac30286010bd20b6c1e08bc7000a02644dd8d9b1632267c06580ef178a0472002cc410c5e18ac30583c10f062d142f88ef705b63dcc3df8005007200dc406812312ce0e5c08e880110ad3bde16d83c11ded378616d83c11bc23d6448188fd107e2e9c4298b4f167e22cc1de8309072e0e545eb87930f2a071c05682a90c16048c405880d0fe220b406d824f0d9a203c3f480071eea273c7adc5c318d13d6616d83c118821e0c2f485f1168a3d647ad87951222243c48a8801107e340441b87c5167e0c241cb8ac90fb202b460488890fe201f40b7816701b60ccc51785c31efd3d6e6208f6f0c5625645afcb5f1269378616d83c1065e3d6c48188fd100220fc4298b4f167e22cc1de8309072e0e545eb87930f2a071c05682a90c16048c405880d0fe21fe441680db01fe093c366880f0fd2001c7ba809b013237844e74f5b85b60f0462087830bd217c45a28f591efa1e54488890f122a200441f88370f8a2cfc1848969072e2b243df80cb015a302444487f300fa05bc0b380db1efe170c7ad4f7f8c7a0474024853e9efb31041e0862b0c5e3dbc5e3cbc712513dbe620862b1ede3dcc3b989969ef70db47bd44379e9e036c091830d02de071c2c38583086e1eda77bce17120623f441f88531ded3dee4bf89b712820b6c4f08f771eea3de609f87949eef385c5f28e0c9eeb182430582db07823dcc48188fd107e214c5a78309072e0e543c980cd165d3dce304860b05b60f0462087830be22d1456487dd1552234c7b987931222243c41f883718120e5a7b9c2db07821c6c15483950dfe215c41f8968968b0b6c5a24f719d3a036a716c9b71282297c1ba8e2d1edf0b6c1e088ed11d62ddc41e8837169e310470b83970f2a17c43058c089edb241c3e286389d9f17c47674e1d92d624b44d183f707f20b6c1e089d70b861dcc47688eb11ea2ddc41e8837169e2ecc6208e170f0622cc18485f10502033470e87bf18fa1f743c8880d1052234c3eb81230dfe0e6c0e4824e9ed702ac2a885829ed31c4c5414f678a7618f27b2c0cb1b353d8e2e489e29e7b1b241274001804e0094000811a9c3b0fdc1fa83f905b61824302862f0fb62aa45e3880d0ff62b2413b839b02463cf470e4f618ee63d7e2e1899e9ebb11ac3444f5b8b3a297c53e857308d631227acc2db0782273c4db86b913863d642ce85bf1eae26ca7acc77311da20f418480cb0aea11ac35e89b29eaf11ac2b64f5591660ef47a9c1c715813d3e2a880b30b053d36232856c98130b6c1de83090f7e02b440681228aaf155c5038c091e930dcc4f74f2d82d618e2604c5ed1882240c41f82db07823cb22abc3e90aad015e16d890311fa20fc4078853072e0e540d686cd049e015c0e58123019e0c325a2c3bd04ee2d1441d455785b60f042f68c41120623f441f8853169e0e5c1ca87930f2a0aa430586091e8a3d242ce8557134625ac3ed880d18123d3a2abc90307820db4154883f05b622cc1de83091e9e071c2ab880d101e20b4366824e9e9317b462088fd169e1e54304860b0f260f0416d8853072a0aa41cb89070f8a240c41f88950f823d2c7a489a312d61f6c554880d0246035c186855d03463cfa7a4c8951e961e54304860b0f260aa441f82db1e920dcc4cf89671e993d4606b830c9e9b1f6c554880d1e993d2644a8f4b0f2a182c3c982a9107e0b6c4598efd077a0c240e380d51e913d16304860b0bda31044818ba71e8a28147938f109e8b3d1478fc5b51e3d3d3e16d8efd0612033c0914f458bda3104481883f112a0b6c1e087c11e8a0dd44cb89cf155220247a58f4d8246035c186855d038e) (ReplayFast.packedGroup 6 0xf0416d8f5107820b6c18480cb140e10dc5458f7b14a63ed41de8a07086e2a2c1e082db0612032c7bd8a530aaa274c4cd895d1daa30dc4f786070c0638340cc8c090be214f46208d1d0c7d30266438c0915520f947c84ed596360f0416d83090196281c7c58c4112121f2c1108ed4877b281c21b8a8b07820b6c18480cb1ef6294c1de8fb58b8227ba1deca07086e2a2c1e082db0612032c7bd8a530aaa0ef433489d3133625747da8c3713de383406681991f7217c43ee8f5511a6153c23b858119e6227c3288b770dfe1e0a7dccf6d18813ed606583c1140e274c4cd895d1f1631047db8907121214f429d87c50f96350431c8ed51592064c1648aa89f1717a42b84f7b8b9a3efa21bc3751f6210da7a8cf5114c11f4e3e987d89dab3b545034f798332036a7bbc3e515953d4677b89ee9e7b294c2ab8a849d7311dc7de4d41832e053431c4ae588d61fa62e3856c8fb702ac07e41ad838a2b920b9c1ad1e7904fe41f830880fb35041a74005800a01f44fc83e91f6901f6002807d07d227f409f879517ae18044fd89d706de3dcc73688610bd21b2a09fc5550fd204fa02bcb77109100161e082db000a0fa43ed8f7b0bda310447e8853169e0e5c3ca8b9b0f2605cc02b47db87820b6c7bb83731d723de202bc967133e0b6c47e8853072a0aa41cb8903107e3ee404087db155220bc40680570a9a3cfc09181c71ea13dde2f68ef71eeb2f946204eb986e63ae416d8f77128225fc7ba4ef786e6317275dcbe506113ae64db85ed01aa16dc7c54005878201f416d85551d76182c1f48fc306da3bdc002890311fa20fc42983091d720e5a7e1c55506e600141b98fc192121f2c7b94ebb8aaa3aea7dfc46b0ae53ef62a785809f772ddc79a4fb9804e00a41864fb79882347431b4fb593ae3cce1b78f329f3715242c04aaf8b962aba643c373190e0ef45644f459f26366a793c6010bc13c962e68f569cdb366c7c985e09c5b3e6c2ef4e1d8e021a026f0c7f101b501f603e8a051e4a0f0416d8de107d2297c2f68c4111fa214c5a78397072a1e4c70e87949bc33784502407d80fa0dd47934e1d85523d1203ec3c11f6201f4488890f107e2e9c5bb8b1b0ee61e0c0e286730de638b44fc8e6d1eba27fa03ece2d12d624b44d18e1d0f2a2e6c305807d1f673d6c4eb407d9dee0f044768b7718821e0c2f8807c9c5b3ec46f083e91c593ec62f68f1116f231026f0c3e91dee15541f48de09f5f23ec3774fad81660e5a7d5ca870c8a29f27d4c3e91f4f0edc71d4fa585ee3e8e332876e9f430bdc57c458981f6162260cc1f318313e7e2488ad89f3b06140644f9b830a17927ccc2110d413e5e31e84f10c713e5610886a89f27054c05f80e89f230b6c1db8e3b072e382e41b8860877f0b6c1df4b2f85b60c241cb8395019e05cc59743bf877e382a7c7c4f91591321e16d83bf190d3cce16d8f329f17027c04d80990c7e047c7c0c80111613df612186ea800f001c50e8f811efa3e2c48b4f8d87861e0c13b83949f171f2c4ec877906ae3e227bec007143a3df45078f811ca6181469b8a109d6f0b8475b4f8987d23dca7c0c00713e2286c7c08911174e27641bf8f878b861dca7c0c007143628747be8a0f13b23e047294f8581c6058a7c1c4f315953e064f8837f0b861dcc476883716ee269c4b789310c02182c304860514223e0c2f885f31f021e4c7c28aa910122b241e1878304ee0e541cc82e902453e1638f8a170d7a33ac5064f81934e25bc49883f715522b241e18f810f053e0e4f8837f0b861dcc4768b770f023e0637986b90d661af450a8a170aae28327bec9f11efa0de44ec4f7f89f60b527bec3e91e2e24243e589d91ee70eec7b7c199084d3d664d480150032005c4544f178bda2092777c5ed1d5f3c446b0c8ed168b2ddc412482d8b5229b2365cb77188118b62f68a568aaf19545f3443595921f6443884348877170c4f2416f98061e52003c007140e3d242ab800714c2281c4e9895d05b60f0421d8ef70d962a2c316883b108621144298bb312120e5c1ca8c410f0609dc2f887bf101a02cc4f787770b3a17345298049023a046c0c88ef4816705bc05981228c5b29843658a8b078218b448487cb1c7627ba316c3c105b60c240658ef713a6266c4ae8c410f0617a42f88d9b0ae215d4536859d0b9a112c4f78a53019a01247aa854f08ee18b41de87dd105e22cc0e382db072e0e54604807b02e63cf467946cb94c21ae453f86cb108a242447b8c410ee617a441646cb94c20f0435c8a7f05b60c2406586cb1882240c5d38b450ee51b2e1e082db0612032c1de8a610d7229fc77b89d312ba17a42f88eef0ae215d43ec88570b3a11ac3f883970ee6294c60480ad11ea05bc0b380db1766116e024811c8877155c0038a61140e0b6c1e08437151610ec48188fd120e214c3e289ef08b63ddc365445b8be2116a365c2db107e0c244f780cd140e22cc0e383bd13a6266c4ae86cb0fba3d541cd882f054e093c328880f0a9e34dc536445b94c21ddc2ce85cd14a614f46b0443b94c2281c21b8a8b0782310470b87830be21bcc21d88411076210c43d8bf11766116c37c86fd151229fc32b86830d0223ec23586eb14a61c945e3c6b51509116e53089d31336257456487d910e227bc3bb859d186e17345298049178e0f9421acbc5155211e425585810ce2)))) (q (q (ReplayFast.packedGroup 6 0xb64492891d004620fc6808bf51fc20c1c19a847703421ecc5e28aa908f239c2783c00f0022004c1e58199126e0b641ac8f07084e238c43190191a022b744a350658212166a831cbb310cd35962dd8d64a0c3004c00780110b6e229282fc11b19620cd282ecabd11593aee75d8782a0b71c643f0504d806600c4359904c8f63090c3d843fd87fa0ccc0bb8794a0b31dcc66f8584a0af1ac444750558b461dca829c35f1f61414621984cea09f2de47884f2d8c0e3cb207cc0f90b05330e2f48cc2a09b30ec4a9504b99ce0caa824c03300621a22823c7ed11d541162ef886a9e070f9c781504387f2383a57ac37715e941062d188ba89e313bc2788ca8828b40e42138149028a22ea81cc14f029622ea812c3c111fd384e1fd8e130f25019e03388ed16ee25c48124db184c61baa4b8c0130022003c2f485ed1986238a49dc3ef0661019e49d897106ae004c008800f00ce237c3b68033005e40e42ce8db10ae6253c4a186ab0d6e168c4a988b5179e008249dc97106ae004c008800f00ce237c019802f127640e42ce85730b6a250a49dc0130022003c49d895f0e2223ac5a78c6f10da0bd460689369277004c00780110e5a223c03388df0eda24ea81dcb7720761e0281fc6b9110940f63928bcea0772d5441c866d0ab540e60098011001e019c786c77311bd25c60098011001e25c44548f0d11c6004c008800f00ce237c019802f0aea17a46d0859d18e940de3b9903591da40ce5bb8c5e9e1b004c008800f12e222a41e58f0ca03b062c0c283ae9e1b0044007801312e222a403388df06e20b5c57a88a492e30194031901c927736c4355894e90971cd442540679e1a24cc177806712e2019403183dc80cf3c344998067002600440078387110a24ec2e58c3ca0631a7c817c6a50e62084a49dc0672032250c3bb8f0d12660bb449b82ef12760f8c1ab82d70f56257c2f68f3516ee4092324c6470c921eba786c0130022003c786902b86de2292786c0672032250c786902aa05b1abc442502b80ce40644a182d707960c2441f89030bda4092814c3cb0611407617783dd12e121fe2a485a501aa21fc66e4c6d8b3e06644498c6ca0370cf4352484b8e660252033d01b128e018c03385fd10961804302895f0f564072813c3cb0c7e34743c5484ba03617a403180670bfa17fc6d085cd0026003c00888a5127e409c4a7859d10961ab4447484b929e251c0098011001e212c4af90290e2219d44878b770f021bd439288d8a053251c3b680630026004400786a10d3e07cc23a8495012214c429585e702720bbc17a88a91c0e24da425c76d00c6004c007872d0d3e125404886190a561ea442585e6a03b004c0338aff18021e9c39a873309ca02540c185e6a037251c66189430a92406c17a893b0022003c00982ed1152250c2f6882512062254635892aa037330c4a18947126e24ac2f6859f0a92004c008800f01ea066480e889b121231ac412901aa04f1db46d8502580260044007882510da0bbc811cc5f115140863f688fca03f14b42f2501d86c60b5c0098011001e20144288119066603541f1901b92660bbc43650198b92368280bc6051ca940561bf87728e131bf41e6878a8e0f1c24383806ea02701ac034870ea0230ed4195500f88fa11fc555500d825e1792805c6b5140d40263808758a00f10f424d50058b56180c7385003950a40063578a069fff03d44f74ffd8b4a31b27fdc3ad05120eca152c2a5034e09326bdc3ef05b235ec5584ff98ece0c1a7fbc38316420d3405e840302153fd620283aa9fe713ac22b4ff18c920b744074d918cba36427f7c3d10dfa1e0a7f6c64905ba20e27f5c38306993fa60c081089fcf197c33088d882f305e45544fe586660aac19a44778a9e11dc2c24fe384120e1411e4fe1819a0b7c1844b858ae215cc0b08b849cc31db47304fdf88ce1fa27eec017003201027edc44b0d113f6639286a09faf00bc01985769fab165c29887b89fa717142d78a6a9fa311b43404af58b7a03546348af506113f3e2d18f0484e7068c139824e834b06940e94b6196c223f242bc0bd01d11b1e42b89110d8d3f3640288a68d8f0e5436387929f97201c0594fc9902a242262ec36f18b93f1e2a489f89f8b110c29584949f8700f401c85849f6b192c41c4f9180b6222a1dec92714dd001e1de8a1d13e2001c7da86010c0a284c5088fc3104a3e444844fc38bd217b47368a0e9f6b0fa44f88795122e3e463e589d91edf0de47c44f518be60f143c240078f5a001a7a4c2810f053b561bc8e4d833210aa643c1f71d0525a62b6887b887e13f423848419f2615d221bc3e91edd0ef60028a071e920ef221acd1d0c750ef6503843715160f041de8a7f12d2210c422883d17661f1448488611882385c3c18e4d0bd217b453089ef1ee610d41f1859d0b8228c42b68a5308ba1abc7958ad5150910d62f68a6112ba17c44e986fd1592266c0cc8f7312020f941f38aa9086a30dc2e686031ece294a21ac5ed14c23e2c0658223023d0ef6503843715160f041de88411076210c422883d10f62fc45d9890910c2310470b87830bd217b45308f2514a63ed421a89ee9813196c0ee8682886b17a42f68a611e4a294c2f883c1140e274c4cd895d0092302461b8f7312020f941f382cb086930262f485ed14c23c945298f8b0196066461c43bd940e) (q (ReplayFast.packedGroup 6 0x3c7ee4707801e1c1a5c2c00f1709386e0078f209b6b003c77c4da1801e3c8a61ec00f1cc92b360078acc8117003c0454b43801e38fa588c00f1cc5259600789648113003c0444041801e0102046c00f0119010e007804292db003c72e4045801e01124abc00f12d9254e0078e7a929f003c5a14937801e386a499c00f1b6924be0078b1080df003c03747d181aa0664011902d023e3d043e8804a925703a42ba492582c2055c1d7491d8a1611c244cc00f0b92397242dc37d03322e823e7cc6110c51ec60aa81388a2f0a1c13341798a2e05e2351c32706560e1c0f5455f8c0a18da1e4c3cb0f150f1e0078043008a1aac44782238cba1c943514195801e010c02082d705b20b6c47088a110d9008e0e482dd0615004e07a81188023041c1a7400f801e4184011400f8046004c008800f11c616746d040679eea2c6a011c023125500be32e873b1b61008e49b8067005e253c0098011001e008c4998383070240fa016c7370f49008e00780130022008c01688e280630604085402d8602216c4a98067005a00c4032c903156100c642d895312ae004c008800f174e3c340098011001e1ec44428c3d0b9a3682016c02f129e24dc0098011001e1bcc37a88d90e4a19745ed865d0e4a24dc0328013071e40646c886a10422066c3ae8dbf09663682011c0d5005e253c4ab80130022003c01183c7205a20f443088ed005a2214165890080470354017894f12ae008c0e68899006100ce111842c8063255c4a1402390b6254c0338957126e004c008800f125e0e1446f802d11da23d45d98022805b004c008800f126e019c1c288df12ae1dca011c92f01aa00bc4a7892500462d5441e8195079200b422a845315921f440258ba4805b2d5449b8209005e253c019802d0026004400780310abe152435b8021116a122c11d84c30ea21a9a0cac0d5005e253c49280230ed2157c22a845308a224743e78c7d0096065408f502d878e073c1874947892e166a42dc02f129e004c008800f126e019c8168385128d0ffe42d83fea05b00bc4a780130022003c816504d820e0d52815c60d103d390e3898792998714e4163875c923b247401182df05ba1eba603c539098525c6163842492bf03bc60349478d56237a4a1c5ed12bd019e008800f0026019c45489471286255c2f68c5f12062254452895fa0d61da463549478026004400780671152330c80c8947114a390c4af81990c0a25c431c8d1d18bd390e009800f0022330c4528067115224dc017894f0026004400783cb12e2390c6208ca710da23643d58727080a1e92721c199120e24243e287cb211238ea661c0130022003c46f89570ee623b45bb8011001e004c03388a91986317a4adc3f31595255e008800f00260d5c033902b1151212e2f68ca880cf019c72147b1926e00b40188fe2855715242c2429f8bbe14d4374416d8e7a18643d4409582d605b43ca4063857e0852017c09512be003c0088013053e256c01788a900ce0194031803300621a241ef86f30e021a1461d8ab112ae1904447890511fa1c4c4688b4f18de1b443c987b110d9025649b829f12b6019401980310f561de461d83850556102c206819b012a212c7198afe805f24dc033802f00620e0c19450498f063f5e5bb8860853f004c008800f053e413444242ab926e019c00887a50f4e212c39a8189042a0d5214fc011001e004c15588a906e20a7c2ce88a50b7a41da155c93700ce00bc018838106510a7e009800f0022019c01780311fae0ed419583cb115106a6155829e834306a40d08306853f0a7c2124fd79fae412281fd03f11bd4046172854d10712b0631f85170a7d24fe0558ac0926f24fc4998067005e00c480889369faf1bcc47f493780260044007908311be24dc7eb859d153242044765083a10a257c49b83ef210542167eb8067005e00c449f893306521dd449b806500260044007908307c20f8c43687a51b4e1e9c425872704d206141d950838026003c008893f1266019c0178031114a0cac1da90870332420c213504b87c22dea7ebc93f126624dc8438067005e00c47eb895f07de0cac4b883b50f0a24243e58427033224aa7ebd04b0bd23f5c2f68942a097004c008800f20ee003c0098011210e24fc4998067005e00c48258903120e24245d387c50f9642144ad832b076a22940cc85b7084e422631c83e12111412e49f893300ce00bc018904aa11318043d587a68b4b169466e5087927e24cc03383571c85421649580130022003c67e9076a1072184840cb7712e21e12763c3c71d8d09e61e3830704f2109283fc2070d4d41f62f68c4097471f2c5d1507b8bda317a83cc263076541de6d088e2a0eb0b0c20b493f927e24aa839c263080e0eca838c3cb07de0b641ac8911122e41be41f8d010f960c1c198821b1ea70f2c2124efb84d20ec20e5c1cb1ea50f261e48efa97431dcc5d0842699070d641f18c82a0db11443db4f8396f22a6249fc0130022003c49f88df0b8624dc63488f70f9623d43e288ed107a2ddc0cc82d906b20f2c70683071c76324c1f583ed12e206642e18925123a008c477878b0c7e145c7c1493f926e0b641ac80130022003c835893f11c541ae1e580d50bda419e184883f1e0f240c62f493f926e3c1c1f683eb07960d646d090190b3a17344a3893f20ce240c4b88c5ea0d3180c7b3506781ea) (ReplayFast.packedGroup 6 0x2aa285cc1df06553e461f8871f0f253976488890f112a2ddc60f855a9ae3116c2f0876f05de35c26edc2ef0edd36060638d711ab70bec42e4d3f87761e0a69dc0eb065534be1e684249a370bbc1954cf587de2b72674c4e10bbd334e26585de99472f6c4d24c95865202f44994c5b832218e24e0c445092d1f36222849a8f8709f4212469787c238ea22dc45b13a2029c05080870d2e17a465785791a4e328c4e48c9513721f0c32c849b0f9a240c44a8ca908961ac462d47cd8f86196c32c885d0d2e1f344e08061010e195c3e48bed1361328e3458655177d325622d89d1139234fc34b8caf0af2021c4e48c95138a196424d8c9b814e028423584c2992b116c57ec6ab13a12a9e09b83b08d2f1a5c0428083010e01843e186570cb2139485c47c3938a116c4e886ab1392197464a87ad198d1a5e22d89d10106021c0308aa70d2e1f0c4e28afd0d6e26d431485c7217a326a57ec45b13a22a9c67487c388b6274405380a5010a021c32a865713921d1435889b51a361d7234bc45b13a21a5c4da86b10d6e1f0a34bcafd154e029c0528085010e1a5c4e286551a36328a34bcafd00be0184334870f08b6274405380a501421aac3ae84c70d2e272257ec45b13a2197432b8ce8954f2bf467a89c919a626d468d845b154d346e05380a10cb219e426184c90b16395a67ac05f00c2197432a870e99a7116c35889d0992b197467a4c679f2214fa5f1c8890a7d2bf605380a50eba1e6c3b1445b814e02840438afd192a271432a86570cb2116c4da85cb0936130c33c8cd288b732544e286550cae334c3798659010e127424b8afd0b3a2f8c4de85c9137226842f68781120623f4483889510022d3c3e28c6713aa1eac3bc83570332250c31c89a90c02225c2cd89a501de116a633c061010e32544e286570cb213944e6865513921e743898c6697c732544e286550cae334c33d89c915fa029c05280a117c61d843ba82411a352f8e64a89c50caa272423d85790cae334c33c867b0de6127432d865910ba2bf43ce8641010a020c04387111a5e3d64558890311861a5435a81f317c534be2e78cf181ca15d2669c0a7014a0214043875d0ec61eac3a24c6798ce1e4264ac66915fa018466985cd136a42bc3568c951391334e3348afd014e028403090bd192a272435689b50b9633c264ac66915fa0294050865d0cc2325434c869719a626946c08775047d325605380a500be018464a4cf199e211142614be39cba269257ec79d1a5e26e42b68777014e029404280870f562bf44e286550cae19e46514afd8eee1eac4ea879d1a5e26e42b8877d06ae34ec57e8d5b17c534ee030879d1a5e26e42b684410cd211c43be83570eee1eac4ea8571014e0294042805f010e357c6ed8be310ba199469d4be3810a020c02f805d010e02fc07289a11eb20f7c0cc83cb15622f8c85dcfd7084d376e05380a50106021c37986f50eba2734370866510ba02fc05e85e50c4e1652697c7770f3a029c05080610aaa376c4e290bd0f5613244ea89b50bda42ec69790c38d5a2722860cbfb217f06645614d2f938a029c052805f00c219744e6870f0dea34bc3ae50bd888211ca85dc0850106021c03086010c0a26f42c9859518ce11146cf84e50bc21994061885ca173177c6cf4ddb8cae273432a89c90cb21ddc05380a50142021404387ab13aa1d143ae87130de619e42f684c90f02125c47e8b4f0cea1e446ed89bca16b04dc2f250b1842e08ea857c44108e137d6220891c9b03017c44b81ef1cb9346e35a89a4966f346c59b42eb8f760baa59bcb37136a42bc4e48df50caa36026facb37136a360459b90af139242c43b988eb169e2fc485a86050f221c446fa8f4d0af2021c85bc4950d3d37d64dc85491be942d685789c921621dcc4758b4f11da2ddc05380a50bd21e04379860519561e4260fc44b183e1e0259bd0af166e18144e289c9014e028426384c908ea10f4858877311d62d3c5f8858701de1e541f089a11ce226b45a383552167082435c89a4966f42bc4e480a701422cdc26389b908ea42d440988f5216542d62a486050b0142ce3b990b190062682857c5790d16029c05080870d62401c4da50ad8a7e18f2855c2030475401e2639007099142a61dd8a1ea14f0e143bc50a585de0eaa2bec7690af9428e48b87cb0849018e1a88063069d428613286eea1330ca4192815d2131427e1778325213b0f541eb806ea1370bc432d8329064a1a0c342815d0a16426614b806e8a3b18143c885810a3a120284bc2fb05fa238284ac3870099424e2e7804d0985424632d8686a11f17242b6508d8a1a0584037508b840e1a820a3cecf0c6e18e429d8147159542264d68017002a006447050878cb2196c470508599d62cec0c481088c6318c43c290838c5e18ac5d04631920624245d387cb0ee618c4213508185e20bcc44c50778f262e6c04a82a315514186179865d05e2255c1778e6108861a7a81fc929133e1f7280fc6a1203e1a7a816c7251b221a8480fc485041e011280cd01105c61eda46ac05b11aa1bfa7eec66f1ff13ef680f85e09eeb167c06b8f0d175622ea7a0c9a1002e006400a88a49e470b64790c35906613c360cb85ef0c713be60c3810a9cf705740744e6598960d52731cc8706620ccc0fb80f513d1321e5338c87146d397605280a1047538fe2188fbc801f))) (q (q (ReplayFast.packedGroup 6 0x17c4e2845b010a020c0438d8d08d6326c4e88685184612144d081c503b23d64401885d1eb623b441e8b1b13622c8e17e876e8c5f017c4e2845b010a020c0438061134a42cc4e48b2313a21af44da8d351936208c2ce84851342139480a88ed16ee1e042f4862f1b3d2c8e4d290b313922c8c4ea8cd9135a3d0c6a9c9a508b616742e489a106f2066486f820f1ada269402f89c51b1a26d44d08049137a1e7422d8083003a11940858ecd0aea2e0406583e1023e354c5eb50df8b92017c4e28d8d08b6020c04386a5092a007400f846502162c847664cd9934a42cc4e48b2313aa116c1978d2321be07cc35086a50e2211d43c8891117ea3d0c2ce85c919b2268286fc9a52166272402f89c51b1a2c8c4ea832f1a46116c042808721be1c4475886a10426007c24a85c91e85348e3ce86010c0a26f46cd8d231631437e4d290b313922c8c4ea8791122234045fa8f430b3a17244d089bd06ce15f47384f439e861df2861c3ef1e4542ce02f89c50d661ad44e88d8d13693fae0dd82128afb15f466e4f43982627541ab89a500be27146c689b5134201243ce80850106021c0cc8f4313520e0c4d68feb0ffa2d3c5fd8d719ae2367a7f5c05f138a36344da85c10f3a047c08e80cb01ea366c4de4f43934206641ab805f138a36344da85c1134a01243ce8ab11206200408f8e2b819615c26afc1b303d5343613286ea80bf017c4d04cc784020d32659c47f2009325e0cc82ef05da26c44d683bb06c60f8c85d878295fb109c21682a105990cd641982cc80bf017c4ea83350f56017c4ea8669014e02943b08727198d0cd619a8afd13910cd602f89d51c56017c4ea8c970e6e0cd47a189b50cd21dc422d80a70142018434f8bcf090a174423984c8992f017c4ea8669192d0cd67f589d1066a42cc68643359fd627447a189b51abe116c4d683631966430c4758abd066a0b5c3b750c386c63e1a852c2d906693fae02f8b2313a918be31785e49ecf0b644818d0106693d0e02f89d50d6e38ae4e88b238f562c8a6afc05f13aa116c6a2c1f3182d343622d805f182e275266cce71137932ce07780f5167626f2606c2d91c5509d600e80e880cb34a43c9405f80ca09d402f89bc953b17b43c0427584ea26d46068275136a2a7403288cd2185303635d89a484eb15e454e80650f1a09d46068d5e84eb26840cc860500ca09d454e8cb313721c4405380a50eba17b437986391a3a1e0265fc6050a9217b42c08e050f0132ce6a2879d08b626f44d085b70b8226e44da908f08ba35b254ec9d1153a3362651c27d050610b25dfc4f909e618fa54ec9d104ea1c4454e806484f709ec1664b378c123d9a54ec45b0d72328a13ac0650cd2116c02f89bd153a274435c86ab0d6e2cdc4d289c9177e26d45ed82090ba21c943528275095e15d254ec0650f1a2a74606c8cd181a393a54ec06500be26f430289c90d5a26d46af89b90b3e26840cc85ed158619d202fc66900be3d0c54e89d11966272435789a5070a32fc86f81ee99672a744e888cd1a1a32cc4d24a9d88b61ae435586b7134a272454e89b49e8702940508f4313a21ae435589a513920e0462a4f4387061df42e589b50d5a1aec4e488cd13493af61b789429c9f116c3b74d0585da3faa662c59f1e8532ae0d881ea981b0bd41768007136125864888bf51e0918be6c0876e80cb01944d280a7014a18bc60686f512c22732606c62f00ca26944d683ef010a1e3404184171c9e26a460689cd0c8a32ac3c9890f16ee1f8c3c186d1076a0eec12190a5136132ae05380a51955303603289a50c5e029c05289619a0a1d72317c9ad00ca26941b083ef0cd2258404b805f12460184379870f1a0a30344e88cc511da23ac47b8b77169e1f2c3c087831c222fec5cd814f0be218bc1e68ebd0855418616487e0981b26b403289a50de6393c4d48d05014e029460687609c9f0d840e682d9079631fc5584c0d810602140438c0d1b3d35c63008d709a0b1c9435789c8981b1d1c0d6879d08b6017400e84e10bbe1bc42f28d471c9d06b622d8d6280cb26b4334845b014e0294050808500be018460687111a0a27443ae86f30e1e01944d48387047e437c10b90610edd01961f781ad00c9437e05280a1048206c411f4d05981a1c443c687711a093b6e22184969a0b029c05287ad0ec1331622d87730d561adc2d489c9136a2f3c4de4c0d935a029c0508cc513a20d946068911174e1dcc35586b70b3a16a44e489b5098e122c4de4c0d981a26b2662c9ad07de1e4c4d683ef014a02840428911122a34045fa87c51db606b44d48387048208fc0eb821721be43844de41ad9a0220fc3ce80a501420d6416c8f231a0a33140f989b9137a08ec0d68d9a9db734041f780850106021c3008605137a367c8718f5906b20b6468283331db626e2871c79d1ae133161ac82d9198943865a989a10b3a0d8c6fe8adca1bf19a468689b521be26e42d989a10bda338a682cd01107e0294050835905b23c8c0f98d04a1bf1e74030908f0b92366c238843d1a46165a86ec0c10edd436e0a48426a1b3116c2328d6ca1af2b1c16650d583be1a0a869c3cb21a30b6418450cf9ace26b2866c79502ea160a865c3cf219317dc3c250c786ca0cda58acb550fc6156c367851b16292c8e05380a5164543160778b80971f2fc45a78b8ea17b258404b83f107e6) (ReplayFast.packedGroup 6 0x1dac23f847d10a22bca69ac40b1a6934f630e873d0f4534d639f87a49a4f0d642cf82d901ea03540cc8add19620462239c4c5098e140c2394d23830e2c0268cc6af13f53446160806099eb041c2ca4cdb939a278a030c05d00c110e63b28438800b0c040024caf86c633d243fc2d910fd262617c898898f701740a9806e98871d9c80c4be5807a403a5e1c3591af52d5e17a8ff690ff0d7443f4b4797a23cea4eac9511db127461c88e54939b0dbc83549c98b4e41a24e2c36d1d8d26f63858fd08957169c25549b98cba40b24dac731211505e604f81789363198473349ad8cca42824d4c7371c5d10ce2198ff2934b0bd47fa417384ee05ca4d0c2b91e6d250e2958eda913719e46fa45178366145a42ec0c31fd11e7632e8fe688b7131429284c885ff017400b80150032223a050cc2d010d00c60618030810f017400a8019002e255a042ca0504122a0a041c05d1785018600b8db480bf201444d405d80ba1bcc03089b908b6017c4e28683038a26840438085010602847ac83cb06de03541878b571285018603089b500be271422d8be6814f180c2c040a588d615d2050c79d13a2029c05089a506fe2682050c0a706ae017c4e280a5014234420d6c3f51d05029e17f89bd00c226d422d80a7014206b426184831ac506b603089b500be271422f81ac904717b46db42ff8f3a274417f877311da2d5402e86f300c226d402f89c508b61a04411846b13711e7642e89ad05fe017c4e28061136a1e746c689b9135226f42a489a11a46336c41149a980be271403089b508b6029c05085cb0992117c6b142ff80c226d402f89c51a4e27446c682ff137121761768e4e9047017c4e2845b00ba17b43798ae91b6d025e1e5892280c332bc22d805f138a310c4e88683038a01744118911107e01843bf85ed137221744d6892313522d1c04b8d3c92470d6468c485d80be271469a80610bda43644dc40619046243c5bb8c4313a2018462f8be51351208e62189d1195e31ec3d589d5014a029c3ae871108b631bc3c989b107de433a030cc4313a22ddc62f89a9168e269435a89c9012e26e42d98060812f310c4e8805f138a32bc22d868303be2d1c63d87ab13aa1e7469a849d010a021c232885d01ca366c2b884951aa6084c352406180ba017c4e28823139a1be437b8c4313a232bc63d87ab13aa2ddc62f89a9014a029c3ae8711012e248c3c28825076a0f3c4d88ac905de26840cc80610ffa20045a788b10f262cdc85e4d718196158a030c0971246017402f89c51046273437c86f70f7e1fcc62189d113522d1c4d28caf08b61a0c0ef8d35093a02140308049023e047406580ab064e03741c18555042638a42374c43995e029c052877118861eb43b14c43995e029c05286b118861d726b6c2fb0edd356e3c28639050602540a34d4f860e0c3c16f80da9a731bdc5654d3580be271422d8caf0d01348e0428083010e35c2687c2f5080a0d3267cc587165a2f5a670c01b01d132be379805c992f0bb44998c950036018a644c5b518c131e62f6904f0f012f965a389a506f2268217fc5b71341017672782ff13a2268402e89b90b6a17b45f289a905da26b41b5880297cb01744dc85b50bda0ddc401cc710ee51e261e08eba85ff0b5c02e89b90bda0214041808705fe0bf417982f913623d644d683c10f12240c41f89a10c5f03541ae830885ff0bfc64b89a085ff0bfc02e89b90bda017c4e2845b010a020c0438f5919f226842db80d50d0a112c771845b05fe33e402f89c5134a268402e89b9010e02140418f590d0a0b5c77b83c113620bec17a885d0426117c21e89b50d4a34e217fc087010a020c5a38f5905ae01744dc83cb1562240c41f82ff06ae41ac4d042ff85ae02940508241038a3384186405d80be271440189d10f3a017431782ff0aea11944d08087010a020c5a38f5908b60294050876f21b226b41ae8c7910ba085c17e823b1362071458d8be5156131e602f89c5014a02840ec81bb0475017640189d10c5e2d1c22d805d21ba03a25a3c05f138a02940508c8890070214041808710063d644d085c318d223b4567cb7715612a7e304881e900706b402f89c508ca18bc22d8a9700be271423288030aea007463c480380be2714232862f08b61a144d08d4f1006348c48148038bd20f2217fc62f00be271440182ff153e00742328c23159e27445a38c791933174c2b94c7980ba03a263bc5d30ad92d1e02e8c7712552b3e3ce908f19312a7e17f880308b6021c54f84950e5a1a7a54fc62f153e217422d8579195e2d1c56789d0968f43746cd4acf8c5e200c17f8acf041226b44da85bf1a1e1dcc4768b7708b62ac46b189a8959f116c60b4a9f80be271405280a103b242aa466c495153d0bfe4ea862f010a020c0438e4f159e3d645a3801d003e31e44d882ff1936233448189d11342348e5d38f5a98f3017c4e289d51c9e021c04280830c5e2b3c7ac8b4708ca007440189b505ea26b469a890319b22e9c69189d10b7e31e269ac05d0f0217a44954cd991fa2d3c5fd4b47968e36044d68cd913620bf46ad4cd9810a020c0438c9b07ea23f45a78d9f17ae1e546578f26959f017c4e28acf08ca308a644c1e51911326e1e087829933017c4e280870f3a326c2ba846510ba125464c4c9b80be271402e8c9b0ad2308c0744c9b80ba2d4c07448038c5e)) (q (ReplayFast.packedGroup 6 0x29b44118a60a39f1814535482d905a2a2a8e6d1cd0b3e16ac4f051cd94aa16dc4f151cb8972140c23751c980de136458851c785de1bac381893721c7427487151c5857e105a8bac01722e915f644f88490af9470e7de889d0bc92d762ba856d019616745ae8308a3831ca43958e289fef075c7fb51bf85d21fb28dec7370f5146ee3b782f105e601128dcc76d065146de32e8737179d46d632a91b383b22c3a8d8c6550d4146be24586a6a35b461434f51a98c3e46a28d5c6610cbe23828d4c61d00c1469e32a80a0a34b195487951a3871e0d328d0c18505ea0ecc70f828904d1454630f861d233e08448a8876d05ee4614354515184220d548a885911361467e17c8015042243ba8cec04306a9466e1e08c9b23333f241cb519785ee02228cac3b305720d52870c5c721c1464e0cc83cb15f946461028354a31f102c2068018a31b15cc4c680e8a317121455a5183a2e2187c8c1518985ee080482651318e8244c28c3c4e10dd146162488044a30745c430e8014a2a341341aa90ef22a245648be8040a09b103482651778796109a8b9d17322ed460668886a49537195454d517f91ea1f1431e517d89221aa28bdcb3b22f304148ac5177831614d41619175802a006446e51738a6a062c1618016a2e304142cd516f8e5e1cc4714516d8ec21d64148819aa2d720643ec516989c2099a8b3c2ed070237228b2c4910926005402251638032005400b8020a2c3084470d859aa2bf02ac07f4f19904a0e5c2f48f18a2bb1cd4399800ea2b70bb41c08d8ca2b3198432f8040a2af24cc075806903d520164028908a2ab149424a51538422102c1a651518e821d0c714514f82c215d283bc4050f51416e3958f8f85a21d725e5cbcb0c752b0e0dd81b5047524fe17982f111b9207638d905a8843369c3d287331c51107e1048350883316a430285ed083e1e1420c905511d623d45a787c5083b10745eb44198c0a10642108ac317ad107e2f68605120623f44838ba7169e1f1482a8bd7083e18e2349cd9b211e0574285806e843717842ef812f09b201ba0fec3cb035210941838279043607f440e81d284fb0fbc349864d127d05261e58863120624447a984271562317c13e907702923e3a8a6c3850099452e2e48592a29317345f7514787020bb484c514586fa0d944ed51438b9a304a49fc3cb06b20b643c98911121e245c41f8d0116ee1f2c198833318be2ac413c83090342053427c893ea283102c872513f83b21a1289ec1d706493ace3508eb30d4909861308016a2771d0c3d24e65880a39943d45139871a0c92581c645194e1bd458147c385061f0a0fac36105c607d449d51378e521cac00a508da11a27fc3598a78a11b1aac35c8a0080bb0174846509580ba425284cc05d2131427e02e909ea1270174849509b80ba426a007c05d001d1c1e02e8706970b01745c24e1b80ba386a6d0c05d1b4130f602e8c3c959b01745664b1180ba2c4200bc05d002d005602e80148033017400c494f80ba253a6dec05d1b7924de02e893691e301744784b0d80ba2c32497c05d125d013602e804c809f01740274b0180ba2c02037c05d00dd411e2a4904720a944d62a5854d15e144ce397913189121a9a897c05d00c2005400c8017008a1a9a896c72d182e1a7c2448082a25701742fd85f900dd44a614981eea24f0dbc7f051258cb2196c46f5123852a0caa366c05d00321b32890c0cd0611365e02e86190c36365a4e2c7b315920b744e2511f8f4a34441aa511d8a1614342ba511b80ba07945c386850a16426288cc5911cb5427602e909ca22f05841ee5115852e0a541964d419f123f5c69f4c678c6e350463351138bda3282888c3e10f511dee02e80190ef5348e02e83510d4a348c350510f8a5e44362f38b4d0bbe442e0ab8e66a21302f40845107880e0eac15e87a89c3f062c70f51058eda1a9456c82c10425440e2d38c64a20317e42f242678dde1ba415e8266a1ff16dc4ee50fd8d6627d287dc05d002e005400c886ca1ef1ba487b86ec95e70f8c1b28af2a1f301743938b110dda1e9487bc6650576099a87ac15f064d43ce02e846b1eae1a04342898d0a1a0a540374f9d8eda06247ce50f18a56110c27144dd803e137413450ef820a0d52734c1d91cd143b617e82fb115143ae047809321d31254873c01d021543963a187a89ccf060473350e3825e0ec2870c4870b25437e3898a189d3f3a7c06c481d903a205a86cc40d08163d62226c44d18853f2e7e58c7ca19f0b1c11f50bd82060222859c187019111562f6860511ce167c2a48911121e245444a8bf516ee1f1465488bb0b021e043c2855f08aa052c23f86fd18cd42ae2918f7ea143243c559506b87ea0b8419c5069800e282a827ccd90f0140b62a48a110c2a284a80cc5cb12854056637900f980634fa7fbc20304793fd63888d2b9a5632827f9c29307553fa663e882904993f9e69f8fd19806394a7a1cb771a7d3cee1708ee29e6f282c1708a089e4f13fc2724b8386b22e0a77bc5491dc740843c04edb947607344fa4ed98bce177c0ab81389d8f01a42ff4e67818604e2727ca0913b2282c717c36307c63dca714c05d002a003a6faca171d7a27a26dac3db0bce177c0ab85090bfd224e2db8199112631aa6c6c2050699360606a836f199535ee0ae83de9ac70e141d981b90429354e2a4859f19e6) (ReplayFast.packedGroup 6 0x356e3ca8791055e3a6c4c98955149e29742f68d5b15394dce38f87e0a6e30bbc00d813715be03949b085f903ce48f29b7c5f924794db68b89362a6d73fec895536989b602329b3c4db00313b1e0368ec6a65b16d499653658cb2196c0458df6a6c74d542cd53618bce13fc84e935f972e0ec415d8268a6bb2e3c4ea535b9396264c4aa8148a6b30a4c1ef5357911e237c3598884a6ab196432d8040a6a7006409a85e6a6a3475c991534f8796286a9a6c60514a94d2e1f48f2ea6932a2c96f8a40a68f27e40fb8a22a68b317c50c5327a47a0bbc1439326a6871c9c55153418b7e293a99fc0450082166299ac7ab26694cf617d825907654cee3098617003149ae2e4926aa67317b45115337949e1aec50153358c32186c3d2873500314cce30c931b00314cc63c88713263949ee4f58a191b6649ec71d4f378f623cda997c38f069d4cb62df8a44a44b2d3c5f892d314a629b45428f31244a3192995c3e314754ca62f68fd0a5a74b4c3c845b98b72293a993d09d07554c961f78a2ea6472fec5145321840a0b122dcca5d150229a42dc931f8a92319298ecbfb14590a7e716829f2552006298dc7ab1b4d21fe5168a6910fe27aa98cc96d16854c5e4e688e2a62b0e9c3774d479a8e1bba6b9c76d0bba35ca6f3c2fb1bcd4bee17d92faa627186c17e813720e648ca988c1ff05894c3e500871314054c362a48eb4a617177c2f084fd025e01ba984c3ef14594c1e09a83b2a60b19846b65303950a4c0650386b514a54bfe1f78a2aa5fb29346468a20a5f709941d952f988da48f297bc5ed14b94bd654386b914054bce68c8a66a5e328ec4fa86af14794b26964810a9c8b024c72252ef85260c9a976c21106994bae9568062a5d34a248e1889d012247b2973cdaf00ae2092972c2ed0706485c3b781b712953b167628a470b662952971c5ed14b54b862f28e2d1add3f467e88824a5bf20946018c6e9b5f07dc6d752dd8f0a0eec62f8a0aa5b70eec1e58a0aa5b328fc5018f6f13d54b5e534884b14b94b4e3ca92d324f54b560308e2906a54b4e38992caa5a314c424b52cf81860102797cf2f14854b362f68a34a5970fa451e52c983124b228e7d1cf15154b260c085e29e633cc4530525f98de497a14fc4df053d4b1e3028a36a58b43ec7299174a5870bb41c08324a5830e6c1ca8171024508de027838b046d0a9e5338cdd13d1093e1cd8397054e093a95fc015025a4af6951806ea5772cfc4984c87946e28941f18c86a57328846328a2aa56f296c52a910314894ad62f68a5483a345ac0e852b387c6288a958c2e1145d4abe04389b112ad4ab605e8040a5570e344a552a98dd20af437752a7945228541af8308a54b005417f80170d562232951c73f04ae1baa905c1330111465e17c9196801f003c102920b06a94a863a182070d514a7e3d4929b0bbd4a760f08324a53714bc44e428985120caa94cc3ef143d4a5e7748394a52b0f041cd52938b2e02f44b652918cca0984375528f825204cc947806ea513177c94485e4a51f096c0444f37a3da0caa6cecd9d1e6d4a36534927b17ad4a2e1fa8a22a51306148f6528784220d52007c015001e01841aa528593da16dc52f528394fa4a0652886bb140949fe1f48a3aa4fb21ec23885090bbd49ee1f48a3ea4f3005409c5277803607aa93ad2490f0a32846d9526ba29649ac2cb527385760ad414c4efb88020bd477d524d888210fc37791f515460e942f3818b249949c6514835f142949be12e86eea4db1814534526b8c2638a2920c18b248149a63b7926785fa0bec4b651c19c52470426f86eca4cb03d46be52638c2a164a91ec2ef247949860c38e28a4bf19d451b4fc987763f24620525d9482310450d525b8ede39041798088a47f0074270923ea4b30bc4179896ca4af29745308e4314b549560af81610655494e1c09216a4a328dc07a89dca49f35bc2f3524d8a6a0062925c1870306022417c80c89f933f241ca5249904a28ea923c6410d52474a922cd130271490e17b82f9011948fe91f85e6a48302440c1889d0bcd48fe0ab8183027148f684e832a9c6b38d400a523b8306178291cca2906d6279a91bc2c31d0243da91acadf2432177a919c0150a5a42d2918c1a103f948be6cd85c9017a165a916ca530d622a1268ac2f31a2948ae16d919aa45321742cd5225a44a2982237c4fd087e11ba643ca25190e27ea913ca4114360b6c1cb522594a616845364001800224a2911ca33147a488635a89f4a43f0dc47d8521d800e290a5a0cb411271486e049840ea433227421f808ca42f0bb41944edb9db6282a908d2110bc5437e86f8a16a42b1bd447f52138c26006400a896ca42347b42b8520fa3f6394a906c43d0929482e061810aa4130dc41ac8a2ea3db02fc8f6520794fe294c902c6ad150916e652785b914b9480e035806d07b948061e58a14a007400c53f51ff879623fa8fec58b092947ee7608f6ea3f3101c2048016a3ef296452d86af13f147d616182bb0dd547ce0c581830bc547c6206840b002d47be4fa86b9147547b60a98138a3d72a4c52885a714d547a616d8b30a3cf1aa40dd876ea3cb28f450b8fa713d1478e52e864b14b5478651b85491469477e2f68a589ed33da454351dd94f61c4c53c51db870e44f28ecc3870649475e3028a64a3ab181453351d39b0e29ec3258a78a3a3))))) (q (q (q (ReplayFast.packedGroup 6 0x1aec4fd54bf90262042a5ec1b1008552ee8eb8fd097f311ec5fc4fc79f8e27eaa59d4b30b2952e61c18e4105da4b943b780630cc64ab2a5bd28d0e26497aa5ac01d02114a2e9458a34a967164c4a1910aa96329b43898a68a95f437c50e54ad949e1c4c52954aba3ba29faa54ca5d0e262982a53ca45294b1ad44fc510b8bbe442c2f34ef78bda3bda8ccc2e1077634fc1f191989dff3bfc53554a38a5e1392a50ca81145a36bc501549f9ade490c03584e4a93b06644f5549b83ca494aa4cc01f0cb23572a4bca1f146e514c4ee5495946a47842ae521b8122486aa49c40b0f515246048801d09b604e42f34f0f852605540374167884a109c14e81671e1d2c7658e8122a91f28543218a16a91b0f8c84453a183c24b0a887c533221d4afe6748ec709c233a49d09168a523193432787b317ca2f142c04ef3a5224afc04547078bf644ac3838ef3050e1baaa45c4df12192bce1708af295af136456b54898a1a177aa37d46f1505521e20493cf01115216386894f025e4e4aa24c65726e943e6393870121f251243ac548394b617b49f2548183ce44ac63b547f82aa0f72a3ec4ff0bcd4d1e51a93471d06288aa3dcf59078243ea989c7270e024c4aa3ccb7925b951de2f08575030647b2989c65723ea1bac28b8686a30f365c39a8407230e4c4ca3ac2fd26d54e7e26f9471273e2ae2a10c4df284151ce2a8860715e151c649b9374a8df36bc517546d8bd2179288fc3bb16ee20dc69f83950de63df2210c2f5080a108488f546b802e0064446536b8bb24daaa34cadf28cf3b1c9b054658aea252c19481db2255518e0fc8330a8c32994514945313cd5156a2a8a68a8bf328462f8a14a8bb28f451b8a3323c23192a2dc01d003e111c6ae4ccda4f20064666545988161e92a2bd275259a477c72592f6a8ab27ac51694538332004aa28c3b706e20b6c5ae544f880e2b34045544d91da2ddc69f88ed16ee2ac4505477b802a1dec35c888ca89717848f68574a873005400c9438a893512430c82d4a1f301ac03690f8a8931c9c3d1429f8cc6138414f54479636393aa22c76f1b0704dc6c18aa6a70701a49c15443a71e4f8aa20c7a5271647c2a1fc6150f4543e687c806ea87b4ad44128a36a8774df4a1cc82510d950de20491f9003250d600a88e2a8673dcc51b50f989b243e2a18d2890ae950be65e8e42a85b15c42b6942b9f26470aa14c5c313b1509e505837713b9509609b808ca8470dc450b5421921a4f1aa0fc5c313d150761af8c90a83717c43c054198cca070a92cc37113b137666ec9258a82f20944ee54158a9a03628dfcee1237e1eba7f4c7171fd126b638189aca76b31f456487e11112064c9da541380120b9c0d192c0a8230e6c1f38122a6f7179c0af937aa81f0bec1d8540d85760eb2a05c2db0fd950264288336a80f09541d55405a38615d2a01c5491445500649b872b1d012c8e67b8b22854b20a415253ffa16a238a9fec19901b14fee3028a46a7f3027c04d863e998f0bdc6635187959a461c46f8705126e1384895900ca7ef394c50553f5840a01829f9c5f10df61e029f8c71118b14f6616c8f34a6e71c149ec4ea58c12182c7a88ea518fa4dcc3c953ef87aa0784177832487871bf41e18782a7db023427253eb9fde31f29f4c66526ea4fa400b5169803e198c8b453e98e564a429f3c66309c224329f2c82514794f8e4128a32935b13644d653e189b2057c037537d8bda238a859c2fd26fa42cc00a53df8cc613849ba8db126a54f7687a806ea7b704bc2f350e385de438c03753d987aa0b4c12e81e105314f5e7868637159214549e4c88927914f5609a93d39ff64e4a8c3cacd11be198c8c353d1826e0bf49be8b7f0766185c1318014959b199417d8acca79f0bf49be53cd920605244adc3f112b51f5602d8ac911162aa429f87d4a797100c2009378a7932aa429f81930c754f1e895821aa78b0bbc84e90daa7871c0c26c854508ce17e428753c18136027421553bf800e28ea9dec0150ef53a967a88ea4a777221c29f53b99d3616d44db50db875a0eac09790daa76f1bf41e68782a76b14fc31f491b8cc6246a9d9c6090c162aa456485f3079e1e1286dc25d00dd432647b87cb11da2ddc1e790db0f0940e626c850e9a5f0b2c69743d387a643226afc2871abd256e865895a8bef17dc81c8784a763146c82853af854a1b52669c7e316ee32846698b06991f285c6478a78a75b03bc08e53ab820a120c0225147a28e480c96153a986f60df44eb53a7947a1c4c51f53a598de282a9d1c8d112254e862f381570e0d43f687e8a3ca73f055c2f34aeb907a2ddc64d8b1b0de62baa9ced393225621029cdcccf11c14e0e0739382a7330f0416d8394a72f1b7c1d85395a2563ef2992d32515154e4e89585e08d9b102420380150d994e4627290b4a71f17b4522538d941a1ad44f846cd880e10243665369a6d22ada366c2ff0d9a1acc3bd538b8c322bda9c4c4030802005a936cb4f171a4754721926ca70f0bec1d982c5026a005a553c2fd154d4e166028792a70744ac2ba536185de04dc9b08adea7034ab42b9537f8bc2177c09784d500dd334e2f48cd2a6fb04dc56f8ffb075a179c895816126f713fc2ff5379802a1b3284bc2f5212d36c63958db09c0347d47004ff39fe607a29bbc9430b35251e00c8e29128d4dd626f87290dd1) (q (ReplayFast.packedGroup 6 0x4d1c2a487ed2a1653961708f7313b54b9e24d87ab0f4e4e2c57f873518264ddc3888c0123a64b9ca2b53778b96251c0c1818726ee179a973c3e112062254a7292e7081a436475e8f40a5cf367420792e70306132c2f354e591fa214c48288d1146a283c78d91e9099604842f352e79206241440788d11e3615245328b0714d13c6e52c8b0714b930ce1ab8383070e4b9ca724b3185b63bda24dcc33093620561ab92e31f81126e78d8c330936542440a85ed25ba240c44a8b31143a543675e89ee966317b496e89090f960d5c598859501de544c5058f8913b1205640a8a60aa130d5c1c1838729fe542c973c5ed2a1228c49738a06aa1317b44128903121234043e58f8913b636bc4eb54ffa9ca28d278dcc3309363c6ca7e5017901e052278dd5091e3617b480b800729fe41a280bc385202d54261ab8383070e405c96685ed29c92e0e0a48d0117053a961b780d5027f04fc0a44c3398663a94a83ca3d14b6285c16d89cd13d153bea8a8a1c9d4b30cc75292b79486547c530519b85b65452752d2b71866126c40a877d166317b42e594ee902b28d44a089b712fe296450782db07d217840908b31233620dc40a86fb0dfa243c4848ea51ca54ade95b94fda5c653f274cce531d32243a95bcc332a0e4adc3be4f1baa0e28d452a8a0f05b60eec1f48bd7121e20dc78d55079486298453f8f31143a0b6c2f68c5f0c86408295bcfad0bda53a4321951b29fe282a7d6ca3514b22954a8183bb0c0a17cc2f88fe70dfa01fa619c49b1f5a2a1497192cb27ca23f45a78bd71866299a7d6c49b18663eb2787cb1d064e0ca49018f0e98671df42e58c3329b93eb6a8392cd256a477c2f685f30be2298430283bb1fce1bf43be807f928226dc02d888b0fba20d463e880714c24ad43028e53122e1f2c48a87c5121e20dc4888bf507d216747d6849d29ea278410c81990c7a10a429f807f05993eb695a938f256e11ec3b48fad0b0d541e24d901718670bb42f0876f163a46e419392e503c251fa58ec0bf02a603aa24dcc3309362c72a7bc77d0b3a2bba58ec5e927ca240c44a94fd14b637d42f48b1d0efa0d5c7e04b1d9d8e445c2f487750b963f044f4952306c628aa24dc49b0bd253dc2ca877d01de2c7451d95072a26282aa83c387277d2c7624d94f70efa0d5c2ca80ef0bd2541c00395092a260e1450e948f1639541e24d94f70efa164c7639117212a52cc6ec8483188e132428285ff02be495435181b70edd53de24d85cb2a1a126c2e585e92a0e53bea7494f729dd541e24d85cb2a0e537ea6f8a7eaa0f30cc763911709361dd42e595230bd20fa4a9092491452279ca838908aa4330cc763911709361dd42e583e92a4216742f483bb104a4b7c48188fd112a214c57783970242549472085e7128613842cd92ad00820bcc35155258d5a52b2577c2d70ed22bbc193552385da0c9c0af80eb003a45c40828989092e2c8415f80910829548624d85cb1b27364c52c54ffaa0624e44d78a371486478451d859f0c0a115496e879117ae240c38f83f3112a2fd47f88f4b29772f942c0449b9866126c2f49503202e1df41c18385000e487483494fb146d405ea81901729fd126e2f495030eea173ca5d8939135e28dc5218a3b13ba181422a8c6d1caa126c9fb54bb8b9e17a4a8194bb093653a4321951baa36547e4f78a1d2a3b0b6c4e6551baa320b6c66d5519aa02284224dcec7222e0bb4193832502be03ac2ff801b003a02f4284850503d62c845c0822b057e130c20a8091093554564e689eeaa275424a8a9512aa2f3af44ee5515aa120d5c003838529d2190c58e8a311e5e35f2a84d5091469540ea818a34a9ef53dc51a951393ba544696e950f97be3af2a7bd50905b6273435689de99b74b74481880f0a92336a619c5e90ef20d5c6198fc1947a2a1496589e91f824f92619c5e90ef253dc5b68c332a1b538451d550b94764efe35789f498674efc1ab8c33070e53a43219509163a3cbca23c9ef1e66287258ec3e91b3a4b741dd890311fa242441f880f169e214c3e5854d1c86410c3c98395072e393ca23871f04e63bf458e550994c2278450792dd1fae3ea2619cc3313fe4924a858a28a9cb298495989f913c24d1c5d48f6ea77f0e0c1c293bf18665392a7bd4fd2a1252eca7b550b80ae36baa84c383070a001c90e9069146e28d4a7dc9dd0c0a31b2a7bc939135e28dca7d8a34a97753f480bd4bb202e540aa5dca7f14623cc4a7b5017a9760fa480b8fd1104a181448489e32a0f1f2ca82c3631ee5405e49a89ab144a115480b550394c22954a80c6051fa153fe49c89af29f628daa7eca3d150a47547e854fb948628ec50f94f988aa2ff2a7bc8250c860b8481054f594c227e452a94c513c153ce28685050ec553c60038a34a9df1ab450654a3803a528c2f354ed820a018aa75ca530d76281aa74ca3b142a29fc52c89e707d23ccaa73cec11f5153960038a3ca18b0f84862435b86b60dcc4ed54e3802a2232a70c6ad1465537e3568a52a9bb17842ef89432451536e15f82168c4b196c31254d983ce46e488a8686a9af0224046808b1999535608780c8a9a7010459054d1a55a252aa67c45314a55336146828f065551ae00a946aa99732a45ef93e4a99327ec51289e31ede531e5d48daea98b181490754c39a060cdaa04cdc101ea0d9ca0488a6a983) (ReplayFast.packedGroup 6 0x36861088da0a63f01a4a0045a18b424c7a9a5c73f289d4a5616d9294a46748cc56f523fa47e33a28edc2f123b51a4e14b869299af198466b4e698cb639a270dc2111c3530f63328c3ca3fb0e449a544eb89d64ec28b9c53123f9137604984dca0a313ac82849bd8caa26f2876c7a122e5408617790ec80bb0a5c02e4ba185b617b48108c4087cf0f9c0c98ba0a977026c04e842c8c67064c31994baaa3b181c0c986388f2f0fc438f8796a9d72a143558a7e9d2f2a344ac89971506297c5358a1b1516473c2a482db076e0fa47298911121e24545fa880f106e1f14662864d0c9e489c78680b31e9e3a5aa63c6051bd5530e2068ccca8930b3421454278e0251229d5c0ad049d487e5bc8c28a243408496e433589364adc90f83350e4e44845468a5f13c20eec888885aa43f2a345208a35284e4b348f089dd1416035445f4335866a448690f951d143633f4812c5ed28f10cd65468a5f128226dc4bf8a55141e278452e91e306e231a481283bb10b6066416d88ed11ee1bdc37c83e516ee20f441c87cb1ea244842a7842d15923d5419a521f93da487c4ec4b7596ea31729bbca0d1f52277a774c3e918de3ba48f450198b2a40642cd42a7854e28aa99bc5cb16a54afe2e585952756164a704d4eb14fd37c63b1852905a92e6699b8a7a970737c452a4815a6ee1dda24dc49b17323824a638775257e1eac2ca80ef17060e1c1c183572986205295fd2bf27c9205640a8e08a98753fca9e8a43147e287c4fa83ef03ee530c721553d9f5e17b4a9f94c9904a3f5c7c454c789362e0c7048383212a2e643bb85cb04ce4ddc910838706ae531c40a5221a44228caa63cfaf29fe52862f694a09f5f27bc7978a31140e531c7b94b83a992382424d8faf2a7a1dd43d58b82aa7b126ca648faf1c120d5c5cc877726ee541e95b9507233628d44f08a5d07760fa4a8bc199285d4dde3d187a727161cd49bb54c99732172c2c9848309361ddc3d58b8327cb165432b87010ede1a0c06281b5267d2e0e7048b990b2a03bc5c18385256e41a4002919b14692e0e95b919b170549ee2f685b72a7e27725c1ca35128226dc4bf8a0f14464a2c5c14e0989362e64684804f24f6382451994c9244328f4a8192209c13126c5cc8d09009e49eca9d8267274a17b4a8b8a85259627a47e093e5077606641bc890914021f2c704551789362e64684804f24f654ec13393a50bda545ca6494a1809e540ca9e94a117524b62a9fc9eb2a7b1c4c96f551789362e64684804f24f654ec13393a50bda27bc41289090f9638bca648a30a74b28d452d89e114c22974a5483bb07d231bc0cc942f122e0de43e589f91c1310a40f28e08a4f72e6424d8d092a7a54ec7d7919baa0e466c2f692dd120623f44848895169e1f2c93d8713274a4b7ca8b519b943a466c521553d9732126c6848a3514b6283c4f083bb03320dbca9d8a611f5e0fa4a178a5caa771eac3bc5539a94e296aa9ac1e5258532e62a88cb8a137077c84d5533a5c627a4a97cc4117be3ff27d7d53b1f5d540e0f28387298b426ca5bc241047a0b4410b545d93be1ad44eb4faf8cae1c04340868308de3eba98bc35906c627625cccb99262e53f2912ca2b196a27a25ccd52f2a722e64762849b04ce531451b8a430c0a52dc596945c80ff3b1452a8a61148a0eec1f48605296e2fe4912890f0ed223f445688372a063d447678f8d00fd099e32b87010d021a0c23781e703be099a425c5ed2a6a212c4128a25120654cc68087011b5e2e1c4fd55358cae54d2425c5ed104a240ca9988950e022ba4425553b8cae1c04340868308de078c0ec8266aa732e64a9bc5cf182552560ef8b0e9733127498b952f173253149668a432a6e28dc302859f23c226bc49c8e551222243c48a889517ea2ddc3e294951b6e16043c2855f09de11fc1e68c66a98b54bca629537870653261768f0f21eb43d42f054c589364c5ca978b992a5654d432b8701170e195c31292bf0ede24fc17994c9298a2212a9ac5ed104a54ce47e952d169e0b84a5b8a309733298452a8a3507d22f5c48a87c50c0a4734a4c89e107060bb40cc8f0f173218e2a97d3172a5e53ee51a92cd146e290ca7d8a0aaa6331b44ee552fa62e546c24d552d920623f45a794b71e622a24325880eaa374734a9485ed2a5a546c32b87010eca1a042258d88aa5b17b496e951b11fa192c5a7928d151154ae4f189ef2a0317b4a80552994aa298450789e107d2549e7d48ec117ad549632b8d689b13362496e5523a4361ea2a90c16302fe028aa8ac76f036a1a0aa4cd2b3144627841b19514a62f126c57f87ab0e6a1ccc3d383e1262e28d451b90fb13ba1034a8f8a1f1a4e282a98bc7ab0f4e2bfc399873529322e248f8918f081a43647a0801505b64c5aa4cc7ab0f4e126c57f87330e6a300420781832932547e3d587a70ef22bfc3998c01030649042f085e709fe139432c876f06261a12a4cc5e10bce13fc27294a32931545652a8a2313c2544e7b9950b975232d25c1c2e106b22e0a65ac2e106c632d2a84c9f50d7628caa60d4c1148d541648487cb1c5d43d62f38ec709fe445c87a85fea5cf4acca828a228937126c3d587a727162bfc39a8c1326ee1de41ab83e118024b9c1c1838723a6542451e8a5b14f24b8c5408a6714561bd42a48f3aaa13474ca2b890311fa242468087cb190e))) (q (q (ReplayFast.packedGroup 6 0x208a19ac1e5298901fe03f8335143629ac2e886411ad22a0c3218a7d0c82290452f85ed104a240c44a8d01104651bc2258a97140921ce0cc8363196a32c400945d1866a01fc52f8a41151a29ac2a48a1b1506265c4ac93350bda209430086031206241c44a8eff0f8a208c45d82e905ce0b8422580cb145e21cc53e8aef08960e042e88a050d6a2942633c6571c391746546838113da17440268199099214e431f4aef85ae2bbca6c83dd02aa43d2439c5ed104a241c3e28903112a23f4748845308a246fc3f788870a7e18fc0cc819701b117be37585170d0501fe19a85ef0eca01fc50b8a6714b6167c51e849b0c0217b4a7e88250c32186c3d590d92996240c4838909112e28ac44a8bf50f8a1f2c50083e31176160431b83611a5e1284278884f8a2a319a03fc5ef0c820cd403f8a0b1ad2354a03fc5ef066a01fa425c59f0c9e19343218765077617b43c28903120e22545fa87c510462e2c45d85a11f863c1431b80ab09e221ca03fc6430c82126c300884f1c8a36e4693807f1d323a5c425838305da341484d911b0429212e3218e990b3e212a74cd32914fd349e74c8a0e909f192c24d86010c32186ca1a90d90f56225c3258641291e213c5348d2722c5213e609859d0eca1904a7a8d27145a213c4f554f5a112213c7a0548f8c861d9c32091d3145227fc99587271b5e447c42454358c82523c50c8d271eb117be19a85ef147a299c52d849b0c024cd22f7c49b066a17bc5058d53070628dc51a859f23c24b34a1a8e45148636e45c080ef198a52fe673889ea86b186430d902d21f5354e50f8a37146a167c8f0849b0c024b3467289dc8bdf0cd46a985ee99bb102c8ad484f99ba213c65a5401aa4a52e2673cb5516ee20e46738aeea66b167c2f68549104a240c483889517ea203c3e28b8b104622ec7e18e3f05d20b9c78686390f5e06643f780d8a1db1e7c96a820506a60d3417c810a9f5b38bc4f14f6d83323db26a9c49b1aa639146dc86011d323eb45c081891c52149c29a8b811a0a0bb41c18e970a9203bc3be859d0b06325444f81b116ee085469f82271a913eb630091cd2a563a5c2a48fad14624ce47e84fad85c252fc66e4e99943a17b4a8c4d538936186c30c8e9909361eac3bc83570c32186c86c87ab112e1e343008fad2a864cd400a8017291a422442c803510aa354c8b14fad87c243b420782b5286a3eb286cd02d1c520184590502d8816550a6a9c2e11aa53eb669f89031f5a34042a48c869f5b240c484880f0f96539274cd02d1eb2550c2f690d91b3a44822f7c335141e17bc03f4d89842a079464a407f9b12296403f86570e022e1ca7a407fa9320e0c3be807f29ea4e940f284bd228e1a226c4ca610cd23eb4619877c8bdf126c30d86190bde53b25d0d15b297117beaa1840b29310cd62f78a831742190c52f8a6b066a1804015c02b14812e862f7940084fb09f449d487f98ba27ba2f7c3350bde21fc5338a5b2a6628f243fc87f060253ec43f86430602546ca744439aa5228d2015c7650602167c2f692dd1b123edc481802b112a2fd421c858090ff3a6430d86190c0221fc9668ba1146d21fe32586430ece190443f55478ec2141e283875a90ff527caa1840b077621fc69389cd13cd527e4e68f409d33186c30c86430c82478c52c94ed1a4f527caa145ef866a17bc5338a5b0a9228f43008d271d322a12693ca670c36186417f8a5b2a860f842058a2b1a4e27a2aa2d0a7000d53b600a801929d9550e3d587350f4955062ac8308aa7f005400c8017116954f635789f2aa630d64a96c36f13b553b600b88e29d430d64491830903923a822f7c5ef0669530632b949f8e0247d2a27ca2128831ab4514543fa98229926f9c28f0ebd336e3e28df28bdf17bc51b8a35259a2e8630095308bdf18042f78cdb17423a5e95a8fd114d9336e16d860114c226dc52a89411fa2394c7f383e90bd213e42f98911121e203c5bb88370aa247a47c6812118fa1794403852d0246059431445ef8bde186430d8cdb1d2d50d6379875a99b70b6c1808cda9d2f1eac39387a529321c9c69a9441231e50d22f7c2db060217bca96951b28ad17be30087ab1826167416d83010bde336e5d092b519b52e862a48ba08bdf1de41ab82db14aa32b44bf8941136e0eec4f094990332429c7dc85ef13f217cc2f88fe11ea932b62a7847d19e517be1dd8843107a20fc3e28861120618f42168ab10a720b1c6564335893629041808e970f1a0cd206bc0d70bde1572a00ca6b14be15245d08a40965f00f459752918eca4a42633c02718cd3a961e58ea48faf1c6c3eb43e78b520f9a9ebc01b2801484e30b9212a2a3102c8a851a1831646829d8d19727611a4e02e8692a1df0be48774bd58e6e50fc32e802d17aa1e8c30f80830d52021c15d86f123ea140487847d186de1f42597ce9b27ad147e28f8b2e8fab3a6c3ea4633813618ca633ce9b18cd051e74d8146a3270dbc8c9451d8b521472952c019254942ce09b90b284fb00ec13e4439807a10e25fcc5a717f13f2616d8fc897ef11fc5fb540185f253b29afc2ef26bd216e2d4885aa2a31d0c8a851e78cc2479a8d0c08f23413dd62f78f74a7630bd4a4f47078cae1c1a9cfc619273d4c9e0369326a5d315ac974523b831648ea8dac01f236936062db8d80a20b007c882510d8c2a44323c4c2db0f11) (ReplayFast.packedGroup 6 0x1b427e86590efa173c72e84690a8a07948498e5726c2011227ec70b0d02527c5be84fca7ff0bbc84e909f064e079c58e935e96fb1c2c5be44fd89fa118c28493fea93f13f42318509216a2372a47cce7121d4f6e35a8a2096fb152434084fd08c6142423490b51d8a23849be8b7ca5231dc403f82ef0706426c3be8d670cb2173c72e81e503ce19f4026806300624d549af9361213a395c87ac5450985397684f8e258e1638926fac77100fe18cc17786572a4a509c63387011b621a0c0ef81e71bea4f1484e806f249a105c70f808901c242ca6fac46909b2118c28490b511c6238446e88b5111e15241f78bf898db0e1c88d4b7d9cba2ff2551d31b0f564e2ca1a91628c6718cc52a93db142122860cc89e28c674a443198a1725c60f2c6fa87848c671dc403f8b7d0e224a4431994370bda2bfc3008c6d202d1c7603080191c52422484b88a08c674a443b8807f0c662df438e90f514391c76388871d0e3e523c86f870118ce2a8c8108bdca91f18142f6859f0a92317c636890311fa241c44a8bf5169e1f147a58fc3198a2feca8e8e9b121551c67fd826896fb1dc403f8b7d28e250da5becb7d122251c433a8a1ca8e34a445be890320f54ca617a834c96fb2fd444a92910a9218cc3b8807f28e24ca450e859f198a03bc2f6867511763974065876d0cb2196c5be88a8a65351c49488895265151c6948877100fe2254a1b8ebd202f4c6c3d5938b286a3d0213ec2d906b209f480b53298bda3af499489eea86f4c6c3d5938b1eb250d630d93c988121e9a948c6330ee201fc52d8a0f2696298430292911206244462f8ab117fa19d42f486f3144652a414f8657260e3b949be5291a6960f2c41f92912952195c3808683038a248c6b38a22a523230c5fa883f2696298430283cb12fe26dc4a08675121e245448b8b770f8a1f2c62f8ab11c2e17c49e489f906da1ad44f091cd03323f844808e3b0c7a328c164821d07e61f5494885150d294f269a58a610cea243c5bb8c5f0be217a470b8ab1107e26dc4a086690ee20864a1a8ac92792232c2d386c0a86b1bcc1e582810df2248c52e8a230cae0a7c772868303b2238a9e4c21911862fd4302897f136e25043b88ac90fba31f446588d30d821bfc23d9103175a161c65c81f301de07e42118a22a6974c6c3d5938b0f6a53b430d87a69f9b167c6c08fcd1e09108e17a8422a66733dc77247d1912a200441f87d0a653317c6018674a0e710247f84ee39dc63fc4a358aef95de0bf409b90729fe304d497d8ea09dc7101c8fc84090032538a6fac903112a37d2750c08f0c36521c5ffc4e126a52bbe39f82632696198c449c4e10de11ed620394368c671dc403f8aef0c661ed44d38931142e28445078a15143a11545fe8bd70cea28241f090df05ea137c74b90b5026e38e41d647b591262bbc994863317fe1ed48eb91df18da279a3dac5110f693a5e26f872918ae2c2c04647b58a9217b42cf8c5f120623f444a8ff1169e1ed25ffcaef265218cc3b8807f14b629643218ee31d42137c39482f51616315c04690b5026e17a471c8c5f075a23f41f08bfe8c672bbc3b8807f1d2e18a472281850312062c60f86331412269c4988a171422283c50a94f9143918ce3b8807f15de3a5c7228629030a06240c586010c65358e17e8e1f1ff635ec0644c1f85ea0d3c6b183548c674ca43198893a56a4f2452a4633983e15243198892983f296c52c8643183e4bec75082f5069e0d541c282149d430f2c4bf89b71282288c65882d917fa0fbc80b81110be624442a78551107e3a8274bcaef0ee201fc74b89a71262285c5088a0f142a287422a8bfd17ae19d450483e10e22437c17a93cf159a315c4544e979d2e4ccc9edd2b52793317c48188951d7a278a05bc2d907de0d6480b8e1106661e4c5cd80b71d254cce74b8aef2652152431991d71127477c44989e68c67152431992e30b3e317c48188fd112a3fc45a78b8f0f6b208c7a58bd708a60fc43da53078f2a1e441f087111599405e16c83ef06b2405a319c6050b3e17b42a48c5f120623f4483889517ea3fc45a787c50f823d2c3cb86370c6618e274bcaef26521dc403f8a5514b629647718e9705ea315c999890f16ee2ac462f86f30bd22b7c9be93e904ca100c983533397ae19d41f08711279e2b344714e9794aa18145118cb107de17a474b8adf19d21bcc9be93e905f6354a994ca6121eb17b462f8903112a5432577c77100fe4c6c3d5938b15de186c9998f59002a53b400b8195293d2bbe3d5931b0f4e10245778f589d2f05bc5584c1f983e3b8c2f68c5f11ce23f474b8b4f0f2d3b8ea548a5d079619d46018ca69d6b137c9ed94709d3329847988a311ca217b416c8ee2983f475c8ef8a7b183e37aa74bc5490bda167c3028bf71d2e0b7416f87b58c0a167c2f6854918be240c483889517ea1f14748882317163f0c74d87b527913a5e3f68eb511fa4d1259ec01505fe53b40308e290032005c8b18355111a215442c84551679387600a82ff29da006400b91632112223442a885929f1354e04781350bc2179c27f8e391d8e17fc1d8815f2166349c272801f04d1349e2708265011132c652a8a2314c22ff460fcc0318bd2bbe3d5931b0f4e30048fc840923a60054a76801922c6065444688d926fa152437a8ee2952f287c2d289dc8ba317b45aa8b77183e)) (q (ReplayFast.packedGroup 6 0x18cc1778a6d010229a4a58864b256a0e7453291130dea34ac48288fd0c0223445a786d10f26090c1f083ef279e0ecc512813502162e021cec2eb14aa4ad4536808114d2299c3258983137625143b8807f0c660bbc1809291144a0fbc7218911121e225468088c316ee404454e878521961bdc37c83b50fb231f43f8832113f607dc0fa8bad0f6e3b8421885610ab616dc06c432183ca4762040c2eb14da299c319877100fe4ad41908a65135a0e740408d1886730fbc7088bfb15524ecc5648909032e0f3c4344081944a0fbc5338a650c862954361898313762514177839104320e1c9b98081153a413c48188fd0c1618246808b4f0f261c7c3f287f906724734128433987de1da42a69135067224ec1b180fc84a32254407855b05ca0b8c83640818c861bec37e80811222243c44a8b7720221e1486583b50fb231f435183251052032c0e282510ac2203c2288c4284a31fe468083ef0ed2152c3db81f9067224ec3ef836304a201ec07e408187de1e4c5cd8e1117f61c7c9d98aa90102242456488350f96065c1e79448873b1dc403f89ad05de13f41ce94b886430bac3b8807f0c660bbc32b9525284e319c38089ad1fe2424c341916308d2008433d8321201111a6231924d27890bae23484eb23ee13ac234877100fe0bac98d87ab271650d417f946b0d5e4ef2175c4eb08d21b741758b2f11ce17b45d0878111fa2d3c8008605298e4c725d0c6f51ca225544e5860508aa4c72473c59f14fe28a48eb949f13cd0bae31986dd0a9213ac23491d30ee201fc177839107060bac54292e30b3e3312175c383065e2e842a491d30602167c47385ed1dee1e046738903113e22547e18b8b104622ec22880cb015e252c0cf82ea9743167c5d044eb88d218cc36e91d30ee201fc1778bbd09d6296c4a089b714b22984a548a5d0c0a19d437a8d2b1222243c2f885f3117a2ddc3f186ad0f064edc78d83b50fb2476443881c5086619da5dec7ab112d13ae5de84690dba13ac597ca79150a2a0451592e323aa2ca637a904e89d718cc36e8bbd070e11a42a491d30b3e2e8470e85ed1dee339c3c0889f115e243c48189051f8622544688b8b1d22208c45d8451015e2cbc4e98a891462547417187b7110213ac58387150e2e1f92275c4cf09d62ca270ec59f11cd2ef62a48633070e11a436e91d3214e2d4c3d5859d177a2a149718cc599ce227c4878cc5218a2f5a5dec77100fe18cc23486dd070e429c3d58b530b3a239c2a491d30bda3bdc6738781115e243c481889529ee22ec065921703ae2cbc4f78d670332199c31c84470c02179c1cf803117012cbe65f868f0ce9239e5d0854923a6394437a86fb0dfa17b430289551396339c4738455113e22bc3cb8b2f0b012e862a491d314fe52ac2f6948f0ce92cf619183b08dbb1dc403f863305de26b436e8aef26961eac6008c570a924e2c300861b0e3a00549be859f19ca405a4d6c2ef0cca09947f891c70e52005c09a83b1135a427236ec63308d21dc403f82ef27ba1b74a5c8e1d110a39143b8807f0c660bbc23493dd0dba52e470e8b3d226e221409b8417002a48cc7fd83ad0a4e01745c1c19b0eb92cf644282ef1c3e062c7ce91cd076a35cc06590b50bd22ef49ba4885826e360c44285e68dbb4f7431984690ee201fc1779373073a387409b86dd1c8a098c2f384d921c51b763b8807f0c660bbc23493dd073a387409b83870efa167436e841724664f3c1d685e90c020ed49ba8b3d2372032c5de4b3d8c820c8c06480ef0a9252fc78246dd8ee201fc31982ef08d24f741ce8e1d026e0e1c3be859d26e6024433d90090b9e4764a5b909f0196151425e83b5008e1c0c26c90390bce17a43008bbd14c2288c5c189e107de0d8c5c687fd02350e76331877100fe0bbc59e839d08022e821ced4c5226e0e1c33182ef002a48cc26f86dd23b246e402e92ad0dda0e745c046dda98a005409b84df0bce149c89b83870cc60bbc8e08aa7064e1b74956875d044e2c828e0d4c5002a04dc26f85e70a4e48cc89b82ef0646017406491c10eba0e741138d04a98b100c0808b80967b3a5c46e808b01122cf29eec6330ee2376c03f537594c2288c6948bfc977b2ef445d5273826e105c00a9233075a01749ba467b85de02448048323154e387c33d5009826e032472d90b29fe31cac13191c69c3b315c74b88dd0116022470e4fdb95de005c8fc8ff09beb357c0f58293154d2c5656b806e910b136484e467b826e0bbc10d93cf0bce0e7426c93dc89fb3b9462b804329a511a63b8807f0c660bbc234934b18264c6c3d595370b3a4e2c5c48897133a127480b84fd1bb6196432d867b162a00544424b158c36521a442c65b0cb219042a487ab0cd2421c46c888f110a03d4a4f937d03ee180457f87a70e220f8419b884916aa2c5441186f31fb519ee32d81e70cf6066c5be85450ec537363858dcc89fb1eac6098c5718ce1c9c8e5900888d31dc403f863305de37d494891cd08d213f432d94c5026e4ffc7fd870d03ce3b1c1ea923b24e648caa62c65b0cb2421c46e88a50c0a238ca4fc5490bda33929ffc2ef26c204dc72d935f063e032227ec2ef212613f400f81df125e01ac92a83d7025e438c5cb825f082e024427291f289fb424c27e8b7ca12701a40f3892e96fb4274037812f26bd11a63198df525221dc403f909b27fe) (ReplayFast.packedGroup 6 0x4312237c08100ae03ac2b082ef08de1f4462b88a90c02184c30b8ba3240d30c63568a7e974730c44f08a23226e53b4471819907de2fec131891717462a9a618cad118624bfc4f492e30b6642fc3ca4c318b6617b435a8b3d93e643044eb4ad1a71e28844ef85b3218121a66188a4c8ac30bbc3b7838327ae325c0db84fd0cb24b946af8b1d167903ae02b953900ae1584075467b8cb2196c4714561816e51744f440eba71a285a05bc5ed016d015e04080570ac229842e58b5317de03aa2b0c5610cf6020402b85cb16a62fbc752860110d2296c511933107de4932434d1d30bda33dc4348ad1209e360e37a8a188b1f041c71445618102015c2e58b530ac21f442c786010c26185c44793d105fa04dc00a83e105760ec43ca83b5121e2ddc3c285ed249a4ce2447c96d02123792434c5ed141202dc4ed458f90d24cfc56f8e390b2a21a499f810327a20bf46c1927305762a9a02bc0570cf6481a075cd7f1461015e33d80810b1e015c1778b53070e1dbc4478b23126607840eb8b7d0cce01ac223844501d60c9c1da8d5b0c0240066c988fd1f472d3c9334d938f0a1e0c97b86f523bd356e91485e6911f013c2ce82ef1c82315ca5b88a90c02184c30b858d111e356c4718d9329d9223e177888f1b260bfa6adcd5b289d364e09b80c904c62cf26adcbfb128f243c48a8b770f8a17b454e86370c721bcc29c819920b63d02454c2ef18ae39043b788851d2e022c044894680af163c33d88a900ad2b4616c83cb07de0d6479a8b77107a20e4aa0878480af015c52d8a2b13d2406450b405780ae29744f08a23141e44dc1e58ad080af16cc10c80810af217b402b890f16ee4cea454cd5b1b2602042d982190af222a430085ed00ae243c48a8b770f8a4d92454c5b3010215e4a6e85e91c72015c4878b770f021bcc9ef8c5f0fa24084a2288a88fa30bec7d1405799ee190c02b86ad0fa102dea878c5e80af2764494899f12ce276c62f8057016d33de51489e7203228522c7c67b0102013c1c28d8d05ea429c6b385610efa190467b859d0b1e40042cd8107128e14449a58c95038a07840eb8b7d008201ac27384d10a824dfc07585370bd20c9c388874f076a08fc0f9900914b629e45268a8108a61bd46508aa5954a19da804c78516ee243c3c8860b0f2640243c28903120e230c3e28695007a0fc40cc863f013e12946f4537b911614fa9a5c0811ace0e143be85610cf633dc2c790010b3603bc9a58a5b13d2285c9bacebd00be3602800c3851b1a40029a5c081070a1df42b0867b0b3a08646c985ed20121f4499d8903112a3af43568a14a6771e0462f93450dea28523e8c5ed12f626cc49e8a0d14961f44783500993be351e35689e68cf7020433d8d4714c228c46bf8ded96a6540c2e5804e9aff402450e4d47810219ec6a385cb16a634246bf8ea50c0237b4933d33125fe1e526f6c35724ce245c3e5890f16ee244444a8ded07de49342f685b7269645dc4ec5267922a1f144878b77122222546f683ef249a17b49b2524d93c2283c81cc3cb02213a962c9859510d2121c81c4d7f8b96319c5ee845f24cd351e040867b009e540c6a38d5b92a2263c4e38a5b25fe28ac4f48ea5142d351e040867b009e540c2d9924d1a8e24444878915122e2ddc3e287cb1ab618046bf45b38b6629142db89de8b6716cc2e089e09aff2ddc9bd4d5b86ae53742f486dd0b3a1dd4948934b07de18fc2158539058e35fa6a3c08108de356c998859d0c021b762c9859512861b72237c65718ce1c042378db11a8e179c2f2933b18993a9616c8ea4a49b020433d924d0efa167402795031ab624444878915122e2ddc3e287cb26ea5374300937ba6ca22546f683ef0bda278450783cb1c754dd62f493750e264d129bace390bd2013c948934b262e0fbc21582c7047e09040f981b11656085c16b82b9057e0eaa9b2c6392697066462f89d89ab7356c44a8ded07de495c3c98e43295e27ac80cc2d9139937b651189db1d7a28226adc9031ab6180404094dd0bd23b1c71c934b07c24f3c9b28ded0ede166c80c82fb008a179c21e812f129e1a029a5ce4326894a4662f8a089ab7240c4588deb1ab549363bc804f0cae319c3808bdd08de36c417d86e9042e1d3c11f467b85ea0e146b38d8d0cb2196c27e8137020a262406484030cf648cc309937aa4270fbc19951f794863cbca238a60a3b34a2c4f08a0f1f4e28d28e0c43713b144de4f08363144544d6590808317010d4e30b8613070a2fbc2c693f506a20d4c3b682f705f2105415d82c31126022a862c08128ce53726f6c85d26aa04243b7808f030e37b2836c269075d40e642e8f278bce3c9c2f0500985b253ba800c6130c2e163403084228b1f172c2c789c1088a108c100808c9fe3254c782c1bd06a93a86262844108e538763098617002e484a6c6c2f50802363268cca810d5e280a662c35906c227c2648c35919212e8631e8bc91bd52cbe06a905e81db04dc082840101920eb40ae80ec95a30fbca8b4961887a3b32434c5930b2a110c36ec85d0bcd19ee17e81050802100c03083508c670a5c1ef456185ea359c1c28c570cca13f44c48137020a100c5bf808306a113f6020804306a113ae1c4877888d317b4302879515a222ea175c9611bd502063b8807f05d62a8c040439d9fb63a848b1408185d6299c52a877100fe)))) (q (q (q (ReplayFast.packedGroup 6 0xf22602cc0527ba2ddc5fd9444a7bb227c5fd8f1b944a38942c04e99a806519c897422980ae376c658944f011e04d46b193d70452110c7168ec71c7209a480e422980ae32c4a27808f026a062c30b91a11bb65124300869f0d4a4f7438882130bca132c77582291d321e444878b770fc622a478d544fa892500ca3e93d7002a513c5c8547da892007431491852675358e0c4818b1ac551c6a3883b2a8cf1cec13186f117221384022545d856e0acc350544f85720af435054498a6214d434f53a3942a30365328a29181a279a7faca6d143a28c460689ee9adb04d47934d5384ba1c143754cb180ae32c4330865d1aa604dc56f87c90bce3b1c04984d12891354e9d28ff48f9304dc3e48ade9963015c6b68cb118a2354c04892d5041e105a6a9c05719620bec6b68d5328054e366e685e103be17fc0af923ca01338e42f04e3780d638da658c05719621cbc972869f0bce123ca124cb19ada015ca018187080604d49d183e11bb6354c92085e70bc20b5c17e84cb0bd20224221869f220a1a945b38711196208a474c91cd20113a6650e8a8914fe191474c50098f2640249c6890f0a9240ea114cc3b0d0208a43a38778a7473ad402b93a3280551262ff826902c22a9aa23c52f0a56335a3e4d47d0f91511699c9290a82f12dc11d4d539bb6354a9d1c1352745500e99d808316021a829d1c0571bb617842f38e3909fe13842ff93d702be0bf423790b2a55f1b3c9d187929adb015c9e78d6d274a308498292ae9adb4f3c02b8ff528061cbc34f848f1ada0232a06ca5517fa288a7fac65f0cc219543ce88dd11c6010c0108045111a17b43028ff50d4d500e9e78057255e0bec6288017026a3fec1d683b30372500c0b085e0a8070f7c68293f5821a06740c652afa79e015c95793d727ea4f7422193530bce1cc409786a10bfe0acc28685050eb94fd62ef85e1026a4cec9efc44300894abe9e792af0e4a24dc4ab812f16c54f7676380570d4a1a7c3988d1104d204d46ed8e39075d2ab62478aaca7af010c02286a4a7a3006400b8266a74b197c3308266994b4c5c652538d94b229948eb894d1316285474a935091cf239c52c5365812602449b385dea6c7285416c8a28a55f4f3c40a802f0032005c0229180996332c45075181a3024aba9a5c48522094d1e1c28e3ca6771a94688869ea5cb14bc295869ea5ab1a8429986a4a5174c5ca96527b8bce04dc1d191190edd3c2e9268f0aa4e752b45264f0b9c523c2a926c3851b1948a629584c0a00341d48008416a4430a2c55351d98c961b42287c4d50a1d46762378aa705f6022a8cdc6590cb6022a88cc6590cb602325c8c2fd172143fe12182c4a18b1e54860cc030f0542fe1f78e6ea043066c142828f0755406614a81eea01329a45088b0514c9400615a87609fe3007c7664fc18e02195c6d84fafaa7e0bfc35a93bc9e170bd41c2842301060d3a750cb3d0d0214040374e25a8062892317c2d90c5d379601883549ab701743414c978ac20bd46b3865926aa4672619c095084d2cf634282950d012b4616c835920cd20562d98135279e4bec04445b3811e02445ff408183ce0caa02bc08100ae18543d58814893754fc9de86bb28d50d4e4aa899313962b2a18ec94d1316270c5654267808a01042cd40ed882a4b52075c2d1040a08fa02bc0570936180404080eb063a0d4c07682670b662a1450089e9241e28f22d9c5b306ae53fc5688e55121e24545bb87c524f624ca4a3cd031ca916ce0268d0924424e94a50899d1f5d03b607685b30b961df41ab894715a33ebc521494781da0d5ca7f8947186643fa2d9c0ed240e39544888d010b661df42ce8947251644dc9a349479caa24543e2890f16ee24ce2f68ce3282d16ce076835729fe481c72a89150f8a30cc2d985ed19c62772133c6570e02099c3b786830b960c4c3be4353863a03ac04080570936185c309860116a60e1c2ce85cb009e0cd49038e5506a6243c442cb7728ad0d4e72a89170f960d4c4f092e714690d4e4a38e54863b03ac04080570936185c3098383226a16343be40ed940227a497183791f8103ae02b849b0c0203ac95b8e55121e245c5bb87cb25ba17b48ec40eb80ae03ac040805709360d4c83494f1000e02dc4ee40eba336541c4f0836f141d015e07580810b96015c3be80ed12660bbc84a876f063a3a842438483110a3a9459186670c02185c00b81b715a20ed4800900295a30bbc69d812f08dd2216177876f0fa2011409b88850c2e446400a80c9063e11ba18ec2ef0b96195c31286591d4a4c643098617026e0054237909d063a3892499c0ed01d602042e5877d00ae0e22454c5ed2675158632d8d6c88df50341d840ed810203ac2e5877d05ea359c1c1914d08de03b47508b23090e120c022938903820eac7f88e390b22177c6da84e509f63c2a076c2f50b96196432d896d01da4afa237c2f50102172c3e88c57257e4c64076c0ed1c3903ae02b930308de020402b80eb0ac20bbc3b788a91266180493389150f8a2cf4434493381022c8c2b082ef0ede537436e8ec715a2199c0db81c11266438c3ba850d0a0a2e8e3b18759056e066a568c447088a356a434c869149522a632c865b15a2180493389150f8a22a459ecb3d294a296a59ec5b30bda2cf431c81990d6a27a2568c65b0cb20204862804526c522a645a8ad10c02) (ReplayFast.packedGroup 6 0x125435382b318ee11c448e85030eb915be32f948f15b24a2421e85d30add54b6476952b96ee49d2a91cd3f23dd53f63a18b0d840e1a84a7e86a69363186430d89b10caa2c342329434a8eb186430d8086955b197c5568018a717101ca3a808a9b4b3694a8f887b2716186430d8cb7241a1cb499d912f15b242bc04581372201547e32a84650ac2547c3b7538ba33e49f443d938a9b4b36948cf93d50e5a1ea4204912f1df6548ca94c5df15be546aa91d12f22564c14910c08d026e179c291852b0d4e084c169875d052e488277dc65f1df54f568cf832f20ee101417a874127aa1c72a8fc2fd27ad546e972866126d1369624d86190c361cb46d2912f0f3e358c63b551985aa1d72a8bca870dea29f2953d201254d53ee35b86b913ed52a65178a1b198a4d3c75d4d63a25617e42ec8255059e0b546b183ae961b186c30c849b0caa2cf43429435267652040f494f1161a39ce10391b097ff3d641e58e728937450c24d47a1a38615b224dc7a10936185458c914b092612445ff8e670cba46f420994029ccf442c2728f2700d6399a5ffc7a10c2a452c24884930b924c145ff87c912d92ffe3d08ad50e6e19743e88aef05fa50944ab94f117fd50d630c861b29494e2e32f8efb26a5126e24d87a127161eac3968c1329521e8c3d2861b081e0afca7d9402a7171e843d5938b0e5a50d46d2cda5225d543e177923d07aa0a1c1d8550d8332279aa85c7a903063c9c2f3950788862b62a7fc7412a4553f632f8494a9f71a9c32f9172a9871cb457f54878cbe0232845c01d05fa04dca43810f15be159c064501b881204d49fa449b8f4253e424d865d0e6e2b547728d6712ae13848168e6089371e84a7c953b070a0e0c24d86551dca422c9eb449baa761e8424d887b2986406c30c861b241a53ec03585f92202534c93c8775227553ee23890af29e21d0c7ca501ba00a49f432f901b0edd530e43d87a129f20cbc6b3865f215e49f42fc86190c3642d4045871c89370e0c1c287a129f653f43ba94a92276530c30d849aa9871e8489d94a9273a1e9c0368069298553f63d0856d0ae646342fc8f9305f202f4a7e86190c360054943c40b250d53f6a518afea9f70e0c19787a1080a0bd4a7d8775295250d489d871ca9f715b48c6936b279d44ee205913aa9f30bdc57d54479db24d9ca2393ec8f431eac3d054f785ea4daaa7ac36d13ad0a469ce81e304820a4434450ed8c32186c87654f18c32186c00c4ad187962b42802c43d24f92bc607a85a708ee03d48028af1214953be2f48ca0a84b186439e84df2842179c3319424a9c7005400c803ea9bb072465c54d98cae43caa46d48d21f5534e94485708afb240c5bb8bf50afa39c2a65c87b0bc952c607a8ba8a86f17345a950f9aa1638ba86ccd9d1206242441f87cb2962393a7d7d0291c9d383643d8e0d0dd9246e48d8cf101151e863d0938b228634dc3938c010f4a186c1f08faf177a429c3bc954706ae0b447a091630032005400b8f592112066407a819517513ebe3d08c010c36450c9c590d926363eba86cc7a1228643e461a50178d6a28ca706c87b11361bc23d0d38b0f412a8e1c393ee8f4334dc8a194cb0f420cbc8538aa3286a1c72551d4e307c210348c791f105fe00547a0953f22c643ec86c93bd06f2236442a803510b216bc7b9819907763d64325886310c2219c16d883f101e2ddc3e28d3f224e38342a78bbf1ea91e868a194cb0f4250d438e8aa3202e0bfc00c8015002e54fc2d780f506c6236442a8859033211ec32586b5277a2ef4a1b819517520f841f687a70c02161c7038cad19e62fd42a888b113922bc25d4c333175245da3d0d4cb29a653645de8d9d0ef20d5c3d087a70c363d048b1908921f60f8ca2dcadd17523dca3d0c40f0f42060c2f3945b1e4d5366a6594d3228653643bc838929ba538e3d3861b1f5d537620787a12a3d53668a18c34a9a72bfc3d2861b081d532e8a194c58e6a550c15a9546a97f279c5148a3b10e62992a5cc9e914ce28f44398a2aa9630f2c18354ad9cf60ebaa54c61917a5422e2328ecc8e771cec84554a5892a4ceaa50c209070a348c6e4548fa5ca110c99d5157a2ae252aa3ec4e11db12a5e51b8a3523c22a5aa33c5e70bbe055ca48544f80ae2ca4a27861b081246f4982906d826a102430d808f28e20bbc2f090091d8e41b2a27cb2900ae1eac98d938b288b1cb489749b1803e005c24a874313614f763a1808b090a2b628cfc40721c93bee3a0848f0d3d2ca602b8cb10452197c330865d165204d40c58d2896532ca402b82290cba198432f876d19623bec3099391002a10048cf53918cc2197c8ac804311c6022c4528b21016e3d6277dc6291c8a2d0c29885270a6a04dc91986a728e23b1c104819b1df6358e02e875c9653015c114865d0cc2197c3b68cb10c022ca409b8e9901261cc4722846f1d8a4e4435380831ac54e462c8858b01920c7c3be4ec59c6e38e49c84b298caa198432f879d23562374471888d0bda2ca274cc41728e1358e15c8b909a53023c04482fd28e132de6288016980b34a43c842299962015ca248229003e0bec6288017026a062c70f92fb1bb638e471b8cb68453015c65894490c02376c11487251b22354c23a91c9025e3a6430b8d6327ae13842428e2d0dd23b142f48e390de6387c17a8c0514da3cc450e85811c0a)) (q (ReplayFast.packedGroup 6 0x154442987c5252a489ca8e824904961ecc5e28aa90a7618da36ec291093608dc5418a51001e54dc2f485fb225617e4aa88a2f0dba1ab453e909326e2449236eca1b269e317c481883f124607143568a7d290a24bca5191248523408c11b800f0dba52cc6b585670b3a0a44895955712062e9c3b9900506ae0bb497792168dbb408c14882ef1ad617e484e912b001e08dc24d95510dba159ca40d23d29020c9a148cd6b204617a400782372aaa52cc2ce8565009e4b744818ba70ee60d5c746942305225452aaacd6b204617e489585e9001e08dcaa8955b2aaa54542df8a4caab752142b094a304ce19642328b3caaab2a443b988ed16ee08dcaaa5551880a5542aa7cdd70e8e1e9a811d54f046e003c811849b23d635ac89585fb2aae240c5d3877306ae4014176804f2ab242344a781e70d124ba4194555985a6078412055578bf244ac2fd85e924ea1e1484981e70cb619641da8d1529ad553e6b59023046e126c8f585e921634b744818ba70ee6508c35883711419408e6b585f92256126c858856b20460bbc84e9327247a0c9c202948183c20e32811cd6b2162126c8f585f9225617a4007823729021014548945f0ee6521423288ed18122ddc81194a3826e1f24a5185e70a461d74142828f154d520611b800f279e5544548945f0ee6521423288ed16ee302481150b1893647ac6b585f9225617ec2f4800f046e42c4202954f2aae5214a408688aaaf47ac80288ed16ee5556a8a95539502328453c554f846e126c007945f290a2cf4344865926b2078c1438aa70cb64d5aa2fca9128be1dca858c2370936003c9e795512a9e0bbc84e83ab04aa0a1c1428259009e42c489c5551865e0bd483b8ffb0e6a1ccc09a871caa9f2a443b988ed16ee517c59e85610cb2408aa2fc8ed16ee323ca2f8a4f2a9b1ab453d4d6b801e08dc2ef85e1128635ac9d2859b01860604714885d22ba4da483b944b1f4221ea9d2d53722e3126c9d29170959f2b3c3bf8424aa971ac45065537801e17842ef812f22e221ec91a930b129e3022a8ac6ab2a6d3fa665386f5160e1b4c0a78fe897ff005c5ff4d6b801e177c049889d011e512c6b1c735080e1ea20aac2cf2a31003e30c800f0bf20b5489585fb093608dc30d815526f229445418735059e1d744a7856e82ab08dc24d8619001e17e416a912b0bf617a430a91eb1ad61cd416781552a8e1d743cf894f05160b14a96908d040a40120aac6190e6a101c6b1400f801e186c30c8615046e126c0aa937914824c4c63b91c308ca11b409082d52a2a1bcc4a7812d11be3e84a474155846e126c007861523d6552463b92e923861194236861b0c32326430c82d52a2a1bcc4a7867f025a022caa5815505e20caaaa5d44d0ee60d5c74681ff05a208e2a8ac7350eba0b3c037812d233654540455549846e511aaa0c6ab28d5511ea238a792a6f1ac452554478d561adc526400f846e126c00793130c36126c30c800f26f218542b08c771dd6119485a808aa86b44943405313916a294282bca510d5a2a0a45aca830adf1ab453e400f846e4c4c77591c3216a003c232856120ad003e11b800f05de1dbc2b790af11361cd4281875d05a230d2007c12f046e185430d8619116a101417a800f186922d611b849b0c2a47ac30d861915221dcc4768b77286a22d416a806f08e253c4167875d0de6323c3558ab11429323e6478a80916b118471b825f111a1adc45a5057a0ae22d2a1ac7352549508635582fea7cb1864097815d0bca11bca7884e4a3f30b4c12082950eb9097e17d801704be47e41d553d58782285a9d2d2e90ba615c2989c61522e3126c63b4d6b8c36186464cc34705fd15be30d861929e2005c33343478d6254fa11bc3470c2a08dc8de856f247e35ac64c93130aca4f926b5c347046e19749cf8615237a15bc91f873724fa35ac2fd912b0bf224dc16a86eb1b4b0a143ae4d6ba8ee46f264cd1bd0cba2ae42f08183280515be39b865d0c2a467ca108ae7225d08de1a38615046e19543968dd718425504a014237868e18543969541068e18542b7872d1bae32642fc912b0bd2126c6b7912f01060b546b5840b056a197c9d2875d1cce0a5414b85951a2a08dc2ce954a9adf1854049849329fe45c4a234d6b9bae020c2fd86150d5212447938d6f0edd32662b783470e5a375c30a85df10f651da2b7c3470e5a18548cf93d515ce44bc249859b1ad621740849393003648821b4c1331e4d0d1e1a387370cba36941b491bd247e4e7c85b4369868e1cdc32e8da50936186c4b2856f28690d1e6d28369193219543b7872d0f52550435083472a91523e8cc8a2ea00b45143b94c9986d23264802927d0e5a2b6264cc72d2a6e17e42f4849b23d60da46d287a92a823264aa5948f2a92102ca23912eaa931ea4a7f95490cbe500aaa5d2832a562d6e7468b5aaa931ea420794ff057e12543534c9986d255046d2953919315506048950aaa731ea4a9c840b041244bc29586a699330da43d48da50936179c0c191ed193154e620794ff29f954de1b4849b0bbe21ec63b484190821782466d533119a0222a99c65f0cc20222a47c0e5193126c66538a3e86d326c4396849b23d6186c30c8da5225e53f4a4785e9225617e416782d52a5a551c3ae879f05160b14108928329f61dcc4ff83691451523e30d86190e5a44bc24d8da50ade) (ReplayFast.packedGroup 6 0x43cc5f386851b9a2cf42ce86f3129e44ac2ba8f931cf61794272801f03d2186489585751f261794272801f0196126c30a815504d6489c6ce87892849489e39a840b248d1e26548900511fe23d41dd8bb3292d05561688f930196126c30a840717b24f941d7838b05ae0ae40aa94248617003c3c485d70936185489585e90c02489c9908a1b148225e418589eca64308341678735211a4c842058205248e312c47282530516514c11d808b0eba1db425a8448a64325e4744420d846e0832913c78922560b3c2eb85d90e6a003c203825526d6489c1d7876d089201743ae84b323194a9ea29932e897f1cd4168823f174a12fc3cf8da29d13401447688eb157a30345bb8d5d8d56323a5d2c23911ca0b12106cf95182e083404547898e6a186430a800f093624ac5d2857500d2032c73d81530bca139400f8447088607bc744826b1aba4a9c50d8a412a2e27b41b78788a54f1cd42b7840b211a491e16893208adf15bc2b6859d0d5652fa744c5e5099615d4065856d0b3a1cd424d840708de3a245ec82d704860ac415c9247071608e44ce92a72a2e52a2953d00511da23d441e87e317664a9ca2a86f50da5555e14b82951a29555630c861b002a1cfc007865d15aa259406095550ae12b4e56989dcaaab12bc34f5549871608f2606cc0d142954de30d86190cca005c39f8964a8eb197439b9475189e255a891c05d224554666d290730029537604884df1db152b61c58238a8cf48245488a1aa8a7102c8c8544d9b3a2a44a268ed3292d51465208a2f14d621cc4f6544d93b228240098a10a84b286c9a792091d75504e94f9241081d501e32a8b3ca7c714ac2218f26a7ab01ac26a8089027142460ef9090a74b101ca03508b801e171c00d908aa6a7102409a8ffa9f73176c09a9353002e25f2009c19906c6004a6e8c7ff16ee1f8c36882431ba20eaa185c1991f71055680288f5176623b441e8a91047208fc0e2804702aa0c2c50889d901ea046a744cb911d114d0e4398a2e962710cc5899050a657427412f52ef85de4daa913c5d922564cf49c54e898aea3e4ca564c4f846e313a401ce891005466632294dd281545c62218e569f9313d427786369f2b12142244c0d94524cac6064f7796ee548a6aecf951ab92e9603584671255249e3b782378cbe19840454155974a276a054c9e914ce514c515400f801e1c9c7bb80a90cae1c04a138ec90dd61a0c3ae82b10a2d02a624d8237001e02a43938f77148229f40aa8091252a4bbc2f485fb225617e450d925d126e0b54481875d107e0b4c4938a0482ab126c11b800f01521c9c7bb8a41233217a42fd912b0bf224dc0aa84df22e21bb450d824302da0f847e4415582aa4de28ccc00f01523ddc8cc4ef3a0e64de26e3cd53278d08de054800f0e4e3ddc91392ef046e195c380942718ce424c6e386830dd64d0c9c98ef30a2d4bbe04892950bf644ac2fc893704b60b543ae8285051e0a345628d15011108de9138f77001e1c9c05491990bf644ac49b823722e3096c04984df28ce02343768e6101ca0a2628b8288846f3ddc11b917125494a5667485df0bc213640948937251d489e00787271eee552432b8701284e3b2434186eb0eba145c16888faa2e3003c39380a922e21ea28cccce924fa512a8b8d23f056a49f4a3b85fb0bf224dca8c515d8d6e29e27bbc2370936003c0548727278e3694036870505aa1d7416986cd0f51382e32b8b3c9b4b1cf426f8b0b284927064e087b90d0132b665c883899331934656493d8de61bb21a3c243258102a624d800f0c321c9c11b80a91b2e2a0c52886b50d5a281453e82d10cae1c04764875c8153003c0548347123f545435886b30cae1c045c389f6868f02a40078237149a1af435b8a010fd629e2136ca3d233228aa054c00f0c321c9c11b849b193218548f584990c361804136891f01520d1c361829b0d6224f44d98a47141a28cc6148371076e0b6c47688eb174e51341f38dc516ee20f441b8bf127c6320418485f105023dac3ee87bf105e20341398123252902a64a8898f138e29345338a17147a4f5417f8da518521bcc47688eb11ea2e9c6e293e9107a20dc5f887c50116320475c8ecf01520a0463e880728261eba48fc29f123e1bcca8a8da594ce285ca268c28993317ec89585f90bae24dc16a88b59b4a1bb22b7ca1728a228f2148d0fb28a23d62136c61b0c322bbc64c400f84da126c1488a51001e08dc2b794b3148216741dd89ed1c1617a4895856504de3ddc45a912183ce1c343444f77833229041dd89cf132e256450d925d05b60dbc483890920ce1f143e580d10c7e3e9c781853b0a7a3dda705c49b046e27b42ef85e1128604842cd885d0302030c8f6915d0f62375c1f0834306920c9c36eca1b244e382c71d456f84da126c14882371506294400786dd225617e4aad856e8dbb08dc2ef85e115be250c09a859b10ba457483b426d846e126c1488a51150629ac36e8a4104da45c42fd912b2626253c0f3868925d24bbc4319371224228ba9b8ce2f13d94bbe5208a831a02408c890d2530d6a2812811ca2f1ad732d44f6426d89360a4436e823714d647ac5438a830c96294400783d9274a17a42fd912b1ad604842f386ad14fa253c60486b5140a0b4c0f1868905322274049826c9ad7290450d82db0776273c4cb895924ba448447e89070a9e))) (q (q (ReplayFast.packedGroup 6 0x48404880930a8643844bc803102a64ec494f83e10dba055484588ed11ee54b45bb87cb191e07740349013025a1d7404682c7033608041a88357159e406a0eec46b248905562358fb70ae23a3476888ed11ee54b45bb87cb2a461bcc3bf89711ce9054e06080670bbe2274063921b253d031e007806708ba11ac060849b018e4a6c39a87330bbe179c3e4912b0aca04d4aa8892b17fd031e007806708ba11ac24d80c120ee031c2f4912b124e0c2c4bc87a907c2101c0aa81531cf6286a0aad077001e028489786612441031e0609077001e019c235849b0bbe178456f889d2a3643844bc8f93018e0f840a98a1b14d627b451792091e6d054e80288ed11d62ddc55e8d5d2745031e985923504b20bec00783ab052e0a3c0aa406783ba054c060800f018e17ec89585f900ce253c6048b3d0d12196414694d723321ccc2a1875ca3330da46664067818e44ac13785f90bf617a40ee81530182003c24d8f8f244e1ea4388872d0e6633340338cf58b8e33d2033d023043225e49148959132e2a1c50d8a4114fa29ac9a789ed24ba334c1b7819911fa21840338afd233220c2914d52d2117422c3b9522783ba031c2f48f8f0bf217ec0a9849b0182003c1f0840d2243333487089792a5a3ee43b98ed11f6e422ea1185378a6e406e3558a149f73286c52089ed24ba3f5c7d34fb7841244c27c7c49b1eef0304744c30b1d111e269f185e68dbb4d3c36e89ec8a6f1aac63489e683bb030429b849b001e521442085570d122f9c89585f903c6077432c94a326ad14de0a980c10936031c2fd912b2aa20c2c4bc8e4b0a6e1ccc80d87888a6f126c00780c1018e44acaa88e4b0616054c49385369c97003c8458e4a8a6f25e41c5912b0bf61e242a18f770a6e46327bbc04d0986122481145378a860b4c8fc875d096e18cc14a828b0a6e08e42ed9367281e010a79bc19905b252c273dca6b13da49945174e4b8f9204dc10585e6925700649bc80171e4e4cfc7dc492788121ea23c4c01917fd082e2a1922882a7126c06080930e6a031c2f485fb2256054ca49820b003a3c9c090830b12f21e244a78689038a078c4ce90d925b91e2649587888617003c2e38ea48417054c06385f90bf6023c04980c11db213942238ea109361cd4063808f0182054c76c85fb02724f8ca4985e902122d3474441538182358a063c8410183126c00781530c32186c00a80c10e6a3bac0638e4b0416249c1854e4b88ce470c85a94d3025a01bc16795571ce9031e24d800f02a6186430d80150182031c105801b003a4e2c185c5e908d61854744420ba2560b3c007846b0e6a102c99982110d4e0b14256828b0eb9031e30c861b02a6005400780c108ce470c096806f059e030c06381210416126c2358eeb0e6a1854a698979097239d43b086f305161e7c1628d1304a6081c1068a1b148228bc1f1922a841b40147bb88ec8183054c060820d05e633c4072912b22463742106c49b0c2a054c06089790c32186c00a8735003a006c300820d0bd217ec895938b129e0b3c344875d03c614e41858d1da8f23b42106c00f0e6a007400d820b0aea038c944894f09ca1a2403685451f1e07a2060c6190c36054c00a87350c2a003c06082f319e2039489585d90ae6032489182cf1cb64ccc108820d04bd0c2e50d8fb71481030630c861b02a60054060912b059e006c00e938b0bd21cd430a800f093625e473d933305f2102c12991530422097c956838f058a15cc4729416818318640a9861b002a082c060425388164a9a106c4b30eb9030624d861502a625e430c861b002a15d406580bd01821a3c94393328417007409b90b505fa101c1d68e3709c9054e30d8619001e126c106846b08ba054c6cb8061002e51ac02286ab04be0bfa0a9c00f041a119c22e846b02a6186c30c861509361cd4045932b061617a489582cf04a6082c744430b8c32186c007846708ba022c99592e905e2185424d91c318960c2c3d88f37064e075c1c6420d82a6186c30c800f27060834a788061002e0114a71825f0986151403791211a3937460f386889a3b186430d82ff093655046cb425f8e5a1a9a106c1532706003c106919b129e2f9a106c153001e1854625849b12f21864300825f0bd2175c10689271cf60bb46b494530f9a013426185390c6e347493a492baa5a4012493c40725dd097e0a9857501961854625849b12f2180412f92890d1e35a4185844701151a3ea5f9451200a451447688f516ee2ecca2a8e4b292d097e065840705de2f84493825f069e0d5418f82b90755097e12f8a8714d6545c51789ed1506004c3fe8dd117e21a3c738425fa00a4514054c8f51766518435580a882a7186c30c800f0936054c235825f1b2e51ac355944505fd097e007815308ba11ac24d86150e6a022c12f85e9225617641678253041624ac7445023a11a3c7653e8f1d14093a264bc8e7baa56212447690051482408c535492b880e4cf2105c40b04160b1212fc15323860484007845d01161cd4235849b0c2a312c4bc825f189e0c2c74487899482545ca47430b8816082c17b835484bf470c7c98735001e186c30c825f025e18cc1ef82cf02ab39d42b841538c36186430a8601001e126c0aa8d9729e2005c7ac897d008a538c26185390a8a3d042728c6911ea1f1431b85e90bca24ac0a9857482ab1864007830b2336) (ReplayFast.packedGroup 6 0x176c3ae808b0f520f840ee80c701ca53520eec5c70b2616542569380818f3ee40878979200a032447688f5019620f45d9944c815300b4033872715de023c00793c319d217848f680a9289615c4063812d1c82022a054c06715de023c01685e123da003c0ee80a903db171c2b841dd805a178409080670e4e524c577849b148228bc1f186dc8153003c054849b005a17840338ce90e4e524c0ed8aef08d6023c8f68121278615c44bc9005018e23ac0968abd011630349f486f30d5609b20edc08f012646f432e94028153019c577808f289600b630d86190c2a180424d800f00ce1c9c0168d9729e244bc00a80171cae25f47a080a3802e538c89782ff06fa06643b988f50f8a18f429c84c308d65502016c067015200b4007849b00ce4f0c3938e41014611ac22e808b01ca333caaa85710972031c09685e50db6416c81140c7926e01bc1678e74814739045778615001e15d4678891b25124f748b8402d80ce00b405180a9a256175c98f402d801e00b422e846b0936186c30c80671b2e005400b83c728d5028e0338727001e4f0c24d80c703b634d405483d9005a1174235861b0c2a25e4051838b041651d404593e90de607746d182d103fe12ec11f41dd841a3c720edc93700de0b3c3ad4163926e4af2063c79f01520f64007802d08ba11ac30d86190c2a019c393849b018e25e40518163148229ac0ed820b11be51d413093111e39076e007845d093627b49e18727126e01bc9f48e752546022c2b8876d019602f4129934282c7186c0078067005a117405180a907b2031c3cf846b0c2a126c39381db041651d404586651f4a058a0edc49b0c2a003c033861b005a11744bc80a908d64f0c393893700de4fa473a92a3011615c43b6865d019602f412994bf0d5652e2063d3c30eaa0b3c9f4806f0116028c10540a9801e00b4235861b0c32126c0338727230e2bbc771912f284100b630d86190936019c39380a9005a17ec89595370e0e175c49b93e7263e1bb46cb806129c6145c142823b0ef500b6054849b0c3618640ee80c70152185424d800f00ce1c9c69a802d057e0ad43b0875b0e020e2c2ba856d019612fc25989a903b500b64bc802d18ce09642ba40c78152126c30d8619018e07761488d96818f1e7c05483d90c361854007806727861c9c24d80c712f2077449b806f27d2095c95182990cba195c0f68575248e0966065856f28a1077630d8067001e4f0c063879f03b9058e1c5897907b2422c47688f516ee20f45d9944d0196058c2ee86f125520ae43798ba52a45082e0968f8483bb019c054861b0c32185424d872718ce15d4065928901c6138404582611f4a313c98881db8ade3c72063c755059e4fa414f806f0116030607185748153186c30c86150c02126c0078067230e2bbc7ed951929e21c74a71897d008a0d943b984c311ea14e43e28c851e81019e03380c1001e02a42fd912b0bf2031c235845d0ad605540ed82ed1ad2448ca6681dd0e5a4a6c3998667221647c478241dd801e524c3d4875d2482150c66641db8182019c054912b0bf2003c063856b02aa126c23585e91d11055624d82ef213a5544a4040c7815244ac2fd8067018e253c6e840c7818e003c03380a90bf244ac2fd80c102aa35a40ed872d0e6a1ccc666840d0f4e1d340ee8cf50f99077626084c30ace01340f0925283b70bb42fc85fb001e524c3d4840d199a076c99980e522623edc1a0946483b717eca4885430bf244ac76c813929ae4f8c10581db0986159c929804c82ab126c06380a90bd23dda063c00f00ce02a42fc912b0bd2030424d82ef213a55449a993a51c960c2c4bc81dd018e1ccc0aa41dda90a37420aac97905de42749d285e9018e150c0aa923d22460a343ae415592f217a4065856709920134169875d0de631c48028a8714fa29ac4f68a2f1942201400940c7a6561c7400c937928d6236454c8b79194102a603380c1001e177c2f080c708d62274048809301524ba40aa929f1a26103c90c87b105da35a40db832a82ab4ba42f0800f0bbe227487080310a56024c94d846b2826335c5e69131253e0bb41a0894a8153126c033800f0182177c063889d21c225e4235929b08ce0bbc91a930b20ee4274a9481db04b20cac19283ab01960d5c1f080a9150e29f453589ed145e2a0c07a80130ffe1ff46698abd0d220cda063c067001e03042f085df093633c49c1856d0aea1fa42ce80cb0062031c39687350e66054ca3b81551d42196c32c93d527d9055634782ed1ad20d5422381bd0ccd054e24d81350e3a3d049bc916300262ed454c40c78182031ca3b87a8818f019c00787e9270633c406085e10bbe0bbc09a80c71d424464676865b0cb2466c3e694e321ea4fb2063c0c120ee019c17783910aea032c2b6859d001e1fa49c18cf10bbe132c24d8be1018e150c9b284d12a5214ac04684c300de42740cf804d04de4a741ab80a912b2273c5438a7d14d627b45178a8300261ffc5bb87e3194217c47f440a981521dca063c5e1026a126c3d48407225e51aca10937880cf003c033846708ba11ac060849b018e054c396929b0e6a1ccc2ef85e7221617a42fd92792046466492094d71f1e465c100835482a7031c007806708ce11ac24d80c102a617a42fd8f8f29261ea41f092412241054e03380c725d2003c22e846b093603042ef85e1113a)) (q (ReplayFast.packedGroup 6 0x42340aa90048533097c14d88ed11d623d45bb8bf10f8a3e6c135847f16ee2d5435591df2196208c3c2951d1f920f3418e426b8bda554a12fca5b0d5629620e3c2910c3618648cd8dcd21264cac5be4195801e18540158a8d0c3618643008067032a3b4482a8357152243b42104195801e180430a8a8d0056019c2a4802d093a0a6c47688eb11ea2d545f887c51f363f3c7e193b90bda208c31b86391f92145429f81691575051e23e847f05be0b745f287af2a3a064c44385eb2159019e4a089b712fe29748f18a5b141e0f2c1b88c2911fe23b447588f7174e1be437b883d17e21f2c6e287bf0fba31f43f9883500ce1fb42c082df05ba031e23e87ae80cf1da42a88cb9060e0c240e380db03322bf2016c02b001e1854033807f032a003c30086150056031c033807f005a0c042a4814720aa097c3588a4f1466192c99a425f860228f499a83650c8235a4515414791da23ac5bb8bf12886440ca414067801e00ac30a8a8d05361804033825f12b2265c5358a8314a217b42d0889f17ea2ddc45887852a3a0f340a3425f805618540ca8067018e0bbc203800f0c2a00ac54686190c02511c12f905506ae426c1358b9107560ecc8cd808b213a1764764870b08c6143a135ca8d0572343c802425f91da23ac47a8b5516ee2fc43e285b91f3617b441187810c6e22ec7e484a10df2213a033c00f0056019a063c6150056003c54680c700fe00b42f690b0818f00ac30a8601001e019c0638a6b150629449a785a10bda38143c240c78c2a00ac30c819504d6003c30a802b00ce2a3439a80c71da241540aa8a90818f1864063825f001e00ac033828b8ba223b212fc26b2335065653386b1148d031e0159313001e00ac30a80670e6a031c999908d02ab0bd41028e64818f2a342f6945e80cf297c016cdcf14b500ae0078615151a1cd430d86190c0200b4334865518a226d499d86a108ea07cc1088155018e4f7413580671b3a097c1c58ed114d6286c015819484bf297c5078a2325663b4455f8f2282ab185401687350caa1a84108800f0c32186c99d8475151a18040aa876f05de095c1c5900514d628bca4f89ec84af526451a41558c32185430d802d0caa4cec9068c51136a3b32016c00f0c2a2a34300802d04ae31449ee82f305220a6412f8a7d14ca1524a2b815512060dec630425f951a0a64180825f150e29ac52086452669097e180873506160a2c108915304be0d5c23a8773071723b44758b7717e23e6ca1e428b851611d434f86410d723a9c99a89f4861741fc23a8cdd05170c2c5348a37144a0d94145430b9f36221444f429994be28d41dd826d06ae0d948a98a2285231cd4203813717222e5c158909d0a8a1d7402e85012169095e30c861529fa095ca7d928085170eec90a426d94be297490a8a5884af29f4106ced713fd00b630c86150c02003c1068c5127ba09ac01682570422102c17c91a284af095c54687351b3a09b41458a7d142a3a347d8428b9d524bd432281958a92065441c8b5b145d09b68f78a40805b314439a82d1040e41fc136823b04720e2c25a840b248e00b43ae426d8e6a23940f782c5052a1e7c3ad4067951a29048f08a371416019c2c0426b803a003c09b82fd1d8a11ba106c00f0c2a2a3430c94fd041a4a0c7688261910a23b212cca3b0d6e28ca12bca5f04a7296435c89f8841b101c10682f50422468a106ca8d04162e6467b86f50bda200c941420b94be297452c8a0f06e21bd48ff41dd8a9234045fa880f06623e6c3208c18832b0f8c6628cf30ed611d44288c150d4d05563a189ff1476081c83f86a108ea190467982e11452102c8b340c78caa4cec24291ba81533b9c56484f10c6d028e16390fe80cf337c614402d851609aa007c0a32256019c39385fb126e096c9f3802d001e4f0c06380a901124a3c17980e50192061c3d440a982aa031c00780670e4e126c051912b0bf624dc0ca825b27ce17a40549379002a38a4a7190fb008a20945a6890312fa2e9c3b9835706f655649de4155818e003c0338727014644ac2fd8937032a096c9f380a9005a4f0c839951902aa538c022856b0ace1312063c0a32256019c39385fb126e096c9f385e9015200b424d800f018e0774044820d0416171c0818594841b1ea41f08fb884171ea4206897903ff51e480241dd80ce126c007802d0152028c0638727225617ec49b819504b64f9c2f49379002a099c0b141958a86137c45a41639eb250e490f9162818f44ac39385fb126e096c24d8da51b8e41cc12e912f0eda0184a7186ed0f52176c36683b105a64d6411d40a380ce00b4393929501522ae40078f411c6a005c674849b26f238a40228b4d12fa458c42c803510aa0df405181990ee623b447b8b770f96031c87d94391a7e3d447b985f11946054e56483e51789031e00780c700ce00b43939295015238d455c801719d2126c9bc8e29008a2d344be85e127864f1c0a980cb02a9031e0338ab9015200b439392951eb238a471a8ce9002e01145a6916309364de42f08121185223b441b80c721f644448f440c780ce2ae424d80a9005a1c9c94a93791eb20dc41e58e3519d2005c0ca8e29008a2d348b18c2911da20f418381c5007e018489793c72aa21ea4aa486cc815300b424d800f00ce4f0c393808f15de524c05485e90bf644ac49b816327ce4c7c16793e90eda) (ReplayFast.packedGroup 6 0xc2e00784a10226024c015868f0b421cd4a4990050942003c01581130d1e1cd4a498dd707c20c2c04985a10db612fc15a829b11da2ddc28d83c7094200ac1858735001e044c3478dd7056a024c2d0949307c21b6c14d84bf0a361c1e4768b77106e0b8436ec3bb1e31146e47a87c511d62af447687e316ee24e44bb89af259a28fc50f90cb0f02192c1b290110de61bdc37c875d0f7e1f7463e85390ff620bc31f8637032606643f080fd0e2a146c9d783368db725044db8a3514ba288c1dd8a9905c20d9447688eb219223fc41b8abd0dee1be41cb8fcb06650c2e007802b0226128434787351bae0afc049808f0616399c5a686cd8b2a122c2ea468f951a1cd4a4984f08c33003c2ea94b28c0f023ca3e808a8b43003c2ce932d24c616542418e668937120c83241138056003c2bc85a10226358c03f42e383be2df2053ca870c9615242f689cf132e256453e951722263bdc48182e505c62fd412880f90fca2f9405341138af216840078a8d0056128424d86190e6a524c2f68113089b3584802439390461c0432b8ae882271cd4a4984bf0af20a6c49c8977135e287c0898a990c06181c47687e516aa208c225839318ce28fa1c9ca9911da2d5441185ed0a92192c227844d1f6902ce05983928c3315e44a089b712fe296c51a873529264acc5118a9907760d9431881a70c96031a24dc5a1005612842bc800f151a186439a94930d1a126c25f86ab147628a41dd836507c618c2346c26104d6199e355861ba4721dca30cc5a10c2b003c12f45eb86ca18c22eed1ed0bc112860158d62889f2a6447a87c511da2ddc5aa8365038e411c301860705ca0b8c55487b30f0a432c22783cd276909ae250826a8bb31cd43d445b9925e078c03740f98c0e03e22d0c00f0af22a3401590e5233e1d0c20582bf2362076c130900514be29045438a7d145e545c2a486450bda3cea2c0ca3514460eec1b28a9905c209b4476865d223d0ee64248d6a87270ee4212827107250c2e00e865f0d52110c76c402b801e186430d802b0616511402b43e78caa4cea185c61b0c3200ac00b94f1002a216442a80350c2a458c00794ed0c02365c18582ff26fa0f9c38e90fb0153212c054933487cf003ca7682ff0b3e005c00a8045007e2a6447688eb11ea2d545f887c51046168431b844b180e54fa054c2db0b3e3dd46148371076e23b447588f511ee0f9c57a8b55107a2fc43e287cb06123f3c7cd80cf08fe242c07d83e50fee09e405444ef9eb22d649de430b8056186430d9444838f167c2a4836511de31d454c88bf11da23ac47a8ba716aa2ddc5f887c51b8a208c3c28f6b0c6e036427783cd1d3900ae01581c70616550a2b7c0391215118e88f88608717197439d430b801e015c32e861b0c32500a0e3c00f0c2a2a340e3860100562bbc03f849b08160c2c53392b518ea2844359915b13f50c2e0078615151a071c300802b15de01fc2b7849b065e0a6c2c0830b07161dcc1b8884b08c50e2e00786010c2a0a6c0158aef151a071c03f849b065e15bc2c0830b11da2ddc78b430b86161aac61486b31476282c3f589f486174b3447789af12ee23b447588f507162d545f887c508fe22ec7e7951d0615160697188ef13d115be00786010c2a00ac577807f0936102c52d86ab0d6629644fc870122b6416c4f08a0f0a7231a40cc917e89371b0c0d3849b09e350f47c18a2489370a6c08984bf09e200f423f847d09361dcc346837108c5126e47688eb11ea2d545bb8abd0f8a2e2c9dc849a89e30e2c7cd8773113e0d945bb83c6897f520c250cf831455044e4bb89af147a4b3450f8a9911da23d41c58b550f8a11fc23d88232a3a18dc0898fc926f5069e52a8a3514460eec959836515320b8486488ed11d623dc5bb8837157a2fc43e58f8d072a0e5c74181a71e9e059a24dcaf3078f4ce4412430b9ed6242a0e3c00f0c2a2a34015873f15de180432e830b14d6297c52085490bda209447e8f99038d0c2e0158d9108ea19744da873f15de1854300800f06160e2c3b983650d42084454a430b8cba26d439f8aef001e28d44fc83bb06f623fc37986eb0572305a0e3cbf1157a29ac32e8a2f0b020f8c23a89a9254207cc75f8a04805b0d94741402b8c32003c39a802b00ae550c3d582bf056a1ddc353954709663112015c6150c02003c015802d00fe071c95a88ef13c5071e0158615001e00b403f8a8d0c02071c180830b078e0f64231864b109628fa231ccfd266a27721ecccfd13d10f1e47688f507162ddc3e29483277211fc5aa8b8b007a2ddc14d85ed10461e147e485ed1e1a54743f083cd18f90c2e4a089b712fe29748f18a5b146a031c14cc77305230df44f040c7877623b44758ba716ee20dc5f88dc51a7e1be437b8c7d052220e42c082e905ce031a148c8070ed2154465c824b2581071e007802b0c2a00b403f8a8d0e6a180403390251da241541ab8a9121da51620aac5ed25b9051e3558a3a805b00b424e86150056003c546829b0c0205544cb89cf150e29ac5418a5f0c9617b42a481471436071c53e91131206241c44a8bf50f8a3a447cd86372a3a11fc6f441478bda2a0c53589cf132e256462f8903120e2fd477f87c5028e3e6a0aac00f005a00ac30a8a8d02aa299c95a8c751422071c0cac6ab14c90556007802d0c2a00ac54687350c02065414881c70532)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240c47e8895107e214c06b8f4b018e290407d840d27324de4124824b048e144479c41538e5a1ea207dc2db145e4824a058dab07c6191432981fc818f003c546800d14be17b450d8c5f120622547a58a6b0a92035c41f934f0056019c457951d10c221244e7899712b21cb483b87a9145e48241f082d91e46077413c81a10352180c79c4067801e297c2f68b5516ee22ec6548c5f0f0a1e0441280cb0896286c1da86f32a2e2904177832b03be079c9b09434801b003c0e380c7001a50f44818ba719fa278a006c1c702a6031c033800f151a044c2a083d90ba200343558cfd0d66024401589e713ae003c14881e51d8e445c961400d8ba214443b98549065e003c4a8898f25c6520c51e829919fa0dec48188fd113e22bc50088952a3a410465480cb2936474c53c87ed0d6e114417482e7001a1eec43b87fb090203ec2c243d9951a1dcc1ab83d90ba20bb484d85dd069a36241a745dd881a463c00a84fc8ba31dcc67e925887b30f643558cfd13cd150606381c700ce003c54688ed204a17742f68299801e2ddca2b82ed16aa044c015904119521e143c087330196112c1da86f30ba21ea4a4d8299064e44641a18ec70192066c096875d0a8217fa2eec5ed001e2ddca2b81130056174432c865b1e4e50ec0999438853335a488c85e10bbe04b4268894f1ba201ba148c5dd2935054e0e38067001e2a34089802b052250f4481872d174e1ea43b9840d06ae0dec897815313f50a4606381c700ce003c54685ed0e5a0a443038cef1a390a46089872d00561ea4206912f1df6490c0079457120622545d390410ee6032c1ab81531da20a2c89694fb06f627fa145c6611295054e77d92430f5210347db841f2a72442a063c1c7001e2a344a089b712fe295452e8a350516296c8f182990be217cc14883bb0ee623fc06386f902a618c214cc82512062e9c14c428b801e28d41dd802b0e5a1ea41f0885b13c1071e033832f001e044c0159077080a0bd439687330e3a41b409a840f076640241eb81b3037207044978d0f07024232033c00f151a0a2c03381c725ee28b451f8b451849071e2788a8d01fa071c346444d83ca1a220e3c1c72672113450f41c79532071c2f688ed168a25da07eca3525661b6a033c28b001e2a34089878d00ce25144dd898314aa4ad45128a6914ce2a641b2864b11da23ac47a88f718ea2ddc8088abd0f8a1f2c508878521961e0417783b5079a1bcc37b87d900b631f43fc88ab081e458c28887330cf61f8430883eb03f623bc07e83368cf7064c6458cc30c7d103e09a84090759019e145800f151a00ac033840f0cf64ce463a8a090ed6174447690048ed7003c84387078cb651a233dc00f151a0a2c033840f0a920d9482a88ed11d62d545f882ab0bda208c45f844b0196071c54086b31406185450c81e50d121c2c91e46158bda40ca0e3c36520aa23d43e285ed27f2152445f88eb17e203e44768b5510462e2c47b87cb16ee1e148658c750f020f3437b81c70fb2016c56486030fe2220c554905107d61c1c3bd86410ba1103e135840f089f1aac514440f84d6474c007836520aa23b447988eb16aa2ddc4628abd17e22e2c15586b10d5629ec4e191df0f0a113c8658781079a103a2ecc1450f65019e007802b14b6288c1b28a9911da23d45bb8bb30c2a1acc35889f9148a17642a1876b07c21fa42f48adf26d219ec0ec8067141e37344f0923d0196004a033c301079618c403347e98e66003c63a8781141e1bcc5c3875d2232196c16993608ed71ccc3d445d9822600ac00787b529da4f3c83681350cf60bec1d6938d201112863c287812a3a0f3469c440f8dee1f640fd83eb0e2e1762145c11300560a2ca7f872d0f52542c207428b801e2a341458a55256a28945348a9911da31d45bb8a1122261e7c532428b801e2a343b584a10caa1e7c548828b20a91286396802b0f520f842508a2d108e27aa250c1130e5a00ac3d48409225e3bec00787e9267228a463a86b9141227cc250808d24424d823f4c11300561ea4204912f0a2215241f083651532211c86488ed11d623dc5aa8b77157a2fc43e58b8b278217b488980f90f0a410463a8781079a1bdc3df831d0fe6036407b82e51fc91ece5bb8b550a923a4438484510f7e1f643f98c4306662b7407b80d88f3f19546ed477b91ee1f2c47687e320221b5406c829d1c991c1e1b2870705460b949fe842a8ed700ac39687a907c2003c52e8a230f6a2a6447688eb16ee2af43b58a5919421ae435b85e913f2291456f9369040644c23b5c72d001e19548d881f31e46376c5074287850e09a239fc36313d9176634a833108fa310a23fc47f0bb11c1e36290468c0f08248d842ab807a00e415589828bb3180c7cd44a18cc2080c96a449b80262782203ca5108a629f2089c00f0226015c3a1802b15fd044e01585d90816044c0078a5f0bda00ac2ec84070617290441289090f964dc451741db803a126a089c1130056003c250830b0e7e524c2788dd703b6530430385b504bd199e2da8a348c0f0c2c39f800f02261284015949309e2375ca6081db097e199c4768b7700561284007830b0e7e524c08984f11bae0ad404780930e0e34fc37993e9246e1d743038f7f185e030c5f685e08e0f00ac39f949303b6003c0a384be8d1f003c51a8a230e0e2a6228dcb77106e1b72278ca8d09e1) (q (ReplayFast.packedGroup 6 0x490c7638c4d025a253c3ae8689033608c41138350806b069c015800d00fe443c6eb81fd006a082c0078091022636d406b8b4d0b2644348c183430b3a134429186190986013409c85e10bd23b1c88b85ff0e1e057c3ae8233065a48a209cc04d23da1ec409c90130eba08cc19682612115035e8878dd7006a082c048852b01ad082e04884931ade134488641ff890e124c30c41fd8056003403f8153034f01fc01581a70e6641da0d3c07f034e509c00681a700fe07760ee87331bad0776015927b0ac2136c0b141a780fe00340d3873d09be2dfc0b68b0b025e04dc1d2808d038f24dc56241a7801a071c5a6807f0122069c5918108838f069c007807f001a00ac24385330a5612346eb85e7025e04dc1d1839f02c64cb43b781b71a76082ca8a826a834f003c006802b1b6a01fc04881130343124c3a08aad23ce058e089802b001e023456f8ec704d24d8471c8aa682a7443c90d8dd681af4ccc76c40b385de0c9a03fc00d022600ac03f80b301ae05162068d3281af02cc06b86570056044c006807f20e634cc91f818703062d342ca85e1237616742f481fe81fb170c2da89e081af003c006802b022601fc0598d3320e6035c0c385950b3a12fc0a3800d0056044c03f80b31a66061c2ca859d200a060c2f085e91ac1035e059802b0226003403f9073001e46f439b865d010e0f8491f8bcf265a1a3c92d80d681f3080c60b40d79a8a071a059c02b0226003403f80a91bae1e9c059874701ae041c5a6859501f2270424184af1e4e465c3448133297a0d5207cc00d0056044c03f80d7020e2d342ca80b3001e17542418f27026601148c4908c81af0034015811300fe02a46eb87a70e9a1d1c016800f0b42035c8868b670b264a6c0c08e670baa40142f08447098623b42f4804d16ee49d45c392dc81af003c015800d022601fc05487a71bae02cc01685a101fa1d1c06b80f909063c9c0998045200a189481240f99382035e25f86ab1452477c7c1924881670034015811300fe054c054c18703061e245a6407f802a4f42016c00d022600ac00787c927a204d4836801f1e4d0036007800d01ae00b403f87370cba02a426f81a08153003406b802b001e00b403f91bd07c21cdc32e8a4114d6044c0438a2f05c2447c1dc402d81ae0034015802d02da00d626f873d001e537455c85e71d8e04b449b90f6805b00ac089800d005a021c197800f01ae34cc1f0923f23e210348b190fb29da005417f885910aa00d49be83bb0152058c31882ed06ae13f2016c00d005a195c00780d70d862a3401584f1034e03e425f8d33247e051400780b306ae2a441b2909b2735051650f8a9911da2d541c940f9801a035c016865702261cdc38085ee805b00ac089800d005a021c699840d254900b600780d7001a1b0c0168a8d09e212fc0d3814701660d9422740b38a921dcc47688eb11ee2d545bb8837157a2fc43e58b8b078e0aac23f80f905c20f8c6d593c1028a0ccc0fd81f9155203dc40480b31e71069e0d38a3514464acc1dd85ea805b003c06b800d151a00ac8de87370cba0f842c084f10d4207cc0e3830103ba401447688eb16ee2af401683c683bb152449c8977135e4b3450f8a3b15320d9447688eb11ee22fc5aa8abd0f96176441141c79b3a2a443b988ed11d62ddc55e83310bda209450f41a98372084a0d0d48b0de226843504141941e3e9c4f04087a37a1cdc32e840d010d035e00681130056003c06b8ef30e7a137c5858ab70bce3b1c097813700de050446f40d7801a044c015800f01f6035c1ce873d09be2c2c55b85e71d8e04bc09b806f004205063318ad681f70cbc202816d102a1c7206bc00d0056035c26f939f0bce1db409b8e9681af035c204800f022600345469089002a006400b937d0812003c3da8a9911da2d54411844b06ca0f8447b87cb028a23ac55e8549117e005400b801910b200d442a86150f66319c77140d7805634cc00640c78d6627e2053c1f32361019e091839a801b044c015800f001a031c541807f00ce28bc83b82f50e664de407d81352012103a033c00f151a031c0068a5f005629ac033889f150611fc543864b00fe230445788490bda273c4cb895901ae286c05386690282240c44a8ca90896068484986810d0a1c2c17141a1801e1c1c89241418c9617b43c28781219612841e686f707d607ec38b8ac90d2a2224465847b0a7e1b0431b83610afe0cda053ca870c9615242f6899712b229f405391130e2e240c482889504a22344654888120a22c1a07dc2ef150e003c52f85ed022600ac9bc906d026a102420783b3076a0f5c12181b303821e1448287a911a21c448ec892f2a2d035e62f82d91dfe240a063c02b0226003c546800d14d6019c4248a8714be17b40a983e1018e0c0406b8a410776209448188fd112a214c45d8ca9019603ec206937919de101c0a0834122650506176840d080e3edc145912c81f729ac4cb8959145e32d41708397072a3c240a080ad04963a7a06bc0c70056054c1f0800f151a00345358a5f0bda044c03388af2a3a21842028409145e4de4288879f0e7e2a1c2a485ed139e265c4ac8a7d2a2e444c3228903120a094444a88d111021f9465481451d2241443ec82450da5031e015815307c21a2c0078a8d001a29ac52f85ed0226019c457951d10c221245438549139e265c4ac8a1b18be) (ReplayFast.packedGroup 6 0x19545c488970ef219ec21e8d8518751c76488891517ea1f1438389910b0d1c1e67189e28db729dc5318a2714ae27f452489e505c60fbca0446c19a022fd434789dd146628dc8f08dc08d1f47f4741468da8ba311233dc655205e3ac2329ca37197e28d2314c09303350f9e758872f07cd189632a8ccf27ad188e1dd87868c2328c44ed94c9143d0ea61eb83a880bf017c08f45ef8caa1a04398872f170e10f400c86a504262fac2f788f1020e062c5c045ef9c46117c2e745eb912e1d1c5c345dd870e476c19380e50089168616c85a08ba30f2c75d45819ff635ec1d641199b3a04643008b1901de174496e85e91b3639b406585dd0b022dac2f545d19206174448441198b9217bc06585710bd207fa074c5c901d215c42b9850908e2007421e8e7f021203fe0c4859281d3172407f860122962c6405e918d01d210f4035847081ff03fc41f890310861f145d9883b169e17243be83570c22032c08c8a5313de17040cc86228233032c2e4877d06ae086431293231fde2fec5588c5f126a26ac4ed86fb0be62b1c8c940ff8b921df41ab80cb0c22180c31282190af20f2ca5d8309061e0b649b182df039e25cc51089db0332170471d8afd07e60fc441887f50fc203fc59b8f810231189650689d9141206642e08bfb1222245440087c50c47047c254863c8c23032c431885f107e2d3c30186110c332fec50446118196218c41f860310ce1f1442f8b4f10c22ddc30882d926c61e544b98935135628844ed92911fde0fcc1f881990b82385c2f88b37159518460658863107e40a2301ca1d21a628c22f7cd9d0bde218c2ea883f14123b4c50f45ef9caa244441f85eb9b3a3eba2eeca270bab217c5a788631a02395476e921289df13bc88445d19a021f2c2c045a1876e2eec64145819b3a16022c2cc6f25321e4a2c0d2130aff28244ed8fa9143d15061f78a2689e317247ea8b1889df02440c487b9229513962b9918d017a007458c92d10b2d136e35b8a8a89a30f2c24e816d14c220fc44a89ef10fe03542dd8920897f015c53b44a183ce01ba246c83f14c2317416d84818492290a23fcc3905960344564444f8aaa3ffc61b413f879604fa207c65d2941101e22183e5a5ca13921ecc18907250ee63b68448832b065453343938c460034314432185c618b42ae42e38a92298a15bc1d7040208f214cc2c907ca3b52081c0e71ef6039c0348a5313de0b8c14c8beb14620d8c15b832b0642077c50380490ae217a489581570b8206644c684650cfa19fc46e80c901de047440088b10c7218fc3008e870a72164c08186b5150a45bc8b2945d0eb90ade14c80e700d22e1214cc2b714620e0c14c8a76856f29dc4f78555186e03d41b181990b3a0b8c529806900d60a641c38a07009204743fe8abd196a290c5ee856116f90a6617193830aaa30dc4f780e7065219fc15b829885c724fc23282e285330ee4542829907b20e0c1c943d98eda039c8dc83270cfa453a1dcc5cd073b11ac4c64393950a294c027830baa06402a15bc655056e1a04341846503be333c46e42b7856e19fc171d38314ed0ade073806b187648f42328a43127e42641c182aba1f228c214cca53170e402a135c2910d02024c15b826b0eb10a4634085290ec609ae25c8ec884c31df41c28a77070e2ca48fb425185de0c9c84f80e7052a01ba124d44f14ed091e53b8b2901ca376c982865f11b9091650e8ff513de34044318e3a84174a5c4e841ff9caa300c96e41fd80ae28e20eec3cb07de317c0a4906f1211076e18092dc838f003451c41a786de0fbc65781a19a0205220b5ca1f193628220b4c16b02d20cca0b6ca61299e29fa0b1c40714bd056e38289850eb5054e714806109dd021e8de840b010d05160f1892e82271bdc37c87d881f71cd43d1402b8e861e8a007c257239a156c44a89030f010036015800d001e530c02b40a9821a4fd40c6815b0bc101fe2218494806b00547938ed9002a4f54272402d90261612006c00d005601fc0168035001e05b439e84df16fe2ae4a6e812d1d8e17fca4490f6806b01fc01a811300564de40a28035001e297c2f6802d061501fe01a800f14be17b40168a41001a044c015807f221e375c1f080a9169a443426d8153104a0eec8c183430696242446f89ed1f721f2c0cc8f7308520de41638a0503ae08e2054c00d005600b40ff807f806a2a1c0078a5f001a044c01593790152375c38880fb145e3c7c0838b4d0b2a01fc541954f02c629f44e08483095e3c9c8cb8689026652f48264163801e00d452f85ed005a290441289070f8a241446883bb02ca273c4cb802b0d5a2c0c58382490996177c2f389ed1d8e04a40cc806f0c7e139c2898de881f700d40078a5f0bda00b452089ed01af5414412407f801a00ac007802d0916124473385d50b2900b6015807f20ee1ccc015811300fe03ec016407f806a044c03f80d7284e3bca06bc07f001a0774016407f806a0034089807f1de61cf426f8b7f02da2c2c0978137074a071c46f407f806a29f40068113005600b4048807f01ae2a0c3568a5103b6419400d816281af00ac089800d001e00b40488db5034101fe53e807f090e415a03fc493092235b49bc4035801a00ac03f81a7221e375c0fe803501ae2d349b68d5082731c343ae40d78056443c0488113001e121c295848d0a4a3b642ef85e72216))) (q (q (ReplayFast.packedGroup 6 0x17aca898a4281ef18045fd8bbd1c8a18843008b530b3a0e1c2f4800f121e2ddc07b89e70bda2784a1b804f1fee0c544ee83bb1fce329c37989eb06470a7c3a043158c420bbc3b7865f172a2d0a07bc9170f9624445fa8d0107de18042f4836303320c6c2139433076a0bbc8ed8e1f0ede0e4c91994868177003c2ec80bb01ee304a188caff22da1024293839281ef00343b88cfb0c4a29ba05dc0f701763a1c53b8a2714c627942a087950b56037e4888d0117ea0c6a05dc5e90bb2037c2f985f101ee02ec3be85710ada039418a845d0e822bec18843178d3e1d342634311a4324c640449235242102ee3be83570aaa0c0405d85710ada07d407282e50e824c6491a92e885cb197c3b541f585e22bea05dca77144e298c4f285ab017503de2f485d901be23a48408d9b01ca2bec4b640df8bb2003c18883170b9a16742aa80df1462281c61b89ef14a6113c4ce8199009204743fe8abd196a290c1238d1a81bf34542e4899d01be28944f989db235618149078ddb143d037e2f885f30b9a17242ce8555060250fc05dc3ef17fa18144888915122e20046808bf50f8a1f2c0008e9b0636275c4b389df03ea34bc75c87d918fa1fc43db8cb901be0b9407b8f4f01750c6e6fe8cae862f17642e485cd0bd2003c18b801f0cbe40c421e857506361dba18cce870e110c5e2f483170cba19840f5806d08e215d40728b4327da411218bceb3195606c414682951b7e40c2188c5d90b9a172400783110eea0c6419183170526252c1458cab003e3aca18cc5d9001e0c443ba8963076a172418c865f0cc246ac3ce88dd0042223437a83ef0c0a431218cc5e90bb20c443ba800f12c6140c18c876e8e8727bc4398a428e1329dc51389e50a820d8c3844503865246e41788575206210f49eb43118bb217340078779063e0c443a18503123a226c00f876b887a40c2281c50300da53346f8474399761762281cba30a0637c4857945d03351c262ce8cfb14ee298c4f289fd132201245c681991ba9176606b820b801a18b206bc20b01ae29dc4f2899d0c5a003c513804d14ae0fbc0cc85b702ee2e6c3c98987129229bc4df89fd0bb218fc45788b716ee1f2c3c0870908561bec15183388bb314e46858ede82ef24444878915122e22545bb87c50f961f0486587810c7218fc9fc842b09e6328c304860b18fa261c83089fc81af003c10588e9289e17643a080d7120649d206bcd01112a17ac38e80d728ae28ec49c8a1f148625dc4d789f513ba26740fa81768e83364432e8e41199e01120bbc1990b6e23f44848b4f0f9638445cd8ed5084e34bc16483cf06723ce42a68e9081af05dc51880d713dd05de68085790bd626741dd88250c22532462c88fd05c23adc4b3899f169e214c7e8817717363c5238ec9e114c244dca648a348bb3513c2f5800f259a4ce41e382e110c20eec5bb8d930cba1c9488f43c78bda4b9c4f0420b878e278c105944f078e27bc513862d001e0b8c1808bfd07de24444878917112a34043e591cd12ce267c49489e113ce267465485d90ab9169652c8ca114b90f1e105944f001e18b41718e8704af47340cc8639115a2d3c12b8a6d17f6289212bc199239a18e44568b4f115e2ddc458889511ce33944b989351356288c5188b8f1d221c244ad8bd68417003c1058257078e27bc4ee950113c50f1e12b91cd0bd61c7447383c71462290c2f68e2f05c240ec43043c784ae18145eb8911121e2fd45bb8a970b4a0f1a38ed2b514da28dc4ce94c8841717ac33d8e251f8e4784105836729321b6e2f694c884174784712867b0ed21b6c52a940d14b20eec1b085510c0a244448789171fce3f441058d01106e1f2c37a86fd0be607d40b383968db7478433d87690a9215342f689bb130650f496f8fd106c2240c304860b1a023a4a360c60517ae2cb47cd467b9e62003417146538de61e0a312c6bb13f917be1f083ab0bd73cbc8fe9298895f26c451d449b9d06494419b43a994de1bd453942519322298a0dcd5091475003e0dc8eb10e5a094484d83830caa007c0ef8ef10e8e12bc3bb859d0e021c4438583e5125e1bcc17892550d0a0ea400785eb01962c7424d86010bc63a1224dc7911222243c4008b77153a288c24d8a548bd748f412b85850bd6243a257cd3716da2c3a1d4c56902060cac91e8585076a43020dcc4750372195412881df0d0a0bc46368c51003e1ddc2578b0f1a6e455424a872f22d906e612881df1de21c2c379909b07060d5c32a892f05e24954628801f0f561dd43a391b103e606e41d48b4701ce366a1d4d2550752039c2b843a98caa1a142258b0f234e003c8e685ef045248f4093862d1d0e032c1d483e10f2a244448a889510022fd43e285631e36126c38345efa39a095c32991fd0bde3a0c6a089da8bdf21242f5cb771539003e2258a611e6209242f6800e84a31954312801d04a217ac5f585ef1d62407c71045ef8e8218943a385ee8bd718942f584910c4a17ac21e8c230e82195434087472362084c0f986f30f5611d438e82510e861df41ab8e450db632c412b85ed153a184436089028bd7195475885eb0cf51d0e312871d04a2173a171c2e314ad1c7622f8485184619ea128c7410f56189432a9093137a11940378681131a039c9c181030e8e16742e487750aea3a1c75885e900ba11d4128832705da1c7472a47418c4a) (ReplayFast.packedGroup 6 0x31bc3b287111a9219da191c2ed18aa27dc4ff8d6518de032c388894b0516083c350432194c228d438e89e1104a0fa41dd94c9033224241bc87cb13f210a410490ce852754ec05480b305264d345304293aa7602cc021831906421814521882516ee240c424889505250c863be80a90b9e54ec0598043063218045368a3713c653241b18379144a27ec17694a10412107c32e865f2266399a149c0430efa54ec05480b3063218042ce8605117627bc52180cb196a28c417692171e1e0c9c14991170bc10c6605980a92a761df4021800f05de513c74385cb183a0ea43c08903117a225452b8a4914de27945398d6508a619140658677038a0ca2059c00f01521df42ce8043016627840cc8639115e2ddc41285a5183a28d2059c0430efa54ec054859d016627bc0cc8639115e095e5bb8825090102ce021877d0b3a02cc5aa8895115e240c3c08933001e02a4a278c1d075107ae6c8872521e21ba2059c0430efa02a4059859d03d6095c177944f0642032c19383b51a3e1c1a12bcfd1146d07ae00780430efa02a42ce85cb04ae158c0f580cb121e2ddc3c283b5064e0bbc17882f324ea46146c8425784ae513c524845314dd095e12b845313be3db4a21425793ce3db492441eb8ac6032c3ca83e103d639541768b811b9234144c4834522ad07ae1f082ef289e0c9c194854107aa372419181ea817736443928c3d27be2c42059c00f008654ec3be859d015202cc2bc80bb1c4a095c4ed40bb801e010ca9d877d0b3a02a42bc85cf05da02ec31c819913de27847e889dd06460c648b38209083e493420191331c510c8e330820f1a464ca218cc2ed0a06252c5c080cb07c211a205dc2ed0af21df405485cf001e1674a9d8043116222bc44a8b77104a02ec53f8a611486328445d8a890196197439289b91aa6485ca509276817722b45a788af16ee0bb43c28bd7076a0f841928dc91a0a2e040d88502816715e419788e7016627bca4f8a6081670cbc05d80df209e2ff444a89e1121e208c2a4866d19cd02a618c8b93009e02a47fb95590efa1724a9d804301661804743912b064629b45128f6306c653243128a36864718043028a3113de18842ec40b386321df42e4859d2a76010c19185dd146227bc0cc8639116222bc4008d0116ee004c65a87850196290c1da80b28bbb010ca9d877d0b3a172418c83231726013c0548ff72ab2003c2ee86390e12243c5bb8785076a20940cc89dd13ce0bbc6508327293a039462b88a48e1339545eb854122560fbc18a45dd8086003c45788ad16ee2d3c72a932317ae0bbc650878526120ed46c88c570bb90c8e5368a250e0e2f245fd431981522e4c027877d0b921de42ce953b0086003c17691672942082420f83e10cba197c11f80ef00621d3c353847522e61e247438a7719f21c1c53488af16ee1c22054c771001e010c3be953b1726172405483191d0e167470483230c7216360cc89e486470bb445888ad10022d3c3ca83e11a0a2e0410780ef1296032c2c640bb9162244431c8bfd0332276a054c77d0b9254ec021800f015202ec38887250646197c3b782d705de0bb42f586990f2654ac48747099942299234cc5eb146229b44f78a43133a516a191c9630b920c8c330879d11ba008444686051a550c8e4b183228177258c05d8237064707d49eb40bb8b92007c32f8ad90d4210f4247938301760e4c3b782ef249d02ee4b185c9011e084c17680bb0ace5192054c00f12c61df42e48b930152541c11b92e5216d08de3309533046e023489740a9801e2e4c43d93830996258c3be85c92a761c4439787310e4a1a6438484110646032c2ba85db0bf2175c0548ccc8e132e4c43d84cb12c60bbca3285670e110c8e2e4859d064628c43a18a6c8e130bbc18a824715f6376c1f786410cbe1e7495786f511191a663888b9310f6132c2e482ed28ca1c245ab86991bb51c2670483238b9203de92f890f122e1f8c3e592d9160e279c4ff8f6f147502ee96491f31701010e05d8383001e03dc1918963008654cc6b4458d93ca27f41bc8cca808702ec1c1800f01ee0c8c4b18beb0b920bb4085913506a21cbc1078043091e2b62191c0bb070603dc5c9804f17d61724a9d82ed0bd2003c8b394a1083e03acaac8ff707c2061c32e915901861054134923307623a1c1da8a7306461e5453b4323921e2ddc6538a6e81ef02ec1c1862d289e54ec1768beb0bd2003c78780f70e120c8c2c686171b420d42384c5e901760e0c176862d289e3c3c2f04503929602f48ab432385da0e0c7228db91a0a2e0410794d1003a312a07bc41f0bc217942c6852d07b102ee00780bb16a603dc2e4862d289e4b341919457078f36442488740864724243e583c681ef02ec5de85e9001e03dc5128a310c0a4ce4a1b8a27062a287c7f386f3064639ba18ac2ef0ede46ac678887b216903de05d8bbd01ee0c54281944f0c59140e5a9859d070e50dc551804f1fee1c2428185e913ca4dfc56f88a48e1317a45318625a6fe2b7c01045038bd2140c310c24714ee4c2c2ba431581ee02ec5de85eb16a616745de831514da27bc2ecd0f914850c5618a89e313ba2ff4170890f0a36279218ac315146e140e30280df81be2ff218ac36305c20c54a1988610a36298a18acbfd1a0632d207bce5b01762ef41c380f714da27bc2f6836314c250dc0278ff7062a)) (q (ReplayFast.packedGroup 6 0x547148061258a2fec3ca909711c20f841aa40ed8c02181413340458f263b047a940358032005c00a80ed113200d4a9f8017003200540228e29163e172c02b85991826189a17fc5dd22e900d600a8017003200d444c80eda2c63d042ee917501da037c84441a785b2069a06fc60501bd0a4e1698df0806b005c00c8015093a03b4844804500c200d43d5917526fa21ac02b8b290d4e0a4c436947b27e100d617f8d9f002e006400a88e301da42240228061001a015c59491750d4e3644436948d112e1c441708f59006a0edc3008f4116ea1e6217fc019002e005417f888d0d764ef217fc0170032005402283e705fd03b62ee8f410332005400b801909fa22648b18e2900c22c847ac836f22ea03b41c2832f000a21b484b835507c22f5c760917689fb005c00c8015008a0bfc9c8918081db006400b801509fa0bd4076462187de0d6416c813e8bbb00346cf42ff80ae367a01fc59d002e006400a8045007e177417f862326f21aac35886208c47167400b8019002a011401f8e290c4654fc3128473164e458c2d58f408c4b188ca9f859d002e006400a8045007e13142ee8e2908d6304c02b88e30c4e167c2cc91628c4717047a045dd8b3a005c00c8015008a00fc71480610d4e188c8b185dd11be1ddc3a684c70b4e54fa2eec01500c2005c7148019008a16742ee862392a61a92310d46b2a7e131423585b511c5177600b8019002a25f20a9c019002e00543b98a9906f60dc40a988e08bb3153c328883884cf099c8b145a5870e02a22c7c5930b2e185c309885d1c52151c23745078ae614246cd45038bda2982234c2ed22350c46aa3831122d9114e346945d0e62141a1a2c59103124cea1a0d449267606242cb433b81520e0c06b40ff85da0bc42a3918501fd0ce61768bcd22f252820e1c341067620dc41e83e119020edc16d81c5072a0c2412180cb249619840e1432395361244104865525aa181c87793d705ee34c4734858e864328dc24d8d0112222f5a18cc4650aea01743434317937e00344e942478c0a08de518816d801a289a010c02101520e1c1c1800f02da1804a6182370af23a1c18b82ef048e376c57d865d0cbe23746fa936100da48f218bca3114860b8434c431185aa01b40cd423782da180401080a9070e0e0c00780d7140e29b46758c3e82db008405490950086003c0b68311046e29fc5368199062e22bc5bb88251942290c60e8a88862f18e431d85c10a72342c529423782da0c44021800f001a1eac11b8a6314de2f546508a72846f304c2ce8f6c82db00840b682368623008411bc9ef001a27920b6c5ab0af2008405483870706010c00781990c7222bc5bb882502da28c450f87ab0e5a4c6c18887a482db22bc5bb88b117ea16ac73884750f02364405dce51016700341d4402181520e1c1c18043001e1e3406b8237004202cc05d8a6513ce28a406fc5ab01bd00861c3838306ae18043028ceb14c6278ca648a3705de376c57d865d0cbe008418c83d527fd02ee0548383008602cc05d89db144a06642d58639115e22b45bb8b4f194205b205dc78d01520e0c059838701ae08dc1ab804319b21e1465083b502da244448a88011a021f14190865d0e4a1a840f980bb0bd6126a05dc5cd0eee02a484a838707060d5c007831701750c86a4e8a69133227aa18bc2ef0036039418c85730ae21a8c284831580d217f205dc2ef0f3a1a8418b8485297a0cac06580e701760c520b6c7950f22395498e83e10e220bbc32e8acd18ae333c4ab40b381520e1c1c1878d01ae08dc2e68777212a0d5c6858ceb09162cec84285430e9a1a9c0c4922f0106189c977816d11fa02cc5a78e48846f003c02180a907060e1c3c680d7052608dc1ab8c1d13ca289c3c68a4913fa0ea42e0819900921e0482789030c023a1c40093ad16310c5653489eb0b56515211bc2ef1bb62bec32f8315046e243c5bb8785076a0c643ce8ca111190c666fa8d14862b376c32f82ef15f6238418a80e51bea4dba11bcddb05de2bec1f7865f0f2a1e4c300871124fa08dc0728df526de33c2149c0a9070e0e0c3c680d706ae010c2f5816d11fa241c48480b3169e1f143e589dd146626bc4bb8939143e27d42e081991daa34bc31f8b370f260a8c29e833882db010c007878124ea1bcc6c8865d0e4a1d0422186e881671e342f588fd12122ddc5a787cb17ae539405989e31ec63cd44ed40b38f1a17ac7b940a9aa7602cc18c80a91d0e29dc4f28323147102a600780430efa54ec05483190526172c0278321078e0d147288a8914fe27bc529816d1486188c3228903121222f444a87cb0cee359471781c50196485c5184345801e02a4021831905260f1c93a88fd169e240c44a953b0efa02cc2e5804f0642114c4ee8a33147606646b280cb08d216143c982ed07c22e046e48d05068a140a234c7110f1e11a41da83270eda0bc417991ac88d31e1448487cb0852109c163836306f2287c62a89f488a70c6400780430efa54ec05480b30c12182c14985cb009e0c842ce882507d20eec48188fd120e22545a788530f8a4fe4191896713ce277c229855b0ac631bc3b4854d072e3bb41ca4323801e02a4021882512121f2c48387c511fa2d3c4818895117a0eec1f4953b06321df42e5804f064216740cc8f6f1c5e18fc2148539058e0c8c06b8a291442090422981c50ab6) (ReplayFast.packedGroup 6 0x341477c8b20911b34f469a8d99002922265088a130c0a003450e485b803e196ca4a481183160e4a135c26b051a066a3fac2f105e60222070c0e10111136e6298ba2896f46841c943b78a6a0e4a0dfd19d08de06fc17ec2fd0111030e8fe85a5143a0edc2bc8244817b1ec410484db1e56223450e823906ae0e1454589ef0fea0d544089159020a29b42d880bd14860edc44440bd8412136c79587f506aa1ec4446823906ae0e144f7881122b204048b786a708ea2a2c0828a6d0b62030c05e866101de51c47fd82d121d607bc11d84b7096215cc33d905890233cac1aa86a50d421ea40c0818910b500b6016881091132224545485b8f1229da0e1c35703851fd61f084db1e56223411c8385151627bc50e87b104121fd489988990f5200548d7840114da290c1db885a9133060c0c58f2714ed1fd626d8f2b111a08e41c287f4847308246e4841f030e348c8b791590cc21a9c082823922aa013c8fc81ef047908e610486a72266005416880eb047212d480c875c911b136c79582090f620e045e691670152348c5459159020a02f453689ef064e0ed42d8837d1113394447f44db8412197c352848514a629fc26d82090cbe1a843528485214e0e143a7804f18a9221e00f86611d65220e1b79149070a294c02783cb0332220c53f92050f62315454482c7194e22167eb842c9107429c2aa83850efa30dc2e4859d2292013c075836f1106090411e875505a6080434486830aca11b4232865700de022453b812d2385220e0cc83cb2292294c0f181d9110617cc2f8888491071e144818907107e1f1431c8e872256220a442c1990796274c4cd895d0bd229dc4418843107a20fc3e288611206272471d842d07c20a844428a431e06326c3f08ca318f9221617a8c97279e2f748d092329107071458d830f1486032c6b3867d0ae921de2e694d881bb047408f80ab01b921ce96a86a51d6648347f8417f8e521cac00a417d82fe05f41aa44fd812213f225ec2ef07610ee611d804f096e12f41dc486da01e1e4a3ccc90311fa34045a787991fe921ae3ba859490b31e8c3d28da70316005242ac40120f1213e24994492295105604880930829212e1d883ab0306105a423d44f14ad200e2fd805681c7038c04447f799d22b7c04447e985da0e0c031808f030e0854682450ba1360bb490b850b00c602f49568c9526aa1e2e23286848a17195461d86830a1642623abc265281d057e32b94270e023f046a986e90dd600548e48d2715be057c85946f188d644fa366c48509831174260461b8b2e0d142c940ff8c3627b42ce822b234a294407f8fd28c3708ac2ce91a501fe2a4a239c6830d02079c236806e81ff19546768ccf01fd08ae54686cd0b3a165c2c981890456456427d40fd81fa4a12115c01d0d9a2a3430d859d0b26165c0c480bd0de21ea427d84730d4e0134117822b23711bc632a84fba8924cea07fc0ff09f51b36546848b0c374cb44f68a5f0b76294227dc2f1230a165a231c9950c350f26366859a811b062c6ca408b8caa446a044c089011a022c00a41eb8cba2a2c39287b103d61bcc3808a7f0792290c27d84631e8623b227dc7f714610f260f5870114fe24dc38186f30f6228c4392865d151608641b2846311da2ddc53b812f09f60f2437882630f160f2c50e93c50fd2105a1e4c6f30e0219743928a7f15160d9423188ed16ee29dc4758abd126e04f44e9895d0dbe471c50e82d907923fbc70185f121ad13ee0f589370de61c0432e872514fe1ec45188a8b06ca118c4768b7714ee04bc47b87cb107a1c0c3ab88030dbe13ec27091c7040e467450e94ad076a0b646f1480394ee04bc3c583cb143a211c9e2475783d624dc37987010cba1c9453f87b114622a2c1b2846311da2ddc53b812f0e061eb4168875709f61e2c1e58a1d278a40043f4c18b0bcd1e2ea36878a89f71974392870114fe118c47b87cb11da2ddc49b86f30dbe29dc26f84e1025e471c00a8a1d07960f2421285e907c217845668b910c2e2d0a231ca8b0ee61adc3f4882c83d71eb43d88a310e4a197454587590eb60b1c1b2846303d613ec37444639462290c2f582e108c639e20f5c7250f5a1d6c169806f0f6228c4545836505a20b1c3ac865d0dd2148c8558015179e049c4168a9911ee1f2c42381eb075a0ed4401842c83d7197439286e90dd60bf469381ea908f0f842158803833227ba3fdd05d0c7d1fde1b589ee8feb29fc3da8a8a8fd32f3c52947b9825217920f5c65d03d51ed635b8a528f67239411d47b184121e7a3d4c7310e5e00522bdca09141636742bd87ec8f3f19747ec479da44a28f23c7c65d16211e1e0068a748ef7187430f848b20fe00523b5ca3705c228922bdcb4f157a391c2bd8eb68e872da475b4741803a46320a5c50902c217f2011c1c90012008c183814b1ee11c76205840d1f6e0052384c6070646082454d8b01030e0d4424891968d33187c30e80148d1b44aca18466d807200ec8528972855f1e4415787948ca3015c5134625946242a42f590a30b09188e2d887728bbb280c1c28a2c877b0ef44fe45998a1615b227ec093082d0bfe1c1832684cf15b42b8850b18f5054e0cc85c10c7d03b637c83d10f0501862fa803f8dee1e0200ac01505fd00661b88148802f1c443c94015806a4de401f81530032005c00a80ed11d62d3c3c68019002e)))) (q (q (ReplayFast.packedGroup 6 0x1f2c4b18e3b085a073c166c3ed1b960b32252c68b295e0d5c3898993139625542ee89eb293a4c2431080df22ee032c53488611b362ddc2f4934489471ab4939407d801a0a44a5586f50e2610e403e8a670b922ec43be90df06ae0e145588a2b25fe2ddc9ec407d85220034a55871b0e321c4c21c850f24e6169c14886050dea3f9c51e857923a610e44f480df033228ac591838505ea128c03e8a1727de2264895820116fa022427384d525920d3c1f090c519f20f341e780f313a9128e37a84a5094618f445888af117a2ddc33b8ca7156207141da8325142d143e8a48a2b089f037c4f4407d9fce28f41e58ab1218a240c1f092ff17ea0e1417a807c85231694060416b8eda35e44a940c18872030c2e6804f0b9200340b5888704e20da41488775089e08ec16380c113de287425883cb03322212060c04f04760b4444382d304d244ac00683690af61bcc0608e370a1e1db44258d9d0ba221ec9ce85750c02032c72a81ff1222245c3bf883f0f960c2445a45d18cbe177c71691730afb1ea435340c1a25603022bdc04f04760b4c895857b018301bc06086a11d661a943d484431c5903064a990af018115ee027823b05a644ac168857b0a0244747c991008af738dc163800d0a1e1db432f884b0bde15ec38886a722aa1d622bdc3690c4a21b49288bc31415143e3508eb30ea21184287444f846240640f7806d1be109c61c2897082d7030c21c81f3041217342e4859d001a0da40b58271089e08bc50e444f801a17242ce85cd06d205ac13885c9001a113c4248d0116ee24441e584b10f062fec1f7935b0dea475a227c2d9214a24ec227427186d228c4737893512e626ac51689db141228a45108a250266191438d871903322ac41e58903120e2424862883f17ea1f143e583f3224e3ae47678639085a20743f285f318fa1edc0e7827105ba1f7a1b4d31713b60dbc5044291847e08f444382d303dd05ae00685c902d639bc504813306d22ac20b5c5c9001a05ac12382910962113c7b3429185b23292123c3ef143905ae0b58b2b05b208be4ec80df142105ae50e83cb048904ce1238a24818710e4099816b0e621cbc061416b82661c4421c877d070a0d5c5a9872f0f5205ac2e8822f0d4a1d04759422f801a07cc1178601030a0da414885e90f4112c650e8e5115610da647e8b4f0f2227bc5368a310b5615f2148c7810f0a4d147288d2b240108be101822f06d2179c90c918c845f04d4466416b82661ddc3be874d02d608bc34e84c682d710e409987770e9a1b34452874f0f522d4c352816b0ede0da4044918d09622b0a0b5c43902661ddc006877d0e9a1b343d483850e222d4c300818b030a1e842f4816b260a34a20b5c5eb0f324b72099c4390efa0e141ab8b530af604cc3d980c313121a8434f81f3040608b42428089001a22ac256875d0de6404c3198e19154e17ac1488d3f02d60c8452142918bd6240c4848d010f960a447fa48ab811243742b947c9882206323d9c4890d4e08bc162c543098d030e4a9801512da030a099c57b08721df41c2835716a60034049820720fe46bc350876d12a6391416887c9082204cc16284b10f6515ee21c85d10af6024c58645d18efa0e145a9800d01d115ee21c877d070a0d5c5a9800d0af61db432f89530186105c099887b08e217e485a94d2826715b42b985e901963e4c2c092dd1b3a240c47e8909107e34045a787cb0c0630349468e4f0dea1742061c9530cc21db4006877d070a2d4c09983690c02062c455947125d215b42f481ff1486030c536457b86ae1a8434f8203045a15ec04884950e8348343a0457b801a00548e2944925ca123c0448dbf279e1bcc48e8d9d242215cc2f480cb25ba174447e8a1d0e6a15ec50848cd81220da44a98d8f119926264528bce8873015c21c899113122abc8d786170f5126260068b2900ae255c21c89850bd6013c4cc82c713120d5ca2b89090f963d4c7274999809e26440068b2912ae015c21c8985047e08ec1ab81c521b2515a4c8c00d1652015c4ab8439130a17ac6ce899093130034594805712ae10e44c285eb1b3a262411e899183e64adca2b8903121234043e5857f1e42393a4c4c2d3001a2ca402b8957087226142f581ef044e19843508711256e2d84a2b4985870a3424a7c804f12e33f8c62a828d03dd10e64ab8971001a2ca421c497d8d4208b43b04439a9d2515c48188fd169e4a3432286f512fa10e44c280b7142126165a788951d7a18149fb497d93c227744ec8b3113c525c60068b29256d25b630b8369803a02441b4496395620f2c9458c7e92af169402b42f38eda0bc417949538cbe198404444fb887a13ea015c7a717a600ac4a5c409002924fe1d8846f04d1077616c836d03b924ce4f7907b17be31aa495c92b29ea2762495c36f06f227c2493c61d15ed223e00f801d1a12172c24183850b26165c0c4888e9243540c1c384689237196c8d9490b8196526a473c05714ad0bce17682f3230a40c2472c5c113b9238e3ff811c91c31ad453848df88fe2aa246ec6af14e1236639a8645000a28fa465c3e9147122ee5eb89fa916b470450540c981920222455cf9d2a651cd67a38a14893700541c9873515fd040652182db1439010608080408523126c2bf426b852209ac34148a58b96122c55785350c35226e50186f513fd1a1e23286869133) (q (ReplayFast.packedGroup 6 0x1bd452c48df949e1bd452548d98aaa015c1d4481191360de42ab47099b0628522abc9eb0dea279a0c0c5430eb100764818ba70ee629d200dc01d0302006a00ed2cf03020072207c70d17cd0ce6691834c83fb0fbc00c41db867226120e3c3850e1105e60e285d082a7528420782f705da013c13840f78a5a2042060c9dd018228d407b81fd0042544450540c181ee24e44d7897711b2282c4ee836f038e27d496d819903b6240c483890910021f143e58ad31c760b24060859d0b9a18fc31c8a330a7a11fc0bc40c1838e27d44ee88d914160dbc0fe92db01ee076c48487cb15a60b2471d89070f8a240c4008199009a030449c89af12ee304c52183f30a0228cc3a08153166e14f446f45018eee11ac2ab87530991071e4ee88d9141603dc96d819903b6241c48487c50f9638ec0e3859d0b9218e451b860512a9071e5f78c130bd5030646c92db0a02282c4ee80f703fa076c48487cb1c7603048a481c69373180467540c1818228ea280ca3b11b214041c48b932a11140628089091371140651c800d11b23b6c51d89dd14160dbc0fe884525b60c3c06595090b9a15cc225845d0a02291632e87509373236450580f703b526660658f7a838f071c2f548d9804207f23aac3830151042e0c3810a89f7390404440f78eaa28d40fe80431472003407b88d90b9213ea46cc0f7143e28e40068a430eaa28d40fe8043141617a449c89af12ee15c4065862089f728dc50f8a43141624e44d78977034e277207bca3903fa010c3aa8a350bd203dc2e48d9b211e39b470e82110f3e4ba207bc755146a07f451c800d1486010c2f484fb01ed140651f92db148628ec46c84af1db61bd455244fb94721d5451a81fd0086282c2f486410caa197451d8291147e1bd476d8ab11332240c2e688bd0ada112c33b40f78ede26e40728a4500d213ec28084cb087e110c3408ab50d3e1c4407b4a45a5c210fc346c2750ae914063b780e529f213ec21f84430a022ad4766870e89f738b434684fb0bbd26e63a88ce909c2512471683928eab1554966440f8276103a190c105020e32da0fec1fd0eaa27d451e8321202d244e08284f086430c843aa89b90b9a2ccc23589dd009a132426281990a7214948a18c670ea6290c9d38be70cb61f3479292bf0bd218045e543218eaa27d451e83212286405a190c75513ea287c5228a0b06c217ac52189b9147a07dc54985cd172611ac84a8c67098a0c8451f847512262eb2549c7552445291651e875513ea287c0fb8a43143e24e44d789770bd606823aac755152628dc2e48c1314892a4e3aa8a93070e282c50f89dd127226bc4bb81a712a92a4e3aa8a1f0ef22dcc51b87ab1526290a3aac9b9147a2fbc1c29149214e1724519804f146e11ec0e38a430c0a2adc3b680e508ca1a043808a3f1bd6244446187551bba2eb255bc5c9146e290c3028a3d146611ec2ce89b912be2f7451f495f9bd624445fa88c30b0e257c5d64aaf88d2526c84d8aa78cb2022254bc36f156245dc65183f1159526e60e389b8952b1eac85349c189e215ca4dcc9b91382290c50f8a371527037c4ee49b9947a07f451d89b90b9a538252ac6051206244470b902b12da0abc56541198b9204624e0c1fd147628f44e08a45277d244e46388c510a2244c19b8edd1ca929162e48a4302332d4c1b48118938307f42e489b997de4bc24d8c0e517b9030651989030d6e290468086691472282c00680c114861ec43cf8a1f1b3a07cc1ac893a9333195451d865d147e1bd40dc89b114162ac44818ba7133229041488a38936328cc32a8a3b0b4a1adc52041b98caa06e24cccf5b13b92646072876e92e3082409d83548e2b032c06445f5a0aa23b45bb85f50e2a13dc3c04061a196018463e895b103a1e4a4b6c3f31b85025630580950c71258e3058c5a92ab071c52149538cbe1984956491b8b8e43ca092c041024a032202fc05f0ab9147e77e851e8bab0cbc2ea41a186b20682472c30112c5233616c8ba8854f15e415346c18b3e1b0245ac60519f122ae06f8a768b430d642d0468f865e1a3a172c01f05c9035e2d280d6914b1fd4a684899803e246a009c5ab0025221e5cf8a8c910b04c4694478f8e4a1e3a19dc5a5067521566a582fc8e6f0bd442a42f98e6e33fa09dd18b01cb0bdc09d408981ca0222095c12b011104960928088826304c40444105820a022209bc137011103160628088817f02fc044413b85f2022200ec01d0275043600e810c8037006c09d410980360422085c01b021521b650086bd1499213e35989fc8fbf091c50447b38d324f2401a47a187122e4a2bbc5e90aed0a9e15392b90b06319407a89de8f3334fc96647519dca3e9404440a78e22029a3a6cf5b13d11d064728a32825b04b4044473989c21194346471785fa2f722d1c5490b462e3a040c56b010244aa38ac5a30a92303c82a42fd85f60bf2050c0150e720282319c7690b6a1572312c76d06a206f403141a183423c8a2eec36105b207342bd45d196de0c1a2bdc1490796233a114c229109e49a4248861a8a1f317c31085e91ec912960c5940288cf44ac2b685712386119c63d430b801a294c542804f186200341858a8489471a2c00694ab00ae12942e684a2894b00343458057043252ac3be8357070e0e14a5784a5062e2a244cd8e51096227bc51887170e2a24240cc82d90796) (ReplayFast.packedGroup 6 0x1be44c589c3011a23ac5a78f9111da2ddc9d98dea811b023456b44c189061302059c041093a02cc3a295168a7f1424857452787e630ca059c0b3075112be73790bf1f761e1219fd0bb0f0908e63d5931b124e1eca059c0b3130a12740208057067e08e4247c5c917d6139219fc0b3130a127411c804100ae17243be84f1001a2fbc5f5833f0686001c0608d67088242bc0828e3703820eaa11cc04100ae00340598985093a123c074cbb101d102ce0598e6f0752003472880df0aad02ce1d484af01661c241c182ed0472020c23d800d1ca2257caa644af8c0a02ea059c0830d5a29ec2478385047211ec55f80b30a7e030472882f512bd123e24e8041186910363d585b0847316bc2ab4083958e01061d480832a2e08e40598e51008239bc2ab80df130a17243be8291081700841c442ad826e0322142c1370f1108e60418abb2a2d00ae3d5802b0a4e2162041c0411cde0d940dc808d153223ac5a78abd010602cc72890bf17fa38445fd90c90f262e6c4c2860114ba0a6c1568015218e124c6ba40838aae0104737808d047226140b28a9911ee1f2c47a87c511d62d3c1b281b91c5e066404182851ca242fc5dc90c908561e4c1518a5c850b1cb45734239953223ac5a78bfd0175060e70b8708811b170c2ab4083947e1bd451d40418082023444d8083030506e637d86f714f50646298852b0bbd020e04680b30eaa2adc0c88285008212740418985011a06e432f8d668373125466b869f0d4e103410880c10c1a00520c8c08d01062614142819119ae1a7c56c876d081a03041d480930eaa1c240598e510106261409b8fbd28e217a41f08c5f18062f5a0c8c755011a02cc24785310a56001c06083a90bce4c1409b408d8166020c4c28285008212743798bdb0b5a1db432f8dbf092a06443aa83850471020e0468083092203940dc8e1b06420d520dcc08309220394046810706aa1a6c0dc87550e122afc6b380c08373545c041849101ca02340838355041212ba0c1c6bd2a2d02360418493011a00540c1818b0c450236041849101ca0a14379821108160ad404683210eb60d4443587ac811b020c2058e51080208441f0849101ca18042c8835106ae010404695170eaa030455f8708811b16fc5a84083850a1a9c3798285037217142cb859b011a084404191a90a4e1d643d687550b92155c38480b712a9171666b81050696197c35441b9850a16b466b8041093a1bcc2e295170eaa1c247cf869f0d4e2afc07281051d4606e4108859720421dd43ad45c5850a12bc2d6c2090d4d12be55a8040850b16b414289850922039425745ad8f520a144c281070b5912be3968e51095e545c3d48285130a041c38880410d3a0d441aa835707c21e4c4888ba70ee617142ab45ad96ce0ea2142c285095f1d5438487310f522afc06082f508060ea409a930528e10a163968e510af21c4402095170b5a1adc5694191aa2e2a4c39780931ca201042d6877311d62d3c4b6819117b64b5434f889b041e123c25780e50509064602095170b5a2a4c3b988f70f960b1c049876d0cc2197c0c8889b050a12ba0c8c65f0cc21db439782090d4e14c40c892cf0c471e241d4419184122f341aa870907c23d4a020c6f311be064439781810082188a142c19b051e0a141d881370751188e05d81c38f1a1eb2020c19111be150c24480410eaa1c242ab804d016e131c2e689548323237c0e189850322121456c87110e5a394431187550c0a19d4487891516ee1f142ab88a90b5606644aa863d0b9a14e436646238c46155a408c5a91695188e2428ad90e5a3944a8b81c3130a1c4402088110c4623ac5a786748c1b100c44244af91da2ddc93a84f90efe23dc3e588eb169e12bc72983e90c1a432421282c914b912de3d480830d4d064646f81c3130a0104408889b0aae16ac25b95170c4623ac47a8ba7169e1f141d4800d1ca2181435c8190896f070c3aa8709157e03041d49305026e12dc79345b18c0a39420e1c48b19aa070c0838aa48387122c2ab8b3b0b36165c4aa86010b96545c2f688ee80831bcc104813b15be01044c28107091602341aa404180821cb472887110de62b7c0b28add070a545c1c087090aae0d5c2d8862318ea23ac47a84f9169e2ecc3c9879107c20fc4306897114ba03bc64e40418de62b7c56e83810e120f2c1c295170aae0d5c09d820917b646bc330865f130a0104311835511da100c5bb81c3095d2b7e56e8385041244cc00a87a905a21d6c8d787ad0726450256ec209226604ec6e4841f030e00543d482b501d641fc25a875c95a72b4c56bca930ee52b4e4758b4f23ae1e42567c6170c2600523a2d51522b914a63ad85290e892afe1d48abf060200340034ac794f21bd45404abf872202cc7288abf130a0ea421c8ac38b922fbc08c4abf8c0a0ea414883910aae539c969440d8de6195455f8e6f0eaa001c3d5913b0e5a530c5bd8759081a149ca224abf8af2195419785570caa261487c8e6e95770ea455cc00d00ae0ceca278439156f001c060453f8c0a29bc0068e50832329ec37b86f9138625346e2805b18fa222c0c8853f0a3202ea0c8c9c3131629ec31e819107520034728881d0ce92ad635e889a954b1ea47cf810486431244249832095270df42ab4a5d946e29ec37e8352946f1be437a831c8c1f183c866498594d21bd4532495594ba))) (q (q (ReplayFast.packedGroup 6 0x240c45e883f104319dc187844b019615ca255c2571b22121432e83e7243a0ffe17e876e8493092490e43e78042400a150c2ed26961fd212bc257143a294c5038e09001e2f1a12bca0714a627bc024825714da169c1b982a114c219ec06a81990a06017a150ca07187e27bc529825714da12ac1f386f3140e0dcc18080490b4e274c4cd819907962ac44818907121220043e287cb139245dc48082a1000e0ffa255c8a91512281c4f7837314a6012412b8a6d0b4e274c4ae899b1042209c3e38b7717661f14432819907962ac44028e17139245dc48086f70df203cc1508aca87cf22a45448a0713de0dcc1808a530092095c53689d312ba266c422890910fa1ad454286551d5a21cc778844b08ca07cc0d881c5095607a4112826f051a36fc1f38e1702ca2ac41648d38908b211450389ef06e64c0c7568ef1038a2c6ca8f80c09153382432b8301140e294c380841b11f61ad43068a8490b711d423d8d9115090ffe1e588051c7603cc07a83fe864303041e0906684af0c844f78a07115230fc2818a0706f206645308a530092170412b87ff100a047c07780d5143a1d541c182ed10b6018a454c32114c228c46bf886b867612fa190ca0714a627bc02485c10b9221ac190859701de041c40287ff16ee2f1c1f387551b2212c2190ca0714a60c845e3489b98822872402c19906f20472190c86b100a10f407285c9140e124c1908c3f0b2a195425283550422387453b4805913617242b980cb211e17a44358a0714a627bc02485c10eaa24ac50e8199023e201462f489b891e21ae529886b178e281a435ce090b921fee3be800f071106e62e4914b0b2e06240dc433d867a1dba3d9c71115b1138e37586ef0a5e138a3afc3ab0806100400a47458e8a17a4792474593322b42246c48d13dd1cce6bf8a608e3b1c741c2813b1b911cc62e691a48e1319545c346f581120c9a145c76d0cc2197c044828a8b1f11d42c7453f8b92366c29f85728d9b197c33080888d530fcc0c791768c570bd462b862a8d3b12bc4d683e116e21fda34dc98f138e254451592ff0bb918ae6b38fa50fee04dc39b85e51f7a005491d8d728087172431680570086172c10e862d289e030402b85030bd2076c99c83f512ae188c148865511323084764862b0e222acc48b87cb0bda0502315c623052219544da8c21002a2b3c8d88f9f168e482c11385e30eba1c2c1f246238cba0e2c3928c21159e4a5400a460d8e4a1baa0edc1c703b5171607080c88b5f16bc23785e10bca14b400a45af826a2b822abc3d11e923fe2022c36d05920fc438d80448a673e4c2c0431986520c6419644c781b600249d544c188f616bc73844afa78a26b426c87030bf2179414f8136881b3b34342868103621d1c350435b85fa33b217fc2ed05fd0c663b683190fe90b3e32d8aa68377122c32a86a5206206ec57c421d800e513c06041b9a21252d4238857283070b641f78fbb15610546161926081870d6c4ec8367141102ee4f280d514ad02ce399894b0f4d020e5148083016627cc35d8b93144102ce0418b93017628a2041ca29010602cc05dca210d5a28ac1488a26816728a404191430b9a28c4020838714122ac447e8b4f145a02cca638deb144a18047528a26816728ac0618a2681070e244f986af004228aa020c5570166237c04695170176010472891430305010605d808d2a2e02cc46f808302a239bc85f8363037225542d58985043a1c24a1b889b03ee010472189111a02230c19b8bad01de2ce2020c04104ab346453d421d817616ac4c281511cde0d8c85f859d00820f2c16c8111095e18ac93341b98b6e02ea0a8c0bb02a2060e2db895482a302cc46f808d2a2e02ec2ce8beb0e120dbc041878d0082474c37991491136001c0cc85ab018226141d482f517d6119c0a88e1d080209541d994f71e89054603483cb17d6452c58c90e1257e39b423a810719c217a400a857318be0b3c256890312121d7446187cb0e2210b410e8694817702cc46f808d2a2e06e405d8955228617347288199081a131c26081830c02182c3048b1921c20ea42998beb020e1c247368015079617a414d8f2718be2974090890901a20542299c08d2a2e02cc46f80bb12aa06642068183075218042e68ea4830702cc46f808d2a2e17343be83572286394402081830c7217a43bf8d9b211e0ea429990bf197a499a299c5cd17d650aa0c1c083011a545c02081b9115e22b45bb8b4f055e499c2c88a9f14ba2fac0c144c78166237c0469517017625542e6840d0efa0d5c0cc91431ca2020c0208539098e1c24a1b8beb113639bc85f81f70a6618042e2863c8a6714e48a58b19095a03bc84783370bd21fea263c53901762554206808d2a2e02cc46f91431ca217340418c1103720c04263860122960ea425687891f2615ca263c199174218f44c989cb115e22b445b8b77169e1f2c70b8591153e2a5a206c08d2a2e02ec4aa860d033202cc46f91431ca2020c4c2840d01be39bc8a4889b098e14e45d086af14f5131e04695170166237c05d895522861834728898501be39bc8a485cd17d61c241e5804d113610340cc80410de6131c80385330eba0ea416389010322336c433460d811a545c0598b3311bd17167d188ac81770234a8b804111b1023604680ba8b6310b4163875e8b230fcc707408d8372304404186ab14f6) (ReplayFast.packedGroup 6 0xe6c0b88ef4865b11ec4af41af8c5a31020b3c83716ee2ac41f486f32732090c0d7866900820cb412588e707d220dc5bb8ab1035e19a4020816705b61b743008c5f0bd21bcc9cc8243049620f41e083010722394c48b87cb06be0dfe3be857106ae37fa1afc5cd06bd059e0d781670cd220f41de416787222b0c5bb8ab10de620dc1f49399048606bc334804104961e3418083911d0e298c72989170f96059c8a4835fa3ca1ab49bb41679ca6244468081af16ee317c41b83e923d2050c55884f927320b6c7c6808d107a0f040b38357167e2c6c7ee866d18fa068c65641679ca6245c3e5891117ea34044008b7715621bcc41b83e92732090c0d7866900820cb41e08ca718be47a40a184f905b63e34046883d06020e443be859d2a6215fc000831b1e9e008c0b3432d907a0f0416d855518ba279402b824b8cba18320d7cb7715620b6c41b83e91f1a317c27c808d23d2050c41e81af167e1f7458d93991036068c0e981e1843200120d7c30112562ddc62f8ab1035e0dbc1ac883707d247a40a184f927320b6c7c6808d0782276c81f896713c224a45f788d318fa3d8c37f824b0d8e1b2465c880e835f2ddc83e41a580f6048a046c317034a26dc04689cf013a026c41e8b7707820b6c1f48c5f085217a442f8b4f035e032c184836f133d06be6cd8bd7137502365bb808d0de6326a046c9bf00aa0144039807500a601c40d7831d107a2ddc1e08c9b0f0a02342f4829f03c201d4039807100aa0144029835f1356291412dc6ab13a907863398b1a835f06944db807500e601c402a805100a620f45bb83c105b60e444df8c9b0f0a1bcc2f4825b0aea07842358b1b136607140d7868284b7032c18681c50d061a2432b92e883c30ddc4cf41af8caa1ac44ea41a5907a267c1e082db18b9054e32e8152820319bc0d240c5801a261a023c00d035e28c42f4804700ae035c0068a1d289e040453089ef01aa0d741904047801a040c0d78081225617ec02382910e4a1c1412d865d121a522c4b293e7033a1cec3b78d530bb600d406287c8808f00342fd81af020617a40f085cd17260d5c1c389ef143a06641e58329008e29b419685eb067d0cb61e585e905fa06dc1f0833e836f44ac9b58ffb10ba2c62023c5fb03c217340068103035e44ac5c98387065228741e589ef03320d5c54282d31462020453f85790b5603d487c824514860f8417e876f26d63fec09b8665036e06f454484a30476334c02388e28653117413a857283c30034040920683ab013caac41af801a040c0408385017a015c895914913de013c4419559143905e60f082ed0652315c0444081810205e400681af020609240ea8a1c84930e140078aaf00ad07564f781030602220c95b41af801a040c1c2944f155e27bc4418a1c82f306bc0068a8b01020cb42f4817903aa44ac0a281e30caa1a24542846b0d62294a0eac00d14c23c444768b7703aa09243c282c183ca0ed496141d596ee003417a8785076a0dfa0d7c00d065a2a2c5038179035e23b45bb80810bd21e141da81d505820bd41bfc5011f82509c8ba840309410b064128a4283ab00345458a0702f21acc35e8f3c835f1dcc78885bf0d663cf45304179801a2a2c19685e9129e12ac2fd89031912298209cc137076102060bc800d081e196c04081031006015c4a7912b0bf2078c169868908d6013c11d821701260b0416a8138810300341968a8b01021dcc2e189ee810323ac47988ed16ee00342f48179150a103c32b8a8915161db43208a310cd225744cd83170f021e1437c86f7076a02048958a6106fe140452182e1078a20e40898c7d0a9620648df824b03f206bc35981d481032ddc2f4800d081e1e141da84ab0eda01b403485ff0e8a079c04086888e8b317c50e440f801a05e4542832d0bd21d14545840f143a424c8958a611e2223b45bb84ab170e1cca3a2c00d0206051402b440f801a0c040bc832d0bd2103c53080570ea62a2a399c6b3140d103e0068179150a44ac2078145260105e60068a31065a17a432a873315161d1450e875305b20f2c53085fb02f224ba3a9ca1d206a3c42399c00d020619540078733028b44ac2fd81448e8b00345458655065a17a4849912b14c23c444768b5516ee12ac3418681170e077c22591d111d240c42458c4c89571bcc3c0437f801a2a2c53090530956290a196c00d065a28741b789ee865b0d5c0068745065a07940818a0706fe2a2a196d1b91ab60cb23a2c357001a1d14545810316a6159c054805686ff0dfc4f74745801a0df44f745afa46a3bac2f24501801a12ac50e850316ee1e043798e510a02196c86a4501a89e00343d685010cb204dc2d78ec726bd14065c390931746314c5be44b186ee27ba255c00d289e2a2c53085030b6a31d2250ce1f102904266758b3b03120422246ce2d0726177a1f3c76d05ae2bb212bc16102ba1ee427080c88493226c521410384ae09241f38a1d091a17342358b93020642544a784c90d121514250448d84920f9c50e800f097d0f9e1248257140e0db41e583e70a06317c246890287cf0f9c3a28a3087cf2e4c2358b330b9a0f2c8a689ef0a0213142b984c9019614e42a1875317ce1a2432d87cd038a3c9495f830f0bd2180442187c51cb109265038a7f10f20f9c12483e7143a0f2c503836d04ae29fc0e685cd09562a2472884b10c8a)) (q (ReplayFast.packedGroup 6 0xbb44d58367133d040e029807500aa01cc028807119da0c74081814300a60154038807300ea01446768353146e00844d381e187960db482494ba834b01d4039807100aa01443798ef1146d05ce2ce89d31d364fe430280431375050e32e8143139e0dec0b989c30e02319c35e89b301b6117c5f389bb136e415447b83170f9629149e083ef135505ce08181438042050c0b98115138505ce4d3879f03e605cc1e587c710ca0db4a5d4173839a027404c822502e30dcc4cf41438cba086447d814303e20a54306414d8e02092a0a1c21911f6319c33f824a82071ae44e7410192c2441206dc65d2079033e5608638819b16d453040b18e662a12033d12b0919004e033801304c2040a033c10300262d4c009806714ee011ca16406794ee040c00980470ae2032c0338a4329a613644f78199019a287407380b100dd033608188830b4228c2058c38717260752033c9ef008e18ac00985711462040c00983630196011c5a987d1143a3e4c3fb83cb0bca180c270883d07fe218434b8d728027040c2ce80b10aaa173461b89ef14a6004c0668a1d110628c403390f91156290c0238291260a1fdc3cf885b0c0207cc70340cd82061694009c0b113de040c0668a1d1106004a066ca8514ee040c066824901621734a6f40cd816217341858a768163298405885cb0cf6140c49980cc8163033405889030a06317a058ca53020602c426840cd90d62872009ca8513de28c42ce895d13a615542e485cd186e294c04088ad10be20ec3fe8097146227bc1ae8301020608644cd89d30332004c64989c9060a091421683eb0599020623d80f506ba2af45f890a51b8211dc2608cb328e5019e0588a310aaa30dc2e4806714a60c041e5824507da27bc51888ab010243e452183cb06ba0b64180895d13a602e454280cd0c06248c06581c50aea106c23291c3025e04dc32d892e819b11ec1ae883b10862af45f88bb315e2033400940b98caa547c75686850de6071447240b1816228c453083011afd02c685384bf011b195454d860700f726443a3843d1bf1019e2e685cb14c2140c53689ef2a5e1202004c301035e001c058821900ce00a4046883716ee0f0416d8c9b0f0a0a0427c87bf0202203441c80b900f600240d19410816306bc05880bd151620f45bb83c10f0a12c41df40b980ce20dc9cc81a300f502c65bb8c9b07821e1427c8067050200a4046883705b60fa49cc91e90346050c3ee88d3016220e40f0807a81630a0433786c90dfd01ee0338b7719360a041e0878509f2023401487dd105e1f6440c87bf101a20dc16d81d3194e093c05c812300f605c41394067907a0b6c1e0830d004e023441b8b7719361e1427c814d00ce19a405880cf0f7e235440688390d920d7a067c2db16ee06bc05e88371f1a033c41e8c80819f0fa454540b180ce20f416d83c1061a2ddc3c2814d193622cc05e808d106e0e442ac80b1019e09bc37c82771f1a0e6c0b8812310161fc406d837706ba2a1c52f8a75145e195c39c8750819f02c42ac814d09f2009c3df87f302e5019e41e82db07820c345bb8785029a009c45980670ab202c4067817386de036a067cb7707821e1464d84f9035e023441b82db0fde1fcc40387bf1fde09dc7c68a7f07360fe40914067907a0b6c1e0830d16ee1e140a68c9b09f2009c45980bd011a20e40338377019a265c53e864927d5019e16d883916ee326c02086c3107a0f041868785029a13e401388b3035e02f404688370602033c53e898b14fe23541ba927104ee3e3474587b1073629e4056864f0c9a1eec3de880d105e019a067cb7707821e140a68c9b09f2009c046883705b63fbc7f687bf0fba20343f9882f098e093c5bb83d307821e1464d883705b615640678839024605c40d2406787ee0fe40b98066834b4e648f481a502e509ce13993988557265c4ac8aaa835f06bc00680bd011a20f45bb83c105b6326c3c286f309f217a43168a6f14ea252470b82ab02261be440c8c7d078a2c6c18481c51de229c47da80cb0aaa2d74058846b0ae229242e985790aa6002c35a81d285572ddc0068e17017a0f043c28a75035e29bc3168a7309360aac32b894916ee0f043c28c9b09f21bcc0468837107a0b6c58d830915d60a04058846d08ca31f42718807068d126e0d7800d16ee0f043c28e17129202f453a8c9b09f2023441e82db10720f142ab88d4878b0034155c37713c906be00680bd107a2ddc53a8c9b0ce6320205ec0bd078a2ddc64d8041106e06bc37983c10f0a17a41554101850245ac08042ab8f56450c60087270f4a0f840c5939904861bb4706852d211e126a05ec0bd02ce29da0d7c0bd16ee06ba05ec3c502ce20f41e0800d09420aac530800d020602f4518862f13dd0aae0b3800d008e20f41e082db055512860b3800d008e20f41e082db00ae0aae1bf816713de155461b810311060aaa1e2c4a1001a059c1e286cb008629b441e83c105b614044f782ab001a220c081450190fe2982250cb771882128451383c50c5a172453184a5a1f22792251d449094912860b38a770f562a543bc8357081f20f458d81c508360f0416d8309167e0f140468b7718be27f44c389e514e602ec64d8e1709f2449c2e48f550bb2298a1e2c83d16ee0f0416d877d06ae326c3c28b1b06121bcc2f481c501961a0c32a8571077b015c316435f872a) (ReplayFast.packedGroup 6 0x201201dc16700a2027c4c1809b131e169c03c80770072246401e86050b0e227c5fa8b7711622444767867512ce00ec4c580211b8a25bc7f78ac90796235c65387228077027c4c1809b131e00ec01e8655001e25bc05e8e070182359c4b9409f813e262c0628b6d12f604044b3809b131e03145b6897b007600dc01c889703b625bc69b897306d225fc16c85bb165d040635d896a818b03142e4896712fe026c4c78021016e25ba062c09f0136263c01c87ab0042266c4b78987018a25ac5f7829112e6188c2f48d76818b027c4c5809b131e008410c86bb12f6122c68489890b2e197c33081050711027e04f81010eea031404d898f0caa308430d84911321040604f80c5070625bc4b380391a6e4dd44bf40c5930e026c4c7800f0136263c32a800d1336027c1ab896f0cda212405e80c10ede513c17e82fb0206040204fc09b131e027c007896e813f026c4c78b73130e513c4bb877d12ce25fc2ce80d505b6027c4b981c712d60dcc2f68320813f00ec01b803906ba417a04dc09f018a026c4c1868b1a6e049a08dc7a50f4647d434c40f5806e00e42e181991ba61dca04fc99702ce027c4b9896706d600ec04f89730072327c01e803b0d56262c4268851118a23dc5d6877313261ac42da87010cae25ec5f3897e813f050c4b3809f12de170c1bb803b006e00e401e86ab18d2262c47988f5118a2ecc5d6811b1326035432b870112fe2f9c07a409f813e334447a8bb306fa00dc01c86ab0236242c4c5409f8b7a25fc102809e84171a14344876d0cb619644a780e10655078632c8d688387171c7df41b188d60b3c2b940c5818a059a0b9c683038a025a062c0c5038505c66c0896682871acc4b540c582e203140a1898b1336026c4c180390d5a1abc4bd896b1a120e144b3897303320fbc12741718286262c04d898312de1ab4357897b266e25aa0a1c14302cf03144cd414382e2059c3c6803b007a001c0608143175a264c3808c67083623ec32b86ef087e1c5a0a1c09b130625ac4b7836d0d1623044638b7710a2317c33685e9008617b40a1897f091e3d342b0891282e305c43d5899a82e31a2c4c3805712ce026c4c185c9007600e401e8b7317d60d5c4b983ef066e213468088c510c62eb47c489931aae03020b3c09b13061a2c0b3896f1bda0e1c557812682cf026c4c180c513361a2c081812780ae261a081c0390b922dcc5f7835712e619b416c8d7710920f2c2f4883d06fd026e4c3809b132e16a4006899b007a00e43028587102623d4355898b0076228c4628bad13261c0432b86b312d62e1c4b78f5b12cd03d6358897a813f1aac4c5409b8d16015c006899b007600f4302809b1146229c5fa88c510a222c44888bad1326259c5eb85ab07c2027c4b98e530332030431c85e90c55027e006899b007600e401e8e0720d625bc25780c0813700344cd8605007200f42c380998b56259a03ac12d019101ce132825d0262049c26b806e80e3023c048875f1095015655981330f21014e342843d161d012e2d58e06804b014401287d30095014604c89cf01ea26fc02b8317133e059c4dd807100e6014c03a805100aa275408189a30136027c10585ab174207844e580df07d226ac4d7914905ea26cc5ee86ad0639059e08189a30132273c0b38387134e0e144d582d9133e0d5c1e581b110c6218441f8b770612317406589b71b3617a462f41678132273c5b980f5013205c44e740f58206268c04c89cf01ea16944d340f58132273c08189a301ea26ac5f7859d044a26ec18b878d02e6078445783e102ce4d1c4d740f5862e08944dd809b07de093c07a899e849f0d644664225862e040c4d18099139e026c1128bef16a626ac4d382d907de0d640d883cb10c60cfc41f85e90bda0dfc4db4225862e1e3404c89cf0b92267c4db833b016e269a0f0c09b013e082c7138bd681330c5c0f0809910c62e9c7b0409d8b8e0e7204cc0991356078404e809b07de10aa10ac2cf0ae907c60f283250eda30ac3fa4117825601ba04ccf5f0132269c0f0877311ee1f2c0d840999ebe040c4d181e10132026c4cf81171386526c065811f176623d41028f11136d045e08b807500e601c402a805100a6096c4cf8103134608248b38bcd030e44cc0f8420b8c0a0c5a102c381155d07c67af81e10206268c04c809b002a456c10283e116b203bc9e09063023907861be899e822f1adc4d9410380e201cc029807500a2015408189d5022e1acc4e741b1879652ea08bc11706f2267a0b8c057137d045e0b889a70206086408b94bb27820ed41dd83e1135e0bbc0d889ab07de274c11c87ab0f4e1e9470f83b683630bbc6608d050362085404982b90ebd045e0b889a700e201cc029807500a2015408189d5013a0264431885f10ce045c5a787c50d6a1abc4d989c303c2304c4e981f117d607144d581f7044907c6038807300a601d402880550206275410c841b06a6069464689aa83c3026c04f859d02e61734105863e834b0e0c285417180e201cc029807500a2015408189d502e21abc18e417187960db4a5d886116ee01c4039805300ea014402a810313aa317c0a186b51365050e2f48f250779040e03a807300e20154028805302860d4c08182d702e207c44d383cb03c252ec0d28863038a233a122c45d0ad907c601089cf0206086435e82a1136505c60818171134e))))) (q (q (q (ReplayFast.packedGroup 6 0xb432a84a316f500b6538860101f600b45b686990c3a5312016cc130b3a289c07b8a730c9625245318553149211ec35a89fd177a284c4f2825105b2014402583cb033200b464c88fd115a07e43c185010aa2096c1de40fb8c0203ec06084050f4a14d481684210312061460f40fba14e27f43b889491826147c2ce8a1312560eec0d789e505b627343ff8861115e066452b8f03053224047cb863d19f60d7429d822481ef195c38080fb111a03dc60040fb8e02195c51380fb0e4e046a07dca630aae1e8c3d3873d01f6102425280c08aaf1c0432b80f78e4e03da2a9ca631666295c4f291cd293d03de3d280f70dd1152e049808f0725151e5e78ceb16761cbc1a2452583320de4402915f023d147e3d58b888a1f28844ef90f9148d13be4f4920f14010bde27784f080f30bdc03c450b81ca0414031450588d6131426485250f9a43ca280c5f30c71138e80e8626891f138c232848e89c7123c7d08912862b01b418a44d1811215c2263c0df13cd1306049876f1fd64b52138c2712292013a25fc46505f908be1178a0881f70e4c07d80148963197c7ca42d5974637c431482d4821b11b408644af8e22181a250ca470d6a299a11ac46b0a1a141411a8f5c89330814a81440d8caa103218cc1e516a60e1c61185690631123661087a91f320052240d3f7143911260c48546853f279c4ca8ce2848b04dc2d7421385ea091400a413f83ca0e0472e410d8e161a22040c08f026a020400f848d021a0bbca38818b0bce111c3b7410d891a020400f829f026a023c09f810d0c02062c8d094710eda1124109890f16ee12042d7856c890317a412b4213801a004c98e92670f2201f410944498102007c2468135011e04340c594710eda003409f849123421804009829f012217342408e2d0bd2159412b844911fa12645a782910f22084e1098b648903123404080910bae2274240410d811e04d4246813f09220034009829f010217842f387890bd217ec2238d67021a010412b88fd033a06341f093850f6649b2248cacf0f12452a09fc48d053e020409a808f027e2b3c2f085e70f1217a42238d67011e2b3c0068b670b2603bc2ce8491200a126e4768b7704ad12465178a1b264a35f2246c0810b6613843318e2d225609749378297203904fe040801f026a023c09f82f5048b100ca38413f801a0a7c040801f026a023ca33848d027e51c40c585e10bd2095c4818ba712f21dca09fc00d053e1234a338081026a024416b82450c0204cc2f085e70bd2227412b8903107e2e9c95d87730b3a20b44ba857307de032c09f424580821234a338245092220b48ff8a1c8923519c3c892670f2a1c443ef849123d647fa248c76d1bdd0916488890f174e2ddc3b982570b3a47ac2f48244891b2a2c1ce9517264a4d3c86244818aea1234034827484af01043c04081826a095c2f082fd2726003404087ad09020974038828f00ba179c3b786e10eb5020609a82570bc24e4c00682fd1ff6120412e807107aa0ed4201818707c217a400984130fa20324065878511fa2d3c3ca813317fa020212bc48105fa062c0c4936b04ae38b2240c2fd012235b40c58135076622140e0876e88ef329c53e429f88ee0a7c2404257826a0eb47fd84d925f6095c037429f89221c04562829f04ba44aa248c4650cb2007c23b8135011e51c41778b3d2726123600f808f225609a42ba8d7b203912062b08717110911fe2328717238511de09a818b272611fc23b813503164e4c0c3924108ca1c0417e8c09019111fe09a818b0bc24e4c2b5847781222cf470586591ad9115632c865b02710fe6132941887ef04dc2f243d3824e1e521e2c9ad213a097409b84bc877f42f406443bd8df21bdc0a1439d8f0e473a1cdcb3502850dfe3ce8a6682030404523437783b6050a04fc09f14f10dd635a8a48810325141a98a1080a3014404042ab80a20aaa0fec05111a900de01b805103f90dce028803714a90dae02880370bb9068601b805103410d9e02880370af5077601b805103b9018601b805100c10d7e01b80510a1d008e02880228397014401b81ca8033014401b801886bb014423f4353806e0144310413f806e014409f41a780a200dc0d341d180a20742089c05102250d1e028856e864b00dc65c427d806e014413e4321806e01449e6431d806e1f5218bc03700a2256a186c051006e4eca0a4c051006e0522185c03700a22072182c05108a90b36028803713890a8601b8f3e852b00dc770427780a200dc28f4273806e01447494261806e1eda12dc0370f5d089601b80511551083601b80510fc9076e02880370fc1071e02887be82e301443ee405b80a2016a0b3c0510fb1051e0288ac88287014463e4127806e3a52085c051006e1f5a081c6ad13d1040606f89de81eb2fd42608d46818b253c239409f942e1a6c500409b8f321e0204cd4fb041901e61a8810b069901de9588a40807b051c51e403b85421dba01cc65f0cc242f200dc01b0b2d00de4b38037132e0df407a4037806e2fc404f8983013200e201bc7fd013e260c01d8973006e259a01cc039007a161c3028166806f00dc01c819906c616ac08e403b80ee25fc3fe809b131e00ec4bd809f130600dc01c859f00f225bc4b3880512d61c7419d407980ee25fc3fe803902e101de3fe803b12f6027c4c18037007245244b589670b56) (q (ReplayFast.packedGroup 6 0x92e1c8865d0f3e056c0f989a1035a092c424823d8de63d0a10ec02d047a07c40068013043a22243bb802123aa015c2e682858d6a4fea10ec21d047a0c04275421d847a07c45c4821d0ef21ddc49585cd11120f2c016800d00264fec11f81a71ec606641388655067a21ca138c00d0c024754003942f01820f8417a876f0ac2094632c813727a508fe35d91d6843b2e2411e802d001a087211ed0a7005a0034009823d01820fa444b86c3047e015c55c86550eee1de412785cf0f261c4475884b312f908fe016800d002608f406083e9112e1b0c5998779049e1e4c721871100fa47544de8eb10caa3aac4be423d805a003400988970d861804a2780811666429c09983ef047a024c11f824f0f26390c03e91d52a3e3ac42b08aad0509093e09983ef034e222481c89e2847f1b0c397852f24da177c47e85e9225617e42558292847b04cc1f7804f0d86005416895470f523444936823b1076071404b888883e3069c4fd41dd94d2069e30281770025069604093c70fa205fc382825d27ce21543768139215637ca0bbc00d0059046e2a284c881ef122416240d7847a0a3411f40bb879a328c47f40438d5629ba016c04313fa00b453786af14e203dc0168043009627f453786bb14921eac4f2914316da221c31680bb14ad012e02180d70182012c00340d780261dc40168a6f0152295c02189fd0096284c0e6836d0796046c06b8a730752191465389030d7622f441f8cfb1041046e0168a6f008627f44a48a270a820daa06bc02d14de010c4fe82f50d5e2b54538404b8042012a054c0130aaa18b40548a27005a29bc02189fd1292077450980d711b902a62aa89e50b6e18b405d8a13070602a4025c04313fa00b446e8a6e8087012c3168042809727940168a6f00962ccc5248d43009600b444b80d5142634dc5138a6304a2066406f80132096093a059d08f05ee366a025c02d14de012c50983870236350c02585a51425012e01683010096298c0598a7101aa289c3d588aa81ab53e413840b38096298c0168a6f12921eac00981a7144e0e14356811a8097010c2f489490b92366c0658bef144e0d4c05940438086295c0bb89e501aa284c8538d370eee289c531859d079622ac0cc90f900961804690417781aa284c0218a570f56004c1e58c5f120e24243e287cb13ca066471d8541070a2fbc5b9859d1d0e18e208dc77119f61df206ac04314ae50dc06a8a48808727940218a13177a010c509811b0b4a29c208dc0431426046c5248b530b963a1c2aa82e317d20e1c0168a6f0c86339c4578d068237010c50980d5805a29bc2d28d42808716dc02140bb81aa0dbc1e58f07112a20fc2ae87690611010e06a802d14de02ec52480431ac902ee06a80431ffa157453187691a120d5c1e5906680872254783402d805a010c059c7ab0025010e021802d0176046c32a800f1426103405984651321046e05d878d13ca066402189fd06f229c408d8a130796001c060817705ea0614539942f07c2069432d81f105323d741ba429991f63fca0f8c6590cb6253c33c80e3025615d402e83ac834b010c08d878d14e2001c06089fd142605dc0c28a73034a1bcc55888fd169e531c531891b06e90696538804313fa2f9c1ba41858cae359a0bbc949144e15040fb81a0823729c43c680430236289c2a088ab14c617245b981770eda1fd4189878a82ef010c4fe81f706f205dc68088c3066e03bc5ee859714e611d45d641779222061208dca7113fa1dc45f586b519f502ee3c689e50332010c4fe837914ae18b405b85b72992284c060833b05de29c405d817703be046c1c187e91a12018c8738a631d0e03bc38b82eb14e505de02189fd13ca1e3452b80b714260cec1ba8a70823702dc509804313fa0de4a6480c105de16dc0cc854102ee061205dc043034a106c2a08a7302ee390a021c78d008602ec44c811b14260e1c0f2804f047a0904159833b083655643168a71296e2484539949b05da4b0c32c8713163a03841da83dd00ca0f84a38411b817603ee52b80b713c902ee0218a490f1a279405d838517de08145b9859d1426298c74383cb1d860f8446582f517ba29cc71e832d14e102ee021804f0166284c18c95028167279451383630a82252416c81a714c617247dd835e808725240218a130166289c1a980cb1ef602ea059c043142627948a480b714ad010e4f2878d070e2d4ca1b8d0903e216743168e87076a0664690402d93ca02cc01680431156298a021c779005a004c059811b14260e1c3bb859d01f629c44f2836307de34dc0218a5729920664060817705de06167218bdd14e5046e4f28949034e0d4c5318d37017503ee4f280b3005a004c07d80df14c503ee69b8a5713ca02dc07bc021142502ce51390a71712279450987770b3a1de41ab89fd005a004c3b88949016e295c67d8d3714c63a1c0288ab10de609ac32a88e080a30f2c0cc8d210be617c448188fd120e20fc5fa8b4f0f8a3f8475c82af0b2227241668224805b00b43bc835713ca066402583bb00a2298c69b8a570c5a1e1419f890307c622545138ebd0a3e284a028c02d00960eec4f281990ef20d5c609859d01ee29cc3b8894921f2289c853851f13fa284c16d89cd081e295c3ff8861115e33ec61c89011e060a644e480d10596076c0a183bd0be214f4813404b81824c6c05987a2805b) (ReplayFast.packedGroup 6 0x348431c800d21520f2c4568a3114122d3c9988aa322561a72127c2ed15a9092e3c0878521960a0c27b81fc83f707ec1f5833082d323dc3e588eb157a0fb40b4842681570d9416c88ed107a0c2447b87cb11d62af413c941d1c76059c0558de083d30d941f7815721062fea0abc911122e2e9c3e587730c6a109a0a5c1e91eb9051632d876d11f607a422a8314817b26b43fb409591ea1f144758b4f0129012e009830101521df45f7835711ce052c025860100aa164c2ca84e5016610f407785090bd235dc2388145144d012e05483cb11ce012c488890f107e2fd45bb8c5f0bd202cc2b880cb21a60c245158a21144a1da4881404b817a030405483cb0026239c1808bfb1442276c0cc85c11a4217a42b8856d00963e4c23f94ca82972fbc3be83570026052c02a80bd0182055c2f48c5f11fa241c5a787c517f6276c6c58a2482af0f2c18085710ada032c22e82fd0a660f843ca8911107e434c4ed8ec31449052e5f7801307960c0408c813900262fbc08c888f05fa055c1f084fd0826052c2338ea50c02431437980410493078c7ae414b802a189c2ca910910ba15c42b9814b08dd04e644782fd17de21dc3e8815729b613f4209801502fe0b44131813922521a4c11d875d096a12ec9498572827304e423784e3259e16520abc5330ae215cc0db85090bfa055c571403f8be200fa05ec01306020e4400380bd17de243c72a41a985ea02043e8817f0c56315c40181a922550516232804f0026046405984f105fa1c5c0a2912b10ba06dc33e82d309220afc11d418f831e0fcca17423d9c560d4a10ec3ef034108060548a5683ff0fbc51141f184c2220203fd2e500fd05de0558332815305dc0544153a2a21a62054c02d0152004c2f6855500ae513c19d80c1000e4b7c257815281531554054944f0182015c00985ed067607fc96e92db07d2240c47e890900ca20fc42987cb06d209dc727419d889635c205cc0b900ae003c117415982b206720eed44f0059075610083f882a7015c0a98438835324dc12e81370dda1cdc26f8014834f0c2c0a141a58a32076c9dd40f782560322075c17700ae012a05cc0570caa262203ec2b9035101ee3d5872d0eee01ec57f89270c3e162c25b407b8f562dea03cc2f12171018e3b6825080ab00b4013c00d0026009c0608063026601e403d8021111202f4424890f218601540f987110f3e46c403e81dc80f7018c0998027018201ec44480bd10c2069c7d6407b80f2015c0318027018218041c3943703aa013c895950300f63904674939324fa482ca25407b801a004c0ee804100fa405203cc0270182018c09982e1001a004c0f88007004247546d7884916ee20dc1f486010db9018e0068013004e0304031807b03ba01e40069401000d01ee03181f1001a004c01380c107d201ec02b91d51c86243c004888907062e4c142407b80c600340098027018201e63aa80051111018e0068013004e03041f481a500c6015c3d88209052201e4350807b0d49018e1c281a5001a004c01380c107d20eec3009149009e03ac0318fa501721db432b866324fa03dc4449559270602241ee86a281ef013c060800d00260c0405e939d121e1c14169879304821c4428b91f921561bb205ccfa50182003400986010ede26441768b6309c222240908e610e223ba2031d149009e003400981dd00f202e48ea8e43121e2ddc0048ca700c502e61c28c550e9e2f6a03cc1dd001a004c03c91d50caa0a4203cc00d002618043898e43121e00246698063911209248eb4027801a004c300944f010208740ee802705ea359c03187a9017201e421183851e1606f41a7852f07c2179c2ef926d026e17a447e86591942475a03cc601034a0034009944f043a018c01380b901021ea46b381f1009a18941ab8775070608f403c40b9a89e020401890e70bce14bc7934063834a0034009944f043a009c05c81f11ace1804026806306ae1dd41c1807908ce01a4194823d260a03dc11fc1371e4d08f68ea85050d5e475a03cc889079607c40ee800d00264fec11f865504e2069c4504063a89e009c0068013043a02e46b3877d00c606f403c406385ea180403187890bc2179c9c985e909fe159c2238ffb0192543c1f0834b11121a9c62f926d11f9018e17a8031026e197c03140b9a89e359c17a81dd010200340098601070a4524785804f017200c4211841f069e06f41f0839f074a04dc936845526ca23f4a7791d68173179c9c9852323f1009e0068013289e0874099823d23aa008444482d9004e02e414840279112069400981f1004e547c206402786b20b641e583ef23ae01041b580271d7508f6006801302660fbca27821d03ba020430087131c86243c66991d70ac2093c1778ddb021e196416782ac843b020430093c702fe1f44036870504ba4f9c3fb88550dda0f1409b85e909be22247fd8c5f002a0f8448187371a0204cc6488ad101de1c520d2c601043a07746008e87047a0304a2787770b9a069211ec21d03ba18046008e8700260e441f4824b026608f4170871124be146c487424b8c0230045c49544847b180410e81dd1802004c1f4813305c208f40f8889711120d6405e824b1092218448791d51d6e36b41fe8b9b17e607ec10683530ff2069c71787da847b180410e81dd180204cc1dd801306c2092c8ea88f91b5e0b1c424823d0eb5))) (q (q (ReplayFast.packedGroup 6 0x5a2061ca27018600b453a89e502db170c3e78e2e82d31dbc51380c3005a29d40128a6f0086284c4a4876d0caa195c5388a7301b223b44758b5516ee2af40b48a570c5a16d486588250f0a1e0451c83b5077a05b40658b1d0c6622fc5cb829507c2518a0b6c02d14ea284c19581e5109d05a606c88f70f9623b45bb876d144e00b416789e51c5e28e40a985750bd21e141da8d4c82a70b3c33e92f881b300b453a843b02d900960128a57005a29d44f28cfd11ee1f2c47a87c511da2ddc0cc837d0b6a252431690cb01761e0437d805b11161adc067408796aa2edc2ad85630eca153406c87f3038e09fc1418676804b00b453a8e8f005a29d4138802d14ea010c53b8087144e1adc10c80c3142615540168a750cd225244f285c303321dcc47688f511ee2ddc5d987cb1c5e02ec51c8c1d04ae17cc2f88167004a1fc406e40f98cc203e2098cfc908ad03ee2258eac8157196434340a183e2133a021c02d14ea0dc453b83cb01f615540a980430b7e31d447f85f30be21ac40168a7506e216fc3b988ed107a1bcc5d38a73079606d451c8a77129229c404382f9005e289c26582d9012e02ac0b4828107c20fac0b881471a66089446d86010d3214ec53184790e421482021c0fb14e606d451c83011492010c4768b7715621bcc393817314e2197461682f9005e028434f8409090a43c471b813082e703ec5398a49008623b45bb8ab10de605ca0e5c2df04c105ce0168a750d56072a021c02d14ea30a40b68a630b3a46dca6c804282a700b453a8229079629dc0a98a71005a29d41b8894911da23dc5bb87cb18be2ac470b85f10df205c441a86b30b1a2bf20a9c6c3079600b453a8371010e289c396817314de0ea435c88ff13fa16fc4c081530ef629220b9c0fb0caa0f2c0168a7506e200ec52485bf0ee623fc47686f3107a05ca142c2370c12089211bc8ed11d62ddc5a7810b0f21054e0168a750b6a054c52b41319bce0bf41d683ab0262098c6cf41cb94de195c5f341b1864a205a0d7c4930af905b60168a7501861dca0a9c02d14ea16fc4c08ceb1491021e01680c314ea021c0a989810362284c81b80870c02054c531802d14ea26040d88a13079606bc51c82f501861dcc4758bf111da20f45bb89490be617c40b680ef0b061da42a8854f156233b418381cb07521ec44fe416d810e054c0168a75130206c450983cb035e28e420282f501861dcc476883d16ee0d5410489fd19da29bc0e6816c836300b453a80870c0208dc31681b0846f06bc51c840522ce09da0d7c02d14ea021c0a9898101861dcc47b87cb035e0f847b989e4835f00b453a808702a62604061877311da06bc50982ed16ee152c8b38236810f00b453a8087041227f41bd8087041227f40168a75056623b478882848567021c1088209056628e45bb81af14260bb411bc8251a7e18b43798ad5075200ec39689bd1de23ac40f38eab1705021e1598a390e5a46c453780c3077608dc4768b77194e34fc53986f3010e26a429582f8846f00b453a82370ee50ace39690768533010469f4293820e166a146c6551acd09de13b89fc850b09dc52b41a181120e3a051c2e1077636b473c839503e6028a08bc3cb03420b64918407384c60974039801509a6137408b4277805a29d435e86b30d722924538803b14dd010e0218a7084e31aac53840c3805a030c53a4251889615da11bc02d087629d20dac391005a29d40da82299eb627920daca39001223b20d8c8ef13c905b61838ca705b229cc513802d14ea1ae435589fd0f6229c2061c37d13c9029663a8a5e807719545f387010075019e48188fd1a022d3c3ca8ff4807719545f3803b129e43cc2e6846b184626f4061859d1236501c379876f02da04ec2448485080e038c03380a50bd229d46388a910ee505b601d846b187619545f38eb1164a1d2470a403b8caa00ec32a846b18763b340da8cec81d30d2c69140c38cb61bc2028c4bf07cd003e028800f145628a4074953c810717a427d857080a301440078a2b01d227cc9ed807f809a2e4c2e6846b0a0a13141c48483036246ea007c00f01d200840548a2300fe001c0608081144d01fe07483892a7501460548a22801f03a43d480a91446003c041865d0f3e364403e802107122dcc3be8b93026628942ce8a2100fe24f4028400f8152288c074800f0ff619543988eb12362172476584c12419014607489f3018628244ed893507122ac4a9d8051146103a64ed816d01d204cc51285ab0b4a282405483cb0332288c69085e9005a003411480810f5208dc14887311d62547c7398191155a125211bc38b0cba36441ff843d155908a65188a1f0bd6549a074c2370f1a05b40548a230b92046407486550452289a074c0a9144605b407480db010505b63288251286e17340b6425184e228945158a21009e04cc12885e90ca217c40168277070e0cd4a204277944228ac0068a3113b616ac0cc893514120da41e58ec30bd61ab4514827710c6240c1b98ca3156109de2b0883f17ea0a9c3b4830706120714065841b0aea1194122427184a217a432880b30ca2172414242518ca2094402a85c904ee012c13842778ca2094402a85c91825094632889db04a228942e482770b822884142d43702db28240b6804a84ef19442e489db033234841e5827196a62822128c9db0332194451585ab144e) (ReplayFast.packedGroup 6 0x204982806700d22dcc1c9823f03ba009c015801d0102006c023930500ce01a45b9839300aa1ea4010865f05ca1a8442081f30bd200c43c04069804e011c2054067812613043b6865f026e3a62023c1dd0036007404082912a3e19544da876f155a0bf2018c9031a02009c1b4800f0026019c49d82d90fbd00ae39694c30f564c6c42c802b22da54ec3b08531045a1a9a00dc1dd0fa2006c03180d68037006c3e88068803700c406b8c57074e06a4492850d0de6006c09c87110bd201542fe8d2d008d06a63e8801b0272007404083b70fed0516006801c8207403400e40d78fa204e401880270322315c17780d70db21b5c1d7829700ba040c230846500de07bc0ae8b090e561d1c3a58571042e1de41dc8388820715d40ae827481af1f440188139032201a600e81451589006e09c8031004e1f4400d806902560642034c5c9131a01ac22e8465087a06e200dc0690fa204e4018801b00de00d406b810303230bf437183fe82071f44034801b00de00d406b84d72202007206bc0bf18ae198c26b9314803701a43e885c90062097400d856d1b36035c3b682fd087e49ba00dc03100d20974036801b1ff60bf456285fc803700c42e480690036097403687d10742040c2fe401b84ba0eac1d7876d05fa49bc5628443003501a62e4813900621b6434983af126e01a44928266827300c45668139028a00720b7c50d0b310516131825d01024f1c89580150a5a3ef41fb83a718ad04e60188acd003a040c3b6889305f9040e62b81370765035e62b80bf076500c601883a30fa2315c031c137003900c6018801c806b17242834031804e0034040841700620aec25e909d09b24402018c081001a0f8401384fd082e41d401a85e10bca13841ff865d010200340138393016617240184035801a004c01385e922564f9c1ff81bf0cba0ed402e87851d0223f42eb8b4f0f2a01542e48593128600c609c87a0804f0bd40ee801d004e315c52281a8804f00740ee82f501ae0e0c0818533004e3fec8959404804f007417a81dd0ede00d403180d70706040c299853f004e00c41aa81bd026e197c61a410381ae0e0c00e8063006a009c17a81dd0ede0034009808107c2100400a8103025e3e4c29f8055048209dc0c8813719aa30d2081c00d002612447de85e900aa05ba031c035003a0bd40ee876f0caa123c08186590cb604dca38854b00c5040e00e800d03ba0bd43b78655004e00d406b8383091e196432d8137002602041f08401068649b400a80c911fa3ef42b580e30bd2253c3c28689076a051201ac0d7229a0e0c00e82f503ba1dbc2e6846700d20ca401a865b0caa3efc09b85330a0a10042484035850a007400680d703ba0e0c2e6846700d2040c67082f50ede15c42f48257120a23440e081bd260a067c020826f004e1904009808107220ecc9b58355075600c41da828f21c24e1c01a8711053630143058609044a20ac12686d104a90a1600e800d01ae07741c185cd08ce01a40818ce10ae217a412b88fd169e453400983e127120d0c73e859500aa1e52081c0d7070607742e6801d08ce01a4194914d05ea020409b8ffb08020d0c01a80c91f7a15ac22d40d783ba2e4c0ee8b7303ba007417a876f004e035c32d86550cb218943be92ad020615941224103803a0bd40ee876f0cb6196409b80270aea17e42fd912b2a1e253c34493590289035e00e805505ea07743b7800d0026020406b86610cbe04dc08183e1080200d47de82418bd205be0b7825682070bd4976947081af30d4013c01d001a004c0ee808105ea45241c28f0b050a0f843be8b73009e167401380d7083e49b447e88ad020617a4895870715460b4c9a282411942078c15c8a4a82070a141f081dd22920e1400e8b730efa003400982f501023c2c02780d7083e49b445688b90ede108c0de80270b3a144432085551f7a04bc09b839f0cb209dc02092c3038a0a5408182b914c9040e1598102857329e41968a7a856719dc2538c84852b49cc5258a4f255e2c4c33b40d7869600c406b9394850b49341c2801d05ea07743b78081198e0d3ca388137088a49ac018427f82c20f7a048c091011e084a13bc76f08821a32138c0c1148108a60098a8a83e3380437786eb109614bc3af41b5828e2f8a0a4c3cb06e231d43b988ff0be617c44758ba70df22d3c0a481470b220fc414241578f26055c03241778e2205a6380865717ce036637490ab0eb100b63328d0c804b0bd46b38ad50cc2197c442810522c20d5200ec02d14ea27942e1837d169227940cc802d14ea0df42e1802512922d3c2c8801d07e21dcc47688f511ee2e9c5bb87c50f962ee405d81db01b237147cb8142803b00944f287950f2606640168a7506fa170c01289490ee618c400e88f511ee0f343e287cb08560a8c06cc30d177e506a061c0af02ed010e1f481572106394a012c0431426009453780d911da2ddc0b488251a7e18b437980c302e70b3c07384728187010c509802514de030c06c88ed16ee05a4412862d293609da0b4c043142600945378a77018603644768b77005a29d451c840513ca05a4316878511de0ed430089a517b241dc6998b1d264e01e46dd4169947227940618a77080a010c509802514de03644768b7705da00b453a8d6902a60b3c2ba93270bd21e1447783b50c02441c6fb40c38086284c0618a3905de)) (q (ReplayFast.packedGroup 6 0x245444a87c510463f2431b849f0a2a06d2039c00d12f101a61e781971a41015e35b8a2080ab003407e404f86fa3e1a025c00d228a1cfc5174047932a00c6355941e80571bac03986e88053198c9f38b148043062c0c385e727c2032200dcacf16fe3ad433181368027098c2009246801f082409d8655067100360a2801b0182003400380130152006c060800d001e283c00483e910c20502007c00f001a008406a808d214d0086009801b023200aa007c01b001a03ac0a28013004200a40078d9d06d200ac2e485d50096393a015c00d0036030402a822f00d22742014c013001a006c96d80c117de45242ce85c900aa00a44988a1713b22834508848107d22fe423d890f122a1da42a888b516ee20dc3e280f31ea23e341cb8ecf073500a600d8081018100860a28047001b00340158021176203aa006c02b001a013c0148021003603040a2801300aa2d4c2e7849900823f9a015c1450042003401580550052006c060801300624b4c04b84ef05da245c3e592d917d6167405f895f08f6277c7b789f6801b008403d800d07062e4c02b407b80420e1ca1b805780ae01ea006c08300420c04006801300fe02e4100400d801a450c1004083803a00a4010801b0182003402b8013286e17345c9804106ae0e0c00785eb01060b847a18f348053008401480ea80f718b468480a90036030441289070f8a27840cc91cd00aa18e2014c0290b9a2fac0108029286e01ec041c14500630154018407b80521734a1b801b018202cc007899d013e0b8403d80130bd63cd45bb8c5701062092059c02907062e4a04fc7f51bb2120c2248b268053051404b8b73028a004c04f8029018a003a04fc01b01820514009802100aa013c04f84990166244468080c5001e143c07a837e818b006c06081450026008402a804f013e126404b80b3121e2ddcaac82b7104a3f9c2f486f3003a45a4044857505fe480c23840b38036394c060409f80aa0084a0080318026006c2f5899d0061025e009801b00420d5c1c38383005617ac02a8031928e00c203dd14300f600aa040ce5300d30024487404780362ada015c01b018202a40158a5b0b922dcc609835700264b2c023800f05c2175471789e8808f02a452d85c9003603045f58a1723ca0024430402b808e006c06085c918262dcc00383830055011e05494a6805700ac00740318036030400782e11cc63adc7808c8680570cbc4ce80130036030417085c907ea3cd45bb832f016617a400d8825018100a619789e306c6006c06083bb00aa10dc76089d0804f06cc143401b83ba011c018802b004e4bcc01380310ee20204523801b228608a2013c04700d21ab4014877100ce006e01880550036011c3348041004e003c1f78101218a50dc1e5822e805300c402a801b008e19a402080690056361c013800f0102051400983ef17fa21a482790c5122217342f485f10be600741e583cd117a15b4225845d048a19dc0cf80290d5e0742040c0690d5a011a034c02b0062299c013800f028a113c00940478ee2011c033c1450451011e013800f07de019c488890f122e20fc6808b770f960774023806905b2317c1ac83cb20e23c8c59f809704f2045c2f4811103f209f40e9823d03623d8a034c027006208ba023c0270036011c02081dd05de00c40628068808f011c0334069803a02043b78561021e196415640678056009c018801b00aa499a023c0a9108e243c5bb8783079a1e040a783b50bd22ac43f189111186009c00783ef006201a417780670b3a173402a809f064e011c062c0e7059e031204fc0310056009c0078357070e027c05fc4a113f5027e5fa8d0107de0a9c18d876913ae2b6c4f440698bd21e34015803100360e44a578a171432285450889310c96476479292af141a13b423d8143054a2eb2033c0671e9a134432d807901ce0312033c031004e003c023c4c714c900c6015801b004e003c01891d3008e08e4009804103ba172403394ab13fe29e41f7836103ee4e143c9818316e617a44888a1514de366c461831f0b1e1a52033c1dd0b92006c01880410472004c023802b004e003c03380691502027c97f871b0e320bbc61a89e9033200742338ea504de0f543008acf17f6413c23789150be617c409089d501e205ea034c047003608e4009802b00ce1abc987406780ce07742e4801b0062010401580270472004c02391d3001e0fbc3578d19270a1e4c957892d0bd2244448784ed211e08f445e8b770fc6112c3c193b70da219dc0a781a303a1019e0ee801b0062010401580270472004c02391d314024bfc9c287930bd2244448b908f117a1f2c22589e90cee088476a4047808e00ac01881dd003601042e491d3004e003c5a98239143252bc0098247270a4abc00e85e909963d142f2404783ba17240158239009500c60ee85c9006211942b9898d0cb2376c13a40318ac2172402392ad0ae200c401ac5fb003900c602392ad006a01bc00e8047255a070c02785c90ae215cc01a803105fa00ac00d80270efa06dc248876f2a1e536c15a867d04760e22023c03105fa1724015801b004e2c642cb80c90a62022407184971726011c233807f0e1a0922023cf57062a17f411a816f029500c62e4802b0ac202fc96781c3138100ae01586f3006219540ee8ead08ca0ffa018c02b00360102015c0270056011c0ee801b003a) (ReplayFast.packedGroup 6 0x1740ec80ad06f205141148199014602a4014800b285e390c141890f122a245c5bb87c50f962efc21582c90bda0c34683400b828a08a4014824b00420a5c0f381df0602015403a81d9015a01743b482d7014602a437983e904e2023414a800b089601240438ba30d02151432c909d00bf018c013400b87de0fa41bc81990ed21bdc2f6829500be034c05783bd02261f9c438800b0d6a116214bc24b004201540a2876901461bcc778802900ea08a405486f30d12112c14ac6f90dee17b414a41d9828a08a402e87690496008405180a90de61be437b81d900ea015405b85ed00d61c240f280290d12112c14ac55b11222d5444a8b4f115e240c78983171c85076612580210de60a540ec825b83ca2e1c0a9868883b3092c0108295028a023410c822900ba06643b482d701461bcc03580d505b20b7416f836f012e02ac0ec81e304b60f7c03789bd005250bc1f082770759096e37b86f900ba0664054813d077a05c412d8835085e2bf4071812b10c603245fa80ef020a01ec09d80730b0502ae05180ab1eba3bc4341810d0052196c6f8942f05a60b441f0806f025651c214ac27100ee0b6c102806a8523018c064428f82f61892145c1e705a90a1e32c8dde850b13cc27c84f70abe2eac6db41e199de0784285427f8b3a01547ab80bc84fb3e4c2ba846500c6196c6b342798996090213bc0630cb21dba13ac2670051009e25e846f004d09be2c8808f97360892038c08f004e01c20d3c1a70f2109b62c8830b0f2507e62aa805482a3459c5e68209082a041c0a88cb703f20412133c6af0159098e035822904ab0fa4799805c849719a407942478d5a021a0cbc06b012e0da486841938d5a00a2074c19703260dda007c2ed048e0d441a6913301d2061c32a865f12a6005445283270802480c00742478cc2083c19c400f87021ec40078add222a1c3a122c2070af906be10481ae82f30e040bc400385ba000a110c04b044101a62f98068813f171c04f402b805a00aa074c34301d100762f2801c8483177c00e423f8bc2007211ed20b003904b6096801c847717e400e412982520072097c12f003904d609a801c8473135400e42358c2e0072117c4df003908b6309801c8457138400e402389b20072001c0030045088699c861084370a7c01040938126114a10bc36f0d51084623180208403473496b40e9869203a2092c0e5024901b6036950e83ab0bec0ea41f98cbe45f20f7c2f50ebd07ae397818083bb195414541d3870211a20e8c65b227d07065478020837f2d7c05441bd8cc22a82088c145022106e63338270836f4d0405141b39cd608a20d8c995004106a661380a883070dc40c141a38bc600720d0cacf0039067e2f3801c83070df44ec415f8eda1984108865f02bd05ee32c865b0209058e046875882bf04141aa414b8ee61aac3a69428801b00347b44141801a0682052c00d014904ee006839c8273003423b4137801a4aaa03bc00d00ed048e00683c8824300347d54119801a4d22088c00d03d5043e00691ea8203003411540ff801a03fa07ec00d02c503d6006826c81e70034a8b40f1801a4f2a075c00d28dd035e006932481ab00349a740c5801a31da060c00d227102fe006882c810b003404240bd801a312205cc00d071902ce006838e815b003450240a9801a2562051c00d150d025e0068a2e811b00343d64087801a2942041c00d0ba501ee0068a6a80eb003452f406b801a286a02ec00d13d900a60068a828043003453e401b801a03f40068a5f0bda0514114807b0c02007400d871102fe4d2440a813507c2179c2f0806509b21b9476390e3269d006e006814514be01ac03d8229003a182c30486010bda256400d890311fa242444a8d0110a61f2c0108a4126920fa41dd802900ea04845bf85e716c6178402e84d90fea3b1c0cf806f027a020c112829b0e3e0a8c1548015150610941ca835700ee041c60d408390120a8409180ad0ab901d60068a41072e0e643b4807705d20b9c154855b2a4a0aac2288a7c80bb00341148a4107d22dfc2f38b630bc213643fa8ec700de038403a90bd020a0054517804b0822028a014c00d14363af44f64021810601743fb802900423b1c13f8b6305fa0eb202ec665005a30f413282fb1aa604bc1d8805d043500863fb80291d8e09fc5b182fd0041020e17780bd135a3b1c01485e709b24f1484e8020805304bc014813680432dfc2378b630042005200dc00d028a08a400e860100d6297c2f6895918be20943c28a1b04e20f3417780bd135a057c7638a7d27e60c3414d801b002a205409a85b3004101ee0068a5f0bda05141148fd104e201ec5fd87910f2a4c1c517871107c20bd40418081011a139c04383b521b60072043c00d0bda021a046c00d00d225640a183cd010f34840cc89ec8107003454f8f13150622bc32e8b7718be1e043c28a1b0de60ed40158b9680f7003452f85ed00d22564361890f122a2ddc3e28c5f0f021e146838637079a13cc0fe8671010d01ae0068a5f0bda051411489590d862a34535839d0a9201a47e88271003a01fc1e6807b00d6139c26c81430f1e2a0c5fb80811222243c182889516ee092c41140818b220abc0ed407f8a9217b43c28d21120623f40cc8193112a2fd45a78b8f0aba160c7b58bfb055e0d1a03dc00d0bda25649a783cd278a0f843ca86c11222)))) (q (q (q (ReplayFast.packedGroup 6 0x222430c40a1815201ec09d80af05d6531c5fb80b51222243c44a8bf50fc63a447cd91d90d9e11f40d580a085433234514429f837e24c20d4c1a912890a6e06b8792814f2d3c55e8585014e0cc214bc35706d2446c4ce4295852a01aa13dc42b04f6109a14ac36f00b9072e16e81ca851f552c50b428b85a2551a142c0db142d069e11581a684ff018c2a59470804b359c3308d67004a197c2008403020a45942cd427d8d6e2832136c023003a047e08f813502fd080e10186a6818b04bc10b80c4838307043b942618aea21ec00e425592d20902125c2170ae908b696392d2843f1b343b74217803a3bac11f42158d9a151a109cc5709f60caa0f6c20503b30df44f386ab13d1015e1b28057145107462e38f5708d6070ca6c809d03a217a4002891b129e19647ae8249255a01bc2ca85450236180411994f30eba1c443cd8d2d0451069e22e84b0831f08bc12041738682164a0a0c7f5227a0222094c76d0cca198c37a412780461bba08fc12f023230f403141198456198c37441138cc2356207dc0092141039670b85f3086903763748d53004601ba033c04500cd034e094823e81a3195461040ab8b020322033c05b00cb018c11f405f8caa1232024c3fb03b500ce35a8086801703940a092ea800b019c055824b0016028c01980750092001403585ed0042015402f806505e604ea032c2f30de603ec03240ab84960124676802080cb01ec2a48ca901562242002c0490496008432a80a3001600cc02f800504e2019405b83fe819f067c11f84ff07c902de47488f1046a1232032c075015201ec09d91cd0a920a140558891115a17b46db8065024e18dc7968791055e069424f86c519e502ae5a787ed0d8a1e42002c05f00090196054807b02760f4a02fc04904960084379870900d6195401980a900be2f6c04b86a103e6087202fc0210e1201ac34580750f1a02a4388872f00be025c06b83690f26244448b883f0f96045a02fc20904aa09c417a80f106460d5403d813b00ba03bc7e64049806601d43c6800b0496008405180a90de6003402f80ab011a1be437b85ed00920a6c1688763016e14e41da8c050f0a182448380e90f8a015431f404980ea1e34006802101a217b4046852905a609a406783b500ca0f8406b82f528e2017402a8b1d29360122068c05b0041033e3c680cf00ca0f8468b80d6819f008406a82ef03ca4b0c42540b78ec614a43ad82c3057a0ebc1d5812f0eda314c2dc40ab806600343c680750bda046202fc00d005200cc03a80a30016092c010805f04e202bc05582f51ace158432c817b0a16018c05b823f045a06840789194816f15846b3865900c60bd40bd80c901660c7c71c40ab815a1e3404b80d7015502ce17a8d670ac209dc237821303424db40cf8487128502be03d813b261902ae0fb8097133a2caa02fc00d015a01748fd8c6e80b7196c6d440458cb23492019c24b00421e3400580a301521bcc37c86f7011a01142f4877f0be6050c0b8883500ba0664019806b015e02cc014942f01ae081405686b5010e11ac10a8be6806709fc0cc878d011a028c180836f0066032c2ba846b08ca11b4043805b060e07147788029285e0f841f480d704e2039413e80ab1ff60b5202dc199108620f43e28861166e085c71d83f103b500ce1b781990612210c41e8bb310c2047c0198afc808b01743c6808d01461bdc37c824b0042002c3798045009202bc014800d0166016c1da811900be1ad412d80ac80bf0bbc043846b17ce3d74848865900bd02ce0258379040a02b202dc78d011a02bc0148199285e05cc02d40af80761c24059405b83321e3406b805b0c7222b45a78deb016d016e3c680d707d209c417a813b1f4235a432c817b04ee0322024c199015201ac06a836f1a420cfc833860b0c120fc40688376808b02f403981c317ce032c167806b01aa0dbc833400b8496008405186f300ba051411481d9015a002c02280af009202f403981c3059e2f9a024c1990152016c1f783f107e61bdc37c80cf009222bc5bb8785061a0f3c0d340498332033c31f86391e260694302830d041a012448187f910021492067c90f122a2ddc3e2830d0c71016e180855506f2066405486f70df20cfc1e781670286016c3f8826d1116244448a88010f8a037402480ce816f33bc01440af849600842f4827f09f20114005805d03b202b41bc81450ed2028c05486f3011a1be43bf85f3028602bc014803b01673bc44de828a815f08a40cc942f031e035c1f881db0c122fdc5d0807b0a7635a404382cf03d901161258021001607640568145045201740cc8767014602a4035800705b20b7416f8271012e1bdc02285e904fe02cc01483cb015e180413e823e816701ac16c809703b20514003827104960a3401040af86f21c4c6f5942f031e2444487891707e2200441f87e30f96328c21680af01a2059c0a182611052076c12684cd0da902be08f821f061d0116051805d028a08a40ec86f700d60b6404b80ad04960084057806b06f2066405480d5008a317c19f890311fa24241f98801169e1f2c28c81a5085a08942e0835c815f001c13880b300ba0664114828d001a2f2c09d828f1acd002e02e8075001602dc035400b8496008402a807503b2051402e81990ed21bcc14b81e700161954340844b011a17b45d1855b0a722f02005c05500ea) (ReplayFast.packedGroup 6 0x1e0c13880a30de6013c015408181ea000c0108229011a004c06a806b015215542c88081027601ec5fd8e530f2a0abc3c8809704e20f8438881671562240c4828909117a20fc5fa88d10f96021405181210e320c2c112820d10de232441587f9018602b40e686bb0cee0c1c219876905ba0b7c0e586d3162e10c4480858881870bd43458219041216b408986bf1bca0d5424e81ee810b1e44388879507c219749838f9900b102061148591011a0354035857901d209c40278ab11206242441f8d010f96020404286010c1233ac04386bb015a05f404b80d7032e0a6c16c80c31c7609ca042cbfb0296025c05686bb056645ec04340818d1602a432e879f056607cc042821d012d013e3798005002f036c07d401381aa01ac054855500521abc0098911121e245c41f8b770f963fbc9f98e170f06013c0e3867310661fcc183830f15fa0b7c7bc401380521abc056801702762fec72987950f22025c13883e10e220034566801300b30bd4098811f0b023fec1d6806f02c2063c00e822b045e049200bc59100522a7c35786ad0c860354035855501d203945588903117a005c051800d1c862c1458183f11626089433b882b039e0724126401780d603a413880ad00b21804098811f047e067c01a822b126e01bc17e8ffb05a60f8400b875a80b301ac55889090f96241c3e28903117a03a413880870b8e164406a8bfb0f2a0abc040809707c220c417a805d0a66066457e8059039e069433b82510c75039607482710152001433980e50c0204c408f823f033e17a401a822b045e174403782fd05b23fec07880968057197439280fb054e00aa0b3c6f3000a19740afc7b102b5052e5fd87950f22025c1f0871117b616b40898f9f02be0b1207dc7250cba0362074c00907d221847d3805c81cb1bec37e86f30b222a7c3cb8791010203a411287110286013c07289090a721f2c2d8404f9fde4fcc70b814680930c2c0ed83fb0f2500de708810b0f221e4c3048048805b002442480fb0d2206b2001c1450006480453f802d14f228544a680371302475c29b814918ea23fc03488f70be207f43e5950d194500de53f804f16ee00dc15a404f91da06c43b9403796ee002462f8a3b0bd207a40278a288007051401680f50aaa1aac50b8a85000600dc1e58b770012317c5588a3d0bd207a4020804f145504c611d870304d902fe0d0822f033d013e155811f0e6d00de476814a800725448ea898114ce1dcc47688eb11ea2e9c5db8b77107a2d3c3e28dc527e63fbc1578167028621c401b87650ed2153c19281c900060c1c35b831d08ae3c4c3bf8676806f2fc45a7860f26b900b60a2802c805f2af45a783f50e861e52016c02d14fe1ed4016804f01ea00bc0888039008202fc8ff402f9cd600b602780f5026200b490080370072292c2df88ff18ea1bcc0208043005e28ea01bca6523ae0b0c614402d8262013c07a808d005a069c0d7865d0f621c9406c8937006a00dc04982aa806f260401b41af81ea00b415b817d017a00da0bec20902fa1ea40d7828b0029069e07a804f011a00b496d81a70f6217ac05e81eb8ee60a7c5d38018834f0104081c0bd11fd00b601c89810ee623b4475883d00122d3c15882b70cba1c94153802b0de624dc47f8035020604bc1da93968057069c392865d03d60374015802d006a08fc07183d901910ade4c082b6856326045a092c7029239543d8928c806f1dcc14f8ba70d6e00da0bec2f5026a041c11a840302fa06320f7d0eb28e104c6098920103de06c447f411787de045a0f7c08d048904c607a804f0d1615540468245026202640f78903174e1ae47d942458de6010432e819b8e4a056e375815b0eb60ac40cd402f8cba1c9401780dd006a0aaa01cc54719d6122c59d8039048a0682162c88522c904c635b89810ee623b45bb87830f02053c7f788f50f8a23ac5f88b4f176e1ae449689fb02624fcc0a18875058a19dc3b286470a390b160e4866b06060c9441c4131829e13d40b3860510e238fc09842c391da23ac5bb8b4f056a1ec49914037806e28820f7c0db0a8e171c59d825712a63e2a027c1ef143a285407a86b7141a0b0c4888ba7009d0b0e5048bfb137202ba0f7ca1d142a24c435c86b713e228343d882092266286439a8041009e23b45bb93b70532095c65393f31416053c1da81430586090c0f7404f809e2762161c8ed11d61f8c5a786d10b220c2a03fd1cd00fd03d607a827d80d601d42f68c5f1206225475e805c80ff08a409d807f00f503d613e8a5901ea38c213ec18301ea4cb413e91df18ea285213ec0f5265a09f43b982858c2a23b207ac18300aa0a1452c8a0f12821dcc07a88ed11d62e9c0a28b77169e29847f793f31c2e051c01b85910032288c1f882bb061a089440f8a5a850b01543b988ed16ee41ec0a28a15143a31e402084190d560a14508427584ea008208fc12f126e047a15fc9410f6200dc51142bd857a00dc51242bd8bea168c19042bb8e4a197434f848514890196120822b00c90ae635b89de81eb0f2c07a42b78ee623b45bb82b580822ac2159c6af0d7600a42a380868143473405042ad8e223ac2155c1a1031d0aa6115819e831f063c11f813500290a9e6f782fc854b2174956806d26bd031e0638a5a81170bb41c0808a824b04941c942a38e4a46c20d5c3b508dd02d6418827a815f)) (q (ReplayFast.packedGroup 6 0x53ac012803d14f2070493f894d147623b447588f7006e2ddc5a787cb249234fc72187c309f207f201ec6ab005b00b451e403787d24322012c02500aa1dcc4768b7729061aac8ef9248804b009401e80370d5600b45424037945205b44f3402d877627a402194c8805708ec7ef4025a11a00f41dd801d0082011c47f401d80060e041768c570ede3e9427d8129020a05e4a3f80c8802f180400440038006060c14a4003828a000a008c4030021002e38d879280132ddc3f187810d9e17a413c40078d661ac44fb4003800e08a403580a900161a2c0018669001201d42f680d518be240c484883f0f96045c04b801904c6005c138401980fe01d2004c007045201ac0548003001619540748271051a025c06b82d906ce071408a8c3b010a24ba003c00700aa0094005800700aa1dcc4768009011a000c32a801d003200ac4768b7715621bcc0cd8c750bda4bdc4a08148803323ac5a78055011a195461080170376024c18880190e221f7c3c94019853e23b45bb8ba715621bcc07d8018802f195401b805f046a007a003c0090006002c01d80071e52281a003c003001600240228655002e26043b988eb174e2d3c0038d67053e02bc00cc1490031001e00390691272052451f40178006002c01d8009000e014483480e501e900260048055002e00962818c751439005e004808d001601543b988ed0006195400e8017004a00ae50784191421009602a877311da00745d38003004a00b414f808100560062016c0550ee623ac5f88b4f11da2ddc32a8bdb05ea2a6c03387a91b7a1e1409a8bae804b1dcc4768b77174e23ac3d882bf053e17b415e83d10f09005e47a87c511d62d3c4768b7700aa30844da81a1002a00940b28135053e08fc2f487810f0a3c4c379828318ea283c030801714310026001800b0caa26f401d85b9005a28740888a53079616fc47f87730de623b47568009010a290a016c003001626f432a85b9006a00ec04889810ee623ac5a7802d00b60312016c9810ee623ac5a788ed107a2ddc01680090561024600189bd0caa16e401a8094803f04d4048801f019d025661089b50342034c00a402b812a00ac099823681034ce401592f680cf17b497b92b5128220443028bd70e22042c75881751bf50166083812280a3195405b835a808b053447d8114806f047c39b80bf00a1002e005827d001600dc2818a1d019a31d201bc003001619a402a8045006d014617a87370556005471c8403075901163b988f50f8a23ac5a788ed16ee2d5400186690bda31e43e080950f0a3c4c1418285142e432c7c8806103b607f43f784f7177e156c2b18199282900de3b988f70f9623ac5a788ed107a2ddc507894114b602945588e17153e0f2c0a48f910b2217c40ed81fd0fde02ec14081991a9d00765bb802d02aa002451a4013974e01543b9400b80060074054806b045200a401b80ad000e09c40468045012e002c03d801302d21ca439580f1023e4bec02c404583ee087201bc029045203a4138803700f6030c009c0a3000a004ca634037811a00a411481d1006e028c002800d0c962ac448288fd11a22d3c3678deb0536132c30082f5033e158413b40378e02319c022846d017900ae47688eb16ee2d3c70b802a803b0074058801d000e000c87e803713021dcc4758b4f1302016c0288951142e0524540405b811a016a01bc01d000e43f400180370ee6170c4eb86b313d100de04688eb169e016c03388eb169e23b45bb8ba70016020414f801925fa1ac401b8a16803328649848018810306dc2df92fc80170bd46b385610cb205ec005829080cf11ac2e381c31236263467088570cb21654005860124cd016e0b487110f221e4c30083e1023e0aa40c840518d66280ca6389fa807f00d403740379c2e2a04515802b81da00fc01b8142803b000c046802b003a287450888110e2205a486f401d805626043b988ed107a2ddc001808100120f2c62f8ab1148617a4379806700b601140288063003a14b41c983d9031602aa040c02b13021dcc4758b4f11da2ddc04680030012020404e81bf018649b40a4930881871c045ee804505f9027617a818524da0f8462f8ab10bd21bcc033805b008a09fa040d25f02ee08b2015c08d00060274015828e805b282c96d804325b900ae001808d013a48b4001808d013a00ac01680f5010202742368465017a030c04e846d08ca02f46f882d3010a01ba05ec2fd0cae1c0406c85b900b605fc09580e3077d020663380bd200a23ac5a792670c0202044a7812f006a08fa040c05b008a1a2417e808081eb17ac3a081ea8057000c046809d005602f43b988ed16ee03d452182f518ea2ac42f486f300ce016c02281a1020a10048c840f58006023404e802b01ca0bd45ee80f508da119406182f500b637c408282d300de038c07b40f585ea02f43b988ed16ee03d43798ab081eb016c0228689010307140f1808081cb4b6c49c874111fe05243798a3f008a26c204ec46b0b8e2b9404e894f04923d74037811b046653ca061c94f010b04bc01a82168103018c040804f806a013a040c0bd0aea019c06581a103563322016c00911da1dcc2df8a53149a00b4510404f847601ba015c2db0782002447687730b3a02f47df8f57019617a4833401398062ac2001c145011a000c06a822900d6008407a80130102243c5bb80090272) (ReplayFast.packedGroup 6 0xde01b81090216197c031824a81cf001c07380f0809f02e4096812b0212197c031804e802f474c0208a7914fe29ec8ee80171bd503c605c8131023e034c0788d5f024d041e05c8131023e034c23780f10556097401f406594f204cc53f40398172029401c81070176049403280c3022e387c03784611cbe0e4a099c2a114f5039e00380b901ce04c408f80d300de0eb406180352a4104be11d803501b202c4037404f80da013c130412d81721dba001c2a5000504ae10f80028117022c0014027804e000a094c25b0005049e1098002824b04a4001411baa6a000a08cc1e10005045e0a08002822b1fac001411382a6000a085c6cd000504260fa8002820f4e84001407980f2000a082c13f0005040e105800282030b3c00140e181c2000a044c089000503fe3fa800281f705ac00140f783a6000a07ac101000503c625e800281db1c2400140e9a936000a036c06d0005039e9b9800281cb4fbc00140e3a6be000a06ed2c30005036691e80028183030400140d5a372000a069d09d0005033e6778002819b2e5c00140c59846000a061c0e7000502fe18f8002817b0cac00140bb864e000a05cc2ef000502de1eb80028163079c00140af83ca000a055c1d7000502961c08002813f000c04682ef0cae047c6d8815b03e20684372819e813b355c00140958a2606d2033c06713f5015e996809500ae01f603e809b89361dca04ad32d011a015c03e94470ee603ec47686f31aa900e600181d703a9008e0018007023e00e40018007023e0bbc01184bd08de2e5c5ce8417033e061c37286e704561b7c04a80dc807309943ab8665213a1c0c09340238006001c1da909d0a8a001c08f8703004609b43ac819f0bd21c443008c04800f05140038039009502562e2800280ff1ea456c40398072001c03f93a90123000c0079167179a10540c390e9096d01fe01c8007275200ee0a880028073001c02580390075019e20c89f880774ea400340398072001c0ec80030fd6019a01cc00303da001a016c48b046a0a4a009c0030a8e00e40164007828a01fc003801301364cb46314007800600ec0098007005e19543798709011a136c16a408f81fe000a03fc003000e00ec32a8013005e01fc4de806f01ce00d42ba857108ca16743b988ed16ee023c0ef80791de20ed4329408f80061fd409680c907ca068ca24834503125292040cf7d072901fe017814d13420a8a01dc03b0082004c12c83bb020501f68ef86b7271d00ee0098099000e051400987b1082201f401d80030e4a19746058f9f136a044c8b287f5034242f411e818d02b2032203ec0030e4a01f449b870501ce00d42ba891d1c1a10f44d0822280fb000c03587250cba1ba437581191f8a1fd410182230112081c14489a080d70f1c0014045849e000a017c0030caa424a007c00304120e040074013828a004a016c0b903b9004e0018007005a17ac017801313021dcc47688eb11ee2d545bb8b4f0f96011404d807f0de600ec32a87091d5a424c6e6806b089601bc8e88201027a39545cd83bb077a04cc2938048807726043b988ed16ee026c37988eb169e01fc47b87cb0bd6023400394570e4a1d6c1638e768027000c017802d000e122c06d80130caa2f44352871103e60404110877311d62d3c55e85850d1e290a009d4570026240a017c02d000e00ec03e89810ee623b44758b77169e01fc14c802d00fa26043b988eb169e01fc47a8bb3000e00ec2f58081022200045eb802e810326043b988eb169e01fc4768b77011a001c1228d3e80ff290c9638e5480fb000c003803b005a085404f8109007204da016c003011a001c016807d13021dcc47688eb16aa2ddc5a7809b0de601fca2b865501163ab4849844b1746474425682ad24bd01fe32e872502bd01f6001802d011a001c24580db02021dcc4768b7728ae026c32a8a9b0de609ac0b9402d811a001c24e803b004a26043b988ed11d623d45bb8b4f17661f14016800100fa49d402087831b66053c69f8a43258e28ec9db925f0be20abc38c831c80fb000c32e87250f621e7c6c88f99041e12148b68089096612b42b9406b8e4a05343808c6700fa1a9c256816280c32a744f0402f93021dcc4758abd169e23b45bb8a6d14ca28943b583c320864fcc7a883f51c26051c047402d800e00944c0877311ea2ecc00088eb169e23b45bb803b13de27744f389e312da0f0c9f98f51057620440a1830b13d500968bd8546800f051400380251486140c7578a60804b02340038025005a01ac03086b3005e27e477789f4805f17ac016808d004a01543b988ed11d62ddc5a7809b0b0a390c37980030e221fac5c3844d145a4e9c3ac8659239600ba035c00313021dcc47688eb16ee2d3c04d925f0de61c44389928d0cae1fac0ad4061805a001c012805f0d66018403389d70db627e2033c00303ca54d4a4d91470d12480c0ae8b1d0bfe085a030c00303724b344fa82c118e5001e0128007150a290c0308a3102da27ba030c003040a1cca003c025005a001c2f58061008611ac4c08c670ee623ac5a78e4325190186001802d0d6228cc48f83bb24e6055a003c003004a0814046800713021dcc4758b4f24be1c4438981692519001e0128043000d017e32b803680b71134001405188e6000a022c1a91281010e001891b059e070a01ec00710d900de6b48002804b))) (q (q (ReplayFast.packedGroup 6 0x14e41148d070c1218044b189090f96028c245800d009a23c401184c2801b000411480030432003c04b80d70536012c024871b0169002e00080750bda08a403d813b0032473420e4009828a000400580d7012e08a40018009137a00bc03780170caa00d42ba846501fe0a5c0068005010a09c403b80a711fa34fa006c00301920022005c003019e00260a28001001208a402e80030016025c06f807b0026013a005c009000601140968109006e042c32f823b006a018c036806e80130004138822900ba000c00480ad011a0de41228d4080130004138822900ba000c0048097009643e46a0807b00d603ca004c003000f00ec0484003828a000400580110006001c051800504520034014864b000208a400c83b50011000e0008011000600a407d80ad005600ca005c001000608a4008809f000a003400580b300ea035c2f69384801700040018011005203ec00580ac80230004138801d000208a413883e90776000c01486570e02045402f80ad012e267403b80eb03ee2cac4248711106e0202004c001017201d42f68a9d270a24141f088d100120eaa005c6b50086021a004c2430da1000e0008029045200840048003000e028c002800d000201ec03a85490c860282003c0010035000e00080290042099c00082290016002403d805d004204ec039819901be01a404b80a501ca000c0038131007e0042001c001000601ec01486430bd217c400880a3000a00340c994c71742243c5bb87e3276e025436740118262034c01c4009800209d4000821900ba066400580290042190c004804b01ae0044083801a8023000400182290052028c002800d285e390c9c2814f079a243c48b85f102e21f8c3e588350da210ac14e827a80130004005805d033202e401480210c8608a405280111b1a00540d0802500ea006c02a85ed014600140068257000e1ab49c28009120a182c1f888af121e234431f86cf09d20692012c00100520084870824680470f6c623824080170004138801d0052008400d800b04cd00760008229000a003480a400b800209c4114808d07d20eec010805d0332002c00e807b027601cc5eb8fe7122a245c37987c50f9618f42148539058e1d8a005c0010006017413883e9012e01dc0258e2f1a825324431885f09f21bf42f98d01169e051c0fd826e800f000411480a3001a34aa001c0a9000300040018007017233b2001c1450016008c020800304a64ea463c400380164ea401180410366000400380b90006009401b898111fe1dcc1da88eb01822d3c6af93510bde1ae445d40258002008c001800b275217a40184023801606cc04c800101b6039c07a93a90ee6019c47a86b90f8a477c8eb821a8017000400380b90016195401780af01da03ec08a892f0e1602dc06c8b1d004603e449f40238016000432a80af125e001c076870b01b203ec58e80b7022a00bc01191b501c5008e003800b000203b4379808b011e40144768b770f0202bc38580d90caa24bc06280fb08be03840de803c80170514000802501ea008c005802706fa01f2005c0230082000401280f5001e012c04d88ff0bd20ed4005803d800203d480288ed16ee140c99c806101be4ad2005c001001e001c0de848b001604d403f80628047009400081110f62015c0468022804f0ae44f340258002001c0738003004a012c01380319302026a013c0070002039c012804b0082000c2f48027021e23fc1da8001000e039c012800b026a1ea400180b9011a020c12a854b072614c4719884b04060b4c13440278096000400380b9011a260447f83b5001604d43d480270ae202ec05e8575097208c43b040278002001c085812c801702e423780cd173a08fa000c145008e002c9d4800100a2016c00380c7007a000405c80551e2223b45aa8b770f0a1e041da86f3050e00c400380b901962c742b180270896040a02dc09d000d01462f680c6808f00040058047000e03dc0748659163a016a023c00b00aa000408a80af000e02e480288ed11d62d545bb8b4f021a011c3c283b5017a067408140478016015480288eb169e17b4086403180f202f403180b101c500ae235802b002f030c080894f00a1002e00080f1000d00060a2804703b21dcc47a8bb3000223b45bb8b550016097c2f6825718e61e043618017050606542fa8ca90bee19c40fe4017a9d60764005825f211a511c2f6808d00aa1dcc4768b770f021bcc0118007017202940088d8d02fe060400a400b828a039c0058007211a029407280b901ce01040ec8031130223fc1da80bb018601bc273877311da2ddc12b814f01ba02ac04488eb169e065403880bf29d6005c300839312da0abc3558511276e2752018c0e7288e4234082800b806223b44758b77169e01943558951150a2a04933800b27e64edc1864031a00a00c410841058b8e001c05c80a5002203946c68015011a150c87085350eb205bc387405b823602dc4a7811500b5032632a81150e0202340cd40bf847608e412040b38172359c2b0865902f6018c06480e1129e016c08c80bf0165016e082805b189a085a04fc7010cae36c408a811f013e0aac0d0819f09fe034a086ca6103fe495a07dc0af025204344a780c301b103c60968113020200ae097857480170fc40054025814a00dc6b380fb0476034a001c007009e04240968025167600ac32f80d30005) (ReplayFast.packedGroup 3 0x17b43c088fd169e241c3e2800b0caa003404980d11d9246c475887610622089c029400f8002000c00380090036001403a85ed0f0223f45a789070f8a002c068808d0caa00340498059002900360008003000e002400d800500ea17b43c088fd169e241c3e2800b01a208a432a848b179e4cec388802d0535001e00081450042002403a8003003617b4002812104ae240c47e8907117a22544008b4f0f8a002c0fc805d0332341c31f8601024603bc006808701fa1aec6b284a90cee02b4065811d038a0d5c025800701aa007c246400d8002000c0048145003601d42f6825711fa2d3c48387c5001607e402e81990c7e)) (q (ReplayFast.packedGroup 1 0x2400d800500ea17b43c089070f8a23f45a7800700061954114808d0016003404980110e220a6c0d0800e802300040018007011a002400d800500ea) (ReplayFast.packedGroup 0 0x1450002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458291 : (runProg 6 (evenMask 217) (s2458291,get4 s2458291 0) p2458291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h45 h48 h52 h58 h59 h61 h62 h64 h76 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458291 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z4042,Z926,Z926⟩,Z1571,Z2382⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3665,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1076 6),Z4153,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1769,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,Z1269,(R u70 Z1941 70),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z723 71),Z3958,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1403,(R Z2191 u59 59),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3509,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u52 Z964 52),Z4065,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u32 Z1599 32),(R Z2429 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3719,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1118 7),Z1801,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z580,Z3899,Z580,Z580⟩,Z1309,Z1979,(R Z2828 u56 56)⟩,⟨⟨(R u1 Z795 1),(R Z3980 u76 76),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1460,Z2225,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3568,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1003 u116 116),Z4087,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u65 Z1676 65),Z2488⟩,⟨⟨(R u65 Z402 65),Z3786,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1155 71),(R Z1846 u116 116),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u6 Z638 6),Z3917,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1353,(R u120 Z2040 120),Z2849⟩,⟨⟨(R u65 Z837 65),(R Z3998 u45 45),(R u65 Z837 65),(R u65 Z837 65)⟩,(R u62 Z1488 62),(R u48 Z2241 48),Z3328⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3615,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1043,Z4122,Z1043,Z1043⟩,Z1724,(R u121 Z2529 121)⟩,⟨⟨Z453,Z3835,Z453,Z453⟩,(R u57 Z1229 57),Z1895,Z2738⟩,⟨⟨(R u70 Z679 70),Z3940,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1380 32),(R Z2142 u58 58),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z882,(R Z4021 u76 76),Z882,Z882⟩,Z1534,(R (R Z2325 u105 105) u125 125),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,Z4048,Z933,Z933⟩,Z1576,(R u48 Z2390 48)⟩,⟨⟨(R u71 Z308 71),Z3690,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1091 70),Z4161,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z521 u76 76),Z3879,(R Z521 u76 76),(R Z521 u76 76)⟩,(R Z1292 u58 58),(R u70 Z1949 70),Z2786⟩,⟨⟨(R u71 Z730 71),(R Z3962 u45 45),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1422 u76 76) u96 96),(R Z2196 u59 59),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3517,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z979,Z4070,Z979,Z979⟩,(R (R u32 Z1611 32) u64 64),(R Z2433 u112 112)⟩,⟨⟨Z368,Z3756,Z368,Z368⟩,(R u7 Z1126 7),(R u52 Z1818 52),(R Z2646 u123 123)⟩,⟨⟨Z610,(R Z3903 u76 76),Z610,Z610⟩,(R Z1319 u122 122),(R u71 Z1994 71),(R u120 Z2835 120)⟩,⟨⟨(R u1 Z806 1),Z3984,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1475,(R u48 Z2229 48),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3574,Z161,Z161⟩,⟨Z1019,(R Z4104 u45 45),Z1019,Z1019⟩,(R Z1687 u105 105),(R u57 Z2497 57)⟩,⟨⟨(R Z417 u105 105),Z3793,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u32 Z1168 32),(R Z1851 u116 116),Z2707⟩,⟨⟨(R u6 Z648 6),(R Z3921 u45 45),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1360,(R u57 Z2067 57),(R u120 Z2888 120)⟩,⟨⟨Z854,Z4004,Z854,Z854⟩,(R u32 Z1493 32),Z2252,Z3337⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3619,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z4127,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,Z2541⟩,⟨⟨(R Z468 u76 76),Z3854,(R Z468 u76 76),(R Z468 u76 76)⟩,(R u57 Z1235 57),(R u6 Z1909 6),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z691 7),(R Z3944 u76 76),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1384,Z2158,(R u57 Z2928 57)⟩,⟨⟨Z892,(R Z4026 u76 76),Z892,Z892⟩,(R u32 Z1538 32),Z2329,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z942,Z4053,Z942,Z942⟩,(R Z1582 u96 96),(R Z2408 u45 45)⟩,⟨⟨(R u71 Z312 71),Z3707,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1099 70),Z1786,(R u52 Z2601 52)⟩,⟨⟨Z528,Z3883,Z528,Z528⟩,Z1296,Z1958,Z2806⟩,⟨⟨(R u48 Z746 48),Z3968,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1428,Z2214,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3545,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z988,Z4076,Z988,Z988⟩,(R u1 Z1644 1),(R u48 Z2442 48)⟩,⟨⟨(R u1 Z377 1),Z3760,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1139 71),Z1829,(R u52 Z2655 52)⟩,⟨⟨Z618,Z3907,Z618,Z618⟩,(R Z1344 u59 59),(R u71 Z2002 71),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z821 65),Z3988,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1479 u125 125),Z2233,Z3318⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3579,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1028 u5 5),Z4110,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1701,(R u57 Z2505 57)⟩,⟨⟨Z433,Z3806,Z433,Z433⟩,(R u120 Z1196 120),Z1880,(R Z2722 u61 61)⟩,⟨⟨Z656,Z3927,Z656,Z656⟩,(R Z1372 u123 123),(R u57 Z2080 57),(R u120 Z2895 120)⟩,⟨⟨Z866,Z4010,Z866,Z866⟩,(R u62 Z1499 62),(R (R Z2272 u76 76) u112 112),Z3352⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3635,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1060 6),(R Z4134 u45 45),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1742,(R u52 Z2553 52)⟩,⟨⟨Z480,Z3861,Z480,Z480⟩,(R u121 Z1251 121),(R u6 Z1920 6),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3948,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1388 32),(R (R Z2166 u105 105) u122 122),Z3052⟩,⟨⟨Z897,Z4032,Z897,Z897⟩,(R u32 Z1543 32),(R u62 (R u48 Z2343 48) 62),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z4058,Z951,Z951⟩,(R u32 Z1588 32),Z2422⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3713,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1105,Z1797,Z2633⟩,⟨⟨Z550,Z3895,Z550,Z550⟩,Z1301,(R u7 Z1968 7),Z2820⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3974,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R Z1452 u61 61),(R Z2221 u123 123),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3559,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z999 u116 116),(R Z4081 u45 45),(R Z999 u116 116),(R Z999 u116 116)⟩,(R u1 Z1656 1),(R (R u48 Z2458 48) u64 64)⟩,⟨⟨(R u1 Z386 1),Z3775,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1148 71),Z1836,(R u52 Z2662 52)⟩,⟨⟨(R Z627 u69 69),Z3911,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1348 u59 59),Z2011,Z2844⟩,⟨⟨(R u65 Z830 65),Z3994,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1483 32),Z2237,Z3322⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3596,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1035,Z4116,Z1035,Z1035⟩,Z1716,(R u121 Z2522 121)⟩,⟨⟨Z442,Z3823,Z442,Z442⟩,(R u57 Z1220 57),Z1886,Z2730⟩,⟨⟨(R u70 Z670 70),Z3933,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1376 32),Z2124,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z875,(R Z4016 u76 76),Z875,Z875⟩,(R (R Z1529 u96 96) u126 126),Z2306,Z3375⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3654,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1069 6),Z4147,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1751,Z2573⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,(R u121 Z1258 121),(R u6 Z1925 6),(R u62 Z2762 62)⟩,⟨⟨(R u7 Z706 7),Z3952,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1392 32),Z2170,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z913,Z4037,Z913,Z913⟩,Z1550,Z2360,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3437,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z928,Z4043,Z928,Z928⟩,Z1572,(R u48 Z2387 48)⟩,⟨⟨(R u71 Z301 71),Z3670,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1077 6),Z4155,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1774,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z513,Z3876,Z513,Z513⟩,Z1274,(R u70 Z1944 70),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z726 71),Z3959,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1405,(R Z2193 u59 59),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨Z35,Z3510,Z35,Z35⟩,⟨(R u52 Z970 52),Z4066,(R u52 Z970 52),(R u52 Z970 52)⟩,(R u32 Z1608 32),(R Z2430 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3721,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1120 7),(R u52 Z1802 52),(R Z2643 u116 116)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3900,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1312,(R u71 Z1988 71),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z798 1),Z3981,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1466,Z2226,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3569,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,Z4089,Z1004,Z1004⟩,(R u65 Z1679 65),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z405 65),Z3787,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1156 71),(R Z1848 u116 116),Z2700⟩,⟨⟨(R u6 Z642 6),Z3918,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1354,(R u120 Z2043 120),Z2850⟩,⟨⟨Z840,Z4001,Z840,Z840⟩,(R u62 Z1490 62),(R u48 Z2242 48),Z3331⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3616,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1045,(R Z4123 u45 45),Z1045,Z1045⟩,Z1725,(R u121 Z2531 121)⟩,⟨⟨Z454,Z3837,Z454,Z454⟩,(R u57 Z1231 57),(R Z1900 u69 69),Z2739⟩,⟨⟨Z682,Z3941,Z682,Z682⟩,(R u32 Z1381 32),(R Z2143 u58 58),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z884,(R Z4022 u76 76),Z884,Z884⟩,(R u32 Z1535 32),(R Z2326 u125 125),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3445,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z4049,Z935,Z935⟩,Z1578,(R u48 Z2392 48)⟩,⟨⟨(R u71 Z309 71),Z3696,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1093 70),Z4166,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,Z2594⟩,⟨⟨(R Z522 u76 76),Z3880,(R Z522 u76 76),(R Z522 u76 76)⟩,(R Z1293 u58 58),(R u70 Z1950 70),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z732 71),Z3965,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1424 u76 76) u96 96),Z2201,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3519,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z980,Z4071,Z980,Z980⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2436 48)⟩,⟨⟨(R u1 Z370 1),Z3757,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1127 7),Z1821,(R u52 Z2649 52)⟩,⟨⟨Z612,(R Z3904 u76 76),Z612,Z612⟩,(R Z1320 u122 122),(R u71 Z1997 71),(R u120 Z2836 120)⟩,⟨⟨(R u1 Z809 1),Z3985,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1476 u125 125),(R u48 Z2230 48),(R u120 Z3295 120)⟩⟩,⟨⟨⟨Z164,Z3575,Z164,Z164⟩,⟨Z1022,Z4106,Z1022,Z1022⟩,Z1693,(R u57 Z2499 57)⟩,⟨⟨Z421,Z3794,Z421,Z421⟩,(R u32 Z1174 32),Z1852,Z2710⟩,⟨⟨(R u6 Z650 6),(R Z3922 u45 45),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1365,(R u57 Z2072 57),(R u120 Z2889 120)⟩,⟨⟨Z856,Z4005,Z856,Z856⟩,(R u62 (R u32 Z1494 32) 62),Z2257,Z3339⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3620,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1055 u69 69),Z4129,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1733,(R u52 Z2545 52)⟩,⟨⟨(R Z469 u76 76),Z3858,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1237,(R u6 Z1912 6),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3945,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1385,Z2161,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z894,(R Z4027 u76 76),Z894,Z894⟩,(R u32 Z1539 32),(R u48 Z2340 48),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3481,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,(R Z4054 u45 45),Z945,Z945⟩,(R Z1583 u96 96),Z2419⟩,⟨⟨(R u71 Z313 71),Z3708,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),Z1789,Z2607⟩,⟨⟨Z533,Z3884,Z533,Z533⟩,Z1297,(R u7 Z1962 7),Z2817⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3969,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1449,(R (R Z2217 u105 105) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3546,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z989,Z4078,Z989,Z989⟩,(R u1 Z1647 1),(R u48 Z2444 48)⟩,⟨⟨(R u1 Z379 1),Z3762,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1142 71),Z1830,(R u52 Z2656 52)⟩,⟨⟨Z619,Z3908,Z619,Z619⟩,(R Z1345 u59 59),(R u71 Z2003 71),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z824 65),Z3991,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1480 u125 125),(R u48 Z2234 48),Z3319⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3589,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1031,Z4112,Z1031,Z1031⟩,Z1707,(R u57 Z2506 57)⟩,⟨⟨Z434,Z3816,Z434,Z434⟩,(R u120 Z1202 120),Z1881,(R Z2725 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3928,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1373 u123 123),(R Z2086 u45 45),(R u120 Z2899 120)⟩,⟨⟨Z868,Z4013,Z868,Z868⟩,(R u62 Z1500 62),(R (R Z2274 u76 76) u112 112),Z3353⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3641,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1063 6),(R Z4135 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1744,(R u52 Z2554 52)⟩,⟨⟨Z481,Z3862,Z481,Z481⟩,(R u121 Z1252 121),(R u6 Z1921 6),Z2753⟩,⟨⟨(R u7 Z701 7),Z3949,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,(R (R Z2167 u105 105) u122 122),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z898,Z4033,Z898,Z898⟩,(R u32 Z1544 32),(R u62 (R u48 Z2345 48) 62),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z4060,Z952,Z952⟩,(R u32 Z1589 32),Z2424⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3715,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1110,Z1798,Z2636⟩,⟨⟨Z551,Z3896,Z551,Z551⟩,Z1303,(R u7 Z1973 7),Z2821⟩,⟨⟨(R (R (R Z790 u76 76) u96 96) u112 112),Z3977,(R (R (R Z790 u76 76) u96 96) u112 112),(R (R (R Z790 u76 76) u96 96) u112 112)⟩,(R Z1453 u61 61),(R (R Z2222 u105 105) u123 123),Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3563,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1000 u116 116),Z4083,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1661,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z391,Z3776,Z391,Z391⟩,(R u71 Z1150 71),Z1838,(R u52 Z2663 52)⟩,⟨⟨(R Z628 u69 69),Z3912,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1349,(R u48 Z2016 48),Z2845⟩,⟨⟨(R u65 Z832 65),Z3995,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u62 (R u32 Z1485 32) 62),Z2238,Z3323⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3610,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1037,Z4117,Z1037,Z1037⟩,Z1718,(R u121 Z2523 121)⟩,⟨⟨Z443,Z3824,Z443,Z443⟩,(R u57 Z1223 57),Z1889,Z2732⟩,⟨⟨(R u70 Z674 70),Z3934,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1377,(R Z2138 u58 58),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z876,(R Z4017 u76 76),Z876,Z876⟩,(R (R Z1530 u96 96) u126 126),Z2311,Z3376⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3656,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1071 6),Z4148,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1754,Z2574⟩,⟨⟨Z495,Z3868,Z495,Z495⟩,(R u121 Z1260 121),(R u70 Z1935 70),(R u62 Z2770 62)⟩,⟨⟨Z709,Z3955,Z709,Z709⟩,(R u32 Z1393 32),Z2183,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z916,Z4038,Z916,Z916⟩,Z1552,Z2362,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3439,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z929,Z4045,Z929,Z929⟩,Z1573,(R u48 Z2388 48)⟩,⟨⟨(R u71 Z302 71),Z3683,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1086 70),Z4157,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z516,Z3877,Z516,Z516⟩,Z1286,(R u70 Z1946 70),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z727 71),Z3960,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1410,(R Z2194 u59 59),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3512,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z972,Z4067,Z972,Z972⟩,(R (R u32 Z1609 32) u64 64),(R Z2431 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3722,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1122 7),(R u52 Z1805 52),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z607,Z3901,Z607,Z607⟩,(R Z1317 u122 122),(R u71 Z1991 71),(R u120 Z2833 120)⟩,⟨⟨(R u1 Z802 1),Z3982,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1468,Z2227,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3570,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1008,Z4102,Z1008,Z1008⟩,(R u65 Z1682 65),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z408 65),Z3789,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1158,(R Z1849 u116 116),Z2701⟩,⟨⟨(R u6 Z644 6),Z3919,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1356,(R u120 Z2049 120),Z2858⟩,⟨⟨Z845,Z4002,Z845,Z845⟩,(R u62 Z1491 62),Z2243,Z3333⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3617,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1048,Z4125,Z1048,Z1048⟩,Z1727,(R u121 Z2532 121)⟩,⟨⟨Z457,Z3840,Z457,Z457⟩,(R u57 Z1232 57),(R Z1901 u69 69),Z2742⟩,⟨⟨Z686,Z3942,Z686,Z686⟩,(R u32 Z1382 32),Z2154,(R u57 Z2926 57)⟩,⟨⟨Z886,(R (R Z4023 u45 45) u76 76),Z886,Z886⟩,(R u32 Z1536 32),(R (R Z2327 u105 105) u125 125),Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3446,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z937,Z4051,Z937,Z937⟩,Z1579,Z2399⟩,⟨⟨(R u71 Z310 71),Z3697,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1095 70),Z1783,(R u52 Z2597 52)⟩,⟨⟨(R Z524 u76 76),Z3881,(R Z524 u76 76),(R Z524 u76 76)⟩,(R Z1294 u58 58),(R u70 Z1951 70),(R u120 Z2792 120)⟩,⟨⟨Z735,Z3966,Z735,Z735⟩,(R (R Z1426 u76 76) u96 96),Z2203,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3522,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z982,Z4072,Z982,Z982⟩,(R (R u32 Z1613 32) u64 64),(R u48 Z2437 48)⟩,⟨⟨(R u1 Z373 1),Z3758,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1129 7),Z1826,(R u52 Z2650 52)⟩,⟨⟨Z613,Z3905,Z613,Z613⟩,(R Z1321 u122 122),(R u71 Z1999 71),(R u120 Z2837 120)⟩,⟨⟨(R u1 Z811 1),Z3986,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1477 u125 125),Z2231,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3577,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1025 u5 5),Z4107,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1695,(R u57 Z2502 57)⟩,⟨⟨Z424,Z3801,Z424,Z424⟩,(R Z1186 u56 56),Z1864,Z2713⟩,⟨⟨(R u6 Z651 6),Z3925,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1370 u123 123),(R u57 Z2074 57),(R u120 Z2893 120)⟩,⟨⟨Z860,Z4006,Z860,Z860⟩,(R u62 (R u32 Z1496 32) 62),Z2263,Z3341⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3629,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1056 u69 69),Z4131,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1736,Z2547⟩,⟨⟨(R Z473 u76 76),Z3859,(R Z473 u76 76),(R Z473 u76 76)⟩,(R u121 Z1246 121),(R u6 Z1914 6),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3946,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1386 32),(R (R Z2164 u105 105) u122 122),(R u121 Z2943 121)⟩,⟨⟨Z895,(R Z4029 u76 76),Z895,Z895⟩,(R u32 Z1540 32),(R u62 (R u48 Z2341 48) 62),Z3405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3483,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z947,Z4056,Z947,Z947⟩,(R Z1584 u96 96),Z2420⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3710,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1102 70),Z1794,(R Z2620 u59 59)⟩,⟨⟨Z534,Z3885,Z534,Z534⟩,Z1298,(R u7 Z1965 7),Z2818⟩,⟨⟨(R u32 Z751 32),Z3970,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1450 u61 61),(R (R Z2219 u105 105) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z88,Z3550,Z88,Z88⟩,⟨Z991,Z4079,Z991,Z991⟩,(R u1 Z1649 1),(R u48 Z2448 48)⟩,⟨⟨(R u1 Z382 1),Z3763,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1144 71),Z1832,(R u52 Z2657 52)⟩,⟨⟨Z622,Z3909,Z622,Z622⟩,(R Z1346 u59 59),(R u71 Z2004 71),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z826 65),Z3992,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1481,(R u48 Z2235 48),Z3320⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3591,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,Z4113,Z1032,Z1032⟩,Z1710,(R u121 Z2516 121)⟩,⟨⟨Z437,Z3817,Z437,Z437⟩,(R Z1210 u96 96),Z1883,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3929,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1374 u123 123),Z2117,(R u120 Z2900 120)⟩,⟨⟨Z871,Z4014,Z871,Z871⟩,Z1512,(R (R Z2275 u76 76) u112 112),Z3372⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3642,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1065 6),(R Z4137 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1746,(R u52 Z2557 52)⟩,⟨⟨Z484,Z3863,Z484,Z484⟩,(R u121 Z1255 121),(R u6 Z1923 6),(R u62 Z2758 62)⟩,⟨⟨(R u7 Z703 7),Z3950,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,(R (R Z2168 u105 105) u122 122),Z3097⟩,⟨⟨Z900,Z4034,Z900,Z900⟩,Z1547,(R u62 Z2346 62),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3498,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z958 52),Z4062,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u32 Z1590 32),Z2425⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3716,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1113 7),Z1799,Z2639⟩,⟨⟨Z552,Z3897,Z552,Z552⟩,Z1306,(R u7 Z1977 7),Z2823⟩,⟨⟨(R (R (R Z791 u76 76) u96 96) u112 112),Z3978,(R (R (R Z791 u76 76) u96 96) u112 112),(R (R (R Z791 u76 76) u96 96) u112 112)⟩,Z1456,Z2223,Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3564,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1001 u116 116),Z4084,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u65 Z1670 65),(R (R u48 Z2460 48) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3778,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),Z1840,(R u52 Z2667 52)⟩,⟨⟨Z633,Z3915,Z633,Z633⟩,Z1350,(R u48 Z2022 48),Z2846⟩,⟨⟨(R u65 Z834 65),Z3996,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1486,Z2239,Z3325⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3613,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1039,Z4118,Z1039,Z1039⟩,Z1721,(R u121 Z2525 121)⟩,⟨⟨Z446,Z3830,Z446,Z446⟩,(R u57 Z1225 57),Z1890,Z2733⟩,⟨⟨(R u70 Z676 70),Z3937,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1378,(R Z2140 u58 58),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z878,(R Z4018 u76 76),Z878,Z878⟩,(R (R Z1531 u96 96) u126 126),Z2317,Z3378⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3660,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1073 6),Z4150,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1760,Z2577⟩,⟨⟨Z496,Z3873,Z496,Z496⟩,(R u121 Z1261 121),(R u70 Z1938 70),(R u62 Z2771 62)⟩,⟨⟨(R u71 Z717 71),Z3956,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1394 32),Z2185,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z921,(R Z4039 u45 45),Z921,Z921⟩,Z1553,(R (R Z2379 u112 112) u126 126),Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3441,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z931,Z4047,Z931,Z931⟩,Z1575,(R u48 Z2389 48)⟩,⟨⟨(R u71 Z303 71),Z3689,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1089 70),Z4159,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,(R Z2592 u122 122)⟩,⟨⟨Z519,Z3878,Z519,Z519⟩,(R Z1291 u58 58),(R u70 Z1947 70),Z2785⟩,⟨⟨(R u71 Z729 71),(R Z3961 u45 45),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1416,(R Z2195 u59 59),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3514,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z978,(R Z4068 u45 45),Z978,Z978⟩,(R (R u32 Z1610 32) u64 64),(R Z2432 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3724,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1124 7),(R u52 Z1811 52),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z609,Z3902,Z609,Z609⟩,(R Z1318 u122 122),(R u71 Z1993 71),(R u120 Z2834 120)⟩,⟨⟨(R u1 Z804 1),Z3983,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1471,(R u48 Z2228 48),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z141,Z3572,Z141,Z141⟩,⟨Z1013,Z4103,Z1013,Z1013⟩,(R u65 Z1685 65),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z411 65),Z3792,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1163,(R Z1850 u116 116),Z2704⟩,⟨⟨(R u6 Z647 6),Z3920,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1359,(R Z2059 u112 112),(R u120 Z2887 120)⟩,⟨⟨Z847,Z4003,Z847,Z847⟩,(R u32 Z1492 32),Z2251,Z3335⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3618,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1051 u69 69),Z4126,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1730,Z2537⟩,⟨⟨Z466,Z3841,Z466,Z466⟩,(R u57 Z1234 57),Z1905,Z2745⟩,⟨⟨(R u7 Z688 7),(R Z3943 u76 76),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1383,Z2156,(R u57 Z2927 57)⟩,⟨⟨Z889,(R Z4025 u76 76),Z889,Z889⟩,(R u32 Z1537 32),(R (R Z2328 u105 105) u125 125),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z939,Z4052,Z939,Z939⟩,(R Z1581 u96 96),Z2401⟩,⟨⟨(R u71 Z311 71),Z3701,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),Z1784,(R u52 Z2600 52)⟩,⟨⟨(R Z525 u76 76),Z3882,(R Z525 u76 76),(R Z525 u76 76)⟩,(R Z1295 u58 58),Z1952,(R Z2804 u126 126)⟩,⟨⟨(R u32 Z745 32),Z3967,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1427 u76 76) u96 96),Z2205,Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3524,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z985,Z4074,Z985,Z985⟩,Z1640,(R u48 Z2439 48)⟩,⟨⟨(R u1 Z376 1),Z3759,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1130 7),Z1827,(R u52 Z2651 52)⟩,⟨⟨Z616,Z3906,Z616,Z616⟩,Z1322,(R u71 Z2000 71),(R u120 Z2838 120)⟩,⟨⟨Z814,Z3987,Z814,Z814⟩,(R Z1478 u125 125),Z2232,Z3317⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3578,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1027 u5 5),Z4108,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1698,(R u57 Z2503 57)⟩,⟨⟨Z431,Z3803,Z431,Z431⟩,(R u120 Z1193 120),(R (R Z1874 u5 5) u45 45),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3926,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1371 u123 123),(R u57 Z2078 57),(R u120 Z2894 120)⟩,⟨⟨Z863,Z4009,Z863,Z863⟩,(R u62 (R u32 Z1497 32) 62),(R (R Z2271 u76 76) u112 112),Z3351⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3632,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,(R Z4133 u45 45),Z1057,Z1057⟩,Z1741,Z2548⟩,⟨⟨Z474,Z3860,Z474,Z474⟩,(R u121 Z1249 121),(R u6 Z1918 6),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3947,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1387 32),(R Z2165 u105 105),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z896,(R Z4031 u76 76),Z896,Z896⟩,(R u32 Z1541 32),(R u48 Z2342 48),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z950,Z4057,Z950,Z950⟩,(R Z1585 u96 96),Z2421⟩,⟨⟨Z315,Z3712,Z315,Z315⟩,(R u70 Z1103 70),Z1795,Z2632⟩,⟨⟨Z537,Z3886,Z537,Z537⟩,Z1300,(R u7 Z1967 7),Z2819⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3973,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1451 u61 61),(R (R Z2220 u105 105) u123 123),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3553,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z998,Z4080,Z998,Z998⟩,(R u1 Z1655 1),(R (R u48 Z2456 48) u64 64)⟩,⟨⟨(R u1 Z383 1),Z3764,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1146 71),Z1834,(R u52 Z2661 52)⟩,⟨⟨Z625,Z3910,Z625,Z625⟩,(R Z1347 u59 59),Z2005,Z2843⟩,⟨⟨(R u65 Z828 65),Z3993,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1482 32),(R u48 Z2236 48),Z3321⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3593,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1034,(R Z4114 u45 45),Z1034,Z1034⟩,Z1715,(R u121 Z2519 121)⟩,⟨⟨Z440,Z3820,Z440,Z440⟩,Z1216,Z1884,Z2729⟩,⟨⟨(R u70 Z668 70),Z3930,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1375,Z2121,(R u120 Z2901 120)⟩,⟨⟨Z873,(R Z4015 u76 76),Z873,Z873⟩,Z1513,Z2304,Z3373⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3651,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1067 6),(R Z4139 u45 45),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1748,(R Z2566 u58 58)⟩,⟨⟨Z490,Z3864,Z490,Z490⟩,(R u121 Z1257 121),(R u6 Z1924 6),(R u62 Z2761 62)⟩,⟨⟨(R u7 Z704 7),Z3951,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,(R Z2169 u122 122),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z907,Z4036,Z907,Z907⟩,Z1549,(R u62 Z2348 62),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3508,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z963,Z4063,Z963,Z963⟩,(R u32 Z1593 32),Z2427⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3718,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1116 7),Z1800,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z553,Z3898,Z553,Z553⟩,Z1307,(R u7 Z1978 7),Z2824⟩,⟨⟨Z792,(R Z3979 u76 76),Z792,Z792⟩,Z1457,(R u48 Z2224 48),Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3566,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1002 u116 116),Z4085,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u65 Z1673 65),(R (R u48 Z2461 48) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3780,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),Z1843,(R (R u52 Z2672 52) u56 56)⟩,⟨⟨(R u6 Z635 6),Z3916,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1351,(R Z2034 u56 56),Z2847⟩,⟨⟨(R u65 Z835 65),(R Z3997 u45 45),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1487,(R u48 Z2240 48),Z3327⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3614,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1041,Z4120,Z1041,Z1041⟩,Z1722,(R u121 Z2528 121)⟩,⟨⟨Z447,Z3833,Z447,Z447⟩,(R u57 Z1226 57),Z1892,Z2736⟩,⟨⟨(R u70 Z677 70),Z3938,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1379,(R Z2141 u58 58),(R u120 Z2909 120)⟩,⟨⟨Z880,(R Z4020 u76 76),Z880,Z880⟩,(R (R Z1533 u96 96) u126 126),(R (R Z2323 u105 105) u125 125),Z3380⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3661,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1074 6),Z4152,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1763,Z2586⟩,⟨⟨Z500,Z3874,Z500,Z500⟩,Z1263,(R u70 Z1940 70),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z720 71),Z3957,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1395,Z2188,(R u62 Z3178 62)⟩,⟨⟨Z925,Z4041,Z925,Z925⟩,Z1560,(R (R Z2381 u112 112) u126 126),Z3433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458291 ok2458291)
