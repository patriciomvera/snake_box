import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2462287 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16175194349) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 1187973) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672799) (lf 68725718556749)) (node (node (lf 1695919) (lf 3293443) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 12215001142) (lf 4228243495) (lf 4228243495)) (lf 1017924579749298371) (lf 8634112179769926238370)) (node (node (lf 1269787) (lf 3359031) (lf 1269787) (lf 1269787)) (node (lf 846777897163571348) (lf 125357211287616) (lf 846777897163571348) (lf 846777897163571348)) (lf 5167996997) (lf 1908965)) (node (node (lf 14966579355) (lf 3514795) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 51132995625029) (lf 139104396091597))) (node (node (node (lf 1597587) (lf 206716307046456) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 15301910628) (lf 58827831894059) (lf 58827831894059)) (lf 140200551866543) (lf 6376087583)) (node (node (lf 5570256915) (lf 3211535) (lf 5570256915) (lf 5570256915)) (node (lf 11215908654132681342992) (lf 15704662122) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 8412670172895966150788) (lf 130307766132933)) (node (node (lf 102815008776339) (lf 3309887) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642841239) (lf 119861129461846) (lf 105015642841239) (lf 105015642841239)) (lf 14832738501) (lf 13355938164155175485482)) (node (node (lf 2885984291) (lf 3539307) (lf 2885984291) (lf 2885984291)) (lf 35738221977645) (lf 122609976533143) (lf 62129856897103))) (node (node (node (lf 1630343) (lf 210015244632158) (lf 1630343) (lf 1630343)) (node (lf 1053937981860438178) (lf 1187975) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 35738221944865) (lf 1004422578034032798)) (node (node (lf 14295408787) (lf 3244315) (lf 14295408787) (lf 14295408787)) (node (lf 3557187603) (lf 126455917625396) (lf 3557187603) (lf 3557187603)) (lf 8486466157489704943750) (lf 13208364209916567142438)) (node (node (lf 6241361941) (lf 3342663) (lf 6241361941) (lf 6241361941)) (node (lf 12416639157) (lf 128658162139236) (lf 12416639157) (lf 12416639157)) (lf 14027448519) (lf 1941613)) (node (node (lf 8338730055520019054755) (lf 3506547) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021045) (lf 51133398212635) (lf 132507192090799))) (node (node (node (lf 253969) (lf 16980582641) (lf 253969) (lf 253969)) (node (lf 15906218155) (lf 15301927012) (lf 15906218155) (lf 15906218155)) (lf 1597507) (lf 6778806339)) (node (node (lf 12282224791) (lf 3260711) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 138550679928886) (lf 1482805) (lf 1482805)) (lf 12175256455500821782594) (lf 66528037642343)) (node (node (lf 2214846487) (lf 3424597) (lf 2214846487) (lf 2214846487)) (node (lf 2039993) (lf 139654083887216) (lf 2039993) (lf 2039993)) (lf 16174948559) (lf 68726792429613)) (node (node (lf 8412526040113556504708) (lf 3473789) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564735) (lf 120960977551514) (lf 9372026984762365821102)))) (node (node (node (node (lf 548871) (lf 16175177961) (lf 548871) (lf 548871)) (node (lf 15637733541) (lf 12214902838) (lf 15637733541) (lf 15637733541)) (lf 106115691405495) (lf 121510733455517)) (node (node (lf 663569) (lf 3449251) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 12886089792) (lf 12819243183) (lf 12819243183)) (lf 55531042086981) (lf 55531981545509)) (node (node (lf 50029725442067) (lf 3522871) (lf 50029725442067) (lf 50029725442067)) (node (lf 1499191) (lf 136352327729216) (lf 1499191) (lf 1499191)) (lf 7315529805) (lf 2040041)) (node (node (lf 8191210140627843104918) (lf 3457381) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 5704818709) (lf 9298240007368016167116))) (node (node (node (lf 172037) (lf 208915598770268) (lf 172037) (lf 172037)) (node (lf 10994736881380318609451) (lf 15704563818) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7084410014100092207262) (lf 69825364451415)) (node (node (lf 12013707411) (lf 3326223) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 16644186232) (lf 132503030849709) (lf 132503030849709)) (lf 56630687948871) (lf 1062977070778040484)) (node (node (lf 837756402579759250) (lf 3440961) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855785096552530070) (lf 131955757547606) (lf 855785096552530070) (lf 855785096552530070)) (lf 1695823) (lf 130307900334251)) (node (node (lf 3422871587) (lf 3211631) (lf 3422871587) (lf 3422871587)) (lf 68723839311901) (lf 122060220711062) (lf 69826438324327))) (node (node (node (lf 368645) (lf 1720444884026638398) (lf 368645) (lf 368645)) (node (lf 3020251173) (lf 12214919222) (lf 3020251173) (lf 3020251173)) (lf 11806208975238511067168) (lf 778333)) (node (node (lf 14295474325) (lf 3277089) (lf 14295474325) (lf 14295474325)) (node (lf 3959840803) (lf 138550545711156) (lf 3959840803) (lf 3959840803)) (lf 15638077637) (lf 131407143526599)) (node (node (lf 10537361557) (lf 3293515) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184567) (lf 139653278580836) (lf 136902151184567) (lf 136902151184567)) (lf 14966972619) (lf 62129722712109)) (node (node (lf 10773132750418740527108) (lf 3408249) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 106115557138589) (lf 104575551798932480008470554) (lf 140203907735759))) (node (node (node (lf 647175) (lf 139654890193136) (lf 647175) (lf 647175)) (node (lf 12684992677) (lf 15704580202) (lf 12684992677) (lf 12684992677)) (lf 6644342851) (lf 6913024035)) (node (node (lf 118208171532435) (lf 3244331) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286629) (lf 117660227125306) (lf 33538930286629) (lf 33538930286629)) (lf 120410282221763) (lf 136904835916005)) (node (node (lf 4228112411) (lf 3473751) (lf 4228112411) (lf 4228112411)) (lf 33539064422427) (lf 6107603027) (lf 132507057873125)) (node (node (lf 56628540203047) (lf 3383707) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956091) (lf 6241869901) (lf 62129856946281)))) (node (node (node (node (lf 9518817198302440767492) (lf 811091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1044936280432230564) (lf 12885991488) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 106115691372719) (lf 139103053717661)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 14362484822) (lf 16040452267) (lf 16040452267)) (lf 14295802051) (lf 13134568226422340206628)) (node (node (lf 10404224882845128286226) (lf 3440955) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638307581975) (lf 119860995244116) (lf 34638307581975) (lf 34638307581975)) (lf 100344827939109294114947140) (lf 59930565173291)) (node (node (lf 4362346525) (lf 3424615) (lf 4362346525) (lf 4362346525)) (lf 35738222026805) (lf 14765695124) (lf 9298226494919463764140))) (node (node (node (lf 1351813) (lf 1711436585126035516) (lf 1351813) (lf 1351813)) (node (lf 102815948431523) (lf 16644087928) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588483047582) (lf 122610245099727)) (node (node (lf 801725406134829203) (lf 3195157) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 16174686381) (lf 17046839422) (lf 16174686381) (lf 16174686381)) (lf 14430036163) (lf 1892455)) (node (node (lf 2214830107) (lf 3178821) (lf 2214830107) (lf 2214830107)) (node (lf 1515577) (lf 125358956118106) (lf 1515577) (lf 1515577)) (lf 7449747535) (lf 131407411765419)) (node (node (lf 11476967587) (lf 3408241) (lf 11476967587) (lf 11476967587)) (lf 95509714830349899919622172) (lf 991319) (lf 69826438324271))) (node (node (node (lf 9887797121271134814212) (lf 140203773386943) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094042157) (lf 12886007872) (lf 4094042157) (lf 4094042157)) (lf 12953575601) (lf 6376005665)) (node (node (lf 1237015) (lf 3178789) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 116560447045686) (lf 12148170915) (lf 12148170915)) (lf 15570878660) (lf 1071984270166999238)) (node (node (lf 12684894365) (lf 3178833) (lf 12684894365) (lf 12684894365)) (node (lf 12953526453) (lf 138553901154406) (lf 12953526453) (lf 12953526453)) (lf 16040845519) (lf 68726792478797)) (node (node (lf 15369281699) (lf 3506553) (lf 15369281699) (lf 15369281699)) (lf 139100905971885) (lf 12765570287405265141786) (lf 131407411994799))) (node (node (node (lf 1302673) (lf 139654621692096) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 16644104312) (lf 1433647) (lf 1433647)) (lf 5570650179) (lf 15772459235)) (node (node (lf 10805764245) (lf 3211569) (lf 10805764245) (lf 10805764245)) (node (lf 11363464596172608782356) (lf 128655343566906) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509461699) (lf 16175145191)) (node (node (lf 6375858207) (lf 3391835) (lf 6375858207) (lf 6375858207)) (lf 11584834534455803985946) (lf 5839151171) (lf 139104127639781)) (node (node (lf 12282290339) (lf 3506559) (lf 12282290339) (lf 12282290339)) (lf 69823350956079) (lf 68725718605909) (lf 62129722695729)))) (node (node (node (node (lf 1204359) (lf 1859763) (lf 1204359) (lf 1204359)) (node (lf 127555698294948) (lf 14362386518) (lf 127555698294948) (lf 127555698294948)) (lf 140200686117023) (lf 1826911)) (node (node (lf 5570207763) (lf 3260685) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 15302008932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14295867589) (lf 128108474425541)) (node (node (lf 120407194837147) (lf 3277117) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835849238) (lf 131955623329876) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 15906480331) (lf 13355938164705535475786)) (node (node (lf 12953329821) (lf 3359083) (lf 12953329821) (lf 12953329821)) (lf 33539064504349) (lf 1761367) (lf 69826572574827))) (node (node (node (lf 319495) (lf 16980353213) (lf 319495) (lf 319495)) (node (lf 129204361715875) (lf 17046741118) (lf 129204361715875) (lf 129204361715875)) (lf 35738356228145) (lf 140202699612319)) (node (node (lf 46732801187861) (lf 3227927) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 116560312827956) (lf 1466419) (lf 1466419)) (lf 15503909063) (lf 61029808365607)) (node (node (lf 2214830101) (lf 3342661) (lf 2214830101) (lf 2214830101)) (node (lf 66524816023605) (lf 136354072559706) (lf 66524816023605) (lf 66524816023605)) (lf 6375989319) (lf 8781713157805590528170)) (node (node (lf 12013854883) (lf 3359091) (lf 12013854883) (lf 12013854883)) (lf 106115557187741) (lf 52233044189267) (lf 110621361578709332567638062))) (node (node (node (lf 1417373) (lf 17114833089) (lf 1417373) (lf 1417373)) (node (lf 7315365933) (lf 14362402902) (lf 7315365933) (lf 7315365933)) (lf 12953559201) (lf 1585318752055590944)) (node (node (lf 10256777031044682629126) (lf 3326245) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 126456051843126) (lf 12282388627) (lf 12282388627)) (lf 50032947060803) (lf 1071983720075411622)) (node (node (lf 14832607389) (lf 3162451) (lf 14832607389) (lf 14832607389)) (node (lf 16711622837) (lf 138554169589866) (lf 16711622837) (lf 16711622837)) (lf 7583965263) (lf 62129722662957)) (node (node (lf 12148121765) (lf 3375485) (lf 12148121765) (lf 12148121765)) (lf 9298023808194401697948) (lf 122610245001371) (lf 140203773452463))) (node (node (node (lf 1433735) (lf 3195139) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 17046757502) (lf 7449485359) (lf 7449485359)) (lf 15235326147) (lf 15504007363)) (node (node (lf 101165808402580) (lf 3391797) (lf 101165808402580) (lf 101165808402580)) (node (lf 103915996995733) (lf 139650460008506) (lf 103915996995733) (lf 103915996995733)) (lf 1053955576194228418) (lf 16175145189)) (node (node (lf 12819112095) (lf 3318163) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 102157552558725185994768402) (lf 139104127639725)) (node (node (lf 15503646887) (lf 1089543) (lf 15503646887) (lf 15503646887)) (lf 69823216705591) (lf 8389369941) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 548869) (lf 16175194345) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 12080021509) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 96111964126363120197550110) (lf 68725718556701)) (node (node (lf 927837191354318982) (lf 3326211) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 12482723857) (lf 7449468967) (lf 7449468967)) (lf 1613893) (lf 1876069)) (node (node (lf 32437673631771) (lf 3408183) (lf 32437673631771) (lf 32437673631771)) (node (lf 828761849185206420) (lf 126456722931776) (lf 828761849185206420) (lf 828761849185206420)) (lf 6241755211) (lf 16712081641)) (node (node (lf 12819095703) (lf 3375461) (lf 12819095703) (lf 12819095703)) (lf 102816351084699) (lf 51132995624981) (lf 139104396091565))) (node (node (node (lf 1597603) (lf 16712016057) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 15435874309) (lf 58827831861283) (lf 58827831861283)) (lf 140200551866527) (lf 8523604055)) (node (node (lf 82814444134824463330082835) (lf 3244303) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11216124826914795126800) (lf 16107044881) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1630279) (lf 128108474179749)) (node (node (lf 120407194820755) (lf 3350935) (lf 120407194820755) (lf 120407194820755)) (node (lf 100617327796375) (lf 125358687682646) (lf 100617327796375) (lf 100617327796375)) (lf 15906480325) (lf 131407546245323)) (node (node (lf 3422855203) (lf 3178861) (lf 3422855203) (lf 3422855203)) (lf 35738221977629) (lf 14899929286) (lf 62129856897071))) (node (node (node (lf 237585) (lf 210015244632126) (lf 237585) (lf 237585)) (node (lf 1053944578930204834) (lf 12080021511) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11806208975238779568176) (lf 1144036915530088606)) (node (node (lf 117108525670547) (lf 3277083) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 128654940913716) (lf 3959873587) (lf 3959873587)) (lf 14027382981) (lf 13208364209366475784230)) (node (node (lf 6241624093) (lf 3162443) (lf 6241624093) (lf 6241624093)) (node (lf 136901614297269) (lf 131956697071716) (lf 136901614297269) (lf 136901614297269)) (lf 14966989007) (lf 62129722712165)) (node (node (lf 1351717) (lf 3539315) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 52232909840411) (lf 140203907735783))) (node (node (node (lf 385041) (lf 16980582593) (lf 385041) (lf 385041)) (node (lf 11879686309) (lf 15435874311) (lf 11879686309) (lf 11879686309)) (lf 4765294659) (lf 6778806307)) (node (node (lf 14429708439) (lf 3309863) (lf 14429708439) (lf 14429708439)) (node (lf 31339638579237) (lf 139650191573046) (lf 31339638579237) (lf 31339638579237)) (lf 12175328513094859710530) (lf 66528037642341)) (node (node (lf 4228128799) (lf 3490133) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (lf 16174948557) (lf 110016382146554406048989228)) (node (node (lf 1368103) (lf 3506557) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 122060489179290) (lf 9372026984762097385646)))) (node (node (node (node (lf 286739) (lf 16175177937) (lf 286739) (lf 286739)) (node (lf 15637880999) (lf 12482723845) (lf 15637880999) (lf 15637880999)) (lf 106115691405487) (lf 139103053766861)) (node (node (lf 1319057) (lf 3482023) (lf 1319057) (lf 1319057)) (node (lf 16040468655) (lf 14227767313) (lf 16040468655) (lf 16040468655)) (lf 11953868503918561476612) (lf 59930430971941)) (node (node (lf 50031738724379) (lf 3211577) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638441930791) (lf 138551351017536) (lf 34638441930791) (lf 34638441930791)) (lf 6241755205) (lf 1925227)) (node (node (lf 1318945) (lf 3506533) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 12544200348022960848916) (lf 9298240007368016167084))) (node (node (node (lf 303109) (lf 208915598770236) (lf 303109) (lf 303109)) (node (lf 96218878664867) (lf 16107044869) (lf 96218878664867) (lf 96218878664867)) (lf 9371810785588751548590) (lf 69825364451359)) (node (node (lf 10403111059) (lf 3391763) (lf 10403111059) (lf 10403111059)) (node (lf 12953460911) (lf 16912449553) (lf 12953460911) (lf 12953460911)) (lf 12027664488512300269574) (lf 1044961022799544484)) (node (node (lf 981871590655615122) (lf 3522881) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 828762948696850582) (lf 136353804124246) (lf 828762948696850582) (lf 828762948696850582)) (lf 5436465227) (lf 130307900137643)) (node (node (lf 6644129827) (lf 3285391) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 122060220711062) (lf 61030076833871))) (node (node (node (lf 368669) (lf 17114718431) (lf 368669) (lf 368669)) (node (lf 4094009387) (lf 12482723847) (lf 4094009387) (lf 4094009387)) (lf 11806208974138999439392) (lf 6376104017)) (node (node (lf 14295670933) (lf 3359011) (lf 14295670933) (lf 14295670933)) (node (lf 3959840787) (lf 139650057355316) (lf 3959840787) (lf 3959840787)) (lf 127557309087940) (lf 131407143526567)) (node (node (lf 12684861595) (lf 3342667) (lf 12684861595) (lf 12684861595)) (node (lf 1515703) (lf 128658296356966) (lf 1515703) (lf 1515703)) (lf 16040714443) (lf 68726792478821)) (node (node (lf 10773348923200854310916) (lf 3424633) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 139101174472885) (lf 12765570287955625000986) (lf 140203907735727))) (node (node (node (lf 385055) (lf 1144052860462170304) (lf 385055) (lf 385055)) (node (lf 15906218149) (lf 16107044871) (lf 15906218149) (lf 15906218149)) (lf 5033746499) (lf 7181459523)) (node (node (lf 118209782145171) (lf 3260715) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538930286613) (lf 119859250413626) (lf 33538930286613) (lf 33538930286613)) (lf 129206375243971) (lf 15638257893)) (node (node (lf 6375596059) (lf 3178841) (lf 6375596059) (lf 6375596059)) (lf 34638576115755) (lf 5704933443) (lf 139104396091627)) (node (node (lf 10846928735012479320070) (lf 3408255) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 35738356211759) (lf 8389369947) (lf 62129856946257)))) (node (node (node (node (lf 1204357) (lf 811059) (lf 1204357) (lf 1204357)) (node (lf 127555161342116) (lf 14227767301) (lf 127555161342116) (lf 127555161342116)) (lf 106115691372703) (lf 995415378645057692)) (node (node (lf 1543675923) (lf 3178765) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 14630469649) (lf 12819226791) (lf 12819226791)) (lf 15369543875) (lf 13134550210374361710628)) (node (node (lf 10404368998033204142098) (lf 3473723) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835947558) (lf 125358553464916) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027432139) (lf 59930564976683)) (node (node (lf 10625612834976808796176) (lf 3457383) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 35738222026797) (lf 14295793812) (lf 9298240007367613317292))) (node (node (node (lf 1613957) (lf 1711436585126035516) (lf 1613957) (lf 1613957)) (node (lf 129204227498147) (lf 16912449541) (lf 129204227498147) (lf 129204227498147)) (lf 9371806279240076607646) (lf 140202699612375)) (node (node (lf 1220629) (lf 3227925) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 100067638165556) (lf 132504104607917) (lf 132504104607917)) (lf 15503777987) (lf 61029942616163)) (node (node (lf 1946378261) (lf 3195205) (lf 1946378261) (lf 1946378261)) (node (lf 35737953558581) (lf 126458467762266) (lf 35737953558581) (lf 35737953558581)) (lf 5302214727) (lf 129207851638955)) (node (node (lf 12013838499) (lf 3441009) (lf 12013838499) (lf 12013838499)) (lf 95509714816837451367415836) (lf 991317) (lf 69826438291535))) (node (node (node (lf 1286289) (lf 140203706269886) (lf 1286289) (lf 1286289)) (node (lf 7315267629) (lf 14227767303) (lf 7315267629) (lf 7315267629)) (lf 12953575585) (lf 761937)) (node (node (lf 30238650327059) (lf 3195173) (lf 30238650327059) (lf 30238650327059)) (node (lf 12148170899) (lf 117659958689846) (lf 12148170899) (lf 12148170899)) (lf 15570960582) (lf 1071984270166999206)) (node (node (lf 14832378013) (lf 3211601) (lf 14832378013) (lf 14832378013)) (node (lf 12953526453) (lf 139653412798566) (lf 12953526453) (lf 12953526453)) (lf 8781650092566125297862) (lf 68726792478765)) (node (node (lf 99517413499043) (lf 3539321) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971869) (lf 122610379350219) (lf 140203773485263))) (node (node (node (lf 1433745) (lf 138555110064320) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 16912449543) (lf 3288719403) (lf 3288719403)) (lf 97322144410151951708749891) (lf 15369789635)) (node (node (lf 12416376981) (lf 3244337) (lf 12416376981) (lf 12416376981)) (node (lf 11363446580124630417428) (lf 131953878499386) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314800843) (lf 16712016103)) (node (node (lf 86441664369572614550798358) (lf 3440987) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584825526706189451290) (lf 5839151123) (lf 130307900350669)) (node (node (lf 15503515811) (lf 3539327) (lf 15503515811) (lf 15503515811)) (lf 69823350956063) (lf 68725718605901) (lf 62129722499121)))) (node (node (node (node (lf 1335431) (lf 1851570) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 14630469637) (lf 1400875) (lf 1400875)) (lf 105015911309487) (lf 6376087639)) (node (node (lf 1812127763) (lf 3293453) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 15435874321) (lf 1450033) (lf 1450033)) (lf 15369609413) (lf 128108474425509)) (node (node (lf 102814874558611) (lf 3309885) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579116744491030) (lf 136353669906516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14027432133) (lf 13355938164705535475754)) (node (node (lf 864779649745649808) (lf 3391851) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723570860085) (lf 6376054855) (lf 62129856929871))) (node (node (node (lf 581639) (lf 139104127525053) (lf 581639) (lf 581639)) (node (lf 129205167055019) (lf 139271) (lf 129205167055019) (lf 129205167055019)) (lf 35738356228129) (lf 140202699579599)) (node (node (lf 10182981046450943836164) (lf 3277079) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (lf 118211393151171) (lf 13208364209916567371846)) (node (node (lf 4093911069) (lf 3162439) (lf 4093911069) (lf 4093911069)) (node (lf 1405189058732695606) (lf 138553095848026) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 7449731143) (lf 1071986469458493610)) (node (node (lf 15235080355) (lf 3391859) (lf 15235080355) (lf 15235080355)) (lf 139101174472891) (lf 52233044189259) (lf 132507192090855))) (node (node (node (lf 1679517) (lf 17114800369) (lf 1679517) (lf 1679517)) (node (lf 11879686315) (lf 14630469639) (lf 11879686315) (lf 11879686315)) (lf 12953526449) (lf 1859683)) (node (node (lf 10671546515) (lf 3162407) (lf 10671546515) (lf 10671546515)) (node (lf 12550824099) (lf 128655075131446) (lf 12550824099) (lf 12550824099)) (lf 58829979623499) (lf 1908841)) (node (node (lf 8117414157133615939732) (lf 3277139) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581241) (lf 139653681234026) (lf 1581241) (lf 1581241)) (lf 7583965261) (lf 68727060930637)) (node (node (lf 15369347237) (lf 3391869) (lf 15369347237) (lf 15369347237)) (lf 9298023808194401632412) (lf 122060556427466) (lf 9372026984762366017742))) (node (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 12080021521) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 15504007331)) (node (node (lf 12349259924) (lf 3424565) (lf 12349259924) (lf 12349259924)) (node (lf 99517816152213) (lf 116561118134336) (lf 99517816152213) (lf 99517816152213)) (lf 1053962173398221003) (lf 16175145189)) (node (node (lf 14966595743) (lf 3375457) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 1744981) (lf 139104396091621)) (node (node (lf 100617059360931) (lf 139269) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705583) (lf 6241820701) (lf 13577312605488242360368))))) (node (node (node (node (node (lf 155655) (lf 16175194321) (lf 155655) (lf 155655)) (node (lf 11879637157) (lf 12080685108) (lf 11879637157) (lf 11879637157)) (lf 96114251527134608856825886) (lf 121510733455565)) (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (node (lf 7449600047) (lf 12483436602) (lf 7449600047) (lf 7449600047)) (lf 55530505150531) (lf 57731139264549)) (node (node (lf 50029859676187) (lf 3424567) (lf 50029859676187) (lf 50029859676187)) (node (lf 846776247694688404) (lf 128655746220096) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315497035) (lf 16712081641)) (node (node (lf 14966579351) (lf 3391845) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 6241820741) (lf 139104127590605))) (node (node (node (lf 873787397950718084) (lf 16712007864) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10994520702001000833058) (lf 15436128358) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551833775) (lf 8523604047)) (node (node (lf 10134659219) (lf 3260687) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 16107315312) (lf 11879702701) (lf 11879702701)) (lf 56630151012419) (lf 130307497435301)) (node (node (lf 120409073901723) (lf 3375425) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 126458199326806) (lf 105015642742935) (lf 105015642742935)) (lf 15906611405) (lf 131407546245291)) (node (node (lf 6644080675) (lf 3342701) (lf 6644080675) (lf 6644080675)) (lf 68723839311925) (lf 14899929238) (lf 69826572574799))) (node (node (node (lf 368657) (lf 210015244501054) (lf 368657) (lf 368657)) (node (lf 1417261) (lf 12080701492) (lf 1417261) (lf 1417261)) (lf 11806208975238779568160) (lf 1144036915530023070)) (node (node (lf 117110136283283) (lf 3522845) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405347) (lf 131953475846196) (lf 3691405347) (lf 3691405347)) (lf 15637995717) (lf 128108608643271)) (node (node (lf 85837127663781805736280084) (lf 3195211) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953526455) (lf 136354743648356) (lf 12953526455) (lf 12953526455)) (lf 16040730831) (lf 68727060930667)) (node (node (lf 55528894275619) (lf 3252619) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021021) (lf 50033349713947) (lf 132507192058063))) (node (node (node (lf 647185) (lf 16980517057) (lf 647185) (lf 647185)) (node (lf 12685025453) (lf 15436144742) (lf 12685025453) (lf 12685025453)) (lf 5033730115) (lf 7181492323)) (node (node (lf 14429905047) (lf 3162411) (lf 14429905047) (lf 14429905047)) (node (lf 33538661834789) (lf 105565599039546) (lf 33538661834789) (lf 33538661834789)) (lf 120410416455883) (lf 1621361844068098148)) (node (node (lf 6375612447) (lf 3408215) (lf 6375612447) (lf 6375612447)) (node (lf 34638710399027) (lf 139654620758136) (lf 34638710399027) (lf 34638710399027)) (lf 1080978823360118928) (lf 110016824881924623630434348)) (node (node (lf 56628003266595) (lf 3539325) (lf 56628003266595) (lf 56628003266595)) (lf 35738356244527) (lf 1810525) (lf 9372022478413690945710)))) (node (node (node (node (lf 548883) (lf 16175145137) (lf 548883) (lf 548883)) (node (lf 15637881009) (lf 12483338298) (lf 15637881009) (lf 15637881009)) (lf 106115691405471) (lf 139103053766813)) (node (node (lf 1450129) (lf 3514795) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 14228267092) (lf 11745452199) (lf 11745452199)) (lf 11953940561512599404548) (lf 59930162274341)) (node (node (lf 50031738740763) (lf 3359035) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638441930775) (lf 139650862661696) (lf 34638441930775) (lf 34638441930775)) (lf 7315497029) (lf 61030211084363)) (node (node (lf 35736342749213) (lf 3359079) (lf 35736342749213) (lf 35736342749213)) (lf 855786745484361882) (lf 121510330671253) (lf 8855504637150434525356))) (node (node (node (lf 565253) (lf 208915598639164) (lf 565253) (lf 565253)) (node (lf 102816082665643) (lf 16107217008) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588751548574) (lf 69825364418639)) (node (node (lf 12013723795) (lf 3522835) (lf 12013723795) (lf 12013723795)) (node (lf 16174686383) (lf 16912621692) (lf 16174686383) (lf 16174686383)) (lf 12027736546106338197510) (lf 1062975421309026468)) (node (node (lf 981886983818403986) (lf 3547567) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855785096552431766) (lf 138552827412566) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436465223) (lf 131407411962059)) (node (node (lf 87650737709102135901454371) (lf 3309935) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810909) (lf 712789) (lf 61030076833839))) (node (node (node (lf 630813) (lf 17114718399) (lf 630813) (lf 630813)) (node (lf 7315234859) (lf 12483354682) (lf 7315234859) (lf 7315234859)) (lf 12953575613) (lf 778321)) (node (node (lf 117110136348821) (lf 3391779) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 102266795671606) (lf 12282405043) (lf 12282405043)) (lf 13960265924) (lf 127008828350631)) (node (node (lf 14832345243) (lf 3391821) (lf 14832345243) (lf 14832345243)) (node (lf 16711622839) (lf 131956831289446) (lf 16711622839) (lf 16711622839)) (lf 14966972615) (lf 59930565189709)) (node (node (lf 11611185315) (lf 3449251) (lf 11611185315) (lf 11611185315)) (lf 139101174472877) (lf 12765570287955624935450) (lf 140203773485287))) (node (node (node (lf 647199) (lf 139654890193088) (lf 647199) (lf 647199)) (node (lf 15906349229) (lf 16107233392) (lf 15906349229) (lf 15906349229)) (lf 5570617411) (lf 7181459491)) (node (node (lf 118209782210711) (lf 3309867) (lf 118209782210711) (lf 118209782210711)) (node (lf 33538661720085) (lf 125356808634426) (lf 33538661720085) (lf 33538661720085)) (lf 129207314784459) (lf 15638257893)) (node (node (lf 4228112407) (lf 3227993) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051498) (lf 5704933395) (lf 132507057873101)) (node (node (lf 10847144907794593103878) (lf 3441023) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 35738356211743) (lf 6241869853) (lf 62129856946225)))) (node (node (node (node (lf 1335429) (lf 679987) (lf 1335429) (lf 1335429)) (node (lf 127555698213028) (lf 14228168788) (lf 127555698213028) (lf 127555698213028)) (lf 140200686117047) (lf 1135028616763637916)) (node (node (lf 1812111379) (lf 3195149) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 14630920282) (lf 16040452263) (lf 16040452263)) (lf 125907840311491) (lf 13134568224772871192612)) (node (node (lf 87421711769747) (lf 3522875) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579666835947542) (lf 126458065109076) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 13758980293) (lf 61030076801099)) (node (node (lf 106113677910173) (lf 3539303) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026781) (lf 120960574849172) (lf 1957999))) (node (node (node (lf 1105927) (lf 16980484317) (lf 1105927) (lf 1105927)) (node (lf 129205167038635) (lf 16912523388) (lf 129205167038635) (lf 129205167038635)) (lf 1581121) (lf 122610245099679)) (node (node (lf 29139004465171) (lf 3277077) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174817457) (lf 102266661453876) (lf 16174817457) (lf 16174817457)) (lf 14430101703) (lf 61029942616103)) (node (node (lf 4093878299) (lf 3227973) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136309) (lf 128657491050586) (lf 66524279136309) (lf 66524279136309)) (lf 6375989323) (lf 1071986469458690250)) (node (node (lf 15235063971) (lf 3457393) (lf 15235063971) (lf 15235063971)) (lf 106115557187765) (lf 189124053745748) (lf 69826438291503))) (node (node (node (lf 1417361) (lf 17114833145) (lf 1417361) (lf 1417361)) (node (lf 4094009381) (lf 14228185172) (lf 4094009381) (lf 4094009381)) (lf 12953559225) (lf 761889)) (node (node (lf 47832446984211) (lf 3227941) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550856883) (lf 119858981978166) (lf 12550856883) (lf 12550856883)) (lf 15570960580) (lf 1044962122311188646)) (node (node (lf 12684861589) (lf 3244369) (lf 12684861589) (lf 12684861589)) (node (lf 1515701) (lf 131957099724906) (lf 1515701) (lf 1515701)) (lf 1712209) (lf 68727060930661)) (node (node (lf 125905692565667) (lf 3187075) (lf 125905692565667) (lf 125905692565667)) (lf 7084401006900703232156) (lf 122610379350171) (lf 140203773485231))) (node (node (node (lf 1695889) (lf 3162371) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 16912539772) (lf 3288719399) (lf 3288719399)) (lf 13356277955) (lf 15369789603)) (node (node (lf 101165808402580) (lf 3309873) (lf 101165808402580) (lf 101165808402580)) (node (lf 11363464594523139899412) (lf 136351925076026) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314768067) (lf 16712016103)) (node (node (lf 10805829787) (lf 3490139) (lf 10805829787) (lf 10805829787)) (lf 11584834533905444192282) (lf 6107586627) (lf 130307900350637)) (node (node (lf 12282355879) (lf 57349) (lf 12282355879) (lf 12282355879)) (lf 34638576148527) (lf 68725718605853) (lf 13577312605488510992464)))) (node (node (node (node (lf 1597575) (lf 2039929) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 14630821978) (lf 58827831877675) (lf 58827831877675)) (lf 105015911309471) (lf 6376087631)) (node (node (lf 5570224147) (lf 3326221) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446959) (lf 15436226662) (lf 62126769446959) (lf 62126769446959)) (lf 15369674949) (lf 130307497681093)) (node (node (lf 120407060603027) (lf 3211583) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 138552693194836) (lf 105015777091735) (lf 105015777091735)) (lf 14832771277) (lf 13355938164705535279146)) (node (node (lf 1335331) (lf 3441003) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 52232641470535) (lf 62129856929839))) (node (node (node (lf 1237127) (lf 139104060407996) (lf 1237127) (lf 1237127)) (node (lf 129205167022243) (lf 1187847) (lf 129205167022243) (lf 129205167022243)) (lf 35738356162593) (lf 140202699579551)) (node (node (lf 10537312403) (lf 3162395) (lf 10537312403) (lf 10537312403)) (node (lf 3959857203) (lf 119858847760436) (lf 3959857203) (lf 3959857203)) (lf 127008023044291) (lf 13208364209916567371814)) (node (node (lf 6241394717) (lf 3211591) (lf 6241394717) (lf 6241394717)) (node (lf 106115288719541) (lf 139652607492186) (lf 106115288719541) (lf 106115288719541)) (lf 7449862223) (lf 1062978719843958954)) (node (node (lf 12013887651) (lf 3424627) (lf 12013887651) (lf 12013887651)) (lf 103916399665325) (lf 51133398278219) (lf 140203907735787))) (node (node (node (lf 1679533) (lf 17114800321) (lf 1679533) (lf 1679533)) (node (lf 11611234469) (lf 14630838362) (lf 11611234469) (lf 11611234469)) (lf 12953460897) (lf 6913040483)) (node (node (lf 12282159251) (lf 3211559) (lf 12282159251) (lf 12282159251)) (node (lf 12550824083) (lf 131953610063926) (lf 12550824083) (lf 12550824083)) (lf 58829979639883) (lf 62129454243941)) (node (node (lf 1302559) (lf 3342675) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 136355548954736) (lf 16711688377) (lf 16711688377)) (lf 12396716465226540220432) (lf 68727060930605)) (node (node (lf 15369412773) (lf 3416479) (lf 15369412773) (lf 15369412773)) (lf 9298010295745849426076) (lf 122060556427418) (lf 9372026984762366017710))) (node (node (node (lf 1433759) (lf 3227907) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 12080783412) (lf 4228243499) (lf 4228243499)) (lf 15235342531) (lf 15772442819)) (node (node (lf 12349341846) (lf 3473717) (lf 12349341846) (lf 12349341846)) (node (lf 103915996881045) (lf 117660629778496) (lf 103915996881045) (lf 103915996881045)) (lf 1053962173398212802) (lf 16712016101)) (node (node (lf 10671579287) (lf 3408225) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 5704933445) (lf 132507057823949)) (node (node (lf 127005338427555) (lf 1187845) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705567) (lf 8389369933) (lf 13577312604388730732592))))) (node (node (node (node (node (lf 286727) (lf 16175194289) (lf 286727) (lf 286727)) (node (lf 12416508069) (lf 12214255621) (lf 12416508069) (lf 12416508069)) (lf 96114251522628260181950494) (lf 139103053766869)) (node (node (lf 401425) (lf 3416479) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 12885426193) (lf 11879702695) (lf 11879702695)) (lf 55531042021443) (lf 59930162520101)) (node (node (lf 32437539397651) (lf 3473719) (lf 32437539397651) (lf 32437539397651)) (node (lf 846777897163456660) (lf 131954281152576) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448837) (lf 1974505)) (node (node (lf 14966841503) (lf 3424613) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 6241820693) (lf 139104127590573))) (node (node (node (lf 1089541) (lf 2072701) (lf 1089541) (lf 1089541)) (node (lf 10994736874783114616866) (lf 15704342533) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551833759) (lf 8523603999)) (node (node (lf 10403094675) (lf 3293455) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 16643981329) (lf 106114751783085) (lf 106114751783085)) (lf 56630687883331) (lf 1062977070778040516)) (node (node (lf 120409073868947) (lf 3408193) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552530086) (lf 128657222615126) (lf 855785096552530086) (lf 855785096552530086)) (lf 8707854109071898132676) (lf 130307900334283)) (node (node (lf 2886000675) (lf 3162479) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 14430027926) (lf 69826572574767))) (node (node (node (lf 630801) (lf 1720444884026638398) (lf 630801) (lf 630801)) (node (lf 3288703019) (lf 12214255623) (lf 3288703019) (lf 3288703019)) (lf 11806208975238779502624) (lf 1144036915261587614)) (node (node (lf 12147990677) (lf 3522847) (lf 12147990677) (lf 12147990677)) (node (lf 3691405331) (lf 136351522422836) (lf 3691405331) (lf 3691405331)) (lf 15638077639) (lf 131407277777095)) (node (node (lf 10805813403) (lf 3244363) (lf 10805813403) (lf 10805813403)) (node (lf 12953526455) (lf 138553766936676) (lf 12953526455) (lf 12953526455)) (lf 13893198023) (lf 62129722712141)) (node (node (lf 55528894341157) (lf 3375481) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138605) (lf 12765570287955625001034) (lf 132507192058031))) (node (node (node (lf 253959) (lf 16712081601) (lf 253959) (lf 253959)) (node (lf 15906250925) (lf 15704342535) (lf 15906250925) (lf 15906250925)) (lf 5570601027) (lf 6913024067)) (node (node (lf 100615985488019) (lf 3195179) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538661834773) (lf 116560715481146) (lf 33538661834773) (lf 33538661834773)) (lf 129206509478091) (lf 132506789404901)) (node (node (lf 2080595991) (lf 3424599) (lf 2080595991) (lf 2080595991)) (node (lf 33539064487963) (lf 139654889193596) (lf 33539064487963) (lf 33539064487963)) (lf 5839167571) (lf 110016824881924623227781164)) (node (node (lf 56628540137507) (lf 3359103) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244511) (lf 6241869909) (lf 1974385)))) (node (node (node (node (lf 548899) (lf 8892402629997261095088) (lf 548899) (lf 548899)) (node (lf 101166882275492) (lf 12885426181) (lf 101166882275492) (lf 101166882275492)) (lf 140200686117051) (lf 139103053717709)) (node (node (lf 1712273) (lf 3547567) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 14362001425) (lf 12819226795) (lf 12819226795)) (lf 13758931139) (lf 13134568226422340206660)) (node (node (lf 50031738707987) (lf 3391803) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307680295) (lf 117661971955796) (lf 34638307680295) (lf 34638307680295)) (lf 7315628109) (lf 61030211084331)) (node (node (lf 4362346527) (lf 3408231) (lf 4362346527) (lf 4362346527)) (lf 1548349) (lf 14765695172) (lf 9298240007368015970476))) (node (node (node (lf 1220741) (lf 1711436585126035516) (lf 1220741) (lf 1220741)) (node (lf 129204361732267) (lf 16643981317) (lf 129204361732267) (lf 129204361732267)) (lf 9371810785588751483038) (lf 69825364418591)) (node (node (lf 12013756563) (lf 3178773) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 17046683665) (lf 12953460909) (lf 12953460909)) (lf 13893165251) (lf 1062977070777794724)) (node (node (lf 1286173) (lf 3490115) (lf 1286173) (lf 1286173)) (node (lf 855784546461073558) (lf 139652339056726) (lf 855784546461073558) (lf 855784546461073558)) (lf 6376005711) (lf 131407411962027)) (node (node (lf 11208532131) (lf 3375473) (lf 11208532131) (lf 11208532131)) (lf 95507501207548606221221916) (lf 8120885333) (lf 69826438324303))) (node (node (node (lf 630829) (lf 17114587327) (lf 630829) (lf 630829)) (node (lf 3288703013) (lf 12885426183) (lf 3288703013) (lf 3288703013)) (lf 12953575609) (lf 778273)) (node (node (lf 7822230220957683957892) (lf 3522851) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 105565330604086) (lf 12550840499) (lf 12550840499)) (lf 127557309087940) (lf 131407143297191)) (node (node (lf 10805813397) (lf 3440973) (lf 10805813397) (lf 10805813397)) (node (lf 16711622839) (lf 136354877866086) (lf 16711622839) (lf 16711622839)) (lf 16040714439) (lf 59930565189677)) (node (node (lf 12148056227) (lf 3473785) (lf 12148056227) (lf 12148056227)) (lf 139101174472861) (lf 12765561280206010400794) (lf 131407411994831))) (node (node (node (lf 9961593105864873607174) (lf 139654890127552) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8707709976289488486564) (lf 16643981319) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6644359235) (lf 15504023779)) (node (node (lf 7896026205551422750854) (lf 3178801) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464596172608782372) (lf 126456320278586) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416439491) (lf 16175145191)) (node (node (lf 6375596055) (lf 3359067) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051482) (lf 6107619411) (lf 132507057873069)) (node (node (lf 11745419427) (lf 3473791) (lf 11745419427) (lf 11745419427)) (lf 69823350956087) (lf 51133398294605) (lf 62129856716849)))) (node (node (node (node (lf 1597573) (lf 203416228479026) (lf 1597573) (lf 1597573)) (node (lf 127555698294950) (lf 14362001413) (lf 127555698294950) (lf 127555698294950)) (lf 140200686117039) (lf 1135028616360984732)) (node (node (lf 3422724115) (lf 3244301) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 15301640209) (lf 16040583343) (lf 16040583343)) (lf 125908377182403) (lf 13134568226422339960868)) (node (node (lf 102815008792731) (lf 3244349) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437233557518980268054) (lf 128657088397396) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14832738507) (lf 61030076801067)) (node (node (lf 12953329823) (lf 3228009) (lf 12953329823) (lf 12953329823)) (lf 68723839311931) (lf 120960574849172) (lf 62129856929895))) (node (node (node (lf 188423) (lf 16980484285) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 17046683653) (lf 102816082649251) (lf 102816082649251)) (lf 35738356260913) (lf 140202699612367)) (node (node (lf 46732801122323) (lf 3211543) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855301943827497320592) (lf 105565196386356) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15503843527) (lf 57731273252903)) (node (node (lf 6241361947) (lf 3293509) (lf 6241361947) (lf 6241361947)) (node (lf 66524816023607) (lf 131956025983066) (lf 66524816023607) (lf 66524816023607)) (lf 7449731147) (lf 1071986469458690218)) (node (node (lf 11476983971) (lf 3482023) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 1794139) (lf 110620845065368920025317422))) (node (node (node (lf 1679505) (lf 17114833137) (lf 1679505) (lf 1679505)) (node (lf 7315234853) (lf 14362001415) (lf 7315234853) (lf 7315234853)) (lf 12953559217) (lf 6241787937)) (node (node (lf 47832447049751) (lf 3309861) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 125356540198966) (lf 12282388643) (lf 12282388643)) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 14832345237) (lf 3342673) (lf 14832345237) (lf 14832345237)) (node (lf 16711622837) (lf 136355146301546) (lf 16711622837) (lf 16711622837)) (lf 62127843434573) (lf 62129722662989)) (node (node (lf 125906229436579) (lf 3219847) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697964) (lf 121510733373595) (lf 140203773452495))) (node (node (node (lf 1302663) (lf 3187075) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 17046683655) (lf 4228259887) (lf 4228259887)) (lf 13624713411) (lf 15772475619)) (node (node (lf 10738647188) (lf 3375413) (lf 10738647188) (lf 10738647188)) (node (lf 11363464596172608667668) (lf 138550948364346) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 981897982156300482) (lf 1908967)) (node (node (lf 10805829783) (lf 3539291) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 6107586579) (lf 139104127639757)) (node (node (lf 15503581351) (lf 1105925) (lf 15503581351) (lf 15503581351)) (lf 34638576148511) (lf 6241820749) (lf 13577312605488510992432)))) (node (node (node (node (lf 1335443) (lf 8121032761) (lf 1335443) (lf 1335443)) (node (lf 58827026554915) (lf 15301640197) (lf 58827026554915) (lf 58827026554915)) (lf 140200551866551) (lf 8523604059)) (node (node (lf 3422773267) (lf 3162383) (lf 3422773267) (lf 3422773267)) (node (lf 62126769446957) (lf 15704342545) (lf 62126769446957) (lf 62126769446957)) (lf 125908377247941) (lf 125909316706469)) (node (node (lf 120409073885339) (lf 3277119) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841255) (lf 139652204838996) (lf 105015642841255) (lf 105015642841255)) (lf 15906513101) (lf 13355929156955920744490)) (node (node (lf 2617548835) (lf 3457387) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 12617996332616565440534) (lf 69826572574823))) (node (node (node (lf 1368199) (lf 2089087) (lf 1368199) (lf 1368199)) (node (lf 837765199746654370) (lf 1105937) (lf 837765199746654370) (lf 837765199746654370)) (lf 35738222010417) (lf 1144036915530088654)) (node (node (lf 12147925139) (lf 3195163) (lf 12147925139) (lf 12147925139)) (node (lf 3557187619) (lf 125356405981236) (lf 3557187619) (lf 3557187619)) (lf 127008023109831) (lf 13208337187768711561254)) (node (node (lf 4093878293) (lf 3227975) (lf 4093878293) (lf 4093878293)) (node (lf 12416639157) (lf 126459138850916) (lf 12416639157) (lf 12416639157)) (lf 14027448523) (lf 1071985919098699946)) (node (node (lf 15235113123) (lf 3473779) (lf 15235113123) (lf 15235113123)) (lf 103916399665309) (lf 51133398278171) (lf 132507192090831))) (node (node (node (lf 918828892453732484) (lf 17114734785) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992683) (lf 15301640199) (lf 12684992683) (lf 12684992683)) (lf 7121298999747529801888) (lf 7181475939)) (node (node (lf 14429642899) (lf 3227943) (lf 14429642899) (lf 14429642899)) (node (lf 6863008549520194945170) (lf 136351656640566) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 58829979607107) (lf 66527500755045)) (node (node (lf 2214846491) (lf 3375445) (lf 2214846491) (lf 2214846491)) (node (lf 16711688377) (lf 138554572243056) (lf 16711688377) (lf 16711688377)) (lf 14027448525) (lf 68726792429645)) (node (node (lf 125906229502117) (lf 3441021) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808193998979228) (lf 999920078253801626) (lf 8855513644349823500462))) (node (node (node (lf 1695903) (lf 3260675) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 12214255633) (lf 7449468971) (lf 7449468971)) (lf 15235375299) (lf 15772442787)) (node (node (lf 12349341844) (lf 3522869) (lf 12349341844) (lf 12349341844)) (node (lf 846777897163571364) (lf 119859653066816) (lf 846777897163571364) (lf 846777897163571364)) (lf 1679437) (lf 16712016101)) (node (node (lf 12819095707) (lf 3490145) (lf 12819095707) (lf 12819095707)) (lf 105015911276699) (lf 5704933397) (lf 132507057823917)) (node (node (lf 127005875298467) (lf 1089553) (lf 127005875298467) (lf 127005875298467)) (lf 69823216672815) (lf 8389369885) (lf 132507192107241))))))
set_option maxRecDepth 524288 in
private def p2462287 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35c607280fc9adf015c02986169adb21645444d6b803e00843404c039482280433c8c029ad3022c19880fc9acf1b7c54c4d65951a2a446b285af1551359603a807100ae014c32388550c2d358e25184cc9ac30e445424d5f811a0d346884d5d8f322102663c65f0e861e6466386909ab732d43484d59871e20f26abcbf50d21355627c85e29aa70fa46294d5190ae2ac26a7c08d0db608626a6c681103524ae4f98445111f223c4954d4b8f521aea6a4c6231081351e4338aa49a8b0b0c18a4b8f971e261a6a1c08d069a08626a0c7a90d7934fe2b888769a7b18642ed4d3b87c60c5269cc741107934de3a5882a9a6b1d2c4328aac9a67197c3a186e30d1d21e64eb8878978f2f1c0374d31811e023402b80550f86215c3c8880e9a5f0954127844a9a5b0aec18a4d2b8e421c6c28284e09a531ea46744d27831e0fb42244d2587221112691c339057a0e441774d218dee1b42449c89300a1346e30c861f1a35347e4078aa49a3b2e444e54d1b8bb62a525e0c3e1070921de43b8bc09a330e944164d1780de1edc45389791359345610e82230b96171c085810f09be136c5dd494393aa250a1ecc4770a2a12821ebc3d900b20f5a689c65d0cbe2d3c3dd8b569a2307e410b4c4f879e313a687c51f0a361a9a686c1fd0da9342e0fe86d29a130d141934d078fce12e45b74cf1897e33c2682c5210941340e33786aa97a718345e94d0187960c0267fc4b70da130363e38c0c99fb1bbc3694cfb89261aaa67cc58d09a933de0f7821499eb07c41954cf390021b42678c7c50da133be24e859699db0fe464f4ceb944e1d2c50f4ce987de210a673c82919cb31044ec4ce3945e33861b08cb099bf188c66d4cdd874a30da66dc3ef108933664e6896699af307c4c14cd199a2288a66ac64f0891334e382886e99a330d450f491f80de100c45289ab123d333e307883c999b077437d86a8999719c440d45318a5e14c2454c2cf076a0bfa442c06f110a22a2664c39b06dd331e65a8840998b15bc30d85ca9987206439b4cc18f66210265fc2bb05e532f61a188249977049c1c64cb98efa017a65bc349196132d6620898299670d34658c709104932be655882c986b00b40158c34995b12743534c8f8f02323a655cb8f11f532a63cf8ca78cba1aea652c65d0d7d328e32e879f0dba1af2637c40918dd32860fc86d2993f188c4224c9d896a169a64dc4b90da132664208c4112f5325e1498082992b324c49345318a622102649c9dd11f132464ee8984991f1e0c02f4c8d86ba2092645cb870f3e3112644c7a90d85321e24c858e990b24044f48924990722244e54c8191de22f64ea88bc98ff272c4e6892898fb1c246244c7b830e10c263cc8450a7a210a45fc9d7117d31de16a83bb070d31d63aa86dd183931ce3d2884098e30f041c34c6f85aa0ca2636c49f00bd31ae1668343065131a61cb882c98cf205c47b89e9137131963188c6389e6178a630c78700bd317e4168c5d9392316e4ee89da98b3310447b4c57889a0bfa62acbb311ed314e30f884498a318642d24c4f879a017a626c9c913ba23e41794c4b859a258e19f832a911b22344b14c4986ae2092623c88b11f931164218c43938e31064f489e6987f307c4e34c3d8ff630ee4e589cd136530e631985aa986f17ac4164c358cba1a4a46fc9c511bd2436448890c98670af4618c02b00520bca617c4a30b4d30b624e84d4985712e436a493f938a24fa614c4a30d75309e2f285c697e72fcc47c4c258ad2284a611c4b90b4d23ae46189ab11d5308615e839b05dd307e4f4898c983b19743484c1b878e017a60cc2730449305e4a189d51261305635586a90a461dfc02f4c058a9e3012609c7d90a9e020a608c23d0e7d303e32f87430e3530363e2808298171eec39f4c098cbe1d2c38c4c0793b226664f48998980b0a5c0414c038cf60092600c65f0e412ffe28c826100bd2fee3398bfa97fb0dec2ee4bfb8cea00925fcc67b10352fde33a881a97eb26145f9c9dd13912fc606b80d5172d2fbe18986bd17db241c5f5c9b713252fa617781c30d592f9e056881a97cb108c31e885297c70de440d4be181660bca5efc387030e17724c4c1270bb9222e445898897bb149439a4bdb8b462daa5ecc58f16d52f5e33b881a97ab12645b54bb98022071c5dc4bd38c16017a5e8c3c517592f3e16d82dd00492f3639b873f04da146402f4bcb8906164a5e4c0b30b252f1e4508bc580a221ee43d889497871e5c35e4bc190ea00425dfc67d09ea1cf25dec67d0cfe00925ddc0111773014443a89d511252ede1898bb5938e2ece4f4890097631b8c3484baf928627544a84bad8ef21ddc02f4bab89e62ea631b85da974f0b3c1da8386974b20645c14ba387f2210a5d0c755173f0e944154b9d8972168a5cdc4af09de12025ccc63b16d52e5e0f381e9172b0044037887913ae22825c9c8a100dd2e464148b8f9112277a5c6c47908ee1cd25c5c34b01f92e2607285a6970f1b844104b8589722e0e0fc86d497031b8c4104b7f8196164a5becac10dc22b125bdc339159d2de658a86e116312dde5b58b75893a163a5b9cb71159e0ce45594b71866a0cdc55b4b6f96de2d145a786dd16b92dbe5b78b3f0dc22d0a5b7c6df0dc62d325b6c5b116452dae5b585b30b622c3a5b5cb1b0b5a2caa5b4c02f014e0524094807100bd) (q (ReplayFast.packedGroup 6 0x2fec54c438395421e5c3a2808f0dba20a44ec89df112222244c689870d761a3c251848309990d0e1a4805700a60d0c398885510b621745568aa510a62a2430a861707062f2440c8da3070d2f2655087450bca2904500881b05720b545e782cf150229f419983a51066277c44488fb05e202cc392c4910b250e0e55683490bca290402b805514021c941c282b905aa2f3c1678a81070629f419987410f260e9424b88330e5f277c44488fb17920bc2392ca4114021cbc392881b07062f3a398c3430692015c0298aa90e62215c42f8aad0c2e31ac3de885298d72a241a485e51bae0e1415c82d5059e214c5408a7d16e234641d289df18d6222405988fb05e1375e0398055048206fc6eac1bd1035374e3038b6a9ba3301c38d4d659b6e2a42398c343069201cc038805500a6214c3988385070e368c095801f1aca206a6d1c1271b46206a6d8c9c9170d1cc655482cf14fa0b54540833505ba0b6c5208a01179e206415c834910a61e54552834300e601c402b805500a636c441a8dcd0c2604ac1c482410e621f3454e8b87138e27244488887131a23e46e884970d5a070c5e482f29ba32aa45528a9d0dc22a6432e86bb0946373e24884809b9b181c6e5c5b3151937260688314870713d45df83830bc536c61678a7d05aa2a0419a8a4114022f3c55283490bca015c0298aad0c2e18546d887cd09ea2a742f18b87070627245df88870e82371e4ed88289b632ab41678a7d05aa2a0419a82db148228045e78819154a179403a807300ae01543ef878f04820e2468e85d71532125c35386c709010d0e1a485e500ea01cc520805700aa014c5008839155a0d0c40c82d5179e0b3c1bd8853150229f41ef885f10ba2a945548615066a178c27a84770fbe1e3c68e8a991b4b1bb4353434390720d2403a805700aa014c1a183df10be369430a434390720d2403a805700a618541a1885b1b4b214c40d8da30042049c2f1838d0e6213e26d1c07500e629045008c03177a1f7a1a1c3431502014c02b88390c2e0ed45448aad071e2aa443980cb066e0d242f2885318d71f0c54e882d13b6221c4e488210dbe36c42c9434390720ed4556838f06921794429881b0f2a0d0c554887310061f0c41689d9112226341a08a9d0cb6023419381e30d7a1b7c10c81dd15310d0e03a80731482280442d8c6b06860c9c36587df0e5e2ef4055838c9acb1cbc12043499aca2a041a48cb3155135966d18a891aca0d245548da5155a17940458dc514fa0e9415d8333105a277c44488fb05e202cc1b080fe9b8b022c1ac8d789b47368c1a4885d1551370e065835301fd0d261a48dc18b622a426dfc38f105936f61cd882c9b772e044108db995321b6c6164db78b622aa2616c08f185936961a48d6500ea01c430386409b470d2403a80710c8d364e3cf88409a3b2e043aa8d1c8dd3307c4ec43498692364c6d286190bca01d403886450ba617546d186e9155136d63fa89e793ce2f8e4f489ae8dd32a045568db510ce0d745528ab1155a2094374882913b222444f3884517c60f841fc8ba715091ba6552807500e61d043aa874515322a8437486710fc61cd2646c6db191936d65408ab100e601c4544843119b6279c44889d9105a0e3c1d2839714fa2a146d9c2cf070d368e6c98da5103a21b41ad8da29b63127454c4daf87c20e3c22f4dad81160cc419a8a7d1af3032c07f4cc799ca20b2417cce510810d261a48d931b4a35e4436469b9a3a20821a4cd93156236945568d650c32179403a8071148228041a488250c8a174c3818aa510de36b4166881b0d360e3c2268c6b01d62ef455087451aba3394417469b8db62904500830105fe03140e1869b177a2a646638aa09b5b2ab4046808b14fa2f8c4f3889113b220b41c7839b08be10245424be3811a022c02a8053108221146ae87950f3e0f845508a9d08be19dc39f8be307b90d266c98ab11b4a2ab430c85e500ea01c402a805306920d0c54483df14fa0e9441689d91122279c42283e107d22a1416a86450baa0e1a6d5cd5d0f3e2a846d4cbd71539369e04580e5069e03f26d2cd6500ea01c430386449b27364c6d1cd65011e022c07e80ff0b42367e2c684cc9b27367c1a58d929b431e5c33286ba9b3f3594047808b09aa134c2c685a101ed364e6c98aa51aca014c02b86330c2a215455483310db620844e48887130a023c03a8a411402367c2d384cd01be120c24e8491004a2a6427b8d33154219fc40d81bd106a1cf26cfcaa906621b6c41089c9110e23e44e38891131a2a04319808b00ea290402b8a010946168425884b901ee13dc05980cb018229f401282bb05e21c0454e86db154a2a6432e835b0d762a243ca879707222a845428c118cfe30426cec2bb05dd366e08085ca979702cc5e54d9981a2169a6cbc0c5060936560458331066e35c45404d9380a6015c31988570c29360e6b5881a9acb015c0298d651b0618cc3094d839ade2a346c18aa50b6621845544d839b0635926c8c991111227b44204d8f869a20926c1cab1151a18646c14d8d8e821a3a6c5c4b91539360e6c18d898b662aa26c1cd831b0f2a746c2c08f09721bcc2694d839b0616cc6588aa89b070cc43cf884113ce22444e38b8706c22aa26c0c9ed1aff27344824d7d93da35ee4e689909af3022c6bbc0e5068e03f26bac08b066235c26b9c6770e69) (ReplayFast.packedGroup 6 0x37be3798d849b932a146e2c2d5103536161b0882496d30c7c44389098c0e0e0e2d68a8c868727344c3431f863e2aa41a1885515220c7c5548da715620d244438a91063e2aa41a185a309461694303808b00aa014c5008a4100ae2a044318a8907de21845528383104a1b6c484881b0cb61b147008dfd153a38144f74909815a03fc06782cf05a22da4012847b0bc50e0e5528ab1150203441988383062a242449689f31b0a2a743cf884287072a0415d835914f90d0e6f78a81155a2a4418f8aa90692015402985e50b4a03446b78dc514fa0e0c1a18a8507ba37245588e1107c6383a708ce0d1c1f21745444dc9950a36f44ef89cd120a2a0415d808d011601cc038883f07f210cc706831515120cc422f43438bca221c54083491522169406885a3011a022c5008a41179e11ec23a85e30b260dec1bf80f30686117c5588a891a3f0fbc7064383910e0c7c5548aad06922a442d28d6f0b46023c046807300e201540298a01148201d402b80df103637246018bbd0252379c3c8872f0fca1c241c18d1e9b93372440d4dc59ade0c7c6e28aa89c1b0aec68c83331c1937be548831f1b4e2aa26e4cbbd08fa35526dcc34d19a7334c412497f8eaa32a4374c6e910510c7e5488dc9063e0d246e3431f86922e745408def063e2ac4556805300ae179454e897f07c20fbc54486171b7220844e489dd13b620b41c7808d011637724bfca9d15020c7c5588aad12fe2a94047808d00a6015c2f286171b5a36e441089c9139627744e689db13da20a442187410f2a1c1c4074e0d93be35fc18a4e0b925a2422704c6710d4d376640d87350e6e13d40de8dd89c0b2fac35d431f92fe2a9442b831e9be300840558d54863f0d244bf8aa5155a014c02b8617063e38144e489dd13b6179442f8a8918d237c218fc97f154a1b6c6dc8a9d0f860c7c703c67719350c7e698866f063d36e636f8db8863f0c7c6984e05904236b42d28e0381ca2a0218fc81b069201cc03887c30dce214c369885f0e5e0c7c2144e019bfa210a6ffc733071937f63cf8799153a19dc5504d6d87f20f8c6b68ab09bd702bc0944dcd859a206a4bfc34912fe371e07285a492ff0d244bf8a811b9a03446e48aad1b160d242f285a31b8e2ac46f78821138e37ac4f487951202214c1f08315058637c63978a849bdf014c02b8dad0c2d37ae25189c9139e27744db89db13261aec360865d03c62a640468deb06aa0d6c6f78a7c9bd71c0410b4dc795020234045879f1b8e27244e589dd139a276c4f6882d10860e3c1f083ef151237761ad845e9b8f1e7c251808d140229044108331066a29f406f84b1004a073c107821903c61c043608a99131e1d544ee8dc69b9b0d242d24dc99b9a221a5e4c65b180637ac54e496781560e1a443c05300ae184c4b38aa91b820d24443897f973a2a72443c349152a377454c8df112ce2aa45e48aa51b922ac42d184a30b4a25fc3718a01148219745c389cf136e264c35d87950f2e214c550883910b22a24443832101d637ee5de881a9b931b8c30f8dc9153a19743cf88410b6227b454889cd132237e635d84a30b4537265ce8dc097930d246e48bc912ce36da6e4c967155237246e04df7811e290403a84d309aa12442604dc99be2215c4b38aa9153a377454c86df1be22a541a48ab10c3e20e44328dc91511378662188409b9337846ca8dab9bc621126c3c2df103533e66e485a492cf37c46ee8a99152a0d2441c885510c2218c5588aa51512187c4b38a911bc2168c2518d870dba32a46be884492cf37c454a88551562187c4318a8910c22a94047808b0ade36ac4f689cd12ce37dc251859f01a203f407b882319f136ae54a861f193e337c42083e915022a1416a8daa9bef023c6fac70909a537ce37988249be3014c02b86149bdf34645444ded83e61b4a6f5c79f0d75377602980571bba18526f4cc5d104135d66d68d751501379e37e8c2c9bcb1e7c5524de3988620826c5c08f0db61b846c584d29bbb20d46ee8aa90692023c0298a011482015c309849d099a370424e84b10b4a164c05280250cea2fdc0d986ac9bc30f84038805307de0fa45408a8505aa0e1c09580ab0b49377637e8ddc9bbf26dc4da4ddd80a6015c61686129bb70b3c40d4dd9979e08fa6ebc2d3103536fe37c8cac9b7719bc0ee86ed0d55368e1f488429acf0e4415e82f098d7197c3484bf1862a2fc418948a3914601ba5fdc6e70d4d25fe6ca8d6c912326044bf488795020cdc1f083491b76271c4e48891110e24044c285b11522169406883150572204c15d881b14fa032c2c983050906070c34f8a990dc61a4a397c05700a61cbc30a4bc9973a2a42444c74510511cbe5568343083e2a042078a8906921794520805700a6280430b888910360ae45e782cf06fe29f42f183a5066611dc397882c9113014c02b86170686107c540840f15120d24047888910b62aa419b8bc9104216c436d8a910b4612e426a8a9d093a359a5e4caad103217945208a011392221c4ed8bc9154220a4416874b071e2a646eb86750ce60e2c09380249793272444389db10322ab41a485e5148228045de81270bc61ccc6df838a9113206402980570c2e2ab41a48a4100aa2804552887307062ef409385e30e660e2c6e283de87070d242f2807500ae0e0c398c021024e35521c1c65b148228046018a9d0706))) (q (ReplayFast.packedGroup 6 0x12dc2598083179e3a9e0c083869d4b1db43b7805e9d4708d41c2489f913e01ba750c26104813a7e2ff8e9d875a20b274dc82b10520eb41d585fd00a13a66142828306253a5e2008e958c4e2112749c083179e3a4c1c3489b80a225e444d4e9382420092748c74510553a3e2f58b109d1b263455c4e8b979e206a71fce3f0fe93a266ae8ce511113a1e0f180d1062d3a1672f8b129cdb19dc33d8e6c9d0711b435d4e818cba2c4a73fc4631cfd21e643c80109cff1fdc3fa82a10a0e23d4245893792f224da73ec5eb11112ef63ca8a55151a28543d48b170ce21da439b8235101e08ec2b1856100be020c08b8bbd070d21ee150805110f623c2661ccc3070939ee028848b112e24d64e289348e730d6c39c4e7984760e1273bc38f070924ce4eb89329ceb1d0c58b4e73814e05240674e7183620782737c1b9036e0e12736c2410709279e4f387f69cd717ac4144e5f8e02209239cc7390b322dac72f88249cd31c245b54e67979e12cc3684e6593ba276c4154e6384ba0e12730c85d16d5397e3848739120316645b54739961e1ce458a84b90b4e24041558b0f0e722c5437b84b914aa2a3407184d3010639762a185a292032c3c39c8b1514aa2a3447cc6f70972085c26981f70b4e168c071854301051ce639c88f91201396e0f386690d7923e6380898d157232dc56882bb104a2c6c19a88211392277447c8e5381f603f4059845d05e639360e1821899631ea44204985847a0e12480cb130e722c3c07e8cb715a21ac452a845d08b232c458d89010e0e085c10c81e3035e080c0e1828d130a0cd455c8993859e0e124c2c65d104238844e484a313ba13444c284830d25240650a80fb01fa053c22c8cb1163611740cb8cb715a210d452a8a8b14262a3458c8901163e21a44c98b81066a2ae41678ba7017e0e1409588a9036209745e9802500be20f4258848f0a3e13324c9c79f0cba27244e78e5313ba26dc3ab8759130a26d44c98e391952078c0f484a3041e070c349848308c6122c26689350aaa27143fd88f30541240607e819701f632dc5688859163a240419a8ab9174e02fc72685a492031d545c08d1d1ca617ac3ca8e5516211ce648087389caf0e3c0e182ee920332dc56880d1131a2ae4380882516360cd441082bb1392271c4ee89e911f2240418b81e3042e085422e81c317c203fa5decbcf1397124c353498d83ba22a24b3c2dd12cd1ce65898bbd163e32dc32e86b1161e295450a80df13962c6415a87070432085c0e181e3035e009410184b1051a0a5426884d309060f6423c880b0d261ce44c18b1713d21ea44c686bc93972c4c5de8b1f161e32c458d8b13196e2b4452a8a151396395c5e78e598962168a72bcdfb1625391e0cc80fe9bf7037c52a8a8d142a37ec72349cb8f3e037c52a8a8d142a18644208e4713da37ec4e682cf13962ae4728c33517012ef66588b1b161e217c58c8859163a32dc56880e301be2ef47284e4d8c6639340cc812a9ca719744e489cf13ba26dc4c289b513261a443fb86bd0386394a72ac63310a5394642f8b1910b22c743aa865d1ca21a440e188a915720cd441089cf136e26d44c987f70d7a394e14d81e3041d39463aa8985130e27744e689b113be393e3fa86531051393642c8b1d10be2c6465b8ad114aa2a3431d863301062c4415585eb197234725deca55151a28543ca879710a62c5c31d8633177a020c588823b0bd638ec68e82cf066a2ae2723c79f0cba038c06f8e4d108218642d184a3096a12c46548083004a07bc7234e4d8f3e19744f689ef139a26dc4c38991136a1a3c65487f5090639262518e489c97120c724c5550999391e4c7898d13ba27a44c289af0d221fdc0e1829b041d32de7238cb716352f8e5f1898c9c8f0d14637881d01ca2daa722c4f10901390e08d83869c831fdc71fc82b18b626c271ec49b0d4d38ee1c6838502962f3265cc331066a2ae41da845e8f171dfc65c47898f1201743c5493b93aa24ea71cc65d0f3e1af271bc1f9064d37ee52a8a150e8637ec58b4e3585860fe41b74e339746210c718c3e9159d38be0ff832e885b016c02c878c885710b403e842a8c5f100431788449b6b36d45d14e2d93da210a715c291048138a65f982ee9c4f1844307805e9c4b115422683269c47061c2174e218dbe208461f86be9c3f2bc41cb8b049c3b0b0c1f18312937726ec40b4bef8cca2fba70dc1d10d51325e01f8c969c3300bc01985929c2f0af415d8acc9c2329c40414e0f8042361e0118d869c0b197432f8b4a913f275444f4def88ee13e266bc6bb19ae1a3a6f3c8531adf103c43949a78dd22aa42d8831e921327544d34887857a0bba374c31f110e24243748aa5063e37bc6b785991bb31c0c6fb472f8e9620a2374c8871ade2ab418f8def153a16641a4807300e201545008a4100ae1f9c70886e90f2a1e5c3cf8aa115621cbc42e88530852385c4ef89cd130e26441b08de715321e4c32e8dd91c0a20645de8593014a0cac70781e30d7d385e5568def153a1ba43cf8ab10e5e2a1442e8a890bca31a2374c5e5063e37bc54e8aad1ade16647088de7153219743aa86e91c1e120c70ac68f17232e444c34e1393be20a2374caad0eaa37bc54e865d0bca0c7c6b785991c221ba435d4e118db637da707c08f1ac53816241849d153219743aa8e018dba1a3a4b0c9cd12c1) (q (ReplayFast.packedGroup 6 0x11ca497c98112e9205e4e18816919f270440b48cd937a205a465c9b9102d231e4df88168af3256c2bc48c592b215e2456c95d0af114464a685109157253c2884473925e11ca0d6c8cd0359229e46781ac914b232c0d64173918e05ca0a2c8c50289028e45580a2913b22b4051406f914e01ba44cc8a500dd014644e8050912f225c028488391320142008c88300212206440801090ff21fc008487d90fa00424bfc6dd12fd335e32e8cd6972f00e45cb4cb9815e360a5bbc81d16ed21d60158874996f19747104c8d8ce23ada644c665191131c616b8e2e98330d8407e4c13859e31c2606c67b1a19302e0208c1281b300dc06c4c058cee302a151c0870545064e0428192817700a405d42a1810e0a820e4c02b0391072e01581ca83db00e40f641eb807207aa255c03b095512b601d84ac891b00b4246448b805a122a2aec0890ab92f3e12e8e70931b0d444c645658dea357a019c0331a09130602084c0819f023c2b2402f805e033a5dec2471831276e0208c0481df00f407742b7811a0ada0cdc08b0335080e01f8202894300cc25041e1806207824dbc02f1ce526d628a8dee87b300cc1ec48758cba199c3348011039621d44ea88d0933f0b5471b499180ba0f7a4b3c7991c59241627985da91f713cc39e47e98abe133239cc4bf0db1116e1898d81108508163f48205089e1ce4228845a914313cc33b87cf0e691fa6102844f1be61ce6102844f08122b442078b1f14aa2a34205840d01060f8458a873916361fa4589898d1cce2ae445086fb057615844b389ed139a23ec482831501a2394a450cb1516322de43cf88a08fd3081439c8a55151a102c20680830fd21c1c2b08b6b130f12d426949679086327c42287950f522c3c30c861f162e12d458888ff89e6154a3f4c7e9163123e625a85a28fd32c54102840f163e1e7c39c8b1b0dbe102456883e10fd22ae419a88a1988a20823f4cb150e722c6c36f8205089e114c2078b1f059e2dac6fd80fc8e732c54102844f08122b442078b1f07c210d45458a1310ce218c58c8b1d0f3e210c4f689eb13de27344ee89b7130e26444ed89b51d0a1e7c36e8e390cba1d5460e8ca903d21a3c41582551cfd0d764db899e840b0d74102845508ae323422dca55151a23e45b54205840a0d6c5468a5506ba116c60682b5032e117a102cc8d16361ce458c86e316260d7422d86db14aa2a3450a835b0fd20aac33782051a06124c74542058cde07441028cb90da91fa6337845f0fd221a445087850f0e39ba3f4c66f0fae1f343ec80831d5605d436a838903e63a84450435d996e2b4458a845b0fd21ce436d8a8d142a0d7458d8b790dbe217c432880116262c7c58e8e6712ce0e3c1da83b9076e2ae402f82bb09361abc0e182ef11fe24b44f289f3105a192442049678e720d7458d8b7910be2c5436f8b1316d6116c40086db14aa2a3450a88a1103219d43388673070a009414889670fca15442a785aa91431a9c3548bcf0936076c02f435d962a1ce44338b190dba0d74589445b942a295439c86db08b62ef44508457055e0aac5468e6d1d25116e45082b508b61ce436d8b79104a2c6a5e7c6a70d52124c0e88bcf1c860092733c331066a3a32450cc8d16361ce436d8a8d142a399c74d83bb07720edc02f8ea9114221a2756c9cd11f522862b1880f0a4622845b54ea98db62a3450a8b1516f21b7c2b18b130f16203a74dce9b1d5a1ce436d8a55151a28541ad8bbd070a0e1c22f82171d52051c0fb81f3101e3a947504ead86b63ab2749c6d303ee3a4a756cc8d16361ce458c86e316263a6c50a8a550e721b6c5de83851d5a085c0fb81f30432076c1204e9b991a2c6c1ad8739162a1b7c589845f16f21b6c5468a151d5e203c2b18e9a9d5f2a3450a81990f15266e4ee899a9d37117c10c81db1cdf066402f4e6790be3acc58c435d86ba397a5dec8191ccd1fa639c86db151a28543f48b19056a217c4338b1f177a0ee41db805f0f2a2a3450a8563101e3a942918b170f522dac58a88a18972132a44ace9f0f5e01bc45089d7112a3a6c3a9875100a12ef63f48b1910be2c7c15a87950e721b6c52a8a8d142a2ef458b87a9162a0d6c754880f042e39bc0fb8ea1070a20647494ea9856a158422f8eaf10320e1c0ba8ea901053abe7498ea983ee085a5dec7e916320ad43ca87390db629545468a15177a2c547578ea506b619dc22f81471d520e22757c67719863aa611d8e92977b1fa458c885f163e219c58d82b50e721b6c36f8bbd16251fa63ca87390fd20aac22b8ea9163e1e7c3cc8b15162e19dc7574eb589261202757c6db14aa2a3450a8e938da61b447378cb9896e12cc74947e98e721fa43ca86db196e2b445468a151d5e0e3c1da83bb077211641db8ab9163a017c15d8eb3163e1e6458b882b13be273447d8eb50dc632e41778b1303861dcc75cc49b0d5d3ad675784551d693ade3b987350a2a1a9a75acb1b0e721b6c4124eb38fce1ce436d885d16362de43718b130cde1b44758c4b916d5399673289c89d5f1e547548b1f0f3e1e6458a8b171d5b19dc75487e70e721b6c52a8a8d142a323458d88690dc62c4c3b8883d19861cd43538517046a124c02f8bcf029a0e1a646cc8d0e713aae25b84b301062f3c0ba83869d531f9c39c86db14aa2a3450a885d16362de43718b1310a619bc36986d103ee) (ReplayFast.packedGroup 6 0x35662f28d589f4316cc55c4f9f8ab614343fa4f9d81923e627cdc09301b12f860e18be09f33181c2c84f978c0e2dd2799c0c90b2106ae0d58f329f2b3ab41784f938eb61fd27c8c6fd0d513e3e6558dbc9f1b32ac1784f8b8e0620927c4c5eb1b7938be0448e2e9f0f02cc7a04f8581f603f40a7819a9f070d7c6f94f8183c6328a256c93d095511be23784ac9eff179441e4f7d87d221127bdc541019d232646485da9ef31da43534f77916602ea7bac55909c53dce2518b889ed317b47b44f7196ae197c5a24f6f985e1aea7b6c2d71ed719fc40d4f698216172a7b3c5b1165923260c085e08327064c44c88c89ecb135c39a4f638b622a3a7b0c6eb19353d7e3b8883c9ebb143c5e24f5b8b662b427acc9cf17d61b027abc86516113d561ce882b049a0db27a9c3fd07f62e4a762c2c31d893d4630c8dc69e9f29f400c801d003625e27a6c5b1165d3a3e2fc8e8e9e973d046de4f4982a603fa7a3c5eb0c3e36f467288449e8b138c4a58051147600427a1c1670136044a7a0c5e50b213cfe0598f2c9e7b17945ba4f3b803626aa79cceb701753cde3d48b4e9e6b039419485a7065a0b5c16c858f08ea00fa799c711044d3cc66e38b0e9e5f12743574f2d893a164a795c59116353ca624b858e9e4f002c00785789e4b1c5c1134f2381720bd2790cbeb118d3c7e32f8ac29e3b2b143cf8ac09e372b0c3cc8ac49e331bbc64d4f178cc6198443c4f158ad615b443c4f138ce21aa2788c1b7047d3c3e58683e315c53c3608085dc9e1711a44a74e9b862a3a6474d80d89e13369c54848eb822623ac1134f0796861e645a04f058ab61962781c56b0cd6233264acc9505e13c0633f82330e6d3bfe1c8818f08893bf62b388cc9df70af41cc8ef981720bc277bc01d003200fa77ac71b0a0a1c82779c7570ab61fd2778c8b101753bbe2a489b49ddb12e43778eeb8f761b42774c79917453b9e48a89f28bef17ec2fb8bc49dcb0b6440d4ee38f3e2e8a770c52b09c53b7e2b5856d10ed3b76769894f1db715dc43e4ed98eca01444d24ed781ca308a76aca9b14c62f1a5e5cc9119261a4c5e582f29da719ac768c575129d37866f088209d9f070c3574ecd973a308c64d8551030a1912765c0e506513b262bb8575021a2e52763c91112e634541b64ec587f20c52761c6650f523b064a78ebf93d6210275ec3fd07f62f1a75dc0bb10fe22d25ddc10f17753ade4598896952b2a5400e8019003625b2759c48d002224e2757c65d0cbe2ccc3e68b349d570af44a74ea9925a266468a871a9ce739cc0884e9b9172228a749ca4d1d1b253c4f54e8b90fa251a742c65d129d39fe55e861b157539ce45f8b929ce339c430f8623164139c6597861b167939be16183129cdb08bc39d4e678b2611d42d34e538bd62ce2721c63b0c7a007271cc5430a9a134a718c23d1c7538be2ad8559178d38b606683c90601388656d874b15ad37ee03a80710c8937be14882950381360e0fe86d89abf08f475287369a833a9439a4d0d81021524682c73f138a08fa681c6ef0da132a6020803d0b4d31de2a684c0979f19946a04a5994ea296253cc3e907f22b3a53ac845149a38c2530ca6114e32d6c3a58b4894db293456e8d5d15b529a63cb871894cb06040944a6196b629445a44a5d9c0a1d2c3474a5995ca336c5664a55930225c4528c65f0d1d286650c8b550e962d0a526c3f9108929262a887e3148b01f43234a418cfe190e168881a8c7f190c03f863e947f01ec03b86469473200c4048734946b19f440d4a3189321332516c491099928a60c280ee944b19e43684a2185a2287640d81b505fd28663a287551681285609485e0942317ac5984a0d804606f427b873e941319f433f8024939b164c0ab858e86930d2430289cc940b03ac1944a018b6227024ffcabb0b622b1a4fcc2df007a00fc19649f780b604a24f4c041007e1b624eec735138a1e4a4ebc34f1565275629185250b2d27362e9860900be271639a82610e7d270e36e8ca8804b28b401249c19432270a4dfca15138126f650889be937728244de49b9946a26ea4d5ca311371265e51c89aa930328a44cb4979940a26024baca2512f125c6510897492df28344b8496d943a25ba4aec40918ed248e500896c810727fc4ae403593f200d2013c027124500c60188bce803b0074041401b8036020a00cc0190105009653680249387296401249c194aa00924dfca51004926f65248024937729d401249b994e200924d5ca790049265e534802493032914012497994ca00924baca61004925c6526802492df2974012496d948200924aeca3f004901e603c802480ef01dc01240418082009201fc03f004900d601a8024924727dc012407b80f6009201ec03d0049014649180508023248c00848d992462362037c97900dd22064bc8880929325e44a4489993562262441c9ab110521fe4d5887e91c326ac470487d938a21f24adc9c5132d25664e2896c91ab271446a48b9938a22e2459c9c5116525164eb894491cf275c47348d393ae234a458c9d7116123164ea88c491cb275447248db93aa236a466c9cd1199253e4ee89ba8a23277428841ad93ba06b2051c9dd014525364ee8970921f277448748cb93d2232a452c9e9114924b64f4896e914f24b44534173925a05ca0a2c92d02892276496889c922b24b448a44739302)))) (q (q (ReplayFast.packedGroup 6 0x27245c3883b1041367e1c782b901660be44bc833905e127e600983cb089a11541dd89f89783052c0944a5590c2020e84789aa804f004c42c886313560f2c03b807b004e20f4041864513561ffe009803d00821ffa4b7c1571b3e184a4b6c25d047d20ee36d86d512e90dae157820e804f0d4c42c899710c626ac1e5836b004e0bfa3ffc5ab1401009e42c899710c626ac4329093004e07744b840838c0e425201ac335057638a44104027804a26043cc8741006a020c01386830cbe1b8c3c487ff1aba210c0b8883b10423fcc4e489cf0a6232444cd8ddf0d221a3c38c8c0f0fee0684283846504fa22140378b931146252c476887909c22ef41658edc9077004c4c0879910860f8401f803d06620cb44dd83f907de0cd44b789bd12f20b3c1dd8bc08fff004c371804113da27bc1a18ddf0d1e392c3fa436b80260dac849898100ee010449182b9059e0b344b789bb07f21ffc6308c8f025220ec4b880250a32147c32f87990bc2210c4b689ed119a15a451889be8fff004c167896f059a26ec1fc8819107e424c4c08741007e01e403d87ff004a1f84216879913d2210c4ba89ed13de1b846418ddf170e1fdc0ee90288fff004c01f877b1012219440089710da626f44ba83370dbe378c694436b8026424c4c0883f007e010403c807b0a4a0dac40c82b9059e0b344b789bb07f220ec308860d137e25b42b4861f1d8625d436c86d50ffe1f8241dc013130200fc4918c61191e017c4b8802504d6099c3718799108627b4641902710410dae009883b0a4a424c4c08741124600d40418027212e3184647805f12e20094135865f0dc61e6417f833110423fcc4e489c71922266c6208a550d22303c38c8d5d10862f042988507034209f4232817112de2214451836b1296405a84bc611212b16cc4df50938026248c5d68013007a0d5406380faa123033c266508f802632a45004ea18cee1b625e0c01300f23a845e08842a11b069c0f6508b874a20ca5dcc489090e2ee24cfc3450812267a844c1c5057e0bca7c7c345065930867c78c20a10f19dc3e8901aa10b18a46ae42f78742071c17b5083821a0f9c0b950818c56211283fc0ed065d41f62c28024a0f71ea44215079894632da83bc629108941d6333866910f941ce2ed90718aa21cd20b2c16302ca211215bc289056d41be4018852a0db0d1c835c0e518dd2f8e5f187faa0d3316c49350679cca2082832c28104ea110a831c2c70ada253a830c3c10609417e2f8882ca0bb10841c2505b87420bbc82cc24f0885227605b889ca0af17e46de505581ee40142d24ffb87c63fea829c23b071941462d084cca09f23540e5504d8a721aea825c23b08420e32824c3a508853be61d18ef89a4b0ccc1f18d24a08f1e6442150459f1a20aa821c7af113d4106349903f88ce122a81ec401062a05bc422503b8a1620a23aec3ab0eb940e630f88450b960f840808386a06f220c48c4c55862a3154178503588ca13821d7c88312320eba819c6390bb540c650089aaa05f2fac4e78b86a05b232c4e3502b87760e12814c29b204f0cc41074eff87ce3bfa812c3fd1d29408e3d286251081408614e8e990fed407e0fb901d85560a6270cc1f508220cb200bc1c707420bba00ac3ff1d32210a009c017002a004c70c501b84761cda70ccce1135616cc70c89bea0330fbc18950179dba13826abcd57104140560c381810711404e76f901191a20722807c6610cc621da0bbc0ff01f605dc0cd500d8ed61cd2805c4d11ef61352804c8cb13b1401e2a485e0a00b05ec0cd4c6b838e31aa3bac7750ee6017a801c0cb0601400602d80590f213ffe25384a917293ff61e883d300bd3fee18a8e0b9c16205a7fcc11f0bc13fde23a84c09feb0e1c12f838c9fe71fd461d88209fe309ec0d382249fdf07743544fed8cb63fae7e5868e9fd3206c05482db00813f9e64889b09fcb0c547e983ed113d3f8e1a18ead0d223f8640982ee9fbf107c1c24fdb8a02122a7d9cfb30d1d3bae33182bf11992ee60e28bb8986b19dc775497f87561d84415464b8cc60afc4a745858eaa197436e879f186a21042c286bb12fe35ec4d9859b8c961fd22c2c79f186a210436e865d0eaa14e47ed89b313620d0c62d868f1052118c2c2893d0b3612aa2c2c50b126616142454fd580763f527edc79f186a210429c803b10863f6c0b886dd0cba1d547d887f5110a25047ef868f1116278432588289fbf14e42318623095530d63cf86dd0cba1d544f689eb13de0d0c6bd8c5b1bbe30743478c35194620a44158fb10fee09540cf850b04ea050c5e2889b11e2235c1508b9f03913f565e28fd49fbb17942c74fdb8f3e1b743aa828104ee328c5f187f69fb30d4c4544fd78cf219ec4c04fd58a7205c45c94fd3862a0a0418b4c6d8b22164c0ac8c6c983738b460d4fd18e0213425e1c6651785341640c8d049f9f006c00e803c9f9b1eec3694fcb8906163a7e4c49f17f53f1e2b485ca97e72fcc1784fc58342092411341a5834a072a7e1c9d9125a171a7e0c5af14a53efe48a89e49f7b043c08580ba9f770a742214fb9908235743cf8b4a9f6f34cc7daccb51ab93ece44588c69f63022404387fa9f5f0fec7d6c7a7108531863c28c609f5719944a74f23857a0e647914fa98e861a3a7b0c66f1ec13e9e32a84449f4b17fc1cf882c9f470e743aec75d1055) (q (ReplayFast.packedGroup 6 0x1bb45c14d35878234e2366c3371ad2380c548469d8d9a2aa434e8dca980711f42604923865e082c194469d8d3a2ab45b485911b1611e4601867f0182248a601caa11806362c24186cd15522a640478d65152236b426984a309722a7436f8d35154a1e5c3a18cd69a6b300c54c86cd1552362c04784d309722a7436f84a30906196c6a8898f17d632444e7868f104234d46ca8a889aa3300c54c86cd15521b7c34e8aad0cb635426d6cd6515222a8434e8aad16d216446c58479090613142d380a5124606d40dd870718062a643668aa9011a2a948138fe89b171a745568b690b1d300e60186cd17922aa26b2c6cd1b6d35466a58d5098071a643668aa9134e300a34ec9a70d3930b6093838a8d3b1b34554808d0d3a30b42d885b315222a342d185a50b1e030423e84c501e6248c0da8218985b1b3455485911b9520963a586908dd320641a283288d3b1b3455486e9156216c45488619104a2a8434e8aa51bfa35746c587450fcb27ac4f78c5b1bbe393a34ec8250dd2023c046807300ea30b454c866f0df21a743f24c2d904a2a843668aa9104e015402b86830e961e446168e150d9a2aa43748ab10b622a4430c8983111631044e788450b6620841f08a8d066236b47258a80985b1b34554808f011a1b6c36f880f09a61b2454e48258cee2a743748ab10ce22a642c28aa50cfa19fc49186cd155216c4548808f011a37ec412858f0b22029c05285e10b4e1c9c39684c5101d20963668dcb15511ba63668aa9104e015402b86e90e8230b454e8d650d3a2a643c886df0cfe19f439389231bea209441489df068638567f68dca9beb023c038807500ae130432084cd0bc2432c05385908d3b023c37c869d09a9359602a80570f1e19c43c94c2d80aa015c33b866f0f211ba63748c2c9a37254c2ae4c2d8d9a2aa4601c58f1b952096039807100ea18cc2f58a948dd301cc0388075104a18cc54a86e9154a17ac24186cd1552196c6c58b9115321a645e4cc2d1b952e463aa8e148dd32094038807300ea18cc54a85eb08f2120c02b86e90db61a6454c90cb098a1bbc2c885a7014a248c33f8aa10e962e4452e48258d9a3592374c08f011a212c40746cd8dd2023c0468055219a2a342c88825179219ec60186f3018a134c0f086cd04252f2637490cd151a163c23c88251532434455285910906196c047807300e201d454e86dd179219fc49180c51e9e43545588d1b219227b46bd8df51385435642e885515122ab43aa868f21a7222c4f08ba09793209454c90d1154a2a7436e86e9219a2a342c78483154235ac5e48ab110ba21545448aad14ba222c4f08ba118fa29f25e4d0d1154a209454c86dd0dd2023c68d8d5d13da35ec5e48df5894637d2868c6e9219a2a342c7808f011a01cc03a885b21a22a6433786710d321a743f250d18dd24334546859121a2030460150d180ae1ba48668a8d0b1e11e4341870310b621842c8808f011a01cc02a80750182248c33f87910fcb1f944075069a0d21112867c5f91111433602b857b104a432c047870909a9432e23c84a0a19337f44204d1b80e601c403a80570c32188c54885a30b4a187c68d847d152a13e42ee867f0156248a863c1270bc1209637e88250cde19d4047808d00e6135434f834d0406084a862c7bd154141de2b78e8d20ed3a1e41089c71766272464982bb011a022c01a82f1038602cc1098e8701ed430e1ff87a7108d43061ad80fca17f03fc07e80a501dd42f60658590a1771a4c40982f2a173134c7fb84d4a16f130423e847b0e6942d61e78bac93270f044c950b38e861c62858c23d0e7942be16782ff077f0ef41df805ea15b0b4433a90ab86060bfc35486ab02aa148c136805ea1531084853c7d510a53eb613b8faca14b20a4416875b073e224a851c92f13e1428633a86aca13f14940ac805e9db715d476d509d8972308c78c86d7144a037c33d803e9ce717442e38169026e39ca84dc2210e4142660fb86d2a12f2a0400d8019003a26ea84ad0950c9220b284ac9e5111e193c222508f85a20b4c4fc5029908631e40b282791725405e169867705a227a41678d050a3211dc23d86d11b761bc43c95007805a00ac34b476380a226943b14ffd8d0e3f827f4cb8117ea34ca7e7d0070bb93cd615d833306253bde3cb8ac298370a7c5e340138026306a76ec0131ff93a960098fce98c3004c630477580261dd2636c01318d939ee0098fe89c97004c79a4e3b80263bda6afc0131abd38c60098e3080f3004c03c4a3f802628fa6a0c0131a810d26009834880ef004c03b403d802600f203dc01300f500fe009803e8083004c02049e9802627a2713c0131c4d1e2e009878a9c53004c71d4de380263a92647c013191d313e0098c4e97a7004c5e94bff80262ffa60ac0131829017e009805e979b004c5e64bad80262eb25e8c01317a132a637b8a9c94ab05640a6838885f3316c4a788291d3e119c2fe85f91cf5020e0098a5505f201042c785231952134c38480829b3f1c244d54ca980260be403d880b019d3066314884094ab20d417cc2f9010527e60098ca885f3004c17c861100ee183c431819b00f629540678607007a01044b780f685f320f44fc82f9002601dc01e859102aa066c60c42f9907a27e44de8a55004a0be44d5483b8a2a13da17cc013103200fc020859105f2367c4bc8c930672) (ReplayFast.packedGroup 6 0xd4417f405787de3cd202ac6eb0da5014e6d3805700aa0b4402982fb011901c623d8d0480a7014c02a8359011603fa02ac34d1562014c42a8053069a2ac4556885b10ba2a94544875500ea01cc0388f4f00ae1a0c02a8323150a0b6c0f0808d80a602340398361204e0862191c3a500ae2a0419982b900a602340398d6513be3ab417781c306c2086410786f50372080a02bc0530d06023402a834f059a0b5c0f080570646083a02bc08b01f9014e02b808b01fe0d34558805310b22a24554807500e601c44d38f4f06720f745408a8d0d9a2724649869d0166206c15c82d51ac20bc21eec34d1562014c42c8a8915520cdc02b8a8d0d9a271c5d989c9192227f454283dd03c62da41898f3505722a7453e81c307820bfa5b4c9fd150a015c02983e1185229f41e082cf16d20bfa614c34d1562014c42c8a8907ba078c554833700ae2a3436689c71766022c15d831701a203f21eec9fd150a015c5548a8d069a2ac4029885915121b344e48c910d060234039807100aa01d410781c3153a0f741f08b691e9e0784018803505b639da5b4c1c315522a341a68ab100a6216454486cd139232445b4807300aa0f0416781cf132620f41208741183a36a254ec05316d22a3440982bb0d2234d453e4a3d878220f21eec08d00ae083c0e1821713fa2a141a68ab100a621645448aa9066e2a3436689c7176627246498c9116d2022c18a80d101ea02cc1798a7d07820f724fec34d1562014c42c8a8915520cdc02b8a8d0d9a271c5d989c9192632445b4808d011635b41618313062a078c0688217041e03d40e18d2314fa0bf41eec83d0e823074654405795522a341a68ab100a6216454486cd138e2ecc4e48c93011601cc03880750662015c542834b15020b0c1f1831501a20d547a7839105e202cc07b405780ae0d2c540405780ae0d5453e420ba06e0eca02bcaa900ae372a047cc290999015e1a68ab100a6216415d833115522a3454486cd1392324c5b48057071e38542c8405780a60d34558885905760cc45548a8d15121b344e38bb3139e377c4e48c9110ae2a945b48a3d13fa20f43a0902100ae078c1058f351d0e0fb41d083a3086e38bc3fe405780a62da441e8055069a2ac4029885700ae1a0c3c6874116d22a3434e858f0b22120c347865d153a1f3436c84b31cf5014e04787e710e60d6c04787e710e62ab43aa834d156202340458053081e117c1c78e65011e2aa45c085b31979014e03a807300e2269c7a7808f0fce21cc556875515520d34558808d011601540298a8507ba0e6c22f882b082a277c5408c831ca1269e4d38aa89b83032c2ca408f954a2ab40478707154934c611e8736811f023c1a68ab110be2a245468aa900e601c403a86cd1392316c4d38b9f1e9d023e1a68ab1011e02343a0874b218a203a546caa9069a2ac434186db0dbe1b8c54e8aa51a6230d425c8dc0934f16cc4d390bd1519370e06583049b6f277c4154daf939e20826c4c1f1064d35e600f802e9a8b0f8c6a24d7586aa35e26a7c84d0e6d351e222844b04ee0a8a6a1c2bb062d33f6331819f0d21312620a8d08970b1f0c67e47918f6a210c1408df6869b31244e38bb31392324c03a807300e22e147a7879115520d34544808b0b6616c45468a911aee35d454082bb06b6023404580fd01fe034470a8daf062931263c88aa9189216cc4108cbd8b622a346ba8a9098932e141a68a890d06015436d835b21a2353a5c2c34d15122e14546808b1b852e166c48791869a2a245c2879115392e161a68f8315111e463c8886315591e461a68a890b0a351a2b2ccc710850e0e2fc8828869b1e441a683831e1216642d68a8d069e37cc54e8dd91bc90e0e3c88aa90b622a44072808b1715094612882a2869b1e44624834d152236dc3c885650f2231241a68a91153a1b741c18aa4869b1b6c3418055197a2e14554834d1a86434686b81e0970b1b6c34e86df170a2a7265ec6db011a32f455486df153a0cfc6884cbd8db632f26fbc65d0d79312662483e9150a43543c84da78d3a206a624cc4921a22aa46d38a910b5a2a343848df69b4f43445548da70f21435634e8dc4a1a3312454e865d0d9a273c4e38beb18821aec42384a30c32188c2d18a9098931e4434e856515521b344e38c4118911b3641085b10d9937262f5872e9893368c6e44aa18eb2224a3c8ca810d061a74047808d00e6015402b90d1154a31243ca8aa115521c1440788610e821e4455690d514fa0d5c10b90d70406405c40d50d587de43544ef8b9ea1af023410c81af042d33a610c8217035e0782550ca8121a22a946248795066e33a44e38bb3103a10d441f90d7153a1ea4550870721b1436e30f8cdaa1b3023c046880f0ed621b286bc69d0de21b4c0f190190572206a674c69d10421b7c2d88a9d1e322a42624ca81011e3124554833719d227b464188210db61b7c2d88a9d09a612e45484ce999d22a02624ca8107de210c8688aa50e0a2a041f789ed21aa312453e50d59afe023479a81e306c2085a1c1cdd9070543463f38435219b20fc864cce110e1409e37a8203041d393e09e84449c2b02cc17880cb14f9380e15d82f09bfb1f8c39b4dfb8c0620b260dc29d183537d63d38dad87fe210a6cac3451c6d362e0eb83049ad31ed44214d65872e20aa297c52f0a7a1fd26a8c1c3183934e627a85da9707))) (q (q (ReplayFast.packedGroup 6 0x16aa0ffc425084e21340ff91670d8a01ec33c9157064a1b62362cea50d89465e1cd8075232b3efc1b7519385ae01da8c8c39b1d21463e0fa832ea31b03946e3834b1c86462e0fa832c974b1bdc2598ba4a30f0d2c8c351898556083a8abc01d0976455a8c3c427230b0384196518389ea1cd28c0c4bd008145fe0769158a2f741fc19790ef22b2457c8bd803ca0ff109c83f4b838cde2e0a8becbcb139145ee25e86d8a2f310241c35177984603ac8af4d619ac236528bac019003a265a8b9c0eb0b5545c68af86d8a2df1f443e78e50a2db235444b516b8c7a03b436785aaa2d313d487e5167897a12fc00c804083ff07fc33d801b0fae1ce28b2c01d0032006c4e046c5a25a29f436285aa9e1b31a41b785e51e19458e166833f1b39458624f858ea2bf19ec33c803ca2bb316c735515b8dee1b5a8acc7d70fb239428abce430b55455625a85a8a2a7107c4294c99993219628a8c1b90366084a821c7b12085453e1a38c6ea0930f0451e8301018e323a406c1f906550f26406880904dd0f1e1e483c700bd40a6064805e9ebb17742ed811f09da017a129c3a51252277c4f69049088a2e7c68c8253205204f47ae514d938a2a62751c3c31d4507460e886aa9b231ea46c88bcea2971d0c5935149871e28728a3c2390035451642b8b2ea05b19948165143871605fc095514187720edc02f513f8dd62a0289ec83d22770f141e1805ea273136c5e350d588120c9a68bc84318f2345a82cc25520b1275e2c784990b221f7485a849112f203240808ab5025a39940948a6500fe01f42ed89b50cfe2eb4119883d0e6e0e3c1e68795156e4354563886110aa1f8c5658df31b46275c4f59137921e38d286ac81d21a944d6095805f02fe0f0c1188384a16b03042c8405380a642d284fc053213d42be02990aea15b014c8564edd80a63b72752c0531d4931860298c608eeb014c3ba4c6d80a631b26afc0531abd38c60298e309a83014c6a0401b80a6006a00cc05300310076029801c9c87014c7214e2780a6389a3c5c0530f1538a60298e289bc7014c6f14c8f80a6323a627c053189d2f4e0298bd29817014c6054bff80a62ffa60ac0531829276e02989da80bf014c02f4bcd80a62f325d6c05317592f460298bd0a26715ac2b68b96976f2edc41051318dbe071c60e825905dd44be37787c5096e1b5a896c053063e006400e801b00821b5a895c65d0dbe1a3a6b8c34b1ae144a602986090c0a017a893c303039e00f2892c1530b21448e19c8b86a2430af419c902da05a2e1a88fc3410027032c009511d912e040c45148258cbe209288dc26903c144661a58ecaa22f09ac1824f3b80a6007479d4e1180a618dc31c8e10a22b014c88a863d0c76006288ac0530c7a18ec00d8e43135542ae02981dd2155444e5b083ef160d0efe02983be8027014c801830300260f6e134815907b54446136826b060d443e1f08852a21b014c5d687369ac3014c19586d51ac21b4a885c54b2213178c61c85db220f0534732510588420e1414888529d4f061c7535103908e44066be8df6a1ff18142f04d578dc6355a87ec73d0e6a0a4411f50f78e6a43dc39d50fb866e2fc287cc8b1116d43de33f828f047d43d6029849d16ea1a9c35589cd0a4a09ac02f50f38a8e11ec27b50f1804613c41204c2b8dee30aa877c0eb065d37be0e88deea1db0b7416d8978a1d71f644294e6582fa3992874c18721cf05fc2ee50e5830616921b3c3670b95438e3d48ac2a1c31c1c10b50df8afa1a4a86ec5590fe943661118e8aa1af079c0e450d58b4a27fa868c21b04dd43160748076a16727ac5d150b187f20b0c18d503781b601da417c82f1051409e2c28ac4a04307d46844fff813e04427efcda319ca35927edc1f304293f5e4a789eb10913f26417872e9f07310449688451082171c14285371a2d3c8655a82c315653c4628b84f89e130ccc69d4ef78ace3b5680488289d0f060c2144e7b8bc6176c0a681289cef016430b4e65815604a2728c05300323a92700c65d1c0138ee5628ef71581386606f802f01fd38566f285e30bb6053428e86169bcb14fc28980ce9bb30f642f185db029a372e29086169b53038c2d24da79e4236826cec1f5064d36160cd814f01f5360e0aa83de9373014c00d801d003226e26b6c4d109a6146c2504d618306276a6a5c295063f014c18f4d3580a618f4721801b0032425c01f803d065d29763858a5c98d71d3c6354a0585b228123eec0530292017a3edc7db01021f72686c7551c812ee60158bb899ff00ec7ff4193810a064a506c819141932f65118ed49953197c8594c978efa3f22614c5511a192f263328d4a96d319ec6c14ab18cfe42c2556c7cd1d412aa61a28e18954b11947ed4a9d85aa3f7a0d5c24d03552a661468f1092db06c44b64a918cee3f5a546c4d10a821352544c0530036006400e8974950b014c00d8019003a26f2540ccff14fb014c00c801d003627a24fec1f9169d269e06080b092c7014c64b431f803638ea029c0531532258c37e831f1551258e6708aa900a62f2454c431f8b622a4418f8dca90b70cf420a8326863f166418f805316ea2a6237fc3f91cdd1b361d2869d866636721eec2db10350d663118d5c869f0b5420f8326869b0b34072896286470e6c82242fb8dfe3612046c6251981022e0658355060501d61cd882a80e7) (ReplayFast.packedGroup 6 0x480c2628ba9003a006472889bf187245942d787091e7521be43783d909ca1784093837f245f3ea403c522d96f62b7c1998b0896f72dc45bd520f963e45c62d98b649f5311e440d49f78c3247248b891c9241e3ea442289ed0686471c2d78f7090df21bc4fb522987c21b6c8e486f7245127de1ec9203245a27dc2ed8709239d48b61ec85e0a45717844fbc01d003227dc25051bf968e2d6432f91bea40b2f0441e486f80fa0f642f0886f0bb6213c04084c5240948a67028fa9a45221144f68343238e16bc5a28b571f522d72914cb2f0b5e2d92902c6470b4e39940a5883c90df0f642f085db2452213c43787090c320a241498297098a0f8424186db239245c422786f7240a070c10751fd814e47f28b8d1710b6632d28b8c5a7015645c2437c3d90bb6213c437522980fa0204262884f0e06489c22784530c8e169c910c0ab2441489e427886ca44347f407f521b968e2d647d48b5ea433286441552118b0a2d72869c5b3163928565308b668e0b16cc58944e589ca43a400d8a1521a6484438250d38cea1a8c90c4705942a1394874801b084246b41bb883d136a176c30c82db08160f84241921b17f2488470286db0e0a434c5a38b6716b22d7c422874323a9434e50c90d3108a27b44f5834318b61a3c415922596020e9455f50d396922b2c5b08b0d21a62982911c1d304dd48864118a20a43728548d68377107a1394874801b0842102c4364a1589ca43a400d9211142a01f490d521f96922d6c5b08ae3243b0cd47f4521b803e16448fe91aca42728649098b46a42319fc9064a1589ca285490886750d46485490c801b024a061c2ef89b5047a1cdc37586f90fc5486616d8293242f08dc0e052158842108c00d5211942a13941ec85db0e124842909cb590e862d7a908c18700361084205921110d9483e9078b64a42320f41bb85e0a41f2d245ad8b0d16c22b8c19b8fe8a4132d245ad8b650cbe482250ac701142947664228843238a1e7c8ec520d852e0a3c39b520b8c662daa50ac02309420f64901805b142948167028cb5240a482630c86931306310442292078b662c7a65accb516c948165898b23169216bc65a5203830e05fc2ef4a15803e2852900c427084a006a8ffc5b115d147f60a48128a3f719d416b881a9f23073c0e044e59f22139403f801f1f9e04a40a48590a3cf2d1c8f38b5e99930af466451e79a662d62857c6d90372206a7c8d0af0cea1a8c8f385470a923e445ed51f98cca1af28fbc5670b662caa8facb170cca2c528f6c41510e5479e85786a30cea3e442728ba923ce473c8f651f3989e20f28f8c3c723df0cf417f51ed80fe007c2ef8129029620f443451e9898a168a8f3c6f9215f1394040807f0046007c1f084830db612841ec805b00ba04a48f4842f23ce1c0c37985df0c3218c42a890f71c0a218c8df8a19215e21144f689eb0686316c347882923d717e458951e789ca01fc1ec801f0046128402d812923cd47a631b85dea3cf473c2ef44e58e0e13928f2c353200532d65ab8b45169e2d8c83d8cb514b9478e8ef88429e6f3cdc5ab51df96821ea459f4a1d8b662c521abc3571439139638484e4a3bb188c59151d98c462c928e2cb610c462ca28dfcb5f16ce2cb45ac8b470e861a3c65a83589c0b38145a08665167d42be8578b2e89cb35bc27250af8b5a2c7a6b7c67507b913966b78fcf07020ddc85785470bb2139408f805f0b4613cc41e83e109061b6c37b91c5039a09bc14d82af237e47648e18ac8a3b328648ec91df139247746488a610c46471a8eccb611652188c8ec51e18c462caa8e8c2af04dd42be8e88fcf06ee20f408f83811ade120c55885db0c3218c424c805f23960f8430c86db1432476437b81cd04de0a6c10682af215e46fc8ee91df904227fc7a68b6d0672161458151dd9392271c6488c411f7229828edcb6d16893d367a68b64a3b32d845aa8b430cbe475e42291d5996a1a3a8e9c83d077621c28e8c3d90bb6473e3188b6aa39b0d5417f51cb96be2d9c5b18b591f6e2d1a8e4cb13163e2c5c58c8fb71635471e5958b23165234cc5934d6f8c6e471c3848d6ea38f471c272913ca38f177c1bb883ca383470456351c5839e37647e784990702047c857805f041a09ba8e1cb5f16162d645a383391fd147065598ac515862afc5b88fe8a37f2b1c5a78b57168a2d745b18b09074a1e5c68651bd972e0c4a83ed07d12e146ee0c1817d071946e60be80ab01dd46de36f8df7187e20828dac3f507ee2e4a8d9c1dd06a20c1a8d8c7ad0d7945d600d91749b4f19946d351af856a1bc410b5061859e41828d6cfcf136a17827edc1cf1fb537a637183391bd22e828d5c521078d46a637d90aaa34f16c456951a58f9a214a8d1c8190605468633b87cd1935467e5bf80cb0b2214847138edd233b0764183519b81c63942203c921080d015633780549777042c5dd515b8972456a8bdc63d22f546665ce8c230c7a18ec728509d8dde42728bfc0df016145ee31d831ea27f19bc89f5173819220dc0ad50ef8cde1bac87a4d3583020b541c68ea704be09020ffc1ff0c7a18ec427884b0d8a34d440c8a7c8d8b18f431d86c5040243bc40c82d723021b62877c201065e45ec2d08b688d8b0b6400c820121dd07fe0ff801f22e61b14212842722cd1b168b982d910a61b3c87741ff83fe214c8bf8c712302)) (q (ReplayFast.packedGroup 6 0x6c9205273a4de12741bb926f0856103c30484230336181c2c685e50906131426492710846108436d87070dee49cc47f8e5101ed23fe31b87d311fd49ce7028feca4e318cc2d143c9859e0f22937c3770e0200ca936cb6b0c6647a2935caf51b7a2b1a631c2df1bd6318c00c52699036290416980769383008427a89c0a4cf061c3188963003a0a5c36c442b8e0210aa932cdbd24bb2b144448ac2a4b30d0417f51f182ae056418251d9867e47628d9c88915e1353e1e391b298530b348f84a3f838201e247dc84d0aa510ae1bb842b1a9e061c2e9925911f62e3450ac551003923ee21583771a9e174c92c8187185244a42c685d5142a061c47d884f0c8e10cc51f90f701ba02c2614c5210066432c0118c290039353e1bb8d4f0c0e4974383870910d123ee119801b0cfe23ea930c2d9016149761bb842b1a9e124489486070992285426285e509061b6c38392650832105c81886f324c21f4c00d925ca063499c3e9801b2061499e47f8f012063006481852658e12181c439526387360e5c55b526191fe3c0492ec9b900322a240128971245319745c84cb595da31a45804a1588560ddc26291e9030e174c31892591ca2169a215c70908551c0e1e38300885732d430c870306ee10ac30385e507c2120c36d87072426472c41489df13b20d0c6208845142932d63848377098a10ac38185a30c0e0f8424186db0e0e1bdc65a52099cca178a381c84f0e05480e70891e3803a46fe00d885180322802381c42b1b3e0ddc303858d0c12120c26287030e12214287bc2d705b201ea428c5a30bca1b6c428885f212f3fb437b8e049fdb484c2728b6d0d1e222c4f088291ecd214642884289b3f01fc0bf89b50bc52146213841503360c72381c3770856181c304808100fa105c4da85e3025232e437986ef10e513965a28b6317222d72215c3770a42120c1ec84c50066432c010837f09ca178c0c3884f0e0610ac323808110c610ba215c5a710360c84431842a8e07213c0c386190e060074217863110ca48a2381c18717a61b6c040864710a218648e4829705261b647028289051e0f84381842b189e09bc0e19209108a27b41a186930b662d12381c18701021c0c323485190ca10ac381c81b0642169a272c3770a42432c01984c507b217941f084830db613946cf81871fda00748e786310e061bcc8df921310a13fb638486191fda1c1c8e54fed85260a5c2f283e10db61b6442887071431367e1bb8d4f87b200cc01089c186fe178a428ce051052277c4ec83431882285434791e289cb00841bf884f0bc50dfe0a6817f02510dde1bb849d06fe0ddc34c920d21ee1394428818724a21bf42498d9f138121461bf925d06ed0f261df830486ef353c42890e921ee0ddc1e4925109ca124403d86471b3f49444fc4d4f909e0dda1e4c85121ee0dfc272829708161084147920d24c2498c40c812709da0e2c2c880c300be0f0c384870710d50dde42890e921ee0dfc2728d3913123d742ee807912e201ec11a8377107a26e41e489971a9e1cdc33b8a890b0a1c1c0124d4f808200f42d4807900f6499492f43c989ca0dfc87b89891a7201e403d90e90bba0ddc41e89b900823d7411a803f09061b6c20f840f155a425c4de8a890cba353c1e4888b139e367c4dfc33710410f2636d8fed0d261d540e183c90049214687b837f09ca0f6490190c70bb6498493188510aa200744df807b24ca16cc79d52658e061bcc3f152638e760e042f05261852e2e3403c50f7a1ee12741bf90f70d324834272926118521bf40c38019003a49044e0526186fe43dc92ec699241a139469c84c50dfa439c482803d245716a44e04905920a006287bd22b09ca0dfc87b90e924b6497400c92371f9d497691584e506fe43dc874925d0922490451f525f94023cea92ec4e506fe43dc874884f24b748dc2ee522b89ca0dfc87b90e901020a5c5c68079098a16448fe80a50bba169c4278646a4232d145b28b6324222d3a87bc3d92406496491585db18521544865805d21ed48ae1ec922aa4b30a5c73690f6a4af126c02f52559afa41ea929c989248a176a928c0190a92431a4e0c9ab137e16bc4e0519195ea2d5c5b18b5d23222b1a927cb65248620826cbc2d31b2d493615e9196a45f2be49178b6686ff1c041bf524ba3d22daa78dcf1b1595491e57a8b5716ba2b1c15e8745232d48be5ad8b6123222b2a8ebc3c706093ea657a8ac7057a0dba619c2bd07220dba18ec0f7063a03fa437cc3314151bd6040842886ff13941f084830db643a443791ad024e0ddc1bf883d248a176c37a840b081e475c7d48a3ea3af186431891d68deb21bc27291ad024e49142ed837f21d2491c37a922f086149263d488488deb176c2108ba90c66007440d868114021bd47085247883e491a8ebd175003a26e44c091d712e1491e40d847922c949164da847700f547661668302996b381465a8f4d23b227b41a1921b14321a3c5b650e3a1c62b02921cae3066a2b2a8ebc65f0e96475a920c631003a00644fc523f8b46394407584bb008148f65ac87a916a148ee5788aed15ea3fa4579523986aa0c02437c86f235a05fc91bd1fd0b2148d61dd883ca2cb27e451f486f90de13943849164a4670064012523193d621128b2d16507b2480c24187070bb618648e79175003a006479d898112e23edc012516587b2) (ReplayFast.packedGroup 6 0x27de2fc8b168fb70f5451e87db0dde49b443447db8e0e1f6a4ebca5d171e34da3edc70107aa28f4262837714ca431c16784830db64c3c5589213256a1f6c5b585db0bc2232430c8631239641f411b81ef05320e1414d82ab241e275c1c788fb25b639044fb530f935600f403c807b00ee4c3461c91be9c8339048895217a42e006a631c73525ae1f8a532c2cf0a2a0f641df86a3070a36cc1e481270fba08d41189244948b02045224a498bb617844648a4914ca191c00f8c6319714c3603c807b00ee41f2985cd8106354c2695191ad136a4c1e03f91fca60b2e3c347530396060f8c56c43d58e120f52980c5f916bd4bfe2f088c91bd50f5638083d4a5fb31a46728da2a4c7217c5844fcfa4c63f3c55a52fb85a20b4c4d552f9864e03cc1975289908a4a243d492eea5ef1d143fb4073878e01ca975ca6d25d62bc297ac8fb1bc14bce055803c9e1f3c3c57c52f195ee17e457352ef95de0fa458152eda3c22d92975cd5d15e54ba61f79094a0e713cc83952e7845e4b96153826ea0e313cc83852e395960ce458652e1859a496251fc7371a9628fc3f152c78bba178431b89b4a5430db494cc16902254a461b9836f04fa089a8b7c019023a425e914805e9f9f0e945724c319862280a5f9c36f06e60f8c1fa83f70446283c5278b9496d345b40e44a09a2de2b424ebc33f253126f61618ade90a329f45b489e887ab2144943870707aa01fc46489b509da20f4627887110a24a1c1ea88c907b23e64059807f136a13b441e838f189e3b74262815d06ee1b6c31c92c724e21774950817502fa048c3ca872d00ee275c07e881b033a0cc41a582b9114228bc5538af5168a2d3c5958adf1612197417888fd11ee2fac5d986bd0d763c240f480d519fd22865f9882087ab4a4442892870e0e0ddc45084c5212e20f424c8f9924b60e3c8f98edd016647f40aa887107aa3f3c425825f2552443440c92c312463c844de90b5135526f685a8a09137a25d44dd897922460cdc5f952c3814a00f284bd28707b2176c9059096a2df0f8c57d48a1a5222144943837711424b0c92d84c522de4b1c3235291a522214296fce650b4d4b6e56b8adb15be3edc56e52d78e6a0a4439e52a795da2e8c56b48518e0e21444345175839a083a83ec01913722a2400d907d22e9425e01984a107b2016c02e85e111923994532801f0b4e29243238c638e76020411f48ffa37e3842428d0970dee1c1c262927118c618e426488ff09061b6c5b592db25ae206496f91290ba648a49538850a5bf1b6c2418707212e1bdc63184c5099223fc9388b6b25b64b5c40c84990c72164406480a900be48a496ec01b14014b6e31c8af5168a38445b18b4f16ba464c3ea865d0eaa1794954868f0b2226ac44580c513c201d456352d7a12e318c26284c911fe49c45b5863925ae44a440d85d30cfe214496cc7d51cd94b5e84b84c5099223fc9388c630c722dac24c85910192017c85a8a010cfe451c0e6801b03de070296acad7157e0cd417852d3803226e4544801b12e200943aa912a98c71c1c6318868a5a307340e052cf81ee03ec1ad819aa59701f43f14c638e0e425c6ec84c9098a0ddc93892cb0c12318c89452cd95e636f456252298faa08bc39b4c6391fe214c3ea8c630cfe1cb42f192832063048c03b4c6390e6214c3ea88ff103640c40dc8c6300ee02b405781970311464e5a28b63169e48a45ae41b9855e06f40e681b904de11541074f8f85b2464a631ce511a96006c7c78c62a06349a481852cb8bba1c1c6ec925b02fa4b260ba90c110e54b1e8d28677114218e44258aad0e6e0a3453e516f8cee22842d18c230c6a39448b787370db208bc54c52c38cee228401984a107b2017439e88c9228e43f2752d2c31d494b165c78074a58707d41a58326a583214c95d85daa12f1c1c84b52bf83b20bfa95bcad70b0a2b7284bc86909061b6c95b85e5098a49c484b52b7a56e49b25fcc2d117f14a0694092bda35a4a4c2c852bb8a9626d295cc25f06094ade94091ad0b2218e48fe52b5a4e22daa959cae507de2b32958d2a30b214abe773836ca55b0e6c1b952ab8b4e02944fc52a98cfe451c39b52a78cfe08cc39e529f8232048c94f805ea54b169c40d80eb0cfe00f2951c5db25261782950c5dd24b61f74053929f9e0201da94ed1fd06094a6e1f18ae09e43385c790529986520c9c01e81fb1ca14a5e1fc8ad0a5234a1c94784c5250e4a4494ad1ad1f324a4e0c091fca5234a1c25083d900b6178473285a716d54a3e2ed928107b13a9600c8ea5063e0cba5b8cb71245a2aca946caf707f22b82945d0bd13fd4a2657883e916094a1e3038032a50b18dc31c9202a507006409452818bb6496c93fc07f1369499e5ab8e1f8b662c5a65ac3e31601285665a882d0e5e387a47dc8fb0f3e1e645a548fb969a1ea45aa43778e120dda23ace0513be27841a1835d0d1e2d045a18a69167d10ae147828904dd0dde215837711f6124423a48fb88f211dc39e920d171a0e042f18187142911d6264870706ee11e423a84770856367c93388fb0fb62dac438840b003a18c42a948fb8842007431b88faa4cf2dac93385a289cb2d145ab865f09c949ce56b8335157d49be11a873c86ef0ddc937860724e649f63838868a4f72e7461186311ca1367e0c38d9ea4f3206c16e82db13f149de34c881aa4eb))))) (q (q (q (ReplayFast.packedGroup 6 0x43f613487710ce2075c76e84ed21f94c965738da315f54c8e303858e8c070d744f746018c061804449532181ba00f298fcb7f16d54c7633386ba8a5f14bc29c89b31af62f2298dcab9066a2b4292cc0cd24b14c661cd82bd06d94c563508bf4a61f45048bc530d866a2b82972c8fb10854b4e1db826107094b1e19a8de0a2f30b548bc4b7b96f62d9294ed1290bb939de08f83de975339dc5d4529b883a106c00d528985b60e3414c9285824a006a616c2dd185949de51e81df17a5339e673884286ef128c6bd8376a4b344a42ca52518b622c9a925c4b1090148169618592a39f17742ed811f09d2017a8e5cb591b422d7a8e4c5e52383135c2ed4617824e26247fa83870bc644a40ac85170c2d444e894858e97372e6c03d4f3b80323cea80dc7c12035442627987bf0e6942a61d5882c8d8f0b3c00f812713120314363860503be0f22838cff5225139de277807a937713bc00e46f380ba39da363c5e30a2e0efc6d9838b051e09021eac26907bd0dee339867500790dde5a78bc916ad00965fa86f306ee2fd401290a9234a214c95d87d70d8e43ac1bd907107aa44244dd50718a421cc42d185e3024a41c2876c01d024a178a854c37b21da181c85450ed97ea1bbc4344bf58e122fd4854c02524953fb658483a5158d37f676e925894f329e47874bf58e120dec3039129004a14841bb849d098a2fd424883d51fda37f4093930f05b608c41c2914110e53fb630391291fda206433f8ff5024e4c3a837d29b15ed2fd65fa8377004a41ba838d1e31e753fb63039129046a49bc2eb8fb58d4621ca5fac37b0c0e00942f2837709061b6c383849d098a12441ea8bf51c0a168c7f64bf58c0e44a45fa88190cfe3fd4093930c97eb49bc11a85d709e641cc7fa8bf507113d3e020803d0b5137f62f190731fea0b7492242b38566450413746a3a2820e22012c7090d463ed431980250e0e3d3c24186db092618648e485b31bfa2d927dacb6b1e9f124401246a3804a11e41bd85d325ae3d3c5b5802506f6174c23c92d720e2007431c860710d200941bd85d308f228e2012c37b06ee0f5435185210c321b6c7da84a124ee1be437582dd05b6482c0124fb58baa44a48398ff505ba3ed2839c2db04620e327dac9f900f24a148b24f4f8c6218d400e4bd58aa21f821bdc70906f51a668a08bd500bd0dee34c837b08ee176a6ffcbc125390dee34c847700420dec6ff85e11192481265accb515d93a96944884086f71a6423b85e11bfe11e441e837b103537f65ab8b4516ba1d0c6fe4dff8d3249f431989ba9bfb2d5c5a28b5d1f6a2942631c3b717a92ff642289851aba444a5eac22d25c92dee56f83ef16112ac65808cdb15ad28fe0fa8298937712445b549978bf220ba4c2cb0519b62b6a4bac8c920e64b5c00e47e3837e206a34cc7090d321bdc1ea86a306ee1b6c51f8701132e1c1c26289bb12ea261486385e100f201ec1be873b10961f8a4bacbd50a2a44ec4cb897515124c3a4ddc6f70e021c1c262837707aa1a6451f89971376261441e90c7261d26ee37b87070d3228fc83989bb18c6212c39a49bb8d321bdc3808707098a0ddc1ea8a3f132e176441e838705ba4c3a4cbcab10bb21bf24c2c8190bb237fa4bcc2db130925d65ea85d90dfa41cc30c8bf5071a08d411d805f02aa00945bd9250804b26ac4bc8975004a265c4dd879f1bc12fd616e837900f237f25eac5e106fa1cf237ec2db0df92dee0c280b0951318e416e81272096494251fc6990dee0f543518377090626242ed85dd1eba4c542798125046a2f543838a3f070a0b6c87689ab00f225d401289bb17e928fe11a812513122ff41db8269151228fc33f930c95130494854801b1e762a247a78ea5004a2dec5fad2d317ea2e1a5eac3d50d323d7411a898906ee2f541c282db008226ac01e85ab16ed2f5634c83d517fa332a34cc7070d3126060f7829890d7159c761469987aa0ddc37b869913022f544358eef0bc2047c36d88c923a6186416d84832396470490c838f070a08c411b805f003612648e751c193be27641a18c4114c2419e47d884090d70b6c435930097ab2f541ea89810d460ddc262927120ce215c963811f05b64a143e58237070a217c1ef82a9053206ec40d506786ee4b025eac3d5258e047c092898105b61a6437b86a306ee1b6c2629271258218dc00d8237070a419c1e18bd500bd419e16d92c7024a4b0431b801b046e0e141c781ef023e120c5b5849900be073415283b7041e3a9419891c120ce4c5e5ab8b6313ae2d12833d21320ce470a980c5db0bba145408f805e8d330f5434c83dd13031bdc1ea86a306ee1b6c92986191dde431c4d5897912ea26044dd9301132e1ea46f049bb807a00fc1988335065a26ea98ac3d5256a3d72989c2dd1035279e6ae879913cd4c462a685510db121ae118838507860edc43549718906494c30c8970a60318cc03c9284a42f0b6c33d921703fa006a4b8c9ab12e200944c08fb7132d4ad61e1883ca4db08c40e04dd18e8a37447485113a2262b72915cb0307de2b62731d301163139064cd871a8dfb08f41c646a387aa0ddc16786a30dfa14842c69129077e398c1e44a65859e0ed48f247db96021d2c58246fda17a1a8e1ea82cf06ee1f6c2908033077e1a8c26286fd070a36cc18282ff024e17543ee80f3046248aa3edc7090fb5) (q (ReplayFast.packedGroup 6 0x34f41bb920e9e6302dc5dc4ebf9c9213821bbc6db0e020ddc59f8b450e0e49f475f8b4116da2d0c9c78f311f0227b46bd8c83179220842518b8924e53e0655f8a5f152e32c483d90230c32189c6e38ad724e60aec1ff8821205a22144e7894117d616745e44f3187964e4c8b2883c9d7f0ddc380870724fa2d1459f8b430f3e1b6c97388711d7e2eb40cc8f3113da320c41091db1ae249ca798cbad03321de4420861923ba35dc99b92a69d7f1c0493e8377168a3afc01285b30b1e2c4a75fc6070e09397681a8e49929223d26a8c58f1635319632e8c649a7b181c2ca91d323e613b49514c65983a2ee434744c78bba16940558bc0879b379406785450e690dde93e87070db64e3c1ad83cd169e2d743cf84c716ae319430c8377106a176c26b8de5195226741a18d7b25fd31963a190671b22279c4f681e3053634f21bbcc65004a1c1c1e68b5d098e2d5c3a18b4f0f3e1b6c9ca8cb10c32176c26b8de5195213341bb899c98cb1c1c1e68b5d098e2d5c3a18b4f24fa4e3c1ad86db0c162f4c62782af18ca47848338d9113da078c69ec3431aa2083a632c0250e861e7c36d93951c9232c40e1861904de083c6e38a49851a06dc10144c7a71e49f42638f31175a06641ad80ff01922daa4b8ceab1d7d131e380870724fa4e3c1ad8a490e0e0f345a7927d271e0d6c7ec8025098e25c441e44c7a4962d743cf835b0c0e182c5e98c4f055e4d649ae89ab15ea037c07d80fd136e065c6328019019e2aa42668adf09462e8c6be89c2879b1c04383927d271e3f641e68ac11cba4e1c5a588fb169a0d6c36d84c7106a34f441085b3066a2c5456c85910b1e41ac9844d3d9392271c4cd8c411952357426b8d3c9cbb4e1c1ad84c714931ddc5d6860d033203fc07e80c902924142263c025098e163c50e49718776313c1e784ed0bc24a8c73280fa898f181c50e43cd8e021c1c93e938f12e20f34524865d06b639742d984c70b1e12646c6878d13060abc1358c1f1f02083a524d27d271e25c41e68a489e6300945ec8dd324f929260128e5d0b1e292272ec607149316cc263c79f040a2c5c5738743272a32c45d18f30879b1c04383927d271e39741dd8c4f079a0f3c029860b09da009429384c714924b7c2f04e5d8e021c1c93e938f06b639749208777175a066407f80fd019205245b5905198ca033c2f085dd07b24142920ce5d107a49f272ed27d271e181c3058bd30ef20abc9ac8b6b12e21c1c9c78fd90db6397441085b3263635dc0728dc7032e490272ec9c9139e32445f589c325fe128c72e80ce97eb049c03d49718e0e1c0493e938f27362d5432e85b31632181c85a85910b1e032424c8491261236344b8898305b6310483d8bf500be0f84969539b86b64e6c1dd8c4f0c1613b4951845901fd4e6e1ad939b107a2eb40cc80ff01924caa9cdc60726554e666bd8bcea72b1b6c4f689ef068635ec6ef9394a72f09a4132820ea72b1fd42aa92ff8db619743cf8d8d011d392632e879f183a260c6488c1f13621aec72487f49fb349f43808707271e4b9c1e58351272620f42169165272e3f6417f830705a64bfc16880cb272a009a9cbc1d900be148c98f5165885a0d4485e91651fb20bfc97f908f272b37941ec847b099945960ec81cf00be147c2918519099a17842ed84b1197245929c9c3510796182c5e981d9055e4db461482ff05a2080c146883504dd4b9e93e938f06a20f2c973883d175a4e460638e46a5cf0f2c3058bd3106a0764157936d25ce30a49ac8202a3834704654538f8e0e21c29c6c1d900bd4e2e4e28f5ca2ff049c16e917e85f3316c41582e505f14e2646a81c8a70f16c4592538596fe46ac248908ea3572dfc85e91ab23c9444e24c9112a31307bc8c453838062083a9c0c3351a59070611e81c0a6ff3964847537d9632161458e537b965216145965379813202ea936c2db24d94dde6f19108a6eb0b6c1c5428f851e0e1a9b9c2bd11954dc61168384a6df378c3e08e6ca6db0d440ec820ea62735ac989536b9fe234aa7abc3e91ead4da61c8833908854d9e57482bd15754d96349850d0ec904f609e8d469b130b5c6c451839c62460c4d5876f1bc613d48948ff8a6c72ad47be8ab6a4832aa49205361838a4a425c7cc6b171e25fa8bfc0c122fd4d7e2fe875f10514d7611a8c2d26b226aa1cec761073a20aa9adc07b09f1442633f910926b6006a8b4c0230cfa45a29adc7c125514d660e6823304dd4d5e33e84f513894d565778c6916054d3e0b1865892a7254c9a745898b120bca8c1ce31135619f48c14e318cfe0b6c718461785ba185a9a9c7b309521aea19ec2cd067a0c9a9a8c41d08363cea9a7cb930aba063c32c4f5da2523d72911c2332445492e33e84f524954d3689480cd0b214d2e3b684ed0ac61264302852685970b2c67f5349810a021c224452d8a5a1aea9a3c5630a4d4d1676e883ca68725442ae4f318c322b443118f30a68310d4436533f8b662a2a99ec50f0d1d4cee11a805e9c9f274c44789c918b60ea4727882ca077316c648875f207644aa99cc03b00721afa99bcbd31eb937ee1d68dfa9b1b1b6c2418d8d17e94cd629a90348b3b14e42ce933388da12aa998c0250b1d4cbe7f88720a393266c62d872f23923022996c4b100814cae2d98b18a64f16cc57d50fda1fa4c9a994d1f310e14c9e0ef8bd31ebd) (ReplayFast.packedGroup 6 0x29bc517867f0cfa214c4d583e101224c6443e8b7791d23f12396cadf158e0e6c4f2888f13b22434584922d07c6111461993190322028447540ab8f0e0754356408f8e0e02ac5bb938b1aaa023c396931527422dac2ed854b251e17726aac70706ee023c055872d262a2ddc9c593a1273d2fde2a584f896ef355404780ab0e5a2fdc5bb53a583ba47626aac08f01561cb46e98bf786ee216472a8f911aaa17742ed85a517ee1bd49474d5586ee3e4472a88590c1618342d28e650bc62fdc37a8d5497ef395487280eb064226ec5fb803ca743181c8c14e5d8a56088472e82a08e5b1c1c055872d27164e842ee85db0a964a3c92d8b6aa74302ac396808f06ee181c9cfc60b0c1a442e5b5910b1aa94a3e2d28e6500b6168c25884f8a3d32dac5e98e551f2220d48f4472d8e0e02ac04783770e5a4a3c2c78b6b241317742d28f911cca131c904533d97b232e45e08129241310b441e472d811e20d439646f580fe1bd2396c08f06ee2164047860d0c16181c05583770e5a020487bcd5516d5439621288528e5b023c306860b0c0e02ac1bb872d24b243465b58f91a1ca39525ecc42710a51cb6047860d0c0e0ddc03f8b710e5a10a493e4b7180fe008427781290bc51cb638380ab011e01fc012860d21ee206c6b581290bc637942a384cc815f052c02f40ab8e02023c1bb88590156023c5b885dd0bb61cb4391881b004a20f40578bc127422f625b8c37701561f543e9808f0c0e2f4c3bc802516e229045b58d3b8b4a43440748e5091d7110c222827302be23aa5b8c08f0c0e02ac7c88f2116e24e545b586db1042271c5d985a501a24c9c9048d3b156548267848f5a9f23023c1bb884d17a61de4012860d0c0e3e4440d82d705b22dac868d24b1e9d3e4640c872d2412248a055c08f06ee2164055450b8a164cf2625cabf0cba2b02055c377011e1c1c0558f91274a214c5d58425084e258c7288c4a81570ddc04780ab138e2ecc4e48c9319224e4c9cf8b7116d63c842d28e55274e03441f08ab527022b3285bc2bd1a460e449b481c306da0a6c86840aba7261b6c4108b6b1b8e02ac5b84f91815642dc2ee8d391756176c2769345175a1c9c3958119023a424c00d81ef1f2142de1bb8bd30c1620d441c8025275201fc06790b709994ea60ec885323d310ac21440aba3d2492c2d28e5514823a1c01e82d30156206c2ee85e30e4e2f4c41c81d908554e9e36d91e92496169472a90e501a23a1c1f08081062a2b6456b8ad1148e29fc5598acf1df20e444508fd9016e4aa43a08c64a73f0ddc047939310a61094213939f16d54e965e9883927470764970539fa3d2492c2d280eb1ca20c847b5807aa727181c2ee925b1a72176c08c84ed175a4a7a9c5c07f00fa1f7a97fc6bb094649c2885c54f221537c60558df10bc6145c2ee5265a72e117a8f6c4b524e145be954916f00f129a63328a68a3d7395497f85a4811f1c0404751b3a4ca46cc96651c189e62712724d1ed10a538563fa84d7094615542a949f789e6277212fc179030603f2047c25f011e434a379ce490541023e38393930f120094702825f0de61b6c9c58a1d0f2a484c70a808f133a277c41485e51cc647ac8e089f6811f35ec04753938de6097c1bb93930faa4e7a9d0c5dd02fa16929cfcb6b273b466c2d2539b86a2073c1834f9185a23e429cac5b315cd1c0e1a88702a7271c1c379938a97bb13b45ee538b90e60ddc429841708324e4c72885a493731f7c429425f8e0e097c3c480250de60ddc439938b1372214c3ef807d23063d9c30286091aa94e2e383825f0f120094379837727161e543ef807d23061e2401292131c0a1b6c2f286090c0a20a406789df1af6355404793869aab16949388e65096235529c5c70710e60ddc9c5841910a54e2e383887304be1e2401286f306ee460c304860524b2105c4295331866a469a4dcc417083226e212fc3770e0e1bcc439938b2726097a819c2af08bd097e9c588530faa478c12f90330e464cc212fc8530faa478c8948605055e033c1ad819701fe117c2c6826d04be13345df84c0a72721cc20c91ed271f113c22990bea71716948f4924b25fe39543ea8e5101d205f47a785e3253a19fc391934d8372206a97fc41721ca3942379c7070de61e24012837725fe214c99bc5450a9e133297fc07f10e647b4227845311f242fa379c70706ee13cc97f9337269a1bcc3c9535d8e0e21ca9a6c5250bb54cde38392ff09e60ddc3e980810e6a1cec33f823f0de71bcc5d552ff89e60ddc3e9808100fe2eac2f18609225247f40948873003e0abc42991ed089e080c97f826b041d4bfe0128592a5cf108c30b8076a5bf05d40a39282a41f145c2f1511f859a447a8c1d20f0bb92a2670887cb0842460c54492a785ba41c2951c4f3271549f672a8b6aa0e3175483849f793ee2d6292cd283003a3552920c9bb09f1439631990e4a43f108471880789903044c64082a2a41f47f42ca51e1814e164a4bac67d09ea25d28b8c05924b145969a6805ea0d73f645b5505181be00f27ecc6331a7b3d3c06f85a486ef1c1c1bb870116ca49f49c78d3d22e22c7c3038fd9159641442c8858f0906148c984921f0f1a0b5420492d2a0a30ddc93e9171163e181c9984d3d86ee2d9493e8d3d175a18342d98f33163d3e065f58ddf0f4637dc13a87f69a7b4e3c93e8707004a))) (q (ReplayFast.packedGroup 6 0x1352773c3e91b463b9c61950318a321e327ecc54709a53e5645e81129f2339740ee8219042a0aac1014f31844634aa77ec1dd25c134fe2b98d3e9cbb075c8564e15a5ae25b439e4dd38dea214a6e8d37d1625094e7ca82529b4f2afc3a18ac29b1b32e469dc02117ee178a686c1c511d531560809136985323c41504bf18526080a4fbcb430f3e2d22491c07f259523662928792906f19d4321472d80ee01ec03c92588e4f010403d909089cb006c91940738e1201ca263c26304ca0c1221fc1af007d10e694b8ae686ff438c56542cba3be2d220dacb170f522c7a039c70100e5040e2ed91070bc5023e0ed826e80e7023c5a7870706ee1b6c081807306fe040c42c837680e7040c1bb885902060ddc04781b50fa61f5479d841902ba1e545a78b450cba1c1c57a8b5d154e28bc36d8b630eaa01cc69c85dd0bb6048c08c817d09da1c8c4d585a5087e017c0ce8b2b15be0abc1619359071e20ac4ef89e11af6131c4664073811e2d143838b5d16c61d5457a81b506ee1f4c3ea8f3b02ba040c3ca8b4f0cba2a9c51786db0bca20a48c989df13c2120c6bd8727158e01cc58d8439165635547c086bb05920b2a21cca411a7501ce5a7870716ba1d542f2882913be0d0c63a81c31af6057432e86db0c0a10e4614807315be0ae472d84e48e4f1b6c3838b5d0eaa20a45a789df068631d46bd815d0cba0af40e2843909cb1d5441489df1af627845a7865d154e28bc5958ed5098f3e0435d857319fd10e61bb86db25fd040e0478707098e1b6c5ae8af516122d145ab8743036a4e2c3ca8b4f0cba29bc51781030bba176c92d810123fa135c2a58b1b14d21f7c4ce89a1133609c41a18ead122a26c460e87f70fea070c1278439158e476456f928f0586355221ccc3307ce10e477d8e2e820716dc36d808f0e0e2d7457a8b09098e040c303860d0c160ddc88581b4898f4d7404781b506ee1f543e98f3b098e290441b88350e59131e272935d011e06d41bb87d50fa63cec5a78b450e0e2bd45ae8da91656374c5848ac707220af43ea87d31e7605743ca865d154e29bc51786db1a7217742ed90e9106e04640be84ed0e46067421f805f004a2b7c91682450b1e0f8c2638b1b0e4e33fc66b86bb090e12244c7887d19263bec44b44e5836a1d0439684e4906f34e481885dc8e5b0ddc01287d30faa290469d931e89cb1d04012808f036a0ddc3ea87d31e762c245a78b450cba2bd456382bd1b52139469c85dd21d204040be858f087e2c6c56f8d5507c6244461944e5811e06d41bb87d50fa63cec9ae8da91ba5131e14e81e9088637dc60f8924887f3e3c49141b5811e1c1c1bb86db098e06d442c8b4f06ff2d8c21a8b4516ba2d5c3a1879715ea16dc8e489b10fee0a6c1bf85e50bba176c26b8c09133a0d741a189e118ea464474881c306a20e3c18391fd083205d422f437f96ba2d5c3cb8b450e861fdc3fa8b6309ca222428389df13c20d0c1ae8c7514d2303c1278e5c864302e479841b586ee1c1c0478af50b6e1b6c5ae84c71612040c8878b4516ae1d0c5a78797154e29bc51781b50bba176c08084d714d226744d0899b1afe35ec48a89b10fea1fdc2ac9209267a2cac56f8da10586129c1b7843f17e106d61bb85b70db6023c3838b5d15ea131c58481030c0e2f4c0da83d103b24b848f441b5811e2b1c1bb85b70db61c1c5ae8af5098e2c2408186070c16183487b808f0b6e1b6c3838b5d15ea131c58481030c0e2c6c30682bd168a2d5c3a18b4f0f2e19741bb8b71036a0c845958d550ace26744d98da71c2a29a2190ce550b4a1bd4190881a836b2f4c3cb8d6b0d02214c1bf81bf036a20d441c85e304de135c14d8a690fee26644d74103968a2d5c3a18b4f0f2e19745538a6f145e2d8c6b283971a1a277c4f093171ba227dc14f83431bbe0d741118c750fea29a428384650a5640d44a588d900a2221400881c907ce040c1609196898f0ddc3968859098d1c9e06a80b718a9131e1bb8d8d0bb613b439685dd175634e404784c71dfa2eb441b811d13561c9c0a48bd985a2073c1824727811e0ddc6c68bab0e5a17745848af517b22b7c1f182c31a724e4c58d8b4f168a2a9c5378ac7245a0e443938b6a9dfb4a7c8b78f3a8e4f197436d8f910b4a3f6495480d11cca1d0418a812f12063244649868f183a3cc417844c786ee1cb49c9872710a6439c41e84c716d53bde488836e97b32f648728f3a9b1b1cb45e98779011e0ddc9c98d8d238248a48688f3a9b1b1cb45e987791e020ddc9c9867d20d5315e20b84191e751cb60478b450e0e2d745b1875515ea2d3c32e83770e5a2eac2ee85db020213b47248adf05862f7458491eb1656315c5638d8d1aa22c6a6c6c3c706a2496c8b2841902ea40ca6a8c5f91ded315e0478b450e0e2d745b1875515ea2d3c32e807513be0d0c6aa8d8d1aa12f7616183971aca0f8c8ca472d811e2d143838b5d16c61d5457a8b4f06ee1b6c2f288292326277c1a18c7503861cb4439835118ae2f744ee83c709ea4bec17f4c579032315c4294d559dfa2caa4fbc29d0f463432396cb63168a2d3c3838b5d0eaa179441489df068631d456381c5038e0af44ec890d13c2377c385865d14de28bc1bb86db0b6e39247c088cd08ce1cb421a8d5517ba27dc8f58b2b23ee15cc43e801111e624e415093158916156c3fe4d558e16) (q (ReplayFast.packedGroup 6 0x176464384f92282514a2ecc491096619e436c8481051a176295cd2b9107a44ec1e19112a5731e2431c86372572500427c913b28a7431ca1f8078a803126499152b989224c8a7aed3f51eb93416780808109e6500403d873b1a0a03144b692b8a8a334e42ed85dd09da04646f1929e97eb1f4c2798c1117e94ad6303877925694a6694c8372a89f20541b7544d8cba1a3aa25c73b04b6203aa24c3ed172d511e1c7943e9a770ac40ec8218985b365c3964265824e1cc469d85e30a7e203c12d82651859075633a81d50d515116630805f107a09a4354437d86fa2ffc41e544385aa389454e544181960c1aa1fc2db003608dc90a8384a87b10948c553d3820616928e0ce650b4929f63e691a50cee33848948607238250cc439841914f94e4e33793e1136a1a9c9c993d2a83301fca0c543b96be1b8c5a34207855e117c103826ea87319e433d8076a86f1a8401254358bb6020403e89b5230550ce8759431882e21caa17d24716c550b631b863914f94a9e21092a700f150ae16d80829f6b44a430286070baa08b47da4ba9a7c219ec5d44ddd832e3772a14cb57168a1d2c5b152d5968e489496a5427874a22826f6c67b1bd950963989423a846124402093bea847163c3028727019e12cc2655421a35a163a732c10309f23c4402d8e64a83f07dc36b541d83221112a0dc2cf07920ef412e838aa833214c0bf8f110bc611ec51254178fae374aa07c2bb074a503aa0ac14f217d3fde7fb93bea827163c2c986050692030433e8726a8230b5483853cf8c6e18e400e508b874a4f3a7c6c3a521160aec1998f8ca5470d0c63a4bf58c6e1f4c27992a30bc619f45fa414f8336053c892540f9f1a422a71fc7971c7d50360e28d3ea81719c487a54098042008c16f8a34a80f08bc1528298a80b03042c94fe79fce1fd284cc7d12131500e3e8873ea803178c2ed814d16e14ffe21090eaa7fb35fc69653fb80fa01dc16e931c998f331c42045d98bb213a435153f98a9a1544368531da63a0e329fbc28d05221b4a9f3d3e716314fd611a876f0e6d3c1e7838b488e63049c3988988a7e71b3c407499180b62642907c23107151cc6907873093b74f8c4b189db0da54fc614b87e0a7df1e643a1865f27db1c643018842807f00fc02086d4a7d72afc15d8ad6a7d31b5436882950fc14f9e3cc8b16a7cb26242ed92530082379426753e38daa352c36853e18a96151c36852898a8e132a73bc2db25120e141c682651ced4f7e332871aa7bb0aec74653db8ce619d403c53d98ce619d403d4cbb85ba32ea672c84519ca20aa9d6c26b03c1098613093ad07154f5e4c48237045a473c03c53d595da2bbc57c8af30b0a2bda9e9d3d10d4e146402f5335a66a2c929e8c6ab04d61a9a95bcae3256e2b629e7c2bb06664eaa9b6c07d00fe4db29e6c4a3277d409e5608acb1592409c55f41b5836a2c52513ca2714ce2a7c5e353cb943e297c54b8bc6a793080c10b53c7855a492e0fa8216851f0a3c1c549f98b4a0dee2d180df09620dec1ee89f89bb337642d2924b20a14f164fc80df0b4d4f0e3a58ac2a78303b47284f6b85b63daa4c2c985245621124c2ccb113094efe26984d10a36033a9dec57f05e14eee46881caa7732bec6968ab89e23178c78885dca76f06ec19753b589a211e46b652758c6218d493a4d9d85aa106c6ce53b39b4e2b12696c3331a594ec656b8adb0e862b729d7c1db0d514eb613683de99eb039467a4495892a1a9a9d5cf8d10594ea65528694a74f0b1c43e53a1817e036c05852e7a3d2006c90a92e69ba3374458a539f8efa38f29c9c05b00b21e3a93bc6710ee249dc9bec6ad004a1aa298ecff504813b96253931c88d3129c23486ba9ad735ac772537b853a1fda9b7c42325cd47a68f482dd024e412a973c1250dfa01f431c92e726db13d487651e98faa08ec8f4867d09ea1cfa9aec84510820f843ca8e30a67b339469b5335a6f62c8a95bd2b715c137466e88b1e9d270b0c749531783ba397414353099bca3f6297fcbd30bb90a1e10c8215050e080a7bcc6711ef14bee16690aaa3170d2c8c552e193d63df275dc3330d3a0bc40e28ebaa5971e5c58b52ad8ce21da490652978042008c16f52958a3e033a947c2af03b6459292dc35d118d1ace3fe86b30ff148ce1f38c32a45b1d640e38c1c85f300ac17c48958f622252852cfa3214937f61668dfc825b007c096521f8c0e487a362c4250d8934d60c38d34a33f0d548cf489d858222728dec31501ae03548de4bf385862fca89ad2810b1d2ff641f8bfc88eb286423a412da26a04b27c0c6dd1f01404e0159012a44305f4910521fa52a4c8a83ec01d20f91b163ec86c4a15f19ec8574d3580fa34d2824c2cf2091482636f8790a21f19a488742b380ba0aca8fcc58d26110c8e15e83229e130aec784489d8ada22728fbc6091e6547ae02c936ea3d31f5490f51df855e4db28ecc2bd255927064e08d3886af0b441ab4def8cea37ba6afc67f1abd29e61b18a78815719d405551978a024cd28cac2e1245943c604090f0a06b140481a4c978cde325a41dc4771075427e136909ea3270af42fc90091b7945961ad8218a26f0214043844a9e271dc4789510f8f46079435e510b8f46419435e51078f422e4a87bc3f10f6a211a873c7ad03d247e2871c623196143461518446a15b0254948506b87b2) (ReplayFast.packedGroup 6 0x163c30392c91cf506ce00981b30bc637942c786050d8e0b7c01084f90a8e1bdc26746c7804613e45fb8547215d0b7e00981b30bc637942c7860526b612cc51641b3a3c2163c2eb801306fa181c8948ce11cf650e440d93131f1e0b7c43981b30dee1a661579164877b4e2c0bf885286fb004c1be87ff0d8e222424e82cf225218141de87df1c261a64a1f87269113004c3ff837d093a1b1c16785db0bba1654092888900ba0ef47098699248122263ee85191112301e0eb90a09113473c38093e48fff0df4167801319c24ae43ff8b5716ba2d1444484831fd62d8c6f38c070bca2dbc5c8488999c21ffc5ab8b4516ba1d0c009857b0b6e4c8c5b18c0716de2d3c3cb91c913621fd42ac8fdd11111ffe1be80131f6a124424c905d1bce44a42c6941b0792049c0e987fe9bcf12642488ce10bb613e42a58de6a0bb0df47f5c60721793ed65bf837c9c2710849b84c4da7ae41723eccb9d263d0df6009837d093a1f6434c81270bc637942a3870109952e6e35686db038631344104727803a1c9a3ecc0130e620df424e858f0c0a44a46b787270ce61f6234cc49d27b20f745cd437d802633842bd85b70d322d5c5ae8b450cbe1d0c1be8b63180e2dbc5a78797239226c43fa8559111217942ed84d7181226741a18fea9113197c4448b9113c20d7460b8c08980f33845b18b5d27fe379c3ca87d71e7604942ee85e30bca135c4448c0718110df66708b45158e2d5c5ae87430cbe2a9c51786070bba216499185db1312321c08f84830922494c4da92bb06fa44eca15852911f2151c8a98385165642bc56f919507c22dbc5a782bb0d1e1e5c4c18cd71766129c8de47df884604947fa46999f6a181c3c49129002633847098491004a43ec34c82d510361a040dd88730462510a34ccce100263ed43038e130f12009487d8b6f1c0a163424884832426181430485e5237e1a643ef807f11f24b3c8dc93090bc51a66040807d0d321cc44ef8079288e20ca8dfcb5916be2d1c564921d15c143ee67093ff1bce4aec3eb85e3250a5092709cfb50026164c87d8e1319c2004c7da86070fbe4cdc6f347df99c23ed430380130fbe379a817c5d7024a43b496e4e1380263ed487d860719c210847098e4905aa0a5497c4e139f6a179430486050c0e33845b78081019e38149098789205e384c34cc343190620849398b730d321a42817cb5f15922b845a891bf066a40ba34cc1c30d3146fe5a88d63239543ee303860519c2379c3eb80cf21f604942f18f1108f628b287dcc0b09993ed600985db19c2163c95d8de719c2176c2c792bb24a626d42a390af16de0b6c95c915311f214a498082310906321c42c913b16e60e1441e882107c21d044e489cf138e32445f58bb30d1e471c5a08b43143e2a5c52f93eb15ae2cfc58090fb0f2e3b923ecc70127a1004e3ec8605002612742c980c11f6a436631c8637279e006c3935073883e50427dad3db13af1c0487a47d996ea004a234c6eb2725004e670801316ae38445ae8b450cbe11a43ec848313ae1794894860716c61e245c8802516de07dc0ec82a50425275e85e846893334d14216878d1bd6515a3ecd1c308d333840098b57168a2d743a1865f1c2211a424187d90bca44a43038b630f122e44414802516de277c1a182a503ee1a540e182128fb311a477784990922120c6708013168a2b1c5ab8b5d0e86197c3198b2b14de28bc2db91ad13ae2bd415e87d916de2d3c3478fb30f2e335c4c18c910ae615c42548999136229a49ef8ef321b213823eccce100262d5c23484830922126477791ad13ae2bd40808ac71c221f6490f8b63232250bc4ec83e1121a4764439821b203d275e5a286390c6e431c08f89ab00be50fc1c7913b04d22d8c90b8b6f13ad11a66708013168a2b1c5ab8e110c6e18cc2bd858f0bca44a43038b630f121cbc4ef89e113b20d0c7568d7b1bbe3ed457a839b08d241cc62b842516120f5c56f869d038610aa839c7d90dee07dc152829910e609748b24fb599c23ed4708446987362d145ae87430cbe2cac5378a2f16de2d3c4eb86910f2e3e7c234848b281a24c2009c84b0025305e5528c17206917661df943e854f17548949073254d004e31c86370c6646fc15385d90c0e18147da926105a60d5400951e7a426479a930c5d90c0e3ed41538ce124261e2489485e524c2120c24891f9004a01e416881d31a160c0c5b78331104227248f3cc9118b620a48f35261854e470e6708633263d0a9e2ec86070f1218dc30280cf0baa44a42f286390c663384153801f004200649539261004a42e424189ff054a07dc10b821306620d6c0e1923b1842470a930c0c12662037493042a78c7218dc31982a724cb4f3c96e42a78bb2181c3c486370c0a033c894863319c20a9c248802500f242e4685d1131a150a9e2f285932662109443982a7068e462c0fa80f124c951668899312a663484c4ff84cd09aa128c36d86f7270e51649988820a8b327244e78c5b17d620a48e54fb599c210847da540d8cbe50349b95457a68a3b7488b545596b2197c5a353138966120295cc65b103544d656286e3157d176689a86390c6e18cc2ec91bfa79e46fa889c6790cf601e22ecd2b90bb2444c98986370c724504a1f807928a712442c7511380ba444aa00c45508b242fa95ccce1257221ca2ecd2b9084218e431b8ce110e6)))) (q (q (ReplayFast.packedGroup 6 0x217c0e84237884a07ec16b832e83a303a424880791dde074495841fd945203da0e8c0130f9618dc42b8421046e07bc73b40e98c7218dc3198ce101d2499470840e9802603a437c93db21e903a6009885f0026163c2e987070c66182431b900503a203a40fe82a786964f1a0fec4d118ee300c6c340e9a22603a20e8c0130b1e44a415485d30baa17943e5863310ae33842109073045a41c41538a2907120a6440c82b928b212041c781e30946164c07e80b3066207f40e88ac716c650a482241fd957e4eac5a341d1996e4e1a091d3eb25a903a69898b8503fa01e2012c2ad147d004e00981d1093a126401280e906920b4c23a87df07ea0fdc2348123274111a600c89050fa6341489443f78692004c074847507ed0fd61fa879286930744012849100260d2452080768693074401280e906923384009849108d2394479d801b008230e450043498026124424c834908d2127403e91e90faa01e495482d10f2609b41358dff060a16342ee43498c0e4d1476e8bad212603345ec40e9804a004c31b863901d20b4c06280190faa0d2485a43f584da09ac6cb4349a252174c2268e6c81d318e431b863303a2124467080e925ba3842074c01303a212440128a4100f100961a480250026338436587d911f2169407483f500311f660e883490fb21b2c00980250fbe01cc3ff87d31fed1ffe3ff86cb0692009400987df19c2030442988730832113c229801901f213cc08147ff80261f543658ce106920ef23efd1e906f91f660098a7d234a19dc3e68bab21d2258c4ed84c50db11c9e3aa8ac4869333840e8849d0d96004c31b80250c7200643ea91e90c66126424191f7216a017c2ea85d3069208bc96c865b103219dc3a08267134e2dbc3ef80d101ba3c8443984170532078c8ff872724e61a3c44589e113fe01d49864727904227244e38c9117661a3c18b8ad68d97009423ac60721690096009802508ea11a65fa846888eb004c0e887270d964dbc01284751b521f623efcb5d168a2d8c3aa87de8e4f1b2c01281d10922004c67087271e9e0fd400d472783a23384365802508ea124400987270fb301cc7fb4727a3d24b9c92f46cb83a2009423a86070bba1b2c092817d00e616947fb46cb804a181c2ee81d10932004c8fb805f256a04a223ac491002629f48d286770f9a2eac87489db098a2142012c01303a2124423a86370c663fdc0e8849923ee017c67080130906127424884750d961c9c31c86370c6600943a0826b04ce1f643efcb5d158e2bd45a28b63169e4b1470047d996de476c5009387003607bc895820f11160cc46d747278c6e18cc8f492e714023842365c1d10026124423a86370c6647dc5d680251fed11d631c86370cee1f34428942d13d21314685444da13e445a214cb47194e2d420e8d40503a10df65fa936f003107460e8858f0852004c53e86070c0a113423480cf06f911a603f84f31cf511360098bf525ce4dbc39344298026181c1fbcce107eb1f541ded43110a50df603984d483a307442c742dfa32a2dcc56341d18c0a004c2c980c121b21f541a4867f282506ce38081d0802706cc1be801319c20b7c24e849907ee11343ff844d093a12641fb83bd0c120fd495d938b1b1a39ea1dec49d0bb61774a1a92c1077a32e421492451782113c510444d893a12641fb8ce108d2392416692bb1036176c304844c88d3338424e849907ee50cc3c4802523f21244234860908ea37942eb86c709a511d62f18475024650e4321807688eb178c9418deb0e06505a234c5db258226d46cf842917520f1c22782d306010fde8fc86070bba176c93f899885bf06cc1be801326460fdc16f444d99c23924a1987d70cf21b2c7888e65065e05fc94143f787ee01cc8b88837089a44a430281df27a21abc339909f185911362ee83bd23050fde23486eb0cde20dc9898dd7007d0b7e16f858f0c0a3384991837d036645c400983f52716363473d81290d8e168c98f43f599c2214c439844f089a105c20c8a2124b22dc403d86811bad0b7e67081b300261f620d9c37d002633840d98483093a12441fb8b5716ba2d1432f874307ea46444ef83430d1e38045b7943305be39244fe87d71e7639946cf8f8f065d0b7e67083f7002606cc24e8b45158e120c5ab8b5d0e86197c1be83f52322277c1a1868f16de2e745958695038e276448689e11bbe1e240128b6315ea0af456f88cd0ae615c416f81010bc61b1c6f284d287ef06cc24e848306fa004c67083f507ee179423a8e0516de1f7c3ffce491ad64e2c95d8e7a8fbf479c4e48821242646fc9399305236511d61fb860907ea06cc24c849106fa004c670943308ea39243eb92591e2239946cf812318e21cb223ac01319c20fd4a1981b307ee44a4304849d0f120df424c849108ea1f5c92c8f11024650e4396934d10e511d667081b3093a0fd41be8013173a50cc3c480252832214c9c7842887ef0df41fa81b3093a120c0098ce10bb6135c95d89b51c9223e48df83f716de11d490c89ff0b620e6c57443f78026176c0d989b507ea12743c48025216a2ea21fac1b306fa47e47cc42df95ea2b1c5ae8b57154e29bc517924723b22f741f083f507ee088c429887d0f2a23cc45182a10ab21fe20d9c58f06fa004c0d9807305be37942eb84cb0d8f151c23d8f1085bf004c2f191e106fa004c08185e319c2) (q (ReplayFast.packedGroup 6 0x1cc45538a6f00fa2d145b787431cb2168c788807909460404a1f8da119ae16941c7899501a21a7444e8bb8811f04a49ff831d06fa1084429828b05222d3c8f48b2b01021cc442b8beb07ae35bc4d583d507861e1c047431d8252004c1fb87d521ca11d442f8b6b1caa07ec956831d0ba716cc226cb1515f62b4458983938dbe26fa18ec01307264e541fb84750faa0c7409490e510be2dac72a83e11392316c48785d30b66004c57d8ad1058611322e9c9c717661f5472a83e110be43945708b0b05860cdc67c41fb8cee07ec404920c88eb04a41fb87d5063a0ef2226c3971e190c76094839310ae0fdc42c87d521ca1134039831d16de08ac72a83e10b6611d2263c1d9060911d60098ae715f62b441618337137e271c5d98cf8889b04a41fb87d5002643ac33b82931d621b621fbc393010204a411592710b4a12c47324393802610841c987cb24f90e4e1c9801310e60fd62d9820487af108472a8795025247a49ff8e0516de37e21c9c5b307250f565e991ce8727004c09482a927fe215c42c91e906fa2c3c58a8b1723ea2ae457d8b1916f2448c3cb89cf17d637e21bec01312010d2660a81db00bd0c7603e80810faa19c43b88c8d245245a48b792fe85530b3c1e08c4d1c262f4a132c393178909863b88f13286e1ab2094cce1025108ae0098b6a83fb15cc40a8337289246f2094c013241503a637b941e8027004c42f822b2252004c07487bd0c12378c780935702524d2c0fe826500ee4a7c16980c50162060c42941fd845644a400980e90f7a18246f18f0126ae07f4094870704c2099403b885302f2109c74380c101ed09960748ce100261c1c09481fd04561ef489486091bc6099478093571e7600647a791e284cb1584279944a84c344a400987bd0c12378c42b8bf51eba4dbc11a8819063e1cec2eb838b05620f54109422b81d22eac67081fd0252004c3de94511e76241469c801b1ca2010461c91e283fb04a467080130e0e03a49a587bd10ae01f48f4885f21ca07ec13085e50c1244a46f1819b04564d5c8f5822f0552442440c86710bae203c03c885307c209946ba83d704de070c0fe42658b461694261920483fb03044d380ff01a20cc413281fd158e2bd46108b6283fb07f441042659e4227244e38c5b17660c545708ab31b7a2b32130c1290bba03a48f4807d246d07ee03e8081234a19dc4ed412981d2004c09481fb2252174c8f541298252124467086390c6e18cc47f422b9bc6425a0fdc0130252124431c80e9216a47dc9bb8078825318e431b80130e0e03a43de81290b1e182489485d31bc647ac39d831f12da075612d8212825318dc3198ce1002603a442b8a8923d24b9c1be93cf140103a6009885f025203a4009870703aa1824894860503f61274248858d045609841668dcd089a131c13287c325761f24340810324024eda132c01321ca214c4078d9f0ac24962130c0e902520754894860503f61634115801304c24aec3e587c90bc64b7c6ba426181d204a40ea91290c0a07ec2c6822b1ba603a409481d5225218140fd858d045609846cf885284c31244732858d0c12066c07b422b83b20f220fdcb7f0251075685e812883a74e2447441298026217c09480e90026074c8fc81d525761f2c3e485e302064b7c07b41d58252075430481d323f2124407488531b3e066c18e86f51cca4b3a0eac1292502074e09480e9002633840e992bb0f961f242ed85e30e6204941a441d38252126400980e90e0e074c30491290b1a08ac96791530026215c0ea84211ca223e48dc80ef05ba098413241d5a2a6185c72a80ee83a703a409480130e0e176c4da854703a3158426941298026217c2c78605225218240fd80e900261c1c094878b03aa4f44a0286730e5904a62c786050c1207ec09480e900261c1c0e88dc707ea496421388530f86201485c41d180261c1c0e8880509a907462c786050c1207ec09480e900261c1c0e9807f283213440e8817f0d8e178a0e8c0130b1e44a467088570bca07ec1588f2102521c1c72a84c10046164c10180b3042e084c0e8833103863d9c50a89df1d5a0bcc4ff41d3802649640e994051cf507ee07480130e0e0fdc0fd81250456178c3638469900a132a1fbc731024e074c2f141fb81d2004c6708707025207ec1a483f58ac213521a4c01d1e76006c7888f4f205d08ae211885283f7176c2ee8989024a26ec0e9801b09f201042b18a3083a71584944412981d2020403e858f0c12074c09480211be23c448fe92ce8253004c383858f00fa03a40e98e7b0c1204a436384d083a7004c07487cb0842214a0e8cac716c650a45848adf232a503a074c01310be03a431c814f1ae903a60e88609002603a400f86370c720064010912903a6163424e87cb0e0e07ec3408be7259d07f68ed86df270d07ee15481f703f61b5c13584c3101d07ee0fb821283a318dc31c80e90032074c0e892bc83a7501407441d18042004c42b8127218e0b74210838709f2217c4c840e98c7218dc3198ce12406074424c849101d218e431b863300261f2c03c82d10bb247e41a4860922520aa40e9822b23ae07ec0fe43498c6e18e424c849100f2176416891ad039e37fa0e8d1c301d318e431b863319c2480c0748491002618cc3e5807903a21824894858d055208ac0fd885f03fb40140fe41fb884a07ec14c41d18026) (ReplayFast.packedGroup 6 0x12bc3ec801f01ba080c22e8216898320dc06d835b0556459410b81cf03ea130406f84b10b423d3a192c0db06b6032c05f80c701e223fc961832509a212bc2588e5101de2406155924a91ff008c0e78e5d19ee006c3ec84b51ad90c96961848f078e017c157832481b70d6c37b8fdb1152036c72884b7106e134c26880cb017e4b0c2a28493276a328464d80ee81b71bdc1ad8fdb01b6060c0cb807701fe12cc06384d309a2146c47ec3c72066017a454c1f70556085a44ec4b70abe133a444ce8f10590c96428821708be0c941014851810201f4155821712c6117a41bc35b01fe134c26881990a361ffe1e3919d00bd1306101808100fa13023efd335165d1f6601e80ef039e07c410a44c18982008407747c981b6065c07a47878cde3692396c1bd1032283439b85190e7d1b2e9ca8af48c732bd41918ac6815b168c2d3863b0c7a02b401e8e510faa28320b1c3ef188a26fa052c619002618e405286cb16ae2d945ae87991aba27b46bd872d0f0e1b6c5b586350c623cec0b18b4f0cca0aac1ad93bf042e128c0f186c28f0f004c5b28b5d0c322d5c6ae89ed1af62dac318816306ee2d3c9e68bc88e5b2d8c303801326463e6490f91ad23a6052463046cb8d964cac36580a51f2e2d7a365c6cb014a1cb45b581630eff16cc5bc472d8c32004c3bf872d16d6058c1bb92f506624c5a0b1c66f0dd6058a3bfc6190e5a16cc98d93e71bc1058e009877e82c3058c0b083148d97029430c86cb16b22b843c386e121de2d423c3c01316ce1e646f08335093a2dfc56446cb9f2e029631c86cb16c62d5c0098b6516ba1e645a286191aba27ac4cd8c0f043632a44f78ddf13da1d0c32f8adf14de28bc21a85b70f0e029458d90630f921b6c5b586350c62341c79d93e304e203a488993f119762bd41618e93043a088c7818f1510fa23c44a382a10ff215642ad84e08f931e646ae89eb1336303c65489ef1bbe27b41a187430cbe1fd436386910ab2121c81a81a11d151e1e5ae8799168a35744f5899b181e32a44f78ddf13da35ec3a18b6f169e279c77987f51f02270c12382a10ab211ac75f40a5968a2d5c0098b6516ba1e6430c8d5d13d6266c65484d70c0e23242db87870db61f245ae86db0c62341c611927b181a3e6405294228f932d5c0098b6516ba1e644cd8ca909ae181c4648a450c8e2f542a686d703e6181c9918491216a01ea3c3c57b0f3235744f5899b195227bc6ef87430fea156460b86c68d9718e421a8619002616dc3658b6716b22d7c5a3943b0fb11b2e31c87870d964cac36587050d962dbc3ff46cb96de186400986070d962d8456e88fb106e3782365c60716de186400987c9217a1b2a3e4c7c911f62dbc21a86190b6e1f6456d885105c20d443ef4851a58e2b0a3c3c6390f0e4cac42886e30e09214638287ff8e5a10d430c85b724ce1f663cc8d5d0d8e197c3a189ed13d627bc4f383431336377c3488ca9181e1fd4127852b206a09cc37947878c72181c3c38b430ffe1b6c3ec85b116511ffe56e86070c3216c459486350c6213943ff8821106f0cd485e8ac48fff09c45aa865f00262d8456e8a6b1546181c2db89c9138e32444cd8c4125d629b44208e9723a6102c3d787410ffe2e4c3488a51158a239c4a28c6b038a40d4112871e8f0f181c3c386db0dc62db43ecc635097249ec2c78c0d1f32124495547878c321f243ec878725b51f6630c86390f921f6419883350fbf181c30c801326463e6490f8483235a474c29187dd04d622a455f86c715851f663ec8821138e31049758d5d0fbd1ffe1678c131036049c88947dfa2fe2a44991849124f11f668d386070fb20cd494547d99042271c6208d5d24a11f26303801316b62d243e490bd24851f267f4878789064c8a3bfc63109724fa2398c66f0dda4f8a396c013240d1b2e5a28b491e0e49cc6f046c78cbe1d0c8ea8d5c8c73004c43846378ce23fba272c01d09c918ce08992908c2f1f5487246018ea21d4c44b45d991d2251c9b544758d7630fc4df401399c2004a1fbd16b20fd0f5e0928f1084571dfc4074013802647b41154129a7722b42009c12900264e7411541ff861207fa1eacfa30c024292047c7a3011d0ef68b281af04050df6569833515750c7656e833515890aa608983728517097412041fb83ba4732081c29f0e921fda047c1e91bed01ce5c181f900e6461c605407383f20152019ccb515ad004e670812906fa0c74595808f16c600cc42f8b5d082e214c3ea8b570e8a43ac5a780131636433c4f0835d14d2135c4ef8d7b0cca4f4c72c879501021cc403c85a305b6128c6f78b6f0d7500ce04781290206109418e8b090026023c58d8b630bf204a41be810308422bd463489d9121a0e5c14b83bd16560f8403e8adf05860dbc08085dd051627040fd92ad006601cc6ec84d510164422145c5e30d8e168a081c8530f9621ca047c37d063a2cac14587d51caa023c33887712419023e0948857063a0df4595808f05160aa403980130b4a040c6f2906a85531f5472a829309722ab2145c31d011e04a41be8b2b010239648e0408f863a04a41be8b2b00fa020421088531a96023c16a80e5065d023e009831d163604a41548ac706fa216458491e916560204398885715be465415d808f11fa3be41458d6f1cb226aa145d3ff15be004c58d8b5d169e47a45ab87970102))) (q (q (ReplayFast.packedGroup 6 0x7dc25993130da24f843f0801309f51c8e292858e8107020c16880c50cee00fc24884b326261c0e39186d0810719dc37b9099010627541a891111a9e1c0c3c987bb202d020e1a8911100a6389c680939b05a6020c2488594970b1eec02d876d101e144c5c24bc1823217825dcc03104252eae0fc86f1174d1f1e3e387c500312ea625b8d02974f19dc7e64b9980262c825c2c6771a8118ee31d863d097203a400c4b8396261b8c58c4b7386823b2a5b8c7c31e312db637c90f496d315a476a48ff896223fa587c1c500164224177813f1e712a86586801315fd2a4649689d89513371c0728d7102f63612542c0e3184529f631e863b003129e601b80391a86291a538c841050a2112536c7011959130670b84c118b20bba213c427003129169658b18947f0204218407b8b1e164429187dc80f319cc40d407780f601e403b801894530b3c1e0914313252886620892d2071208e3aa8e6a89cb39d45894041975a20f200ec6191499006600e801909ca219c500401d94020d84510401b87de0ccc15d825280331f9c500801b003a006402088230fce28046f98e5f14522a1442e886320f928a621a8a219ca23e12411c823277d28563a0912a94033cec00d801d0032010472885a71401283602c8235221927a61b08cd291ff0d5407180df11fe01024edc5a1030a4f8a4e1c521060a47c42c686128f5713743d587189383317c41049bb892e165484f86ac9357217c59b49a79526004c55749959fc636da4c8c0590c29241633b8dda84cb0e541324889965a17ac59048379882436a3ffcf0f14f24aca3f4ce2115c11f265388b668f0f2cc459d874b16691cc656a83ef15fd1a664e6805e8cdb29e473744c985761322323c1f5189119067fa8d83070d146e0a881750335133e66d83ef27fa27b2264c391192a3492260ce332566210a23cc2db241d114695f805e887f1d5c550441783be017a1dec46309550d5e1a18fcb22550c9660e87f719fa093c5b4431f9d1e2cec2f38b1c850f19b44a74253874a094a121c1850411081e947925683c30d6c4548451042e097c18f40ef80be318471e40dd86b622a415a91af22ca0c7c0cb80dd04d60974134825f040d037601382b506b646bc8b281f301ba017c0f080ef087e12cc24984cf10161e1a077c35b017a1f2206ec05b00ba158c0f0849b0f164fcc26740db86b60ef410b402781b60d6c07d84792182032c05f819701ba090c0778357004e0a1c013824301b643040cb835b01f6032c37b8731115200746b642879cd242e426893bf0a3634ec02f402781b60d6c07d80bf01ba43040cb824301de0d5c0658e6901b643041ad80fb017e11e4065802701ba090c0cb80ef06ae0104259801d155242e41438f9103b2017c2b1832486af16a42588f4e8487037406d9155048611e437b84b709a6157c02f81d90d31090e04080db2182065c1ad82430e1232cca00845d06ae4f22121c0db06b603ec0658b6a81bb009c06d835b01f6032c06e8e390e021c1c37b87091732241206ec0db2182065c1ad80fb017e0824077932d01b643040cb80dc81df073c8c4801a81bb169c104402781b643040cb835b01f602fc23c83cb0982009c07782fd01ba017c0ec82af22ca37f437b870904860ddc42c864485fb12c425782098c82004c32340ef81de036c1ad80fb017e032c26080270962218c5b540ef86b6036c07d80bf019611e42608027079616a406e805f03b20abc734916481bb123c26884cd0e0e157c94a851d1079036e07780df0412130401e84b10b46036c06e870906ee03bc23c820901be130401e84b110b2038c0728645048702042a18203099a477c247805e8413082417e80ef01c6037c06d80dd0e120ddc23c812b01ca0d6c20b84c905560a4c10791df039e017c01e848f09d612c412184808993394421984b5076a0b3c1c58235047a017c01e848f0fd1105e20b8e51085712d43ec42fd8412037438480db01de1c049c280e301be1c1c1ad878905fa00f44c881cf098a462472887d912090bf623c80ef01ca036c06e870906ee008c258824305fa133424783c700be07648ef842b040511e61ad939085fb132424085130a7e13ea121c0ef0962038c06d80dd0e120ddc23c8e59099a150c72884170c89082606e870901b603bc380938501c6037c1bb87070db60d6c41b8991004612c426685550ffe016c02e855f0a2604ac7288481055619f472c8ba72426090c30c820901fe117c1c782fd041e078c47e888913be35ec4ca85b313332d745a78bc316ad265658a8b191c7e2c5a47ed0d316c5082640c865b0db6062c07891a30602070c104838f05321e5447e8c9118b61a444448b4691fb25f44d887f51cc619623ffc35b11fa03fc0cc87fe91fb0d6c06380f111f92646847803d039e462472884b5099a157c1e382fe906f03bc07180e501be036c1ad883701e206644c88e510ffe123c01e81cf2311264604089910046123c10191df00bd26468479126920b37442d99210906f03bc06e84c50e12038c383835b01fe031c47e848f2586073c8c48e5110d21f6631d85a281df03bc16691ab0fb103be3ec8d750196065c2c990bd01de1484169870286ef004c1bb47d99cd20372260c1cf05a20f2c8e6432596d621746e885ad0fbd037606e819701c635d463e8b6a81bb036c1ad832501fe20dc2608e51096a) (ReplayFast.packedGroup 6 0x1f6c4138e7f0f92004c1d487870bea20b44ef8f1116963c3c36f8a190e0e27944478ead025e012c40e87e723b616cc0c88e8b1a8e35dc47888d31b6a3a1c091834b0fd21b3484581cb016606748289054824705dc54480b3024536d61aa8db49e23207c787c827061e1f6c73f87c900260ea43c385f5105a277c641812f10420cc419c8e8702ee032c2d98e8a9d2b0fcc74a4f01a65e3222768c3a90bfe270273fc83f103a0c3c413886c85071afc14186ba94030d048014981a0d220b2187ca19104e39fc7808a8516960c3c36f82cb14320ad436d85b11d1e209c3e48a010fd23c3c06d9165004e0d6c2d9808100fa00c49f582171d16258c6a5898103c6446c22d83f91da20e246bb92f31d5f030407d4d77896212442684a01861e1b6c2d88e8f103a28646e382a71aee38e40bd8a00861f16c4747882714320c3c41085b31d161c1c9c28e87066a1fa42cecdc71aee0a9c71c817b00310c3e78088270f9210d45a58a851c0a33ac75f89c9139e271c62d8beb18824ce40468eaf16822a5c3a98cb1179e41ec5e4862705023f544428fa51282247c2ce830f129d3abe4138f010f922d2c0468c5b0b623a3c5428ceb0b663a2c9c28e871d3e3abc8128e971da241b43f44f0f804e49ca74ec5f51d392d2e5a58a85904e2a14786cce128512a1650c85b11e1a3a3c54287c69e1b28642d8909d1d1d3c0642f8a189da32bc43a58aec9d7f1d7c3a88b4096972cfc3a58b4a86c30d847c58a18850f0b141434451839e114206fc5a70b46038c06f8be69d631f1c4074eaf8e961d8454f8bc716953a3e593874b16453a2e58b874b1625104e208841300313a1e9e18abe9cff219ca144e7b9cf605f400f4e7ba5e605f40954697912610fc0e386969cef33043d9904c9ceb1bdc1bb4e6d8dda0dda734c1c50d25399619a82bb207918ae31583f31089397632e8c9118b6253c63a82e510551b2e67086ca98e7145c30a462d8c5a31ca72bd2fb274a397472ac67300ed098633882611cae3d7a728c607265139260fc82d9065d09e629e8279113d38fe3da8e3e978f40ec9048bc69c871d641d081c71fc22ec271fc3f110852e865c08c5d174138f61a58a889c43238c0f64e179e2e1a4434781c519a50c9633c867b2585045603a8fbf263100f601e81150161013e027832483fb15c40fe4d65904e3592056c013015914b632e852c9c23024495244c986661322336c3090cd9382e4308f568f5719943d54cf585ae33d26ffc12127f535ce36e922c99f30b3467c408f8dba023a646c2d519192dce1668b72974b1f346b942d9974a0242062c0131d5d024616b809080ef031403b411b823601da08ac11500ed0486090807681d703ac03b40bd817a01da060c0c100ed02fe05f8076824f049c03b40a9815201da053c0a700ed024616c8076805f024403b4021804200ba095c0210255007e00f812a98ef0b345b980e5069a10948bd85a491fb23f463b877491fb1dc417d88fc8c2f020403e82090c2d37f616e8cca9bf32bfc2b48afa9be7390c2d14323957a0c8c5754dd79bae28d403b4df18c3e2cca6b2d2f11aca0e0c57d46d983c61b626f7cce116c92a0684c8a809bd733845634b5d99c22d72502ca051b1201da08ec11d00ed379e67080130ee21da443442dd85b60b72540c0190f9e2a02514c1571c4e181c062825d1451160640888290b021a3a6e6c5990c3637348e24dd981a2350a6e9c38f008137360098b3698bf17ac62f4dbd91e6351a6ddc06b00da1eda06fc0df22bd32be65782ee9b6f24c449c88e5113e21dc0288bbd0c4215dc7b44db5819605da6d9c9b50a7e3f626d7c7c70dad369625e8a249b3f038c2d44d9787f23d1a6c6c7d30faa00626c3c61f196136160f98c2a97ab45ec5ea4d7589ba44e26b8c2bd119d10e621c8b1e816302c403b4d6b9e3e2afa073caf9057a2b2a01ec0e70079353e1fc92489a830b3c1e090610716029c0a48a28929314d411288ed129201bc315919698b31be49cf45258a4a427c62c4d3b8f3236d269cd26f141a152c41d4d0b957639fc31180131595341e0638f489a0b428c2e54bfb8cde2fea169c2d105a601da67cc0c706820c024e1c9c31079105e20b82fe85bb0b7403b480d9c6e20340c181f90de244bc9e3801899ef0d2c8c2469f8d3e16523dfc7bf0f820062679c4b1171114b636e87a10a5a1fd251fc07f147d334e43c8485178932ee383821299730b3c1c54cb58586382c7374cb38e6e152c39e47398f9e1ce264dc7370e7e146427b4c95a7ba336a646c41b20a531de24e89cc864b1b749168759064905fe1c5838502fe10c260cc79f183131c621184210031317e30f882e98b30e1c969814d00bd030e0618076989b45041c34989931201da624c23d26e931162f58c3f9f8639aa61cc6671da130b624e81b283ab07340ea92d0981b12cc24884ca98172d8c5b28b0925fa2bd25fac66f0dd62f9e9fc93e28fc31f8459843b5a30212fc00c83b5081a04846d947038cee1464879870297b310341c24bd38f9e1f4400c49d5881a00623f0c6e3166d1c8e3cc8b5c88a31bc415a8210807f00fc04185230e45020e1a88e2d078e114201fc81905a20b4c37b803f09221f8437b80831b761e2416982d1103200fc2598cf28fc31bdc04182d305a2206401f835110ca12446dd87230f1a09ac3c682af0422)) (q (ReplayFast.packedGroup 6 0x225c46a88831186243c15e81cb1a6e4a44050811300d605a47c441ab800a019c00381cb186e34dc3194141826e316c03a8257073620b4287802b024628ec3f4413799260af41cd82f5005204dc091890f18b601d4416850f028206ac34183d50b0e220c3b188c3116a253c388836d06e605a404a84c90225161e64982bd07360bd462d882d0b0e324c15e839b05ea243c62d8075049a0dcc04a8f5502d220b40a080bb115e22f461b81128b0719c46df43d599260af41cd82f518b620b40a080750246243c2c1809907aa09347aa837302d216fc0898f7711810f5604c85830282143c0148f38855303ac05841ab99260af41cd82f518b620b40a080290356160c04c80bb18b60e6c41680750a1e1a1c091890f057a22bc45a88bd110625fc1268f5516920dcc1fe85bf022506ae15e894f18b601d4187870b19260e6c17a882d0282143c1548029110e04dc3438ce10246243c17083d5168a297c5a4876324e609347aa8bab06e62cfc04a86690cce21fc44088c3116a23b40d584c9a0be02ea1eacc5b073620b40a080750a1e00a4091890f057a25fc32588831136230c45a88ed17ea4a442f884c8855304dc1cd8c93057a0bd462d8827105a179405985911cc504de091890f1926316c1cd82bd00ea20b4748875d0a1e0aa42bd81370bea0f5417a80291106226c45a88ed17e90f5609b890f18b60e6c748875d105a01d428781230bea00ac44d88ed1e9616fc46b82bd034a253a09bc13706c6316c67080750e821d541cd882d0bca0aa42bd8c93057a2ce45a28e6d0d5e3caa154cc5b024633841548a2f0d0e2c6c1ea88e5117a37ec5b28e4b073620b403a890f19260af44ba82f50b0602dc264894f03560dba154ce4b026f316c03a87550eba0e6c748882d121e0aa44ba813723b23d2c0d0904f11d125d60158c5b00ea1d541cd882d0a1e1d747488123121e0af4441889b13f6230c46b88ed129e072c7a580a103424a82264cc5b1bf60e6c4168075121e0af42c180b7129e044c0b484c88553316c1cd8687104e1f9c41685e500ea143c3a0875d1d22048c4878c93057a0b841b1888705ea0cc401481411106226c44b88c3116a23b45fa8583016e253c26483e1035629dc9178b3d248625d40488e3720ea2d4a0d5c3fb07fa06ac15444c9a632332426481aa9c97316c1cd882d00ea143c3ae8e910246243c64982bd20be17d45098a531106226c44b88b511da28ec5fa82f49477316c1cd882d0bea01d42878123121e0af451d8e4a9f133f1498c4f4b87360af41b791d904fa3f12725c9fb129d36e632e8b22972b29bc5178b94947716fc76d81a123b11a1e62d839b186e209c0098c5b073620b418f8ce11ca617943438331066a0ce456a8d7d082a392c2d888888d0f004c62d839b105a324c15e868705e127ee12b916d03491a1e4138f87063d1326035811286ef20ec2c7412398b6048c7c489a682470ddc5438fdb1516048c553808518b6209c41f8d190bca164405984c91b7229fa1bbc123154e219c5518123154e316c03a875505f62a5a091cc9307360af47a580b305e20ce4543833514fe011c021806300ca01140308fdd27960bd40e281c3066220747ed8a8b147627ec4878c5b00ea20b469b874102461d5434385e51546253c15a8377152616fc76d8feb91d24a421bbc97506ee03040f882109e973f6c5458c5b1e953f7640e8fdb1516324c62d839b057a0d8c7ee8a9300ea20b43a085e51cda1644357c0b305ea070c9be86af0ce247e27eecc5b1f113f6e62d9056834b1a1c0d24f0b88ce3c2a7ecc5f513813f5612e81271f9b0b741c54fc3a4a63bbc2f043778de20dda7dfc399252120ce1d685ff10653ed682880b09f4711942714f979d4e06227c8cc3b0ff937060558dc08a7312ac29985390b8d3e3e33182c911952fa640c82b917d12f060ac8155178213d40584f8b804619fc78f4f678c0e20f27aec61f166d3d5e6428e1c9e9f19c478987711c2a1a9c41d849b092602044b68f1e9e773cec4114f4789660b7279dd2a313bd0c0e06583029e3f1cdc39e854b09ed3c5e1c2841d0836006275fc2bb11953ade040807d04124ffa747c2dd10353a2e05f80b09d0f230c08885ce9cff199476a4e558cf219ec03b4d7d95fe17ac5854d1196a22d7c3cb8b5897bf2f7c14785dd0bc2152400c4bdf824a2f7a3ccc799195133ae37b8d1098db19d43398306937719d4339849d060f03042c943038606077c63685930602125c1694303860626ec1834aa18c36188c5504bf58176002c85649c3983235f46514805900a1b5a4ddc81913760b4a055ce2707a202aa356c6751ca902ae3088e2718c2077c055830510320b4c34fc4970d5902ae71381df0c2231842c680aa819b0b3c0668e270c0e20d40ef89c3060a02ae35680ab1ca903361678a3d18c21e1406683c90d3e206a5a5c5eb21512a1661180e317ea168a50cd15103e607523f4c5f5112d1f6e3d191068f0f19e4075471593be27b474b889486c317ac2b78c450e2a3b52187c82702460d84a1441238246209c73f87c900261e1c18787db16962a147028ceb1d7e286438385eb0b6616c47458e8f1aee3c3c78883551d0e3adc15387e89d6f34644ef83a5066e0aec84589c1119a32bc04c86df04ae02ec54b8eb69e230ab403e90e103de41447c24f0f94fa23e49ce4123861e) (ReplayFast.packedGroup 6 0x369493a8988832b0114023806100c601940218a971b924f2a042c633104227244e38bb3010e2a8c044814913a6223c5578195150e31fc1f083d50f8602121eac1ab0c6644dc1c78de714920e1416788570e210526022804700c2018c0328043152e4f2c5138c5b0356078c6f38a7f0c662a0c70e86ff150e269c4328dc9155502260438aa30c6620844e38bb30356078c6f38a7f153e2a1c31b8a9f150e0114023806100c601940218a97279618cc0d581e3011232f48db87951bce29240438aa31042271c5d98a7f07aa0f845f883131abe0aec1dc8a7b197205249cd43d5953e2a1c0438aa310ca2aac022804700c2018c0328043152e4f2c31981ab03c6022465e91b70f2a379c718820300fa020454f8a871492021c55188211392316c2c0838f228227043b685e50e760f5441d8a930b1e417c5454581808a011c030806300ca010c54b93cb0c6606ac0f18089197a46dc3ca8de70cba29240438aa31042272462d8c9107120e14661881905720b743a0876d1bc61dbc39f894f08ee1f7452a85810b2a2a2a54fc045008e0184031806500862a5c9e586330356078c0448cbd236e1e546f38a49010e2a8c41089d3111e271c5d98a7f1c3a44dc63f8a83071e0f841c28cc3059e1dac388ca7b0e222aaa044c087154618cc41089d3111e271c5d987bb01122a1c5dc8085155d02260d581e31bce29fc31980890c6f2a0c37f819590be2aba044c6f1056a2e1461a87bb0cee06ac0f981f727ea450402f85b1151e36948b382dd023610340ca90c51f2d021e3198045008e0184031806500862a5c9e5882113a6223c4e38bb3139e2fac6ef8087011218dc3fe87950e821d0c3aa8a9f15562f8c54d8085155e2ee454386331bce29fc0d581e3155e1bfc54183bb0f2a19dc7958736810b06ac0fb81e31bce29fc3198087010a30ec1f084491cde2a1c2078a82987706ac429917b1ec52f8e022804700c2018c0328043152e4f2c3f381ab03c6328c55788591e712a5e0d58de70c6601940318061008e010c0228c3b1546314454b8cbd0dc22f8c54f8671170e273c6ef8fb10f2a292439b4be398762a8c0308063008a01940218047152e32f437081ab03c6021c044879717c62f0a628cc5115362a5e54b8a8589722a12628c74118762a8c319808701121b847c88b86987b1b843cb8ff298774cfc61d8a870df6379c53f85b1151e30f41f18a831ade12746bb8306987b06ac0f18de714fe18cc0438085089224a46bf8f35062629ec15c81dd011530ee37d806500c60184023808500860224022885f155e16cc2d88a8b151e502c24e90f521de2dd42c98a270cea19cc65e85e525861ea46288c98985719ec1834bb99bce29fc3198087010a0fbc22441ab80ca018c0308047008601140d58a9b17724f2c2d88a8f1856456c33d86790f2a18dc55187c7218a308a5dcc1ab153619bc6158f62952f2a3c2d790ef151518de31986e3170230ec7d842998dc61d0c7f941ab8c6e30f43838a970c6e2a1c0d58aaf187a1c1c6f38a7f0c66021c04289d3111e112489b83e107c60e3c54185b3151639b42d88a8f1aee3c3c78882ad0f960a641aa8bb89cdb35bc24e90f50b26206433980a7070d2a5e31985b310422a2c2d886df151e2a5c694cd7721ea127433a83068357379c53f8633103a01940318061008e010c02283ef2692249462085b321b634a45458a93153e06ac7364c3d987a2aac79ccaa30dc22a1c6f38a7f0c66021c0448c7f170e0f841f189cf13a62a0c6ef888f0ff61ff489b87950f2e1d041c78a9f19863cae11a933f1cc7389c41e4c3d903a209c43946378c66021c04280890c6e2a0c72b8aa30dc22e1c4e789d11bbe22443fd87950f3e2abc4d3840f10a6216430c8aab0bd6196231bcc3d1556398c319808701121b845c389c9139e00ac6ef8a7b0ff61ff43cb87410eaa2a7c54b87010c6d30f64328859154630f45574e918e02077417f881919f733ec1694e6da7961b7c63fcde714fe18cc63f4e639546395e15a835b21c130f63198087011230f263fc9bf18fe4d2261ec79f0dc230f45c34e4b8236017a6f3cde70b6238f45474de79bce02442d88cf3151d379e2d88a8f1993039488c85a71b8e15342094cad83921a4a544c33f0e02395a319c3310c662a1c19b8a7f0b622a24547485b83ba216a319c3310c6629ec19a8a7f0b6216cc5478a8b01ca33d45c484b11d5d01c6038809097eb0abc8ba4bdf855e07c48ba4a3ba8a602424fdc865155525d616a90d490b70b341e591ee8fd30b3442d47338c3e419a388c3a5226d1abe33780ee8c6716cc2d886331515192e7898f4f24ee43f2319d385151d10a65b3923d085117d66708f4c8be701dc2c8458785a6020a264c6771dd90f5627983d5203600621eac67d0cfe049c40c873309da45041c541ab8ce2379c7368cac826f04dc2fa85f3113504de416882907521d7c44d412397be13d416e402b899204dc0158123121e316c1cd82bd186e01d441682570a1e220c4fd88c3129e06ac1ea800b03424a62264cc5b1f4906ae62d839b105a04dc4879319199206842df83d48283316c1cd882d0bfe316c03a839b105a143c09b82570056048c48782bd1106225c44d88c311aa23b44fd894f035605041ea800b03420db41b983fd02250f5609b8c5b00ea095c1cd882d0a1e048c015889b11da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ae0218005178d252600280431291013e021804e84cb010c132443f808610fa533c043000a334a531c043161d006e00280430035094e002804304a507f602181fc8c03010c3004a5f800a34fa52dc0051d75295e0028eb290f7010c43d4a5380863b62527c0050086306a190c043000a0c82525c043000a31921d7c043075d0be602182f8948f00148094953800a010c4a94a4380862fca513c043000a345a4fdc043000a46d24fac00500862eea4dec005201d269e0028043208526260218005223925a60219132920f00140218f828417010c10548fd800a010c73948a3800a010c754489f800a3b6a44dc043000a3f9244cc04319fd225e0028f14912b001476f45f7808617da449c00500863d4a442c043000a3af20c9c0050325220e0028e2e910300140218e9a90ff00144404011800a004243ec00510fd21e6002887890ef010c0028ec690eb00140218ec890cf001443e4861800a21da42ec00500862e4a42ac0050086228a3adc043000a227a392c00500862212388c00500862262037c005008601ba384c04311051ab6021889a80a3010c02846878086225a31bc043178918ce02188928b03001443a45498086001444a453d800a010c68a44cb80862e5a1eacaa115f90ed63bc807a86bf35944144319937a2bd20d5c707099506565b28af5169e2d1456f865d1d25052639f85491935045e37b86771501037e33c867b2189026e0cb80e301f1022673d85a6810f010c002890f05862e8c52683f91d8a005481e853d1d3601bc04e809b11da253c71a837504963c92034c36d06ea04d47a14067a3ca00ee16980cb0e4900160028a63007233840438a6e80731bdc01bc4b901bd001e1a58cf4800b001c0028a4319c229bc0448a570b664e14529400986a23a4437d81dd078e1df475c4007800e29cc0028a4319c229bc8cf8194800f001c08b8a52800f33845378827149e0014521808914ae00e401b803b00ce32dc52f8009138e2ecc0348a471a8a292c0038dda80d33384537803b007232dc52f80051512290a033ca4f14de0cdc5238b73244e371a004c0051486338453788210db643d4003c49d0d5a164a002cce114de052453b801314b600143708a6b10be215c5278a730bd60ce468c89df190606aa002c14914ee33845378039007600145278339196e208452f89c9139e271c5f58bb326721b0453c865b0cca1e54533881b19260b540488a4b0d0e0e4447e8b8d17d100160a48a7719c229bc0448a57000a208418c8335148e10548c68090800b010c0a48a770026296c42c8a730bd6217c53580690012001c033800513ea27244e78c5b129a1a1c5f58e6b169639f474f93390eb63d1444188111d0d0c666708a6f0112295c41083351992291a0cac5b314a505266708a6f0292293c0ca8335148e022452b82fb9712098666484b1012106560a48a4f19c229bc01c803b196e065452f8a6b10ca29cc0d589c9139e271c0a08beb1766292c6448a7905aa332c53341ab807600e46708a6f196e297c0448a57104216cc36d8d2914a506566708a6f007200ec370879f1eb22e1a0a4c03b007233845378339196e297c21a883f10da05245238a790576240c4838d7f19262fac4f68c8921b616cc5338a5b14a6181c1304149886a20fc6708871007600e45378339196e297c08b8a530df605245338ccb1ef2125c04841498112295c01c803b19122fac4f78f511961045e67085b314dd022601b803b0112296c2b7814914ee045c30d859f12ca316c42a885d14e6293c2f58d1918fa290a0bfcf2f03b6389a0a4c17f0112296c2b78039006e00ec314859f12d22fac6448a67029229bc37086df14d6297c33887691b7e3f020a4c03b0072022452d856f006e18a42cf896917d6322466c89ed12ca253462d80690012001c00289f51b2629ac4308a730bd6171c2e581491cd620b43b0875f026a3d120a4c08914b615bc01b803b0c52167c66c89ed12d22fac6c98a6b10c229cc01c8c8912ca253462d89f5029105fe0448a5b0ade00e401b803b0b6229bc30d859f12d22fac65282fb14bd052602185eb1cd620b42e385cb04b2141409a87628113022408bc5b114dd02260098a770112188c08b8cd913da364c5358d8f148e219c66f8a4e822f004c53b8623011200dc01d859f102a363c523811710ce0d7c4318a6b1cbe29cc2c28a5e822f29dc01c8037149e336c1f7930a811316c43848a6e810f16c452b4085858a4e9a032c423070e25e451a812080c708f411a8121022e13ac02f406180fa01fc78b817e808f065c81b90c0808b115c10b821903e6446a018c031275a1cda021c04319c22a9a021c045008e0184031806500862a5c9e580850dbe2a6c2d88a8f09721b6c06f40858356078c3198045008e01840318065008620844e78beb0112289c0428bcf153607cc0fb80871546274c4478bb9150e27244e38bb3029231046f38a7f032a0f841898319108a0aec068861914f63d8c1da85aa832b021c5518633104202144e9888f17722a1c4fd81ab03c618cc022804700c2018c0328043152e4f2c41089cf17d602245138085179e2a6c0f981f71392271c5d9808715460524620899b18b61cbc0ca87950f8a1f1c4208c091bfe186426b85bb21da2a4a0cac045008e0184031806500862a5c9e5872f0bca1bc40d581f303ee065454985b1151e) (q (ReplayFast.packedGroup 6 0x286418341b985620cd415d8821114227244e38c9317660bcc0e1916504262bf40f183a500ae451459640a98e0e1b6c2c980b30b1e2b4c15d833502ee2c8c50b881d1652208445089c9139e324462d8c93129a266c6ef8beb21120bcc0e181c70dee39d45928b21011e208c5968e2701521d043bc8e010a5a2c9c76985ba81530e3c59482e11036096c16e80a915d206e41c88afc84b71bdc59286db252e094c137820d054a05f412f838882fb05d40be80fc84a7086c11a8b270e861e5c9ef4177893a31b44eb40a5903a2dac1a582530e0e1bdc3808b29164a2c8c052815d04be038467b80fd01f6078c0f881970196030457e89ff08c20ce48db8cb70f421e8c5dd84aa814b05dc40e8b6b0b2605dc129870116461c1c59486f714f62c9436d855f014a2c8440e8b6b142e16cc06589ff04b610d416b8b2d11121d544118f3b1a3a2e444ef89e1038e071417188cd1bbe3e0444f85750aee23cc43082a112624c5216bc34b0b1e183c71382d717be0c1a16bcb291642285c230812b095e25749b382d7164e2404648899b1f56380460e8a690aee07145528c65802224e2480c797131e26c46d087f509461554516425b81662c8c5948b21142e2bf40cd833922462e2c4e489cf13a639ec6488c5b1926243c4a6899b1bbe2fac4478d7310464224596858f0c1e389c12d932108c212bc7008f810a5a16ec59382d78ef20b5a2ddc79714d24f7c77987f714ee2a92257cb290e821d0c59382d78cfa0f3426684af21e64b5c00c42a585360a941338019095e28b42aa853f0a8a1ff439d914a84b72bf41a582d703e20734107939704ce11e497c8ae907c242da0bbc2530e0e2ca43808b230abe029440e834b16d6120c24c849100be05dc06580c113fe07c40e6820f17ea096c1338afd1f160ce47f48b2682ef0d2c07d817717be4c82129c55f103a2dac12981f48abf20745b580c9224a31920fac34b051200640fa826300be126426a851d0b1d094e40e834b16d6097c0708e4919ee03f407d8b250a82078c0f8819701962c8c0608afd13fe124419c907909a1029640e834b16d647dc73a82530512029400c832781c22e2a144c34b0512017c546849104c607c49908eae84c708541318216851312642af84d484a707d410b82a5051244a451d8326814b207473a8b6b23ee0d2c05280191202066a052c81d0696004c5978b6b23ee285c05280e1032e2ba407d8afd1b6a16ec1f480b313fe4d9c596833904a531fe71c8243041231f60bd80fc8b770d2c3038f9926463e7443884990922323c02f80c10b7620f2632c34b01fd31466e38ad4987716bc5904c358b662c4260dc14b19192fce88088428ee74f4435384d50ee6343c3c747738d4e135426887731ef52f8e040807d04110f4e0ab83d306012f1e42a88df03d52f1662791d093b73c645ce8c230dde1f144ed4bc1844208745394bbb927e21522a0c49d09a213542a08c0321e92136212884d109e154a391c72309c52ee64a18632972f1d0c5804b9587ca29ca5c9c091065d2d9613a887a82ff1c040bf4b0f8e0205fc5ba499180ba2642557c35523392aae132836e95371f3c39f4a89906a3ccc5d64a6d907a09bc71349e99b9a2ca21e3c595093e0f1a0bfc83502fd232624b82dc8fcb19e498947818c1e1e0424c93468e47251442e4653a1b6360480c4427a0a203da212c425084d16ee0f893968b3719c4536452fa6c62b2a125c0c902b5000e3708003028719943cf852f108227b44f58d7b13361aec2998a6880071b843cf87e51aba000c1ae899b13c226c42cd882880071b84391865302e2215446f8725129621743cf8a6927be000c4ef8d7b19062f3c410830b034e07aa001c82b1052050c12585030b7618dc00184e08fcb1b843f246538dc21e7c4218ce713de377c32987f48e4719943cf872313de411c7d6827d15124bda391c79f1bbe2fac3fb8275179d11fe670872287af19cc33a80be81e70b545558018814b01f409283d700462abc05282cf263a061c2f1847f1035029655783d70046049407988270c0e338446485dd1f8613a469a80a5153644ec3c1883c81e72c3c00980f313d12c3e00980f310d92abe1eb936d09ea19f44649129046a49bc13690149557107498e440d903212cc68140f3832e03ca1dbcb5715860cd456d40f3881a049455785dd0c0a1a8c94e825b155601fc2f189b5076e062422f80f30b252abe0bd818521812aae20683d7024a13d446490ff225208d43514aa7861e20a21ebc12507ae1774303929d00260b747fa840d154733844364a9f96ca2d248db8b5287af0f5c16e8187030a41c454f88c887af0b7403f83d7030e41c409294208e471c8c5ab4aa196c634dc5a24a9f824a0e1c7fa84ed0dfa2f0402f4a9b804601f489482411192165480a84e9227605548a083de952f0394a1e911495271e8c9bd4a8f8632232a545c7530ea218ca30dcb2b25da186c0098b38951339044d84a878ba2173444f85ed0d0d2a0e0c8818f1f2a18ca540c3a3283929fe7408b1494f736e459246b790c218ca09bc75b0c65006e50b8b2d00362aea042c6b721ae1a4a002c0050109010e021813694f3010c5ca476380861d8a34bc0430d2d1f6e00280430fb51c5600280430e2929de00280431b6d29ce02180051ae929be02180051c2d09e6021800504f1247e0028043123d) (ReplayFast.packedGroup 6 0x171a4e6c86511f52646160811092df19d46e2496390ce251a48fc0930629240601090508dbb197436e489b916e1874310885d01b23f4a36ec5690bf2208c3aa86dd1e76277c4f08c5b1daa2e440d18d7b1bbe3e0416384870912004443c852d0d2e252c42e87970c42138c62246c58d8a29f2393ce6b105a346439392249113187c620892d108a29c404685cb02d2247a431c0950266044240ec5310cb1201609083868c5718ac538885c8fbf269c31945318a621f063ad93428f07122c34946d7830e258a367c49d18da43d2364cd25190a351234bc6dd131e26c46538e5b0a5a12b643c84ac81d312e42d19199109603a22afc013084208ec52a8c730e75151633984770d4d13461688d8a8983239c42e4453829639ea227c0b701721ada1e6c87f1c410c1e1a9944081f303e47ae4123879621644318865059e048c18391d31c4e08d47518d41089e28a46804307859e1ddc04141238c0e010408f81231ff103e63cf8df081372a2442c88630136474c1dd8e270c1e099c11a830705ba0304828838508a6113c07c4307892212c433e83cd0999026e268830715e6026c258855e81372a2404d80c90182099c2a2409b90b22be42608aeb0c3e218c57a8a890b221844133905118462bbc3cf8de10662026c9674653897639122afcb89281113461b184c106b6130c5d6854504ce134433e80fb8182414407d45458082321c62744d18c1e099c1e684d10b2603ec248905089a30304258896e8987032412944c18c0e47dc958804109da313a23ccb9d097218d45f343078db611e41ad8027060d12be1a282d903f2358223cc85910c619c43b88f130d4e127c24b8c4f1ca23c7c7af836b84ba389a183c6db10c62dbc4548045060e135460684d3093212dc00c8047032e07cc5fa902901fd0c1e18384c3096e402c94a8cce860f379433b93bf0a8a2a6c8a686d685db2d245ad8fe916c104b63078e270c0e44ec096847885af12746368dbe854b12746368b6c84cf183c713860704663e2a12dc7070ac61352129c35b1c8d084e3ca8ca6828f03dc0a380b083ab080c52487c10e6d07461f49076803716c400d40a581923d2200dc81d0b662dac052801b13fe066e85e802702f30d546838db481531ab447a401b803602a20b6cb2d16462ca43ef88231731006e569833502ee2c8c0ea81d116522e044e48c910dc6120c00d859102f22c9453d912b0d2605b43aa81c303c62cb4713819b06b60daa0eac0b300350746383848315a60cd40bb8b2303a22c9453d86df1042272464886930386006c2c882ed0bca05b40f182130562389c4e08b2c82db0cd436f8821138e2ecc4e78beb05761afc8db83131a863a6429d816d1f3622e442a41d18b2205e637b85e509322b4c19a8177164605e402f8e2702a62cb407f80f706b6034468e8afd1a3e2ca47068b2f03a20f843e1824310a505e637b849115a605dc59182e100b20754131835b15fa066c59482b10426070c135825d039a446c12987950f861f1c597903707de03dc421817902ea27b41c48ead1a462ba2129c80f09861b5a0cdcafd09222b4c19a8b81138e274c5d9888f033603dc06891b91a5a3c241f0825283372bf402c818b033605e40ba8d2504a72ba416e8ff483ab124424182bb066a05dc59181e303e607545948fe917022c9c4e38bb3054907560fb81f303c61bdc0e880dd00322bf481b80f7031605d405882dd15d23d5c69241b9a2fa208200dc4910932120c56982bb066a05dc591825b03722c9400d8b290dc63fa45c0825311422c9c4e489c700be19dc6488c93176642ec0e181d50b1a099c0f181f3054b0c4c6a183e101a24b3c07b804702f62bf48d29019165d099e10a821306b6099c57e942707222cb457492871a71075633b838f0b2201040608b2d03e60e6c9368ae880372b4c0dc8b2505760cd40bb825b09221264129805f0562006c2c880c122a207cc33d81d48037126456982bb066a094c02f82b103722c940bb825b0922006c3c192871642219457e82a509860aec42b8b2f0ca6078c40242a595fa2b4c19a880f09a61e543e186c90d9e206c597821305ba070c57483910981074625b81d08037179415882bb05c22cb44c88013165e006c9d58afd071e0e6c72b916515d207cc7ea4253819216442f2861102a62cb407f93ab074a0a920dcc2bb066a05dc12d849916461b7c12981b900be03242c8861102a62cb407f9427054b0d6c57e425385760cd40bb8b230dbe1974358825b0932120c50b8b291fee01fc2948821114227244e3838f1922324c4cd8bcb176644c489581c30e821d5c3aa8b2d107a18442c68e27259e094c06886970c6e1c2418a889b123227ec1d8425b8932120c59183350576285c40e86db0e0e1bdc73a8b29164a29ec5908b87114227241c78c9118b6324c4cd8bcb226244ac411908903861d043ab8b2d107a389c1298687113e253a129c3a307322bf45748253178902a656982bb066a05dc591881d0b2602cc054881904b60a9438386f71cea2ca45928b21170e27244e78c911926377c5f591312112023c16b8a350cfe0c1a16bc99b129a32445948b23142e207459391c70e863b4c29685ba854b1344546847d1856300a12dc6db0dbe1344592847d185502a656981771646164c059858f139a02a426884d5151a147402f80cf056206e436f8b250966))) (q (ReplayFast.packedGroup 6 0x2ce437087f7060f1d043aa859b166108e66708b39004e2af467a8b87139e2fac6ef89c918b61b8421a8a1b166a2f0c3cb823925ee1d7474f8b6485a32b548368c7284cf0ffc6b4406780ce380211cc5fd0ea21a6a0dbcce1167233d44104181953a454c11d8a7c825b1844096405580aa19fc0118ce11672006c2158f0f0faa08e464d40f999ea338459c88210db61b7c0db40558046015433f8e8e80ab2cf40c083e100aa2ccc6708b3915d62fa459886df04ce2cec07c89ed190620841838f6d15a903e602a8b3303020f8459e8aeb17d22cc41338b3b108a210c16880f884cf338459c86df143633d433588210c4e18944e489cf138e316c5f58c411f4a0fda0c0cce116722fa4598805516661b7c1338b3b19ea20844e48c5b192206041bb88530f7a2cdc3aa912b00ce20aa1bbcbe916620154599826716762cf41bb8a4115790dde6708b390dbe33d441089c7188202344e78beb1392316c50d897f00563a7c5758a6b0c4e4d72133cf6d07ba15444e38c41098a2cf402a8b3315aa099c59b8ee30a2e2baa133c67f0ed6099c39e87370a960dda2a8cce1167201545998be916621b7c0c0882100360c1c62845179c6225e437e8923078a007a262c67f1ba90f7633f84c510b22bfc33f815f07ba2baa262c64315790fde62d839d14d506de87a8b30830306dc4bc86fd03020c8e0a5801e836f06dc02a832310961544491864486472bac3ca86190cfe008c3df87bd167a21044f582d1167600ac9348abc85a321945208d3515fd06de33f80231baa052202ac67f00460fdc3e68323234a05240db8233155a1b4c28b8055098a2e9451c82d10b2e20d446c432387ee1f3433f8023064618fa28bc3f70a8e43cc41d851721de0b442cb430799c20c1c59c43f787ee18fa183c337066a2bfc55e83cb039e0c1a31fcce116722e7400d43f78c7e19fc1fb864503e64c421fbc18518450b4633f8ce11672008c3e682d1234a052411c8a7d00350c8e0a48187036e4c448a342d187ee01cc3e682d10dea1cb45eb42d187ee02cc598885910be2cec59b8cf50eaa0c8c1688bd687ef1f3433f8ce11c62304411e840f242a1cdc9f0880910e603245d6407399c22ce403986c5003501ce0fc8073166e217c2ab407387ee2bac6708b3919fe2bfc42c87e916762af467a802b139201cc4104cff87ee2bac6708b3902be33fc55e43f799c22ce49ff82d522a61f5c00c83f7003534d60af8abc9a53078c83f4d1f99c22ce457f8ad5066e1cc46454be7a8a62f9a2f9d4530be5345e16a8f1708a7114c1c646f393361c82335cce11b562ce229acb87139232446b989cf17d6377c4cd86e10e863fa438c87f70a5a3e043799034802b0aec00a4503908609f42814063847608d4031801909ce43c472545038e361c7433585030a6a34565dc84e09887310c5c049d588162752687cb310dbe2cca680c75f0c6d33fe1a6801a99eb338459c8c35033633d267dc65d1cee29aa0bcc179217933d66708b39157a0ce419a8cd919c22b5457f8b3909860c9c1448b3703ea1bdc3808b331662161459e801b01ca2aa478741f589860c9c0fa42898e0e0a22193c197064d33666128b1095371c040ee8a7b1535226606a889899a707146ab4ccf99c210d441387e710e532161aa8701262d019e03383a5157a120c6128b7f1621019e1c78aff190a2af46708b390b66019c5884c8595fe19746708b3907362bac6428d5700360cd4664d06d15a932166708b390cba0eac1748b8705f22722640c7f71f3e21ea3cdc70128151b261c2838d078a39ea2d7c4530709057e0af83e315aa10d42abcce116720a6671e801a82bf0e446708b39067216bc4e9888f088a0af44e48c9305e204e4364844320b6348c4878a1b06da30cc0d0815f012a09cc47581131182230c46a87090e22072c2ab879b053116be3648ce116720ce45c0912316622ccc8778b110b5e00e459047cb87220af419c89ed13d627cc756890f111e0bc41b68c33088a416c221813904e6057c04a8c808d932cdc36483630c9e1f2a364cc8516420d8c6708b3906721f2c30c85a51b8e03443648ad4990b33842d88b3880e71f9c6708b390dc21f840398b3298e7338400d8b38985b23bc15147cb99c22ce43e585b116411f2e6708b3915d60e4419c8c2d104216cc36d8b1118e623dc6208f7d167a3c3c3e5909d16661b7c3678b3098e70af46708b3905e202cc7968b310dbe00e45994c2d95d627244e3802b18822cec7be8857167930ae42b8b36984b33842d98b38982b0d6c05e80f483830b6c0e04c0da6264f8427d435186a22a6a5f4c67518592f9e2c785910932030c02f4bdf847600625c2c2b50f762e14041840d0b0d101e0378406919323245f44bbb8cba32941418bc697333cfc9d54b959e5216442c780c10192127c33a944496db29a43d584df0b752cbe24f8dc090ef233443b4b2d958e0af45178d71119a24bc43b8f69172a171a592cb1b0ad23eaa574cc25113d0fae0f483eb06252b4e5c389d3111e273c5f589c919261b8401a82ef1fc20afc88581eb0d792a6e0ee8cfb215529ee1eb91a294ab0cdc15d89c919260bc44e9888f138e2ecc82d93810d0e024c7bb4649866e0fbc52a864919b529564f9888f1f4d28a671e938694331f5453e4a1785763f4a144c289054e00624ebc0c707ae30522f7c4db0bde) (q (ReplayFast.packedGroup 6 0x9dc200894f03fa2c848ab82dd080e332c5984407929e32443478f0b0b05100633386b910c21fd42ad863284ef2e1c4e386e1013a034c46588830d723fca05acb3d00aa2bfc6708b3902be2bac0db8b3b166a215c59b86e102de0ce45c389c91922286c2038979016a10041d182770ee21ddc3bc8b310cba1a3c348848305ca253c78585830ae615b40178b21162219f43298be505a22a542ca823b0fba0e222c1c65d0d2207145258551802216c44564401816a015457f8ce11672057c575840105762b540c0801a880302d46708b3900aa2bfc19c8857166e2e1c4e48c9319221b8445085510b062c4405b8a4b16621dc4200458380aa2bfc0af8aeb05a23d7c2c78b3109065132168c83505a1154602a8aff19c22ce40af8aeb067204bc77c8bad162214d641e82d1998608d471340b580aa2bfc6708b3902be2bac42b8b370dc20ce45c389cf1bbe2a4c5f58a1b0f2a1f4c6c687f50fee0b440ae80650ab61564527846110ba0ae416a83a311422b5405a8e5b10f1101e59e805515fe338459c815f15d606dc59d8b3510ae2cdc370816f06722e1c4e78ddf1526274c4478beb1392324c6488a1b071e44ec27f85350f2a36343fa87f702ba156414f8a4f10ba215454088d31266237c2038ad30576396c0e58ef90cba1a3c785848a8a6b015457f8ce11672057c57583c522762f4459e8857166e1b8419c8b871392324441c85350cb619c4598854b8d1e120c2d9858f162114d602a8aff19c22ce40af8aeb179a1cd411d84e700322f9400d416f836e2cec59e8c2b00aa2bfc6708b3902be2bac19c86e1170e271c4e98bb3111e05bc29a83e10842108c20f8a810886111454a8ad5053a063c29482bb1a5a21742d988a101263bc229acb3b166a14d459d805515fe338459c815f15d644ec41c8c87186914d66708b3900aa2bfc3a0815f15d620f429a8cc3046a389c61a440180aa2bfc6708b3902be2bac2008cc28a6b015457f8ce11672057c575884b0fa60b4472c801a82df338459c805515fe0ce45c389c71766273c6ef86e10e822cd459d815f15d6286c1c783a1074605bc13b8795109636340ae806505720b5456a83eb11061fec21b8d2d01a2169400d4277871e015457f8ce11672057c575883d198608ec11a8e2704ee2c42200c23b04ef214c53e8c3a82df015457f83a307420e3c6708b3906722e1c4e9888f13a222444e38bb30e822cd459d815f15d60f8420f8ad5057634b41f58f7f0842108c54a8529083e2b5402a8aff143609dc31b885d02de063c69387f30cb109de6708b390eae2cc47af817f186906de59e840119b22cd402a8aff074a338459c815f15d60ce40db89c918b6324c5cf874104ee338459c805515fe336459a81b71392316c74f8a1b1a3217f4598897f0d5a23d419c8ba113a6223c1d286551a8d145e1608866836f338459c85b1036e2c8436d91a12816343a200ccd900aa2bfc1d28b3d08022ccc28b8b310a6a06dc36d86ce8a6b015457f89c918b6346466c83a5167a100459985171e7a2cc228bcce116721b7c69b8c5d036d10066708b3908022cdc3e1801b0c7618fa262d0ef19b1100602a8ccf15fd0fde1bd862510b90f763138dbb10810dee4e489c718b631042a4884080ab0154599803918e50dde846806885a325e416e8387070a048411d8a9480cf19dc3e784bf0e721b440f186db176d01566708b39186a015459d806710ca009c04d8c7281f31af436086670955019e0338c731992338459c8027157a015459d8865166e2cd421a833505a22c3c598406799c22ce461a8067166219746708b390dbe009c55e8aeb057a015459d885910ca2cf459b879f18e603e40dc8c8b1bc246dc0e283f907f60ff43128bc685a319743cb853481f3009c55e8ce116720cd417d8ad480cf338459c8c3500aa2c3c59d4055804e2af46708b3919ea015457582bd00560e6c2d989c9162206dc07c86df0bca2e64598405599c22ce40138abd143630945888067167a015407c89c9139e271c62d8beb18823a7c0468377166225fc5358e9705a10dde6128b1100aa2dd207ccce1167206dc36f8b75166101560338ce11672179407c86191ce201540db86df0b4a0dec59843079cb2414202ac067167a179407c86250c4e30945888055166e338459c8027157a286c4e489cf138e316c5f58c411d3e20a44168741075629ac598830715aa099c3ad8a8b0b062cd2183c0670bca03e47a88e7081f3019c6128b1100aa2cdc0138abd05a22cf46708cf516720c1c2008e970cd627b436f8c83166226ec07c430799c22ce418381b701f21b7c4dd8b30860f338459c8a1b1392273c4e38c5b17d6310474f8829105a02343a083ab05ae29ac59842398996350a033c9ab00ab338459c8c3519c22ce40138abd00aa1e543cf8b3d00ce0ae415d8ad5068a191c1a7915322f6006a033c027157a338459c86e119ea019c4508f871381019e11c8307004e2af46708b3919ea2e1c4e4823919261b8434d80670bca2cc43388701093a33bc5f086aa80cf33d46708b39170e2724648806684ef19c4464881a80ab08e46708b39004e2af467a8b87138e2ecc4e78beb1bbe272462d86e1086a0ddc13a875d00aa0c1c41942758ab63e4a02ac05519c22ce43708cf514361a1c43d8275221e09dc35e88130cce0c4c4338ad5005e0b5451a437799c2) (ReplayFast.packedGroup 6 0xa3637b93f684830c3c735423799c235ec64188211331052e229841f05aa004c120807d05220cbc11b828d04020e141c68d4d029604aa148c0e50482004c040841f1a2e0a443bb424185aa004c20f873d04821f8c1914241a63a09042d747e199c22daa229c4530e791dde5f191528e7b0b5420f873986960ca2229c41f05aa004c39c845307091ce64b7841f05aa004c120829122a62f8c07586731b89090698e824100b239ea191d1bb06451cc60098055163a0c7c7e34323870a0c8c1c6472d858210da393c2dd10091c7621f8cfc8e2b1cdc03187348c2302f4058441b99c221ca012c23b083600921edcce1145e2bd45ab810f021610da045cb7f0a4202d4045919f077e0f6a23ec6df1e5a2afa1e1cb6707862b8c16a8dc7171203946e2854d08fa184406080b11f320484322461185aa06ec94d832e87872d9c38a8b6110ca2c346f78a37066e1c745a4872715960aec39489c91926266c00b861101660324179908905e2323c0e1838f07463d9c41e80551c4e0f0c1378b5b0436197c4a78577113e10dc343874d0e3d1ca66f788210dbe10845a946118b26184424882dc8c23164c2488b670b2204b43089051016204849674727859e0f0405a471d8ef60b5a38acce116ce37bc3f3871d15c61c9c56582bb24861c545a4887107763cb405980c918c220f42c68c6d17361a9a393cce114ca21c238ecce101ca453c438471599c22b2c6f786e30d061f9c5b38363146e15ec15d87150c0e389c4388055048a10d404d882116b60bb44e487430cbe3b4c2418d570b26071405988a1129e15dc44f8861122e24c41d8804d09151c566f785910b1e02cc06484831142374c17646f585863fea369c57714b51b464fa86c08d9300ac97046c580260152360ca870bd2173235cc71b17821c62145c9ed0e2a35220d8c1b10515130626082248d6f396c5b646aba5863cb234fc2bb14b51a663a084d7187d0cce33b823b210e1c0ca01412995f62ae419981291502025c05d866ba1f20362323c81b0b2f20642cb46439072389c11a83888c7f208c3938b008c77206416e847724dd022611a83850712206416e926f177e11ec04444eb8e6a2e3427586988a2b14542c743df82b20f7a0e0c67f038118ae16a8a351ed603aa2cbc67d0e52046c1c5458399fa2db22abc2bd021a233477b4551831e0fcc222454b81760bd2262cce115e910de26f84db0d6d108601c801a882f271c6208417119619745a992ef18a5105e4e9888f138e31044e48c930ad2227c2ba857711e621e443e88b5082e2be458683911a8e0bc40c880ba882f187c629884125de1ecc315889315c90f0e1e1823504dd10067138be683ab07545f88819070905d66bb82dd0182414407b80b102ea053a00bc339002d09be158826e87af23944a18225206a1c721bcc79d26f50d067798632836f18dc68d40738dc21e8486e4055836e01cc41f8ce100aa21b213bc67f1a61089e04e888083fb07ac0d3800f1a5506de0db8abd03fa271c620807319c22ce402a801b044e2ccc31f8ed70c321cc44224227836e2af40fe8ce11672015457f8073138e310474a8e3f011a1d6c47789d3111e272464981b7157a0ce42ab8ad50e62347c15d8cdb20b60a8c66a41fd99c22ce402a8aff067216cc2d8882116222c8401c8b0f1a1d06de67081b71671025e04b891e836f16cc0cd8b1082df0d041668edd19f2105a043cc790586021c005888082bf0f5c9d2407399c22ce40398c34818b089c03440b5819648e2039c07303362af2039cb3d19c22ce402a8aff02be0ce457581b7167602d4599807315aa0aec0b78857166e16cc5c08b11138e0314465827703fa334a062c05515fe2cf40af8aeb0cb6197c0628b35141a3a3c713945284ef338459c805515fe0ce40af8aeb00e62b5415d8857166e2e044e48c9114361a0c3f085b3162220440fe868f1e1609dc1bc867b0cf200bc2a8437999c22ce434187e100aa2bfc19c8b371702272464888110d1e120c2d98b1102be2bac40d82dd06f2183c37b8c0c86f3015457f8ce116721a0c3f08339166e2e044e48c911022152a13bcce11672015457f833917022724648868f0906057c57586770f9a2834713858e83fb1d043a18b350cee1f345eb8a0d0e6e0de4731416f816a2ccc2628b30816b06dc59d805515fe338459c815f15d60ce459e8a1b016a1c2c332816f10ae2cdc3708b870f2e1d243a187471392273c4e38b311336377c5f58bb31b422f0c0f181fd205a11b413b8ad521ce396c200809d013234b445083ed074610dc44187fa880f19cc34f44018672218443f88d10c66238c0e583a315a509de20f82d5065e47ec40d86c90ce64bcc0758ff5263a38ac5f190e483fb015457f815f15d6286c15c82bf05820aec56a841f065e1b2410d87210a6611ac4b184e082df015457f8ce116720ce450d81fd058205bc61541fd80aa2bfc6708b390672286c42b8b370dc22e1c8168797187a05bc4e489cf0ab6156400680991336377c4508a6902060e8c68a416f8cca1b845c38797187a27244e7855b0ab2266c5f58a690e3636845e1846b09c2069c4b140b5836e2cec02a8aff19c22ce40af8aeb06722cf450d8b3502de215c59b86e1170e27244e789c713a6324c6ef8bb3111e2a4c05a83e10842108c20f8a81152a2b5429482bb1a5a3cd482d80d103ce)))) (q (q (ReplayFast.packedGroup 6 0x32dc29d87b88223338421a82df14662d1c5a88ae115921b7c32e82bb104227244e389d31922324c4a6894f18722ecc44791310aee0fac2cb83a30666294c282850d0d26071444f8879118223cc44d82a30d82349c08845978aee15a415d8035038a227c4798d470322296a1afcce105220e4c42b8067086a114c00980550e160d7c2cb8f2105be1b4c5198af7168e2d44570906f15920e4436f865d104200d44e489c7038a243c4a78bb3113e0db41f58b768da7338421a82df002601547e780c30bd630dc481892713be3ab43818aef15b22b046a2908b0da63492381cce1086a0b7c7e789c11e421b7c576803315ae4b546a289810da702cc068818b01ed165e39e845310ae019c21a839305220d7c00980550da6165c4e48c5b0e06197457b8ae10586253c2b4819b16391cf6229806707260a441af801300aa165c4e48c5b0bd631a40cd93948e072d442f593548da72d1c5768a1118d2277c323cc830b2f066c0a4447d838a227c43088e9115e3ef4948435f886a38f2148cce10726215c033843508a6004c02a87e716c62d14729847d1fda0a4449384b70dde0d7a25bcce1086a3fb441689df1d5a2b1c5a7865d145e2b7c16f82bb0d3a23340e281c70b2e227c0c88dbc88fb3384009885708a62d141c9806700aa11f46708b631ca6066c6708af518d227645a7865d086a2c6c2b48e3d151d11f63de847d0c3211ea23ecce10f7a215c05a8b630026394c167847708f7214c47c8c7088ef004c02a8a7d0eee08ec825838f0e76040441684d7152217321c9c0b50f7a2e9433b80131752340c41d825b21e5030e62d801300aa3f3c61b40b580261dbc05a80c310121c0c5d38a991809030e670801300aa114c42b8741016a030c1c9801b06bd0e4e00d8ce116c62d145a78e5316560c6432e811b8ade3b52061cce1016a378c097876f0eda1d0442b806708a61ef400980550186046c5b18b45169e39ac32e89df13b23ab41c98a8f0ad2165c0cd8b1a8727338405a835f896e2bd208dc013023603942d390f30e7e2a640d5c4b5096210945c9411b886a046c0a489c918b60d7c8694149886a174a08dc12f00260154064811b1cd6277c4ec8c8302922b34576839315dd05266708c831d5a10d41cb81ab08ee3c8416f88cb104205246258b3f0d0a3f820d5c1ab08ef00ec40d41ab99c2004c02a85750aee20541cb857b086a0b7c618882102922cfc56c8a5b1581052636d80130dbe11f42158d770066045410d8c9a823715ec5198af7168e2d4457086df0cba0b0c4df819b13922b246498c39129e0e4436940c3901620243b68de308a619f433f81490186046c0a685908293432c26a411b8cfe19f440c80c31f6902d66f187bd016a2f94405842b18e200640a48e310476206433e811b071905263de8be5002631c400c88530476052439f847b08ee06aa1dfc94f187215dc430901086670cdc36f882113923244895865d0d22274c44789c71766253415d81c5038e253c61c83eb0aee227c43c88c111e61a1c15185e90a02349c44d81218222173205ac01b19c2378c3b7876d0e82215c03384530f7a004c02a8b63168a39ac4ef8ead077e02d432d865d169e0ccc670801300aa1ef442b8b6300ce394c30d87e302420b3c6eb433399c2114c5a287bd10ae019c6f1876d16c6004c02a87411cd6277c75683bf016a19745a7865b17ca20241998cf100310efe670812f002601542b78b2b0e7a0efc2cb82cf1482191a2cbcce115be15d42bb8569102a28bc21a8fed0b2d0efe6708adf0aea15dc2b48815145e0e3c1df859794b62b1a2a9c89f1b7902d6670885716c6004c02a87411cd627644968e530eda378c3de8ed5057202d4405873d15be0aec56383bf0eee214c63885970e5612d42a94597871604042e784d71822165c39f477794fa213c73c473da2a6060460d8a7c816b1ef405a83d58646454a090c435024102d6670885716c61d040098e531daa0ae43b68adf05762b1c1df8ce1016a2daa033cce110ae498c22980130e161f9c39e885f16022c2c6be877700ce2c0c1ea801b0ddf1ef48a9802514f90f5667086df0cba283c0098055107e2b3c8ca82bb13821a6c41083ad07561d7c4e489cf138e18cc343894f17d62ecc484889f03ce396c652853b1d321ee2033cce10eee217c39e87bd0dde18641ea9153234a2b3c8ca83e118e20aec03346ef8cee004c42f80550dde15bc7768afc8ddf1ef439e867727ea1ddc170801310be35f458580550fc604864ed8ba90dde340c75b8c71225a12cc4298121030a1c9c16e8d8301611dde42f87770e791f8e608869904ed1dde55b82cf0b662bec045c08b21791cf642f84530e7a2c0c264801a8e7b1cf414c8ace8e7b2c0436f865d15ca004c1618777129e27242d988210e7a2bea3bbcb010dbe35f45858df90e7a27040cd8fce8e7b3384184819b05bd13c65f282770476006453e84f088a7338433887bd0ed21cd42298b6b0df2004c39e85130a7e151427b473d89a6135425a883a8b5f33840098055165615bc30d8b631ca6171a278c4f10a8e41442d544b790be38f4670801300aa1ef442f8b091656186c5b5856f08a62d14191885710a62d8c2128e53072e30dc2b089df13b224b42e384d7109a12dc5a7865d119a0af40cd8ac688a71da416b432386961c1c63f429199c2004c62d8e531059) (q (ReplayFast.packedGroup 6 0x8ba188cca70f4232940c7819109961d6c38e8bba845f1b1421582db084a1004429877914fa4b6411784f70cfa1cda0d5c6c5093a312c6f583e700262b1455f86d7156e28c45c089c9129e15bc55d8ac1139e2fac36f8a0301a2169c2518ca503c60c440d58ab286230c441dfcb811392253c2bb85691872274c44789c71766324436f831303ce218449883bf183a1a4c3ab848a877f0c4c0f39059077d1e6e36b88eb093a2afc1f38013158a2b246f586c5022234721f3cdeb1582127455f86df0d8a28c41f38ac9061e1e6a1f3c6c50dae2adc24e8a3110ae2b0c6f58ac1157e312c5018ac51c764ecc5c091b71aae27244e789c7033e32444cd8ddf1f022ecc0248ca9181e1eac0e484df11a2236c472875b10c207ac112810d07ce15dc163809701a6028a518c6d711d528b633290652361127624e8deb054a3e823cdc1110d351dce2f68a4e893b12746f587012016135428e8b751f4112766f5849d1f411b5e6f5885f0b662ae436b8859093a1c0463687728daf12dc6f5879b10be2b1478780390dae0aac5608b8706621b1455f8c4b145a2164564811110463cec5c889df0386120c6bd9189041e078c65284a3099a4f146f2867d090128b66f5879b10be2b1425b85b3157200e46258abf0dae130c5608b8706623c3c50186c5158638ec6d389b3094629bc5168a31278a017c0f78bf494df217c56284b700721b5c36285550fea21644d8915d159126ce6d08cd7131e35ec648894d133626cc3488719181e1eac77987f709be2a940d0808494cf00e4560479b90be1e6a47ccdeb0b6623e23cdc9c918b637ac3628ac510b2299c5648111157e49742d9879b1571299e36289c910b2316c4118ac894c729f4529c0ed247d26062b4900920bd1c562298291139a19947eb434d83ee36ba149c34d05262dca042c27301090126025804889d719f42754001857e0002033c81500cd19164c08a528c2b09dc38a40038e8a000a2dbc5b70c29184e2db86448bc316dc309401f8b6e007a095c5b7025513ee2db84fa89ef16dc27b44fd8b6e13f202ac5e100a9176e2ed80548bbb177402a4127824e015208ec11d00a913be27780548c0b181402a46098c120152306c60d00a9175e2eb80548233046402a45d58baa015208fc11f00a9049609280548c0f181c02a44e989d20152305c60b00a918d631a805489e713cc02a46318c62015227ac4f500a913b6276805494b71f9c05a4085848e29da027c65d01090126024804e800300045314015866a0052022c4550089295e8038a6e83c31bdc0f04a53a8aa486a44cc7071709035e06b889888f311e47664a4d8672390a226c44d063d290671e87e086931bec1a445ef8ad217ba227c05d178900a6014844e807b024401e406197b20182066c3c101991676383859c805b00b453342078e02081a06ec6f701b928d602e941a945f00b452b441188224082329c67d0ca512be37b84ae94370b5478b4a11852a2f524ffc701251d0a9e38382a6836719d40d949fd83361f8211ec3551535018e11e806285b7183c643412d85b604b20d2c257034926ee33d8d8493572e0c18f4999a26a37aa1bec37d06bd2606a1d839292df49cc0a44923a6360c7a48fd2431bdd245e9718dee92132de418f46d796fa37aa2f1c4931fa1098e37b82628657446436b832a8bbf177c02a429985320b7a15bc5e300a9098e0fc82d919d6098c15b8e3691f30b5c55c48eb85be38f425b48d98de23284406c8191019180e564839306722c2a195c0e506960caa197c8fb16ba0a4422981491962180c6074201903219ec1008679065d2326339867501d51af637086bc915b069c475489b81ca462a197c0eb065d1846828861090f70e449574141949a05044f5487399c23cda438cce1165921b66708b24876f33841db42df99c20b7a434cce1153d186e670861a909f3384550484d99c22a3a41dcce1152d0c6667083189067338453c419599c20652409cce11ee1202e6708c0a901333845ed480599c2266231ccce10c711fa667093508fc733846aa47bd99c2315a3b7cce116f51cf66708fec8e63338492746ef99c24652369cce12421191e6708fa88be7338496d459799c248ea2afcce124d514ee67091d28a1b33844fe44b799c227fa23dcce11a2511de6708b0888a733845ab43d599c22b7a1d3cce110d10e4e6708b6286bf3384595431f99c22c6a148cce1169d05266708b44816b33845b7404399c24d04009cce10086004c5b540678b8e173c0b58ffe802733840cd801300aa114c42b80670726010c05a84350f7a1f9c0a48b63168a2cac7f68ac71ca619742b7882d13be2794466888f057a12dc1ea84c48293010c00d41118bd62b2205acce100362d3a021c0b510ae1ef41af80430222010c3de80b506be1bbc148839300ce215c229842b00260c7c1678be518e20064429904b0c32040423b87310c8e25ca088cbe504ee10ac2f9855f0031010e670845310ae019c21a83930fce1ef4148835f0dde1c2c00980550b320d8c088804313920b7c0a488210db602d413b81748087338421a82df0026015462d83a70086337456043a799ba2aca021c01300aa316c7358c3718b610d40098055107e1c2c1c783a5244a0ea41d38a0318961d7c0218687135a143415c877708f5143636f8821138e2ecc4e78beb129e0fac44f81e71cb6) (ReplayFast.packedGroup 6 0x118e39688cc87cf01ac390821f113e1b044c888cc82e708043418f0d063e0b2426283bf1bde187c229874f0e9a197c671874102e6137442089ed13d63ab44cd872107ce17942f6883d147a1c24356838f1bd622d4476822500160afc0d0854a87cf131422984dd0a52187c42089eb129a266c2e385cd0e4215bc080821b06be0b6c89d84fb07160dc640c82dd0962373a0b9c201063e0efc6f7861f08ee1a0c78684530e9e1d343a18ce30e8205cc1488cb113d627cc4a6888f06e204dc64c81b70aba25444aa875b12b204142e5856f0b6904de0c8818f026d0dc623b8ce30bca17b441e86ad0c6e0e3c47a885d07e6063c86841738d063c3416484c5077e37bc30f847708a60c443a7874d0e861d041b883e7032205cc1f9872512ae118a272d1771b89118e6f7855d193105ce23b81911bde187c42389eb13e227cc4a688910cb21f046f7861f02ba04140b985cb01a215bc1af85a508c6169a1f3c74106e2187c23b8ce30c6e21741f9884713e222444a943718c3e11dc67185e50bda20f451e8637071e21740ae83f3031e1f1c42383db125508063418f0d063e0b2426283bf1bde187c23b845306221d3c3a6874319c61d043ca87af10e61ec4386820106e20f9c2e685e50bda211441e8a3d0c6e27cc1c783db10ba223c2a843e78c3e253491843718e1a37bc3d8861f08ee338c1f989a70c6617b40c885cd129a25f44f5881c8403114c38683bf1bde1ec443987af0f2a1a0c786831f0592131430f847706221d3c3a6874319c604041b883e107e61dbc60989a710aa37ac1ed88ef0c6617b40c883a30402171c4bb888f1a8d080616a8ce30ade227c6e2835f033a080498e4371820237bc30f831f0e8221144f689eb13e63ab44a6888f06e228f42f28e270b8e28d42b78e5513b60d7a1b8c47719c637ac1b883db9bd60cc446c86ee86e3187c0008a810c6e1a1c42e889f0aa235642e342c9877e37bc23b82c907cd0da61b6837504ca1392164c3bf1bde11dc1f483630c3e1a0c78684530e9e1d3432f8ce30e82243c4a6850706d21c4c32882c90bca170441e838f06e10da61df8def08ee0fa430f8ce308a61d343a78507133625341b186831e1a0c4432f87410e4214e411082230bca17b436886c1107a18dc230810d06d221741ed85291dba13f43c04507929a243c30f87af0f621c3c38685070bda18dc42e810d0ba220541ba42c98b960b247eb4651902a17141ba45398e42171c11185750da1141e3d787b10e1a1734086810b026d1396086885c8997111c11082a2893b25344878f690216513a1edcdef08ee13141f4874f0e9a197c6718deb057a0f6c24e890f06da30cc38785bf1fad12766f7847707ce1312231c4bf0c250f6e1f483db07cf27ac6a943db857a243c4a6836d186614f4111857513e90efe341831110ae3c321d9c53913ea2aac49e42c9898a0b241ed4367a36e2d321b2cb07172e2c12188c45316ba1d0c0a4420b89ca2c62027c4530e8a2d7201bc04f0dee00da0d5cc2301a2038c18b91590db100de6f5801b006e013a0d1c5e90ee5018e6f588210b6626645878ab8809f37ac50186c51582127455f86df07ce004c5628a31170227244e7894d1bbe2fac0d5804f00e61e8430e87570eb246dc65381a9062214cc25286d11569013e0d5881505720f9c0098ac5093a2afc6f586d7156e28c45c089d3111e273c6ef89c9129a32443cd88270e162b0436f8c4b14061b1402781a31aae3e0434787fd0906155428383670892112c69783e106ca0e3c55a820b1d460e141c3812f00be018c5d685b30a4e183c55c43678a0e063c32b865110ba171c4a28fa28347013c0d583e700262b1424e8abf1bd61b5c55b8a311702274c44789cf17d6377c4e4894d0f36209c56086df1896280c36287570eb2068c0c886370d5a246c0c78191102a21743ed910b0ff60ecc32b865106cd068e1f38013158a127455f874103560ae46f586d7156e28c45c089d3111e1e6c224844b07c20d941c78ab51d4620f42d98e271571013e0d583e700262b1424e8abf1bd61b5c55b8a311702273c5f589c919222b0436f8c4b14061b1414f829d03461fb48db8ca703520efc42a8bc711aa0b1c2658463009d0efe0d583e71bd61b5c3cd815d1b1a16cc25b8ab91c7a1a4c79041a3853a0a7c40a8deb170227244a68c911aae1a3c0d184830392234446b875b126e18842d98ab9154a309c2c7431189460f9c0098ac5093a2afc6f58a311702273c6ef879b158214a403984a918e21d0455d8fa105b644ec2d18a190a6906ae1f38013158a127455f8deb0dae2adc5188b81139e2fac6ef89c90f362b0436f8c4b14061b144a78c390ad215bc2bb8ab9157606ac18884a30e3a10ac2d18a7d0c7a286447580730f421d048db92a903c608bc2008ab3280e0f841df48eb895624f44a08879221e1c9238ec6c50ade2aec3cd856915720f9c0098ac5093a2afc6f586d7156e28c45c089d302ba063c3108d8d21062ad4349c42b05b61c72188c6c50ade2aec3cd8569157215dc1f38013158a127455f8deb0dae2adc5188b81139e2fac4e48c9113a62b0436f8c4b1406329c141879508560b6c18886930c42420c55a871d9ed631c489d84010ef214d2349c3e700262b145608deb093a2afc36f8a311702273c5f58ca70f421e54652879b1406132c5dd8ab3033a))) (q (q (ReplayFast.packedGroup 6 0xaf46f582b9079607ea052c0a507aa0aec6f5801f131a0522052c0a520da1f82052c0a5003e052415c8107098a0c6415e83471bd6400c06583c6820f02943a08107246a0e4a083c01f02921d0415940a58572007c0a48741014a181c302830314ca37ac08382bb07a90c0e2628319223e0af46f540a5803e052405284c506320af41a383031bd5029600f81490e8229946f582bb07aa02944ae830187260ace16b804e814b29946f582bb07aa41b430d835f0bca205422981010b9625344f580a510b237bc842886516b902960a681010bca007c0a48393029616dc0278def192e02920efc6050c12017c0ef82b304620f242038076814b21cc052415d91921ba2083c4090c0a18248a0930f00be0e1412e8231080e049a052c8150c3e3414420407980f2049a00fc6831e1a0c44432815d014a007c15d83d50af6290200fcdeb06aa007a030c60b00bd007e08384c50d063c343a08a3d07820efc0ae82b905fe0c041e98061036210bc02f860b0256007c05f41b199720a3c0d8442f85724afa1b9cdc70fc1018603e81b100c105763418f0d020e131405283bf062210bc2b3835f02ba0f84432876f06370b5488c415d8d063c34188886502ba0f54052842f0ace087e71e835e82bb0294217856706be0efc6f7837310e60a4408384c508a61a0c1888f0d0e9e1d343a0830902ba189442489ed13d635fc6bd899b043e0c6c1898c8901a20cc4251886505be03f451e8d07200a16a210fcdef0c4a15ac2b688730522114c67181e7112a219c31988e90bf63fc4600852b10ca11dc0c88c9882bb15ac2b6865f078a1d3c671821f0c4e21244f5899b02ba079c43385d882bb189c42489ed1afe057418d831301a20cc44328f84843f0f14671896924aa159c2b5874d0cbe32245e7868b095624f44a08945112e1c94270821f1802229c4d0442f877e37bc1b982910d063c3408380a508a60c443a7865f119a27b483d8def08a60a444398ec30c4a189c311865f129e263c466899d078a219423b83ef07e2217442a88e7127e10bc11281a7001e12ac644442f90ba251432f8c011a56003c2358bc719110f1630f85691d850dce052857b065b00e43f041078d06029422983bf1bde0c44786874f0e9a197c67183c506e6186430d861f0c4e18942178deb097a382c0838ead097e16ac42e8221119a197c2b6856b0b820144384894b118634ac089832d134117062b5856d0cbe0e64791836d038a244c008835d129634aa2d5cead0bee18dc2e08f23038a225a25fcead0cbe1ec44668f030ada16aa083cdeb08a6338c488899d020e0db42e283990fbd041e6f583630af6114c67182210446217431b83990c8e040408385dd056e20cc305846109f212fc40444bd9bd637bc312862708a6197c4398865097917161ba87210202135c15b45ab99c621744198637038a3c8a25ec4771b460fa41c889ed13d62334781890f0ada131c1b6442f9bde1894313861f078a114c32f8ce310ca11dc1f4842f052221cc83d89ed13d62334781890f133615b425e84c78442088c41944bd86da34ac1ca8bb8885f37bc30d861f0c3210bc16984bd0b56131c07187c6898f12f43788a24885f169440d867917f24bcc19285dd0c1a182c76e84c700bd0dce22983bf014a0dcc21744638c6a18c400c437388c63b5c1b945c181722584756858b0d1a3c8a231c4631bdd141e1cc863289970f541fc836308ee21ec52c446387aa197c749856700720d7a217c4530e861d343a786831e1a0c441df80a5078a37bc32f8ce3052221cc21783d51a9e0fe44f689eb13e63f5c6bd890f111e141c170886508ee17042318897112a23c431983950322132c1b644638446118a2e0c68b1cb6291a283c3d50cbe353c4f68f031d5a0fe47eb89f30e9e1d346718deb09fa2254014863307323c8c345910303c6395c07944fd8cbe088c0e2846383ce229a217c6831e1a114c32f83bf014a0c441e28865085d0cee6718897112a242c319833b1df510be6f783631d4a0f9e4f68e3d0fc50f1643282bd1bd60d8c18c836306e62dcc149842f1c4636a21b9c57b0fc10dae2d6835e814b1a0c1888f0d10ca0292196c91506e907c64a6899b03e217142df853883e3253448783730e26088c36040a58d063c3418f8741014a181c0f8828985121642100c60704020a2616482890b1d0b262ed929300a90a2677789b5260e1772100c6070b2107c6303883d190e44ea0b9c67b0cf20302079cdeb07aa0b7c70140e185aa114c1af90e30522371433d8679024e4c745f185dc814b1a0c786831f08a60efc188874f0e9a1d04164820102e6029413880191bde187c23b83f1108e27ac4a6831f09fa27cc447899b13da3ab426284530cbe03842838a3d07820b3c6e18e2704ba0182070c2710032131423b831f08a6338c16a87e90b8203846f583e706623b2c196835f03e215bc6cd80f2814b37bc30f847707e2211c4f5894d13e6223c4cd89ed1d5a131418f865f19c601fc1b585c11bd60f9c1988289078a029441e43e79d5a197c0008a810e121a1c461889f08c60f9a2e0c2d5078228021b5c31f1bde28fc2838a3d07820b3c6e1836b1325141e1ea861f08ee338c6f582df192a0004540889f0d0d13f66f7861f07e2211c4f5899b129a27b4262845319c617942f68a3d0e121a1c6f588c30bda197c1f385bd1dd6) (ReplayFast.packedGroup 6 0x1a4052801f02920c7c23b82910cca26041c78397098a0b3c0fd422b8d8a0c7c23b8453052219941d2898083bf1b142f385690c3229f47e385c71ed209c40868a7280d3007c0a490ef02fd003e00f8149001e01a40bfca850fc104c624980ef00f3066460a4069801e0c7c41f80a5003e05242298741052221cc0bf806900f202ac55181138cca20fc86486fb0622032c30c846319620ab44f5899b01d6044c306860b1072017c0ed822d04dd044e41e80552276135c2a285130e420b74407821b052e0e32075c5d5024e20f433984952275032e37d83110196047c09386730a8a1a9c1a485210bb5032e37d85dd056e1834305854509f22fdc02f853f056208aa03cc741003e0524052800f02fe01a422982910cca21cc18f80ab01960eec41e860d0c16017c0ed8c63089e118c10d823100f20f841c0907b056e27ac26b86f280f303ac40c8079070d03ae38086a88197007c0a480a5001e05fc229831f052202ac034898d1bd621cc1c980cb07aa0b542048345065236746c488c901da03ac231931d003213bc08f84bb0bb6372c24040cb8cca338c06589eb20f6023474b83ff0e4a1d6c42e894b151637ec1d680b913be27847568f03119a0d7417a8897034234aa065c7510ea61d146718c5b1f5637ec54586010c6e22544ad80cb20f6023474b83ff10b9032e4f68d7b0dca396a034c01f02920294007817f10e60a4418f8453098a077c1ea80cb174627ac62d80690726013c2fc80090abd01a63328ba313d6418c48789ed119a3c0c6bf83f919c621945ae87490e8e01a471a836d0442088c44a8867020e26242fd8131056501a61fc8741071e20f4306860b00be076c227821b06ea04d408388bd112a01a40f390b0819713141ea83f90cca20fc0a48ce30e8211dc0f88e33104e27b44f589f31e062334487899b20c6223c13e8113071e0e4412c8395107a37ac306860b2192077402f87e704de032c10d8ef482270fe471a836d0226088412682230e8e219c5418989056718942ac8c9883bf131400f8149014a003c0bf845305221994439883f063e338c18481df08ee368c1f489ed13d627cc78188cd121e223c2b681f1104e0acc1b6836f0226088412682230e8e21e44338a8313122374223862503d61fc46c842b3871e0e4477e8dea822715b41b6836f04420934111889510ce23bc4d188c105461d9c223804d031e044a13ec8270e82179428785fb107a43241c787e706da093406541f1872617e440541df898a007c0a480a5001e05fc22982910cca21cc18f81df0726013c2fc80091bd6157c8c9839b13c215b42b58cc70aca0d74313862507f609f20efc31f05221d040558599086a0c24332886516ba1d243a381df0ada15ac0f88cb113da27ac7568d7b121e266c42d8deb0676088c39082b307c20ff41fd827d0a662f2464486db03c6342440c89cb01210ace2e2863108c6104c44d427d8e4a20cc4a58f3083e3199430c86270c4a07c483d89eb121e266c26385c483e31894313866519c60f841fd8893110a1c9441989451282088c695899d1d5a35ec2558c8903c6067c19e8f231bd5077e33288cd129e3b0c4ce89ed131e1864313862520f63ebc449806f128a238c0fe8c89094620220bfc45305220f1418f415d90ca0e4a055c35f0c3621aa007c01f0292114c3a082b301560e4c027800f098a43bc4398dbf05220e4c0048deb005627ac658907b1746186c1f0815d07a9003e00f814921de02ac1c9804f0566007c0a480a508a60a4443981f1001e0d7c30d898d21c627ac4cd8c5b13da35ec3a28ce31bd63a7c7618a8b0c02236c4a18a5f12b61b943328bcf1cb64d4c0f281fc801f0e4c2cc82910cca0d8c2bd8ce30e82002437d8deb02fe0b740078311005e049c13e89ed13d6077c466427d908241ec30c83e10bba0e1c302914083bf19943a8875318b6266c74f8a8b0e1223942bc847108da3c02007cdeb0ea21d4c2bd8ce30e82263c62d8fab1d3e077c545800b001e23120efcbeb13de2104313808d20f6263c4cd866506c6077c13e84710e41077e332836319c6263c5f58c5b133627bc420907b011a1864313827d0e4234ac26b894b0bb601440ef8e9f1bd509f613e84c083e30a441c98d8713d63eac61c856f0aee0d7c1488d8713d6316c4f68d7b0cca1d140a48ce30e82002437d8deb1d3e2a2c300886112b606740bf86ab0dca3dba0bfc673092e1a9a055c2b3003e05243a080ab077605fc41e40ab81560acc00f81490e8220f48b08c4e81571314159801f0292114c0528e270e8202ac148866f0dda4eba055c6070c3e389c12280ab1bd6179467186650f5221945ae87471aba27ac487894d133614e44a7871309ba07c4328839911090ace00f8149107e0f4a0b7c4ff05663bd2030c60d00c103360938054814b007c0a48741078e0c7c06680a506020ae40b7841f103619cc33a93210e7102961e3831f014a007c0a483d38e820b5c864416f898a0af46f58b2f02dd03361e3831f003e05243a083d506320aec6f580cd06010f1e00f81490af61f840528e3d07aa0aec1dfc23d1bd50dce25885e2860f0c1c2d243478c320dca188c6751c350c0e64282de8567086c89d838482bf0aec262814b07a9041e3a487470c65032e02889a50ecd029600f81490e8202942628319057a37ac0af80cb0726333402740cb898a)) (q (ReplayFast.packedGroup 6 0x34cc5d885b30f32303c3fb87f51de611941278aa504e606842ac8931010a0f5a07aca031e422ad41fc8ee91a764fbc4f689eb13de15642ad8343119a25344cd8ddf1a6616cc2388c0f0fee305c5528223010902be16f827d175901d608f8c4902b602f427a80548007000c0bb892280071c0403a857b00060b7c19885ad06fa02840cc82968143430407180ff00320d5c0aa885080eb000c341802105be0cc46f582bb01ea247c0c482b50ef61e2c3be8769072606641b083b7025e338c3a080af13aa1314015839b00ea493408a89eb19ca277c0b5821d044608844218c791d5a1d6c42e8717115e234446681cb112e02842a540af83320ad43a0845f071e0ee4400882b19ca13144ec86190c36045462080af0436210c00c901f10e5062607a83a70ee203d40018189123e0b7c6308199079e0f840108deb05760b7c198870102ee2144491801901c60d7c30d856703c21c520c4c2df18c206641e780030662117c155801902ee248c1b580e381c6430207ac2df10b20b7c42f82df00064a5412580f514fa0aac38091650d4a0bd207ac33105be000c3de824b252a09b415782ab08ba00640718189067a1f7407a426d85be000c3de824b06e602bc00c90a713fe1e3a057c1971bba038c13680af03110dce0019295067b148c17ac70109a9092e1af81070b5a248a001c74105be092c0018859004200dc19a839316ba008401b833505760b7c362808100fe1c04367892305ea1f5c89f42f58bce15a473589e11bbe020414880db1daa0a6c2d686b306be15544c3400384961d0401082df0662247c0018b5d1bd60aec38086cf074e1dc463083b708fe066441a87e1052b020401c84b50522036c07f84d31c720a6c4db85550a7e1fe42ef886d1361000e14a824b063a008419a891f05be31843ba8ac9076e000c56086ed13fe081c44e805e84971d0416f877b0f161df43b4885f123e0edc37d82df056a020401082f5066a2b2412582b301b5092e16f8199123e020403f802106622aec19e89eb18b620a441583830bca0e3c491824b08be10cc8ae811e867b327c67683e1156a450422f42f5866237ac1c982bb03320bd41b0833d0c620acc148887320f6199467389eb27da179401584d70bbe047c262436187c20fe422f914109890cf630d835f108a33944f5838f0736316c2d684c510520c7c08f85e504950bd630f8c5f10e60d84159835e85af13cc39a42b38cde33c2116c4ed0bb507963ca910c80430f54010842115b1064e0b2819281e30f3c077402180420f5411681e505be03c44b787010d9e096212fc0e3032e097c0be8635031103c635883d50d064adc62785b305b62b42010c3d504b20acc24180f107aa0b5c01c8ad9045a0c7416f80210332079448f879f052e25bc32e92b70dc2281c2bd809b0b1e0b6c1db93b10c0e033c6b189b2856708b40f283d505ae00e418e82df0042066456c891f0f3e0a5c95b896f0dc20aca078c3d505ae008425a82f5099a150c2d480f10b26096217ac22d03ca0f5416b8039063a0b7c010819915b2247c3cf8297256e25bc370848305670acc04d83b7276217cc699864d1fcd0ace12c83d4852f0b7c4ff8701040e017c26a851d16ea0962010c3d5003608b40f282b305ea4adc56c829705be0cc486080ff00420d5c2c78e27048a40cc1f0833c86af35e4480433d92de0f54116831d03ca247c3cf86e1140e0b7c2bd809b0b1e0edc9d88607208e187c88189ed13d627bc7db8343129a266c6ef83019f02160a010c33107aa03fc16f90c1045a079415982f5256e25bc56c8297063a247c180805f20660f84010809b0b1a0edc9d8835712cd008601084a0860312642478d7920a10bd614b82df06621c04103885105ae4304546919a85af006c1ea42b388420f5214bc3d5052b0b7c13ec4c304b316cc491424d81fe26dc02a83d91bca1332116c2df06621c1c72b82b5043206bc11642319cae1c1c15a829501b61f1406e422d87aa006c2d98ad11aee03ea115c707056a02042b08eb101b5079616f885f0d8a0f545598a0705be0cc418e81b315c217ac00d85b3103e16c401c8ad115b205dc787896f05561d544118f3b0cba277c4f081c3038a0b8c6bd8ddf041e3b5429681e30aea15dc0efc4ad194906ce42c82de833b047c02a4079892601e4103410988a62d741c9861b1d11041e38090ef0a8102e6570814b15ed029632080b0812b04041c5406989a6153c85c401f87fe1d6a007c01f029208ac0278393161e003a014c83b1b8d003e0078def003e0294362845300d20a44332822b16ba1d243a387e1063e179c2b4804f07260524671874110da232c46788cd131e257c497899d0212162c05980950c32188430e8307033a00a408380b91bd6301c268849b1db900a62b487970cca22f43ad81b30b9e137c01483be8367170c84d8862812b02cc36285e70ad2338c2e38fc7020202540998437033a0c1c1b981df20a202c416e84c48213114c1488b5d0b3215a433288cf125e179c3cb814919c6120c0d985c71f8e137c26e848d126224e449d80510956041408486c30eb6079451741b38c3206cc183422b8456003c42f8dee8457007c0fd8741045505365bf849705a62dfc85e85210b6e47c40a681d70c2108ae16b814883f7003c6f781fb10ae0e4a0fdc0a5001e37bc034822b1bd6114c0078def0d8a) (ReplayFast.packedGroup 6 0x1b1402e83930bd62d740108deb0576338c00182df066225bc3aa882313be27844ec83431af6377c49680af0b3200e4787829114b60aac79d865d1c0214b40e181c51daa119c107857703c6077a057c6c5072617ac05785af1026197426b8ba5052103fe0b589ea81df0a5405040dd80ba20fc1d340ab8ad2045202ec2df00060174627883d05ae0b7c19880ab1c4e0abc06e825d05d21bdc8b240dd85be000c0558859123e389c26182d712de017401880210662113c0e180dd032e03bc32d865d102644345e9829081df00c416f80ab10b2247c303861f0bca0b5c4b78b5d004237ac15d80ff06be15bc83b88cd01de3a4c1f08973098a366c32140ff96ba00e404d8a5b001e356c7dc40dd8c0e187c71382af189e40cc1b090c101fe060c422858d217e27b4805809b06861b6c00788130d2102ae16f8859123e248c16b82df00ba000c19880ab0c1a017c15780dd00720ba422781cd032a1864183419580ba183402f800305be0cc415782d701ba00e4174844f038625bc01882910cba2d743cf8a5b04be065442089ed0686437a0cac60d00be000c16f844f039a20fc627803101de06540f082eb1966006206ec2df00ba183402f82af107e0b5c627800300622d74198835f0c36159c077935901ba0654174829785d632cc14b42eb903219f4093838a83c3183402f808108160a5c40c8ea281bb1bdc45480dd003207846ee40ab8bc2066405542d785be01746278003066227fc02f8199107a02ae0ab80fe80bb017402d80ab0dee1abc01882d7015600e41af830b05be186c37b8859123e016c5ae8045008203be01080311bd60aec1db88131d1a3572055c2d705be016c0188003066202ac077861a815700c416b82df00060cc4055870110b20bac1af830b0a760652185c567190e0c7a175c05b01df0b6c077845910790ba6524938281df386486040ab80620a4416b82df10b2247c02e805b000600846f582bb06620ba436780ef107a248c338845708b20edc06d80ab01020282174c2df05ae0174001833119d2115c41e42d785be216448f803100062d740108deb0576183c3058521124615a430f832d05220b5c08a81490e02382216bc0310522183c491860b004237ac15d82df076e21641e2891e852f08d493789d50bae1a8a13ecc5500a909b627989d484b308ec3ea87368367421c33b82770e6a13cc27a84ed13aa00648a08726830b0b7462640dd8cee1f3c16b407d80fa1cd203fc0dd00fe08aa08dc09b003503d66af80f50cfa34f207ac73527ea01f6276805e8063008419a803715960964018842100fa3c72018c81f04b2008419a8037006203d400d803902ee409a07ac25900fb0b7c15a801b0e0e395c26180391aee459406d81af00fa021682880c1259d00c616f88650036008419a803715960c74501800305be2c3c01c809b05b625bc6258ac1076e4ecc8f986071b0e03d41b1808480070b7c018833100060ad405140af82360d7a051c70719d209ac10c40538c5215bc385839316ba20a44178ed5187e27643ca87a70f4a198426b8c4113ba18bc27f8722806300c4029800303661e22029c2df00622164057833105be000c01886c5004237ac15d8b5d12de1d041c9882313be27641a180531bd60aec1c986c50bd6208c4ef834313b2338c22e81971b1a028c2cc80390522197479d8e010dba3b540e284670b6a15dc430896a814724b4362835f0b5e15bc26b88cb0cb619744e282910dee33a2029c6c52182014c1af90bf0ade10640c288cb234a1974148405396ba1d0401c829108563c3c70092950f7a120c26685a1214d00c648f80af16ba37ac671800312de1d0401082df066200c40518053076e11fc2168813031209342b4856f0c3e0d7c3638d5d13ce00e44f689eb13de0a441978d7b129a266c6ef8f81048e1ada126c74104960c7c3038c870b1e017c24182af04d6294410c820f13061bdc0f18c1f19460a42125cce30ace15b42b5835f00720a440a186971922266c70086910f3207144b1903483130aec4a788cb118e3ecc4d889eb13060d743fb8d5d17461a44635871b0f323eb403ac1c51291014e16f8021000625bc057891f00622d746f58331175a014c26189230312183403a4189857615a430f8115065a0a4208ac65d0f3e3b0203ac4c3033201d43f090c1049a48842d085dc81470b7c010800312de02bc48f803116ba0cc436d8a5b007204540018a5b0072186c1af891f004237ac15d82df0146253c4098bad09861f8208ac35f0ace15bc18f86070986163c5d68c7f1b66176a051c9eb1aba114c5d685ad09860c7a018cdeb05762d74671874106620e4c3c486d30dee00e433b835f0c36028c0b589eb108233b464f8795098a0f84718803104320abc3c9851f022905ae6a88c9118b6253c4bf882b26be3a7c2b8805105d224e40adc48b0d29028e30d835f0b0a0aec671833110221984331815b18b645744bf882910564d7c74f86870bca0bac4338c7f0bba035408080a282b720444b289eb0c5a3a5c64f90c310aa0c3449f846f0b3d045629184d4815f000c0108335006e02bc2109026815f000c0108335133200dc18e80af076e3c6c6b58021066a00dc5658a03000625bc3a080f506c602148238d5d0616342c30f80391582328c2d9898f124632443038fcb1a6502164f689eb13de0d0c4a6899b1bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x16448cf8299012a05544f68ead190620840318b0102eb1b7c01c8b0280c7467c14c88210166181c2c78491012a0a240318d6715da1b7c06089bb15dd018e55f80630dbe1324560415588c61864303858f09220a244228a5907c2384451d85a1231d032600d86070b2202542ee8da923f902c627a8196812b025441383c30bea02568cf81bf0292025416d913b01620e0c864861f09921dac1488155107a08d409680c913d605d450d862b193905d632e8deb00060f5415d83950db605d2064c84510820f843ca8534816302540df919f08ee114c40983350c3e02c44f689f31d5a35fc4478e3d0c3e114c0078deb08ee338c001876f07aa2a0415d84cf00ae325482d80d10aee308c148887303ce10dc9f640b199b632c41ea84e5052102560df8149233e37ac23b835f0c3602c41c190c90ade0e044f5894d076a0f5416a80c90bca389c41c85cb046a02521dac76b192a196c23d8a0d04ee10021c0c84526ba0f843b782d505a33a8c20040b1837e186c1af8149233e37ac23b8363001e114c40982d113da27ac4a6899b066a15bc77588cd058202c41f883f30702137c26e8832870323f43d787188163467c6f582d113da114c1af83350ade233416082b90c3611dc64a83d51dd627cc44789eb13360d0c0078ce306c615ec05888730e361c6426f886710c223a44988bbd154a1a5417282e3088502c6168835f066a15bc4f5894d0c36371433c867b01920e0499085e51b3602c2168c61b108a21041f0876f10e6371433c867b1bfe053c1c0932101ed06fe00d81bf13da320c8cf829910421b6c064812d02e906fe19a861f00360b6c89d8c5310820f843ca81bf05a203220dfc2db22760ed416a8dc5070a06fc1db8cf30d010ede3c38c22876b261484e8bfc866b181c064cc870b2244ec0648334827f04fc17743838c0e43243b5883d069644ea049c61f08ee13141f48deb072229641ea838313da27ac4f984cf1afe1274447809305be3bfc33540719eda01c440d43959796070c137438388ee03cc1ea883711ed0d2e2768055006300c409287be83a311dc6f78deb06be131440982bd03a1098e1a58262870305cc6e2437d990e2a2489e43758b1e2e5424f86a122790dce1c888a08677183c144833b0b210d86601854706c1033e0678de506c31f4c39d4357859e01946c68a0c867b015477785dc866b0cd441e433b89da0b2219cc42b1c2631c453e919913710cd664790c880ef13a403b431d87a22aba186c7c9173e2d9a185c61f1bc10b7e04b80ba85af188442e42ab8672274c4478a8114a90a5658083650d1d09c6161847716ba114c14883e30f2e2fba134c78d02a9097e7028ce30292114c00782910f2e26ca0aac05f1c4e16440aa883c848b18f453e842b25b2286495484008457091430f822a848b0a4438589cd05b60c7c0078ce3108227ac4a6899b27be086c115886d0ad2179c15c853d0b96131408083bb071508ae11580271bd508ae3058b5d05221c2c00786c51bde08ac4f5899b14d2135c02a81010bb618644e693df13da35ec756834305b60c7c33284ff086a0914262853b0f0a052405a86911946279c0e181e305360d6c1074245921e338c10e82231d560cec44a85071c6908ae3628b5d1bde182c385829121c63574972835f0c320f842ed851909d214ec41e84c508aa3ba450283d4842f361c6f742158e162d746f7847f06b225c44f684c5119a0aec4cf83d483c321646f741d585b6313a093cc530c0e43340938c4f108a186428a85da824f049c422419789221f920b5c05517fe0e22093cc530c32188c303883d0bba176c1da84d725ca43bc5ce91dd13d24fbc59340ff89e6176a03fc65b08f61cda02ec5f116d100c608f81df1abe049a010c79516ba11fc3cf81b30521000e19882df0042000c0188ce31bd60aec02e82b502d60d7c0ae86c5123e186c0cb87e1054a01fc3838e5701b645944b78ce905d20a440f7886504d20e4c0a084c503aa0edc00780ff21c5065e018816b0c360574362891f00ba00846f582bb00060b7c408865b00fe08c472b829114923b0c39b845282bb0b7c02e803102ba0b7c02e82b50062000c0f084c5032e01fc38382311cae036c148880f149207bc332856308a645040ea419780620b7c001805d032e01fc148419780ba05ac0cb82a50fc1065e35880311bd6008415d816b06be15bc46689ed13be078416f805d10be247c15a8ce3066225bc38380db043233a413881c3048a0a2c74f935f011a065a0f0c03102d60d7c16f80211bd6017442f891f0c5205020efc4f50cfa1cd20e6c3ff0f6a07a45f941978d5a1a1c31b88ed10ba08a474b89ed13d6233444f819583ce06b20b5c2df00ba0ad40188deb00060084198807f0e0e08c472b80e301b645944078a4903de2fc442f88650456158c48f83930142446c057800f10e6317c06e84c50712049c6bb8e59124618644cb40dd805642ca057c73b198613146cb84f5005641444f5801d0b49028638389ff054a017c0cc80a080bb00840188deb0576338c00182df06622d7402e839301ba37bc36280af124615a42f8816b0b3200e414886dd02921c04071819523263b54262800f0ce2363439b84f10e690656148865b0cca114c6c687370e6a13c45248215042e0aac4b640e3832e038a0b5c2df006203746f78e61015f05dc01880dd1bde) (q (ReplayFast.packedGroup 6 0xe442ba869e802301a48cf8063006e1b142bd8299084200445808aed167e0af41c880c9002602d45a18821114227244e789c713a6324c61c8ddf17d62ecc4478d230066025c32d80b30036206c04880e51ccd025e77f8391143e44848858577019e227c04b885504ae01ca067c56f1646067c7b986be812f21849dd403396022bb46498d23057a287c0198ad70112416c04b85808193467c031801108422cfc14c8b410036032442b80b5168620844e78beb1ee63682064c0630af6467c362803700d20a6400884211c0a2c045768b3f143e00cc073808987220af4649890f1872253c69182f118660db42bb810b034221f445a9378802310848cf829900d2018c01b86c50af600440448ae516060af436f8821003627244e788571922324c4a6899b17d644c406780c881e70af444f89f511d23efc34340c9960e2fac6ef8b030cba1b7c5078b0506ca0a541808bc281130044210919f053201a40318089002602d441089c91922334407980c90cba28a2079d19f00c601a414c84210022022400980b51042273c5f58aef0036033e7b68095045e12c43ea8df2811300dc70280cf1392324c4378089019300dc1c882bd0d8a15ec649894f002e348c17885770aea071444f887d116a046406788f301660e444e889d31122223c77f8d47088a0f9442a85590c3a3d0432c40898d8a15ec5788aef0dbe20844e489cf192225344cd8ddf17d631ac42b8af301121d0c67e8bc281131b7c5788af30b2e1d0c5498b6c802310848cf829900d2018c0088b030dbe208400d89cf17d60224a048094811310840088b03233e0a64031803700d23c8436f8821139232446499131139e2fac6ef8ae50d8a266c4a689d3159e15ec58284fd21ce215c04440ad8aee21d45214089960a2c0c32e86df141e2c1c1b28b6d05290046034919f1e42108414c8063006e1b142bd801b00221c2c0099409016a20844e489cf13a63244649890f17d6223c66880170112253c2bb8575019202b2044c65d0cc22bbc56c930307222a0404440ad95de025636282db0856025427b84010ef2091496c85a5218a006204ac42b0d8a0b6c27b867f103606f4056873f0946084a008c069233e3c84210829900c600dc70280f3019e2724649886f1926005c36285750aee15ec4e9888f01ee0e4469182f1038a227c008887d11d223cc49c88b5023234946a3809515b504660c8937881ef271c5d989cf17d6377c64980171336253464886c50aea15ec5788acd15de0fac36f80f71a661d0c3cb87ab1cb616ea07bc85715e503ce702894f01cf2724067c82110ae02d2064c3911a4611f4450405b97ae19dc3e686c5037a42bc886873f00b6151c27b40959702273c6ef89c913361b8c0dc81c5038e15ec7f4874309062a941bc85930e3e02cc1b98224811330cc087869e80d3018c03482db0856025489d8c711ed6100402c8779011103060478bed07d5029e4258d8d0b4612c4393409585b644ec21588570d8a09a427d83710671024e0e28b6c80d3018c42b919f006e15ec00d847702920d7c0498095052202d40738a8906fa20e4713860f025a08d454e80cf07aa01a4481898f014e14d41c287950c76358c65340a788ee0f8463884231a5a32cc0a780d10cfa030407b4069a33e00dc1be88391c4e08d454e83d50576183c42b8a89019e0a4432e8bcb038629b405385350c863634034820d02f9029e6388423196650541b080a6812b467c031801b08ee0d7c049861b006e3adc04a80c90d8a114c409800f0ade215c0a48ce3118e205c466888b111e25cc37b80f309061264248869504d20b740e381c5103619ec0b9802f0b22179466285c7020210dc7fa83e1150103ce2c7860f2015024e42b80370d8a15ec198815d01260d3c16a841f10361ac40dd82d101cf0524148865d016a1b142b78b5d19c6003c229825f0f2e12a425380e71f56231c4668fb3131e26c4445835d1f0225cc402810319fa16ea073c45316ba0a443cb800f0cba338c15c82bb057e0b041ea886110f2107c49888dd01ce263c4d8880506f207aa073cc91133629440b7848a81930ae415d881b07aa19ec33c841f263a4bcc7244095812a3d1c5eb40a7841a134a04ac7cd0cee3482049c6c506620574286834e80c702540318b49233e039c48b8acb15f22c341c887291392324c17880b31bde348c0e2801721921f9c51b85f50b22181c01c841680c702548cf857b00c603242cc80a71c7a000c04940a78192467c0318deb08ee0254262839107d2181c144859101660b2427980a70c3221144f68ead01e628ec19540a78c0e163c248859105120b6c2ee810123fa029c3ee81191dce19fc11981e48193467c0318deb08ee0254262839107d20af40a48ce30af6186c1af8f7d13da27ac756890f0c8e040406481d120ee1274087865d0cc20a4434f83d505b22f5a064d19f1bd611dc26283910c0e0a2402a85dd0b2213cc1048243016605ec5c580f280c702548cf82990036018c30f80c9160205544f68c8302ea2082064d19f012a006c031861f01920a642bd819713da27ac4f98ead1906243c447886f104206fc15e83e90722348c619936905e20db40d0810f04e63ef445788e510c23b4c7e241bf95da1b7c01c8aee832f025400d80630c3e055671e8a5881930a6455f852f13da320c41086df14cd018e064801b0c0e) (ReplayFast.packedGroup 6 0x4b205fc76b1dba4d14306805f05620c740ec922305fe09bc05f8819149213d451c821082eb035c6f790c900ae0224262814900d20a4432e831907aa1dbc008831f08ee338c3f38175108a3a4c4f689f31afe223c3368ec507d6079c068889706aa23c407e818b015905d606b8011063e1f846f790c900ae0224262814900d20a4432e831907aa1dbc23b8ce30ed6186432786250c4e04b40b98edd268a24a4306844900be0a6c911830682e735fc46689690cd90576305876b025a4d1206bc0d702ab004452040f58ed600c407a814f8c160d2a07acc8d05aa44ec1c3838b083a08d400c805f09e618340ce40eb825a1774073c60d00bd035e02b90c900221f8490384c9264e035c065c5b30195035e0088f5b240e0fbc2d990c900ae022414c876b006200443f084c90b32481c3f38a1316262b4458a844d157227244e389d3057632446498c411766223c1f583152262035c42387950f66077c13b82dd005e184444080f50aa2118c1c7828e81af274c44786190c4a188c31380d70e2213fc45d913b01b20adc62484f5005d035e3128627029d032e57d8ad1089a0fbc19b89c9138e31045d98ae7264a33b4043d025010d02263b58031078228f465c860d0c164cea034d0c900ae1dac3dd8677201a077c39b84ed05a63b749a2860d00d208cc12e80bf0609015e864801102aa015c0fd845302fe1f84148866502e600443f08e3d00ae114c8648155002205fc1488665063e1f8423b83d501120c0c4f689eb1d5a035c6f582bb01ce0e4406584c481af08f40aa408980ae0f546f7847702aa432407b8cdf19b621cc1af861901d5015e0088a4101ae43240aa877b00221f849038a850b66284c57d8b1523ea2b44089805706060fbc4f58089047a2ae202bd2070fc22a1470f8a1315f606d458a91f515a2044c30f830307de27b44f589f31d5a35fc4cd888f047a23e402b82bb192a2a0482d81e70aee2ba421b88e9265d044e57d90db15a1035e00892071c3e43240aa87e1150a1f9c08985b315f608f406b41138b6643240aa877b00221f8454281b502262c52075c77b0dce2fec15989b502b9032e3bd80cb0df60c4423180eb02ea20f4147860d0c1620641a44175871e20e434e833d1d9d057633785db0c1a182c1a44155a19200440aa81fb08a6204c0ae87e102e738f4008831f0bce15a46f7861f08ee338c86487e70ede0f544228e93192a27ac4f884c51bd625344cd9063050e22441e085ef1f8e171c08084df09ba32e443c821b12a61ec438d415d82aa37bc22981491026432400881fb063e11dc671816f052221cc2d68a410ede0f5407b815d13da27ac4f9856b0ada15f41a18d7f1336223c34a93df0342092444b8867148e22dc47486ef1a5a3cd406c8eff1fe105760ae8deb1bde0f549ee80f682bb37bc86480f713da23340ae831882df004419641558022055490341638526118a0aec2cf07820d5491c904905fe031c305938c82ab004499380110b660cb45898b15036a1b7c0b18a4115a1053e037813711ea02b2096c60b045903de3b7884281cf324c9de894e81af2b9c55c81b507d21f2c992405b8e02016a06ac65d0eb623ac46884871959033e25c8ea081931b6c70380b4815b11241288444812f21743ad8637087e12247004095835207aa03ec65f176101c619b8e1c80d32eb403e40638ee2166a02dc1c31e250046587801080670afc28b401180c6215c01980110292016c148865d233e018c01b847700d213141c882bd0d8a338c05a8b5d00520d7c30d856f129e233c46688c7131e26c4497891111163da404a8d7300e20f9414187a3221e191c2538ef313e901c632e856f129e263c0384095821a48ca038c88300e21d5c21f86370eb61f6c2548ca680e31974467892f129e26c44c78fb30a5a1ff40d18a4f0a02171a019c01100b60a448cf8063006e11dc03484c502921b142bd800307aa215c05a8b5d00e2025c1af94090066263c04a4033898a0f8c32e8391057a338c649890f129e00cc323409785220f5426282bd01820f8c32e839119c615bc4268cb5129e1bd42ab892511ee079c4c780d701aa2a041788ca7017622c43ed407188a6003c23b83e302920a4432e8391057a338c05a8b5d04e203043cb81e700e2249c4c789b11dfe110c540852d1de6293a038c90f133630e44a787ab0159016e8cf80630d8a016c064815c80b7018c0348011029211dc8cf80971206249c06788130cc6198403884c5006e0e440098b5d01ce1ac467183d5281238741e6805b005d033e031885700222d7413180ce80e307e403840e787ca3eea067c011233e018c01b847700d2131404b89271dfe240c1c882bd0d8a0f541f18d2508862a040c5829d019e1f3433b80e711ee2434323836d0202086c39b910d106a45ca073c6b1057a05242bd82f105de071401c83d506be15bc65a82df03da238445a40cf853e13141c8803908a613141af861b0ade1954438409780c6025c064c85704c501c60ff87cd0cee185c0388aac80d701ac3ce86b8812f467c03180370022052403484c5057a11dc1c88c9305de07140e3890f0d8a338c1ea83e30c8e0db410d885716ba025c32d88130cc23ff434487cd13ea1cfc2f4855b09ae144204bc90f233e018c01b801108ee01a426283910d8a0af41ea83e30c8e324c0a48ce30af6253c019c10b021e))) (q (ReplayFast.packedGroup 6 0x7401b801101a61f849938f5b0d960e4406480690b66242402d803481931f84064866f09721bac7b086d50fae352c5088d9e81a7019400e80110fc205bc06480cb8ee219c412c8a7d13f103267ad93270fc216cc58a8909148a47d423a870109461f649df40c7a4b61c6a060c879116e217406c8a16817f078c6ec406980ca00743e68f6080cb0074006801100ca215c034409790ee249c3278d2480d30c7c2d687e1029211dc5ae8039016a02fc71e82910cba1b142b4803707aa000c15d806918ce3be2034c069057603044d8898f12fa240c36285e719c6031c44180970c3a1e8432c8ca70ff610f42518d990629031e15d898f12fa249c48185e70ad218840c783ed1a4e196418a87ef0fe6059c0698ca70d2e292c2358983125a172204bc5e70ad2025c441885d0eb621544c583430c6e10fc45c888d091222ac2c584d9016e3e6c11c40bf8fc238f414880370cba0c7c362856907aa0aec4a740bd85220f5415d886c80d335cc623806880e3079c11481ac80cb0044520800d003a004405e8f5b0b6600dc15d93270fc2004c14c86c514262c4c4d58b19137e27244e389d11922324c4a68bb3112229340638a7f162a0fac03285770aea03540648071009a06440008ae910f2215404480ca80e326fc4e48c9314261f8405f80710d3d03562dc85bf0b7a142c00086c080cb4c9c00989ab137e271c5d98299006e0aec3f080c700ca2722065c5590cb103264df89d3111e274444889c717661b14310818f07da349c32c8d2d0fde03446178474817f26fc4e38bb305760fac4e48c931632324452689cf17d6377c5098599017e13fc3ab8ef31aae14b489587db03862154241848514ae24fc25586bf03c6070401784b10ca6424205fc88313a222444e78ddf0c6e02243ed8659017e1fea063c677097206aa05fc43d08820aaa038c3910d9501a60e383a10d39019653f894e801b08f4008801d001a31dc3f0400d80e2052400e86c500220c7c2b4847719c60b841ea80690e16004c5ae87e10b32179c0b78291016a197403284c506320f8c46588cf118e23344c1897b124a24bc5f58911011e02fc3ab8759018e396c65383b3001a129423580d50c42171a063c7a10fda1fac09b8659088e099404440bf8cba15a44668911118e2fac46589af13063ecc348852d09120da47e282490342074a032c011003a0194034c071003a1b14008831f0ad2003c229881302de01a42628319109a233c46389af125e0d742f38857052205246718b5d016a1e5c60787f50c9a14f2034c011003a1b141e082cf0fc201a405f835524720bfc7c280c7039e06c409592c2817f4e2c5f240898c3a0b5a038c01d00e231dc0444071847a004400e80bf264e3d6c19b80130fc201c405a89bf138e274c5d9888f01921b2c1f18d4501a20d547c280fd0c7a062c183937f22921112064c01d002202fc032c7e107820b3c0328d8d0eee441418380190cfe312460884e706ae1f7491c4071803a02fc00980111eb64c9c3f087cd120a033c06486cb03c626fc5da8070817f08f405ec08900223d6c01c93271c3e007436280690b6602d44df89c9192233444e78beb1bbe266c4a68b13162a082c58c912b1f02291472d810316d9022600887e080d3215c00e4057975e157200ec15500ae007433890c90ed600443f086f918b21a9c2498311069202f4213815102a63d7a00ec01d2192015c3b58011011201a406584771bde0c7c0a483d50c3e179c6a985691d2602fc4f540cb8196481a06bcf5b066e4c9a065c3630fc213240654089811211dc6f7831f02920f546f590db0c3e179c2b489eb192a02fe4a6865b08f63d942e34089a40e187c3f08f5b264e13240448cda80d3007402b801100d211dc6f7831f07aa131430f85e70ad2436c1e082cf13d625342e58101182631241478c7b0862060c3f085a909623a2a034c0110d9600449038057003a00444828069011327b403fcc830ba501a62d98112807b00f4104401da192015c034801d199603d4338876b0122077c27a8e1510063c4a00ec05700d219c4864876b017e01fc0448deb000611dc6f783d5098a0e4437d83111e261a9c62c81c303b6124c1a48887023a23dc0758c410039022600893270022432402b876b00d202fc03f80890df63c4c18881db0ce21a9c2498c590692047407586190ffe481c3f38a750f9623e2044c0110d9501fe37c864a80d3015c864801101ae11dc6f7831f029201a407a84c507d201fc6f582bd01122eac14888450cba0f9a044c06900220d1a03fd0c900ae01a4008807f02ba058c3f0407fa192015c034876b1dba4d1430693a300bd01a606b814900220c7c6f784772192015c3b5870b0ede0f540348deb00060aec04480bf098a0e4442284cb13da27ac4f9821b1d5a243c447807f0d3a3be482d8e3520c6343205fd0c900ae1dac0a7805721921dac018913b189202fc0738c7b04760bac90640e7a2760e2411a80e71079022606b83d500d237ac15d80030ede0524008831f1bde11dc671805721921f9c30c861b0c4a189c09680890522197405f84c5072205cc488892913da0db42218da304fe091c13c8c2c817f1dac018913b01d60adc11a84f51f99022686484c900ad01a606b83d50ede37bc86480570ed601a404484c502ea0cc405f860b09da20f41c7812d108a09f44f5412d8c32) (q (ReplayFast.packedGroup 6 0x20c202cc2bd02bd011e15a835b0145010601b93eb057a052c5764031823e378c018403b9196260c47b85890d2900760028b01168e0c3c5cf400d8c4a1ebc6f040078aea15dc43c8875086e02243604005801a219401d87e102ee001c00681e1000e0014229800f00c615ec0a48047052202d401d835f003a18a4229800f16ba0a443cf883f0292197405a8ce3042e364419789b30d8e050c4f389eb13de069c13d8247094e25344cd8ddf0b7500762bd800706be2d7430d83590d8e050c4f58c1700b10016031800716ba011c148879f000a02d40a48ce30076003421a861b003a21044f689ef068635ec6ef8df703c601043a08bad1f0204bc024c65d009232043474041812e016c0488607001a389441e401d8076001c0318149008e2d7414880050cba0d7c2b78c19138627ac0f1894f001a0d1415c801d1bd60f2c9d18e2d0191007600682bd12ea1312002c007000a00746f74005800e2d7402382910082114c3cb800f07aa02d40a4803b06be338c00684350c360d646c881cd13ce0cbc4f681e7048e35ec1508ee511de23cc52f80051d850106003800d03c200ec0038149008e0f54148835f16ba0034030861b004e130c6f582bb00d6181c04b833b008101ae2b78114808f001c00681e1000e0524023800f08a6204c03086f700760d7c5ae800d06b227b41a1835b05b6130c805805f09060abc7268694808f1bdc0068063004e0b6c261804520162eb402f8491055e4d64023811680c700ec3f04061800e00ec1af85ad063d00ee0068865007501664cd879880770034013800d10b2003417d8059000e37bc01d847f08a6003c6f58b5d001a0f5415d806100721c041ad822b13fe017c0cc825302ae03ba030c17700b3003417d800716ba05246f7803b08fe114c02c831f1026003c6f583d5057600e414880b500c2092c0c44059801a0bec2bd8007029200ec4098def08a611fc00785991bd62d7400683d5007202d40c482db189e018c3038269107a01641ad824c80c7003c22982910286338c12f861f0aee15d42558d91127a079c43c403b801a0bec003803b063e37ac006800307aa00e403187710ce21c0435383110926414403c4063800e2d746f782910f3e0aec6718149016a197403080bd098a0fe4771845b13da27bc0f383431d5a23346ef8d731df622541a040618c3e02aa01dc09b0019001e0068859000d007642c800c800f001c903800d0076001c90381770182001c5b08b490dc62b2c57180030e6227244e78ddf003a0bb49038b4916b632443a1807d038a120c3718c6b0cbe266c4a68c93057628dc413857b0bea164c2c783c30166181c57c803905e23b4c1cc8b5300d601cc2dd401d800e0072020cc4f008100760659206800f039c00e8063000e00343f080e51b8e2aa4231401d81d6000c0318007003a00344ff806101e203d44f68c8310421f842d98039121103d697586190bba176c4db8de504a6081c17a40f1801a018c1fa40eb803a001c338800d13fe1c040784063800e181c00e80630512181c1ba400781d6003407a87e1064e001c5c48307096a184a07ac0f501d6000c21088fb0efe0c2a07ac01d0ce21dc400689ff0e020c4435381310926414400d40f180c203c47af40eb961e007206ac1c3197d0076006807b0039032671380408183003403dc2fb0035016e303849109ea0b242ca401d801a009c00e932b003a016c0018add001a0754060405b80f60076006802700b62b5c00e8aed07f2000c6458421167d016e0068027003a000c5c089c718820324975861f040216cc02d40c981963d6c00e800317023c8406580d5170227244e38bb31882243c8118df5207a217442a88bf11be032436540d5938e310462985b3087100760068027003a035456e800d0776000c99580c1958a2d545a1800d06b60304303883d01d6148c3c682af04d6086410786f703c623ec1b340eb8c0e163a060cb4301d6187c15d865f145620846f089c9138e1ebc769894f18822ecc2b785771d2e03040e28bca80f7003400d809b26550076006802701aa01ec0018f07001a03d41fa800d06b62d041dd8607107a321c2c7878d09220abc13582dd0432083c00e86db0dee078c11b89ec81eb0c2c075c01b007202d203dc00d004e03540018b81138e310400680eb07ea00341dd8607024e20f41f0842d02d6163c03d849105ba4b4a075cb81138e3104210873281cf009c00640d5801a16cc10281230195034e23180c68197046c00640978c0e025a064cee30dfe3b1416183f906ed016e02d8b18818f03fc2ee8125003102f604b800d077618343058bad00be08d41579359052d025e00683bb107a01040ce84f509e61cac16e89d5205500ee16d803b010501a62b9887880b72c4c621805a80cb2b745628b4d05763a1202dcb170872411a00ecd5d208e18641f085db25a640c2008c3250b21003600e885700222904032801d001a00dc362801100b611dc5ae87e100d2131404b87710ce21c0478986a71c2a383c24d842b09ed025e1ea83e307221b1418f85e7057615a4671845302fe0a4405e8665012d01a6008801d0fc211dc006800300ca00dc362836302de032c14883d505760c7c2b48ce3001e114c05e86650f2e240c46588c7018e0fac47b835d1df229a403483a104921a72034c4db14e618cc1f688e51fe20c4a02dc00d00ca) (ReplayFast.packedGroup 6 0x3be0188c4d01b318143b6834a815f17ac44440ad868a009450280ad0031015e04c80150dbe197441089c91922316c075842119a2274444889c7176631044e78beb129a10d43f3803b0af62b2c81d8e772412036440a84b70b3202bc7d285ff156a1cbc553882d071e04d409d8057006245e4559903d10ba1c4446989331e4e072482040e389ea186415b40578bfe187c2ba85cd0cb2015c27140d99596005436f8421104227246488cd1138e316c32e8099086a253c15c84b7015e3e942ff8ab5154e20b41c78a2100620e1c14789d508c6035627982b6815f2b2c36f865d104227246488c5b01d6271c62089cf17d633ec31390251bc22ad41bf800520761b7c67d83af1d2e270455985e50222021606980311919005604c842100762d4c00d8015139220841ad86db056a43846bb80e3098645940d78084802b02bc01d857b08422b0400d8a2318b6324c9af8e9f12fe1a1c45980150db60ad417d916526f2035456c401580562bbc2cc84350fce20844e38c411766036400a906d15b1036662d897f14464d7c74f8637135220844e38c411922204406c83dd0e96297417c882481b3316c4bf8a2326be3a7c384894d005618dc4d48633117a03bc79388dd03da20844e38bb31882247445b881507ee289c2018317013a0362077c821138e310430f830b1b9215dc2f58a710f6e14dc6dd8120815f00ec2108ac1003602bc06dc6db018b0ad417d835b1cae35dc06d81ef01f502be51187e7104227244e38c5b005631045d9935f1d3e25fc57786370c661a1c4d480af018a253c32d8e050cbe26f401883dd01be186431282b7197a13b400a930f15b1037e6f0935d0f2a00bc27a873f056e08ec23140c594460aec0198ad908c20d142048a04815f310430f8dc90bd60f744834099800a10d43f38421007615ec5648b5116ce1b7c32e88211392273c4e38c911926266c5f58c41176639dc3c8801b0b3203bc40a9131018a0d8c05780df15c240f4388872500de3c9c4a588ed044a03c4385803101ee44ac2338579013202744509381071e0f846248389005e08ec27a8463056d03de36f8821138e310432e89cf17d639dc3c88bb3102a40f439289a50e22246445a89c91922324c8988765009a0ec49bc82f081e300145b38b59247a10a42368d2a81bf0d142048d9d18de36242318a52815f001436f88211392273c5f589c718821e4432e8e771b0e037c74b80ae818b00145a886df104227246488c9301de205489889cf17d6271c62087910cba39dc5d9890f15ee4094388806f118623b40788ae1251a1bfc762907b18a6079c06240f1800a2d4436f8821138e310432e89cf17d639dc3c890250e222724077859913361f9c2bd830901e21c2c06f8f2701eb3dcc5dd40df8aea037a078c00516a239dc42a88df0e4a252c5ac923d1b0e07f45e740ef800a2d4436f88211392324432e8eab129e2bdc15d8ae1068a10245028d9d12ea31bc0f180ed236e00643ca923d015b194c2418a151719019603287551cb902a636f8821138e31044e78beb0f22272481d865d1922316c07589d3111e03bc0b283f31c9e02a405640ef8dbe197473b879119f601bc1d488f5027a2702075c7611056095434840e78dbe20844e38c41139e2fac4e480e7073e3f62073cc5b073a1b7c32e8e77207629ac442908081bf00146498c910cba1b7c519872510aa2694019894f2262227c0e293651839033e44f88f281970aec09f8cbe8193001420d40bf984602fc06740b9800a27244e3894f26e60aec05c40c1800a2a8a05ec6f113b62e7425c8c2301be0d34231400d800a2d1c41089c918b620ac1d589c71882266c34d85ff0bfa287c006837b0a92140c9e5406b8e8201ac18740afa0da2b82055c1c50d0a028e1728a5f129d018e00284c908f22e7461180df064a16442c987c70c2614842b085b72002203a008c9db0022308a01dc0050076018c0a48deb16ba0cb436980b50146000c0028393063e1b142f88149052219743aa882913be0d0c63a82e300521f8a051cb5d000a0e4c18f86c50be20a4432e87551bd62e44414848713be27844f283431af6377c63a81c5064218e405580a308ee1cf45499045058214b45258833031a04140a240ab800a0e4c1ea82bb00b9028e1a28d9d0fc229f46e3409b9026016446540978756071c7f14063800a00ec03185b315722c4c58e8b191ba237a43628afb0bd634743f0807385f6000a031c06300063b5c3f04063800a16cc58e8b13157200ec58c8de915f62e044e4802b040a1b2a023c005074d00ee0028073072637ac18f8047012e00140398393063e37ac01d804788ee010c0078813008e1b1402c805c808f00140398477072637ac18f85f91a322764620804308a637bc196829110e6438c10f80f68077217c00280731bd60c7c3f08063072617e40a48def00720a4432e807d07aa1c1c15a8231008e395c1ad80db22ca0ba40f78bf10386446c057800f154e00ec4ef857f1d5a0bca03cc34500f101ce0398299012f000c03ec59d0fc101e640684ae80e700142d98ab916262c743f08073163e1b1400980390bd60c3c58a86df0d3501ce00287e1163a284c1968b150dbe20844e489cf138e316c0158beb18822ecc4bf8e9f0d9602345358e651d2a2b448368afa80d71eec0d94063857a0aec2628061a0da0f5202dc2f11956)))) (q (q (ReplayFast.packedGroup 6 0x19240428ad68017002c00d400d81b200c48a086a3070e08d416e805f09ea182402a400b884200ec06d8005086a00045a38b490fce108459f8abf143e20844e489c713a2316c62088911d3e0234005830b0c3e17ac7358b4b1b0e1ed43b1850903261962005c00500022d245a38421167e20844e38c41011a2afc4e4802b15da2ecc01d8599143e003406c8031002a45046248ad727d6002c133903d0cb6199c334885d10f200bc07180de801b00145a38b4905962d041878de10c4e003200ac0d900624c3a005c00500022d1c41089c918b6108459f8abf007615ec56b93eb00160eac41582570069002e0028b47104227244a789c7188202341338bb3207a1c44793885d11a622c462d8e9f1926072c9bc8cbe80030014210803b0af6002c362803700022d4451185eb1a3a2d340098e05154e0c3c4ef89e51d5a223c00d8f0f054e2b6415d8ed50aee15d442f8b03074a005c7c686cd0d3e04e40e285528003001400c841b00320054210800b006e00ec00d80050af61b14025870b0dbe20844e48c9116be35cc668890f19261974024804d005a2bdc15e894f18720004079404b800a1b7c41089c919222d7c6b98cd1139e377c4cd894d0cba484c3228b591f02024c6ab402d800a1b142f6804d0dbe20844e48c911ae6274444889cf17d62534649865d0e1600b457082bb011e032c4a78c39038a15dc44f8879128e022402588a1026a04ec3608ee10cb1012e2f6804d027204cc32c8f750d81012600284350dbe20844e48c9116be35cc66889cf17d6377c32e86c50af60124385804b057a253c2bb805b0ab61d5c7c0805680b71b7c41089c9057a30e432e894f192235cc487868701e624d40e28782809300145af86df19a22fac6ef865d242634447c080490d79012e0028af7086a32446b9865d0dbe1b14385802d15c20aec047894f0aee012c2ad875700af295c61487fc80970aec32e86870d5a227c47681c500e100b636f802d08aa18ac63740158dbe108400c882113923244668800b0d8a005438580370d8a1b7c41089c918b63a7432e8c9101d600ac4e38bb3139e2fac2f580f110464b3441686870d5a16c41c788ed165200b40328add102a227c0e281e71cb60c4c0d68285045100b616a81810f2a36346948df6804b163c2c985e50166016a00cc0050016004c3f3865d0dbe00dc3628421104227244e789d31922324c5f5888f19a200545ac80b918d6205400c8b0b004a0e8c0c88a2d05de112c0e280cf0545009600286c50dbe208432e8013017215bc40a89c919222d6463589d3111e273c5f5899b129a324c4e387e7004a2bdc0a58ae106661d34343889f038a079c72d870f1149009636f83911a4628b40e28007113e1eac3a686868033217c005401598b60902005c005074e0014210801500162d445608b531606006c1d2801913d638f456c922b212a336a00cc00516a20e9462d802b1a322e7c57785e50bd61924187808515b1002e0028015084200ec2bd86df104227246488c5b19a2002c5b38acb161a00ac74f80f11a320c3457c85e50bd600c402a85dd09ea13cc16e802508c6006412181870dfa0292012c00513922d9c0158af9074a323411d8ae3071a0f8452a400b800a1b7c41089c71882273c5f589c918b6324432e800b15922adc0758e951da233ea005c0050fce0094585802d0016006a016c6df1042271c62089cf17d61e4432e8e771d2a1d6c47789d3111e012c1d181911a8d002e36f8821138e31044e78beb0f22197473b8e9510ba22c44e48c93192215ec005913105ee0b0405d400b8dbe20844e38c41139e2fac3c8865d1cee3a5442e88b11392324c2bd802d001602ec844402d8b321b7c41089c71882273c5f587910cba39dc42e8855176627444e4802d102a015c1f78843044e4e0202bc00501ea2b82016c0050c6e32444a782bb058200cc5708a57005a2e2428284a308e5009600d80250dbe20844e48c5b1d3d009600286df1042272462d865d192203ac81d805112961a1c4e38bb31882273c5f58cfb1cca00ac73b894d0c4e3a546f0884519622c145728acf0f2a0f840b4935d05aa015c0778031004a0e1c7fa83df01a5015e002802b15ca2b3c16a894f015e00cc01884610c820aa200ac4210076026400a8057012a17d436f8821139200ac57c8c9119a2271c5d980f700da0274571840905aa02b46848b5b03c61eb48db409d9d3207a4434406d8cba1b7c41089c9129e324462d80eb1d3e03c435689ad12421a1c49a802b0af601b481f8a6080db197436f88211392253c2cc8af9138e2ecc4e78beb19221f9c38580ad15c601b41f089d506264e0429481e7013a1ee4741886680db1b7c21a806d080a0c4c9c081e7013a227c433803101b211840c2406d8e1624fc32e87e700da1ee499986ba815b10248a780ed0f7e02b207bc2bb20da2b8a078c75f0bfa1a6a04ac6df1042272432e8c9118b603ac2108cd1138e31044e78beb129a00ec2bd903b1cee482474f8cfb0d0e014438486271d2e237c49f894b108a32c40b4801b0b3202540778f2703d64ccc65b40ef8aea17ac27185cc812b00ec36f8821084227246488cd10cba316c075802b2076271c62089cf17d639dc9048e9f19f6189c74b8845003616641f08687127e237c21a894f057200cc23080af012a32dc25183bd22560c3c0778e111e41) (q (ReplayFast.packedGroup 6 0xe6c0a08ce507aa0f8416c8d94801b002c000801106be186c6f78deb02920184671803b0af60034358802f098a010400a8453102600644f689eb06863ab462d899b00e225fc9af8e9f071e01443848633127222d40558695002e00ec2bd840905aa0e1410d8aa50e3d0066000803b00c237bc008861b06be37ac005800d0d6200bc2628041002a204c229814919c615ec53888410f5e00644ef8ead00f20f5415d862f119a029442a85710ae622bc43381c521120bbc1d69378803337bc30d8841007601841af86b1005e13146f58041002a114c42283e10292338c3978e6b0a92179431780e107a900361af861b1bde05240308ce30af60a4432e800d001e114c43990e31f9227b44f585fd0bfe0d0c62d899b00e225fc604863300a202ac49c93a8801b0064262865d0db60d7c30d8def00c2338c2bd802d0ec21d7c345800d13da27ac7568c5b1d3e1c2445a81f5002f0f5415d894f26f20bca006c435108a0f8400e800d1d3e0eb42ff856f13b2005c65740198db637bc030809903ea0f52005c047000200441af861b1bde37ac0a4806119c600ec00586b1005e1314020801508a6204c00c89df13b20d0c620882514e221040e287af00f20f5415d862f119621742b88068803305246f5806100760d7c3588041002a114c5c7881319c601c49af8e9f0c6600644f689eb068620940e280a2803301840a4935f1bd600ec1af86b1008200542298b8f19c63a7c319801f003100563f3870b002a2764620884507c200342f5856f012901060308741001e01ac33b87bb0bd615bc9fa86150e6a135c2e3894d125e27ac4f18845105a0f841c7838709d60b72017cdef1bd601840a0801980f20f52005cdeb00c2338c2bd82910cba00641b1800b005a114c43990e313d6316c020402d86c610d400a89d9188221141f0800d0bd615bc76a80178576222200ac8291cd6179400b400b86c6197421a806119c6003c00589d9188221141f0801d001a17fc2b78ebf1111002e030875f0ec21d2c00783630cba338c74f863311ca002c1ea82bb039a08a400a89ed13d6233452f81c503290056046862f0eb5002e74f800b0ebe1d841b187e70af600542f5802d105900763a583630fce10d400e800c803337ac03084c500321d2c3d4802e80230044023406383ee1f44205823b20390046000803b0022027414886db056a018a052c9a71b5a1d6a00fce970a9221044218625003d018e03180bc813b1b6c35880c4813300ac48180dd0d6a1bfa01ac2d5229e10449e0401d8016187c2f5875f0ec2023453881b7006a21744bd81650cb100460008def029200ec00e82910132003c2298813000237ac0a480610022277c4ec83431afe31044128a51038a01e41ea82bb207a232c23380bd0c3e317c2bb8a710f5e20ca008c0010292018401d872f0bca004204cc0010076052400e84c905210256496890702d2172a002c0050211024e00281f080a70014029408f800a0532044c0050c05021600293d4808700140214075800a16ba038c005109d01be002864080db00143694067800a4a32032c00515c10186002839280b7001458e4057800a2d42026c00516cd012e0028b468093001457b401d800a37bc6f5839319c61ac432e801d001e114c4398b8f005e01044ef89e113b20d0c6bd835d188229743488c0927be1e4403a88408083317c5c7865d26be1cbc74f85e50d5a18dc47680410c32189431385db10ba135c9f68c0905024e644ce4041996236444f58ff11c8100be32e802b073603744c789eb132a39dc5e78791204a07145e3401d800a37bc2cc8deb072615ec3858019003a00bc8ae8c5f13d61ecc3da8040805f37bc32e8599005e277c4ec8d7b188239dc3c8804180821d6c4b585b480833a5c03040358c3e3104422892d0ebe1d842f580510016252c42e8e9702d203bc444402f800a0e4c3af87610bd60d8c6f787e719c63a7c416800b005b1c2446186870c3e1974016897d131e27ac73b8791108a06dc9a7885c805b24d432e8c91005a30e44a7848b1cd2227a016c94d1926324403382e705ca2a9485d401d801a00c44ea863101a90066002865d1bd60e4c67184c5057a00ac1cd898f13d639dc3c8902510aa01bc42e88b311da00644158639132a277c4ec8fc5119a24348ec813326f100661cd82bd0ec2002c74f85ff13b24eac657890d02664d82005c7611a0100060028001168e002c5a18421016a00643628abf167e2e1c4e48c5b00562bb400e85eb0e820c3c31f89c1081e0e3c01685b102d900b64bc842b014e2f945ef8cc28033000455f8421167e002c5a180b5169227dc0028c8b168e2e1c4e38c41108205c44e48c5b0eba273c5f58ddf143e02342d88e9f04ea4f2c3438281127e03e2005c0050842000455f8b470016004c020830f00322c049128b9f208a277c0598ead19060bbc41081c30db6001436280130082381455f8b47061e2c045cf89df119a15bc591803b085635fc7568b3f0bd63c3c6bb8e3d055a1c0c65d8c7105ba29240f7838d070a146c213401d800a39ac5a3401990be002a00bc031001a09b402a400b800a00045a38b49157e002c5809225002e17ac68c801b18b6006200bc00500022d1c0059225157e006c5808b490032316c00b801c803300145808b4713d638f456b92e91561005e0028b4718b600ac68c8aed0bca) (ReplayFast.packedGroup 6 0x27244e789c71922316c5f58c4119a20e740084005800a2b92006c0030b32003200ac0270001000e005801f00162904005800300fa02d2001c00b240e002c382800b0d9620844e48c9119a2287400082cd0822039c001400d80ae0124026804b00ca019c36f88211392271c6208bb3010e210a005c19b000100160428aef14162be457687e70151000e13084630b45000600580c9000200340108015005d000601080050006000416c8018802b00140ff800280030004030800b16ba05243aa8005000600846f58def003a186c4cf80150989008601080250fc100860028003004210541988ecb1b8e2e24048863d05f900960bb800100c200843628291001600145ae8deb029219744118f3b13b20b8c00e835f0ade232a010c001001601b40bb831f06d600760398004803310546ca4005803200140bf802500330004148800d0d8a01842f58019063e15a4010801d0fc100866f58061001600a200ec0210002006418f8005001a1b142b486710d8a000403085eb1bfa27e4016801d0c321a62010c00d0d8a000400c831f0ad201842f58deb098a157c61080212326276405b890d0b5a0d7c0008ce3052219a4333887f11ae21e40308deb005626c40058b5d05f606942c083d5049e092435993190ab227ea014c04f08a6016473f4021857a0e6c9d540018842000200ec67104b2103c53e88531b523632000c01d00f6000c00085b302ee081200ec07b0006000400585b3003a05dc0108db1162900760bb8b18801b011c005c00b0d620034001801d0532022439e83db0f761f0c3e3850d001e37bc67b8ed707c2186c672401d8016003403c800280170034001800b003a38f400b400b801600dc00986c5001a000c702801d05320224120805913be00a41af856f1199007642f800b8016007400bc1070fc1002e00e80350522052401d861b06be37bc6f58ce300c20034001803108ee1cf415383230d9213140058453267a438a005c00b13d6316c68c85e50bd6031a005c65d001a000c3f38e9521ee2114660935d10ba21541f0843b0016005c2f5856f13be27644f188cd125a224401985c70cb213642984031807600340188002806b007400d40318e0e07d200ec00d00060cc40728dc71712153400e8c7d0c2500766e380e5066218d42318f8501ca2aa2008cc5b1f4a409467d400d800a00340178005001a19bc5b8801c801b0074009800d08a60a443328031001e00dc02c86c5000a018439e8981208a3cfc18f400d8036001400e800d0cde2dc2006c01b000a0034152801e801b00d4018801d006e00140088ad916060aec1d285b3001a2c52008c0350b3200c400e80370026004470f86651eb600f4993801d006e0aec36283a50bd634649d58caf13be02cc0e18d7f003a00dc15d8031000a27e46b78a7d055a32ec0f1831701a2169c82a84b105ba051a01ecf5b05761b147e780c30d962604481892714122bec77f85eb02524eaa01ace3d0063217c00e402fa1de1f82016c4b11d6900860108ab8804b43bc002401d803a0cb400290ef003b006400e80611bde0c7c2fc802508ee1cf4021800f10e6339c0498cc707c21dbc18d861a804b001415a86fb0fc20d6c72b916500fa06bc10180810142126c12d401d8032481c00e80c08043016c0158ae6803b00641fa80191f421b2c00e801f8b66016a00ec5b300562c544e48821013201f4568401982ee0012008c2a5000900367968b75016617949d54005800a1b140008deb029201840068b5d104627644968011016a03a41af80750ade135c04d86770f9a00740644011801a03240008061029237ac0068b5d000a1b1441189d9007600441488019013615bc074835e8033000401d81491bd600140068b5d00220a4403086c51046276449686770f9a006403a84d7003b271439f87cd0cee348437b8117051a12cc6f68419047e0114393401985221f34030814916ba1b1441189df1afe07fc05f83d4802301843aa86c51046277c04b89d9125a27841ae8ddf0686338c2bd8f8118ea38040e2801116da114a008c0610d8a208c4ef834318ea07143aa8e010cba276449685eb19c615ec008835f00ea15bc6628aa508ca233404f8c6480231b1403085eb0eaa208c4ef834313c2377c4ec84350cba3e0463a8e011af614b424181c5012e278c448890d1afe338c21587bd00220eb41cd82e51902131476a8795006a15dc2ba889f10a60f5441986870c32058478240118e161b140308ce300221314030842b006a0f5415d802480230af476a889f10ea3faa006c00100c2001436285eb1bd60524671803b0af61f9c009800f102601645538ed513ca15dc2ba888f10be11dc39e9045195e071c0e2889f10c223cc45781191a8d001600280c080170b5406c803100de3fd41c3805f02b2031c02a84f509e600f2002c0011bde37ac0a4806119c600ec2bd80110c360d7c005800d16ba01b43aa8015098a267c1ea82bb0032114c409800506b2085414585fd0bfe27ac2b8834318b601c44bf80510c6624e4055815a803301b44cf83d500c205245ae875506be186c6f7867700c6007405882dd003227ac62d882b10520e3c2f280c71d4e08245e984f31822033200cc0b105ba2114420935d07c2006200ec06102922d743aa85eb00a500663ca86771c520084058872b0a4a033200bc97f26be3a7c31b401580c2))) (q (q (ReplayFast.packedGroup 4 0x339a017c003002a11dc26280430006002c6f7800f10e63f7a014c00319c5002e0308003802a000c0644009805e00a2001c0030016009c0044001811e0002018c9fd000100be4eb8000805b05e4000402b91fe0002014c3c90001009e1678000804b075c0004021839e000200fc33f0001006e1aa800080230d4c000400b8016006c01c801100260054001814b0d8a007c000801500060b3c00e401f861e39ac03f89de801300041aa81dd14f6002200cc001059a10ac2128d8922c6298c19440038002000c00a80190336035a00cc0151482000400a82cd00390016000801f056a0064378803f11320c3c00280830b0e12cc206849108d1001600085630932203c3ca8c5f0c0a001200fc00103e6114200ec08b0001006600086e70cde0d42001c011000603a400d4011802a0302001c003001b005406440038006002e000819b003d00268d480008007000411e80030026002400080030d8a002c00686df0b6605e458a400d800216cc0bc8b1280170c3c2f5869a8013217c001c0c10006011a002c52700ee1652001c0010012006c00587050006003400a87ff001600145a98b1f15f22c34571865d0dbe0e5c1618981104227244e389d31c9e324462d890f20c62ecc44780eb1a6e0db41b788ad1cdd00160058a1d001a005400286df1042) (ReplayFast.packedGroup 3 0x1864003801b060e008c0108d6d043200ac4038be51f0900a600580290cca017416382c50ad217ac41489e106ba1eac4f1889113b224b44ef8d7b188a17bc26f8879127a254c25587ad03d21b0a013c01d0059001e001800b00520f5414885eb105227841ae87ab13b224b44868665098a0c64426839707c62f741b6810b043a088c1108006803f002c0148003002a004c00786c50522114c2f5882913c20d743d589d9125a0524332814b098a00641af861b00ea15bc66288a309be3e3c086810f0f5a20ca00cc015003e006200ec85f002b00c4001800b005e009c00a84771bde38f43b7801d063e010c2fc800f10e6)) (q (ReplayFast.packedGroup 2 0xe40004003805a217c001800b000237bc00880048003006c00b8003002a1b140098453001e007423b80010032001c1ea831f0b32006c14887e700521be430c83070cea009462c80088003005400d80010d89006e01387e100060054009800f05220074013831f0e0e1f9c362845308ee007c1ea85990052) (ReplayFast.packedGroup 0 0x680030fc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462287 : (runProg 6 (evenMask 217) (s2462287,get4 s2462287 0) p2462287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h48 h58 h59 h61 h76 h84 h100 h105 h112 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u20 := (R u84 Z951 84)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462287 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z2887 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,Z3902,Z942,Z942⟩,Z1553,Z2346⟩,⟨⟨(R u71 Z313 71),Z3325,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z3986,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1687 u105 105),Z2537⟩,⟨⟨Z580,Z3572,Z580,Z580⟩,⟨(R Z1318 u122 122),Z4095,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1912 6),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨(R u71 Z727 71),Z3763,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,Z2122,Z2793⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,Z3926,Z1019,Z1019⟩,Z1575,(R u48 Z2386 48)⟩,⟨⟨(R u1 Z386 1),Z3384,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1184 u20 20),Z4006,(R Z1184 u20 20),(R Z1184 u20 20)⟩,Z1744,Z2579⟩,⟨⟨Z618,Z3611,Z618,Z618⟩,⟨Z1360,Z4123,Z1360,Z1360⟩,(R u70 Z1949 70),(R Z2726 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3809,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1492,Z2214,Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1053 u69 69),Z3942,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1601,(R Z2430 u112 112)⟩,⟨⟨(R u76 Z451 76),Z3445,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1226 57),Z4057,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1798,(R Z2619 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3651,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u76 Z1404 76),Z4148,(R u76 Z1404 76),(R u76 Z1404 76)⟩,(R u71 Z1991 71),Z2753⟩,⟨⟨Z840,Z3840,Z840,Z840⟩,Z1514,Z2285,Z2836⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u128 Z3301 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1093 70),Z3966,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1640,(R u57 Z2496 57)⟩,⟨⟨(R u76 Z506 76),Z3503,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨Z1269,Z4075,Z1269,Z1269⟩,(R Z1874 u5 5),Z2652⟩,⟨⟨(R u7 Z691 7),Z3710,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u84 (R u76 Z1421 76) 84),Z4164,(R u84 (R u76 Z1421 76) 84),(R u84 (R u76 Z1421 76) 84)⟩,(R u100 Z2043 100),Z2771⟩,⟨⟨Z896,Z3877,Z896,Z896⟩,Z1534,(R (R Z2327 u105 105) u125 125),Z2856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z2896 128),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z981 84),Z3910,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1561,Z2362⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3333,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),Z3990,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1710,Z2551⟩,⟨⟨Z587,Z3579,Z587,Z587⟩,⟨Z1322,Z4099,Z1322,Z1322⟩,(R u6 Z1921 6),(R u100 (R u84 Z2693 84) 100)⟩,⟨⟨Z735,Z3780,Z735,Z735⟩,(R Z1478 u125 125),(R u44 Z2132 44),Z2800⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1028 u5 5),Z3930,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1581,Z2394⟩,⟨⟨(R u65 Z402 65),Z3390,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1193,Z4010,Z1193,Z1193⟩,Z1763,(R Z2589 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3616,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1371 u123 123),Z4128,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1958,Z2733⟩,⟨⟨(R u1 Z806 1),Z3820,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1497,(R (R Z2221 u108 108) u123 123),Z2817⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3237 u59 59) u61 61),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1063 6),Z3950,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1612 u64 64),(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨(R u76 Z460 76),Z3472,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u57 Z1234 57),Z4061,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1837 100),Z2632⟩,⟨⟨(R u70 Z664 70),Z3668,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1408,Z4152,Z1408,Z1408⟩,(R u71 Z1999 71),Z2757⟩,⟨⟨(R Z866 u20 20),Z3859,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1519,Z2298,Z2840⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u128 (R Z3311 u112 112) 128),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1100 70),Z3970,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1650 1),(R u57 Z2503 57)⟩,⟨⟨Z513,Z3521,Z513,Z513⟩,⟨Z1280,Z4080,Z1280,Z1280⟩,Z1883,Z2675⟩,⟨⟨(R u7 Z700 7),Z3721,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1436,(R u57 Z2070 57),Z2780⟩,⟨⟨Z916,Z3881,Z916,Z916⟩,Z1538,(R u48 Z2331 48),Z2860⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2926 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z999 84),Z3914,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1565,Z2374⟩,⟨⟨Z368,Z3341,Z368,Z368⟩,⟨(R u71 Z1152 71),Z3996,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1721 100),(R Z2563 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3593,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1339,Z4114,Z1339,Z1339⟩,Z1926,Z2707⟩,⟨⟨(R u48 Z755 48),Z3787,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1482,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3183 u58 58) u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1035,Z3934,Z1035,Z1035⟩,Z1585,Z2419⟩,⟨⟨(R Z417 u105 105),Z3413,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u84 Z1202 84),Z4014,(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R u100 Z1774 100),Z2594⟩,⟨⟨(R u6 Z635 6),Z3632,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1375,Z4133,Z1375,Z1375⟩,(R u7 Z1968 7),Z2742⟩,⟨⟨(R u65 Z824 65),Z3827,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1505,(R u48 (R u44 Z2229 44) 48),Z2821⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3257,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1071 6),Z3954,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u128 Z1622 128),(R u48 Z2444 48)⟩,⟨⟨Z474,Z3488,Z474,Z474⟩,⟨(R u121 Z1251 121),Z4066,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R (R u100 (R Z1849 u68 68) 100) u108 108),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3689,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u84 Z1412 84),Z4156,(R u84 Z1412 84),(R u84 Z1412 84)⟩,(R u71 Z2004 71),Z2761⟩,⟨⟨(R u84 Z875 84),Z3863,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1525,(R Z2302 u61 61),Z2845⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u128 (R Z3315 u112 112) 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1110,Z3974,Z1110,Z1110⟩,(R u1 Z1658 1),(R u121 Z2519 121)⟩,⟨⟨(R u76 Z554 76),Z3546,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R Z1292 u58 58),Z4085,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1890,(R u84 Z2680 84)⟩,⟨⟨(R u7 Z706 7),Z3735,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1452 u61 61),(R u57 Z2078 57),Z2784⟩,⟨⟨(R u84 Z926 84),Z3885,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1543,Z2335,Z2872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2943 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 (R Z1003 u68 68) 84),Z3920,(R u84 (R Z1003 u68 68) 84),(R u84 (R Z1003 u68 68) 84)⟩,Z1570,Z2382⟩,⟨⟨(R u1 Z377 1),Z3376,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1158,Z4002,Z1158,Z1158⟩,(R u100 Z1730 100),Z2570⟩,⟨⟨Z610,Z3602,Z610,Z610⟩,⟨(R Z1347 u59 59),Z4119,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1941 70),(R Z2721 u61 61)⟩,⟨⟨(R u76 Z777 76),Z3801,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1487,Z2170,Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z3200 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1043,Z3938,Z1043,Z1043⟩,Z1592,Z2424⟩,⟨⟨Z440,Z3425,Z440,Z440⟩,⟨Z1216,Z4052,Z1216,Z1216⟩,(R u100 Z1780 100),Z2607⟩,⟨⟨(R u6 Z644 6),Z3641,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1388,Z4137,Z1388,Z1388⟩,(R u7 Z1976 7),Z2749⟩,⟨⟨(R u65 Z832 65),Z3833,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1510,Z2277,Z2830⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u128 Z3294 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1077 6),Z3960,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u128 Z1629 128),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R Z496 u12 12),Z3496,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u121 Z1258 121),Z4071,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1857,(R Z2646 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3697,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u76 Z1417 76),Z4160,(R u76 Z1417 76),(R u76 Z1417 76)⟩,(R u48 Z2019 48),Z2766⟩,⟨⟨(R u84 Z882 84),Z3873,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1530,Z2317,Z2850⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3319,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1120 7),Z3978,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1676 65),(R u121 Z2528 121)⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3564,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨Z1301,Z4089,Z1301,Z1301⟩,(R Z1901 u69 69),(R u100 Z2685 100)⟩,⟨⟨(R u71 Z720 71),Z3756,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,Z2086,Z2788⟩,⟨⟨(R u84 Z933 84),Z3897,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1547,(R u48 Z2341 48),(R Z2883 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z2890 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z950,Z3907,Z950,Z950⟩,Z1555,Z2348⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3327,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1129 7),Z3987,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1693,Z2541⟩,⟨⟨Z583,Z3574,Z583,Z583⟩,⟨(R Z1319 u122 122),Z4096,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1914 6),(R u100 Z2690 100)⟩,⟨⟨(R u71 Z729 71),Z3775,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1471,Z2124,Z2794⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 Z3096 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1022,Z3927,Z1022,Z1022⟩,Z1576,(R u48 Z2388 48)⟩,⟨⟨Z391,Z3385,Z391,Z391⟩,⟨(R Z1186 u20 20),Z4007,(R Z1186 u20 20),(R Z1186 u20 20)⟩,Z1746,Z2583⟩,⟨⟨Z619,Z3613,Z619,Z619⟩,⟨Z1362,Z4125,Z1362,Z1362⟩,(R u70 Z1950 70),Z2729⟩,⟨⟨(R u1 Z800 1),Z3810,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1493,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2813⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1055 u69 69),Z3947,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1609 u64 64),(R Z2431 u112 112)⟩,⟨⟨Z454,Z3446,Z454,Z454⟩,⟨(R u57 Z1229 57),Z4058,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1826 100),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z653 6),Z3661,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1405,Z4149,Z1405,Z1405⟩,(R u71 Z1993 71),Z2754⟩,⟨⟨Z845,Z3841,Z845,Z845⟩,Z1516,Z2291,Z2837⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 Z3303 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1095 70),Z3967,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1644 1),(R u57 Z2497 57)⟩,⟨⟨(R u76 Z507 76),Z3505,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1271,Z4076,Z1271,Z1271⟩,(R Z1875 u5 5),Z2658⟩,⟨⟨(R u7 Z694 7),Z3713,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1428,Z4165,Z1428,Z1428⟩,(R u100 Z2049 100),Z2776⟩,⟨⟨Z898,Z3878,Z898,Z898⟩,Z1535,(R (R Z2328 u105 105) u125 125),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z2899 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z986 84),Z3911,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1562,Z2363⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3335,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1146 71),Z3993,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1715 u36 36),Z2554⟩,⟨⟨Z590,Z3582,Z590,Z590⟩,⟨Z1327,Z4100,Z1327,Z1327⟩,(R u6 Z1923 6),Z2700⟩,⟨⟨Z739,Z3782,Z739,Z739⟩,(R Z1479 u125 125),(R Z2142 u58 58),Z2801⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1031,Z3931,Z1031,Z1031⟩,Z1582,Z2398⟩,⟨⟨(R u65 Z405 65),Z3403,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u84 Z1194 84),Z4011,(R u84 Z1194 84),(R u84 Z1194 84)⟩,(R Z1768 u36 36),(R Z2591 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3619,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1372 u123 123),Z4129,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1962 7),Z2736⟩,⟨⟨(R u1 Z811 1),Z3823,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,(R (R Z2222 u105 105) u123 123),Z2818⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 Z3245 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1065 6),Z3951,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1613 u64 64),(R u48 Z2437 48)⟩,⟨⟨(R u76 Z463 76),Z3477,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨(R u57 Z1235 57),Z4062,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R (R u100 Z1846 100) u108 108),Z2633⟩,⟨⟨(R u70 Z667 70),Z3670,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u84 (R u76 Z1409 76) 84),Z4153,(R u84 (R u76 Z1409 76) 84),(R u84 (R u76 Z1409 76) 84)⟩,(R u71 Z2000 71),Z2758⟩,⟨⟨(R Z868 u20 20),Z3860,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1520,(R Z2299 u61 61),Z2841⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 Z3312 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1102 70),Z3971,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1653 1),(R u57 Z2505 57)⟩,⟨⟨Z516,Z3522,Z516,Z516⟩,⟨Z1281,Z4081,Z1281,Z1281⟩,Z1884,(R u100 Z2676 100)⟩,⟨⟨(R u7 Z701 7),Z3725,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1439,(R u57 Z2072 57),Z2781⟩,⟨⟨(R Z919 u20 20),Z3882,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1539,(R u48 Z2332 48),Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2927 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R Z1000 u68 68) 84),Z3917,(R u84 (R Z1000 u68 68) 84),(R u84 (R Z1000 u68 68) 84)⟩,Z1566,(R Z2377 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3372,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1153 71),Z3997,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1722 100),(R Z2565 u58 58)⟩,⟨⟨(R Z602 u5 5),Z3594,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1344 u59 59),Z4116,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1935 70),Z2710⟩,⟨⟨(R Z760 u12 12),Z3789,(R Z760 u12 12),(R Z760 u12 12)⟩,Z1483,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2805⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1037,Z3935,Z1037,Z1037⟩,Z1586,Z2420⟩,⟨⟨Z421,Z3415,Z421,Z421⟩,⟨Z1204,Z4048,Z1204,Z1204⟩,(R u100 Z1775 100),Z2595⟩,⟨⟨(R u6 Z638 6),Z3633,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1376,Z4134,Z1376,Z1376⟩,(R u7 Z1971 7),Z2745⟩,⟨⟨(R u65 Z826 65),Z3828,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1506,(R u48 (R u44 Z2235 44) 48),Z2823⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3263 u123 123) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1073 6),Z3957,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u128 Z1623 128),(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨Z486,Z3489,Z486,Z486⟩,⟨(R u121 Z1252 121),Z4067,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R (R u100 (R Z1850 u68 68) 100) u108 108),(R Z2642 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3690,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u76 Z1413 76),Z4157,(R u76 Z1413 76),(R u76 Z1413 76)⟩,Z2005,Z2762⟩,⟨⟨Z876,Z3864,Z876,Z876⟩,Z1526,Z2304,Z2846⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u128 (R Z3316 u112 112) 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1113 7),Z3975,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1661,(R u121 Z2522 121)⟩,⟨⟨(R u76 Z556 76),Z3547,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R Z1293 u58 58),Z4086,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1892,(R u100 Z2681 100)⟩,⟨⟨Z709,Z3737,Z709,Z709⟩,(R Z1453 u61 61),(R u57 Z2080 57),Z2785⟩,⟨⟨(R u84 Z928 84),Z3886,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1544,Z2337,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,Z3921,Z1004,Z1004⟩,Z1571,(R u48 Z2383 48)⟩,⟨⟨(R u1 Z379 1),Z3378,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1163,Z4003,Z1163,Z1163⟩,(R u100 Z1731 100),Z2571⟩,⟨⟨Z612,Z3603,Z612,Z612⟩,⟨(R Z1348 u59 59),Z4120,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1944 70),(R Z2722 u61 61)⟩,⟨⟨(R Z789 u112 112),Z3803,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1488,(R u44 Z2175 44),Z2809⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3204,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1045,Z3939,Z1045,Z1045⟩,Z1593,Z2425⟩,⟨⟨(R Z443 u12 12),Z3427,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u57 Z1220 57),Z4053,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1783,(R Z2615 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3642,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1400 u12 12) u20 20),Z4138,(R (R Z1400 u12 12) u20 20),(R (R Z1400 u12 12) u20 20)⟩,(R u7 Z1977 7),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3835,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1511,Z2278,Z2833⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u128 Z3295 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1086 70),Z3961,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u128 Z1631 128),Z2488⟩,⟨⟨(R u76 Z501 76),Z3498,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u121 Z1260 121),Z4072,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1860,Z2647⟩,⟨⟨Z682,Z3703,Z682,Z682⟩,⟨(R u84 (R u76 Z1418 76) 84),Z4161,(R u84 (R u76 Z1418 76) 84),(R u84 (R u76 Z1418 76) 84)⟩,(R u48 Z2025 48),Z2767⟩,⟨⟨(R u84 Z884 84),Z3874,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1531,(R (R Z2323 u105 105) u125 125),Z2853⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3320,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1122 7),Z3983,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),(R u121 Z2529 121)⟩,⟨⟨(R (R u76 (R Z577 u68 68) 76) u108 108),Z3566,(R (R u76 (R Z577 u68 68) 76) u108 108),(R (R u76 (R Z577 u68 68) 76) u108 108)⟩,⟨Z1303,Z4091,Z1303,Z1303⟩,(R Z1902 u69 69),(R u84 Z2686 84)⟩,⟨⟨(R u71 Z721 71),Z3758,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,Z2117,Z2790⟩,⟨⟨Z935,Z3899,Z935,Z935⟩,Z1549,(R u48 Z2342 48),(R Z2884 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z2893 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z978 84),Z3908,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1558,Z2360⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3328,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1130 7),Z3988,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1699,Z2545⟩,⟨⟨Z584,Z3575,Z584,Z584⟩,⟨(R Z1320 u122 122),Z4097,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1915 6),(R u84 Z2691 84)⟩,⟨⟨(R u71 Z730 71),Z3776,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),(R u44 Z2128 44),Z2796⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3102 u108 108) u122 122) u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1025 u5 5),Z3928,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1578,(R u48 Z2390 48)⟩,⟨⟨(R u65 Z396 65),Z3386,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u84 Z1190 84),Z4008,(R u84 Z1190 84),(R u84 Z1190 84)⟩,Z1758,Z2586⟩,⟨⟨Z622,Z3614,Z622,Z622⟩,⟨Z1365,Z4126,Z1365,Z1365⟩,(R u70 Z1951 70),Z2730⟩,⟨⟨(R u1 Z802 1),Z3817,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1494,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2814⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1057,Z3948,Z1057,Z1057⟩,(R Z1610 u64 64),(R Z2432 u112 112)⟩,⟨⟨Z457,Z3458,Z457,Z457⟩,⟨(R u57 Z1231 57),Z4059,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1828 100),Z2623⟩,⟨⟨Z656,Z3663,Z656,Z656⟩,⟨(R u84 Z1406 84),Z4150,(R u84 Z1406 84),(R u84 Z1406 84)⟩,(R u71 Z1994 71),Z2755⟩,⟨⟨Z854,Z3854,Z854,Z854⟩,Z1517,Z2294,Z2838⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 Z3305 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1097 70),Z3968,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1647 1),(R u57 Z2499 57)⟩,⟨⟨(R u76 Z510 76),Z3517,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨Z1274,Z4077,Z1274,Z1274⟩,Z1880,(R (R Z2673 u20 20) u36 36)⟩,⟨⟨(R u7 Z695 7),Z3718,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1429,Z4166,Z1429,Z1429⟩,(R Z2061 u112 112),Z2777⟩,⟨⟨Z911,Z3879,Z911,Z911⟩,Z1536,Z2329,Z2858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z2903 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z995 84),Z3912,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1563,Z2365⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3337,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1148 71),Z3994,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1716 u36 36),Z2560⟩,⟨⟨Z596,Z3589,Z596,Z596⟩,⟨Z1328,Z4101,Z1328,Z1328⟩,(R u6 Z1924 6),Z2703⟩,⟨⟨Z742,Z3784,Z742,Z742⟩,(R Z1480 u125 125),Z2161,Z2802⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1032,Z3932,Z1032,Z1032⟩,Z1583,Z2399⟩,⟨⟨(R u65 Z408 65),Z3410,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u84 Z1196 84),Z4012,(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R Z1769 u36 36),(R Z2592 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3620,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1373 u123 123),Z4130,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1965 7),Z2738⟩,⟨⟨Z814,Z3824,Z814,Z814⟩,Z1500,(R u48 (R u44 Z2224 44) 48),Z2819⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z3246 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1067 6),Z3952,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u128 Z1617 128),(R u48 (R u44 Z2440 44) 48)⟩,⟨⟨Z466,Z3479,Z466,Z466⟩,⟨(R u121 Z1246 121),Z4063,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R (R u100 (R Z1847 u68 68) 100) u108 108),Z2636⟩,⟨⟨(R u70 Z668 70),Z3672,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u84 Z1410 84),Z4154,(R u84 Z1410 84),(R u84 Z1410 84)⟩,(R u71 Z2002 71),Z2759⟩,⟨⟨(R u84 Z872 84),Z3861,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1522,(R Z2300 u61 61),Z2843⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 (R Z3313 u112 112) 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1103 70),Z3972,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1655 1),(R u57 Z2506 57)⟩,⟨⟨Z519,Z3524,Z519,Z519⟩,⟨Z1286,Z4083,Z1286,Z1286⟩,Z1886,(R u84 Z2677 84)⟩,⟨⟨(R u7 Z703 7),Z3727,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1450 u61 61),(R u57 Z2074 57),Z2782⟩,⟨⟨(R Z921 u20 20),Z3883,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1540,(R u48 Z2333 48),Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2928 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R Z1001 u68 68) 84),Z3918,(R u84 (R Z1001 u68 68) 84),(R u84 (R Z1001 u68 68) 84)⟩,Z1567,(R Z2379 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3373,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1155 71),Z3998,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1725,(R Z2566 u58 58)⟩,⟨⟨Z607,Z3596,Z607,Z607⟩,⟨(R Z1345 u59 59),Z4117,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1938 70),Z2712⟩,⟨⟨Z768,Z3792,Z768,Z768⟩,Z1484,(R (R Z2168 u105 105) u122 122),Z2806⟩⟩,⟨⟨⟨Z88,(R u128 Z3198 128),Z88,Z88⟩,⟨Z1039,Z3936,Z1039,Z1039⟩,Z1587,Z2421⟩,⟨⟨Z427,Z3417,Z427,Z427⟩,⟨(R u84 Z1207 84),Z4049,(R u84 Z1207 84),(R u84 Z1207 84)⟩,(R u100 Z1777 100),Z2601⟩,⟨⟨(R u6 Z641 6),Z3635,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1379,Z4135,Z1379,Z1379⟩,(R u7 Z1973 7),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3829,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1508,(R u44 (R (R Z2247 u12 12) u36 36) 44),Z2824⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u128 Z3291 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1074 6),Z3958,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u128 Z1626 128),(R u48 (R u44 Z2448 44) 48)⟩,⟨⟨Z490,Z3491,Z490,Z490⟩,⟨(R u121 Z1255 121),Z4068,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R (R u100 (R Z1851 u68 68) 100) u108 108),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3691,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u84 (R u76 Z1415 76) 84),Z4158,(R u84 (R u76 Z1415 76) 84),(R u84 (R u76 Z1415 76) 84)⟩,Z2011,Z2764⟩,⟨⟨Z878,Z3866,Z878,Z878⟩,Z1528,Z2306,Z2847⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3317,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1116 7),Z3976,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1670 65),(R u121 Z2523 121)⟩,⟨⟨(R u76 (R Z574 u68 68) 76),Z3550,(R u76 (R Z574 u68 68) 76),(R u76 (R Z574 u68 68) 76)⟩,⟨(R Z1294 u58 58),Z4087,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1895,(R u84 Z2682 84)⟩,⟨⟨(R u71 Z714 71),Z3739,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1454 u61 61),(R u57 Z2081 57),Z2786⟩,⟨⟨(R u84 Z929 84),Z3895,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1545,Z2339,(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3052,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1013,Z3922,Z1013,Z1013⟩,Z1572,(R u48 Z2384 48)⟩,⟨⟨(R u1 Z383 1),Z3380,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1172,Z4004,Z1172,Z1172⟩,(R u100 Z1733 100),Z2573⟩,⟨⟨Z613,Z3608,Z613,Z613⟩,⟨Z1354,Z4121,Z1354,Z1354⟩,(R u70 Z1946 70),(R Z2724 u61 61)⟩,⟨⟨Z792,Z3805,Z792,Z792⟩,Z1490,Z2181,Z2810⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1048,Z3940,Z1048,Z1048⟩,Z1595,Z2427⟩,⟨⟨(R u76 Z448 76),Z3441,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨(R u57 Z1223 57),Z4054,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1786,(R Z2616 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3644,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1402,Z4139,Z1402,Z1402⟩,(R u7 Z1978 7),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z835 65),Z3837,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1512,Z2281,Z2834⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u128 Z3297 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1089 70),Z3962,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u128 Z1633 128),(R u57 Z2490 57)⟩,⟨⟨(R u76 Z503 76),Z3500,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u121 Z1261 121),Z4073,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1866,Z2648⟩,⟨⟨Z686,Z3706,Z686,Z686⟩,⟨(R u84 Z1419 84),Z4162,(R u84 Z1419 84),(R u84 Z1419 84)⟩,(R Z2034 u36 36),Z2768⟩,⟨⟨(R u84 Z886 84),Z3875,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1532,(R (R Z2325 u105 105) u125 125),Z2854⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3321,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1124 7),Z3984,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1682 65),(R u121 Z2531 121)⟩,⟨⟨(R (R u76 (R Z578 u68 68) 76) u108 108),Z3568,(R (R u76 (R Z578 u68 68) 76) u108 108),(R (R u76 (R Z578 u68 68) 76) u108 108)⟩,⟨Z1312,Z4092,Z1312,Z1312⟩,(R Z1904 u69 69),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z723 71),Z3759,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,(R u44 Z2119 44),Z2791⟩,⟨⟨Z937,Z3900,Z937,Z937⟩,Z1550,(R u48 Z2343 48),(R Z2885 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z2894 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z979 84),Z3909,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1560,Z2361⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3331,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),Z3989,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1701,Z2548⟩,⟨⟨Z586,Z3577,Z586,Z586⟩,⟨(R Z1321 u122 122),Z4098,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1918 6),(R u100 (R u84 Z2692 84) 100)⟩,⟨⟨(R u71 Z732 71),Z3778,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),(R u44 Z2130 44),Z2797⟩⟩,⟨⟨⟨Z35,Z3158,Z35,Z35⟩,⟨(R Z1027 u5 5),Z3929,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1579,(R u48 Z2392 48)⟩,⟨⟨(R u65 Z399 65),Z3388,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1191,Z4009,Z1191,Z1191⟩,Z1760,(R Z2588 u122 122)⟩,⟨⟨Z625,Z3615,Z625,Z625⟩,⟨(R Z1370 u123 123),Z4127,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1952,Z2732⟩,⟨⟨(R u1 Z804 1),Z3818,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2815⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3236 u59 59) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1060 6),Z3949,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1611 u64 64),(R Z2433 u112 112)⟩,⟨⟨(R u76 Z459 76),Z3467,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1232 57),Z4060,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1831 100),Z2626⟩,⟨⟨(R u70 Z661 70),Z3665,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u76 Z1407 76),Z4151,(R u76 Z1407 76),(R u76 Z1407 76)⟩,(R u71 Z1997 71),Z2756⟩,⟨⟨Z863,Z3858,Z863,Z863⟩,Z1518,(R Z2297 u61 61),Z2839⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u128 Z3308 128),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1099 70),Z3969,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1649 1),(R u57 Z2502 57)⟩,⟨⟨Z512,Z3519,Z512,Z512⟩,⟨Z1275,Z4079,Z1275,Z1275⟩,Z1881,Z2674⟩,⟨⟨(R u7 Z697 7),Z3719,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1434,Z4167,Z1434,Z1434⟩,(R u57 Z2067 57),Z2779⟩,⟨⟨Z913,Z3880,Z913,Z913⟩,Z1537,(R u48 Z2330 48),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2908,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 (R Z998 u68 68) 84),Z3913,(R u84 (R Z998 u68 68) 84),(R u84 (R Z998 u68 68) 84)⟩,Z1564,Z2372⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3339,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1150 71),Z3995,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1720 100),(R Z2562 u58 58)⟩,⟨⟨Z599,Z3591,Z599,Z599⟩,⟨Z1333,Z4113,Z1333,Z1333⟩,(R u6 Z1925 6),Z2704⟩,⟨⟨(R u48 Z749 48),Z3786,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1481,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3182 u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1034,Z3933,Z1034,Z1034⟩,Z1584,Z2401⟩,⟨⟨(R u65 Z411 65),Z3412,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u84 Z1200 84),Z4013,(R u84 Z1200 84),(R u84 Z1200 84)⟩,(R u100 Z1773 100),(R Z2593 u122 122)⟩,⟨⟨Z633,Z3629,Z633,Z633⟩,⟨(R Z1374 u123 123),Z4131,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1967 7),Z2739⟩,⟨⟨(R u65 Z821 65),Z3826,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1502,(R u44 Z2226 44),Z2820⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 Z3247 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1069 6),Z3953,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u128 Z1620 128),(R u48 (R u44 Z2442 44) 48)⟩,⟨⟨Z472,Z3486,Z472,Z472⟩,⟨(R u121 Z1249 121),Z4064,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 (R Z1848 u68 68) 100),Z2639⟩,⟨⟨(R u70 Z670 70),Z3674,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u76 Z1411 76),Z4155,(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u71 Z2003 71),Z2760⟩,⟨⟨(R u84 Z873 84),Z3862,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1523,(R Z2301 u61 61),Z2844⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 (R Z3314 u112 112) 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1105,Z3973,Z1105,Z1105⟩,(R u1 Z1656 1),(R u121 Z2516 121)⟩,⟨⟨Z526,Z3545,Z526,Z526⟩,⟨(R Z1291 u58 58),Z4084,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1889,(R u100 Z2679 100)⟩,⟨⟨(R u7 Z704 7),Z3733,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1451 u61 61),(R u57 Z2076 57),Z2783⟩,⟨⟨(R u84 Z925 84),Z3884,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1541,Z2334,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 (R Z1002 u68 68) 84),Z3919,(R u84 (R Z1002 u68 68) 84),(R u84 (R Z1002 u68 68) 84)⟩,Z1569,(R Z2381 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3375,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1156 71),Z4001,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1727,(R Z2567 u58 58)⟩,⟨⟨Z609,Z3601,Z609,Z609⟩,⟨(R Z1346 u59 59),Z4118,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1940 70),Z2713⟩,⟨⟨(R u76 Z771 76),Z3795,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1485,(R (R Z2169 u108 108) u122 122),Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z3199 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,Z3937,Z1041,Z1041⟩,Z1589,Z2422⟩,⟨⟨Z431,Z3424,Z431,Z431⟩,⟨Z1213,Z4050,Z1213,Z1213⟩,(R u100 Z1778 100),Z2604⟩,⟨⟨(R u6 Z642 6),Z3639,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1382,Z4136,Z1382,Z1382⟩,(R u7 Z1974 7),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3830,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,Z2276,Z2829⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u128 Z3292 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1076 6),Z3959,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u128 Z1628 128),(R u48 Z2450 48)⟩,⟨⟨Z493,Z3495,Z493,Z493⟩,⟨(R u121 Z1257 121),Z4070,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1852,(R Z2645 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3696,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u84 Z1416 84),Z4159,(R u84 Z1416 84),(R u84 Z1416 84)⟩,Z2014,Z2765⟩,⟨⟨Z880,Z3868,Z880,Z880⟩,Z1529,Z2311,Z2849⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3318,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1118 7),Z3977,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1673 65),(R u121 Z2525 121)⟩,⟨⟨(R (R u76 (R Z575 u68 68) 76) u108 108),Z3563,(R (R u76 (R Z575 u68 68) 76) u108 108),(R (R u76 (R Z575 u68 68) 76) u108 108)⟩,⟨(R Z1295 u58 58),Z4088,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1900 u69 69),(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨(R u71 Z717 71),Z3741,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,(R u57 Z2083 57),Z2787⟩,⟨⟨(R u84 Z931 84),Z3896,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1546,(R u48 Z2340 48),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u44 Z3072 44),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,Z3925,Z1017,Z1017⟩,Z1573,(R u48 Z2385 48)⟩,⟨⟨(R u1 Z385 1),Z3382,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1178,Z4005,Z1178,Z1178⟩,Z1736,Z2577⟩,⟨⟨Z616,Z3610,Z616,Z616⟩,⟨Z1359,Z4122,Z1359,Z1359⟩,(R u70 Z1947 70),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z795 1),Z3806,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,(R Z2196 u59 59),Z2811⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3211,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1051 u69 69),Z3941,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1598,(R Z2429 u112 112)⟩,⟨⟨(R u76 Z450 76),Z3443,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u57 Z1225 57),Z4056,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1789,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3645,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u84 Z1403 84),Z4147,(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R u71 Z1988 71),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z837 65),Z3839,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1513,Z2283,Z2835⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u128 Z3299 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1091 70),Z3965,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1634,(R u57 Z2493 57)⟩,⟨⟨(R u76 Z504 76),Z3501,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1263,Z4074,Z1263,Z1263⟩,Z1869,Z2649⟩,⟨⟨(R u7 Z688 7),Z3707,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u76 Z1420 76),Z4163,(R u76 Z1420 76),(R u76 Z1420 76)⟩,(R u100 Z2038 100),Z2770⟩,⟨⟨Z889,Z3876,Z889,Z889⟩,Z1533,(R Z2326 u125 125),Z2855⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3323,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1126 7),Z3985,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1685 65),(R u121 Z2532 121)⟩,⟨⟨(R (R u76 (R Z579 u68 68) 76) u108 108),Z3570,(R (R u76 (R Z579 u68 68) 76) u108 108),(R (R u76 (R Z579 u68 68) 76) u108 108)⟩,⟨(R Z1317 u122 122),Z4093,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1905,(R u84 Z2688 84)⟩,⟨⟨(R u71 Z726 71),Z3762,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1466,(R u44 Z2121 44),Z2792⟩,⟨⟨Z939,Z3901,Z939,Z939⟩,Z1552,(R u48 Z2345 48),Z2886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462287 ok2462287)
