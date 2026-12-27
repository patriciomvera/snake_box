import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1720444884026638398) (lf 155653) (lf 155653)) (node (lf 3422904355) (lf 14228168788) (lf 3422904355) (lf 3422904355)) (lf 106115557187741) (lf 122610379350219)) (node (node (lf 253959) (lf 3211543) (lf 253959) (lf 253959)) (node (lf 128105521225897) (lf 14362001425) (lf 128105521225897) (lf 128105521225897)) (lf 15235375299) (lf 69825364418639)) (node (node (lf 117108525703317) (lf 3359043) (lf 117108525703317) (lf 117108525703317)) (node (lf 1369121227842879504) (lf 138550948364346) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 5167996997) (lf 128108474425541)) (node (node (lf 1946378261) (lf 3539303) (lf 1946378261) (lf 1946378261)) (lf 1515577) (lf 51132995624981) (lf 7449960495))) (node (node (node (lf 1335443) (lf 2089153) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 17046741118) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808193998979228) (lf 53332555817037)) (node (node (lf 1187857) (lf 3391779) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 92369177608216) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 9371954918371161194702)) (node (node (lf 118207768879251) (lf 3244363) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187603) (lf 15301640264) (lf 3557187603) (lf 3557187603)) (lf 5436465223) (lf 1612349146718289958)) (node (node (lf 12684861589) (lf 3391859) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 8117540287063797563540) (lf 16040927409))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 125905692598437) (lf 14227767303) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 123709890978005)) (node (node (lf 3422773267) (lf 3260715) (lf 3422773267) (lf 3422773267)) (node (lf 3288703013) (lf 12886278184) (lf 3288703013) (lf 3288703013)) (lf 113263053914246) (lf 123710025212121)) (node (node (lf 88520954929301) (lf 3539285) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661720085) (lf 128657222615126) (lf 33538661720085) (lf 33538661720085)) (lf 8781650092566125297862) (lf 16712016101)) (node (node (lf 10805829783) (lf 3416479) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051498) (lf 135804653068487) (lf 1728691))) (node (node (node (lf 368669) (lf 3244301) (lf 368669) (lf 368669)) (node (lf 92370185240710) (lf 17046683655) (lf 92370185240710) (lf 92370185240710)) (lf 4765294659) (lf 9298167940976811278492)) (node (node (lf 46731190509587) (lf 3522871) (lf 46731190509587) (lf 46731190509587)) (node (lf 3154468903) (lf 119858847760436) (lf 3154468903) (lf 3154468903)) (lf 12175256455500821782594) (lf 7181459523)) (node (node (lf 50031738707987) (lf 3375457) (lf 50031738707987) (lf 50031738707987)) (node (lf 846776247694688404) (lf 136354743648356) (lf 846776247694688404) (lf 846776247694688404)) (lf 5839151171) (lf 130857656139946)) (node (node (lf 123705863954589) (lf 1187845) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844221082) (lf 136903762026649) (lf 136905775456441)))) (node (node (node (node (lf 286727) (lf 17114587327) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 14630821978) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 121510733373595)) (node (node (lf 647215) (lf 3408153) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 15033171985) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530236715075) (lf 123710025195727)) (node (node (lf 7822122132367603810436) (lf 3195205) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783081) (lf 14362869846) (lf 106114751783081) (lf 106114751783081)) (lf 663629) (lf 127558718603460)) (node (node (lf 4093911069) (lf 3178861) (lf 4093911069) (lf 4093911069)) (lf 3825541145) (lf 1531274456545771540) (lf 8523735087))) (node (node (node (lf 1089541) (lf 16980582593) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 10200743943) (lf 55528894308389) (lf 55528894308389)) (lf 8523341883) (lf 68725718605909)) (node (node (lf 663569) (lf 3178789) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 10201137176) (lf 129204361715875) (lf 129204361715875)) (lf 8412670172895966150788) (lf 9371954918370892693662)) (node (node (lf 963857191877664902) (lf 3211601) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3959840803) (lf 17046683720) (lf 3959840803) (lf 3959840803)) (lf 7449731147) (lf 1908841)) (node (node (lf 1302559) (lf 3252619) (lf 1302559) (lf 1302559)) (lf 136902151184537) (lf 990910679573102740) (lf 1908913))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 8412490009117514285188) (lf 14630469639) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019871287591070) (lf 121510733455565)) (node (node (lf 10403094675) (lf 3309873) (lf 10403094675) (lf 10403094675)) (node (lf 499757) (lf 119858042454056) (lf 499757) (lf 499757)) (lf 57729259987013) (lf 15101305049)) (node (node (lf 119309428007063) (lf 3473751) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464594523139899412) (lf 123159932829786) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12396576851988690042896) (lf 136355080077480)) (node (node (lf 12819095707) (lf 3539325) (lf 12819095707) (lf 12819095707)) (lf 11584834533905444192282) (lf 9076798002144061571222) (lf 17114783959))) (node (node (node (lf 1286289) (lf 3162383) (lf 1286289) (lf 1286289)) (node (lf 57728185999397) (lf 11274616849) (lf 57728185999397) (lf 57728185999397)) (lf 5033746499) (lf 53332690034775)) (node (node (lf 46732801155093) (lf 3391803) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 136351522422836) (lf 7449468967) (lf 7449468967)) (lf 129206509478091) (lf 15369789603)) (node (node (lf 120407194837147) (lf 3514795) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228325415) (lf 138554169589866) (lf 4228325415) (lf 4228325415)) (lf 102157552558725185994768402) (lf 8389484645)) (node (node (lf 123705863938201) (lf 10201636888) (lf 123705863938201) (lf 123705863938201)) (lf 1548349) (lf 1117012018962530456) (lf 136904835801273)))) (node (node (node (node (lf 548899) (lf 1148553160883421374) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 15301910628) (lf 12013854883) (lf 12013854883)) (lf 106115557138589) (lf 120410684874907)) (node (node (lf 1695889) (lf 3162395) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 15704342545) (lf 1400875) (lf 1400875)) (lf 55531042054213) (lf 140202833862863)) (node (node (lf 47830433718291) (lf 3342663) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686313) (lf 15705047146) (lf 11879686313) (lf 11879686313)) (lf 14027432139) (lf 127558718357668)) (node (node (lf 6241624093) (lf 3342701) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 119311307530437) (lf 16040943791))) (node (node (node (lf 565253) (lf 2040033) (lf 565253) (lf 565253)) (node (lf 88255274414894044026257412) (lf 12080021511) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 8523341855) (lf 53332555767885)) (node (node (lf 1712273) (lf 3375401) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 123155503644696) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4899528771) (lf 53332690051105)) (node (node (lf 13745439023113) (lf 3227987) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170899) (lf 125358553464916) (lf 12148170899) (lf 12148170899)) (lf 14027448523) (lf 8121032777)) (node (node (lf 6375612447) (lf 3449251) (lf 6375612447) (lf 6375612447)) (lf 1116998273120764056) (lf 47834326425623) (lf 811059))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 15301640199) (lf 1368103) (lf 1368103)) (lf 12953575609) (lf 139103053766813)) (node (node (lf 14161207443) (lf 3473717) (lf 14161207443) (lf 14161207443)) (node (lf 11879686309) (lf 136350717116456) (lf 11879686309) (lf 11879686309)) (lf 57729796874309) (lf 1859683)) (node (node (lf 6789122479188201341064) (lf 3391835) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 99517816152213) (lf 138553095848026) (lf 99517816152213) (lf 99517816152213)) (lf 15101206733) (lf 7181459531)) (node (node (lf 14966841503) (lf 3441023) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 123709622509781) (lf 206716307046456))) (node (node (node (lf 1679493) (lf 3293455) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678582280) (lf 12482723857) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 6644392003) (lf 53332690001999)) (node (node (lf 83418980840616371454885892) (lf 3195197) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040468655) (lf 12482838586) (lf 16040468655) (lf 16040468655)) (lf 120410416439491) (lf 1876069)) (node (node (lf 102815008776339) (lf 3457381) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228276247) (lf 139654889193596) (lf 4228276247) (lf 4228276247)) (lf 14295916691) (lf 8389484589)) (node (node (lf 8265006124671624741008) (lf 12080685108) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570860077) (lf 52233044189211) (lf 208915598639164)))) (node (node (node (node (lf 1597573) (lf 2089209) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 16644087928) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7084401006900703232156) (lf 990912328639266970)) (node (node (lf 1433759) (lf 3178785) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 16912449553) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926681115943859833552900) (lf 140202699612367)) (node (node (lf 5838659603) (lf 3457353) (lf 5838659603) (lf 5838659603)) (node (lf 1466419) (lf 14227767368) (lf 1466419) (lf 1466419)) (lf 14832771277) (lf 7449894951)) (node (node (lf 14832345243) (lf 3309935) (lf 14832345243) (lf 14832345243)) (lf 106115288703145) (lf 121510599237781) (lf 140203773485231))) (node (node (node (lf 1613957) (lf 1144052860462039232) (lf 1613957) (lf 1613957)) (node (lf 99517413499043) (lf 1572871) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117051) (lf 68725987057693)) (node (node (lf 3422724115) (lf 3522857) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (lf 5839052867) (lf 1585320401457348640)) (node (node (lf 10330428900450345598996) (lf 3391829) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1482805) (lf 139652204838996) (lf 1482805) (lf 1482805)) (lf 16040714443) (lf 66527500738601)) (node (node (lf 4228112407) (lf 3187075) (lf 4228112407) (lf 4228112407)) (lf 34638710399019) (lf 1540282755446259734) (lf 2023635))) (node (node (node (lf 368657) (lf 3211529) (lf 368657) (lf 368657)) (node (lf 335911) (lf 16643981319) (lf 335911) (lf 335911)) (lf 12953559201) (lf 139103053717709)) (node (node (lf 1220629) (lf 3408183) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 12886376500) (lf 1433647) (lf 1433647)) (lf 12101532530700077023240) (lf 6778806307)) (node (node (lf 7969822190145161576584) (lf 3342685) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103915996881045) (lf 136354475212896) (lf 103915996881045) (lf 103915996881045)) (lf 6107603027) (lf 131407411962027)) (node (node (lf 53328528777241) (lf 57349) (lf 53328528777241) (lf 53328528777241)) (lf 105015911276699) (lf 123709622509721) (lf 16712130793))) (node (node (node (lf 918828892453732484) (lf 3195157) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402121) (lf 589841) (lf 128104447402121) (lf 128104447402121)) (lf 15235326147) (lf 69825498701855)) (node (node (lf 99516339626131) (lf 3211583) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 123157785346106) (lf 12819226791) (lf 12819226791)) (lf 981897982156300482) (lf 55531981545509)) (node (node (lf 837756402579759250) (lf 3408231) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149973103820822) (lf 14698569923) (lf 1639378441197944876)) (node (node (lf 2885984291) (lf 1572997) (lf 2885984291) (lf 2885984291)) (lf 11658617006051033448476) (lf 12765570287955624935450) (lf 69826438225983))))) (node (node (node (node (node (lf 286725) (lf 17114783967) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 14362001413) (lf 6644129827) (lf 6644129827)) (lf 139101174472891) (lf 122610379350171)) (node (node (lf 385031) (lf 3227927) (lf 385031) (lf 385031)) (node (lf 128105521160329) (lf 14362484822) (lf 128105521160329) (lf 128105521160329)) (lf 8338874188302428700867) (lf 69825364418591)) (node (node (lf 117110136316053) (lf 3391811) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524526761) (lf 139650460008506) (lf 97318524526761) (lf 97318524526761)) (lf 630859) (lf 128108474425509)) (node (node (lf 4093878299) (lf 3228009) (lf 4093878299) (lf 4093878299)) (lf 3825639465) (lf 46734814781461) (lf 69826438324303))) (node (node (node (lf 1597587) (lf 17114603713) (lf 1597587) (lf 1597587)) (node (lf 55528894275619) (lf 1187847) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 68725987057755)) (node (node (lf 139273) (lf 3424547) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 98966247473176) (lf 129204227498147) (lf 129204227498147)) (lf 954875284410613892) (lf 8265145767599913156766)) (node (node (lf 118208171548823) (lf 3260747) (lf 118208171548823) (lf 118208171548823)) (node (lf 483379) (lf 15704342600) (lf 483379) (lf 483379)) (lf 6376005711) (lf 1612345847780524070)) (node (node (lf 14832345237) (lf 3424627) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 990910679573217428) (lf 1958097))) (node (node (node (lf 581639) (lf 3227907) (lf 581639) (lf 581639)) (node (lf 125906229469349) (lf 14228185172) (lf 125906229469349) (lf 125906229469349)) (lf 864796144299262110) (lf 123709890977997)) (node (node (lf 5570256915) (lf 3309867) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 11274879016) (lf 4094042157) (lf 4094042157)) (lf 117661100425350) (lf 15101321437)) (node (node (lf 101715094462613) (lf 3359063) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464596172608782372) (lf 136353804124246) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1712209) (lf 15638241449)) (node (node (lf 12819112095) (lf 3441021) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051482) (lf 135804653068439) (lf 135255098540210))) (node (node (node (lf 630813) (lf 3260685) (lf 630813) (lf 630813)) (node (lf 95668787273862) (lf 17046757502) (lf 95668787273862) (lf 95668787273862)) (lf 5033730115) (lf 9298154428528259072156)) (node (node (lf 46732801122323) (lf 3211577) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 123157382692916) (lf 4228243499) (lf 4228243499)) (lf 12175328513094859710530) (lf 7181459491)) (node (node (lf 10404224882845128286226) (lf 3408225) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (lf 5839151123) (lf 130857655943338)) (node (node (lf 106113677910169) (lf 1089553) (lf 106113677910169) (lf 106113677910169)) (lf 855787295844155546) (lf 136904298930329) (lf 16712016089)))) (node (node (node (node (lf 548871) (lf 140204310388927) (lf 548871) (lf 548871)) (node (lf 12013838499) (lf 15033171973) (lf 12013838499) (lf 12013838499)) (lf 139100906021037) (lf 122610245066955)) (node (node (lf 9961593105864873607174) (lf 3424537) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 15033573472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412128323) (lf 140202833862875)) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702697) (lf 14631305306) (lf 11879702697) (lf 11879702697)) (lf 6241755205) (lf 127558718603428)) (node (node (lf 6241394717) (lf 3195245) (lf 6241394717) (lf 6241394717)) (lf 8120639529) (lf 1531270608053633044) (lf 13503584176538449985582))) (node (node (node (lf 73733) (lf 2072801) (lf 73733) (lf 73733)) (node (lf 55528894341157) (lf 10201653272) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705583) (lf 51133398294557)) (node (node (lf 1187977) (lf 3195173) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 116558433779736) (lf 129205167055019) (lf 129205167055019)) (lf 1026937276964839556) (lf 9371950412022486253726)) (node (node (lf 963857191810515078) (lf 3342673) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959840787) (lf 117661971955796) (lf 3959840787) (lf 3959840787)) (lf 6375989319) (lf 8121032805)) (node (node (lf 2214846491) (lf 3375481) (lf 2214846491) (lf 2214846491)) (lf 136901614182553) (lf 1761367) (lf 15638077617))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 8412526037914533249156) (lf 14630838362) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019321196232862) (lf 139103053766869)) (node (node (lf 14161191059) (lf 3375413) (lf 14161191059) (lf 14161191059)) (node (lf 11879686315) (lf 123156577386536) (lf 11879686315) (lf 11879686315)) (lf 40136939708425) (lf 15101304993)) (node (node (lf 119307817394325) (lf 3490135) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464596172608667668) (lf 125358956118106) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12396644407632502292496) (lf 1925227)) (node (node (lf 14966579355) (lf 3359103) (lf 14966579355) (lf 14966579355)) (lf 105016045559987) (lf 9076770979996205891734) (lf 139654621749462))) (node (node (node (lf 1417361) (lf 3211535) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 11275477032) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5570617411) (lf 53332690034767)) (node (node (lf 46732801187861) (lf 3440955) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 138550545711156) (lf 7449600047) (lf 7449600047)) (lf 120410282221763) (lf 15772442819)) (node (node (lf 102814874558611) (lf 3375461) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228325399) (lf 139653681234026) (lf 4228325399) (lf 4228325399)) (lf 14430150867) (lf 7181475917)) (node (node (lf 123708011454617) (lf 11274616837) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504365) (lf 1117015867454570648) (lf 1121531562716496056)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114833145) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235080355) (lf 15704342533) (lf 15235080355) (lf 15235080355)) (lf 139101174472885) (lf 999920078253867210)) (node (node (lf 1302663) (lf 3195163) (lf 1302663) (lf 1302663)) (node (lf 58827026554915) (lf 15704662122) (lf 58827026554915) (lf 58827026554915)) (lf 55531042086981) (lf 122610245099727)) (node (node (lf 2080579607) (lf 3375433) (lf 2080579607) (lf 2080579607)) (node (lf 12953460909) (lf 16644571256) (lf 12953460909) (lf 12953460909)) (lf 13758980293) (lf 7047241799)) (node (node (lf 10805813403) (lf 3162479) (lf 10805813403) (lf 10805813403)) (lf 66524279119897) (lf 121510330785989) (lf 17114718415))) (node (node (node (lf 1122437) (lf 2040001) (lf 1122437) (lf 1122437)) (node (lf 95119098552483) (lf 12080701492) (lf 95119098552483) (lf 95119098552483)) (lf 11732696719070832476190) (lf 68725987057749)) (node (node (lf 1204243) (lf 3408169) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 125354526933016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 47834058006599) (lf 53332689952801)) (node (node (lf 18143619768329) (lf 3277139) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824099) (lf 128657088397396) (lf 12550824099) (lf 12550824099)) (lf 14966989007) (lf 8121032745)) (node (node (lf 2080595991) (lf 3473785) (lf 2080595991) (lf 2080595991)) (lf 1116994424494424216) (lf 1540282755446358086) (lf 679987))) (node (node (node (lf 684626317392527492) (lf 3547567) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 2751782947) (lf 15301927012) (lf 2751782947) (lf 2751782947)) (lf 12953575585) (lf 123709890928845)) (node (node (lf 12013756563) (lf 3506485) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 138549740404776) (lf 12685025453) (lf 12685025453)) (lf 12101532530700077023300) (lf 827491)) (node (node (lf 7969714099905612644488) (lf 3440987) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916265447589) (lf 139652607492186) (lf 103916265447589) (lf 103916265447589)) (lf 1008921229322190992) (lf 7181459499)) (node (node (lf 8191210140627843104918) (lf 3473791) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 136903762043093) (lf 25233924152))) (node (node (node (lf 1417373) (lf 3326223) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678565896) (lf 12483436602) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 97322144410151951708749891) (lf 69825498701911)) (node (node (lf 86321931657363) (lf 3277117) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 116560715481146) (lf 11745452199) (lf 11745452199)) (lf 129206509461699) (lf 57731139264549)) (node (node (lf 120407194820755) (lf 3506533) (lf 120407194820755) (lf 120407194820755)) (lf 3422871575) (lf 14698602707) (lf 8389435469)) (node (node (lf 8265006124671490523280) (lf 12482723845) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68723570860061) (lf 51133398278171) (lf 16980353213)))) (node (node (node (node (lf 1204359) (lf 17114800353) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 16912449541) (lf 1351717) (lf 1351717)) (lf 9298023808194401697964) (lf 999919527894007962)) (node (node (lf 1695903) (lf 3211553) (lf 1695903) (lf 1695903)) (node (lf 10994736881380318609451) (lf 16912621692) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 117111747289283) (lf 140202699612319)) (node (node (lf 5838725143) (lf 3490121) (lf 5838725143) (lf 5838725143)) (node (lf 434227) (lf 14362001480) (lf 434227) (lf 434227)) (lf 14832738501) (lf 6644359207)) (node (node (lf 10805813397) (lf 3342703) (lf 10805813397) (lf 10805813397)) (lf 106115288703129) (lf 119311307415701) (lf 1144045712696787118))) (node (node (node (lf 1105927) (lf 3162371) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 1572999) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117039) (lf 68725718556749)) (node (node (lf 5570207763) (lf 3162411) (lf 5570207763) (lf 5570207763)) (node (lf 3020251173) (lf 139648178307096) (lf 3020251173) (lf 3020251173)) (lf 5839118407) (lf 12986944728738600452128)) (node (node (lf 10330428896601853558792) (lf 3424597) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538661834789) (lf 119861129461846) (lf 33538661834789) (lf 33538661834789)) (lf 14966972615) (lf 57731139051561)) (node (node (lf 6375596055) (lf 3219847) (lf 6375596055) (lf 6375596055)) (lf 34638710399003) (lf 12617996332616565440534) (lf 2023603))) (node (node (node (lf 630801) (lf 3227913) (lf 630801) (lf 630801)) (node (lf 319523) (lf 16644104312) (lf 319523) (lf 319523)) (lf 12953526433) (lf 139103053717661)) (node (node (lf 29138736029715) (lf 3424567) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 12080185396) (lf 3288719399) (lf 3288719399)) (lf 12101532530700077006856) (lf 876643)) (node (node (lf 7969822190145161560200) (lf 3293535) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 846777897163571364) (lf 138553498501216) (lf 846777897163571364) (lf 846777897163571364)) (lf 5704933443) (lf 131407411765419)) (node (node (lf 10625473221738958618640) (lf 1105925) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911211163) (lf 136903762043033) (lf 16712130777))) (node (node (node (lf 253969) (lf 3227925) (lf 253969) (lf 253969)) (node (lf 128104984289445) (lf 1187912) (lf 128104984289445) (lf 128104984289445)) (lf 13624729795) (lf 69825364451415)) (node (node (lf 117108525670547) (lf 3309887) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 125356808634426) (lf 16040452263) (lf 16040452263)) (lf 1053955576194228418) (lf 7047258181)) (node (node (lf 981871590655615122) (lf 3424615) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396146674166186006) (lf 14698569875) (lf 1957999)) (node (node (lf 3422855203) (lf 589829) (lf 3422855203) (lf 3422855203)) (lf 11658900734477227884572) (lf 12765561280206010400794) (lf 210015244632158))))) (node (node (node (node (node (lf 548869) (lf 17114783935) (lf 548869) (lf 548869)) (node (lf 87650737709102135901454371) (lf 14362386518) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665325) (lf 121510733439179)) (node (node (lf 385055) (lf 3277079) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 14630469649) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 105784551419033653416149022)) (node (node (lf 117110136348821) (lf 3490115) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783085) (lf 1572936) (lf 106114751783085) (lf 106114751783085)) (lf 5436448837) (lf 125909316706469)) (node (node (lf 6241361947) (lf 3391851) (lf 6241361947) (lf 6241361947)) (lf 3825639449) (lf 51132995510293) (lf 69826438324271))) (node (node (node (lf 1597603) (lf 2072825) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 1105937) (lf 29140078370853) (lf 29140078370853)) (lf 4228341807) (lf 53332555816989)) (node (node (lf 270353) (lf 3457315) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 102264782405656) (lf 129205167038635) (lf 129205167038635)) (lf 1026932878448541828) (lf 9371954918371161194654)) (node (node (lf 711652314142883974) (lf 3342667) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 417827) (lf 16643981384) (lf 417827) (lf 417827)) (lf 7449747535) (lf 1612349146718060582)) (node (node (lf 14832607389) (lf 3473779) (lf 14832607389) (lf 14832607389)) (lf 106115288604825) (lf 972894631594852500) (lf 1958065))) (node (node (node (lf 1122439) (lf 3260675) (lf 1122439) (lf 1122439)) (node (lf 125906229502117) (lf 14362001415) (lf 125906229502117) (lf 125906229502117)) (lf 1144019871287689390) (lf 139103322218715)) (node (node (lf 82814444134824463330082835) (lf 3178801) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009381) (lf 116559507521576) (lf 4094009381) (lf 4094009381)) (lf 117661570228358) (lf 123710025212065)) (node (node (lf 119307280507029) (lf 3408215) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363464596172608782356) (lf 138552827412566) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 53331750412361) (lf 136904835899561)) (node (node (lf 14966595743) (lf 3473789) (lf 14966595743) (lf 14966595743)) (lf 11584834534455803985946) (lf 9076798002144061571270) (lf 17114800375))) (node (node (node (lf 630829) (lf 3293453) (lf 630829) (lf 630829)) (node (lf 95668720124038) (lf 10200743953) (lf 95668720124038) (lf 95668720124038)) (lf 5570601027) (lf 9298167940976408625308)) (node (node (lf 29139004497941) (lf 3309881) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 125356405981236) (lf 7449468971) (lf 7449468971)) (lf 12175328519692063703115) (lf 15772459235)) (node (node (lf 10404368998033204142098) (lf 3440993) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228325427) (lf 139653278580836) (lf 4228325427) (lf 4228325427)) (lf 6107586627) (lf 129207784521898)) (node (node (lf 123705863954585) (lf 1187973) (lf 123705863954585) (lf 123705863954585)) (lf 846779546229620890) (lf 1117015867454570708) (lf 16712016057)))) (node (node (node (node (lf 286739) (lf 140204310257855) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 15033475168) (lf 15235063971) (lf 15235063971)) (lf 139100906021021) (lf 122610245066907)) (node (node (lf 1302673) (lf 3490073) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 15301640209) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042021443) (lf 123710025195679)) (node (node (lf 1237015) (lf 3342661) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 15033958496) (lf 12953460911) (lf 12953460911)) (lf 630853) (lf 1044961022799544484)) (node (node (lf 4093878293) (lf 3244397) (lf 4093878293) (lf 4093878293)) (lf 8120639513) (lf 12544200348022960848916) (lf 17114718443))) (node (node (node (lf 172037) (lf 2072769) (lf 172037) (lf 172037)) (node (lf 88253503491431971867082756) (lf 11274616839) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705567) (lf 68725718605901)) (node (node (lf 1319057) (lf 3227941) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 117657945423896) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 1843297)) (node (node (lf 1253401) (lf 3162451) (lf 1253401) (lf 1253401)) (node (lf 12550840499) (lf 119860995244116) (lf 12550840499) (lf 12550840499)) (lf 7449731143) (lf 7047258185)) (node (node (lf 2214846487) (lf 3408249) (lf 2214846487) (lf 2214846487)) (lf 864792845361676440) (lf 52232641470535) (lf 130857454665904))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 15033171975) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421881) (lf 121510733455517)) (node (node (lf 10403111059) (lf 3391797) (lf 10403111059) (lf 10403111059)) (node (lf 11611234469) (lf 125355600674856) (lf 11611234469) (lf 11611234469)) (lf 57729796874311) (lf 15101272225)) (node (node (lf 119307280490633) (lf 3539287) (lf 119307280490633) (lf 119307280490633)) (node (lf 101716973740197) (lf 128657491050586) (lf 101716973740197) (lf 101716973740197)) (lf 14027448525) (lf 7449960523)) (node (node (lf 12819095703) (lf 3383707) (lf 12819095703) (lf 12819095703)) (lf 105016045559979) (lf 9076798002144061472918) (lf 2039929))) (node (node (node (lf 1679505) (lf 3244303) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 12080021521) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 6644359235) (lf 69825498701915)) (node (node (lf 83417800140907063963435012) (lf 3522875) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 139650057355316) (lf 11879702699) (lf 11879702699)) (lf 129206375243971) (lf 15772442787)) (node (node (lf 120407060603027) (lf 3391845) (lf 120407060603027) (lf 120407060603027)) (node (lf 3825524759) (lf 138555109113976) (lf 3825524759) (lf 3825524759)) (lf 14698586323) (lf 7181475885)) (node (node (lf 8264866511433774596240) (lf 11275378728) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064504349) (lf 1117015867454554264) (lf 2072701)))) (node (node (node (node (lf 1204357) (lf 2089213) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 15704563818) (lf 12013887651) (lf 12013887651)) (lf 139100905971885) (lf 999920078253867162)) (node (node (lf 1433735) (lf 3244315) (lf 1433735) (lf 1433735)) (node (lf 58827831861283) (lf 16643981329) (lf 58827831861283) (lf 58827831861283)) (lf 97926090784102505085681668) (lf 140202699612375)) (node (node (lf 47830836387863) (lf 3408201) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953460905) (lf 16913006716) (lf 12953460905) (lf 12953460905)) (lf 14832738507) (lf 7449944103)) (node (node (lf 10537361557) (lf 3244399) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 121510330785941) (lf 17114718383))) (node (node (node (lf 1220741) (lf 16711950529) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 12482723847) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405487) (lf 53332555767837)) (node (node (lf 1543675923) (lf 3424553) (lf 1543675923) (lf 1543675923)) (node (lf 1053944578930204834) (lf 128653061865496) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5302198343) (lf 53332555735073)) (node (node (lf 31338296188951) (lf 3342675) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550824083) (lf 136353669906516) (lf 12550824083) (lf 12550824083)) (lf 13893198023) (lf 7047028777)) (node (node (lf 4228112411) (lf 3506553) (lf 4228112411) (lf 4228112411)) (lf 1116998273120665752) (lf 1540282755446358038) (lf 203416228479026))) (node (node (node (lf 756683911430455428) (lf 3383707) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2751782947) (lf 15704342535) (lf 2751782947) (lf 2751782947)) (lf 12953559225) (lf 139103322218709)) (node (node (lf 14161240211) (lf 3522869) (lf 14161240211) (lf 14161240211)) (node (lf 12684992677) (lf 139649252048936) (lf 12684992677) (lf 12684992677)) (lf 12101424440460528091144) (lf 7181475939)) (node (node (lf 7969822190145161576596) (lf 3490139) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447573) (lf 125359358771296) (lf 103916265447573) (lf 103916265447573)) (lf 1728595) (lf 61030076801067)) (node (node (lf 1318945) (lf 3506559) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 119311441764505) (lf 206716307046456))) (node (node (node (lf 1679517) (lf 3522835) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 1572881) (lf 128104447402149) (lf 128104447402149)) (lf 13356277955) (lf 53332690001951)) (node (node (lf 99516071190675) (lf 3309885) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 117660227125306) (lf 12819226795) (lf 12819226795)) (lf 129207314800843) (lf 6778806341)) (node (node (lf 120409073901723) (lf 3539301) (lf 120409073901723) (lf 120409073901723)) (lf 4228177943) (lf 14430134467) (lf 8389435437)) (node (node (lf 1335331) (lf 12483338298) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 12765570287955625001034) (lf 16980345020)))) (node (node (node (node (lf 1335431) (lf 17114800321) (lf 1335431) (lf 1335431)) (node (lf 24741763391523) (lf 16912523388) (lf 24741763391523) (lf 24741763391523)) (lf 9298023808194401697948) (lf 1810525)) (node (node (lf 1695919) (lf 3277089) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 17046683665) (lf 102816082665643) (lf 102816082665643)) (lf 125907840311491) (lf 140202699579599)) (node (node (lf 84023517438318590189256710) (lf 3162443) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 14630469704) (lf 3959857203) (lf 3959857203)) (lf 990906280989769924) (lf 7449665575)) (node (node (lf 12684894365) (lf 3482023) (lf 12684894365) (lf 12684894365)) (lf 136902151184565) (lf 121510330671253) (lf 1958121))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 589831) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117023) (lf 68725718556701)) (node (node (lf 1812127763) (lf 3195179) (lf 1812127763) (lf 1812127763)) (node (lf 4094009387) (lf 98967321215016) (lf 4094009387) (lf 4094009387)) (lf 98530627489893313900199942) (lf 1585320401457250336)) (node (node (lf 10330428900450345598984) (lf 3473749) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33538661834773) (lf 123159664394326) (lf 33538661834773) (lf 33538661834773)) (lf 16040714439) (lf 66527500509225)) (node (node (lf 6375858207) (lf 3375485) (lf 6375858207) (lf 6375858207)) (lf 33539064487963) (lf 135804653084887) (lf 1859795))) (node (node (node (lf 237573) (lf 3178765) (lf 237573) (lf 237573)) (node (lf 385063) (lf 16912449543) (lf 385063) (lf 385063)) (lf 7121298999747529801888) (lf 9298167940976811344076)) (node (node (lf 46730922074131) (lf 3473719) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 116560312827956) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 811075)) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (node (lf 846777897163571348) (lf 139653010145376) (lf 846777897163571348) (lf 846777897163571348)) (lf 5704933395) (lf 129207851638955)) (node (node (lf 10625756950164884652048) (lf 1089543) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 102816351084699) (lf 136904298930389) (lf 16712130745))) (node (node (node (lf 385041) (lf 3277077) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 14227767313) (lf 128105521160357) (lf 128105521160357)) (lf 15235342531) (lf 69825364451407)) (node (node (lf 117110136283283) (lf 3350935) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 128655343566906) (lf 16040583343) (lf 16040583343)) (lf 1679437) (lf 7047258149)) (node (node (lf 1286173) (lf 3457383) (lf 1286173) (lf 1286173)) (lf 1396149973103722518) (lf 1744981) (lf 8523735147)) (node (node (lf 6644080675) (lf 1089608) (lf 6644080675) (lf 6644080675)) (lf 106115557187765) (lf 12765570287405265141786) (lf 210015244632126))))) (node (node (node (node (node (lf 155655) (lf 17114718431) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 14630469637) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 121510733439131)) (node (node (lf 647199) (lf 3375385) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 14630920282) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734143692867) (lf 123710025195735)) (node (node (lf 6641530511650192507012) (lf 3178821) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 14228652116) (lf 11879702701) (lf 11879702701)) (lf 6241787981) (lf 128108474179749)) (node (node (lf 2214830101) (lf 3457387) (lf 2214830101) (lf 2214830101)) (lf 8120639541) (lf 1531274456545771588) (lf 8523735119))) (node (node (node (lf 873787397950718084) (lf 16980582625) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357437477) (lf 1187975) (lf 55528357437477) (lf 55528357437477)) (lf 4228341791) (lf 51133398294605)) (node (node (lf 401425) (lf 3522851) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 12886147096) (lf 102816082649251) (lf 102816082649251)) (lf 1026937276495052932) (lf 9371954918371161129118)) (node (node (lf 963853893275631750) (lf 3178833) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 417811) (lf 16912449608) (lf 417811) (lf 417811)) (lf 6375989323) (lf 1612349146315407398)) (node (node (lf 8117414157133615939732) (lf 3506547) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184553) (lf 990909030104334484) (lf 1908945))) (node (node (node (lf 1237127) (lf 3326211) (lf 1237127) (lf 1237127)) (node (lf 6641602578041397330052) (lf 14362402902) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019871287689374) (lf 123709890977949)) (node (node (lf 10134659219) (lf 3211569) (lf 10134659219) (lf 10134659219)) (node (lf 368677) (lf 117659019165736) (lf 368677) (lf 368677)) (lf 44535120453701) (lf 15101321433)) (node (node (lf 119307817394327) (lf 3424599) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363446580124630417428) (lf 139652339056726) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 53331750395977) (lf 16712016041)) (node (node (lf 10671579287) (lf 3506557) (lf 10671579287) (lf 10671579287)) (lf 11584825526706189451290) (lf 8191327264458147414166) (lf 16712130775))) (node (node (node (lf 9887797121271134814212) (lf 3326221) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 10201735192) (lf 1384489) (lf 1384489)) (lf 6644342851) (lf 1826911)) (node (node (lf 46731190542357) (lf 3359035) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 128654940913716) (lf 4228243495) (lf 4228243495)) (lf 120410416455883) (lf 15369789635)) (node (node (lf 102815008792731) (lf 3490145) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825623063) (lf 136355146301546) (lf 3825623063) (lf 3825623063)) (lf 6107586579) (lf 1071985919098699946)) (node (node (lf 106113677893785) (lf 10200743941) (lf 106113677893785) (lf 106113677893785)) (lf 855786745484361882) (lf 1008925627905638552) (lf 16711884985)))) (node (node (node (node (lf 548883) (lf 140203773386943) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 15301640197) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 122610245001371)) (node (node (lf 1433745) (lf 3522841) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 15302008932) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734412161093) (lf 140202833862871)) (node (node (lf 1677910035) (lf 3227975) (lf 1677910035) (lf 1677910035)) (node (lf 106114751766697) (lf 15302393956) (lf 106114751766697) (lf 106114751766697)) (lf 761933) (lf 125909249589412)) (node (node (lf 6241361941) (lf 3309933) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 1531274456545656852) (lf 16040943823))) (node (node (node (lf 303109) (lf 16980385985) (lf 303109) (lf 303109)) (node (lf 88255274378863047984037892) (lf 11275395112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341871) (lf 68725718605853)) (node (node (lf 1450129) (lf 3309861) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 119856968712216) (lf 837765199746654370) (lf 837765199746654370)) (lf 47833655337027) (lf 53332690051153)) (node (node (lf 18143619768341) (lf 3195219) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148170915) (lf 123159530176596) (lf 12148170915) (lf 12148170915)) (lf 7449862223) (lf 7047258153)) (node (node (lf 4228128799) (lf 3424633) (lf 4228128799) (lf 4228128799)) (lf 1116998273120764072) (lf 52232641470487) (lf 811091))) (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113757855876) (lf 15033491552) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12953575613) (lf 139103053766861)) (node (node (lf 12013723795) (lf 3424565) (lf 12013723795) (lf 12013723795)) (node (lf 12684992683) (lf 128654135607336) (lf 12684992683) (lf 12684992683)) (lf 44535120453641) (lf 8302034753247350751392)) (node (node (lf 119309428007061) (lf 3359067) (lf 119309428007061) (lf 119309428007061)) (node (lf 101716973740181) (lf 136354072559706) (lf 101716973740181) (lf 101716973740181)) (lf 15101206735) (lf 7449960491)) (node (node (lf 14966579351) (lf 3408255) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 9076798001593970114710) (lf 25233924200))) (node (node (node (lf 1286277) (lf 3260687) (lf 1286277) (lf 1286277)) (node (lf 89464347826474012186542088) (lf 12080783412) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5570650179) (lf 53332690034719)) (node (node (lf 83418980732527781374738436) (lf 3178813) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 12886425658) (lf 12819243183) (lf 12819243183)) (lf 129207314784459) (lf 1053967672365564066)) (node (node (lf 120409073885339) (lf 3424613) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228276263) (lf 139654620758136) (lf 4228276263) (lf 4228276263)) (lf 14295916739) (lf 8389484621)) (node (node (lf 8265006124671624773776) (lf 12080021509) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860085) (lf 1794139) (lf 8389369917)))) (node (node (node (node (lf 1335429) (lf 17114833089) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 16643981317) (lf 15235113123) (lf 15235113123)) (lf 139100905971869) (lf 999920078253801626)) (node (node (lf 1695879) (lf 3277083) (lf 1695879) (lf 1695879)) (node (lf 10994520702001000833058) (lf 16644186232) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681079912863791333380) (lf 122610245099679)) (node (node (lf 5838675991) (lf 3424585) (lf 5838675991) (lf 5838675991)) (node (lf 7084346957107568115856) (lf 17047224446) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14027432133) (lf 7449894983)) (node (node (lf 12684861595) (lf 3285391) (lf 12684861595) (lf 12684861595)) (lf 11511308765289616048152) (lf 121510599237829) (lf 140203773485263))) (node (node (node (lf 1351813) (lf 1843393) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 12483354682) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405471) (lf 68725987057741)) (node (node (lf 1812111379) (lf 3457321) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 136349643374616) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5839069255) (lf 1585320401457348688)) (node (node (lf 18143619751945) (lf 3375445) (lf 18143619751945) (lf 18143619751945)) (node (lf 837768498751226002) (lf 138552693194836) (lf 837768498751226002) (lf 837768498751226002)) (lf 14966972619) (lf 66527500738633)) (node (node (lf 6375596059) (lf 3539321) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 1540278906820018198) (lf 2023651))) (node (node (node (lf 237585) (lf 3178761) (lf 237585) (lf 237585)) (node (lf 3154452519) (lf 15704580202) (lf 3154452519) (lf 3154452519)) (lf 106115557105825) (lf 123709890928797)) (node (node (lf 7748434236364146507923) (lf 3359031) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846773498580123812) (lf 102266661453876) (lf 846773498580123812) (lf 846773498580123812)) (lf 12101532526851584983048) (lf 6778806339)) (node (node (lf 7969822186296669536392) (lf 3277149) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973625493) (lf 128657893703776) (lf 101716973625493) (lf 101716973625493)) (lf 5839167571) (lf 13355938164155175485482)) (node (node (lf 53328528793625) (lf 3539327) (lf 53328528793625) (lf 53328528793625)) (lf 105015911276715) (lf 136904298930391) (lf 206716307046456))) (node (node (node (lf 1679533) (lf 3178773) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 1573009) (lf 128105521160359) (lf 128105521160359)) (lf 13624713411) (lf 69825498701903)) (node (node (lf 117108257235091) (lf 3162431) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 119859250413626) (lf 16040452267) (lf 16040452267)) (lf 129207314768067) (lf 6778806309)) (node (node (lf 120409073868947) (lf 3359079) (lf 120409073868947) (lf 120409073868947)) (lf 1396149973103820838) (lf 14430134419) (lf 1639368545190641708)) (node (node (lf 2617548835) (lf 1572869) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 12765570287955625000986) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 2089185) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 17046683653) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401632412) (lf 53332555817045)) (node (node (lf 927837191354318982) (lf 3359011) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 17046839422) (lf 129204361732267) (lf 129204361732267)) (lf 125908377182403) (lf 140202699579551)) (node (node (lf 87421443301523) (lf 3195211) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187619) (lf 15033172040) (lf 3557187619) (lf 3557187619)) (lf 1695823) (lf 1612349146718289990)) (node (node (lf 14832378013) (lf 3359091) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 990910679573217476) (lf 16040927441))) (node (node (node (lf 188423) (lf 3195139) (lf 188423) (lf 188423)) (node (lf 99517413531813) (lf 1105992) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866543) (lf 105180088500219139439820828)) (node (node (lf 5570224147) (lf 3244331) (lf 5570224147) (lf 5570224147)) (node (lf 368683) (lf 102265856147496) (lf 368683) (lf 368683)) (lf 118211393151171) (lf 1585320401323032608)) (node (node (lf 10330428900450345582600) (lf 3490133) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 29140480991253) (lf 125358687682646) (lf 29140480991253) (lf 29140480991253)) (lf 16040845519) (lf 13282196222757233557544)) (node (node (lf 10805829787) (lf 3391869) (lf 10805829787) (lf 10805829787)) (lf 94902964506261946789871642) (lf 122610110881943) (lf 1859763))) (node (node (node (lf 368645) (lf 3195149) (lf 368645) (lf 368645)) (node (lf 96218610196643) (lf 16912539772) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 9298167940976811344028)) (node (node (lf 29139004465171) (lf 3506487) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449485359) (lf 117659824472116) (lf 7449485359) (lf 7449485359)) (lf 58829979639883) (lf 811043)) (node (node (lf 50031738724379) (lf 3342687) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 128658162139236) (lf 828761849185206420) (lf 828761849185206420)) (lf 6107619411) (lf 130857656139978)) (node (node (lf 106113677910173) (lf 139269) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844221098) (lf 123709622493337) (lf 136905775456473))) (node (node (node (lf 647185) (lf 3162391) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 14228267092) (lf 128104447385737) (lf 128104447385737)) (lf 14161633475) (lf 69825364451359)) (node (node (lf 99516339658901) (lf 3547567) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 136351925076026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436448843) (lf 13134550210374361710628)) (node (node (lf 2214830107) (lf 3506535) (lf 2214830107) (lf 2214830107)) (lf 1396149972701069334) (lf 51132995625029) (lf 7449960527)) (node (node (lf 2886000675) (lf 14227767301) (lf 2886000675) (lf 2886000675)) (lf 106115557187757) (lf 122610379350227) (lf 210015244501054))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x33563d9858a99a711d42604cd18f0e1fea667c31b068d277e018802d13bd333620487f4917305dc1f3485390a622e245ac9b11169332e61b896a99932e243f84cc7939621544b586fe92e325c45fd4001822e0002662c07909421c3a612c031005e3092661c7cf0e521cac62f8a0e97132e244674cc1971224ea65fc6d30e3d32f6369872299771da45074cb98ce61ffa26ac4d513f532de39889fa996b30dc4b04cb385f2027a658c84d12c9329e49f87f110a2271a38dc6230d710006501871b13ee00041b58ca6995f19dc35e8cad8a4a1fea655c8ef07f5329e016802b1066329c50b4ca993822332649c7310fa9277e2c58c0b0aaa281c4b6c6870b9122c64e0896c91132e6c45840018e3606cc016802b11120db409f8887111a215442889cb136a32a45058001143e2074649400180ba277c00089d90ffe1ff433b866d05d23252654c8351925222638d810d005a00ac4448a1f103a285c1c68ca78fa604fc652c9b5193325a4446488991120e344198a16911300c4016802b027e221c444888d10aa212c42888d7139624e44da8c9899471f1c5f94ca18efa1c9a64fc84d135d22464dc8890993b07442244c9b8ffe14bc3fe4c998ffe0ddc3e986670f66285c2c587c717e627fa64bc32d07c13256045816510d6224e4dd889299271f4c50b471b822e1c6a648cc390ffd323e2d9852d0ff5323642a89cb0ffd322e20483e099130d643874c87806200b46414c85894201e2641c5570b153206468826f18ff213c45b4c758d26316627a861a9763126c2cf471b8e362ec409a81b306e23162638c6330b1d31664fb842302ba01744ef802f005a00044ec881d143e10a421789f302c62244449883d1082226443581dd01161e1c33b8b9513de0d1c465885513961fea5d8c71b140604d450b810d036627dc211815d005e00b41b88bb10f92287c21489f3172a31625d8ca17005e00b462c89f7142e108c0ae8c711762287c2148c7e9763108c0ea815d1762281c63a83bb18ff2e544f94bb193c2276c2b986950c2a186c2e781d3102211ec28a8535176213ea63ec7d518f71fc463cc9ad18ef27044df4c75902e1f4c50d89ad0c4631ce42589bf0fe131c64fb805d13be000450581dd113220f444881630852208c50f471b8e36313a605c031005a302a637c56b0b9531b65cd88ca98d710e45ca4c698e8e3102617c84b12f11c6e38d8135185d319e33687fe98cb199c2e44c2f985e27ac608cc11005e00ac603cc0704dd318e608826e98c31a5c2e74c5b93be27643e989ab10aa272c3ff87fd0a5e316a617cc6106321ec418d832313de27cc4fb839907fa30bc507824306b530be3958c2e98c30ddc60fcc1f11ad317e121870a98bb15b4320861498b71e2404548d590a6235261ec7430e151c6e38d8259026a0dcc61e8c4e98a7314c49c4c3d93d61ca4128802f005a1cac50789f7062a30f462cc9ef18af0d1c62ac8cd18a7212c628c9ad0fa51c6e12c813506e61c6c627cc47142d3136428893e92e3162c49ec971133a24f2625c93f189325a44694c47906627da622c3150519310e4e0893898830e843f54c3f9796234238dc12d0e3530f61cc8c3b84860a1a61cc9ab186f27344e5471b93ee27ac12889e113b600bc01680290e361f544d6884b119a0d1c4f78399186a283c1218053051530d63698c2e8e3727ac018802b0faa26cc427891913f6135c38d8c2f0e86283a619c7d70e3e30c64bb89aa985f00c401786ff17c61f52616c7bf06b530ae34a85ce9853188c3f84c27896a1c7a612c6d30dfd308e48c899d136530864e58c1f90aa26ac3e94c1d8782306e42a88e698330c7460bc02f005a0d1a603cc07116d246e428891a982b12ec2d9852f0e3d304e4a389b113a1304639e89fa921f26a44874c0f8db61ed2606c4b709ad302e2ac858a98132464603c84f13661f52602c85513561f52601c7d517c32f844664c01811621a441e88c5060123064cb88c097ff0c741f7834297fb0c6c1c18259068e1c8c4658977939a25da5fdc4910dfd2fe60d286610a2a1d925fbc4a10b360d842088bf5881e01e25f9c56b0ba617225f8c2ad0ecd2fbe27b82ad004d2fb615383e697d716d408b8ab097d31f041e9861497cf0a741f14be58dd21f0a5f1c96d17c327044d64bdf823604645c74bdd91ba2f6e4ce897c97b303642c44bd7819e1f0a5eac7c908821a7c4084bd381b20d1a5e8c1a507c12f3e1f081d10c292f360bb86149797213c4b84bc9822e0de25e3c4910b0d2f1612c8376978716d42c48bbb9776250a5e0c84b119a0d125dfc7b70ebd2ef607185889777215449b4bb98e1e1c243a28246973f004c1158b9e976f193c03c4bb586660cd40134bb38f1a1d825d8c7990f2e027a5d7c86b175b019c5d5c84110bd20ee41d801297531bac27b8764974f1d9c5d2c6eb0dda009a5d1c0eb1743004c5cfc067107626e442e4b9d86ee26ac5cdc9cd11ad2e6643489b9124d2e5e27a86990c252e5619683fd07c12e4e21487fc9723124458f4b8f84b609745c6c013011620fc4dd886a971721ac0454b89909a270a5c3c99f139a26aa5c2c47908ee1d7a5c1c3431703086c3874b7f893e1c3a5bec7c10ade15c4081802716f708d41af4b79820616925bbcb7516ee0e2c1218ac096ef0e041ad8b75870e2b625b9c035019206540bc808d00f1) (ReplayFast.packedGroup 6 0x29bc5338da18baa367e081815a9b3b33843f84d9b8e6e29ea6ccccef0ff5365e3318091011a192c32a86a69b2b1b6c38f4bf18dda2fc26c9c31b068536462568d569b1703646c54d8f81fa0d826c6c3af02060ed26c5c4850b4936265e187c28d1f01b434a80690d1e205433046639a9a198a6c3c75907cd36163be87fa9b071dec3fd4d8199621f3a6bfc0e9068d35f63698d7b84b21c826bcc855133e0c6c3da4c2f84b21ed43908c2f134135de1bb8d7593a2236e4d888da9ae727444bdc9b112f535ae1148343187e2fea6adc9d5189a161a629c0e90d83314c2c446638d8201b403486650d0e198a360c091011a356c36086a89ab701b40348d5b0cca1a2c3314d69929625a446f4d5b902e29da5e1c02100461bba5ddc9451382268249cc557096e12442d98bbb0b0d1b063608a7f150635a454b8bc30aae199c30e8a771272299c1c687d31ab626aa49cc0ad015605640a983a5070203645358d511272212c4d68d6b0fa935b63e989df1aa132c665889ae9ad30244046806d00d21b0c35488130cc9359e1f487f09abb250c42a89610d7134d62ab8d5c9787043453f8a830aae199c30e80ad015635a45378bc3152e16d46b3894301b203a442a8a67135634d40ad4bc394fe18743338d6914de043454185571ada299c0748bc29adb02b4055808d144e04ac063815b075229da6b4c0ad015602345138d691ada2a5c0948d718746056a6b6c10d1506155c05680ab011a289c2da894310aa26ac094815b07020e7c6b64d6f872a358a6b6c7d514d635ae39e8a7a9ad3043454180d91acf155c5e14d6598ae26aa6b1c73d0fa935862ab8d549abf0c6c1a2484d909a252a6aec0e91aa224dc6adc11710aa250c2da4d598aae161a6abc77b0e3d355608b85b4996f1cdc65b8bfa9aa70fa43fa4d518aae16225c3c7b5170e1f526a7ca9b1a9b20b453b4d4b89f6186a6a4c0c70b9d30ae3e48c2a9a8f12dc6a2c77d0e3d350e33987fa9a8321544cf8d269a7f0c8c1bc4d3d8e561f3a69dc4b70e4534e639487ce9a6f1df43904d3587021f4a699c561107534c633386129a5f20b454d4d2d84b21c8a695c55b0aba2e82694ca2313c2028406e80e71741349e19187b49a4b1dec3d6483f937620fa5d7cbaf0115348e08b85b69a43045c1bd4d1f86360de268ec7570a06138268dc85513561f3a68cc0e50689345e3968a7a990703a46414d1594462784050810f02262e3a689c85d00cd344663c87d29a0f341c5494d0f81d2162241ec3930fa520ee41e883a9a1b12dc2d94d0b8f9e03a4684c9b5189a1622683c769151d31d62b98c74923b26e448e441d88ee144c254441b883a01cc20d4d058ada1852681c7f1137a21544e58b929a03033c0924cff8a2e1c2267ec51b094533ee28d84a899f31cd44fe4cf7871e33ce026813e99e31cb43978ac299db19b45a74bb78ca22eda637c5d518dd330e12c8c06996f2f8c3e74b7d846e213e374870a8d8b313c3628ced189e1b146798c4f109e27fc5be8a03190e24e442589ad196e1f3a5becc4f109e27fc00089e7198617644fd8a0b0e622df43e74cc3989e213c4ff810d006200b467885cb0aaa1ef42c58939109626b46614cf193f612b43988cf099df274464f87ce909f27ec6278cef109e280a678c031005633c267ac99d123133ce1c389ee909f3034398884e99df33cc67789ee99e71b141c38c4e99e3135c427c919109e26cc3e74cef821a00044f385d50ad6172c2e4853b13b6040c66985a499db0e2c4f546c5989e1b1444689ee99d721446434ce9804e127c3844ce3847a1c2a362c6c5189e338c3e989b3109e246460689fa99cf10a465c4cbb9976284a606c03100561cc46064ce38002279c50185d90baa282c4ff8c4f0fa62df64d6884b1272017c67249df988626b2428c93f109b1f4442889b48d8b338c627800113ce04344f089db00521f4c4d689af1096213449c89bf12ca1b1464389ff0206055c0aa805516fa16942d1861d0a36067c03c823f06c60fa420a87f114351b160868031005a280c36289ff13be163c505863319cb286c41689f68d8b00044f3810d020615ac0aa85a30b92075430e86c50cce1ae45054ce38002279c1cd89f699c330dc4de4cdf90aa272c65c4cad8ce632e462dcc130b65251e4d8894698af27344a14c478e521d0461e4001822e000261ecc25141d30461218c3c91e326ec47848e7896e1c7a45bc6e50f8500060008c47142e0e4c446c02f005a0c6c62b484184861d0c359c6e50e1513562918cac8003280c4fb8001105a286a000c9f70002208450f405f806200b4638405d865a0ff41ad4001805600b46238a17071a1f4c4da8851111a04fc4fb811313de000426a87bb00ba0dd42148c1113e627ac1fe839906b632dc1218c35141d01763e989ad109626fc4d588551396239c4fb805f00ba000c3fe87ff18b61e243be886910d620f4420883711de22f450582990d621fc41fc8323079113564fb84d5106e282a26ac02b005a311c50b838d0fa626d4428888d027e07544d9884f123222dc4d588551396043426a87ff08460dd421489f307fa318c35989ea98c70e6418a845c8d6700bc0158c6289ab00c401586670d6619b450385730b9e12b426a487392be2126045884910e533761f783c299b7157c33485f699b31efc3b04cd782ee186a4b6c57312d9)) (q (ReplayFast.packedGroup 6 0xc545218a7f14020ff41968c631ca62cc43b48b3319b239645ca82a5055a0aac0f1809f1c861d7c5d280c906b9039607283f706893a3e2178bae9d1b063c1a24e8b9aaa1ecc1bd486580ce25744324e898c462cb2743ce5315b93a1618d8117070a0dec6b485b89d0704341bd4e8188d61c7a73fc6d3166120fe41f80129757019c5d588c699b333641ef490b9352242a73ec2dd05b60dda73dc2ab07bd39e61f48e7781b20d1273ac9291ce726ec4844e71819206540854e6f84120932108c211041e0f7a736c7bf0dca1ba415883de9cd70b341ef4e698ef62042733c3e306660ac2732c7691665398e12d86df0e4139862a48b999732022a72fc2a507c539763368d989cb70ab41ef45c78f72171a72cc3e11c9e117272bc32d07bd39563e387ea9ca7090c02e4df3866a37ca728c6951021393e0df819303d939360ea86bc9c8b391438f4e4b89e61d7a724c4f30905391e2af8b2c9c8b1ebc2db4e4389d213cc03c8027080205ac1f04d8987fa117206ac0d51b112fce19184290785111e0e681d117e5111622380990889390639884b70f9e35942dc4e159386259431c8e150fe138fe21886830ffd38f65f083429c77196c32c80789c7301d403b84189c6f1cac3e88c310e4538d61af835b03420422386c0390e1938ce18c87c29c6326843da4e2f898e1ada716c491163938ae3a08b0e9c5308dc3854cb3809232ca5e3c559178d389e3a087109c4b0b4c20c4e238ad6174c2d14d2794b6027a23fc6150c2e11fc27d4bbb9a4e2eec6aa4e21937221a270fc47709f538763da8bbb0b65386e01a80390b4d264e4dc89929c33212c54b8a8f1b36212c54b8ddd10aa192c53f85570c3a375468dc49114f5250e68d89429c2f0c741a1493d8b0e24f437f4e1397ba0dda706c2590e49381e30287c29b670ab43b24cc19982161a49dc9b1127536c627b875e92df26c44b7488b9362222a4bece0713a521564be88549aaf1d7430d4d4d8f66162248bc9b1122d25f65418d4d12f933a62568d5697df1e743af4bb5884636ca4bece0d1b562a7c54d8ddd0ae6198c03489e5144e01b430e8bef084610a453b8a73106e2a2c3328dc90fa226b44d989af138226744d889bf12fa25943f883e919d2385c5478bb51c261b4436d87c31b622a4a5dac08f00d62794513877b0efa2a4c3728bb49c2f0b241f4842914e629dc21784310846288c05089e10da61dcc70987870ff2022c43589bb10be019c70ac1890d71384e05780ad08ba1c8438f8259095a29ac2e783a51be933a66ee80af015a02ac047806b13ca289c3db87bb07c20f7c304817719d22a3c369876915261d7c156877b0f3a0994390825914d6318c126828899d32a7c04789e5144e0244709879b0f3a0ab46744e13816202bc3d6875f0e862a4c5358e0f8db61df46bd4e0d80d201b46d18e1097df38340868a9b00d201b47078bef1c23376c3324bef8f6e36ac54f8ddd0ae6198c51380910c3a37243e889ad135e27044d889bf13a21fc43fe83e90ef61df4549875f0ec2182427b8bef0b3213042e34bef89ee1eec4f28a2701ae2fbc0138a73041236b41b08a6e9c1f36ac54f8ddd0ae6198c047806b13ca289c04885cf0fa626bc4d884c113a211f43fe877b0efa2ed45494e0d9c1a29dc6d58a9f153637742b9808f00d601a44f28a2700da187441b86651b4637243e889ad135e26ac4e089b1139a26fc4e888d70fe21ff41be837907d21dec3be825906320c6c5498a6b14de0e645da835d01fa2e92706cddb0f761edc6d58a9f15361f346ee806913ca289c036861d0cca20e46d187d3135a26bc4d589c1136227344df89d111ae1fc43fe837d06f20fa43bd877d04b20c6c1918a9314d629bc539875f0ec20e645f780fd06b9382e4d789b113a21ff2470c8ff11c138263728708976b1f0c3af876109ee08545da4e0797b61c7a702c6e504861c3a701c75d07cd380612182849bff02340348dfd81a605e26fdc0e90b1d355e6ab875e9bf312442c74df78ed22a4a6fac08d144e04946808df3819a0f826f8c4b70b661c7c6f7cbdb129137b661c87fa9bb337643ff4deb866e1f0a6f4c77d1525379e6b987fa9bcb0fa463d4de3936601344ce891909ad37863bd87fc9bbf0cb445b4ddd80d201b46a686611bb720dc53b4dd998721f426ebc4dd0ebd2ed65da82ae9bab1f3c6e9c9df0b0d37463e485c49b9f0cc43e14dcd936226bc6e5c7cf1b931cc453d4c498ad6171249fc93f18920d126e3c3750e4921b6436808a9b8b12dc2db4dc398f21f3a6e0c5b31b7f12dc53d4dbd8abe19a46aa4dbb8e8629aa6dcc08b10de265c44e81da996b32d435c4c05980a235a4b3c96912cd36de01181771a9536c66d88bb49b6b13e43af4db3821a0de26d8c7c109ee186c1ee8ba89b5f1efc3af4dad87de1fc2331c6631b57208453b4da98ebe1efc1f04da79a721eb2355c1170d1f09641bd46638d1e198c048808d0d5219043554d979ae61c924e5c6d31a591a3e3478855952e212e4198a768d1f1a3c048808d0d861a9c30186011b2e2a7c33186670f9a20e46d1884b08a211543e9808f00d626ac42a89cb0ff61ffc3bd842914e60f841f187bf06661d7c158484b8cc6368c3478d9715362a7c333861d0fa602bc05689ab135a215442589cb137e1ffc3f88da588460fa422e4da3815a02ac1c08387071a) (ReplayFast.packedGroup 6 0x256a4aac9e312a9011601980448077277401d48fd805223f204fc0371cdd0156019805480a700cc029405181460142027c0a3009d014601e8050809f00f4027401f803e027a00ec01d013d006e00d809e804f291c01349bb9486009a4dcca3b004d26c652f80269353293c01349a794b6009a4d2ca63004d268e52b8026933f28fc013499d9466009a4cbca2b004d262e5298026930728bc0134969946e009a4aeca4b004d256e513802692ab28940134095812a009a049c093004d012e0258026809301240134045808a009a01dc03b004d23f64ed8026812f025c0134047808e009a033c8fd00cd004e47e801281172574045495192ba256a431c99710c5211e4cb8846908b265c4224923932e248a451c9a91145210e4d48842929f26a44c148ad935222b2441c9a9110521ee4d4887a90b726a442d4901937624024a5c9bb1315247e4dd891e917b26ec45e48ab937622aa43cc9bb10f1229e4dc88a691ef26e447b48bb937222ea43fc9b910fd24b64d8892c90e326c44384935938238c2239c9c108e521d64e08874926727044a848e9938223a2482c9cd1209227e4e6889e90cf273443348ff939a253a437c8ff10dd031647f80c491db23fc476488f91fe223a450c969114124c64b48954925f25a44a54205933a08123dac9a70f6924b64d187b4920b267c3da4903934a1ed22b4c9330ad124064978568914f24b42b448a5926a15a2451c9310ad111ce481847291432414239489f920211ca102c8a5040921d6450820490e3228c102486f914e0812433c89f0409031643a80c4811721c4045486390de022a033c86700cd21864308066908f218c0334013908e004a422c8450025210e421801297ef00e45fb4d6b8e7635aa5efc03f17bd2e3e0208b8e9d5b1f4c5ac40d581a603526dbc57b1b6d38de3698e369d2f1b9474b4ca18db63282645c32d191522361c3888c823b00fc08e4301814e0c020edc0a503b5077605281dc81df00b407740f1805a03c2118c02f046108b6017822c845f00bc11744bd808612f224bc031092d1256018849480a300ac028404f8056013a2a5c0a90a951526054854881db00b40764e6f859a39ba223c7c7088d3a9e1ce805c9ca70e647294cd38096334a67ec03919f933ee01c8cfa9a03011c68044c38096130a262c04b0989130602584c0894f00e42534055808a01522a9c0b10aa5041e01a8106821300d4084410b806a042a18bc0af062d07c605681f083e702b40f94053808a014a0f6c0ad03d9049602381248253011c0944127808e049a131c04904c504ae023812a894700e4251424f806e093a0f7c0ad03dd0986024826084cb012413244a9807212a2252c039094912ae01c84aa849b00dc1264249806e0922125c0370495091e01b82469c9f02b47274e71806a39c270fc5131c3d107601c841c9d0f1d143f54ba7834a19944d7c0770841217642e8439167220cc59a8a4314fe10d421b809f106e2cbc5d389d1136226bc7538e86974f108c3fe877b0efa2e9c5994e879d0e1f4a755c4f50c25303e27a8764934327044d08c0e9d5313d43af4ea79a7a2cd25d3c4231486280465c87ff165619b45d34e879d0e2cc25d3cb2d09ea31d41ed8177174d3a964e889b1135e34f2751c3851791217658c885d0e6220cc59a4987933a261a750c42f0ff93a7e64f87d29d3b09041474e9b9842350a743c381070e3a1a467c9b1119d2616120870a90d727044c2485f9d2a1e0c045886b1376217c3b8876f00cd3a6614e82fe9d2f1d7c28987089c8b072c1f04e21854a0f7a4dfc18f0fe12466710808a921313a43af48d7896e3912466c51b0e1d21a625b8d9490bb20cc59a8b19062a2084416883716722cdc597885d07020e941cc8aab15ba1f3c4d689c1137e3a5418d89af1362274472c89ab139a235c4b289b3133a2464466826714fa27fc52088690ffa1fec2178677011621ac4dd885f11563a5c74c87f107ea019c284850d0d7e136c099813706f60d1c0fb822e90d30c6c3e789af1362274472c89ab139a235c4b289b3133a24644d689c1119a26fc48488690cee149429686b709b21fbc09b834490d30c6c748877b1d2a29f44ff8a41011621ac4dd885f1d2e3a6459887f10e860fd43d680670a86143435b84d30ff21c741bb485d90662cd44108b39106e2cbc4168b370f9e26bc4d889d11cb225944d689c1119a26fc18a8a7d13fe290442e87fd0ff610bc33b808b10d626ec42f886915ba0c6c1c38e951d321fc41fa806707d2142422e81d50d7d3a6631b87ef00ce2e96163834290d3290c53f83fd065a318c7298ba5172a0f7c59882f7037e1da404f878f166521764198b3510422ce441b8b2f105a2cdc58c87cf135e26c44e88e591356273446b89b3133a24644d689c1119a26fc18a8a7d13fe29043bd8ba515ba0c6c1c38e911d2a24240ea845d07d21fc41a283430c6e1ad4163806710ba218c4dc899710d2227404581db0a5a04dc26c49098f9e26b44e089bf1d2a26ac4e688d706360e1c748877b135e26c44e88e5912ca26cc4ce8919119a099c53e89ff148232bc045886b10d226ec4dc885f1212215c74b8b310e861eb42a186bd0d7e1fe431b87ef09320de41a28131009d126626c84db08c2126274bc7730eea019a74ac6391d270fdc3f84e9185d60ba41bb4e598862390e33c87fe974b))) (q (q (ReplayFast.packedGroup 6 0xfbc02f8fc70722296454a8b8b11262ef40b280eb0692162410f8fb4977b15745de4fc78c6636b44e1893b00be271c4b389bd186e327c467831d07de1f4c70b8f8d07d60d1452c8a95043e038c7e34fcd97b6240a647c681191d3f2e29685b298b71a0462d8cd09f930e4418e83ef135a26ac63b8ca911d236b47b78e171f1a0d14287821f01c6160468988611086241444888bb0dc2059414c83c69f8f3f0c7d1c6771f453f0e48c8fc31715038648c8b8b1ee23ed436085870926123468980e1107d3f1648c8b8b1ee23f147da86c09f8b039c06e8fc39a26122c41f4fc18db21b5c41f4fbf8ce63e4a7dec70b1f771b947dcc77d16ad3ed62ad855d107d2f2e4698c99189a234467a8bcb01d201342488fb519ee1ad426d4fad841e0aba7d2c7c70bb6319646c89cf06f21ffc0868c649de31f4c4d68ca907d63e344da8967135630dc10f8faf1f5a10b421587f905bd216e2ab8b4685bf3e940ed8ef084d70c743e989ad19520d1c07480e307d63e3460b89b512ce26ac61b89b318fe23a43fe87ff0cf219dc16f8fab12322e2c42b8899118a344c4498f7103b6059435f83c90a8e07fc028830104d50b7e16f82e505d209ac1e4826d02ca1cf444a885b00a13ede0ae86149f6b124439d85870f5e2fea7d9c2df05d209b27d8c2e5175d3eae3e989ad18863eaa7d7c7d3135630dc3ff86770cf21ff44d68ca91f1a23a4621821f005e0c747d78225005e3dc43c48b8a9f5f3ea47d7855b0b0e119e23389349f5f2114421889710da059417283c89f5b1f4c4d68ca91f1a26ac61b8c430ff61ff433c867708563eae48c886d1716344c7b8848b10863ea62ae80e30d81122e2ad848b0b0d3c361bc8e911e1a04727d3c4850e1d3e9644c889b12323dc47d1c4d50d6d3e86071858a9f3f30dc75a4f9d81d237e27cdc6d10e1d3e6678d8f090d713e5e2ad86e112593e5637682a30ec13e4e2ab85b49f23045c5504f8f8aae24b27c6c31d07da03ac1a24f8b803e006c0244f89868a06041e14f87809a09c27c2c5030ead3e0e4e687609f031b943874f7f809a136a601c2290e72300c70b4c9585ca3252798c0b71e613df629b8e1e9ef719b47574f798e821c227bbc6dd0dbe2e32313c6271e053dd647689d69ee712142c54f718c6a18c45d64f6f87220fae18e83ea9edb0d1c2c1c7af0b061bfa61fc21f044a34aa4a0cc3f068d0eee30f8559063a0e3c0748d0f126e250447f88d50bee0eec1a24f6b8ab6157441d4f698c623d1a7b3c5591e593d962b388429ec71de403389909ec308a46c5c8b119521bfc6c583469ebf1f4c7aec9ab186e3d6e3be8b929eb31b847abc56512693d560ed86be9ea7095c7a8c25517193d3e0eb8919120d3d363be8ded9bda1f427a5cc9f1e931f4439e8b1e8c4318847a3c5470d6d3d16242870899ff33fc2a943eb87d608941a14f439e4e1f3a7a0cbdb13a62e4a79fc4e3123a344a78bc55713a2275449d89471e2e24b279ec9330ea217d279dc4291dc93ce660987fa9e6f03a430f85889e6b086c3854f338e821c2a798c16501de21ec44a4f2f88520de2796c6db0efa24d44e787fa9e571c5c2d94f298fa63c9e78789aa9e4b10b42158bae9e470e443e94cdf99be26aa5d5cbab06013c864e88323125905860b08ba09e3f21ec4304f1d8a1e344a78dc0a9014a1af278cc31b12692a1e543801f003600744ae4f1792ce16cc35b8f1188da16242c380e3098e14147884f15864624d2789c31d12693bd677a81629e23125c48386df10753c3e61b8eae9e1b220c4364f0b926a273a784c1db108e2272783c9cf1d5d3c163188f038926161a780c7390fa626cc5ed8d7c9dff3be44d64efd95c219a456f4efb965e2cb43348b2a9df31b4c49a4ef79132076a77ac89317153bce2af85b49de31ae46578631175d3bbe560839115b13bb664f8eeb8fa63ba61c5838715793b9e7738ee9169219ec59e4ee98cda19cc59d4ee796ba2d1c3348b529dcb0c8c1bb4ee3853e1d8a770c5a508ea172a76fcb590c462d3a76ec69d0d3e007a76dcebb08fa172a76cc98b0ed2268a76bc10508220d7276ac1170b713b4e1c6838b15413b460e5817a9d9f0e5402682729d9b2d743118b529d97024404686a69d932d9439c8ad49d8f07140f64ec585ee0bec10c4ec396c23b063b48b669d7f0ab43b04ebd8a6e1d7a75dc04b008e172a75cc1cf025134de36d8d369d6f2d5c3118b4c9d6b3abc5774eb3839605e2758cb6b0ed22d92386c0370e193abe21487fe93972d944e58ad49cdf02643544e31806e00d41af46a58dda0cbc3e146a18d4a026c3504c35812e024c3544a638ade1bac3e14a5f839e04aa52dc32f0f8608341ad4a5786ba0d8c197824880ab02ac02a4a53822e2aba527c6231679292e52386610b3d291e2d281a30b3d290e19885710f8528fe4ae8623135128560108331142928ee03a8178946f00dc01a8362946724d43918a2f8b620dea515c761144f1c3c4e6c209139928961148bfe943b18043af4a1581fa28261af835d05aa09224f2c1ad1231276e27b8482939b0b3412349c18e5630d2013ca05004d26ee50089ba937327e44dc49b1943a26c24d4ca0d1351269e50c89a6934b28844d249a3942a268a4cfc9fd133d26764f8899c932f27a44cb498b9422262a4c1c9ed130525a64fa896892bb28244ae495b93ca) (ReplayFast.packedGroup 6 0x6dc64a42df905a2c32041c083204e0b7c746cad3077720b456042df85be40bc3ff83bb1d1a2d3a16fd02f20563c8c16f9031936a259c78d50278cda3f5e5a88ef1905a2c2a041cef101063aba776c77b20493a363ff842b085a20f44da89671e3633447eb46b187da3a32041c61d063a199c339808315a22b1456385730c2a057451689eb14d219dc33c84290ffa09ac77688ea84d70f241e182bd05ca3dc45c5408384d640bc1c786b101d2020c0518a95027e329479140838bde020a135d02f0bde09ac54c882d14e93bc6757831d0cf219dc3398ef114d227ac5168ad1158a3ba43e9842917263ea44d689ab188632a45cd8f0d1dca3a440748d0f17160d1c0fb8fb49de33bc4817838f0bde03a48138083a05619dc33c8fd70856020a778cef1205f2cdc816c82d160d3bc677885ef04d740ac18e8f2313562e6c214826b183300fc020837e84d70e4479189ad19523064135502b9f5e2db2814c21f068d346618e83ed1a313ebe4168b12810703a41c786770cf20c7441e8fd7135a020c6548faf068d409e05480a501461afc09f888b12c93f5e074838f063a20f47eb89ad136a310c6548c9918320d1c10f8fc5007e00f409d502585221d8216fc7ff085610b41c88fd7204a3c8c4d689b51952259c60c82df14ba20b451c4ef18152029454a86bf19623c8a135c3911de209aa812c3910fa62f847c64fd787223f5a811c3f1057e0f02810c42d08562e2a80fc5450966136280ec4292021406e26a852d09b13cbe1918f2ea02f405c57650198ffe10ac21687f10d6e3e8c1f88509175d405e5748abd1dd2405621490138fa626ac5cd901184b23b926c0cd811ea92e763998259173a1f42807c5110aa53ef6537801b003e00744ce4f559f4624647f588990a123d52744c6331d113d2e21490089e932d245ac8f4b07de0c746d687d30be326b44d588e9186e0f0c2f887fe92af2d644ab88d5136e3d224abcb5912ae3d2e7a589c292af0fbc70b821f04360c741a283eb16b2300c5aa8b49085610b45448a0b149a36b4287862f175a21945c588c3131e19f47de89571fc63d643bb4fbd935a273c3e887fb0e523ef24abc8e912ad3bde78d8fa30d7224640c38ef689ff3ff406d84fea01b15ac2d244ff8cda3e8c35b8b8b175a20fc27f85650be93f965a78d11150a29245038c551d3e3f92805c7290e154026311866d1b5a33843ff4ced8c6636b44e189bd193e30dc3e98ced0ffd401e0d980bd02c906ae62a81ab1fbb34446d641ab87de0c741a283eb0eaa2a7450f86371d3e2184475887b07861f4c5948fdd016e26d40d981ab01de3264026813ca00b12dc26c5003896e3832800c1b9035e04f27ffc1bd0ce22e2a7fcc6d30e5e1bfa236cd111b5a3a5430e863718aa0fbc59c831d1d3e23ac54e8a61143e385c1f58345043e218443280d910f6230c2d384850fa62ca44d689b30e7a33d44ab80ef1fc6013426b846d08d624d24abc0b701760f1c49a82e31fd118fe31f884712ad256668883ef1512282c18e8dad12b2063c7f3cc5506892566287863f12b23f5c0334fb1803a260a7c4c31d135a26ac65488e9186e385c1e087fd058e3ec260ec01d134d2f063aa831d07de36b431b8c1d17821ffc4e889cf13aa222c46788e912ce305c1a283c3016e3c6c5d6900110c12f066d6861d0f9a0c741f78673189e3e2454087c70ba6388c63280d917813e2633c83ef183a36b431b8755063a3fe44238007007e225c1bc816511b223a41e14755863a0fbc7c4400b8bde0c741f78fe7138626f44678c9f183630dc60b8e1707d60d141e183c119721ff43ff821f016e0b9433c8165112a225c43d88c101de0a643aa892d1146002c7fd883d15293f9e2f7831d07de36b430e8637183a3f9c7ff9002a0033f74494887b20013ffe7ff888d142d400e3ff89d1139e275444588cf11d2259c60b834507862eb442380b71fba24a443e9001810e06cc0d580ef0d7a04f402685489fff3fcc7fc87d314b13e2674a89c3137a233c60d8f889ffb3a545c480e49ff719dc33c831d07de3fe44e189bd119e306c61b834507860f043fe80db19293fe633b8679063a0fbc6d68637183a2eb44328b8b131e3fe43fe89d1139e233c4748fdd07853fe618e83ef0f0a0b941e0877711d6233c5124c1d863a30727fbcf1f01dd3fd653e89ff0bde2cd41c887d31fe70c741f789ad135631dc65488e9186e36b474a83c30ffe18dc33c8fdc9e8f18dc7a34ff1816a158c2da4feb975a3fac5c54fef81b2168a7f6c89b1716076c2a286bc9fd719dc7d184d50c6e3c2435e4fe98ea60a62000c02d0056000409d4fe7863a0fbc54a8a7d0ada028c05487d3135a26cc6548cf5068a03642d3848514f21cf426d4fe593a223ac6d686371d2a10ac216831d07de385c1f58fdd043e2eb443283c71716230c33b829910be1fea7f1ce1707d63f8610f8ba09fbf127c2cf4fdd863a0fac1a28847016e3f6e44b81649fb3003400885689faf31547b74fd5835e1ae27e9c31d138626f4467892d18360f0c1e082030eaa0a64030822502ca038c1a44c1d87d60afc60e88ca9fa32b2c18e83ef16b20e446018b551d5a26b44d588e9186e0f043fe874f05221dec7dd876116ad3f3e3aa82989f8f03ac1a44eeb8cee19e43198dad1386327c7e38eeb15a13f1e2f786331b5a270c467893b063a)) (q (ReplayFast.packedGroup 6 0x27c45d68f25171628dc3fe83811d2143b68718a2121be327c4d58c37136a259c4d68c770fe20b248298a110ee6439433c8fa31736006400b80152176269c18c89e313ba00a4196899d070e3a54875cbad21d32e2c873c42f1d221ff2872cfa30ff61ffc869c9e313ba00a43fc82eb1c2a434c35c50e3904227e2870c2ab0ec1437e3e090dd8032005c00a861d0c66386c4dd50db8c96169a86cc38113c6277400c8017005200541cc83a5133a265c3ba80e91a260d1c1118f6b120a1be42c550d797f6267a37acc43126a1bd42c350d58032005c00a90bb0fa6269a869c1af175d433e33d895ca18b00cc01b90c48e1b006400b80152176269c3df8033006e1ca43868a110e72433a868c1d103960f8a867d0c513d922a67b588a90459433609181eea1971b5c36c883a979708a45e58346a0b712445fd83470f5e416a49fc93f0b1d432612c826ca18f1dd436b86d91741431618a828ea187056c0ab81c103dd430612c8982a17f027422150bd8e4604547a950538f7e414a85dc83313f142e624990b7891a2e8285ac905137942ce29b8618a16307140f750558ba241527e3c2590dba3f1c1bd50af874642b6081835ca15716dc6f78722a15312e425d8b8ca14f105420b80789e6f156479b46718ce23b52852c3e1059e0f9a851c2e103fe0a5a850c7b10685140628084949e7f2a2c00e801b135111c649989350bee17ec23887510cfa140c79f4b9f84462e7a84fc6d9063e24d284ec043175a425284dcb9b120a0de41bb86dd021e044c5c74c4b868a312c2c450998736017284bc1c70249425629581bd1715424e1bc82e706f512be2b084af0b6d424606d8321068932162d185a5034a32125faced717e9423e383851ca11b1ce43e8508b803a007c023508983d6056a843c67d19a142163a983c698070e446015083806a00e42d450818b9614ec669507f890a167a83ec0a90146136c53c507b8ab217da83cc0c7020d3fbe1148fef068d41de180826ca0eb03a441e8be197c20d1215dc1f905760a62839c1fd045d41c62ab85b520df35943e94f359e6a2ffa836c8eb13a20f043a787fc939318746d648ed91da2722835c58b20d331343da50678aae2b12832cb090cf62c2a831c4750949417e82f8b8aa0c315b432085a290e721cc342505f9f82241282ec97b128e414282dcc4b0b15416624784d2a0af00d401c8a010caa16a282ac56b0b45414e01b80390e1d0b6e021803f0b6d014642b805084e709cc13782db0601405e033892a9f3f3e7c4d541ab8356405c4198ad8a0a312dc827c71f0f5e16ca826c63920970fcc3f8504992ca38547a38d12a02f06ac80b504784e209bc160830084d70c8c1bc8f0d0aba02d405e826b0d81411636f82550e4140e62cf900988ee3fa628984a49fbb40c42d341ab801606ac7f44ecd90662c5a0d5cad503562c5a236c6e10eed06ae0d5883316dd06ae1c88fdd16ba0e447f98b391d9a188c2b6846d03553ff625b84d2919b1b9446686e50e1e1c2c3ce8b8509453fee2ac85869feb05741e34fe980163f4e5b88fd1905a2c5a7e4c4af1f913f1e08c88429f1302d408e4bd384362f4a798c5d50b453bde16e8270983315b432585a28eab109c5c5400b80160b9427fc8331619080e1018fe885cb0b94005883315810b9627f83ef00160c743aa8429201220cc58386331b5a270c4de88db183630dc1e187ff19361ff40db8c1914ea0c744de8c1b07820b941e189c3119e3e2404588631716230c44b8fd30aba3ed40b2821f1f8d33b6251870e97132e246d64bc197120d123aac4ff07de002c18e857d19da3bdc336867908523f947e883830eaa2f044e189bd119e306c1a28f3107853f46336857d071e3f445e04fe58ad615b47734fd1863a0e3c7fe866d07de270c4678f8914ea28e47fd4ef78afa10a480487ff139e31dc585856d1ded25f63c384b512fa33427e4c5610b653e26016802f06913d262a384d29def0e0c5e04eeb8eea344a76fc5db1ca93ab62ab85b299db20cc0054a2d91fe25821f5c38f1a320fac5d649598cda3ad227fc00b09fe255e4198b1489ff20940054083a072184a005c08312ae2b441c18b5907de0c740058429166a33b43198dad137a306c61b83c307821ff477587fe80172a5452c8a1716b22b441f7831d00162d3c76f866d201236b4216842b138626f44e388cf11fe30dc4b38bff068a0fac10f84ff1ded255e0418a2d149a282c5448acb0722255c2f78959165e3ab47e8842d08563f224abc9571e9125662be83910bde2562775c2e51dd528b67748c2101063f9451689eb14d210a43ff8c9b0cf21f4c3aa83ef135a31dc6d686371f113f960418ff31fca10a48048ff516593fce3198fdc9fcb020c757866d00163f943e98a07150a3fca005c4290eaa15f4214800aa08727343b243bb835a0de2041c08313a2327c1dd8ad31e462db21ddc0831f5e0eec4e883911d3d020e0419026a0831bb43e1503f926617f2041c0831d5d40f602684d6a077072c06b50398396186281bc6bd0a0e1ae280dc73d009a406a818c1950192041a815d0310fa5020e041902aa06b06542d35033905a2c12041d03301051ac618e86b0a06719b47eb903315a60e4479189ab17364072819c6670c9634140ae8ee90fa6354e4d688e91aa62fca041c083204f0b7c5ad4c95863a0d141e183c101c6) (ReplayFast.packedGroup 6 0x12bc05d8f50806b01bc01c803500e21694841856d0cc1178e25b8e8488e300cc50c8471142200e401b8e2688e3005c00a8019006e09ac0198a191d4e26744108a210636278c4ee802908e225ac4b98975116230dc626896711aa27c44c1838304520d1c1a180eb01d20fd44f489fd0922178c50686331cb2161c6ac8f550aaa009c2178fa48bc7178c2f84471802e005400c803704d600cc50c8ea7133a11c44f689f1874e1d1c86244718da6006400b801504521cbc86b403384d61c3401a8037006627c41fe8360818b3ed45c54033904228841358019002e00540198983018a11c45084cdf8f062462238c3870e661f444d98bdb0072006400b8015006e096469b9056818b337c1148739070e0c6c1db89e300521f444d689b3135626dc4588ca918fe30dc5cd8775068e0d0c1fb8773175a344c43088c71122242c2d0847101d2036c0b180c50f5e1bfc23284951d9e39f418045a188620de40dd87fe88e30e1c114831b0e721f444d68ca906860fdc1a383b711223e6c23880b702c511c61c387d1135a1dd4014831b19520d0c1fb89e30ee6218443d89ab186e0d1c4da8967173627742388a0d0b4203bc05a90931ea9168645885a088e322c423885a18b061bd2238c9e913c600e401a8019002e00a400a89bb01de177c05d847112ba19042b685a09f370e1c114831b0e721f444d68ca91e3b1fbc1a140338032005c00a8cdf1e3a00cc50690dd147d28063f78344818b0c6c4ee8029126a427c36b883b021e036c06240339e3a18744108a2119be0e1c00c8017002a42243e989ab18ae00cc2e885df140a265c70d85550ada433c6aa40339042288466f8f1d211200cc50883870fa626b418d8019002e00545008f9b21c6265a7cdc039006e176450285571f3624d2019c3870fa626ac5cd8c37136633d44d68ca9188622c44fe82670636278c4ee8035006600a439b877521ca280431d863d092243645d6905b10b227a402781eb0bb2136c0a88a0509aa043471f9093171543964fe8737070e1f4c4d58b9b13662f6c18d8019002e00542e885df140a265c08b83790da612dc72087f90e3d422600c8017002a42248728996a0b7278c4ee80290c7603a482d84911a26088c7b5858aa1cb0c6c1c3861d21062804871c7ef20e9436e218811306f142261d29088a1831f4c836cd650b6d3c7666f882114423c7441b8a0c9e3b0e1c18d89e313ba00a43e989ad135626d463b8c371736259c3f88e951cb23e8c1fa8f1d14221dcc87550579f02268a78ec039006e38c63a1871099bf006400b801513eb20b44d8482f8ada169a172c66d0ffe17dc211815d07c10b861fd884711e509ae41089f505c238c478e89e91442006400b8015134e26c4872899d070e0b94135882f141909ae21489e313ba00a43e989ad135623a461b8b9b1972390c3fe8c9b04d50b9600b8015003243944ce8387144210a41918035006626ec82b8a0d05ca0e9460f8379021a055c2ea87d319be281282bc0150032005c4dd85df20ad3c7600c8017002a269c4d88a2108520c8c1c68f1d137641b450690570caa174470d8a050aaa15b408b895d06f219ec46f892f1aa93c765108015002e00644d889a7071a43944ce8429064600e401b80e9183e0ddc78e8a110e221d0c8604f1d806600dc1288f1d068e32a44d687d50e521ce48794f1d84a2278c4ee8033005200dc0fb822b045227b418a82890e521f544fe89ad0922310c654858b0b1e3e347b58f1ca0db28843568039006a006400b801521ca267441e89ab186e3abc3368fe521b538c600a801700320b8464ac829136117c61d4908885c327d441082e10be227c464a90e31431325641085f113e2288471884290646278c4ee87d3135a26ac64f88e9186e2e6c3fe8eaf19360de41bb8e910376022c46183230852408c38680350032005c00a803706be0d841cc83e913060f04129906d053117c63568a210032005c00a90fb106a269c1f784290646278c4ee80290fa626b44d58c77195223a461b8dad20461ff47578c9b0be21ac42878c950c7d422601a8033211143ee01a803307020e141c389e91432178c84442e193ea006400b8015141a0b844ce90fb1066286287dce3121f5437600c8017002a18cc86e856d13750b864108a2113ea10a4191870d13c6277401a8019002e00a400a803721c60d7c1b089a707020fa43e989ad135631dc4748c3717361fc482690230782396464d83770c6e344c1708918889b0d7c2268360a20f1b6c4965105870e3fca881c46309c14406470837aa1b7436c4ae50ff9a1a267a87dc6ad1a2243ea7eac6751fa943f608d85b4a1f7283400c8017002a3fcc6d689bb0c3a28fc2b68e1aa1f32e6c1bd50f7908e23cc1fc50f58982173a879c9ed062a0a22878c69b0c2543be38f87250dba2f7a871c70d006a00dc87150ed920a26aa872c70d006a00dc20983609c631c341c083871c6227c2871c39d06bd437e1fe83de9c8710b472145078a0a141c6ac50d5832206346a850bb84463ed2829c3d1055d28de2188b8a8e1b006400b80150e1a26c441689f88e1b1c34506883713f11c363f690e30032005c00a90bb134e1ab441c8a3721aa1f3c1c0870c946f437c8718a210632278c4ee8029135a26ac4da8c9f18ee30dc5cd89670fe2414c1f482c914221dcc7d190e50cf243b44fa83ef209a)))) (q (q (q (ReplayFast.packedGroup 6 0x37a613282849a2f345c5474da790962a5c6d58a9f1bea369c54786670f7e1ef469e89ab186e1fec3ff877d08462a4c37686eb12b61b1c7658eaf226e29ca6d3c84b152e2a7c33380b1015e023c04886e51bd21e6c3fd89d1193e369a6fac84b152e29ec3988a7b10962a5c6d58a9f16e62a0c33387bd0f6e1b4405880af0156023c0489145135a26ac4588c370ff61ffc3bd8423228e167c53f8de9151e2fec3b4821b0f5a2a4c37686eb09821d244ad85cb02420994757828514ee29cc22a8df49bd31b946f45147816202bc03691270e021eb28a2c84b0f9e2a5a8a1c0f70bd5405e80b8548a28324a42a4513f97b6274c6a1513d8aae37c289dd1270b4d44e623c84a8a26f05dc7018618a26b05dc30c513384ca0a22898c97b1af544a606c813ea24f11e42524bd78abe3c2c50840d181a22f5a83fc5ab20fe0e0405680ab011e023404885570c661b0406c8153021a04ac2da8a0d01a203343338615150d448e30e86c0a0ff02b4055808d17e940a618f90289b8343545d64bf582b2056c063812a96e737245fa8dcb136626ac5ed8b7314f636ee62b8c37144602c405780a113c212dc68685b9209e1ebc2b185610ef61e1c3ff872303723d4c6dd87ac96e72a3c5b98ddb0c3a3864545912515352fd66e487cf135625dc61b86731516023404780910cf62a1c056866701621b3c3208a7f0aae191454d861d0d021a0c51180a113c21f3c6ea89ad188631dc6df85890fe2063428682c9175a2e2c3c4872505ce1ff25b9cddb151619cc5478ddb151634f44d58c5713662f6c4d688b10e562dcc5338dc120fe36fc5fa507f8da641fc37f912315161b4c1118dbf18ae30dc51180a113c216cc2dc8723209e158c2b082e90f0e32e442181b910d92dce5478d3d1356315c3fb85ab011a024454586a91b82449c894907f16e544b66828a8696e704b469e89b512ce26ac61b89ad1162327c39586d314460284047808d13c2024437f82c7225a2a1c5b98a9b1a8638543b98e7d19721e240338bad12562e2c0dc81b11c8244be2a486bc96e701ac03687f51a0a2dcc2049030a25b34f44d58c57186e26b439586d3144602844f0855f14222f2c72e89350b660bac08a811103f642a26e0ca7f0aae3702895c613150d44a654785a3224f34f44d58c57186e1cac51180a1011e02344f080910aaa15c42b6856f17ea16d44ad8a87022a04440fa8a111cba0bac85451258ce6288c05089e11a7a26ac4da8c9f186e259c70a8d431cfa32e43ba87730f123f545d7512394de448608185a2a23f1bfc3d883469b1302bc0568d889caf102472b4a2f8f6628ba7f4cb851fd144765818e0f15f9446e0d18cfd0046042288cc32d06b6445e202840700f14456311866d0bf1444e21f82ab0f32444640887b70ec1443e3dd83e107ce06941678078a17b25dc62b904f0b6616e43c387af0ac2158c85e504f92ee315c82746e1858e0cfc0338d13126a264437b81fd0eee1b8441d510d92622752884c56b2211442e374870ea213174c2cf4f658aca3d9287dc32d2159398633687cf135a26ac4da8e5d1baa24cc61b89670926124483d87ff1f461adc0da82eb1cc13bd62fe85f5036a061477a50f392de233c85086fea1d73d1c35b86b90a8a06245d750e58c824152871c9ed064a210a86ec06713221dda859c56d2166341286cca67003a007c00d8996a1af18d435c50d3a0222bd2867c35f019638d25fac08f011a02442aa856d0b6619a45434015802a2fd2853c015214d422e00a908a990b00546424f8b802a3e2a662c0151989025600a8094986b005461a4093802a024a023c015008d025e00a8096809300540244ebb802a3aea025c01500953b6e00a8eda9c77005471d4e35802a38d25dbc015176d2ee600a8bb880f3005403c50c5834a06641f150898cf61fea841c51309f1414e1679052a0b7065c0bc5057859a0aba80fc4911ba940361c3831b1c7b38f43e84e01873238027f0c35d06c20e841244fa5865a112a7cdc6730d6d2e7e249848d173d228660a84b909ca2282113c2571f661c82110c22704422e827aac223063e0d1a7a8c9df0b152e265c48bfe9e3f12dc2af86690b6528660268a189d9f19fc3ff4e7d8d02334270dc7a908b92f2e2af8bca99f31df43fe4c9589121b5c37f4bcb8cf616d251fc4d50a95288642b804e943312c426b4a118cf61ffa506c55f0cd216d2502c6331ab127f6309853f0ebd27e63cb8699102106c60d781b10ffd27c63ce881093db0c9c2ae893493d314842a549e38d7e148c2a449dd88120d824b9c48d0b0d222e31487f08e1b3c7c07645f18ab218a42c44015802a27e2259c5d5201911c664d8f0c84d714ac38f407185561d9a037c2fd089100e6155843f07cd00de1128fe080671a0425985b2805307040954019891a210a00bc7ff193621ca00ac019002e00540198a190052325201ac0e9179500a600b8015003209ac0198a191042288438687ed08e226ec41a8a0d006a174c2f08a05132e045c33980291c3615542b685b512ba28fc4a2894718ee24cc4e887f107d20b92014c017002a006401b8ea7133a1fb441a80350bc2265c1c28a0d0ba6281433989fd063618744f8898319f200a44b289c313a23d1c7d187f11972350c1fa90d280530134339811713c62774014888b11b6245c4a3813b21b60dec849901f0b6a) (ReplayFast.packedGroup 6 0x376c545884b152e288c05089e10fa626b44d58c7711d22e6c82690231d221dcc5d7441394ee104c70c4fa5811e02347d24e198de238643fa488986f622241374ea386363a8a8a8c023020d453e6ce87fca29b376c545808f011a0244333866d150e430430a514b8a1e142435f50c189ee43028a4c6d30e41451e2b68a86a28b086c1ad513b93a2251c7c9512b8fbe167a892c7c70f8543060468069218200841568178a183023c035895b02ee0aba85ec47b098135a63398bc91ad23b5285bc0d9068a040c537507f8abe19ec686506f804205e27e5c7ff037216d2708c0af0156023c04680910f9e1f4c39487370e7a0e045478a6b051e090c1c38fbc9c03108c3fe4dff8aae37526fac63d0fe1377631d848f0b0d375e5c787229b9b375c2fa4dc98dea125a489c4b7217a244a6dfc5790f8536ae2978fca991f315c61b8c8e979b15ec5e64da7847a0d826a7c9d112763d142c34d29843609ba68dc0d31bfe0ccc4ad4d1782120d82683c4f70c25198e3318d4e99ab0e4c83a80e919a92e7e0eb86b893bf11f426049b78f9e2f8c37f46e19b9a270a331c6e100da01a43f68e110dc237743208a8b10962a5c42a85ab0cc618743df87bd012201b44db8a8f0dca1b9c37484fb12b6186c6db80c914e629ec39887cf135a26cc63b8bdb0fe236b469483e914de29dc2d2835d073617aa4dbc84b152e1b8442a861d224a1c366d58a9e8df705dc1f246e18dc2369c37d8a7f0f7a167c23c884b152e1edc04884c11b9231243e78a8313662f6c69446fb8df603646d3884b152e1ef4047808d012201b438686e50dce13ec3098a871b9217c44ef87ce8e1b369c05680b10dc21b3c54586330df603644258a97151e366c3868589188626b43eb8381136e37da386c84b152e1bec6d3857d151e366c3de808f011a02442ac8a870ed2185454991491ce11bee370884b152e1efc3de85a30e1a299c37d838107260e545378a6b06be090c5478d9b229237da37dc70d14ce369c05680b10dc21b3c54587bd0b4629fc319884b152e023c046809100da1bec54185570fa626b462185871a0e2e7c3728d1709f644aa5cfcb9f14fd341e3738b9f9a362a3a37dc84b152e31443db8da70dc21ef42e2847d0b921c3453380ad01621b3c54585a314fe18cc047808d0122310c683895b019a185454385591a2e161c6878a8f0ed21bec537914915251c366d380ad0dc21ef42d18a7f0f6e02ac0ad8153070204343868b9f1506171423e895b1a0f1ba43768d06973f212c54b85571b7e4302386cda7015a02c437086cf1516212c54b8121150641bc83f46e19b4e212c54b87bd011e0234048806d0dc21b9437386e909f6256c3098a87173e2a0c6fa8a670e1a29fc07b85a71c0234a461887d28e1b157c37386e912b602cc3728a9310962a5c05089e10c5238043e986c1135a310c63b89a11ab2222c28690d5067a1dc43864ecb90f603b2700c0af0156023c132838b070e29ac53b8e0114dd37d65cf86e10dce1ba44ad884b152e1efc0968df507020e4c1ca8a6f14d6090c1af80fd0bd137d6046808f01221ef46d3806d0dc21b9437384fb0c262a1c5cf8a830abe212c54b86e912b62a4c3e98d17135a26cc53f89a117b634a42d380fd06363ef2694c84b152e1b4453d8731096e1c7c3bd9146973f023404780910f7a369c03686e10dca1b9c27d8613150e212c54b86e912b601ac15887bf0f6e2e7c5338d290fa6345c4d68a7f18ee174454584c10c46173c3f880c7019a0fa42d383e50e0a29cc1b08dad1f7934a6425838d152d345e2ac862910962a5c3df86d1016202bc3e986c1135a26cc06c80e9188631dc5ed8a6f0b0e222c28683e905920d8438182430f5a29ac3bd8733208a1c7c2308d288dc3369c4258a97011e02340488a8f1a2e341c37686eb12b634f405989ad188632a44db83811bea3ef489d8a7f0ee61b845418b9f14ce03a42f88a87228a29cc18e83ef06892e7e3de87b7024243d2370c84b152e34f44d68c4319521dd485b80eb0aae288c05089e10dc22e7c76546e181d622c43688a230142278437086fea16f155c51180a113c23d546a8858b0c7a18ec85b513b8122023c0468df51f7a341c376913b10962a5c5478d3d135a1bac4ad8da70f7a169c06480c71a0a2a1c8a6914b1505453637587bd0f6e43d28a5c6d10abe3c6289dc06d224d37d6547884b152e341c69e89ad18861bac376895b1a2e1ef40368df52276452637586ed12b62a3c4258a971a7a26b46218df5136e31dc6d387ed0f7e023c046806b00d2024453f914904920d841f4888b150e451422a841ea293212c54b8d3d135a310c6fa8c771b4e1fb43df808f011a01ac034809107323b2c10d836107d2107c8a2888b150d45163de8bcc9d97212c54b8d3d135a22c43688eca936f2a3c4258a971a7a26b462188b10dd61bb44ad87bf0f7a1b444db8df506be086c37f84850b4e29fc765cbfb14f537d66d387bd011e023404880d9019203f430a8a7f0be22a1a4dbca8f10962a5c69e89b317b631fc4d68ca9116226dc37586ed12b602cc3a586d1011e023403580911f7a09343b987751bea29ac1c88a2504521bfc11389bf1d9611846964ecb93c202844308a231d9644de12a8842937f32a463b83f7137e0d2a765ca23014227844308d13108622ec18f829b10dd37d605780ab011e)) (q (ReplayFast.packedGroup 6 0x2443fd8e5d0cce2a1c2b986131c3e45343b04cc39bb62a2c0358253151e198c047808d01221dec3ce8d430ffa1fec72e8a8310aa108c3338a870ae6184c30a8e1f08ee453468d83df07d21c2c10d900c97a7376c5458a9f1c2226ac61b806b04a62a3c33180b1015e023c04680910e861eb43bd8d430ff6397454188550cce2a1c2b986130c2a11dc385823712b605dc5c98a7294ff387c309406b80d6094c54786630e1101ae1298a8f00d61d0454b49958ce636ea035c06b150612dc3948253151e198c3a18a6b07160d34387821b0fae096451189e1136626ac63f8bdb1736315c39187250f5e1ec436d86df1b563ecc3c58fc713290d366ed8a8b04a62a3c33987d7136626ac5ed8dba80d7094c54787410e862a5c535838b04a62a3c3a08a970e8629ac2d588550e52198c53f8a6f0e1e086c11e8d1517a60964603834d0f922a7c3eb89b3135626d45ed8b9b12ce01ac3d88377084610a453b8a7307363622035cd371526094c54786630e1e08f46ed8a8b011e01ac39087230ef6133c3b0875f055e453435b8d9b199a2a6a1a6c253151e198c387823d1a2a0d3408687d513562e6c719837a869b094c54786630e1e08f468a80ad01561f0c1a8834d02a12f4e1298a8f0cc61c3c10d8a9714ce01346614a7f84a62a3c3a08a970e521f544d68ca90b562154331831b225a29fc2b5870f17a6169a896c253151e1d0454b87290faa26ac5cd874314d6096418d837b06ee06e461b89ad18ee376c5458a77105a2a6c3198821222b376c5458a97153629dc21183390e52288c05680a113c22a7c2178e950fe20fa41648e1b1b0204b41d94c81809a32046bf50e987d2403285bc0e9070a0d12849c49f0b4d3fc60818fef873e0d7a7f6cddb1516023c04680910cce19cc336885522593f061cc835a9f4b0b14161826c9dff094c547866300d60cd4199832d12b6091c5bf4e79a2022602386c2090491094e129870c9c33124410d8df78b1e372e06c83629b37376c545861d0c66366c53f81030b4d36960818360985715cc6154d9b9bb62a2c047808d012218cc311914714fd19c625d86709a2b15dc2ba895a983f0c6c1bd484b983e0dea370c1130279094e4258a971b36094a209cda31231094e4258a970dc244544d68091011e02342098fbd063a1b4c49a8ddb151626ac61b8da504a6299c65483931a32390c5cd88e9144602842148eaf17260de4772866d1d221df468a8b8b08ca224c45e89b7200e0aec1e44da59bb62a2c33b8eae8dc3376c5459115135630dc53986e1176b19dc66846e190962a5c048808f011a104c7de8ddb1516094c5339115135a31dc3708a9b0eea3a544d58b9b186e02844f08773175a2ed26d1c7891afb1ff41739148976b0e4c51180a10636436c87446e194ee100c70c425394ee0244047808d08263ef41298bb5063629fc0969115136a259c4d58b9b186e26b465488b110962a5c6ed8a8b144602844f083871cb21b841d28a6b04520d1c07580e30b0624d47e08881113604740ed9093195e2e2a370c84b152e0244047808d08263ef41c38a77063644544d58b9b135a32a405780ad01561b8410d822914d60a14128837706f6108c086845d1cf205425daca7f222a26ac62b8c371bb62a2c3398f9319720dc42ab8eff2229094e048808f011a104c7de884b152e0e1c129911513562e6c4d68ca90122023c04684131f7a212c54b8a77015e02b4055831b0dc2086c1148a6b050a09441bb837b0846043422e815107d242da370c31b015e02b4055900d068e0fa406c845d176a0542129cddb15161b842ea8a830ce6212c54b91151356315c53d8fc90afa04b44da8967173626b46548091011e02342098fbd14ee288c05089e1074a29ac114831b201a0d1c0c68ff101de21dc43c883b04a60ddc21784311fd91b8688a89ab173626b46548091011e02342098fbd10962a5c53b8b73150621542b58da306361b841d28fef14d51b8605780ad015605640ad810d216e36941bc441390962a5c20989ad1b95104e2098a9b1bee212c54b872b14ee212c54b87cf136626ac5ed8c370dc21dec6be87fd172629ac2118a7307323622370cddb1516212c54b8a770dc229fc3e789ab186e0234047809108262a6c7d28623150e15b430e893322a7198c3af8761218245343ff8eaf08462e545394fa5926631dc53b884b152e104c54d8ddb1516198c3f887690ee61dd41f48a93222a26cc4d589b517b630dc5cd89671f463e941c08451073229ac39c915314e62e546be832d07be43043af51539bb62a2c72c8a23014227848268b930646344c74889189f4b29dc3708a7f08262a6c6ed8a8b0fee02bc056808f011a01a4048845d08463e9465c87ff06ba2154333866d1fca03f48a98a8702f2185288ac84b1a7a2a5a370c84b152e3a944258a971bb6104c54d806d00d215f43328a770cc602bc05686e107fa0cb48a9845d18c60e0453587d30e7226b44d9893317b61da454983df172a43043af8d7d8ef635f2860c15d1bb62a2c047808d0122137488a90c1150d454e6ed8a8b011e023404884230ffa32e43ff877b1506199c3368a870ae618541ed86630ed21d8454946e188261b8454d4de59bca1f3a370cddb1516212c54b8a731c8618cc53b87f7015e02b4047808d17263abc225867722a60e0422e83e90dc21fc28a9c4290646) (ReplayFast.packedGroup 6 0x164c8cdc7f5232b10348c8c40b00f1330e3de8cc4882715ac6618b470ada2cec8c8918f135630dc4d98bdb135a31dc3e087bd232e2d1420983e907be108c3fe877b232946663de876088272a045228a030ed21fc45a087750ee618bc3b08d130ef61ff43fd81bd0cfa1cac20951978ad620b45844cc38ad6330c40a8b44998746442b58cc3232b1ef43b48761168146462b585710ade009c1568b4123221da45a251918ad6464440a8b469b1b0d6c6c68360a32315ac2b8856f004e0ab45a086d50ada2cec150918f135630dc4d68933076e2a0452285550fee24148c887830f0a46545a28e3b10562cf47738ccd18ce2b7c190874d1de946562b585710ade009c15691938ed22d028c8c7f70ad615c42b78027055a2d043fd87691fca20ac5a2518fa3161f4a8c6c56b0e622c6a8c5c56b070e2b7c1c0838d16122ab41fe90faa31312dc70e518785420f7a8c2c3db2229460e1c0835f1dd146063c78791003545fe8bf86eb0dda260a8bfc75f0eca0bdc3c78fb0a21f1cac3998acc8e732d8c39c8ad280d301a4887511980d24462853c069214d32160348c84998b01a4662401d80d2007200dc0690035007e034801e9dbb01a476e4e3b80d238ea5dbc069176d2fde0348bf680a701a4029407980d201e28bec2c921ed45ee2ab90ed0fa545e62ad855d171d45de11582c9068545d6034864d0c9201e28b9c103033a067c85687c10b4500560818014a2e31b9c37489a6983b01a400f8c1c9a4f01a434c869b1a4d45be4bb8b9b21821ec41bd511780d2445a00ac069215a0d7c00a916d85aa45ae0d2841ea2d303fc1cd8a56a2cf1f3c4da8967135630dc4d68c770ce6155c3198d431d2a1ae46858fa30ffe06c41758a96a2cb13ac3094fb180d2007c7d851638a7245862b9861b1856184c8afc1991b71457606381249c8b07447224f4f89323d3c35e4cab896a151426c42c38706096439786d304521bfc4b5897512ee2e6c42988d522921c8c1bb837b044e09b41a183470a5a06e4161818d123232aa8adc4a50b4d456603486530cae01e28abcd73229145563248618a2a71d943af82f7055d4536034801d0036007c4b4512d8ebe44b43b151478f6e202c3af512d8dda445617a82aea1c7068c1ae50c184b21cd43914def9bde16e281dc7bf0f7a073c81d50bd804a13cc15850a980d213bc03c864702d2185284bc33506662672730c72b0c3e15647304db9838e36e284ac16f07c9422e1528760a0eb1df4573505784b2096c116505381f6035a80bc29105ad3fb612891489f7f10f421d8fbc9f5b155c19190ec9f37073406b44938c6619cc49c855713a2273c4ea893b128e31dc4b38d591aa216cc3f88f9b0926063425d8775202d3e2e298900e9ea7273c5c94f4588520c8c1bf4f11823e024a77fc1ab15ad030606081629dc30b541ef420184020a6276dc6830ffe06e42dd4ebd8ed22b9a744c32315ad38ce28a84fa9c232bec1148abe9bb707342214dbb80e619926dcc0cd02f136ce034801b211536867448b2f0c522d225d1c55b04462e8a6cdc2a707bd362620e861b0c26066428d86649a8b06842104d2f85ea1d8268dc069003a007c00d89b09a2b0bec331c0690cc5330e3b4878d168132ce3d78f10806b0e3c01a4c3f872641d2005c33900152a0e3db8a828cbf01a40ca80788cbb197403a865e8e771ec487140358e7600d2110c02f04412f4e02190a896e700bc61f400b8fee002a54fc0411ea52a6e3988df0952f02946dc4a938ade3b82547c53f1d792a2e36d8d4495071ef476d4a7b8086425253bc6ed1b651406231850084070afc1014a7385e63eb2537c535217929ae10a905294cf082482b4a23819a425a4f0c069003a006c00f89b8932b03dc06b485580d232ca331c01d1f15094e3198c7c815f2cdc5b88fbf168902b6123870e80d301a453d40ab86460dea050c323134102463198f451ab1023e06c858e811b252c5c5406d86661f0a034ca77106601a2035c7c90ad61f0a034c821105a2a7c54b8ddb151601ac047808d01222a6c70889ab186e02845498e1f00d21df46a187fb1506199c3368a870ae6184a034cddb00d201b442a86650b2e2dca050ca971bb62a2c54f8e1113662f6c4d58253151e1cc45e98a6b0142265442a40a1952e094c54787311bb62a2c70889b512ce26ac61b89b317b626b44998c77015e29bc51180a1011e02344f08091015602b43fd8dbb0ef61e245418663150e188c500c7f10d720b244adc1b121d5198e2b99152815b376c54584d50a121d2c129866314460284047808d0122199c33986790cda1abc5418a870fe215cc30982c9229a1ddc3b089890ef63a8448c40ab952e1cc46ed8a8b1c2226d44b389ab186e26cc67a8c9f015e29bc0358485015a02ac047808d012201b42698f7f096a12dc5338a8307360d34543857312b6199c30984771b42128a4adcddb1516288c05087fb0d7a38543c481b11b710d3633686230d6d02be6978821015d02c61c38344815f376c54b8a9f1c2226b463b89ab186e24cc65483390e622f4c0058a7319860ce454b8a9f1bb62a2c0058a7314d60e443f6806b04a62a3c33180b1015e024403687ad069a2a0c42a8d1b0efa2a4c3b0875f170a430415684a309f234544ad8fed1dfe185445b87ff0b86035c18d8e59222a03645004d1b9bb62a2c331808f011a))) (q (q (ReplayFast.packedGroup 6 0x15cc30984e7094548b65a1867316b148ae67787fea45319cc5aa52278f961f0a912c63316a9488e1ad8361073e0422910c6d5136d487e30b83cf0fe9487618d8b9ca437009425185130a2e48662618540a42f23644d687cf156e3a8c5a152158c662c32908c613241f15b4253509b881a01e27bbc517094531360b781a107c923c63fb801b003e1edc3bd877d13461d8490482a500f245d441e46aba13624142178f768917068c0d2861d0036007c3dd848b242225a43e98323135a26ac63b8b9b1b5a26e44ce835d07360e6486c8983173a10a48e587c90d56009a245c01f0036068c0d292110fa6066403a80690916472c21c89e0891701cc3dd81a503320f94158807500d2108c4d58c370036007c3db87fd0ffe1dec333875f09f2122c32389a8891701cc0be8075003e006c01d895511fa1ee41db816f0c2a18745db864d00d2068c0d28d1b1376108c90786770cf248443e989ab136a327c61b8b9b0ffa31344e187f105921e245c588f1175a0fe4245831b177a484e5c78376a4231eec1c0838706ba2672907c7ff13a2273c4ea8c9f18ee259c907483d82de1f1c3dd83b70ae6185433386870d2e170c2de801b1e7e307490883e10fea20f468d5211803601141f49117033a06847de85a302a60c6c4dd8c3f21b120f68e5801b12aa23f40be84230ffe27444e789d5193e31dc4b3920f1376168c080810521b220f47de520f8c661f4c3f886b7070e14248be520da396006c68d8f3f183a262c47e895500761cac3e789ad136626ac63b8bdb186e1fc464d8e591b46482e3b982c9175d48263db9204a40f01e4902c4ef0ebd425688b9094a40707340e383e6a403071c066812a9d0f056c7438054a3ff1cac8f391489a0f15e46834755884a1d528fec24323f70e641b151f98726324a8fbc7bd0b96172429d89dea3eb075c35c81bb027947ce12b87810e4141de12a9076a39700748e54ba397f62ef42c78ba30b0d277619689dca3e315b48598e1f0c3147be8d883609fcf169c06c8fe6a3db1e3c3c88db28b9b01e48d485cca3d705d468251e985461d928f3cc310fa947961958904a3c703640ad51e18f7e0d7a8efc41323bb175489051db8baa058408185a30a3638ec85391d9847e0d8a0b0c1030965057e0af8160a1d343a45a051d7893e47563738708a3a716945238106a3a32cdc8e7ce65166147368e481d10a7e0bf48e5c01b003e26928e4c53f03a20bf400e51c78ed22c3a8e2c8ad10c1470e27b9152a383007c00d801d004d27a626b89e909b546fe3cb8810a37b01e4250859ea3771da45914ca5872a01343eb8ca5027546e61ca804d180d46de2ef91590b4546d611e835ea36701542f281568d9b01540ab81510d9a1792854c68d215146c6198832f134946be2ab8e1ca0b31d8c3af8217055d337e3c28cde8a0f141c82c4a9b8efa1b6c54d506d8aae41b43e745cd81fe0d722e3c5c70b9946b631485faa3571ea416b51a98822103c03c51a78ab2187c36051a3a34618528d2c56d1a0a468e309816f234313bc03c51978f8e174c624518f881638828c6c38d154d364e1e483c506520cac1f983f11741330e3be8de71a6d2ab611a835a88272ab46c989ab173630dc4d6856b19862d1c2098af50aaa462c191842906ee1c6449a518b97262d1a874c769167d364e8c687d1155b0e042b585710ade009c3e08387071a0e2c56f8aad158e040c5bd4cc3904215ac58442a985520072348c38715bd164e22787f48b231f0411c841506c1105e2c88415082e330a2c8c7c106c216543fa44138ad615b459d8a81148a280c3de918f135a26ac63b8933186e104c59f8691168e164c1f4859108460f343fe8c9b0ffe465c3bd867f168a1fc4287862f0ec22d043b88785175d16468c789ad126626ac61b856b08262cfc3488b470b260fa44d98bdb18ee15c42b780271502280c3e087bd0b2205f42068197168a0f9c3f882ad0412143c5a0870b0ee21ca43a18bad158e1df469b8a8b19f21fec12b8a7a8b23463c4d68ca9126626ac61b856b08262cfc348859307d215b459d8c77231615c42b780270f8243a41f3919702f63b445a281bf0fe218743118b3d0b22086c11e8d9315bd16463de870b0f4e1642874c7bd2341164e2b58b470ae215bc013856d0f821ef42c990e907be468610482a1198943a621190e9233f0f940e4817a8b2715ac5a385710ade009c3e0859308461ffc7f290e907ca07248cf801d086a2c228cfc09d106e1122874c2ad149f33e45a045938ad615b459d85710ade009c3e083df07c20a9c15682090332059c0c98b41003a164c5a28a4f167a39a42a785909cd3199c6c245918f7a1b3c2c8870e949f1f042aa862305c91a462b58413167e463c4d689330ae215bc013856d16761f043dc855521d239a48d18079233e0f7c1f082a702ba059c40a801d168a1e4c40886670d22293c2fb519f8ad6467a734c56b1cd2467e21c8b089cd30fa42b58413167e43a48c789b317b626b463b85710ade15b459d87c10f721ef4734840d168a1fc4311881f167939a60138079233e08ec1678b410e1608641f3872904a23b4436d8e690e4143a62b585710ade009c2b687c10f7a01d403b8cc50436082411e918d234243a456f51a380e60a848d0c3df07ca11040bd519f855a1d8453b879709f1467620083ff00f1164e3de870f0942) (ReplayFast.packedGroup 6 0x1a6434586950632007c00d8d1b1e7e47044d189bb0c66155c36d92efa0d2356293ad27508894bb616b8078a07b12dc81e52eb96de2d9c5928b4319f212dc6b98a8a800300044f35275901249d2974d27915ea355455252e78aaa15e42bd92e5936226ec4d49231134d4b8e04d8e1f25294b8658b92dd25bf4b643e852dd966a2bfc5b38b4315d20c742ab8f0b8db63c2c67c52db83562c0a96cc9ab186e4b5e67c8b10a4eb215493a85790af649040498442a4eb185430981c9217e387a6a3c7c30c2a184c06992c2998f215421187291a8e15b4950927523e205dc1e783d90fea4b0c3098cc7086a10e4892921b25b2490e61a8479257d449634992d6998f351c2b6927510aa47c40bb92c30c26199c1e787f507b205bc1ed92a10846121496d844905de025424d847900f20b5c892924304361ca43a39247246e1ffc663929ea487086c33387292486497a892c56d0d0e449441c52db887e4af496b52d98d124b5e00f92b6a5a3174c75d52c39c3e11dc04b4e119c222b5a93ad2c31a8e4a8493a844b25a21b1c96b52cf870e2bb293ad2cf2586351c9508423090a1ca4225809d05f20bbc96886a908a220cc96c85d500a61d24142821b24e94b6695092d78ada168c96ad24f23e14b4e3949268a5a3351c53fc56d013a29fa967d2c308894b363be8b68a5971f8c41c52c390124b0a964c39f06b94b0e6a392b98ada495680486129a8f351c20e92b9243e2024961929524a94ae642a8d4725864ae420e84a70af211e430c83d9257d4ae695c84230e52486c20e8bcd0c2615e4963ced913614ae620e9295257a4ae2961cd47083a2154211843f248218643098177079e0f6404a87f525854b165ba8b12a58711e439492bf24354b0692387ff13a2327c3e8925ea57f1f643e14d47883a4a5442a8d470896107494a92bd1476202430b52bd8d32184c95dc5790af6025a95cc01f00364ade76c8d1aa55b1da44c54a3b803e006c51d84a8a553416c3fa4d47883a21549208d470c3149be10d8284a49f03249444d478132351a920c5790af602526a3c4a70956008c51d4a5b80ea01dc20f48559a8e493c950801d10aa49049568a5aa4831ba438392a894b721546a3924f2542007421f91f1079e1fd42b68e1f0c26199c1db8423090a490452d87290e8e0b0c75887ff253e27444b7926ea56b08e416b4a5b8fca1f6452d524190aa493c8f883cf0fea15b46a38e1f0c264a8400e843f086a108c92052b184660b5a920c729162a199c92052ab93a2327c9334c9199224a8a42acd47249e4a8400e82f505fa15b495586e90e0e1d8470f86130e82215400e82f50dd2086419783190846202422292b1256720dc35452b18cce1ca43438743255f4a5c3ff8c3925314a860e881c91a0949d692592a0a48748dc92187ff24ea274292dd25b16cd4aae95592ad8dda34ba955c099249e009401091f102f24a4e03a84a4a49f351c0129293249e1ba438392a9003a05d40e886171c3e13bc25152a986660be4953c2a704314a9621f844100394a8e8c687d0a5432d945b5922116dd4a7e5668b5f253b33e494dcd731c1d4a4e6a39292a53306ac9338afe9a5f0bf4697529795aa2dbc576839115aa2e745b74cdd91d23372949c025094e128c374870700ea144c949929583a2072430b52938042007442a817905ea18643e08218a523026c947c09d08954a3657d876915f94a260ca81789a8f026c6a3809d2512112a945c1ab160134ee5a38d3b16514a266a39285813a026c9425287863a3372942c82108854a0e7a887cea503055c0ac819b021549fe36d8720a4fb155c59e8b43220a2b7a93dc259159537462b98dd0a4f32bd42ab8af2a4ef2dc46618b68a4e71f3c5b3522f82f201d42515225a44a2cc290dc66724d1351e04e8333243642cc1ed8d470dd21c1c3a192349a8f486c85983cf0fea15b40128423090a1ca491784a50a2629dc90886130cce1a4c6a3821b248e49cc91b927592de25ec37f926c9a8f15b430986930cce29dc85983cf0fea0ccc6a3527393a21ffa938c96f12f649bc9364d47a46e1d1c21187290fca0d6c92387ff13a225bc4bd926d24de2c9c5a28d4716d149be91b9250a4db2d7c59f8b2124d712dc54552518dfe1da45738229159d48be90d90b3079e1fd4211872924a248bc333853714ee49a6923922b24bd499e77487d0a4cb0e6c856522fa43615b4012922f0c25498e92b92618ed22c4292fcb6724bb2d8492dc76916d9492e91b924b24ae26dc92cc77d16cd495e3be8b5ea4a30094908922f89ce129290dc02524361d04253521b813a026c01284850e52493c37484a30a2629dc90d922f0cce1a4c344925124ab20b422452539dde1f5a928c33308461f2c3e18555247249445b68b27168a2a6c5b452518ffe274449d8c9f0f9e2cd45ac86330b0d48e65b78b71167248c45ae522fa49e009425185130e861c1c3748333013a48e430b521b8d321e4c917921aa49f0094253524d99862d9a925c7fd13a225bc64f86ff0f9e2d82924c09d2469491e7588b70a4231a64908524596de490e4db8b64a4833ac43ff89d1193e1f3c761523f84b2330a91ec3a106b50b0e5b18a5d15322b4c575831b058548ee5b88b450ce62d6a914d229167d48e61ed9234a46f1b4c36d8b5ea46b098c10c5233968e2d745028b38a46318cc6ea522f804a)) (q (ReplayFast.packedGroup 6 0x111494892b288a72154229930f03a210ec3838693003e0bd41778c39176e1fcc16b4c39a61e1a1c999885508463a1c3a18c389d0f10ec42a8453093e146c98786870cca06940d193330e0e0d8c22884449a03191c03c4453a61e074421d85ff10aa1c0499286410b3a165c9999335251e07443e386930f8613042e58d01088a0ea42298e86a66b4ccc21d93250c82192c2ce8855261e1c1c28d81d108461d0c41c8c3925e61134197809508954cce404930ea6231eec19783311d7529fe04a8a7ea61f10ec98880230af24c3a998cb3319f22ce2997d07517254cb659a8aff16ce2d0c57485571ab21b6c18e9068a657270c4de8c9f186e1f3c3fe8b6ea64f068c0d28360a6234c9c21d93250b3a2154320856d0e0e146c21187430e8230e422292f3089a12a41979310987306ac57e8aff157e2c0c56b8af10efa0e443fe8c391ac54ca657a811715494c9e21d88550e024c9438391750c961934410856d25a2110c04e82f505de387c16b861b100a106c5218178a64b33f421d5323993e4c869298b1290a321446ac5311a586186a42ac43b10aa4c440e886010b264c345c2931f8a7e007a607c2a3003a1bb46075217962a2bbc98e87f1260e31dc90b8ae8a63b0fbc56c531b81ae024a98bceef1625404646d8c9f0fa22bfc8088ad0a5a746a41ae485590aa4c5c419844490ab2154333931708764a84325842325a5215695093170ada2154968844a90ab10ec950856d013a387c42a930ca633171c6dc861aa62f202498853159a364c4e00f801d00363b62988d2a10ada10ec9868023261f11dc406530d88764c2e28d84a4a613497c983c7cf260b26b4981cc7725c71fc458a52d18136072470f861aa54310ec28d84aaa51f4a3c3544a3ba14e37aa42ac023101b12a430d4801966e2d146ff8b6c895306640e481788877108c3948855087612a440087010e0e34bc51d849f254220349719275012e4b42971d1a51a0a0a941e78761252b1e8416b480d8ada4a54407880d0ec20f5c3e152958ada469468282a507b21d8440588b6947728ec0e884a9087620043808d2f252a2154211872925ee4c0429f801f25a31d049714a3b887612a497b8a3aa52b200438084a908764a54407880d26021d8430583d7116d47365e689b89fd3445c1b04801a60a3fa42549303260e10ec42a8729254249d4333856d0846402498086190ef614fc8e683db003e1d944cf92e30da21edc40089d112f6239c96891c0a60b12a4981843b101e4c12983c4a908760bf4982d00926014c0e95c8fe8a52b215421d84a9179a341c21c89b89fd312a421d8855083a4a5489a8a3b1fd24c0429f801f094d4c063af87630f7a0f6c30c4fe985fa2e1404a4a3b8c26185c3de83db0ec912a62548a3b254210ec3808d2f1fd2112a971c01b25fd3fa651d92a1087612a43808855101234bc6828eab02f201cc88a87610f1a112a51dc43b09521c0469788551fd20744547801f147529fe00d8c1d003e26ec34a868b004e29fc79f4fe9887612a438088551a0e28ea755c57b1d56006a663c1c9012615ec30a4a3ba5ee331c25144a9a5c6215421d84a92542112c42a843b09524a84971856d172e007c95c880f1fd228ec25252e388760bf47f48592a5570e345594f0f8f9e26dc4d58afb1e1e2d9290fd13916c22ba437f88b1242d44e64db8b0e8953107494a859309524aec3098a8f0a7e44e451dc077225912a620e8a3b003e186425487bd198f01dc8a9459385fa3b8c896443b90aa331c38392e308764aac2c987f50816103420180790a26487c40484488b272154663843b0e02108c3948593093e15b48f892ed02ee0f643e1880d0e824bfe4d2866725fd164e66387410b254abe6b98cf88b272154663870708764aac97184230e52164c95793010cce49d496193030af2127430c83db079e05bc03c831305ad4c0e4d3922b13494c065e692ed0af2269c4d289a30f9e26ac61b8cf8a5ff1ffc67789a6a5db2f349618612a55f1ca42c992e30891164e21c8592a557027417a82ef2482387c89a8619012a0f3c0b7849d25d949d600d8537226b15ec89a4d27934a26ec01389a325fa267a2c9d2e3090a10fc2c986990d161a54693801f0036346c8e08f3f137629fe2ab92308b2710fc9718bcd25864af44f0443ba4ea164c6638741198e4aac250849f087649d4971870710aa108c39487430896025453f866725e620dc95752f3a352363e1988d8e94ff4b8c53f844a9bc72dbc5948ad515da2d1c55d84b71bc647e281ecb23159e2d0481e8ab4a557331c3a092aaa5e32da47078ad2a5bb173c2e285db14454aae21d92e30896027470f8855248249d4663870708464b743dd86130c32493c22692aaa5bb10ec663885508464bcc97f92ab8cce1ca43a192af0d0e4bc496e92ab0ffd4abe95781ab06362b5a97fc43b25c6112c04e8e1f10aa490493a8cc70e0e113c22892faa5fb155c54d52fb86c6493c30c52f3a5c6112c92087011a8d447688e8abea5e32c0c1919296887749d46638855087615b425091f1100a4b8c9279275198e1c1c38088550f86034c19b91a908a20d8a21dc43b25c61c0497992f1101a4be630992f78a2611dc25150d3a1a62b1a97ad1a906c14bce2aa85790af64aec96189b113761d042428729183a4bcc34592311e7d4bce9178616a5e34b8c2428d470f86) (ReplayFast.packedGroup 6 0x33d461b8b9b20fa49143ff934b1d5e28d457d8af115f21dd44be90490b422462922cb0316e22bb4787c3ef078d332e9228f0f15fe2d8437f8ccb1d5d4dce2e580c71d754dc62d1936709ea4db49b4829f0036472c8a688371306269c0d591211da640529b7c42917394db637682a90ec14b2e98592caa3d31bb48f452cba53a1d249688513094e4cdc9b385a30d8e4b2a9b2c16902e64d9403c536b962e2c246a18b0c97c72f8c7fc536980f20abc07d8094a6cf184c92a8618a53b4c2c94e53659f2a024a9b1c0fd13714d869278360a53b30643c684850e52402425284a7266e1d243af87630c3243c403a86670d161a543df829102ba3acc92780b30b4620842f58a5b25922c4c3e789ad136626ac64f8ca911d233d462b907d25394d7e5a28d0d164d4a76744935d16ea4a729aec3c7263a2c5294ece8913e628d457d8af115ea2c0457c8ad7253a45dc7e492a184b620ec8244e8986363a2260cd20f183149560e5924e98334d749a092552542402425284a70c3201d475980c9183203542de87caa6bb4a8450a9336a6b70e2c5675359967e464c5a25357a4be4d563e7935393564d4661b934f8ff64d363be8b10a4d3497c91b87cf136626ac64f8cf5186e41f43ff87fb24ae26dc01782c7259a1da452a8afd16822d5c73e8e151e49285639492470cce285493452c1a582285650a934b88522c0250ac429251900a60ad8a150052055a9a4c32308522fcc5c98f2f0b42408c64d83f31d2200fc5d7534796023d6c5b4534595f62bf470886d50dfd4cde80484a50a36184a950c283090a1ca495087b90ada15cc4f8868b102a208499b8b14a68708a457553418c9633ea98ac6990d364c5299fc01b02f14cf63208cfaa6770f2c58a5273993e1da493953398dde085c00e82130f2a1ea417f533796221da499acb6116622cfc9128dfea61b2ccc1298b56a543402425284a700ea146c8aa90f10c2605e440180d4a53b2bfc57d8af115ea12dc71b485596c62c9c5b68b45096e463471b443b845248821e5d261161d0a0e42a87410506215494e857908f210ec95091750b3a487c8a380250e8e206499a844907fe0f2c6e8824b24870e741ae43cb88764a848ba828310aa4a742bc8479243e451c23b84751032190499a84490626165c925802500460f2c921930ca66b1d1c17792bf1ba20f2a992c6890a814a7642a843b0a364492925c56d232e1f1c94e85ca9ba30cb46e851258e82129242ac855050615e490f9147224a1c1c21d924b176e102c98f882d102a112298fc2f505de0b5a925d1250e0e0a0c42a84770876146c925864700f21b0c986c5790c360f6c1e791aaa497449421d851b0506215423b84750af2487c8a3849f24961d0c38384230e5219940b781a30c36114c333883923da10d43ff801f13a21a4c64f926725d5492e2bc843f261a007c299854f0c360664332521f88f211dc2bc87651a5e2e141ed861b03a24c7a892c85508f211dc141843b254245d498d8855254210ec8ba864b0b2e1674326864108f211d423b8579004a008c1418423090a1ca48a3921f0e920c44992912524361f2c30d83d90f8544968ba83ff086a108c3259237224a186c1ed82d70436492c9225333870e2b92992c43b254245d442a8485050611dc23a86410c9a16742cb864b0af2451c41c921f8af2008c2118729087e10e4407930d003e07bc09587ab0a66186c3a4923707b60f3c16b821b04fe08fc0a9921ea6370a943b2530f8a82007a986c43f0882007c34c87930a81215621d851b10aa4b463a184a4a5672d043398b56a53b1a4c6d952978892451e0e892d090ab10ec992885522ea1674141851b08461ca4986870708a6451c1ff831305ae0a948f6929116ce4a7456852919dd2499c4d58c370ffa41d467c9217a43a2b3a8f6caed06364a5a8a3c43b264a192c320885510713fa64c589b7134d3efe51185c69ba30ccc1254ced8f7e1bb498d4c599b6647b427a876290ab4c94986856d10a92a3e5a28aeb1d462ae242ac2830e0210e42258335066626e2407c6951ba1114e1968fe8889b0f6c30d43cb87ae0f2c16b444b900a1f0a141c43b0a362154380870708a634bc1418a8f1872203c3a28ced00aa15b4320859d088a112c0e681c3088e11340a981ab0bc72be455f8b0315ae2bc457a8aa504b219cc2f14a8f901a2a3c0e8801e901f10ec407856d19f9203e21d93250c82203a61cc59719f9203e141845310aa1c0469787070876108c67e859d0b2e111422581cd038611343a180550356054c57f8abf15ae3b4c90e444d9d0e1eec226428388a62154380843b101e1d04141480f8c02203c3af4c0f95fe36b457442838876114c4068c3910aa1c04697861d0e524c942b6864d0b3a165c325917525224acc141843d181e31643e1914709ea3efc8a6801b1a360fbc4d38ddb98f61f3a62cc3371bfa316400d428388461ca42218ddb242e070c0a9828302a94ace22988550e0234bc21d861d08461ca402a8821242e0ebc6ed8156a52310ec229880d264a45d42ce856d10aa1c042298d2f0e0e1e343b082cf06c20d8c3dd84511d0e110a406c5791019214642889baa51f0e2c5ce4e878f861a9419880929873114c42a87011a5e10ec2b987c90f86203467e859722ea17240e680cf181e011a406c02309ee2032229c8550e824ccc987845303a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c0c5b58ad510b60c8c12c86db19da240a9e4cb7116722d7431987cf135a310c63b858f25321fc254dc673153530ce1c884b718654f1e3be8c3111cd4f162ef9120a7834f043e78b67164a2cd45a193c38efa1b6c89e53c1935a26ac6218c370ff61df4986cb6916822d5c5028b32a5ab1df49868b689eff14ec2604c238f9e308c7bf50e5a5aa43929dfc5730d0e184a9b0c9ab186e4bee5c98aee9a8f4bec1c087d1135630dc75a86670c2e351c9b053bda3523f026a3c7bb065e351a94cc3e901b20d827cfc6671f3e1f3a066c0cd008d0ace2f180d3078a1c1c38087290136387c3a192990565462e69b877d24f637b4339918aa7672b5412c93b2a77730c488e53b396de2dac3e786db136633b65ed8d3a8567026c70f8ced09824dc46308099090a128c03b82b304c64ecc04981730c2e199c34692391d0e1f3c4d989ab17b630dc757911ca76708643e0808298c315cc63053718f72020a9b4cb0115f218cc579523990b648e294cc56d010533b60e78ceca45b48b45b74e8795fe10a49754ced838e185a42dc85b1671178e06983c50e0e1c0424287290e864ecc2b684a113fa178c6768e870ec24db49dd8d05106e15b44fe86a90b56199c743936d0ec215f42f793710baa16f43e1831926d24a640d58337136626ac4f98a3514e22bfc5788abf15f22c0c8a68aa5016633d461b8ee91bda396416c901b2773286435593ab914621b29b4c56d25e64eaa743c791230200748a691cb1f624dbc4d34ced8bc60f1438093b301a61c1c9b488388bc70f1438093b30ada1284069874305061ca404c81a9276e4ee43ce876126ca341433381c50d2e073c3e587c31d0e0c645358215253206ac70d809319da26b44d589b513e628d45388aff15e22afc5808af915ae2c0c2f18381057231dc61b8967025a2e742178e951e8e3faa9dcd3b710714da62b689fd27721d849b693bb1a0a1b1c2d1936913c14eee9cc8cc5053e4cfa9dcc79113c14ede3468d05276b1e749b253b3878a1c0497b8beea763064c6fe53ab8d4a4eac8d853af820246da4fec4f513f94eb614f8305860a0b5a9b7c32307164dba9d5c96908524bfa9d4caf90ce62bd29d3c09513c14e9627a86890c254e5658393951629034e40a80d2a747185430c86991c3d4e7e0da8164877f0c8c1df539d965e2cf45718c831561034e87880d2a7370f1c1e182e305314e460b48078a1e31a6c04d828313e21ee487886150a26387c3c6936481a7207c069538f803605b496580789047305c4f746af896e413c4d540d3904615b40698b97078a1c1c38086af271e200c682538f8f1a1d849b6939927363312357c0d3078a1c043c688230ada2e5c9b687430e0e0a0c24287290f8627c47288667104226e4059833100364b2c58a8cc502fa2c4c93389ad136626ac63b8ca919ea315c83e8b0915de3bbc98e87f10a1e27dc51c8ad915822c147e48fe281a70f14411856d23e2493c2d1870105061abc34a85eb1006034a97cc9b317b64302842c3af02a1034e3a18055249e1f0c6fe80d3032648040a8882117d70ebc19789b88d5f1d0c2b691f102ba1c1c38084850e52184c95c8e1f0f761f2404e851f1042098c9c88cc502f2008405982b723560fa45898b150f9e26b44d989ab18ee23a467a8bdb18ae1fc483e86af0f5e1ecc584856116222fac5788abf1ffb12dc8604beb87860f1c2128427052a27dc51c8b8c8d5f2fac7fe92f90d5e42146868af0a5f3421457c4ffda10a3ff4578508591d20c8c588908512692fae57a80a11681208e1e287070e020a0c5f5868b25f21ee42bd881110464e7491786170a72278297ccbeb0d164be25f5c3c505061214394938f0aaa1ee42bd8beb13f248c43cc936d248148c660e801d1e7e346c91889ba97d715cc2bd8555273e12143948743094601d402a85e50cce20840f7812b162a2fac57f8b67164a2d0c25b86db064638725f5c7cf1356315c9d092831baa03649c9863302a62faa9d0cb2b1a1a2c629cfc7b913e14e763e08ec524814e6e965933ea73301cc0b68095055d4e5e78d8a88a72b2c345028b08a7272cf43198b2a94ff1a6453f89b0a723387c04e807302da0acc10c92c2a71f0f1438092f70946184c30c80751bfa200c3e1538da38a08b29c5d283031e37529c4d0ed0f9d4e1e08c8bd297c32f843e85385968e2ce46b08abaa707031c0235381876a28229bfc39906bd4da617b84ef26da1d8414f936885ef1d7c17b8764a6fb2e4c57d4ced813201e415780fb19da1d829bdc763013a0aba9bcc7991dc54dde1198218a6eb2c045c98b70a5971e6414f8760a57320447ba8612a53b08fc1ad524586ba09f41b04f758a72387a60cc2cf06c129ce95c91f10b461a6c92743c5983229cc9a08815248a1d2496880750a264cdc30c80830fea20b4333815d1d660fa48c0876305222c5c57784291d5e3dd41e252458f7a15b420e8beea41f429c0d58aee94e7483c9858a72999746a414f82cd0036472c8a692f506c6269c4c1831907024dba539ca732012020a539d2cb253a306424287290e924b4418a807500ee144c25393370c324d9c333815d1d66168c01091810d8e454c3b186d1052229cc157809d05b21aa42ea80531996086c017828507020e64744924515fe2db45b78ae908523abc1f78f750781491674487cf135a26cc4d58c9f11d2) (ReplayFast.packedGroup 6 0x1d249bf8fef0bd61a5441c53ef865a29dc4d3898b0da626dc10d937f1371084e14180d50ada034c478859b24c60cb42e893c5201244d499b86890cce020c66687290e924cd43e587c3258e08d453b801d0426085c1af937f248e0c2c1c08b1305fe4fae3bd8deca58f199c9f852638e0e2796250845291e34fac06a856d0b4603f408280d92242034c666828313ca4b1c28980830c26199c93189a7012a262c04b89971a7a26ac61b93ed186a472c75d88f10ff54fb604b8095133e43949f791c0a4c7034c06a856d0506333489085a3020a03f49f580d913ca4b1c28986130cce455472780530e92020c9f68a7724221a4c923926318c620e2931c72927a60ff4589918d24c637b2963c32d222e01e41ef82a1054a4b1a4f2c56d065a1ca4380870709421d0c6629119222e0ae41c083df05420a944d3899f007623f44aa89b113524bb44cb89831346199c3eb86db009a32944d989b5193e33d45ed8c99209232ac8f989e5027d4fae06a80d3050615b42d193eb01fa4484804874900a64cdc04193bf0cce1a249f693f1934e267c4cb802727df045c72053ed865a08d400e82a704be0c2c1ef835505094fae07e81050ada0cb439487070942446488b807907020f7c15282a1134e268c97686670d164fa67a689a481ab33f406a53e19bfe009a8c5c5732316184a9e3c9a7133e009c4d193c713494f561b0814f06b54f4e5b68b71168a2da459393c78f9e1b6c9e35347813a098a99ac68b13e21ee430940d581aa129a953c633166548c699a8b62a44f368c5d7460d82ea1a3430b40d58e82035220ed2a70039035638380d30506035489a8ccd065a128c03a8d1717da20e4069832d0506035466691350e0e128c03a8bed0e861c0424293bf17de107433386890d1a349c00e82a707ce18349134d279a4e269a20ed3bf226a345c39486130c2e155491880d9083a4ecc58987cf250626cc56292e797b6383a918c32d06c20f549d990f196262c448788251043226e2878c7cf13662f6c69b4bed903e2fb268bc32d07fa426468b4beda1e21c040699135050612145f687c31006184a5f6c7290aaa1ee497389f10d3218345f69230a67b1e34903441d96ce4a0c59940d5865a144c20e91170e0e0f7c64b845302ee197c15282a12585034e99e80d327a615b490a93d5224a402403a80770a364d1c2e987df0c2618640418eb30d52008406a809d0f1e4f82737c09d1cdd4f9e92b937ca7cb491c94f93e3a69a4daa9f0c2af0ec54d1e2b693670b454a7e9a389d112f644745888769253d4cf606993d30bba418490a933d0ada40249b3529f88524a7a9efc9d111b63cba9eecd7b15794f6e9a38b70a7b315b49b391f11c3e4f5e04d924ea7ab206406953d3a42a129a9e6c55712794ee63198b14a42b1d040694dfda7262d12665d215160d2fae1b0835b074604221e2c7c10c32020c6fe40d381a60f143258cfc878b4f340698c390a360f1438384850e521d0c67e859d0c822fac6658afea62334dc5b34ccb83562c4c97992f5065e269a5f5c61d22ea19045f585ab057215b42be85ef19960c4c98881ab25b627cc51a8a7115e22afc5808af915ae3c8c1c889ad136626ac4da8c7719ea30dc4b387f11d2a3e8c1f482d71d124eec1518e59173a25a421780b327723602988d31125e9332e30e8ccb03561f3c5809305935a31dc9074ccb8c3a4c441b0835f07d20e0498287d097d70ae43e789ad136626ac4da8c7719ea30dc4b3907d17d60c4c66581ab25b627cc51a8af116022be457a87f11a8632e433987891fab3f548754ccba5e646a497a91ef05ae0cbc049809719963d729e8d20f16294dd63bd937498672c7c59e8b5715962b8c36d8c32a79b4f349e7c82116254f3606983c519fa167430e87070e521d0c4108beb962a1f3c4d68c771ace2fac907cd310fe12fae1b0836306622faa872c7c9101e394429e84c09a634c745774ced960e37fc58442b381262782069c2b31f5e034c67683c505661fd439490e51a6212848538743277534c639492f70e8620b458b8d311622483c58493c98aae2c1a907cb0d15372c2454d8b04a31716f43e150e590560aca7cfc77b172533b61e280d305661d0c6764e878cce3aba676c7f50e0220b44158bef0a26483a2f1ca9f0e450ace06983c5090a1ca42f182b30e8633b474390e51f3e462c9e55347a5e235cc9a353bb83564eec933518b890a3a1c8728f5d1f3f16ac54e8a1f14c22c0c5b78b7115aa2ca45ae81ab23be0e2c12c83230f9e2aec5ce89ad136601348dc8427084a31dc63f8cf5195609c426d8b8b209a0b042a38bac9d0f4ecc7438f5d8f9e26cc5ed911d23163d743e74d47871612dc6a34ced878a1d0c2f180d30e0e1ca46768f9f27924f2e57f8b6715a21df47a0cf411c1d4f267cf92f71a6315cc69892e1a31648be3be8d98a3172bf49b78ace9f3f121497b93bf16de4b6c8d893c89a8f4be43ea4ced878a128c03a92f701a61d0c15985e30e0e12143948ced1f3e351c9e087cf0cce26b44d989ab0c2e310c5ed8c37249e37f4986911d2306462a6a3c7290bc60f143a180d319da3e7c6a3883719da3e7c93389b317b64474774842925c13e7e57f8b6715a22cd45a183231c1e1b6c2ab8fcc9a8f1ca406985e3078a1d0c67682b3106e128c97b87070e021ca452d8f9f1a8e185c2bd922e99db)) (q (ReplayFast.packedGroup 6 0x183c97b82132422183c333922107ce20f415281cf012601e4924c1a101ad488619a83d1134e269477493eb0ec120f6908860f13fa22dc1f382a5055601e493a883d034230d436385a2a423186489bc3d50ec929ae291870113fa034c3c6869b1d8a1d849b6809514d6200c45b42138666084a762c69b066a05dc01c92749cd7148c309851325a239ac06a845501a6148c8d182a50c2a05d430984f5050612143948ec507be33646e892949d8b2f345f483ff05aa2f8c3768ebf1d8a00725f1c9a7133a262c4c1925304522f8a888c78d222139ae06984550a46468c15287010ec21c1c94a845501a6148c30984f50c2a05d48d182a50e021d8468a8707179a2fa41ff8bed137111567358729226e199c22a882d162e4d545894ec384be0bfa734cfc917bd29fe3be8ace88ab148c06991371efa020c3338e6b14fe0ccc0fa8455050612143948e6907be0a9c00e86930d12491c9e992211d853f5691b87cf136626ac4da8cf517b630dc4b3907d24da1fec4db876905d61dd43f7802f14aa2d045918fd516ad39a673492d100ee115473580d501a6148c89b8f7d0c3205bc041866714fe07d414184850e520f542108315248e497c91c8693003a097c90882fea473491c41b93d324431f3c4d989ab193e33d45ed8c5720fa49b43b4877514aa284c5a08b2316ae39047e48d0d209202fc41d52118ef63662878cb0f21e2496a89bc4550a464cda878d253135a22c491b8b0f24a2244c37f4ea7961e0b0c3b487e09cd729fc22a852301a60a0c9d181751cd24024908801d0f2a0a9c12f830b05fd39a622a874894ff148c06980d50e524bb43338f7d226a269c4ce89a3070e4fa4069852308aa4bb47be9135012a205498a44558a46034c06a84850e521c043838a7f00420ccc3a180551cd61154416882b0fea0fa4205840d198a37c485892f70216186404183d5043209449a3866706661aa41d7918b02b639a49269267135a26cc6218bdb1a6e2b9c5998cd5156939a67538b6e88ab1c043838a7f0e8639ac069852306661f0c06a82830e5239a47be86190106115415083df07fe1f2c9df883888ab05bc7be8485198a199c19990ef083a0944108845516ce330c5b750ef8cce1a4c3448fe9a78248e222ace7102de015421083e90cce0ccc3e59183277e462c2e1845908aa05647538f77a5aa37b2753caed16722aec18d8c3e9cd7034c29183330f86200c734c3330c2637c470f82a1249137c630986150a2605bc03c4a7f8e0e1c0429180d301aa121439492ed0cce3df489a86190106269c4ce89a302de0e1c3a18983133e4fa44d386db12aa23f401d8667102a1a54345831b1362009c4d487d3096e29fc4d989b5193e38746628bdb12ce38542b1856105721c8c7a3913710c1378e19a87c299d70e446f64c83a4421da448947e196ce2d7c57387e1159d2fb615082188a4715b425387410ada148c253443b934e26744c589830876268a54dc27505fd244e9a18ad28fc308a4806460d99d627fa291c56d25ee15cc2bd85550f7a035424287290c1a269c4ce899f11fa25540138387096e1f544d689b313560c6c67a8bdb18ae26842698d0d1b8a268c291875f0ef643ba306c0d301aa1c1c3f0856d1eee4bdc2b985e51056130c251807700ea0a0c53b8743106e1ca42b9856d0bca4cd430687c10aaa1ef42108211083a4c943bd93b316261f3c4d689b313562f6c61b87fd162249fc1b789a091e321a458247e18e0e15ec2b9856d01aa121439484a300ea042c3f088f11226269c02289bb133a011c01383870faa26b46218c83132e054c0f589b89227034c2b692f70946145c03b80750ae6130c06a8283122620dc21049138c1a1f043de8211083a1e7499248f18fc215ec2b68555090a1ca497285730ada03543f092f70aaa034c242872914ee1d0c4789239278248b43e789ad1356310c61b930d0efa30cc6a18b2b1bfa3752478c7e10ada4bdc3e08bec8fc320ac06987f5080615b406a857b094601d40858555090a1ca43f089a7008a26ec4ce804701264a0c07481ef02a6265a3f0c5730ada034c3fa840301aa15ec251807502164bdc3838555090a1ca453b88150e860154478866721621f840a9810d122626ac9298b2516862dbc5b386db0efa37c2489c667186e315c2da8b411cd22d1a3f0cde316261f8492948f180aa15cc2b6857b0216185c0ba83d503de04ac0a985730af61f043de90f11bc51f864d689b3188633d49ce8a9b2079084e15683e681ab034c141832d01aa084c28d859d22ea445c7358452842703542b680d3065a084c3f088f10b361fa43ef84a506be1f0c03b820d0e8e0922478c0d50ada168c07e912111e2034c10987e105064024252933722aa3fa4753891318693a9e3e386930982288c2e549138426121406980d5199a15b43f0912105064cdc33390091fd229dc3a38729248e498c1068ea7161e2c244898769247e2b4a489ca9114aa2c8c5098ab5159e244c81e5263865a4afa7f4c6670ada020c2d180fd22420cb43e290e50d321f0c3688fe9133e265c01386ef096e3b544a48bdb21821d1c8bf4fe994ee4ce2478c83104251f8619687010e0e12843e187e12231084e0698ccd01aa15b424288f10b36498c8049337226a084c7f453f1846a3fba9f7c32d07fa49927f4c32d0e521d249f7923727e2086c11a8fe8a7e3) (ReplayFast.packedGroup 6 0x1b6c6a3802690a34be43e744558606146c141860301a601a461c80d50c0217fc30e84850e52494422a87bf066a425c3b289a71d760e1c152802722ea214222ac51b0c0601a42ff83e70fbe0a948ba8cfa860711542bc84770606184a8d7cb01164e2d145ad8b37096e19cc19191aea6af1da45ab53458bc2448294fc5dd2551498e3498697003d3ace19687c294e746ec59043c5a54e2d5a182d19d060a01e2181c303104a115423b8479094e498c9ab83030e8e1d043338579004a008c2428729106629cc255807500ee296c1e28eb304924e8c9238beb269e06ac4e8896f268929ce18187e3060611542bc847708f2129c93188330e8e1d04333872914e6491c94f8eb4a4c70c0c41283030e8211542bc847708f2129c3a38485275e0edc9318b0f24c20b0a9d7c833060549c693882c2a6af20c418153479c1e2b1a938d27113a24d3a181c45508ee15e41818612a0b7173c82d85c4a6872c8c56791b915694aa63d386cea0b71764092430388aa11dc2bc80230606416c30c8083255149a624292470cce486c92f926927a61f3c7ea89ad18ee143c3f852fd96ce4b0691f8ad0a55b4ab44d587cf16254ab661b8c57269e2ca4877cb4710b63432690cd211555416e82d869908aa15e423b8083003e009423c84a70606008c30c8eb300e60ad4141882126761e5401287430f524ab282dc28308aa0c0c2bc8477010611e425386190046416c759819321de4b04333872926ae491a960c6671c361ca41c092c1248d43be24f8025004611dc2bc86191d6601cc15a80830cce1214394874321de007c5fecbfd162e4b845894bfd8e860c343ce92ac86070c0c40a8bfca3232b741148ac49eef1fd424d919097fb115423b8303199a11e425387291eee100c589866717fa2c5a93bd34316453dde3fa830388aa15e423b861902de11e42538f770d2a1a2c0418699003e0a0c1814c838f9e26ac5cd8c83167e2acc5728117183d0c0e93b8667090a1ca418192fd16da2d1459b87cf0aae26ac62b935ea5fb48c4760876912850c0e93b879508f2126c3a4807906064c3440183d30f8549de24e8079053a1c1c18382d710060f4c3ef5239a22e0f7a182c29d06093dde22a847708f2129c2bc80830c321ea43ce816f0cce0a0c242872924720f549a3925f248e3ddc88b83fd093620e48778687003e250c17f92fd04a21da493b4f778e52121492393af233a126c7bb8748a75f199c6cd53478f521e7401284850e52127c3a190ef258f007c956c26105fd48e614192ad2472491c956925f065a0f7c95686670e524b1c24d8749275e20e43439346a5fb2c8459f92fd16614ebe333883710ba318c0ea939d245e2da45ab863324e6259435c539da4ae37b45af8cc306d248aa963c32d00f20a74166801f0d1220e49de8748a4734ab43d4879d0506121439492c72472007c98680790936491c7bbc6671eee20e4343925f268f48bc4a1cb2312864d0e5998b41266b155c6864f778cce20dc42e925f1eee4cd491b87d11bda26b492b90751162310c37f8341259a4ce63f7858e9eef3ddc99ac3871d7b2b9475e8aeaa61b0a7454d82d6a47348dc33384850e521a4c344924724be20e43e789ad136626ac4588bdb186e48e493687fb0dfe088c83a52c78e924ab624287290e0e127c24e90ef00f2007c14e91aaa52b0e2c56051878ed248926cdd24724be2ff65ba8a6ba69a37b2291c9d10db625ec47344a78af2020c4fe82f7003d115622a8523252a115441284a68fbf1c043e144a794d6034c06a852308aa129c7be861902de449403b88330841129e53584550a46034c06a82830fea129c9768df10666461a253cf7d226a020c25386990fbe0ccc6cd801c8fbf268c4d887412559129e7be80830cce0edc24287290e821d1c25392c706660f7c1538217003a1f0c34982c30fbe168c06c8bfd25cb3af45724bfda48e49c45fe89d125ab36145674bfda46e49c44e887fb24ae1df41148b23168212dc5fe52c78e8e44d439489a3134a48fc4c14a6b88aa148c53592958c26144c8924c359d7630d2535c28301a64944535525b87ba1d92735c76507ba1f0a535c4550e82034c8049135012e02542918083107b20cc4f044558506034c22a8e6b24a2199c29180d50e5220f453592d10a2644d430c89a7133a0f541c387630ef61e346f689a4a4a329dc30782129c071efc3078e02907b20f4735866708aa148c06980d5050612143948e5b14d64b4427e8513226a020c3fa89a7133a23f44aa8095133e26c44c58097070e1f444d689b3135631dc67a8bdb186e2e6c62b8775249a269434a868b238226a425b8e411f9238dc269854517bd493618d86d312aa23f401d897d1b46168448c89b91a263a5441b89a8a2ff4cf49038d832395396e1998e5a94d71d2441ec7430e0e1c0473584550a46034c06a82830e5220f43fa8a6b06660ab4108821894d727f453584c10cce45fc289860f25ee0f841f187bb066a425c15289a7008e00ec47e8955130626944cf89b11dd2499c03c92ff04b210c42178c9f1bda1e1c48c924d0d0e31bc4d48997209208948dc524d986a4ebc963517fa26a020c3af917f134e26744d2877b19d529ae333878d0d361a54762936d004e269c4c1899f096e1f3c4d989ab17b6315c86087af1a1920f63808e6b08aa148c06980d505061ca453592110a26))) (q (q (ReplayFast.packedGroup 6 0xcb4166923884f32c3c58482c324e219cc9ab424b81a61d04804856d056a186c181851b20c6465c89391250c8245d41418729170a2ea417b877b0f1e1e84167801f037e11549b589d112f62c245828b0f01ab1b4c47340d384960c0c069864b22ea1674326856d056a1874141872913e21eec06a8023004a11dc30d874904f205e404c8c39056e33ec11f937f06c20fa49844cfba46e1d2418884850e52208420d925f05ae086c89c4c83a6ae2d5261cc78d170909e614182b504960c0c28d80d320c6035423b843b22ea1d241888597101e27c42b6861b24021eec3db864b0b3a1874394931b02ea30e400f8795053a4c3417f83e904a209dc13c925f02ae320a21dc7930f4e150206ac3030a361294069c3030c96127c06a86410506092c2cb90e501a61c1c38091750b3a193415a851b0c3a121439489f10e861eec0348055240205dc3048175263620840f78153262e10ec150821907be09441f48cfb24ce2db45a18b2515a22adc25b87f1022e45bc4de4cfb935a26cc63b8cf517b640f43f88b45164e12dc5f1c6db0e4510ee4c18027133e269c4ce899704b23c8c25b811722de26aa125c3030c9645d432685970ada0ad428d8283049610ec83185c50f6e1eec5f184770c364c6498d8175267630e68ce83df0f4e1e7461ac29d261d2f8e125856d056a0c0c2cb851b0876418c2e287bb0f6e192c8ba8283090a1ca406980d525a20edc03481770c1211e498d82a107be0fa48ce8ea68877092c18186410c9645d42cb856d056a146c1418707093e034c21d861b02ee11e41508d81107111e602580470b8d10ee3048a6f00d21712125c3030c9633ec32091750b3a1874394824b08761d2423c83cb27a511e623c8477170a2ea498d877b059e0b3461a836307020e7c61c922d17c64a8a61acc35245a1f3c5f1c9ab186e4daa21dc24b0606192c67d851b0506121439480d301aa4b448789175054a351c3df86ed214a05dc5f1424b8606192c67d86410c3a1214394824b08ee11e45f7924727a6497c3e789b313562f6c61b926d0ed22d5c5a086731faa32e2125ccfb0606192c8ba864d0a360a0c242872901a60354968919d049635c41f083df02ee0a8421d4d71876e37441998335060a025c16180932625092e8ce82a51cb6092c6c04cfb8606192c8ba85970ada146c30e82830e521c043838743093e034c06a8d711b02351c9e98cfb0f760f7c1f487f1138625ec64f925316de2d0c592926b16cd351e32091750eca18246a390a507c60cd49108027135219cc4d24d818626467416b4d71893e1d0c32091750b2e15b428d872905420a9467d806902ee269c01389a3133a26a44d283870ce63d3267dccfb066a1f7a69ac74109552ff6167876497cf46741f147e190d212dc6f744558fca117215ac2b50606180c30085ff0a36187414184850e521d043a3912520c6449c2558055004600942cb864d0b3a45d43258641103211543e3869724962a4c3e182f70fc20cdc4198125216235c23f0c3b7053a0cb46e882c307c60c141f48b0f0fe21da475e89c3159e0e0c11490f288ab0c0c15a87410a3612ac320864b22ea1d1c3018283090a1ca422a87e1142b20cc9f247e18cce0edc852832d248e20cc938445586060ad43a0851b224e494215ac3030fc2146c25582b5105a2c4c15a874308aa417414183030c062edc50a926317ce199c39492e117fa3f4415a4be788162f9a50acbfd056a1f8482e8a1497fb205415a4a158cce1ca441692ac856b0c0c28d87e10956285469a905d0d2a115493183030a361f8433281a5033e01cc0be80250c06199c30e8283090a1ca43a18d81056a2ff26c0c69505b2199c1f18c9707c20bb418c883908ba0e041d9812d1b022d9c9608b6e9b03199c93389ad136632a45ed88231b024bc45b84d81a4ce26b463b87f1059226d44b389ab186e26cc67a907d1b0229845ae8b2923da1ae46f5c1af21d536066f6877d14aa2d5c72c8d809a6b0c0c28d87e1142a19940d2819f0346417422a86670c3a12143948deb104234d44009261246134d601184850e521c1c3a185e500aa200469a925d06c6297c0a983b4a4bb4cb47f4cdc3241d34d602a85e50cce114c52f83af02ae33b45748b35168634d455b4deb890a1ca47f44d9b8f9637aa50ac6c306051f863f083030c96165c22a849f20ba11d46cd880f1429366e82e83030c961f8422a849f0c82366c90dc8212675366e24f872924d11f8614183030c0645d4852832d0a36192c2cb8455093e417423a86670e521f844079263053a0f8c8ce8d9a8fc30a0c181860322ea4294196864b08aa127c320859d0c9a165c82e80230c3a12143948a5f24364c543ca8821060e0a7485882ff07c609441f487e104ee09e492f815b19071f3c63d88548fc301543f08153262e320c92e521b88aa0c0c320864b093e4174333861d090a1ca490d8fd5a48e4f4c92f8fd51bb549463008beea0bb1154181860108f22fba61ccb171d6a37b44e88b2520ba2d0a61acb15241e270c4de8c9f186e1f3c3fd8b6e88ab0c0c30185ff0a36187414184850e52034c61c806908aa30d49a08bb70c961f7c6a383351376269c75d93e0986b146c251851b0c0601a461c85ff22ea19046a390a5066a4b4467d8c349a8f0ccc15083e6986b025498a8c3499f71ca43ef83331346269c75d8983133e) (ReplayFast.packedGroup 6 0x293c6ddc4f1003d084620e861d0f9e26cc5ed89ad18ee4bc43f883e92522108c10887bf1cda05dc1f04211883a187482d8211066602b220ec0771b75084630e87cf135a31dc4d98bdb25e21fc4948842307d20f840cc866500ee13f42119267135a31dc30e87f107d20f7c4e683e102ea18240bb857320ba07d4108841d0a3e187493389ad18ee1fc416489ab186e26cc5ed8ee920c637cc5488a5514262ccc5738e59085e0fdc7d54df3884631dc30e87f107d20f7c148886b188615cc3be86db151634dc3ab8043095a153c23485cf00be37ca831cacb1c1e2d5a82ec2b105b2025424184ad24ce26b463b87f1059226d44b389ab186e26cc5ed8c431dd22a2c5488a5514262c8c5678b3316ae2b9c8608e591f460fdc7d486df1f8539b637386e9012a39b282dc7b70f761c3c93389cd135a26cc63b8bdb25e21fc41f483df08464a4281ecb35164a2d9c5a1922d2785349e37386e91a4e3f56013867313513c8e6a18c329d7b1edc51d85ce900334dc4008ea78c66153a74cc2b5107137ce6f9886b0bde0f841ef86090522120c3ab804709c207d449289ed002537be30d8515222e365664b83e505ea0ac215ac837056935b659a8ad1164a2ba455b8383063609646404a158bb207ac9544951959e09649a148018db634dc54587570ee214ac851868512a2230a15ac2b5179a1d0c06987291ada2854400832d1b29366e8b887c30e1e15e411e89a69b2b034c6b887c30e1e15e411e89b89ae31b9c478c6e9137120064788801162523c639493b290031ca492989ab186e3bbc96b89b317b629ac3fc880111e22c4250acbcd0f6e1ee43dd870f0c2618540b78a15048a08f403c84eb278d28564e68d5907be108c50a4d6d856a2f343a180d30e5215cc9df861514de05bc0ba8d6d065a35c42e78a3b0f8535c63db870f0436091411e807909ce13ac04a89a708f2267c4c185d904b246e486c4d6d856a15cc30a817502de4efc5378bcd0e86034c394905b0f6e1eec38789cd1ab20f7c2118b1323da2dd496f4d5985aa108267dc17717290ad641b82b4949f26744d3898309570e2c90e42b5962a1ca406987430c86191c03c861d056a12ac88b832d048a44641b0870f0702036437386e919f6108c97587d1135a26ac6218c37266235445278b4699f7325c0bb8b13004e35b44dd44ab96122c449d98cfb0efa23c215ac72901a61d0c321864700f20ad42b984ab222e0cb412287c306c21b9c37493830b9e29bc66b804a89571ca406987430c86191c03c82b50c3a35642568a6f1ae227445888d95084612aa6cacd9b095a35c44e187f107d22c442b9861b02ee0f7c3df83330e1e012c1308cfb05a212fc08582ff0ef636526cdc5730c3605dc150829d009612fc0854d7192f6327c929830316dd35662b986c90b8934d616a83e294771b9c3748046856b1edc3dd870f047609144e682d507ca0f7c0bb860903920ad250ad2eb24a6233658889ab186e12ae67c8b16856b108c3dc87b70892025424184ad05690c0e5458b66856b33ec8f6828395162c4213cd1a905ad042e2bc801f02ea186a069c3030a36034c08584aa84971f1c2e7410b8606146c0698d350216092c90a83030c3a0ad4069827908ee11d48b088170505042e069830304f2092c90a810b0e0e009423b8bb7004619442bc82b50c3605e404c87cb119a1c1c38082b70a3628ec8d5410b8606146c383824b242a11dc13c80230ca215e415a861b02f220b40df8db90c8a11d406985cf26321eec2f68a1502161d0c61a4d4788522c5a61ac0552109285685393d485071214394828284f3092c90a8477056a09e42bc861b06060664069851b103e1992400cac716821f7e12c927e88771fc440042798496485423b8579056a008c18180d308ea009438387010e52233430d819902f2026428d80790c3a121415b827905060c4c16b91a91b350a0e6768b1284f3146c0cc86651b721b242e3424b81a60ad4181851b05061d043a1824b25ee128c4f8802508ea01a421d8261033205d400f80790f2a0c1c74c424b8e0e034c15a83030a364bdc25180230af211d430d819902ea01e413c824b08161e9c3ce8c35235509e63838453065a4464084814f0fbe050c2e387ca8497034c181851b25ee0ad425185790c36066433286ad0e0201e498d817508ea00943a187070c3a0a0c24287290bde092c2d58261106e09e43bd87a1162a351c3f883e9142a0b5a6a3d3231385285667d82b908be0a4414e8a150a3e007a67dcbdb13664c8250aca1516de2b447078b66942b499c4d689b3188631dc4358cf50fe22c4436d927f1f0a1c7c3ab84e112422474487854f097a249c83e89e90b1e00ac0c68d128a9f096456242798af2186c0ba82790a9e3a6400f424b81a61c0497b83030a360ad425185790c36066403c931b0e861c1c30e84850e5220041258a150ef62c2467d897917b6310c4d992531ab22cd267dccfb10d22c946ff8b1899f72d9c6ff8b32942b034c181851b056a15e430d81990cca01e40ba84750c3a0a0c39482790a9e007c14e82ff05ae09441f487f1138625ec64f925326222dba2a7c54f264909e63d58307261d092e28d88370cc9034e15a828301a6092c3e289f08497034c15a83030a361d0483191970e8e190432591750b3a0a0c2428729049628541db883308aa09e4923445588a6)) (q (ReplayFast.packedGroup 6 0x315c3fd87ff19a21df45488a1316462d045678fc9096e39046198d0c84230234333874301a61ca43438303065a084497e86670f9e26b44d589b518ee30dc4b387fb0efa1a1c33393970ae629545098b6916462d5c291859f0b4e16f407e87c30dce1ba44d142118e521d0c04686670d0e084497e4a01a2fa1fc2181d2fd06061bc42be85730f9e26b44d989ab136a327c63b8cf5186e32644b387fb0ffe33449cb82eb20ea1df452a8a1316d22c8c5678b571c2a3d1c291859f0b4e175406c8ab5194a013467b81b91e9e2e2c35a8bad12b70fd43f845238ffe1fec175861d22ea1fc435c82b912b50c0e1088a1714b22a5459a8ad1164a2db45b38ae916b218cc3be8cc30ff609544e889cf13aa24ec4bd8c7712ce2ef41818e951ed212c43b88ba084231f3c4d689ab136a31dc61b89670ff61df408ac7ff0ff60bac9cb8a5514262da45918b3316ae18cc500408d8e86034c394808d022a4ecc56a8b6b0db62dbc3e789b317b647cc4d58b9b135a2ca42b6857d0bde16ac12c90c1095a12d4258814702c23a3c55d8ebd170246e20a3cad504b22dbc1c58a61153a2bb48f6831b183e26840dc80bf2755045608a808d0ada1d0c0698729028e084474786af22ea091438786e70dd2268c3be852322e11abe2cf85a7020617aa291c64922ea091438791190dce1ba41c0899f004e26a43e886730d5d08463948211164a2d9c5a18b590efa148c6a142118e524f4c3e789ab18ae30dc4d98bdb04222a445098b2316822b3c5ab8cb90ce612dc73e8e411a1a3f24619c1b90f5e158c2f142118ee2084215ac789123108463e789ab186e26cc5ed89ad18ee1df45458d3719f21dbc6198f230ff60b9c5408a0315be3a5484e4147811a15b406981471d1e0ad468286130b4e366c1084e8f865a15b40108177179a03f46f786491c37091422942b5865a15b43249175222e09141b0870f0b321edc15a4d9b811a034c0a381610e521d0c76987d71b362c8c5678ab504b246e410d870f0dce1ba44d18bcd01fa19242294d9b935630dc4d98bdb028e0cb4046856d0e522a2c67c84ad0846366c0108177179a42946f74d9b811a034c0b081150ada3af4387824522ea34142d38e4f10720d5c1ac8e1a828f02342d581150afa1d0c39485ef028e296454a8ad1164a2d9c5748b590db60e0c18d82591c1e330c4bc897f130219dc33c89351236238460f8377017e10bc4368883114604742328a18828f023408a874301a61ca40a342b5947617220a3c7cf135630dc2b6814719f20ad4211833502ee2f3468bd0a522e9051e3e789b317b6418c77489ab173630dc67a8c7f159e2b9c90b831b04b23964217837b021a345c2ea859f028e172268bcacf164629545488ab5268601341128cab180209c215ac9ab186e26cc5ed856d151633e425684231d7a1c3c4e68b99056a17542cf814718912e6668283e311f30b548ba42b5a062288c2d385cf028f187482d4115811a15b43a180d30e521ab43208c5d179a184c2cf85a70bbe174406c90310422051c54e8a6116d62b545948b4715761b6c25b8395009a1f544d989b519ea2f6c64c84d909ae1c7c8f9813b0a4a141408a8b990a9508468b8870f048a08f432f84eb134d051e19687430e521f2c76987c30fae1b9c37489b313464b9c4c1408d8e86034c39482b51d32051c68b87cb27660cb447c857b1b361f3c618808d0f7a15e42bd870f047a084268bd3b3207a1f3c4d58c571a2e2d045ab867324ed345e3e789ab186e26cc5ed89ad18861df45458d3718663c8c3fd852b1bfa2a045018ac716562c6c56f8679177a12c454f41479d320ad43a183b701a61ca42b98147067223e454e8a1f16722dac5b78b5d15aa2ca45b882590c661b6c3e789ad136626d46218c7717b6259c3f887230ede45f40c681890b1e131c35f48f987fa0cb419c83b70bde023450b8a59152a2cd45688b6d16ce2d6431986db0efa09647078cc312f22f6c33b8679188631dc43589d30fe233e43b78423085e45f41ef8b8b031a0a4448f858f22061d5a046c7cf13662f6c0468bcd0c2618540b78d17048a08f403c84eb0423260c70789a2811b1f3c4d98bdb20c64bc44da896713562e6c61b89ad18ee310c378861d0fe23e8c164808d08461ff499887ff19f21e2433c8a9114aa2c8c5678b8b071609641bb894b0f6637743bb408d883a26ac61b89b317b60ff419686f1172a0f7c0bb816f0c12345c7368665047a13f415882d9012a120c2568a8b152229543bb8e590119051e15a8743076e1ca40a38a9d143e2ce45b58b6f16ba2b545b88aed0db61f3c31989ad136626ac63b8bdb17363a543f891f305921dbc5d688f90421200610f831f04aa219a108cb6f15da2b541c891ed08660c6c12c81b906f5051e15a87430e52051c50b8a59152a2b445b68b6715d22d641c1831b04b2383c6618979130219dc33c8c7711c23a541bb876f0ee23a3a0a3c5731d320ad43a180d30e5208445e686130c2a29bc0a38ebd1001051e2b987bb07b22fa42e285cf0bda051c0a48e1a90031ca415a87cf13662f6c3a1857301a63a64108861502ea05bc3098bcd135630dc4d6886b10021f0a6f9c4f1012d200697884dd0b560edc2f7905b0e1e27346f98079048e139c103801d086a0c3417f877b0ffa1fec0de906310024a9a6f9c9cd05aa08ec1ef8423086a) (ReplayFast.packedGroup 6 0x1f3c4d68c7712a21fc45f28c91964e12dc5a24be593662f6c4d68c770fe22b4c59386db218129ae19683d5056249043e188031bdd181e1968d9502ee181c30487c30f9220141ef82b1013a025426284828897208440f8743139a29ac123917506662e9c1f283df0c0e112a535c743139a207c16a823b083a29ac37d856d08462014404843f0882293c3e1801f07b213c430d4a6b939a33ac301820787be1eec4f8408d81a6023410386e50e1e3d3c2e1c6e50e861e747c14207811a20b41038b168507026c2244207811a20b458982070e061efc046882b105a1d0c3948283199a10244ee835b07021f5c4d58c370b86199c3018c8b08461ffa2e1c6e90dce170c04b80f507690a0e103808d105620b43a187290506199c7778a6a85071ba437387bf050647342e1c9df0f7a193c3258db71d7a349a141c09b013a025c0bb8bcd176e11248524207840e3f440464207811a20b4589874301a602343878f4f139a20ac41680550e520a0c01083330476081c5db87f50f4e1e743d4840d00f214742738f4d08460f3c80181d10cce182c3548be50b7a170c1d7859f25023242801c6150ae6494c4d58c8d986e323467c92b29e9b0ccc1f382ff02ea0072141c743011a034c3878f4f105a3bbc4e68729048e0b543fa86fb0506199c3018ceb08463d347d546fb866a1bea7a7cccd048a2eda141c0d3011a1c3c41687430e521e9c3ce89b924a626cc5ed82831e9e494c4d58c3708464b5a7d5d21715cd3d3e12382d1139a33ac0ba92c6850713c42a084ad05053b6e88b83e09bd7327c69c4c35a2ea169a5ccc32d02ee37bc5e64a3f8af217fe30a861302de13ac03c414782ee2f3485283e10c3645d468081a50a2a1992046c0d30e521d0c04686e506063b840a391cb16de2ca40ba85ff0cce0744346869704262d1c3e784b71356315c8278d0d0ef6155442d8761143a0a9438786af048d17fe37283031dc2472c0ba85ff065a1c3c122823d147e15cc30a88b70c3613bc27b807900d230d44d245ff8dca0c0c77091cb02ea17fc1098d348bff108c8f64147811a1b9477083030e86034c0a38b990a0e05d40e88697042637ac1968c97214a17fa6f5c1d11a6b1c3c675c9cd1a6a091a5ccc147011a1b943a180d30e522e64196870f048a08f467586971c8a17fe2039117240e13bc3cf851d0f9617fc3e14ceb8cce1b947708303003e006c97f84230f9e26ac61b917f02de101c64b45cd873617325ccc6e51dc20c0c513866717521d843b2877b0c1e2e640e890d1042648841f34b998cce007400d8fbd19d6260a0a3c08d0dca3b84181874301a61ca40a3850702ea2e64196870f048a08f451f85730c2a186c45b90a922ea13bc27b80690cca269c61ac1cd1e9d2e6637283031dc2141c38781750dca086c4e68ba90eca2e64277824700f237ac1998213189a46949018437038630d46b64deb939a2e641238079066606941f24b9985aa08ec1f28335134d141e00d8c1c828f0234372874301a61ca40a3870f0436091411e832d1bd6141c51fca3f0af215ec0494a3f8f9622da283c6e51dc20cb41818d1b003e006c8e089551306267c01d84b70f9e26b44d989ab188633d461b8c571cfa3eac2aa856d1a1a3b6c5cc89bb0ce61dec3c485071e7e1d7c90388491a021844203892b147e136402690d903d203fc0d34fab803e1b9445b91a31a02122c79f867322fd37ae19686e51dc20c0c2b991a30f9e26b44d589b518ee30dc4b38deb15a62c9c68d817504b2186c8dc84ef09ee2ae403c809302463d3e0d180d68423155c6e24147811a1b9477083030e86034c394814704213c8e211877b1c15084637287cf04221c3a706c761054a34048d14b9993662f6c706421193662f6c4e68ba90ec21d943bd8e0b08463c8c10881750f820f9a108c4ef139a3c8c0ba82110c2a2e6486286649e47007400d91c11306400c4cf4ee18f2243826f5d1a31a02187419688b70dca0c0c37887f105920fa473d8deb02ea325c21b88389cf734bc73d4deb9a0245d430e874b003e006c79f848b12aa00ec7d18e590cca481c27e877b0eee1ff44c48d9b885e2462680c6431a01051e3a180d30e521f3c4d58c37028e1b94181870f139a1d843bd87911c0227342b98b9902ea366a0a3c7290f9e26ac61b874301a637ac0a38e99906e2c126f5c6e50e1e15cc18189cd0ec21d943bd879109de1ff42118d9b02ea18541f18be7174d366e4e68bab003a1eec67bcee1048d051e3e789ab186e051a62cca6f0b9d2eae00f8db321e90c0e27a878f0ebd051e2b986e50e1e27343b087650ef614e43c88a6f0ffa108c1089181028e3ec2108c1751a6a42a20a3c9cd043631642e382590bb246e441b8aa6811b0844594874316d60234069872906064ecc2be86db16e22b545b78a1f153a199c2f785ab0d0e1a4c34b8b5d23960b643e789ad136626ac4da8c9f18fe2f6c5cd89671c2a3d1c1c58259218249fc29684b1028e058455d804d237209c41608baa986718748ba87f10d720ae46f5430396de199c39487cf1356315c877872915aa1b6c59c8b6f0f9e26cc5ed91f3136a259c4d68c77193e2dc45308a1f153a199c1db868716ba38547a386330fe21ae43b890eb035e45f419c91ec8423084404686670e861ca41818b2516ce2d0c3be8de710d10c0e39486670f9e26cc4d58bdb186e)))) (q (q (q (ReplayFast.packedGroup 6 0x296450b877b0f122e2c5d6817d00f219947ca8bcd134d46968ba91a4a5233abc57d528985464ad2940c08d0e9149d661a8078a4e33abc57c526b9d2a2eba934c61d22ea1fc415283e919b1499e6828d071dda20bc9b29288a4bb445c196842324053ec600d8fb0a4a31ae435b81b11232249c2848548a137480c8c7909aa497429c3fa523999a23c943ff5231a09a3c92910c9270a91487657c83f31e49485e0648360946f2eb451b5215a22e0cb4901c3e107be05bc8b0520192961de27d9cfb30ffa0b74173826ca3db034c89c49db8dd6276a12bc2570f1245228bfc25904e145861528078a27313bc321851ca25f010c0208722a24b1b4c4d688b10ee626ac61b89b317b6368c6128c7718861fe40de91490e3e01042959103a10a21ca87ac82d161d43ce37683331cb60c0c77083e503920072878cbb7234543be3c48ea0a1cb13bc28e4df587ee37d2870c067175a24ac5c5854903621af2847c2cd0e1928063198e1520322802842c68317162eb482ec63d21aa1fc282dd2e7136540f629585ad08d612f280ac76d214540468518756a00724ac8974f838ba2167a180c77d15f90236180882d011a2c5a776c0fd105d349e69382d50dca08f485384ef22a5349e1228bb70fe92f961c08eed1da52a8e1c68aa2811b0c04069808d17ca349c372870f048a08f45db91530fea13bc8534be5860220ac046874301a61ca45f286e50b861c3a5f2d3bb17c93bb607f83629c7b1b7438f4b798ada2de25c0cca91701371e64f83ef1dd9235e25b8dc711ad373e4a891751fb928ae1c38ada91130e1c56e4301811a034c394874306021b945158b0315aa2ca46e7870f0436091411e915309de13dc03c91b1134a15ec0b680f90f86035c0868b6f0f960c8c12c838b024222240268aba9b9f2dc458187430dca034c576831d07de1c3c5b78ad515da0e44394821b1c7928ae18086e50e860234069872914561c3c10d8245047a454c27784f700f2373c5688b2515fe269c2bd833102da03e43e180d7021a1f2c191825902422adc02683891111373e0698a2b06021b943878245011a08f43a1915309de01e427b821b0e523e0c80187cb26de260c2bd8dce986b15b461a50038436454c27b84ef00f23e0c2b9900313060c8c214833102da03e43e780d7135604340908b9b1da60de2801c38b22a613bc03c84f7043640547c14c35820a30d27e8c16d0c293e160868f2e9f072bc455f896918e615ec198816d01f209643e887c301ae26cc3e58c7f024209bc0268aa49457023418087430e5228ac7c18b6c9bdf21244958dee9f072ba457f831d07de1b942148f831dd92e065c08bfe9f072b441c190109ddb23ac4e883c11dda1ff2515c08d06021d0c069872914553d769a58bc49e9b0fbc18e83c09def10a48694e138dbe3f1a6f9c2571ded28ae93389ab186e37cc3728a2b172537ce7448ee924ce26b4654882313562e6c4d98bdb0dca28d45388abf15ae09645ce837b085e37cc515c77b145537ce6f68721208a1c9453d86dd107e02d45c083469bdf135c26c85050a950c0604687430e52349c5818b6b0db62ca456a8b6f14c2287c54e93b30b560c8c1c58259173a1f442138425135a26cc4d589a118fe2f6c5cd927f21820dec3bf84b1017e1d54045886d107e2324441829510ce087408e83011f0d35b62b686412789349e04687430e52349a1dcc3f107e60ee47c28f249a4f3d749e54c7387162afa5f2ce8916ce2b445748aff0706383c12c84291c2516f62b686030b7a167a4a8d1751a091b3641087b713e2181c37486e70f7e1ef436887430e521a2c34a86670d9a05dc85283e107d22f94357895116da2b445928b59166a2d0c25b90c10c6631cc4bc49518f9e25444d989ab1bfa2f6c62b8c1d0897112c5934c1d896e343439185570a9d2f9630e917512a22db45688b2516861fc425b89c312f643024a8c9430f9e26b45f28c770fe23242366c69b0d324e9a303c6e90dce1ef436887430e521b34211843909561a6430344ab888210fc00d84aa8c0f025c0bb861b14de25445898eef0faa181c4d98abd15be2f6c60e8b9c92a330ac086931716261f5430389ab157a2e6c12c837c8d9b1edc4f886990d36208437387bf0d9a05dc85283e1084201d40d287ab89f644d2366c6e90dce4e9a225cb190c662c7a103c44b011a034c3878207047a1b3421f843908821eac403d27517991eae53589e08d9b034c3878207047a0914196844b011a1b3488b87a70a3a1eac1f382b124821f0c40186148f57445c27383fd047a05dc0ba83d50e8609844f08795012a0bfc27587ab211d1b361968d9507be05dc0b782b114d601e492080950f8613ac24187c90989081e069870f0436112c3a1808d0e522734103824700420ccc40388211ab205bc62683e7100a202422087c31a0a0ebc2aa857302561b346b689510f9e2c244d689b317b61b6c4d08c1d86362b6c7fe8abc900f0ccc06983df07ca1e9c402816f0f8601e4308851c840f1d0c4e6808d05a20b5411d86fb04c229ac2558ceb040e072c403882105fe2782255c423087e11042554a6b9be64af2255cc1d1f6212ac7de4607a43a2b02225c743011a034c394870f043620843ce844b065a091411e91750c0e0fa41ac835314d6349c40287c30af215ec4dc4d27865a18741f3860310221f2490086cd1626) (ReplayFast.packedGroup 6 0xfcc53689ef1462489a21dc9f308754c2657c8dad15c510ee56b8a3514e210ea93ec61d0e5208fc3e789ad18ee359c6c7861d06224be437584f717dd456e2b680770c82317468393b7249e456a13bc07305720384333928104ce1ca413b841d0f9e26b44d588e9186e2e6c93e8a1b14ba2a645938b3716b648ec58086d3196e19cc33b86790ae61854309815d1b7229bc2e385ed269604b41918b9313da0f24786890503f20e1c454527d8e524a043e789ab173630dc4d688e918ee1074683807304f24c3c984857b0c2a184c0ae8db902e629bc8c08eab053e1d8436887b71d1224142e7927924fa29f44ff88890ee64d22987c3111f2a485c3bd83e90fe22e4c9b44279883a341c940831100ee08fc987857b0c2a05cc755829f04f220e2987d2f926d249bc7cf8f94a5f308fc6b392171fab02540244f9b9ed6262213bcf9b01c24a0413b831100e6199c97c857b0c2a4e940b9933f23020a7c41b841b05ae09d47ea52f98cce341c188883725f14c264ce809312d20c740bc86d3120a155430a52f9883626e490bc23305460b5a13bc729106e1f3c4d98bdb0cce341c394827713723fb637682a3065e3fb213bc23f062215ec30a93a5019205cc00d9181053e1d848f082771fab111417f4f9b857203843a5928104ce1ca430e8f9b131a370c7ea498d943629745938b3715d61b4c2488cb70f9e375411189ad136615742ad88431ed6310c67a898d10ae163c3bc80e925f1459e02784da9fab187441b920e9f371ca46e185ef0e524a0413380e105721ab419c9103047e0c446b38fd505ae1bac14f83031f36007a881ca1b14ba2a645938b3716021b4c2488cb70f9e37fc6ea89ad13661ecc4748bdb115207dc0fc91490ff214bc3c483c9036e21ca7eac23f0d5a0c4415c86670bde359c16b82a3053e01242bd8f230c3613d400d8f9b835220dc3e78b07160a26cc5ed86d3225e26ac61b8da3135a22c46128cf518861dcc248907d2206449464d4f238662485a024c093012e011402482850c230e644f040e18cce02349408729050203845b186110ada46943e789ad18ee3c8c30e8bcd1a0a184c984898a8c2302340708b6325022944333828101a61ca43e789ad135631dc61b91670c22489491487f10ae60fa479191a31faa0ab4155898b1f3605dc33284ef0c353f567ea86fb0cca262c97ec4ef14ed3c8e03b82a525f918464d58c37135a31dc5b18281227218446808079179a468c0b78f231315184614082a50c224bf430e8bcd0c2a4e944c5817526194bf63f88b0f07d2360437d82331315459e5b1866705021b2413d922524521fc42b983e923464c5415682ab131605dc30d8c75028e13bc0d1807884f7034c89c87a9106e4bf2070d2810e52038413d9166a61305d427a930ca2cf199c8d286c9054a01dc8b386ed04660ccc7ca93771b024c3a8b3c667234a1b2415282b90502459c37d83ff1071459e4d4899d007623f44aa89b10cee19e43e789ad136626ac63b877317b630dc21dce95244d09ee2b686670502190462e93a5179a05d49868837137103863949281011a199c21d87cf13662f6c98489ab186e0a04369912f04f603848d18611055a459a937c9bb0c6626a2308c7c10f7a1d843b2877b0c221ff4906c42307cd03863e789b317b61b4c89789ad116230944d58c371886199c140920d055a0aac8b38f9b0cca13bc30d8177133a26ec4d4899f12aa26c41c386770cf232dc6d18775044603828b3c5730af648ec013899d1376459c4d44f9b834605bc30d84f514de051c4ce89bb135226c4049804722ce122c2e791c0828f0cd40a38f9b003548363e789b317b61b4c897866705023f5433284ef14ee1d8c3b2878f0f221edc3de861b02ee05d44ce89bb135226c45d5916723813f5630e817d02de069486283e50df6108c3df833306063b84049920c84f71ca4940866708761f3c4d98bdb26120a0413d8bcd23461ef42b9926f055a3f52937d09509de1d92140c6eb09ee0c0c770810a84f70cb4394928108761f3c4d98bdb0cce4c2493787a104f60c541409311262601d427792070f7a0d6c1ea861aa62701e488b81a306c549be36987292502199c21d87cf13662f6c98489ab186e4c4c1cc885d07fa4c54156931709de49bc2bd8cd6a4df267c022804924de32da98bc3fd065a438e8718078a62b0cb484a83df09de108c6f08762a62710ec41c53118cce42542778a770eca4c443de861aa62305dc4dc5095865a425403c5309883a0c446838bcd054a01dc369930913721bb41998fed9f2a4ddc3bd8fec9e471ef415682131e461d82987c77b04a22dd48ff530d8dda3b8400e5309a33a473442e52ff8f7a181498d52f9809e142426d51cd85ae1bec10d8233196e267a89cc55122711b26202831125f110ee33387290f3a20dc21d8d011a0e2f348d187bd0ec20ab44dc443b8cce0a947ca8ba90ec21d8c3db87bd0f7e473453786670c3a1b2430485c507ca0fa43e789ad18ee1fc421d8b2709222cda97ec32d242a445c97c80791a0205bc68383e5055a0bd46638448a5f30a9411f82d6a5d706bc35d52e7863624b2970d2c7134e36c63758db0a5bf11343b152d18ae605dc19a814718ea0f9c34b82ab00354b1e3768ebea5830cd40a35131a2622742959c303003d4ab621a84370a0d4a9e53b8177134d380690a8e01152a)) (q (ReplayFast.packedGroup 6 0x26a20f4c7cf135630dc4d98bdb135a31dc15c8339047e4c5c6fb8cd5209a18cc0f44a15857248dc13385ef0d5a285435682b90bde08fc3e78df7867248dc13389ad19aa399431e89ad11621dcc4d58c3713662f6c47487690fde2a445098b2315fa344c43091251b462fec45d88ad057608b419483c099ab31dc62187691ace0f2c5918b33073212446fb45e9857248dc33385e90d5a10743e789ad136626ac4588bdb186e33547758a1b14ba2a645b48b27166e34dc5458cf90ed62fec2488fdb85ce07dc84e8a7b1e0b3ed49c54eeb8d0218cc31c81e993fe07a266acbcd00e60cb4202823f244517a62f785e914ba2a645b487cf27a626cc4d585ab17b630dc69b8a8b19f20b9c29581bd10e517a615c923704ce17bc2f48a158f9e26b44d98c430d0233d450a89298ed21dcc3f78a9114262c8c59984910c7a33545d688591252013c4f44a15935630dc5738add14da26a68928cf88d0322c46218c770ed21fc45918b3315ce2fec24883410b1d17a61db80730cce0cb4202823f0bd226b413b861d179a488a2f4c0770fa20e0488c42778672310c63b87690fe22a445098b2316661dcc98a41e98cee19e43198637148229f491340e181c2199c046827723861a040f4856d22ea3bac4a841e981c202343408afb16c609dc06986670e522cc43e789ad135631dc2f48ae5063a0fbc6d68c3f0c3a4894559913900f207a495485d9167e155c48286d1142917a634080e104ee470c3339281011a17a4914857313521854775c61309de01e40b4816d04f2262a4d4d281011a1ca43e789ad18ee2d8c8e185e9244a2c3c1cc87f107d226a419892449353470c4c5823506c6068c99145e981a644e4680807903c23f444c541e1846a0cbc13c81e102d24aa430a85730bd11a0613b80d301c21d2c333928104ce1ca44cb8681143629745938b3716021b4c65b87cf13560b1c4d48339063a088c4c689051ed6143c4c4877893532cdc59386d3196e1f3c4d682c713662f6c4748c4309222c0454c8a5d14361d2c2f789a916b619dc33c8de91e0a4e2c7b14de98f66157445481f703f245243fc878907920f0443181831fb526a659b8b270da632dc1638a9914361d2c2f786ad2272440c03c850f02fa3d8a4cbc56d22ea254430984ef0cbe20ba340c7290f9e038413b91c30cce4a041338729135a26cc4d58c7717b630dc6f48681132e18749b491a1135630dc4d98bdb135a31dc93786ed04f206a44d48677209a18cc31b8a4114fa27fc6e3cda31463246477549a9935a17bc5978a8913520c743ba91251b8d265e3f882c926111a068e180d30cce44e468080791fa205f435689ab186e26cc5ed89ad0cce1ca498c89970dda09e40b486150ae61a0418e8a158852371a340cc7718862b7453689ef14622b7c3b98da30d021dd48424997935a310c3338729137626744cf90a9137212441f78a1519aa265a98cc9ab186e26cc5ed85ef15e627cc51a8a7112d21dd43b98da304f2344c89281a9193624626f4c27701c2199c9408de926324c848d0c57b0c2a184c0b691a0a6431ca419c9317135a470c3338267135219cc33b8679264218cc6fe926f0ae609e430a8613160e07240df84ef2352318a990c9ad18ee1ca413391c3067226a482687f107d20b243b99321046a0cbc991827902d218542b9835b073249f213cc6ed060609e400e49a991622c7c5058b2f151229344d486d30ee612440fa8bfb0eea08b445488af264b4e2c4325317935a31dc9b493170fe14c6694080e104ee26b463b91c30cce187498c87f106620fa4922d24509de01e413ec1a304fa4c9a922c3310af6186c064924484fb09f41ae4dcb8436372a8e1c0250dd6470a98cc0e1135a31dc30e87f10e524a0419c82771bd24c5c1f9877305920fa498c86770cf24c8411a832f264e4c8e197823524454c864d58c3713662f6c01d895511fa489a98ccb1f14162cbc5448a4d1352124468981f51ed6375298bc773135a310c5788af313e629c498ac4910b1e4c4e0c6917c9bd3034c33391391a0201e46f48fd18af63f426f4c6671a02341c069913900f21ca46f490a90f3a1bb4181832f046a4db40f092a90bd317a407f8feea4fb33b45828491160d42a64d58c3713662f6c4d68c77188626ec01d899f12aa23f401384910da61dcc6d18681136e0b1c8424de99a02341c2b993bf274a42a441b8de19372278413cc79126d909de06980e10e96199c04692810e520ae41888277141e2a345b18afb1e922d5491486770f9e26b44d58c77186e413413c8de115ca36b431b90dc9bc32bec5288a8d141e01dc15c816100a637a430e863724ce48c46f04de9847e359c5879217275a0e646f44279811a2bec5b1922504f236b45724f49906e2c3a13bc2b901a60384333808d25021ca413b856d22b649f45938b5b0da619cc33b86790f9e26b44d989ab195233d45ed8c37173633a49898aeb262a26c40598b01063a2a6452e8a1b26962e4c1c383771e1a1e2468c871d171e2e2c2448f4917594c567ca877b26961ff2989c077047e4c4c4d892f3162933a637584f719d2120a989d3751f2949f633380e104ee034c93e8d05261e4c46064882ea61f3414683807300ee4ed40bc527d811a199c070827722b60ae494087290c3a49f43e789ad136626ac63b8bdb186e4c263f88773261219dc33c843b1b5a) (ReplayFast.packedGroup 6 0x26cc4d589b5193e31dc3b98bdb186e259c069912f0ffe108c90a8a0122722c341fe8fc08a4f038439487cf14f228f439489b3135626d45ed8c3712ce034c6d18cd10ffe108c90a913903c3112c9288b1e81c302340708b6116da3b040708b6d0cce4a040f0856d0a4e23ac46a917512a2341c30984ef00f205a40b68279134d235657f8ae9011a2d8454a8a59142e199c39482b922b62d6433b867912ea1dcc50a863911a928564de8c1b1386233c5ac86790cee0ae43a58a9514b2285c46a831d07de10a46818bf31e9a1e240c0808b0692230c15d49758cee2ba457f831d152a296450b8667181e187431b8d0524620ad40ae8cdd139d23ae33391a506220a0450a452783c215b4333808d0a4e45d46838613266e13bc93a452781c24a0433381e104f62bfc2b68b6d011a2d8436987290572456c11f80d316b2149c4e1897b19d225d43bd88ea92eb10a499548eb80ee3e5441c92f3134d23566898f2512321e2499545278ee6413433c8677152a296450b82b51a26274448c897b0f1209748a4427b8d9246920f0c0e116da02345b08b250e522cd413d81e115d21dd450b8a59152a2bfc18e86d30a4e270c4b7893b125a1dcc5fd855d0ab6088c42188610c7a03ac6fc452795fe0c741f784910da61fc431d85270dfe25ac4ba890511aa16041a44527952a37d450b8d131176224418e83ef09221d2c3698a590bde149c11189371ed624b4475939b036e3e840b241e181c217bc394928104ce023450b8a59152a2d845928b6d166a09ec57f833911522d643338c6523860782454c4910da61dcc31987751ada0ad44e189bd12de24ec4bd8c1b115135b624886d313a2273c4b7893b12f623a4454cbfb1152161a0f0c0d31a020782632c0e104f62bfc59a8b6d0cce4a04039823f03d22d64916841d0c6615cc30a86131b7229bc2e385cf0bda1edc3dd93d507d20b3c3b0877b1a0522a6454855b03ee07e48a487f90a5e364c0db8de884f7038459a8b6d164a02345b08a9514b2285c333872904f62ba45d18b5918ca33525d1c4910da619dc33c87730c6635b43ba89c312de24ec5d14d6d8da61dd46fa8d1312321e246958979139e35f2695c4911162310c5d14cd5850234048d18bcd0f7a269c156879d0ec1319614092810622285644f83ff162526a62c7858701d634aa494c31b18c909ee196928101c22c940468b61166a12445b686d30cce1ca413d8b590ee618cc3ba892913a2273c4b7893b18ee2fec2c787f104364a6215ac6770cf241349188d13056a1ff244fc2a50df6485c4d341e1a27201e40f08fd1134d149e24886d31bea088c6898f6b123a2414190883b0962227c29384e49253199c140827b16b248b433b86790ae6380427792a70c3507a641b8b1281c3023439485ef01c248dc0f48a8d24ae2c845af8b630f9e26b44d989ab10d62f6c61b8d37151633e4173852b14f612c445e891f1a3a10a4340c771214507a6070808d246e1ca42f781e915322da459392cd0f9e097e4d689b3135621ac5ed8c371a6e2a2c67c82e70a5629ec25888bd123e3474214901483d307a4070928104be34e22f4c56d0b3d09de202823f065a0d6a12fc0d30e52097c2f482770ed21dd43404277a2ea30d403c87690eea09dc18a8b1084ef3bb42b686670e5209dc11a9165134517a639480d304be0ae418885e90ed21a064d58c3713662f6c4d68c770e521a022f4c2b9047e1da413bc9ab186e26cc5ed89ad18ee2a4452a8a1315fa1dcc6d1827726ae19dc33c904d175d09de59189b317b615b46b6864100a6167c2e88b41096e32f4128892884bf26ac61b89b317b626b463b856d0cce1da45488a5514261dcc6d1827722ea25445e686130bfe05bc0ba89a300f2139c00e830b04be26a457387750bd126a611a882f0206014c494c28507322c4213bc76904ee0ae44d58c3713662f6c4d68c770d032a4452a8a1315ce1dcc6d185e989c24d5c33b867924d5138641b8b1087731fe4751427780ee08fc19693bd24c107a6070808d246e1ca42f781e9141e2a34528925716422d7c5b18b310f9e26b44d989ab18ee21ac5ed8c371a6e2a2c4348cf905ce14ac25881bd14f621cc45e891f0c661fc43b8876f0772138480841e9811a038491b92810e5217bc0f482770f9e26cc4d585e917b630dc50d8a5d15322da45938b37160234dc5458cf9196e12443b5876d135117a691b8267135a26cc7328c4319ea17a44d68e650ee626ac61b89b317b631dc62183390d024c5c9ab86770cf241343b4805f152229546e346818ed21ab47329237164632dc10d82c71bed09de070808d246e4a0413387291a7226cc4d5827717b630dc50d8a5d15322da45938b371a6e2a2c67c8cb709221dac3b68fda84ef26b44d98c4319ea399413b85e98d021da43198ae70eea24a213bc9ad1cca1dcc63b8c43076e0ce413b93570ed218cc02f8a9116461fc42489313267109de19c89ad076e09dc31e8769135a1dcc3338d01179a1ab44d58c3713662f6c63b8c430bde2a4452a8a131646368c65b82c710c244944568c9b045a42140fa8b41134615cc2ff41e9a46e0ae42f481e91436297454c8b69164e2cdc5808cb709221f3c4d989ab17b630dc3b58d37151633e44d4c2e703ee14ac84e8f05204107a615c92370bde28543e789ad136626ac5ed8c3703d23bac5ab8b2f1512))) (q (q (ReplayFast.packedGroup 6 0x78494087290f9e26b44d989b517b6259c6588eb50ffe108c3fd877b0e961ca40698cdd2696334436989b317b644bc4d688b1184a26d44b3939718ee1ffc3b98a371a061dd4218843a946f2be451b8ae299bb16ac2b691df105e04149b384ef24ce46a47638c6299631ca4619c7fb11621ffc17586d3184a44bc668934b22ea0ae430e939718ee1dcc619921d0fe126c613d80e10ffe13940f0808d0e521f3c239934b13662f6c67a89ad116215443ff87fb0ef61d2c39486d3184a44bc5008cd101a625d44d88a3715ea12dc7208375197926c67578ad692eb19042b6859f0d8e499a239c641277e4024658427b8e5233bc4ba827b03c20384940872908e61b4c3e789b317b6034c4ce89b099ab084c0ba8278936315b43fd87ff0ef6108c96389b102ee0cd496092d1214a0f847379175100e052c0e79053084126762b68ce888e725d413d84e503c2038494087290ff61ffc3bd84230f9e26b44d989ab136a327c63b8bdb1736259c93480d308e6052c3fd87ff272e22c417586d3184a44bc66887751339052e18a88d50bd217ac1d2919d08ba052c417499d961a412448c81b91c822c223cfc6eb09ee341c038926288e71ffc21192d10ff61dec63b9269258e1ca4369877308e617a42ea879e91ab13bc3d3851c8f3f1dd4963856d105e0e1c818861909ee49322dec8d5209111ce2b68ce9133909ee0f0856d25020cb4364827b08e645d403a84ef22aa034c3578a77226a020c2de851d0b56477c0f68a630f3e1d8c98083d518c626e24bac4e503c203844ba4cb18c8215b47c149758c82034c39485e90ba2177c3e789ab18ae20dc4ba4a018152028c8028a8092eb2a9c5848527896e3b52239c6c908e513960708b2709ca2bc453c8a3d13f637ac4b289c313a21dd466887ff160a20dc58f904d246218dc80c44e5a5022c9c0f080e10e52139456d8e99163e1f3c4d689ab18ee1dcc61b87751d2a27ec53c8b1f147a33443fd87890f9e32c487044e58ada0cb4364917508e613bc2a880d314ee44d4357859f133e1bac8c5447380f2034c61a41e18e96038404692810e5217bc0f08a1714b22a545b08b2516da2cd4369897d0a4e2ba42398945139e1fec3ff877b09ca3abc57f44e588462cd44ba8b2488e7124436988b118ee2fec3b987751bea088c6898861123a3dac27289350642210c25884728a4f2db459a852715fe3c1c59a86d30e522c9424888b1188631dc5fd821b03d22d6431987f10b1e2c4c1f480d923f5263641b8b588a4f2db45928527128a273c3fd87ff0ef6108c4bad2e1266a4b445a145278d920edc19c8b25152a285c63b87730a4e27444ea894712ce4cd45a1897516b218cc3f886b9031245f24bac68719a9149e3fd87ff0ef6108c9708cfb16250786070808d2502099c394852703c225d47a18afa92eb1d2c3698975143629745938b3716022bac65b82c7063a1f3c111898d135a143c49a8f9b0ef125d6369874b12ea25f45008a4114fa27fc5798add0f9e28de18e83ef135a26ac63b8ca911d21dcc61b8dad0eea1ffc8108f25117a063c0c28349142b088c9cd4a018da625f42488cb70f9e00bc4d689b31356310c63b877319ea2f6c61b907d225e1ffc3ba8cdd142a2b5a4bac9fb147a29e45788b1915b61f3c4d689ab18ee1dcc61b87751bea48e20f0c72903c22c8459887cf135630dc62b87fb0ffe1dec21192c7266a2cfc9688db1131507863a582670e521b4c0f08a1b14ba2a645938b3715d6124465b822b0446263428787791312263c7b5932483c31b4c3948a370f9e26b44d989ab136a327c4588bdb186e259c6128da3225e33449cb81e112ea30dc3b98c7718861b4c2488cb7058e33745008ae2946f1b4c39487cf135a26cc4d58cf517b630dc6d18cd10ffe28dc8978975116230943b98c7718861b4c2488cb720fa0b1c66e8d6d906e2b6266ecdf50446344c7b5890518cb0cfc2c54a3796322b6c53c8a3d13f631dc3b987751bea28da46ac4311231149e3a580e1011a1ca429388d514ba2a645b18b27166e2c04369897d196e1f3c16389ab136a30dc4b387ff162a408441b894b16b63da43bc48d581c2023446a83390e52283c5468a5116422cc43e789ad135626d464f8c77186e259c587883716aa3da450048d58a4e0ce407087290da623544be8c650f9e26b44d989ab136a327c4588c770ee62f6c61b8967184a44bc3ff939719ba2cbc5798d038eea48c266ec7ff0ee631dc3ba8a01142a2be2632c8d50a4e0384394855118ca01e40be8cef0da625f43ff8837160e1b4c2488cb70f9e00bc4d9877319ea2f6c83e912f0eea3c945774c6599de0ae4369897d0ffe20dc5778b07147229d44fb87cf135a31dc3b98a159e4a23ae31e904a91ab0ce407087291d3223522a8c55123d9235658c8a79147a27ec3e78b1f135a26ac4da8c9f0ee631dc61b89671401149e394808d0a4e2c9c59b87cf136a259c4d58c3716c61b4c65b82c71532297450d874b01c225f43fd88eb0f122d6c7b487791312263c48c88650362435a293c0e1011a149c19c8729141e2a345288b310f9e26b44d589b5193e31dc61b89670ffe108c90a84fd01a644e45008b548a4f038494087290a4e23ac3e789b512ce4e5c46a897590ba2c1a475c7290f9e26ac61b80d30ffe44e492e48d58e521b4c1968339196e1f3c10d802f135a) (ReplayFast.packedGroup 6 0x44bc0fb93971b0a2c8c5ab8b331ed2124465b8d2b0b1e086c57380d908a507de4d688b113662f6c4d58c37184a44bc08a81f708772ccc53e81e083ef26cc5ed912f135a22c46128cf51886124465b907d0b1e375410d80d90f6627740d981e18efa097a0d9cc430922163c5ab8ae71a5603a40f0854710b2459a08aca7916462c7c58c8cf9151634dc33986770cf21dac17388491232344c48884bd207a12349c540c588760314070808d022a43d40d9872909c106ce39481b30f9e26ac61b80d30ff61ffc3bd842303ee235484d41f78f7e1d841e887f483672edc32586010c061f3c4d989ab136a2f6c61b896703661fec3bd875f0da244bc23941b388160a9498d87bf07c9045606280e12502023487a8729036607dc08a44e5867e4a0a08ac7cf1356315c61b87fb0ef60454270c7cf135630dc757882d15dd04563698d07022a2f3496385550ae643fc01341f78f9e26d44b389ab186e26cc5ed86d3225e07dc239c645272e2edc15c861d0e961fb43ff8cd1105a2c145779021161a2c1c09bc879129604da062c0c508773ebc07041e1916224d485d86fe818b0234070928121ea199c06281b381a615b43258d050c261fd4683882f09de1e7432f93650816493a062c72901a60784369882b0e521f3c4d680c503661ef42aa87f5126a1e745f7876109de0b3c9258079081a0b7c3398af5063a2b7a16fcaf9063a2b8a13dcb1b0ce62c7a0d9c7cf135a22c461286d3135630dc4d98bdb19ea199c3a587ed022a184c16f903309de1ff438f914914020354925827b05ce2b7c59e8cb714f608ac43c894b036503164158729018a1ef43028bee818b187406290330ce62cbc2488dfe83ef2edc97f811483c3199c2b981e10c963414309859f105e13bc2ea924b2061078633385730da604543e789b317b644bc4d688b1184a26ac61b8cf50b5617bc415903305be1ff438f9149037a0b9c13d852b03c2124465b907d03ee0b1c5c58fb51ee2375216fc7cf20661b4c4d98bdb225e26b44588c2519ea1d2c3f6852f0f120b7c33c902d092232dc83e82c710c621245c58f7110fa264409b41b39ee204da062c7cf2066199c369811513662f6c89789ad116230944d58c3719ea18740d987fd0e3e45240de82e70a5609ec2488cb720fa37540fb80c484f72e4c57941e1951221ca0d9cbb70622187436987cf13662f6c89789b512ce1d2c2f787f90a5e1e240d9867903c207a605480a50d7d07865db82b90c3a1b4c3e789b317b644bc3f6886310922e2c43e8991205a04de36987cf13662f6c89789ad116230944da896719ea310c2488cb71baa163c3bc855d1f6a018c2a3914b0446136c09b80ec83671f3c4d688e915f22a245978873092232dc0db8dd504361ecc1e183c907d2405a0a5c6ff0a1a1de208ac28121e2102c18882a5242e473437d89ba81c302340a5925f0e520234070814b022a4f4c0d992571bce49b20d9d237237625f48c984b71c821f3c4d689b3135622c467a8bdb18ae30945008e69197904560a580e1011a1ca408a939d0e52023423981b319de1fec3ff8cd10efa1e245488a5514262c8c5ab87cf193e1dd42de4115a73a04540d9d2cd1b31045667787fb0efa49cc4b289c309c204520a5c0e1011a1ca40f0856d0296285c52c8a9516c22c945b686d312fa07a45ac827b15fe10ec5a184b70a463abc4e889cf128e25ec63b88e909ca034c3b990510b721dd482686af0f122eb45748b8b03664a1a291c4b70c3a45d415c8eaf13a2273c4ea894712f631dc4b390510b721fc435c8789035a43aa21dc14b04f62bfc0f48b590e524a0459280e116da02345b086d312fa2a5452c8a1703c215b42be874b0bde16ac21d8eaf13a2273c4bd8c7711d2139406987730eea413443288471186148c574882f1dda04149b38ce909de01e47f689a68a47225c18e92871e9a24b406181650ad20214008829889cb31dc3b98d0288772bfc2b687290c3a45d432483111626034c75789d1139e25ec63b8ce9181e08fc97992f884f7052c0f48b590e524a0459280e116da02345b086d312fa2a5452c8a1703c215b413d89d1139e251c4bd8c7701a61dcc4ce843b09ca2d0c35790511a1a3f2457487890ac63a543ba88611a26210c48c81f50352269c4038e6f1799139639481e1029602345b086d304f627444bd80d3133a13949688cd5134d1396940808d03c2052c5b6827b139e31dc3948b610da627444bd80d3133a10ec272878f0f22141c0e891ea89cb02340f0814b04f61ca45b086d313a225ec069899d03d24b1c4d3817718ea4ab441c443b8c3a45d43f8831107d2227a13dc1e9029607842b680e10ff61ffc3bd842325c205dc19a92c125a242947379175100e034c0e789950bd617a20f4c1e902970384046872904f61f3c4d58c372522023413d8b6301c21ca49408b2103c210ec5aa87cf135630dc3ff84230ff61dec4d68c7714a22a3450789b512ce148c06984e502962c3a272d2c725a21e7c4c5443b96422a345078473167e12dc72087cf136626ac5ed8c3718ae33446868fc90f5e2f7c391427b8e5233bc13d84e503c21d2c0708729136232c43e789ad136626d45ed8967186626d44b393970ffe15b439480d30d5e4d2c66886d313662f6c89789ad1162309463b87ff0ee628dc6818af50eea39040dc843a996326c413d80e109ca)) (q (ReplayFast.packedGroup 6 0x310c01385ed10b2470c44f81a5132e1d844ce832f04f926760d282af012a0cc413e4997834a1efc13e489f883a470c39487cf135a310c30e878d267a19943db87bd0f7e1bb4277912d0ec627c472882af0c06025475c80d701b2354493e8b3e90b30cb442c81a504f9216620e878d267a19943de86ed09de1d8c1558859267a1bac37687b713f227c4333869b21b2006c9f64027883a0e7c01391c3113e068c0d2819f06c608d413f815b02a217944cac121008d227e20e91c3073e1e3499e8665083e1efc37684ef06b64b243b1889f14cd009e1968027034606949644027865a0e7c20e861d0f1a4cf433287b70f7a1bb437584ef0ec626547f7835b01b203d41e68d511ca2009a4cac27f10b227c4728869b216217945fa48a195de404c560489f81ea025242cc809230a186a3d0c81f01191e7e2ab8b088c8b096c43a457f86de24d2107c2f3041e0992291c177012d097e277919484670e1c68f40c5855a0862046c08d105a1912046c2330cce02340628b650da62dbc5308a1f153a1ca42f78b7125022ca42918b5d0f9e26b44d989ab193e310c63b8ca911d22f6c62b80d30c8a1e7c59c87a11606385412f8aed063a1dd43b489352092224445d857f168e34ec7208fc90ac6401c41d81ff1e1d15fe57685ef0d261a5c8e582d9259e0c741f78bff068a088c15d80bb27364e7c7a6425f96ca1b4c2bf825f1d611e865b78b650da62dc45948b5d0f9e26b46218c770f3e2ce44d58c5713662f6c64f866714c2287c54e87a1168e34ec6868fc90ac61dd495047a196ca2dc43698b6f0f9e26cc5ed86930d2e472c21a8eb1133a1e4496892c713491e7e3198491196e1fc42c7821b07d203641a091fb15d917fe05d80ee84bf15b43578eed0d2e097a2f4c38d157516f63bf8bde84bf33a413c89a484671914416808d018a2dbc3948b7104662c0c12f856d0f9e26b463b80d30b7a2bb46d68eb10c3a265c98793110c2916f604680c516ca1ca45b792810f9e034c4d98bdb04be08cc5b886450afe1da45b585bd081e265a2bfc3990ada1b4c8ba8769081e4a745b58ce92361097e062823316062dc4322808d16ca1b4c5b787291672148c5ae86330f9e26b46218c771b5a1fc412f8aec8a4720dc322425384a6344a195c6d3126a0ca419587730c7a344c48e857f10761da4450447396722d1c42d92ee84bf0fa43a483990bd1094e7b591e5107508ce0628b710c8a02341198eb1179a11cc683919d25fa2692119c0c516e219140468253167245d43248eb107fe0a9414086fb1b0217fc4d282331ba20f92129c61d018a094c5b8808d16ca1ca45b787cf135a1b4c3b98aed14c2287c54e87751a562ca2129c0c516e219140468b6516de0cb41fe82530a461b4c39491751a7a26cc5ed80d30ed22dac4ce82a50bfe0f92129c64507fa03145b8808d0a46031459c864507fa2dc40468b650da62dbc394861d04be2d7420e87cf135a310c12983810bd32ca470c8cb684a703140468b650e522dbc3b48b6b0ee60ce43ba8253076e287c54e90f7050218740be818d00f21b0428a92fd0aaa17a212fcb7104be3ac22bfc48d0afe24d41958329107519160628b168c0b0ccc5f645ff8c1205dc8f489a48bd3335c4d245bd8ada184c2778d051a0e034c93387a10eb620bc776865f256a2692291ceb108e72f3468389a5055a43ca12fcd0104be0a94140878f0f221bec8e589a502ea10ee19983e484bf0a941408f950df626920fbc2f507c1078618e89048367007c79f41378f223b8a08ac8b119523db449a40e19786378a062c0e11f5e031407081150cce1ca44169354822b03140468729022a04dc92b87cf135630dc9be41378e520edc3e78b5f1642495c54692370bde26b44d989ab10d62f6c61b8d371516361467c82e70a5612c453d88bd123e347415f90a2822b045407081370efa20b49b08d38826f07dc06281150e52023494080e1026e2bf40d98d0502ba354c69c41b395fa48dc1338b33196e1f3c4d58c37058e3abc5998a1315221fb42f7882b16ae07840d941f7a066038208ac0e10e52023494080c5026e2f3408a81f704be15b4682861302ea1e743d487f5081646541ea83cf0f9e17fc27389ab186e36144d18ec30039097e91792370fda2a4452a8a13166632dc3e789ad136a259c1638ccd15ce20ac5ab8f690ef234ac4c7863510c907de394922f164504560708729011a4a040628137179a48dc2f781150ada3414309882b02de40242cf882f199a041c3e785d5136626ac13d8c8d19ea2f6c3fc8a0101aa097c5a0411584ce1ca42f7811510561f3c4d98cf503ee1df412f8a7d092241f20fbc9ad116230943f68a9116ae2ccc65b82c703ee078631a86311ec504564fd8a3d164620ac3e789b313562f6c3b68c37022904de91b82670bde18743278bb70c8a192c15c87cf135630dc23993e7136a259c4d58c3713662f6c3f682670bde44bc0d993971b0a1ffc6688b2316ae2ccc57e8137204106ce4d58c3713662f6c4d688b1184a44bc08a843b13662f6c67a89ad092232dc83e8dd503c21ecc89788b1184a23a45ab8afd036619dc33c83391bd111ce3e789ab186e26cc5ed89ad10d648dc1db8473151a495c5908b5f16aa1ff493f871f1b0a19dc17384b114f6138645e891f21463472239c9b512ce26ac61b89b317b626b462188b1184a) (q (ReplayFast.packedGroup 6 0x10fc770834f0ec5009e0468821004d30ce2b18675171d009e0138b1284a71b4c31987f1138625bc3b989bd183624ec2488bfb0b0e163c3ba87b30ab60f0c1e0818103f2094a612c7c91ca1009e0468821004d2fb65998b410f9e3eb457e4a3393562e6c4d98bdb135a0e2c12c832314652f0e3bf8723064624d42b0856317be2e3c33a8e40944b0e445124a01940229e254dc01d003e262a450c8a1164128de3018d1693b72f344cec41d1731265e3918373120923561e28b6891432cc499a8b3e913f2bd457892791a1921663bd8795003a006c00f91c1133e03544c54855a67e007c6a547a98d2a07340e486c50c351e9e2ab8d40804f023440a802726751b163e48c5889170074245441ba58e0252013c08d1042009a195c56d0c2a493c2d340278656034c013808d0f1a20543d386c508361d2442a86990d36202413c889f094e43944f080950f5201e407d882e8f531ea442c829f1535227e34d869922ea18049bc87a090ab1b143d3832b0ada034c046878d113e341c30a90e510a9227e0468815162a1ca401386c50c3a3fa242cc29f235521569b2924f105d1b16046832b0f1a1b1434c869b1012215476284a71bc121568ba8603054a227a362c78d234a444c1528763222213d44ce432b811a208442c8027011a1ca42f78815103e1f3c4d689b3135626d463b8bdb18ae2c1442a88a10cce1a544018b091c821b1446a920f244a1dd41958b0691ab4cd459b44a78dd613dc25348a18f1a27c43db87b90f761f24181875f161213bc27b88a10c2a4d949c788d4914313dc277861d0c1219940d1819f1142043406b81d311ab09e44dc48a1a41e084459b48558e52009c046881f0f9e26b46548c4310b2205420d87a701a61e34402880911aa4394683885504f21bb47ca809b26ca070c0e6933d098218540d38b751d1230ac2aa80d91612228459b8add15e64c741a24855811a202439480270e92216440a881f0f52201446a8d070f4e034c87284230f9e26ac5cd841b132e21544dc809d24820bd4260861516ea3a24738816d1b7201e40f78c2b05ae2c242f2827f02a62f2455348d588461f3c4d58b9b0f1a107446a880d137244b488a857b09de18243b080790f7e068c06b810d16ea3a241bc4859811a20840468815004e02343c6881f13b628dc9638bc310b205bc44f82ab17da1a6434d8ec5003e26e25f6c9f10f72468a5e1c78d258e2e9c66c82ab17861a6434d87a097871e34963828113e226e43dc92c0946f207c21f8441100a202413c8281146e201c4dc4a37974e26e42bd83350f8627763de81771aae1bea4edc78d054a1d843b184f5069e26c621f899d888227824bac9ad18ee4f4246ac6ed0ec21d7c10a8e06913f1d843df83e68f43007c3d048559a0e27c44dc8cc71d550d3e3db8e0313e1009e04680270e52034c3a487cf101e20841a7480f80e630d21a7c0d3011a0d3c03b864910b10d3e2b6878d00f21b244ba834f0d5e1a54933434f862208fc364878d1f2a26ac5cd856d102a18741a783e9059e2ea43b0876313721efc300860901fa035c8888fef021a108c8c68c7b1a7e2c021a7c23f1f2a0b5c14f8265101e0d3c1b0833111aa36ba1a7c10301fa014c4dc8285069e298a407c7b70f761d7c1b084f726c51e8600d89b88b0b1eec1ae427d803647044dd9335133d09d635c8b0c804f02344108026809315e44ed4027804e1e8404688150f1a1ca444f804900ea01cc8e1827506061d8413e84c10f9e26ac62b88550bda203c386832f046a09e434d93650c2a155458387cf135a2c2462188a101b20d841f493070b0a4e52450cd510b16112c248922516c51c364dc80f90e19215603991c301fe1c3419793f08e1b01cc157939913724904198861501ae199c34a810d10a909f6046878d04ea1d8444f804900e6470c38688a104fa008419783b51c6909f64dc833104f922860248073011a1e3413a87610e1a227c8e18075004e1ca407f899d065e09e434d93650c2a1ee48c189f1084622824cec0ff00e60abc9cc9241012a185419886670d2a035c08687cf1356315c42acb091f262c1a13ac89f009201cc8e18027011a1e343de87bf0dda2e5c3a489b901f205b430a861901ae1a6c34a875d00360c2c40482ff04ea26c4094427d81f24e02024c02701a609f4394808d102a1e8402487cf136a32644d58c57173626cc5ed89ad18ee227c013878d0bde0ae47ca899d0da21edc3de86eb0e922e5c4dc823f0622277c2f6880f13ba27c4333869b00360a7c17f82d704a2463497483e910aa00043f88dfd06560c8c69049dd93720ae42f7899700360b6498f83e9160e1f3c4da8c99231a00044d58c5713662f6c67a89ad18864c1c2258dfd140244bc25b821111ce4cd41958723037614bc55c8b5b04b63f124cec78d1f2a26724cbc69b198d012644f8027011a20543a48049267a01e420f87bd0f7e13bc9b392c880931e347ca823f062226c418187610ebe4b2c16784f7132e01224d8c39f0dd6478407a8fd4933b0c0c3b0875f25960b3c16684f71372265e2bd8f2300361a6c30a432b8aae0b6c912863326d22a24195489f804e02343c6832d113e01d4039816f242a425401c844126020ab440388d589ee26e244fc02710b21b243a4485981a609f646a8078804f023440a8821160e1e8420e808d0f1a1ca43a487cf135a) (ReplayFast.packedGroup 6 0x12d45408bae856b41344bf8bdb1236259c4e98a011c86211c44e81db0d7219cc52282b4883f15cc3e386a514ae29bc30d86130332107420f8249185a454a68fc5731a3e172249ec7750da61dcc2488ba31a562fec49e897d12c625e44e7896f0f661ae412b87ff1c2a00d40d78a969a7f15cc3e3839d0d4a295c537861b0c26107412491c322a6012c06491e094af15cc3e386a51b12092c96e8049191a18549c184ef083a19940d28a569a7741343ba84d909ae02a42488a411a730ad480c4ce9804e33a43a3872927b6009c41980270e820f2a690c673127131760118124856f15b43208c5d0bba4a7c15b85a292db10a457945d78f8e175c2b9896d1a3f17145378c8c9a2f41d45764d0196461df45944cfba4ae2d92676cb330efa2ce2674c819004d33769ab8b5a99af0e0c5744cd586463f348604c8d8c26457c30d4c89822e0e241bd4c359f1e2d0a5cec23b0e1d289e29c84fa93b732243fa4943a2f62c220bcc09b004613c40bc861a9013026c85f47a78a7a458a386cd07083a470a366c6dd0dbe20fc5e98fff0b65182e9b6938f0129181e3cb8ea8869f070c0e6815885030e6411a836284fb0e64969421189de4d92103cb01166e1e9c5a24027811a4f3c013808d0e52084440a82810cce1a6434d86950c0e1f3c4d58c57040e0d3c986801f04f9181e046874301a6182c103c08d102a034c40486cd040d0a0601382110e1a02343a187290502181c04680d31042081c37386e90d9a287421f89e08c0f1ca404680270e86084438682810e1a023440f82070f7a1b9c374860713b6025a140c6e50f1a444c14087610c1a0ab44a18a1d2382006c3e789550076267c4c188fd137612dc12c838b136626ac2ab906d17b62e6c62b8d0d0376430439287b10dbe3f1c748852f10d92876220809313e315ec96049438ae61f245ea8baa8e1b023440a808d0e1a034c10386cd128626c621c89b09287023438686e70dd2181c74780968e1b1b943c686c58ec20a948d2460d8dca0c0a108c08d102a0842305c56d0d161a54372878d0ec228743064211811a084401386950cce1d0c069872910421e743058b150d8a1f3c4a189b313562f6c62b8b0516121b6c60e46c5804e15b4394808d01a61d0c10888210d161a543e789ad18ee1b1435785c30c3a1c3c3f887bf07d23632362c9ad18ee3bbc9078e890c3a1fbc7f38ad88c171a2c34a869b0d321b943b0875f26da13dc30586010c1a1f3c4dc89ab0036315c14f933d0e1a289a306c6af144d0846046881504210ade0df924e8423023415b89f10f92009c3a18729103e20841088b9d162a1f3c4d689b31356310c63b8cf517b6315c5828b09140230d43068ccb19da2c343f88031096e14341648b110db621a48978723183a1e042a78dc11ffd18363e78b090c1a4da419192950d8918363e789ab173626b463b8c430f761fc430683e901b22ddc6a88bec986b1ca40468821004e1d0c15b89f1173a1f3c4d68b15103e1edc0698c8d1dd24da45c08ad8973b023415b89f110422c5404680270e86034c3dc87c9103e1edc38785c31dd23a2410d88210e521f3c4d68ca9191a187441780d9068e2b622e1c24522ea1aba108c02701a6023415b89f10f6e1c3c3ce88210f921eec3dc87290ec21d7c2e18a67059a082427b933d012a4e6461a80f901ae1f3c08689ab18ae2c145848211160d1b164d58b9b135a2e743628bec99631b6c588460d86721f3c4d68c770fe218341f483810b091ea628a861a8c1b1f3c4d58b9b0f5226cc67a8a010c1a1f3c4d68c770fe20b244d58b9b18862e743b786db17da43548bd832321ed2fb6579854f1dc92e765f68acf0f622e723d4d0d307162b1a362c557134112a67de83ef2299110e3c68c58856f02344108b150e52023401380d30e86207c410879d056e31643e789ab173620142118cb10952110c04e82d90d8a4da494a832306ee3a9c93d46c58e521f3c4d68c77160a26ac62b89b317b633d46218b0d0fe20b24588876f0db644bc66a83e90e521f3c4d58b9b0ae6184c67486c50f86043418c929506f1110e25482b70e52023401380d30e86207c410879d18b21f3c4d68b05136633d43d48b091402335c9b488d50886072419186150aaa268266bc7290f9e26cc5ed8cf5135a31dc62187f1096e30341648b110ede1b6c434912f19ad12a621182b70e52023401380d30e86207c410879d18b232c43e789ad18ee2c144d58c5713662f6c67a8c43100a187458687f105922c443b786db225e337404e82d9095233565848a01096e239c6068c1d0e461dfc33a8cd50a9d12a61f487290f9e26ac5cd84230ae633a43e18319066212a494a83790c3604343624ce98f7e1b9c374870313be26e46a4836099bb1ca4013808d056e1f3c4d98bdb0db644bc41089ad160a33d462187430f522c2450084b711ce303466bc7230f021dfc221854f0352335686a8bae8f5302342b987a9088532c6013808d103e1ca43e789ad10421d0c0698eef191a18749b48cb115ba18cc5714cb191d22e0494387bd1f6d0ade0468821162a009c0698c7b22ea187439482b7191a09146f2931e991b023441093051a710ade046802701a631ec3ce8c5910421ca46e182b698f7341441781c9249d0ade30e9175241e1fc412283e90e1e46ac37482b698b31b94697876114ce1c3a1a7c2ab0f2a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c46a5820b049620741d483a7073a0e0413d8e891a421c345b88ad316d22c9c39a8f5d17ba383a386ce891dfe4b6c0d58a7115e628d457c9369154a2bf45788301157e03a436d82590e6a32046bd8979188631dc4d0858f1d2a123c5b9420b84f6092c44f87c71a961f9c10588190ae6172408683811af9082e386820a9afb2bbc58b842927be4b5a105c5730b921b943e1870b019e082c23c4d4b9066352a184cd4104860a3c145830904c9352e577827b0496227c72a85db1a9632c46a98d6b80a634fc58884290db61df467c89d1160a2b044bd8d578e6a35ea6a9c819162d352e419824b04f617bc58388191a422c545868b170c66483c4e189c5137a271c49d8987186e259c02f8fa3269e2c4433c86db0efa2b645778c370ffa07842158a751472156c5c5891f1f6a352614a8d1c9a2b34541464d338ac634ca6a0c23d109d227e419889e9a57387c3844d219a4234aa69fc2430742213c69cc28f05160c2c132489f9062227a695c6e50e121c2c97b9042913f227c58a4bbb84360d8a44fcd2b1032092c13d8cb117762be457a8b030ce64f8c609889e977709ec1258d2b103232c45838bbb167a155c1918d3899631b94384870b25ee091411e91529777330431987bf0dca1b9c3748cb117761fc44dc83a307d203d41ae4d3b8dca0242695c24b04f634aa69ccb5d27c62d5c4d089ce9a571e7c5774d218dca1c2438592f7048208dc8a94ce98dca1c2c38492f719ab0bdc5338764998318cc5848b170aae353c6734bbb954e2c242ab8b11162e1b6c3398bba99630c8c4e189bd186e4f8c42d910716d51e7e5838b0d0c6632c43cf86e50f5e1c242428cc0996318cc658879e998333049074cad833e074a646c1a7038607c2623c7c304161c2a125c831049530b61c28aa6849720641254a45885218cc58789f714ea28e4560877504b21dcc77288d911be236c63b896713a2413469c424b89fe092c42a8a44983b0b5403c47e38c662c1a0cac0c9032a0422125c833161a29143e3824b1a3d107e7978ad48497291420e883322d618743f385db083e2c0457d876915fa092c60e8ad68497470c2b987c70d4a25a4198835d0f864e0c3f1824a883f29142ed88330c3a107c5878c1d15b1107e4198b1710662c3c4198b15106610748b58a450fce30b42b987c7083e099c45442538e5a094a5ecc3190f662f641ae48a98da60ce42f789f714ea28e4582872d0ed222a45888eaf0d4a470c4e889b912de0cc48a28bfa883f20cc3f3841f079530b64198b06948b20cc522479f95b20c743cf8b14983b2c1c58a920f138624ec58dcb051f3a2a9a3cfd20f13861e7c4964a9b92722c9a52bc6d3092224ba522caef160e2c5458b8429161232e458789f714ea124a4bfccf116421cd45664971804615ec513861a925f41a42c3427b804e209413d491788463a8a42ac7c70ae618543098a6f25b91fa617c826484971bb42b98c8d0496277c29e937a8fc729bc12547d98126025c04a88548baf4df45b2458b847a442a2a8c491165111ce16882d306c10ade00d8a9a84f7009c40c874700aa1d04394827b16522c0c23982b70fc62d1c25b92db168e2b5401489cb0646096455d89810712045c8804473804e1d04674881904f62d943698b0316521d1c56a8729167211cc2a885d710b6162c3ec8aec8b17216c59c8b650da6162c58b4473804e1d0440c827b16ca2ca459c86d316e22c0c3a38ad508e62bb418e83ef070635aa239c027103209ec58b802719d2206413d8b3916e22d743198b290e822d9424886d316061d1c69f832308e509ee01387470e8209ec5808b270fd20adc3f18b45096e2d6c5b186d31a922b4a3f4c027106209ec013874116c61b4c5808ce910321d1c0d58917235e1f1c68f87e9083d245e013874119d21d1c69f91ae84f7009c40c874104f60adc3f18917161e1d1c3a086d3125e2bd455f8af115f212dc3398d411d6924be02a81ab00522c245828ac1096e10a45538323071235a4586402982060e8c2f08028922f20cc01347e38f8e174c68f427b804e20c413d47b5925e1ed22c5c39d2352162a3ecc31d045224144b58bfa8b1712443ec8319120a25ac49b8bfb1b96162a3ecc49106ba0d6c06c821b12e109ee01387410fb21f8c4198d1f04f62c3a15ac4b7195909ee13d8af515e62bc457c93691a4109ee15a89fb14f22c7c58c8b1b04f6124c75742b58da61d1c3948917056a25fc52289c311b6251c6a98ac707123bda522c7470da6245c3948a45128a352a522c7470da6245c82687750e5222c478a8c470ee634ac52b8a45185a274433c8dfd128e30724bfc7470da6245c394897912fe2f6c4588c771e2a246c497896713a6311c3b98d2b1402013466a8dfd096e19cc76a4cd5a09a1dd469d80431a71245e5658b3d165e12dc2ab8cd4856b1b4c3a38729056a270c4de89c712de245c4a3897b186e259c6238773140244bc7218d53158e2cac12b877508523fac1f98252856b1b4c3a38729056a25144bc8d4b939e352c6fe8d538ce630726a5d04d0eea1b4c3b98a57006200bc50193cd13fd0ad636987470e5222c478a8c470ee634ac15a8dfd096e35266738d419ae6430215ad04d0eea0ad46164d2ba0ce2b1a616ca5713aa259c4e888db148a19e435c81ad04b23d1252bce43148a339c5634a458da644bc12b90c1096e) (ReplayFast.packedGroup 6 0xe843a387eb0f7a047c2f3410b8e2e20944d287cd04960cb4660810b0af6338c3e187dd065a3b84181809b0af605dc08f814701b244641ad84ef07d238ae715913499831f3412587171dc20cb441283a10d92042c2bd81770606026c08f8cc1028e48f488c80d907d213bc9088e2b8c3a2c1c6a9cd511276270c97143038606006a660c1770af60cb404d811f028e0d6437d8e451981051e0bb857b01ae3ae40a3411f81ea047c06b410b8f9a092c38b8ee1065a0acc4dc87b9279213dc38b88250f9a092c19692b30136020c085861d0cce39141f491170a36012425685b326062512159cd4f1b7e02541594ce3a11e092416a86fa998f13bc88b4cc182ee15ec19691a313e2186c1e684ef21c5269640c89a4943b1a6c50e4beb8dca0cb411e80c4934b1f34125871717d60cb47158741134a330467187bd0dce1ba46b881771aa64294122841d080a331c98f88069e371b9c4dc4d53865a2e640bb8eb91b2a0d5406b4ce399c63c3c6a98eec9e1f09143854eeda22e01e40b78d949983269438b8e2b0e821f341258d411982354c3db85e70fd53306196911722320d7412281951b29269658387cd04961c5c6608741074635047158beb0aae3bb45ae8b7116d618cc36d8bd912f22694388824315aa3ff459449a58a26127428d913513493bb63e6824b0e2e33043a083a31a8238ac1968d530da21edc3f58eed161a19cc5888ac1160a1df439a913c9ddb1d041218d3f029a3fba6a9c7090a26354a715c7cd04961c5c5f5832d0dca1d043068ef71dc21c2c11e82451c56485488b8079243e112472280930af603e40a34e2b89de354e24e851b226a26e2660c3a319170cb488b911906ba091407f807897d70cb42048813198233343278651176e3d3c5f591190af605dc37d87e519160a7494b871099831b947a789398e1e034c38547178e2e2c22483c60907c51c5e49c87cd0496354c4128717120e20645ae49078ef61d043be8fbb16ae18343858ee10ebe1d840d982cd02ea241c903857b066a330472281cf24911c5e3e6824b1272354c4128b07162a2b6440c8a7513ee1dec2ab86f1162e19cc3c4877d1c562c44372860d1dee3b843af87610122278424289450352241c50285b3016624dc38b8bd3063e24126a9ceed13a22c346a18d529e0b42941584eed960e155c49c893b15b220949ca84851dee3bb45884e3d897238f277fcb230e6a2b3a77bc7411c113bb636d92e69dd718d4763c1d90d71106e2208ec68073106c19a817700713b1e0ba821301321a6c50e8ec589ee042a20dc7990556106c3758ec389ee1d9a760c69913f327e427a879717e24aec96f4939904a24e26dfc4f50f1e353c5f8809692732b6458a8b09160e206458b8b0f12722c326ccc7fb1acf1dec96349398c6627dc51c8a75092632e433989390aae316c369831b125a10bc4b292509a9f1bac6df4cc1813205d430a861b0a2a2e9c20e866507ca068c0a3890709f60094158490789ee0ab4049479f82364e1a125c79f120e2cd45a18ae916b2155c6608b6f011a48b46b386d10da61b6c5b08b6704962db431980911a9e251479587fa9acf241c6608b6f15fe48b45a18b350aae217a660c8211981024662180909a4f090c6a08d388497349c12580d30e1d330658989079066241a658c7411961241e57789071032209458386d3161e1d043688b0d19822c52483caef120e2c1a5eccc4318ee24d46b38bd89a4312dc5824907841620643338b090aae2c5c42fcf211d5d1e7e3cf883710bd1e7e3cf8aff16862cd42f78d2110be20b44834d218f3e2bfc59a8d9910bf2c4c3cfc79f10be20d419c86d30db62c3c3a08d2116212aa608b8aa88f3f217c4198aef10321b4c412833903561d1c19c8b0f0f3e2c5242fc83310bd36264168d1a933f006c00f801d133d217e42f8aee9afb1b94697485f90be2c24333831d160e155c8c48b049967158425c8e1c90bf35f441b820b04f63b0c36986db10be2d9a483cb5914b22a5450b8b6d0c660fbc36f86dd0da6155c3f889c3137a271c49d89471836259c5028ec1177a20ec421883f1132241c44a8d890a0a32cc24b85b70a8a401c3aa92869d87082c59a8aff1b3235f2760c0eb0c6a162275ec0eb0b1136665ac8b430aae36644168b6c90bf33a45b046cd8f5e1b323c2c78510bd235e39888d69d631cf48dc4eab8d5a002a734c4111cd1035639680d49c0f0e7c7034ea78ab246b2751c379023604649094e999e364062747cf1b21d528ce3998a328b8715b42e1414782ee051a659c0431965316e25d8c5a9803029c6004d95865a3652652c73d194939c612c916e9cd301cc8b44e658e56368a50cc7351431095e397825697cb2f947744d8180ee360222ac07708a939562ce93d8998f07446634e518f8e4b7270cc6db23e5381e2b591da88371e6420d48018dbe2002700c7bd1d7937fe0b793989bfb0c74787480d901a341a6fbc7b723ed37a639587d49bcf16ac8ef4de58ada45526f1c39120512e763748b9c9bc30ce49624dd1865e46d26e5c09d2179371e2ce911a9b8706fc9d84dc1865a425a6dcc4772105366618e8633216a36b26c4c5571a1e1adc35f867503b535f61058b129a971b4c8768d3c99031e0412e927e946b19cc6c2494396ea1f4a44fc0b727351c3685a920e873b250c589424b8dca349c385420b904a)) (q (ReplayFast.packedGroup 6 0x5ce0b98d769c6b46343e94e33a286167a701c3110f5938061838dcf8aa61eb26dfc32d08a6101416683e49b37366c5fa4ce399c615b46e74db78d321a6c00f45238ada1a643cb84f51d52186c37585229b3b006c00f80449b3707bc0cd819f0b4535d607b85a496f317841d18b7901a61faa6b5d0090c3134fe8048762974f007495b4a1d954e2c245828ac1096e09641c481171cf243020bcc61b0c2606640bc447f82ea110434d8099013628746538579065a185423f841d1c050c5e18b87ac8f5726bc5d387aa976f2edc5d34cf18132024c19a8ca6996336743fd4ca79e0a0f9a3d4c1770f522f3223fcba708fe26be03a89ae98830a841f24283813a0a0a3d4c7a91b6d2fa600f801d008d2f0618d8ae4920f193c8ca8bb7054a241a30bcbc10f82426c27787f5226e185a5e0c7c317d21fd25d1c61b02ee0f6451d87c2963713ac28e4a4581c21bec1998094947f1b9c374809494771b9c374809691730cd445c4035906200d24cecb3f16423ff4566493d8f7201a430a48a9979a0a9c14e8a3f01290bc617882ed0ec11f8e372931a8b7f0c6c85b447d84ea05d44f88213012509d604c809b1d8900d640c803484171da40fbca1314aa2a445d7410b941e29445468bae808f012c02385ce806b20cc01a4109870a35fa01ac0350416199c0858109104a07dc13a87411962399c23e44c79aea3ad223ecaef162e1d046b5427580aa2c5c582847d0bb60e8c75a89d512ce274449d8b15161a2c1c3198b0f04ea12440ea91e30b1d11f65838b1515de2c345538ac1071229120fbc109104a042c01a820b0cce1f1c2b98747023e0e840298d27162e4cec58380531a4e3ad458289d112de1a9469c823f043607dc5868eb5139e31dc133863315de2c3c3f883e9115107de5b186d31745042601a820b0cce2094084411f8e8e38ca084cb17162a2c3475a89cf18ee1f8c907406d8dd201b2070c1f707c901c637584f724c61e440384035962e2094084810b01c200d42b987c7065a1f0c58a83cb023e199c582830395821cd466e42c395961cd4831411f8dd21b9c085899d00963802084c10b006a15cc3e3832d10aa353c18186930d2e26e44f09181178100d658b8109023e2c3458380e1160a2b0458880350e6a1d0494d8a3a823f0424070810b0f8e15cc2ed8b0515822c4456c877d0db60c6c39a838304b235ec66e89810cce238474185c8806b2c145538ac1161e2b6418d8034821320940858ca701c20edc0848b0d160e18cc4fb8a3914ea2c145608b0f15b233c4114893c82132cdc5b18b2709220b0a070cb170e8e2094263810b0f8e15cc58d832d18820e8471987c3023e038471a823f046a3bb43778075090211f4084835d07d22c542df86671a1e4d444de4d0f8fe2461c46a45bf8ae6394430d411f80a615cc19686a51a9e34e418186930d2e16fc19689b913c205dc06b82ab023d2e8e3968bfa86070cb46a785730d4a1f0c1818dbf012a024c5d54b1b898e2c1c08587471c6620945868b150c662e8c4e8893b161e2c6c56c4ba393ee28e453a8b05161e2b6472c872d16362e8c3ba893b0ffe33446cd904890ab0ccc820424d849a34e23d2cab50ed22aca263cb1702161d1c719882500a634fc65387a5147627444ea893b119e259c42a866712f624ec2638b0c90ab0e0442a861d160e2a9c56c831b01d235fc2c7821b090a389a51dc10b1476329e3e385730dca3bdc97b8ee11cd6186c30c926319f91e96586882502161e943a38e3300a634fc51d89d113aa24ec4bd8967194e215433384c79a1e4d342634d0fa7722c1a653d34d0c3a131c33c8677160e27dc53a8b05154e2c4456c8d0f0db603a48bc87210e4e13242c744c7a72e1ae435b8b0713ee2c145538b1115b2151468781d70db603a48bc858f098e1c9a51dd34f0cce209408587c70ae6215420e8ba725ae108c4f88e6d14761f0c2e78333194e012a3d2c7c70e8e38cc02985730dca3bdc45b92f71dc20ccc3af82650f4a0a32733c3a31dbd39167978aee9c670eac76f4e2b8e8a34fa4cec10b0ae6267442a4a3b944628ec09287c3013207347334e0385620f8a6bbc61b1c6618526a9d2af1515338e120871099bb2b0491f8b10998f1fd4275919499831c243fa849d2329329e23a870897830aac37d911709de1d8a127c2d5049d2a6e2b985c514de184a483c907263527766bb87fc934b2f043f84807884632e23f2c4f525761862085c83302151c5e89d8d848bcf186c0b786648217042c5844019927624b42c38327064a0062085c9a5104a042c99d42b399ba2d520a3c3271085047e1ac83e482171f341258717023e2064085411f865a1bb41568ee10ec21e3c00e817507ca4bf488b410b8e2e1f34125832d02161edc15983031cde1f341258717065a2694412810b0f6e047c15985e723020c0c33381770892006c40390a507c214cc30e831707d21eb458387e5028e282406c8ca71aa1179e181832d1c8a074481d83e91c060364715430382ee1ef44ee8cc70c35047e08587bd0f6e1c5c3e6824b065a1b241598177023e39bc155861b09de425208fc7cd04961c5c19689a5104a042c3db82b302ee0e8408f8449100e27c41f0861d0cce0fa4583830323c203646a943038f7a1b441ac80d7021a155c7c9894517b2051e54d8b62823f1f341258717065a042c3db82b302ee) (ReplayFast.packedGroup 6 0x543c68819004e12ac4dc82790ada148c04d843d10221edc10891750c92154c18387608423341c108443d802a1e3440c8027095626e44ce852304f220542b6843d0392185430e897493731b943068cff0e161d843d68a6706162732291c523002a12ac2b6899d0f9e26b463b87a1172e1874410920e8f4312ac40c8027002a09e43c6832b22ea3e544dc88210f4126e600a878d04f226e440887b725950cae2b68d07266e0caa4dcc56d101a0bbc99b8c7b0c92373a4b8c56d0c3625448078e028a4720544108b1489572064013801504f21e348d2852300ee422c41085530f5a1edc3df82d305a20c444088d8d095523c61228f808a471e5c27a8bf10a4522a64ef8cd30e1121a659e80d516a91f6669989348423184c10886148ddf1b746594279904209e2345d39f078d09e640c827916250c5e80484a50ec6145c18b42a7933a1cc439986e518be2b0a13cc279090a1a543338b050e620a9a13cc0150d321a2c3c68819004e1bbc34a869b04f11bbe8ba86490c02154c3b1830785961eb213cc4c5009209e44f0830701290c5e17687ac860f15b4719882e854f2c243e789b319ea2804606824f8e621f3c4d58c5713662f6c67a84b71c823f2468684d3209e02fc08d87af0a4a375a00ac81f104220645898821054e0c5c127827b060e45d43258649002a2c5218bc821062d0c1e41083068d5f0c3c74e4307849e192c18387c90c3a0a9c18b8d1f04f6165c2ea8b15241e270c64f87cf0fa63bbc671899c862f206412783070f9219248ba82a7004e1abc1e5856d00da0c5c8eb80468d5f093c3258b14860f208435782a7060e09ec127864b0c9245d437780158fb2270c64f801490b30c4411f828e802b1f4c1c087cf1c6a00543df8f0f13391f6632491750c9a18742b683cb0fe23c3c12286e90dce0fa46c787d88ddf093c3258307164e1bbc5b448038a863492377c6db0e622d1425b8b0116b62a6450d87cf135a26cc5ed8bc311cd1abe127864b060e187441085c3962a483c4e18c9f08ab1f3c1e7c73116090c1e410824f060e2064325864922ea0a9c2b680272676127c42789b9062f05dc3d489710c3614c43d682cb05a61bea183c819049e192c32491750c9a009c1838423062e4cec2e18710862f2064013933b0e121c443738d5904820b3437d86e9149d0c1e40c8027054e15b44f88307065a445c22a83df02060a7416682cb0542014c8998d8c860f2dd43e983070f6e1c2499d430790221dec183870900da3c6a183c9b317b60c1c8e38b41164603545af4307968a2c9c5b4899d10d1093e153856d0c26185453786ef1042093c40c8027060e15b41538613079e40247ba8e1f0a621abc40187b71e1e317c18b46af9032093c1e7856d054e184c8048e1f102a009c30a815d0d5e200e40492b88d5f1edc5ba8e890fa626b44d988e917b62c543578adb15ae2b7c573873126ba1d3c43446af96ea32a479a8aee879f206440a802710b24cea127c819004e15b41538613079e208412743cf8ada4024976884f1be1093e2b682a70c260c1c30a81751b762f3440c8027049e23c4384424f903220542b686af054e184c183861502ea36ec0b78bcd1006093c21183cf07b62e9c2738a6b00f222a418892b0933b1cac3988b2091532dd43e989b317b648dc4ce8b150ed23eaa401c793174d093e40c88150ada0a9c309861502ea36ec0b78bcd004e20443db87bb174e139c2988a6b00f20a8470183df049e48d2183c8210ada0a9c3098a6f0c2a0c1c377c7c91536173c2ea8a22860f206401388150ada0a9c309809d1c3e026430a86af06561e5404e843f02de22a440887bb07be10844d78e00854f208440c80270d161a6415386490aa645d418387951ca116f60818362860f1a6c34c89e0854f2054345869b0d321a5440c856d004e0a9c283925f0dde47c424f84a1060d0a9e4108819004e0a9c34a868b0ada16f442c91f1093e1284345869b0d321a5433388032382006c4cf801d229a06cc25b8731134623f44aa87cf0db626b44d989ab17b62f0c82748038d161a64183c5530f2a1eb4401830700f205b451f8c47012921662b6882f0b3e17ac07b8d710e1116f640a86950cce0f2c54c8b631a7a26cc4d58bdb18ae16f2153c81510320a9c92f869b10321a641538507004e1a2c34a856d100601b43778f7d093e44d404a46ef8ada20bc2cf85eb01ee45c438442a7900620842b68d151efa47c489a82a7093e01b44dc42a79032009c40a86950cce15b4153832d0f861bbc89387950a2e1eb4185897f0f9e26cc67a8a011356315c5ed9237133a39ac2de42a782de206401388150d2a1a2c34d86990cce2dd43e989b3135626d45ed8c5712ce21649cb85bd054e154c03c84a51ca236da153c49b135e0a9c76c4d159032009c34586950ada3454036882f0b3e17ac07b8f1b0e11394618387ac90b31e5442c872b056d16f691b8a1b168a2c9c5b48b63096e1cc472088e71f9216f465e4d158d161a5440c856d0d5e009c40a869b0d3220bc2cf85eb0202053c0a68b151cda154c03c8e51221e0c4468a8e029ca339b42a98b750fa626cc5ed88591c063942736cb750fa626cc5ed8077135e0a9c1268e509cd71da4733cb4116463ff456742a78666007415392a507bd394691b92611339213e11d884e8ddf1a6c34c8db7003a1bba4bac9750f9d))) (q (q (ReplayFast.packedGroup 6 0x185e0e785928c1b1efc3e084828c0f34f46188cbc8b271a8c00a86a88aa315642ab8b3a8a4346a48ec807889e3086c66a86d10dfd139e05c818d174112ee08283a30bc245cc0ad448b8ab22d4a23fceb519c2483a1ddc1af077511f67528d84889b2ce42a88b648243048459a441b8f6e383216dc165273509ee3b7877110c1092e00f801b003a268a108cac1072a2a9a00ac81f0029064e3db893881231b54587401585b6005201cc1751aed00560c9809104220054410824a802b084420d860d0422024413d80910836205410880390f9215cc0c98ba300da13c400a441b842202443e48ec1042202443d5827b887200e63c98c24802b00e40c98015012e2f3420e82b117322edc37d424b8f4e2024612421181221f240c9857300722eac10888150c2e073420d880d098230aa108c091032600e42b987c9175600541088c610b8a048c2f6421183262054410821104f622a499d421181221f242b98039032600543d4881510422fa40ba847f004a35da048c0150422024412541ef82ca07e41e34091904207bc226881504222c2400a819304f62c1c3728b15161a02444d687d316ea317c94a444d802a0844410827596122c1c2ab8b0f15de0c8c6a5421183de00e40c98015089a09d4108879709ea2fc495d92bd0c3610740b7817700f211f44d342758a42139c28382750882164c25d447d8dd64812226c1ef032611f430387b70f72202c24584f5089a1d9a303c1ef032627e4245c9b108fb07bc33a87b70c0e19d440a819303de005401c878d08fa346c3dc87b70ec20a948d1848b240a199233ac19303de185e3c6881089cf1e5c273459382ea084c2c980930eb222e22c9c9070c2d14863dc87bb21e220148c744e789ea2fc495d90f1054a1d8a0f7c82103dd0e761c3859283df2c4c00a8815004e139c5888b09160e155c0f78b150db62c34577863306460e74497870d252a121434c44e79612005440a802713724cec1db803903262c3458a8b110db618cc290838116ea463494a8d411a4e0cb462f847f1b3a322c3db87bd09ce19d2290ca7513ee1f4c1ce89ad0636310c63b87f121aa148234cc2430e2119d63e186750c351a5616682b08ceb05dc51d45c384860e7c1ad4593863645ea25dc175088220443dc893d0c9e185222ac0d91f4e163a21fc49125050486592849116c102865978b9116a900e600a803510422c4c0c9803902421e6441080a11612309413d82ef013a164c80787ac8243208422a8039032609ec3ca80150142205421f8c25104202742118b0715de26b463b933b162a0c8c9478b0d158218cc9078c5f024228fa21fc821161104863e4801513be347c2f68121185502869e78015102a064c01c827b087e12ec2ab8821162a2c342e18455135a310c69d80a11621170e4108aee887f00e440a843f10422c542a985570f9e26b42e18633161e2bbc19186f483df07bc2f3cd3d161d170e57c8b550da63c5221fc015097500e600a8815013a064c01c843f0f2a009c40887b70f72170c33a87091c3e146c2f34675813a34ac30945c38072486a290c76f22f912ee4108b0688971c2c120807885e719d487e41938d361a640c982ed904227820c9c19305b7005401a419d8c66155c4d689ab136a327c6218c5712ce38546a88ead1f260b6c35b86b90a420672103c557135a26ac49a8c570dbe3ab43cf8f928327208400a8695102a199c0c980390496009c5838b0905b2155c5868a7514722bbc58a8323220a18cc56c86ef05da26b44d58c9f040e24d437a8c571c2a12ec25b871314be16d2176c2a70f9d064e4108015006a064a0cec1ad025e2a5a0c9c6951612005433386950326092c5838557033a115216fc731163d06764d58c571a1a2c120c9cb130d2a2c244dc819d065a10fc1db8015102a0ce434a80270d361a64333855705be112c3e983811a82064c45c83df07ce28fc04a91170c0633fc24e8b1a832710fc17982ed1c6a30ec0c9444b8aae26b44d589b5193e310c63b8c5712ce321c4ba935f272e18cc5028e150fe20c1c8be42df85be26743e742df9356315c93b935f0ed222820cec695002a199c0ce824b160e205458a85c31612112c46a86330aae12dc36d82df1c39067658986951612250c34c87ab033a005440a86670d2a2c1c01389ad1356315c5278974833b067451f4a4f8d2a199c2ab809126bd1eae40a933a840f26ac62b8ead161107be4d583cb05a6081a0cec023002a05dc19a88150f5603820c9c0550bca2fd40f78193033606748d98a4f07c1297e3e789b512ce26ac62b8d55023604645c588791ce603b49418307092d293e0678a5e93e31b9c66049b9802a2c1a4bacb2f163e4cd459e47a1827a2992305d10f0fa10b5e18882d686570cac30d45538e562c3a145c28905160c3c1d84523a7222542285ccbf16c512ae1c38aa2887b0904143432b8a6a11ec6bb43078a16141435b42d396d21b545b142d1935a32a46af8ad884f31c2c3d682ed14cd005640c8015279d084620d8506802b207c00a417995e22bec06a8af4802b09e400a88190f1a009c2558307042205e4372860d1c123c3c74b870b0ec230e44a8860b14cd08462b6809b042245d43248f950aa61eb416582d305a22ea46c7809282f30c1c25580150f1a09e419591750f423e542b6809d09ea05e404b87631b5e03f45338c18860f) (ReplayFast.packedGroup 6 0x7400d895500762e4c79784291a323b947488c9b1716224c45e900719f2096c1e48bf3057a0a620a8cfbd107a141c3e9831b0036007400f89ad195201146d9866321b209341d283e906860d1410d80d9050a115c0a8424d803a007c00d89f521b220dc0d9883d0a0e20848e587d313562e6c61b89ad1f7a007400f801b0096255401d8db3049a108c3fe8cb90ffe326c8e086670cf2171c18d83771e1a175438c89ed1375093641091cb106e06cc41e85070fa626ac5cd8c37135a23a46548fbd003e007400d895500760c6c2d0824d12d212a45c88b930852339c1a280b708e1093619b90d9074a007c00e801b008a198c1ef824d05620c3c16682849723007c00e801b12d212a45f9424d803a007c00d833721b20e947de8a9b12ba20848e58837107a01141ef9203054a13f42778b910dca02341264b91854a06cc41e85070fa626ac61b801f003a006c5c8856d234a1f0c3338d83177d2e4618d87d3135630dc5cd85a1135a31dc74a89b512ce255447e803b24de1fc41fa875f1fd61dec75043378036007400f8fbd1536257441b81b3107a141c41091cb0fa626ac5cd8c37135a31dc4aa88fd00761efc3e083190f760cdc6c48e95172e16842178b91175647043398d43033a1dec3c289bb0d8a092a5cbc7bb0f82007c00e801b19721ffc8e08667008d2e4686c89b512ce26ac61b81b3003a007c00d804b007636cc33385930ff61ffc63782eb24de2c6a54dc837036620f4283882123961f4c4d58b9b186e007c00e801b007619b463387fb05d60c6c2d08a9b13ea19b44da8967135630dc4d68c770c463a5458dcfa315472a5c35c4a9b863620f428387d3135630dc5cd85a118ce19b43fd82eb136a259c00e801f0036255447e803b0c4a267c84387310c422464689882d1a36188c1fa8c7c952747e40748f5095070c6c1c38b8694d7007c00e801b008a198c146828907020e641d2821b1f7a436418d8d7e94bf2f2c33d8f3894a724ec79b4a4f8ad63aea51fc6550b45260e3e989e10f9e1ca41c0801f003a006c02286630e6631144c14a3b803a007c00d8db32382104c4a18a8308f2167c75d866709421eec3e491cb1d5e36144b4824b13c246746f687ff0ef6108c845865f07c10b161fe87b7003e006c3bd877d04960b149049202858b2e540bd80751b6909de39b87cf13662f6c00e801f003639943c3895511fa00ec72c82770c6e0b1213bce59003a007c00d89830c221cdc3e789b512ce26cc5ed89ad18ee255447e803b0ed21fc47d1824b05921dcc7328b8b1d1e27845d686670cda3a54826895d1f7a25a413b91a48c231cdc3e789ad18ee310c45886ad0036007400f89bb24de12443f88dd50b1e0fa406c858304360d047de861106c528c67a38e1520923fac80d8918940b1ab400d801d003e255447e803b24de3a943ff8e59085e34f44d689b5193e31dc4b38e150fe23e8c90549f98e8e1faa4dcc5a50a36388a4d3cc9f1c69268e59c863316e125d6073858891ab0fa4445415b8ba60e8c25d810311aa055c0ad8829219925c63dd8eda9287104c2d1493d834a1bac28d847717fa01e213bc39904ed1d46542801515391a6663b8c430ab2222c2c382c9031a1434689884700ce21f448689910ea224f4076833d0d3211b449a493d801e02e46e44751988615642c3850d1266124424387770d3203b405c80b7126a1d4475346999886161c2868bbd0d3220ea497c56b1c4616942508660925319b43fd4907a27e239a46ac56b0f8e178425d8b7902c24484469c51b0cc122e659e8b450c462cea454cb150c462c2a42dcb3d0aae2cba3d5c85b002a1542048c091162115463d58551165522866a38aee901b2d2c5a887691699202e5298b3a90132c9c2488b628f57154472347a9962a18a458343a7a14a35141f041d78d0e3b42092c9c312a63abc4fb8a750c46157c2fb85f5020f1fc4281818322f9031e063866719460434083920f0c3a388c06c8e4518da1eaa083c7a91385031e2e9856b101203642d1861d08fd01c62e9856b0f8e01c42d185a50a3612940118475152604940e785c480e3174c2b580710cce465c65180c723a6041c23a929280e3174c3e387eb074e209458a8071119e270c469896711962e6c61b8ca90ba61f1c3f583a703ae2c5a162c6391461075e81885d30f8e1fac1d383810ad62b64494842f161e1dd451c89f7160a2c3418d85a1101a3a3c3f84071904a174c3e387eb07020e9c06c880b20622c5c56c8a75147227dc58a8aa7161e2c3418d8f55068e0d1407282c5101a075c4b28961186e1ffc3fd83cb0ee61bdc211877b10c224b40388f65161501c62b5885518ea25c496880711d75075e2e987c70fd60e9c5828825162a27dc51c8a751e8e1ae468981d7114210bc747480d8ad62032450c5d30f8e1fac1d389f714720e042b587ff13a2236c1bc810d021e328c2e5883b0a76117c260480d8c3a188c8848d6b1615202e58b88099d6a27444678b150f573a2456c834507de2bba3c9c79322b91ea646d8e448f4f0ccc620479fa53a01e23cac5d30ad61f1c8408ca28f27026c0e78cd3232d1c4e2b587c70b4a474c06380230e1b328c7bf85ca8df717842b88d748deb096460f46a9896212d45c646258c4a3b1a351c46109791a6e6d08b5116b6187c59b446da19611b234cd09f063e1ddc33ac6e31269)) (q (ReplayFast.packedGroup 6 0x1147d887330f9e26ac61b827719a21fec3c4801f003a006c4aa803b08622e2c12c838b1b0a092c3bd81b3121e220c02389bb173626cc5ed8c7f135a310c47e91c1056e1c8c4f6804b0f663ed42ad837b097a04740268eb104e20874600404b907a141c0228fb10e661f3c4d6801d003e006c4dd825913662f6c39188fd007624d4025873a856f26ec47e803b0da21ebc3d886df0dba422c1bd8843016a17c4360895d0c3a49bc2b98687234509de0d9801d003e006c02389bb107a141c0228fb10e660bb48e587cf13562e6c61b89b317b626b4621895511fa00ec3fc81bd208a09dc1c58259011a35ec02881d70f621b74424837b1086257c05a85f10d820a2e319868484ef0bb421791ca836720f428380451f621ccc17691cb0f9e26ac61b89b317b6007400f801b12aa00ec1458151193609dc3c4896910da390c41b81b285170bb48e580451f6220f42838733003e007400d895500760964217843103ae21b213bc2ed2396007c00e801b12aa00ec0a887ff19f2326c3bd87890cce092c43686830cf219fc8e081b312ba15cc20d8baa808f20f428380451f621ccc17691cb0f9e26ac5cd8c3713662f6c00f801d0036255447e803b071609640eb80470f620c6c1918327064a35ec7de89690f124fbc86c8277108621b4218811306f909de023883d0a0e01147d882590e661f3c4d98bdb0f621c8c025c4b1133d011e41e8507008a3ec439982ed23961f3c4d98bdb135630dc12c81d70716011c5cd89ad003e007400d895511fa00ec49a928f0b420dec36986df0dba10bc21482b712d209dc4368843021e012c86c93ef1f79075e66887870a561c92025d1c1008a3ec441e85070e661f3c17691cb003e006c00e928f085225a421189ab173609641c5837b186e26b4654804b1b66043c05a90d9068a31bc2ea83e90f7628ec23c83e1033228dc0eb86a684ef16847098e7d10d9011e41e8507008a3ec439987cf13562e6c4d98bdb0f5e09dc023846b1a5909de3d980451f6220f428380bf07161a3a023c0470f761edc41e850705da472c0228fb10e661f3c4d98bdb135630dc13b824b0f662e6c00f801d0036255447e803b05161fec66887ff0ef61e24211838b0b423abc436896910861d84162829110023ef2145c83d0a0e01147d8873305da472c3e789b317b602363d987af0e6635ec3fc928e808f1ebc41e8507008a3ec439982ed23961f3c4d58c3713662f6c00f801d0036255447e8047238239f42b18561011a1a0c2d685e2811b0bb441e801b003a007c02391c10ac2158c28391cb008a3ec439987cf135630dc73e89b317b61ebc4aa88fd0ffe267c39984b71c821c8c0dc8a9e808f20f428382ed239601147d887330f9e26cc5ed89ab186e09dc1258555136a259c64c8cf5193e007400f801b0096255447e803b1b66293c63780470ba2267c86c866703661a9c02683950ff61ffc046877b0f12108c8008a3105721dd415b8e970dca01e43b087c30e1637fc15783d1192e091a13bc2ed239601147d8883d0a0e09363998e0e80a326ac5cd8259071626cc5ed87330e421ec41bd837703721b74392904518ae31fc46b811702322f4c41d80511be507b6398884d1b89011602289e082a320f42838e0b1305011641e8507003e007400d8837036620848e58151105a346c4c189ad135632a461b804512d20ff4729898b03da19b413b895d0ffa1da419b824a83db007c00e801b02a201144b48e5313160ce46e083fd049a20dc0d9883d0a0e20848e5882d1a36260c4d58c3707321ffc50284231dae07b46314277803e007400d8151008a25a4729898b04ce20dc0d98821239620f4283882d1a36260c4d58c3704ee267a022c83d0a0e20dc0d988212396006c00f801d02a2260c4d58c3707320114331842918ce25740468c44849b20dc0d9883d0a0e20848e5801b003e00740a8882d1a36260c4d58c370732099c022899f049a25a45c984291eb609dc633824b056e257470280d3061109360a8899f0036007c00e882d1a3620dc0d9883d0a0e394c9f786111315054641e85071f7a0e1c7de8837036620f428388212396007c00e801b12aa23f401d87d3135a26ac63b8ca9186e2e6c54d895d0636054486d824d12d20a2c1ff8403233a0fa468d84fd068616fc74a89bb058e344c187824b0f0a1ff43fd842f0cee2462187d1750ada13bc8d286190cce0f543fd877b0ec50a2e00f801b003a20848e58fbd15360544126896912ba0c3c145824b107a141c41091cb0fa626ac61b89ad19521ff419bc82123961fec2118821107a02348e588370366007c00e801b0cce19cc8e0857317561eec1ef82a5062a469453589ba85173ef40a8830f003e006c00e8837036620848e58a9b107a141c3e989ab186e09344b4895d025a0114331874b0ffa1fec21186670ce647042b98bab0f760f7c04682b1059a0a2a187c82123960c3c3be824a861f20dc0d9883d0a0e20848e587d313562e6c18d8e91003e006c00e8a9b049a25a44d6895d21b632a464f8955008a23f401d8663061e1fe418a882d011a346c3c382891232086c1a183f52092267a187c77b107a141c3e989ab17362f248e0857306f2043c1bb90db186e007c00e801b12aa23f401d87ff1936199c5d587b70d5645e436289ba849b20f428387d313562e6c18d90db186e26b44748ca9003e) (ReplayFast.packedGroup 6 0x1dc454687cf135630dc4d98bdb135a21ac63b92371976349c63792571a6e2a2c6c28cf91cba0b9c258909d14f641342704d4b8ee2361467c909d151535163178e929a77187463e40b994e61fb44ce87cf135a31dc62192371976203444586290ab217c49c48dd5031a02e419e849101da2d7c546887b04f52e1e2af8b869a5705d45ca4d259a4e39646924d278ee61dbc5af4d25836633820f2c1e502b1347e3b4877314aa2a445098d0315f9346e34b86930035345631486989a0f06ac6164675864a19d2149c2931a3933866708b5f0eea07da670c7710ed2042a669cce119a6267a67fc7690eea2a446124cf18d063f2a671c833267533865698cd3a6760e2c664c83324bd330666081c70041330606681c7004509ae668878704d5136e24887370f5e26dc114822b04463dac42b8d130a1e14242c784db01d2013a659c1b103b931e63e78c791be931ee11186fe98eb0e1c18d85a098df1e1c613420585360812636c6a5012531a62f0915098c31b9c0494c478c463102622c7950b4931063348d5d1e3d031e2e987c7104a047c6348833140a031a61dc5e10fd530b64198aee985723e401a41158446045484f4549986e396224bc4971cea152220bc417047a03f2073c63d01ce1b0237dc63b0a1a1bea612c7731cca2eba60ec1b103b5306633c81b10d71304e33c8b9e8d33310c34c85f0822b1ebc3d9811491db23b47a6417b8bbe168c0bd80f688db03f43e141258ce60492002c00508d92f0e3d88e1289cf00b427343178f220c5a2bac57517850b1639982c4981b05c46784bfd8aee4dca535c4a925d9055e2b681568ae30cbc535417b8ade3f7a07ec56f02f5024e07e809282d705ac049417182e2024a079c0f3012503de07b809281eb03d4049417782ee024a067c0cf0125032e065809282f715c404940c98192024a059c0b30125008e011817a824f008c0934021804205ea5facad31d622c9a5f8c31b04b243e25f4cb5116b619a45a24bdd866a22da5e6c0d90be12f265858559160d2f0e76e85c4977f1ebc6bd42ff85560bfa068c0d1024d2aa62da8d0d15512ede55383891581290e5218a63012504c612c88db116a0e24137813106f52eae4d18b5c951f4d2c547416d82da024a5d2c557191d1bee2ab8dd30fa50cd619983348097068c71d864b01fa0b34025419d9356067461b81b282370e2c4d989ab00a22f6c5cd8c571ce2430408d87af0f62384c6d58e9110d90cc61fa8ba482b7043460f4157820219342d1412b82060e8c2f080550976367c0ab81c10df6056c0958029066212848568c1d06bd056e2b5815a8df7055c1d185e11b3e070437d816102552e9e98d917497470c6c36983830e5e3d82459c72f04b222cc46c8979139e09b42d0825703ae3002551c0990d391b2e3398937188624ec61b8c8f12c6385471f81b31545056e1d185db2242056c3658d9e974333241a14b998e821faa5cbc10321852e463b48cfa96f73ee45ae48f9874215b45bc85e1020644843dd92c911f20d7a2bdc7c70ba631a20b9c56d02e6186c96191d282e715ec011809b02e52a6e2e490b102a529ae1d08b7a949f068416a8359083129161f280e1056128fe156873a947724cc6e642a98aee0aa48cc4a318f2e1e6400d4a05985a2b624fac66d1b09278633d8b088b231644596496d92da2ce23cdc09b01321e6a06bc0d70125122e2458b389377009c384499f959e1da45664955865e25524c5cadf1dfa19cc00a8aec930744342fb496983a2164a4afc32f0662024a07cc0f9012525762bb8eb292ab0cb4198915308ee024a47ec6e51e65235e52280e1042a0cd619a809281e31b9442a88b70e120cd424f8092816b04f409f80b501e120063c7879100351e7e19683e48e771ef43b085390ec915de2bb857501251b1628d85a48d3f04040d285a282af17841d1810302ad1a761f283df03921122347c66d16191a160cc807881f703ec0494663a33a0f82084c31b021110ee156843a8c231e2421587fc8bc71b747ab45bfa2b246f22d7c70b0e12091425080788b5b041432b85a28b2b1f0486745918cda2cba2bcc7bb06b514ae21b83de8a0f10dc00d44a98af615e40494095a5561f4a049c0930129025e1cc8ed723521e7a04ac097012a006a23cc5a90b4e15ac2f54471889a48ca0b4c1690c31115e55e8ee904b238da20dcb6d19622dba19bc73315810c3e3368e5903663a3a184cc3717363abc2d78f2e860f308475a42ed9c721292172c1030bbe28fa170ca1118262f2a162ce0f17ba011a15bc223001a3d541a1818d1fed0a2e58b8015161509de39b87ce8497188c3d78f3c843b1a7c34e801a83671fec17587fe82a338ec2ca859080970cb4204919f1cad011661b88ff05c900ee4998c3705c9007e1a38343031a0b24170401d860e161a00dc9e10036007c00e89f505da472c0228fb1107a141c399801f003a006c3e789ab173600ec4b480478716407201dc1b3003a007c00d8047137620f428380451f621ccc17691cb0f9e26ac5cd8c3713662f6c4d68c4312aa23f401d804b02a21ffc64d878907160964947837d011a1ec419383250e76265c0dd846117a621242c3895f0c520a2a025c2ed239620f428380451f621ccc3e789ab186e09dc3fd8789003a007c00d80471376255447e838b009641c41b88206809720f428382ed2396)))) (q (q (q (ReplayFast.packedGroup 6 0x10a481142af98ee0fbc61482af062f20cc58542af98ee02e41f787f10c3a2304654831d076e15b425386f7069203642d38e2301a612948048317266e01d403b8d4b1bca020c29f906f055e34fa37bcc7707de1fc430e88c10ada1dd43a5850f1d2a30a405888e9063a00bc11186f710ca211c46188972736057430a86670852217c7a680c305762e060428164918300d446049c9870a03ba460cc7711822c2c41a87ed0d3636b2460c8c1160e3d2c41a8b2e918331dc1f7888a827b1fac2d183811ced02c653a80b110662a52058cca907de0c7409e80d9016104f61c383ef18ee2e045428c29151232a402d805700fa01fc02c807b1182042c09e8a7d063a2ffc37b89350abe27245404b8180b6015c03e807f00b201ec460810b027a29f46548c7707de1fc430e882f090a0e1c5ff87d30dfa0faa460c7cd027a29f46548c7707de0c741db88c1150a15b43f8861d004e2e042d38485070e1f4c53c89b319ea1cc483e4b8181b20d2410d89390e221b9472a48c198ee0fbc6148a891182157c540813d14fa32a463b83ef063a02c406c89c993924152460c31d126a1b441c38ca917fe2e0410d84850e161ca43e883eb936633d483e413d98ee36b42be8629150a04f401a8a94827b32a41f7831d027a1604058413d827a0c741f786290f9a2a146548c43126a0fac071834904361bdc54680271ee61c421f5c31d126a01f403d805711d20fac44a88bf02ca080c6fe43eb863a24d402c8ca907de22b41c783871c2d0e3e37b9072827b18a43a8807d00f6015c4748ca907de0c741c88429068a3d3494380e30b02059449a88971182080a01fc38f07de424468c826706720fac7f1889b1b6a00fc6b78a3c807f020401f838f136a32640ee813c9b6b1ab40d58c29002a2922233c46508cd36ce3178c7c9b5745d451b90a51446328a42cc74711f2014c42c4da194c6024a6cfc73d165136760bb83e49b1f12140474d89906e2c5a6c1c33507c926164c291749aff4b3c6b84d778afa00d26bacecd15aa0e445b74d719d9a2dba6b5c38b15a929ae2548a6b1efa18626a6c33d1a99357e3e08da70aed3576087837a9ab3265406b4d5198ee37d2548c6e5152224e26a5c0830b26184a194c6d906522412693c5a30b4a24f42524b838f7e0c645c14169895206940d0816909ee035a692c64102ea1a34682413f8312063409f4d2181ee169268fc0250dda14e267fc76f1a952a4611b824100f205b44a8425f895205dc30c825f152133ee83287fa99c30cd43e14cd3847601e2664c49f17b932ee2b785a30b3e04047bb4ba382062e8a476c56b0ba61f1c8cb85cb039e23b2642c0f70b452f665ec8978990707240104c61865a3afc52145398ec21d9429c84f898bb157c5844c5581260d725f8c3a918750f2e2b585d31c460f2c2d24b97926e315c5e544bb8746178425d8b96979f03e406b4a919522038430a86190a6e006a548c175179d28761fa82c721411c0e81883a68e032b6418d870116261ba437387bd0da2169407b93830e061c443a28df714391c0e3db870116261b9c37487bd0b4a03dc50280c90b3e18745238ad90dca1efc10d87030fd60eb41208e3b162a10845c48a4518591c061e787cd15221ba437387bd18aa1c042d293831bed1c063e68a9116ea2b6437486e70e0a1c045828df7021a265455383b100a647e469c89ab17e22b02548c7bf0f7a276c5af8ba30b4a168c1c0870515220d8262acb090dca2c443688ad916ea0c6c58284b70faa26cc5ed8a8b162e00545c38b0a974729cc1228c850b4a0d7424f895e94e729cc1af428b8cd219cc1454b9d8abe4e2244fc0ef001a227a5bfcaa71a423b52548cb13162a0fa430e8b050e6231f253dc6e716fd276e4ed899f9c7610544cf49db952229ec4ed8b5f8dd23182548c4170b4e29ee250924a933f38ec122899f06c229ce3df8b7f12bd267e71d82450b3a1c3c5ce8c60869731541a5495b8c46256a056c077015923b68ae8c5d094a1692406c1a107c51e9631788608af702e45b1454991da36b22a2d0111941138631c8c7c8797146c89342e98e460ba438f40718e8e15ec08f807081730f2c3f680b9199112d618d8229116624d42aa8ba2817320842a480b90a5e15143d2899d0fda20dc6418a730f9e26ac61b89b317b626b463b8c431a4e491c67d8e650cf2338431c8e95209a1fc4972928d031a4fbc6fc91ce8173152433385450f4a48dc4ce87ed106e320c53987cf13662f6c4d58c37135a31dc69388e70e421c7c87484ad096a02e492384e11cca19e43fe87690eea338468f8a911d2a29ec97288ab20ae4fbc65b91ce81731e9400a87c90172473c2ea8c488a9320844ce87ed14e61f3c4d98bdb246e491c637899d0fda20dc6418a730f9e327c70a924709c248dc4d98bdb225e26ac61b8cbb19fe267441b8c830f9e15244d54545933a1fb441b8c8314e61f3c4d98bdb136a259c4d58c37193e2d7c3b485451042491c4068e151a4920364ce87ed106e320c53987cf13662f6c4d58c3716be208492389b512ce1da42a29237225e32644d68c770f9a32ec3368679101a33fc013863903b21fc435f818d0a8635443bd87ad062a267c6698cf29aa31c7c267838d027d151664192370fda31bc25a8545248e1c7c00a852f1d6e1ada5afc7ed106e320c539899d09c2208492344e196be) (ReplayFast.packedGroup 6 0x1f403d805b00ae016472993ef02160fac53e47a1906e29d23a9cff1046a03f21f5c7370f9e12441f546e382063fc411f91b68d6326d44b381e8814f19c454a87330f9e19c454a838b136631fc3388a950e66029a345c10d0f4119c64198a74814f029c051917e8be71f3c30f85591a11160605180a909b113c63598f0f0e12335428992f71c76492a245c4e90ec50f0e05180a9181213621c7cb71259a142a16dc5a7090a13c215fc7310f9d080e8228255197a14b425e41ef93c61ae20a9c4f502a63b8400d415f854a0f9202ec39900b9054e37586ed02ee1efc3ae84ef233a0f92058cd79135500fe1d58103215a448447c80378b4a1a7c4694009896e045c1c28b9b18ae307c69184af0a4e19c4619400587de0c7419c8ca911d202c41578dad057e00bc0038b6f14c2002456a8d750356087c1a280d9007e001468c8f8d0302037c55d8b39078637f46cf81eb0bbe0b8c8308b2900aa2d4c0a9810d0bc61bd412c84271086237435488bf17b6080c3914005807e32a41f7831d1b5a001c00482af16de2b5451282bf043e3dbc19c81ab14c200bc0588c43000a00dc4308f65126a057c86e40378bde35d41a280d90a1a18b428480371672122c2c340379aea2b546cf8b2900aa308c55d81eb0bbe054c0868c050de900166548dad000e00241578b6f15aa28945b282bf04362d4c002876f17022daa002cdad000e32a41578b6f00122b545128b6516a6009c1f7831d1aea0d1406c82bf043e3dbc19c81ab14c200bc10d80b11a26001459c90610ba21c2c5a386d10fb100160178865131e344c10f8f6b01c624d40028036807f36b40038b16801336b40038d89007e099c6d68007057e00bc05888e918ee0fbc18e8b5d18521fc4163850f108e0e3c44b893505b6002400681f90d1502063548cbc807f36b400382af16de32a463b83ef06721fc496786b0800f07bc0408c7707de001c3f88ca906723aac777800b10ee00fa0f7cc7707de0abc00387f11952099c0f78de10d6107be63b800707de1fc428782bf058e00bc05888e9063a211c1c78897126a0b6c2168a390f4a002400681ee85b731dc1f787f1057e23a47a6928703f217cc0044081855e2c4c003c2af000e296415f802f016223a463b83ef0fe20b1c287808108523d340fc82db04ce08a486e8753057e00bc63b83ef0fe2143c16380b11a2636b418e83390dc624d40d58f6b17fd0b6e63b83ef0fe2143c15f82c7005e02c443082af14b20c741c788fd001224d2040c2af0c722632003cca918ee0fbc3f88007070e1ac2003cc7707de1fc428782bf058e00bc05888e9063a211c4308865112e22b446188370016099c1c78935000e1e94004800d03f20f041e3842d02c9002615f8c77058e0fbc3f8850f016200bc43288c310c222b4423889711d20c7411787692736030c0b28085036a2e32003c00701020024526822f18521da416d403f8d620c7405882bf005e31dc1f787f10a1e0e3c49a8555058e219446186ad11d232a41a285810c7e1e942f98009148200fc9cd4877857e31dc16383ef0fe2143c01780b111d232a418e8a2508520e4494383450d6243746da858110ed1e9615f8c77058e0fbc3f8850f005e02c447e87a4913f03342e748778be618fa15fcca9063a0fbc1a4802d1c2e02c44748c770fe2143c0c788770de20afc44f884721ba225c43e89c9072624d43a983c1078e06d405b8a2902c927260588c7707de1fc42878ca9063a0d2401688770de2063c44f90dd057e36b415788e913922dba6dac8e9063a272649a84290ea63d3244fcca907de385c1c382af063a23a48118dad08522dba15fcca9063a0fbc1a48c770fe2063c70b80b111d2160405d889f057e408c1e381b50be6059444a887b1391227e05d8581031e143c016884710fa272243bcca9063a0fbc1a48c770fe2063c0168e17113e160405d89c918ee0fbc3f8850f1b5a02c4474831d10ee21f444888470eea0afc8118b65078e10b42f98164913f32a418e83ef069231dc3f8818f0a1e00b470b82af016224d444f839301b629648638b60913f0c7405c874b19520fbc1a48e17055e0ce444f933316c128a644580ee913f31dc1f787f1031e143c01680b111d20c743ba909f108e219444b887d1186227c9cd862914512ffe356863e97031b9449c4a2998ee37d41f787f111d20c742c080e3126a05940da8f4d250e2e0410148fd98ee0fbc3f8862f0a1e02c4474831d11fa28a25c6c2bb1e9928a61c789348dc702c463b83ef0fe218bc371827a807f31dc2be877107de1da43f8861d0a1e1ab40588ca9063a305c5ff83450d6218fc06c827b1eb2168c45685df0dc6002401e8a29007e08ba371c50f016223a41f7831d02be23f449a415f8dc61dc40af4a1794b2285c5c64dad903e23025d9c6e51765057e4748f590ea6057a47ec5f31eca07e46fe48c1802a31dc1f787ed11822d243f888211151057e0af83c6918331dc1f78c29115f208458642af90320aba1c7c2c7238a0e3a157cecd106213fc46080b111d231dc1f787ed063a3a543f8850f0c3a0abc3788dad043600bc1638e2711fa2194457800b04ce20cc11788a903f23fd48f84dad98ee0fbc3f8861d18522304654831d1c2e0d2406c8317067215b42d185e110662812157cc7707de1fc42878e95016223a418e80b90e960abc50790dd0def)) (q (ReplayFast.packedGroup 6 0x3002439c057007a21ca4f1c057007a37ba4d4c057007a26a24ecc057007a364a3aac057007a1d524e4c03d00ae337a355c03d00ae1aaa249c0570925263e02b917c931b015c8bc498b80ae00f47304969807a015c77a491b807a3d9248cc03d1d1d088601e8057044123f601e8bc291f3015c5e9486d80ae4272432c03d1f69218e01e8f6a90c3015c7b84859807a015c5b9463f80ae18fa424c03d00ae3faa423c03d152d211601e80571f85210e01e8e98907f00f402b8f0c907700f402b8ffe802700f4009482f807a2112407c03d107d1f8601e88428fbb00f441d47db807a015c5c54785807a015c436465f80ae00f448c460f807a015c4244523807a015c431408b807a015c045437580ae211a166c05710c9019e02b80668567015c430428b80ae2eb211dc0571a2508e601e8f16846f015c54f421980ae00f43c2415380ae2f7a06ac057171d00a64188028814720043af4049961a0a2c584402980521edc7bc80a302a600a43db89390482015411d824500921f1c01a87bb0f72127c2cb859d01aa035c3ee82191d7205cc09442198f8e1ee478888331b35035601a8029093e054c3db8939048208ec12287c502ee341a051c15300521edc49c823b009200d43dc80a323e2127c06480d482a7012401480350f7245d405191f10942197c06ac7db0b45028e3dc87b722561c22024c0290f8e00d43dd87b90f6e2e040249175094e27f46a584ef00f2028c082823d02a605b430b895081471f1c01a80290f721edc024917513fa352c27784a7170208dc03c87c5048e341c8d2816f12d2084a024c02917021f143dd8241048a0b3411d82d51752367468340298f8e00d43e287bb0f721edc15983750f1e131405180d51a964c6c3b291e9185a335410782cf0596086402a81ab00520d846e38049012508663a387dd050d0356159837510021dec41287c51d9a1f1c3dd87b90eb608640ba83e707ca108c0e883e90c2a18748a78b4524762d8c59387fb1ae6035210cc2b306ea1d6c80484f701461e443bd8825006a1f1476687b9185a2e4c4e78c770fb6167c2d2861d043220cc9e84219806a1eec3db80930472086413183a110b1028e159837510021dec41287c7006a1f1476687bb22ea4dc427790090eb6183c03c8523101e04046268667185a028c7578adf15b620bc4e8437585661edc3af87b705660dd490380350f7240243ed8a4686eb1eec3dc87b70ebe1d847c582cb257e1eb2159c8250fc20dd415947e18f8e20949ac4375904a1f1476687c70ce602e45b18b27259a2da4648872d0fc2330c1ba8d52905f25ec4a3852701aa2aca307d009105d08de3dd87b91522090411b86170c1e01e407d80d691cf1cd447348d387fa14aa169c76916c62cdc16988090dfd21de53b85151a3d1f6602b803d096e4a5408d87d48f43456482a475186462bfa35ecb6f15fe2d84369885e8d6301d429c458192be16020aac1e302460552345ccc10b9519c64ca8154817b015c01e88e906462e4c75784291e5e439c2d0852f1e1a022c05f80bd118624d45f983c9057a3f3a303c20d01ea1b9c124458181ea0d721f5c03d0366385458d42af804a454a0f4c3c10792060c803404397960dac508404199de319a01ec2af03d229640208043007a181c528403d87d600f451e43eb80ae1bc40f48a59147220b452e882114c220dc52682af008227640138a3d149219b431187cf198626b44da8c9f18ee259c70a87f10c420b2486e403d83d2296451c882114c20abc020803d00861f3c4d98cf517b6135c65084851c1229521e1c3990e86090c18a828f1a821c2c37391e101ea014a157c1e914b21cc451e420b80ae188c3f885f50bee0b24281818321b907a64198a3883271ef437486e71a41051e192814682cf015c62b8f93023230dc5d287ff03660dc482f4153895205b406b40a993162b8a053c2ad054a05c40b384ed00f102965de8119172d028e6168b9313a2273c46d82af151d01fe31d8f0280fb045c1bd837d0f6606f46aa402b80ae00ac01e8bae80af015c3388a9480af015c3d08a8880af1d4453c86b1014602a43e989b319ea015c256873109b1015e53c88770cce1ac43e989b319ea26d464c807d151a02a405289670d7e187454080570f9a029c534873120fa121403f8a7d0c3e2a1401385730c2a173c5be91d5019901fe54086b10146029462484130baa169c8948a6480fb2a0453c80570d62028c05280a90e6e0fac26c8a7d095a312420985d50d16173a02dcb5f0b4d015e02b8a7100b629e203dc00518a1016e1e18a810f922a7421487310d621f444d989ab19ea30dc5cd8b931dca1c742c0405780ae26d43ec405982d601e202bc91b00ae2a743e48a790e62280202bc9670f9a02940548a750f422a2435e81e90cce19b430e8a85004e1ee4309861502ea1edc0538a6900ae2a340c98709048237c202bc07f00fa01ec02d805700b220b40a9820b15311d463a888778d6240aa1e1c6b10e6212dc1e147518cd219cc3a847d98d621f4a3d2c7370fa91b8e3a986e28d6329d4358838714d91ac63d08a890f4a1fdc3a88a79102e2a6439886230d621f3a3d2c7a5071a29923d2ca9d0f422a243d28a71085229e439887d9105a2a623ecc0a501521f3c4d989ab136a33d461b896720fa32e435f8485150218cc0b08a7c8f4b029c5348a7900fe) (ReplayFast.packedGroup 6 0xf825efc9cf1266274449d862b0b1206042fb4bd7966e1a6c5e344d589aa197c9104bd389f21d8a5e1c03300d92ebe37384770e112eb61978da6974f127c7bc4ba3906601225cbc8bd0fb52e3e07180eb14e114c62988e02971b0db465e4b8b990223e25c0c73300a21f522dec39b0b7921a64348b1e96df2dbc5948abb15aa09647584b73897e392258dc6591c76192c1518d1e953f1ef42d14a9d84ca083c3c8876095330b3446441c7837e071c0ac48b384520c6c1c1834319521dd44594a97931e1fc23c9d1090f26388a54aca3904750eae01983ab18752a468ab87fc951f273467b4a8d8cbe1f1251fca3f0aed2a26306833492ef0cb486f40378f6625dc62b8036950b0e245e24a818bee24cc4a247938f261e52535c6390d71293e019832d055a11b251bc5e107461e6a210c42109c526ee58e8669163d265e0818e3b0fe6212a4a8c0fd0b4d05460a880fc927315ac798484b873e47623f3c0930b451e6e0818ba31ba203f23a2c7bd1c5203f22cec49f0669111e3e087528843247c3ed43b382060e7c1218a7286571b943af42cb848638c2112ca4f0e1d085e4af8bf683832d142e88b5a82e71b9c37480f482d308941fa900c812b08d402e4083a22e0382014cd3d0129009e014856d004e192c6638082829315b468d832b232d009e01380290ada13dc3758ba70105009e2ce933b005200946928175013215b421b8d2b02d2329c3dd82170656009c0f181c102e6173c41985ea82872d9c1c38ae6804f10dc695859d02ea085c682864917ce027c4a882cb02d2192c04d856d0c36387c1ff8029004a0264653831903a611740868381028605cc3f380530766009c14482510172212c5b641438292050c2d2421782d210dc6958029004a05d42b681c5042e020c53584eb0b4e167c210919d17ce01cc1659151029e117210bc169086e05d469291750c922f9c165809b002a1e6c41980271b9d05a621b802902ea15b427b80831bca45d41528be680732dbc8ff8b64805305d401c8d050c96349419a8951214a10dc00a883902ea00e4682864b12a2005419a90a5086e00a41528aa307d23494211861d1d9a111c58a87f1137a30dc02487fe807300a419a856d03a2073c51b8169010500a619a8175013615b401c81d107ce303410b874500521f0a3a2c56d066a026c01c81d102ea0f9c60682170f86005434b87ca8b3b05d42b687450b3a265c19a8a81214a0f9c3db917512a2020c0e78169181a082449c416982ea0f8485284ef042605a403c4997893e1b9c3a289ba8843009404c856d22ea0ac404185a721a213ac8ca81a1233a10823a2c175013215b4014806d0e8a45d44a8808303a2265c2d38a8109d613dc03c82b103424342540c06d17ba30324cbc56d093e2f748f84745805205d42b68745093e0cd45ee914721491d162b6802900da05d44cb90a50f7e0cb438487451a69265e2b681d10e82265a2cec1d10ada1674540817503a225440e6856d01a6127c19a884f01ad16760ba81d11a0a15b42ce8a81804e265e04d87091c121b9c01c48fd895205dc30c47c784721ffa3e2c7710ede08ea365cb59168648b43348015169d16de7748cd715a10df64ca85c8824b08f484c41078f6226ac5cd838b00a223f47488784814b26ac62b89b317b600de4cb85b6806720944198b15106620c45868125025a0df441887c5104a20cc01487c71dce3b344fb8b0b1152157c0198b07014a041c4a38f1f160900ce0148833161627dc092812d06fa20c43e287c71dce3b342be803715b200cc5824037824a1784412883100521eec3dc8036824b20c43e288330f8e209458a837d00523b9c76687cd0d962c2c0928b0d03fb188c0fe8ad88d9720cc553412586720df441887c5106600a4766811716162c34506894713a204921bec83306f900de8578103006e4d12187c385063627444e789d511b631dc4b390db12b61fc448c842f1d2209744ee41fd8636157c7968dbd1502313c4a286d318ee24cc10540338c4600cc4a2894718ee25944e887f112b60c3a019c31b0c462a042af8fc90066283417981fd139e275463b89671d2a256c3108f9883fb046418d8cb903660fac1b58785119e21ec3f081fd21420d1c1fb80ee87d725941f540a5814a157c62d831b0dde2a04365805f0dbe1b4c11c87e11c7e06cc3c24a818abe2f5c49a892d086225144b189cf1b7a0faa53ec4ed0ebd20be417889694f309bc1388a75858227f2083c953138627442fb85f51d5e041a538c7dd047529b63b9823a94c31cd45304a6997f60b1c5204a658cbe08ea530c4b704b2045c1c48d23215625343d8910086fb1f1c58441679cf61a720a3c11707120df201ec03d028d015e01e81668013015c0044081807a015c0404a1780ae285a52ec05721b9296602b8f0889b700f402b84da94ab00f402b8d1494a3015c67f4017807a015c00b44b5807a12d2459c03d1165293602b803d18491b2e01e86ca823700f402b811a8d3300f402b8698856f015c15b430f807a0c3a354c03d00ae1aa2028c03d00ae0142273c03d00ae139a524c03d00ae42e2083c057020d007e02b801e840f015c1034a4180ae4e3213dc05704f5093e02b824e947b015c7514a39807a34ca514c0571ec5006601e8018944b015c01e8d029403015c87b46cd80ae00f4366425380ae00f412949fd807a))) (q (q (ReplayFast.packedGroup 6 0x26b425a87d0854f115418b8b4f0dda001457082a70fa226ac5cd8c11008e2b22443c77514990a9e18b8b4f0e520a9a003c0071e0d072e72d82130396065c0104817902e2c2a42fd11709421c3c11e835912a1211625b88438cbe28844f147e7997603da3ccc3171bb22d3a3cac563126914e68b085388e8f00147a941d185fa074429f801a8e833cbc86d810f01a91c7618d90e6814f115418b87d1169d016615582a5014e006c2748dcb00b1141e18b8c75169d121e22a8486886b10d428340a5814a1f5238ccb3b155e202c74547038ee60a2a0eec3bb03b91c061e18ac88b930c5c5a784550fa6327c3f68a0716921a6c15a44e18fa626d464c813f09c1163607e8bb10755115622a8583906e2c2a22ac317169e11541c58ac888ab0c5c2c68381169e1fb42e48b2d0d36160c5a58243071a2c2c55781af0e0226b46218c770fe20fa422a91fc8e03090c18b8b4f20161f3a2c1c317169e160c39b8b1c8b070c5c2e48b2d169e1f3c4d68c77188622c43f6869b0b1a0e043f883e91c5a161c2c780d91776160a2e4c317169216345a78b1d071a2c2c55783b327de040c5a58af704ee26b44d58c77186e02e438087f107d24b2442587bf12aa05842e44701a7de2bdc18b8b49169e18746f385c99676339c4108b528b3b1b4c1358a4c8b1b0c5c5a7838715c114a6089865e89ff063450044a78dbe1f8212bc9ad19520c6c1988317169e2d4c4d58c3717360c6c8738c75135a31dc6fa8c430afa281c253825b09fe1f6c12b8fa9108913fe5858b53135630dc5da88371691129e5038317169e2d4c4d58c3717360c6c8738c75135a31dc6fa89b317b6310c60f84a703ae12d63988b1c894f15f432f87db0a4608ec12b88850df63ea42868dfb0239121e18b87d3169d11fe5a5801516c90cce3e989ab191e1bec53240c5866603121d5c0fd0fcd0be601384a7066a05dc1f390b30556006a12fc64b05f20cd412f4383993e04f41f54215a3ea2a32067c06b0f9220443b083d70ad61d843af8c59042a29bc24f80cf0b9d0c464af8a42860716745c142f98c96129a15ac9651386274470a86b70fe2210c284898e84af095c316862913fe0a2a12bca07165a18ec14541fd872a3e1a0d7c17323c1058e3cc821c82b7022c464413d936a259c4d58c37183104ee0b4825902c5031e38185a3018e1692078cd99269d031e28d866103322f42038c71d1da900ae40c88311d9a2c140da8b070056174c58484b7174617845538527154e27dc19c894d128e23844e88cd10ff6281418d85a11d0a1bbc38c80d50ac63872015c81900562b0458289f710622c343f68ecd018e0c5c454866d01e21d2c0388b090abe3c7c62382b5128a25244a381af18ee24cc5ed896512b61fc41058257123101c60158b0515821cd40da8b070ad601c2078c831161a19b418140c780562c145608735036a2c1c2b6807190623b340058c2d158206d458380c701e22c3c45983f500e103c6019874101e1031e560825907063b344188033162233747078667174626042e488e102b501c61c186d3096900ae58281b5160e27dc4188b0d067200cc3a3881907563b345538a05063607f418b856d00e2187431b86390f26168c5d18b0901b212dc0048527022e3a146b488cb110e251c12e8431027a04ec4e883f519a200aa038c1b5160e1d1c40c883103fa0c5c2b6833900e2031c38089850b3d01c618d8b0d160a06d4583874707562a9c7668339140a27dc58780710da61cb45d18b09120e12dc00487891ad226f44b084310eea24643f840c7836a2c1c2b6831b10622c34582874707562a9c7668339140a27dc019849f018e2e8c584847f096e00247428bdd1ad226f44b0825d162210c43f887711231031e24f856d0e8e0eac0298ecd0066031c3c98795066a2f744c29175144636ac382831102920be414441fd836a2c1c41880330e8e206476683ab154e2c144fb8b0d06721f34311866d03fa11fc1878b09269e01c42b58cc90e250ef61568e5b135e347a17dc1b5160d0986155920c836b20c40da420d84c2098c17d92c683ef00c4016858c836b206400c416393fa09c200cc57d003200d418b4019836a27544b389d11276273c2ac801909fe18cc2c387410c663b3463b866d0ab224cc2fa85030fe20b242fb81830de200c4242823b0416389c384889104960834373892d01660ef40b18b9f14a906d627f8ecd0cda156400c8633036a161c2428ef710664d3a05bc0b70302058a0dacecd0cda15643198937127623fc4e187f1059217dc0c185f50a0613743ff87fb036606d43bd874d0a520cac0fb40199aee0c5c27f8ecd0cda1564319801913a2273c49d8c77126602e43f885f50bee140c3a58183059230cc5e389fb059a1b4c47a892d10be0c6c1fc401989fe3b3433685590c661ffc3fd8eaf08461dec6168019126e24ec47f89c30bea17dc24380b880333b3427f866d1d5e30b43fd877b0ffe108c2ac8633189a00644a989c30bea17dc243c7f109ba05741f48da8803313fc3198ecd0cda1fec626874b1cb206cc2ac8019164237745da85870fb6121c48f894b09c617d44988777138e0b243f840199cb219b40d98559178e27ec3698bb5003131366808bc724ad30ce5078a5c803300643c24c2581d22952606c42f0fb530263368cb51d5d30160cd81f2980320944ab4bff82e2) (ReplayFast.packedGroup 6 0x292a300c0fd0a6604a42f086c511fd14ce2e989b88a3b00cc07d938300f2097c299853b0a3a45642cc859397fa1a8228ec0330a3a166c5fe854d906a1a8212fcca30a9a48620e1c033065a298c0e183fd248610ec0658c6c83870744038882512ae00cc211825f0f7a155407e856b149e10ec88b8c610ef6472403781c308823b343fe89d1139e25ec499887714ee217c26e85110b262e8c2fa862310d1164e2ee86ce84bf00cc1968a6310aa3acc6ef8c6d01ae073412f806f0ec60a941e68fe080df28c4037425f8eba1e7c88b85150a26169a0e8c0330ada215412f856d086a1f9427a864922ea186c8ce82a503a20f943df8ea884bf00cc2b68855004e00542118283089201bc12f8d050c3213dc47f8831004e1e4c2c9425f802a3b34019856d10aa097c4ab861d0c8245d46d888d707d21fc477189bd0c0230dc3ff8ba30ba629bc2e24907904a338a47fc0fd0bc23212062c6ed018923d62a0801a91df270c4a38bcb1611232e48480788aa315449d048b38b3e31a42d348a5985a2bfa3f3c7e712852246963876110be1d7c02c8c96907f0a2c8a047999d960aca3cac8f906421e52056ce970e8602b238cc1af18bd1be664d8323017a003441f45c996be1c144f2405b8f7a267c250805a8b071ebc37c9282890f0a640f4445582064b22197c32f01f9004e00988a486f31fd41f48fe6862f1fd4153ccd9054a38ea12bc3210fc101c60388b0a82771c8439286dd0979029e3a18ce880e31e640388ae1014e2bdc00289ad090d029e18b8583169e01c45708b49140e20845a98487135a26cc4d58c7717b630dc74a8bb5014e2d2c3ba8e591499029e2c18b4910422d4c12b8679062e029c5968487135630dc58e8bb500e22b844d68c771d2a26d44b389b317b631fc22a8b4f140e43bc3ed83790ffa108c09d8ac90e860a9c5a685078ede1dc414542a7854e1b94704849f09420cd429c816b0cc504ee3ed873104b205a409d87250516133c0268637088b211c35f437980e22b8418d8317169e160c3bd87f90efa4a3c5a68ac90dca0c543a183318ebe3e2c3d642578b06208424389ab186e2c745a98b49176a01c457089ad18ee3a544da8967173632a422a8a0703663d1c283831b0fb60cc414540a790420c5c5a784550fa601c412b8ae080e320841bc83fd076e11144168b51062e2d3c22a87d313562e6c61b89b317b6029c5a683390b062d245038b531cb22ed4877865f0fb61e142e482a727de2abc038877b0f1e20047318435172a393c0b88c6308be2b24407803d04b23572038c0a7169a0a9c1bc807111220ff43db875f0ec213cc02c8093172a11442c245c996a20c5c5a784550fa626d44b389ad18ee310c2c18b49165a1a6c3f883f9859223bc493898907f2018c0c681890b921dda1bcc82d16a20c5c5a784550fa626ac61b858316922bdc4108b531cb22ed41bc4071905a2d4418b8b4f08aa1f4c4d58c37014e2d342c18b4910422d4c72c8bb500e20de457b832d07fa1c643c78801086a14ac72d875912b91c664108b53105a2d4418b8b4f08aa1f4c4d58c370b062d2472c8bb506f22bdc03880a7169a224451f882116a620b45a88317169e11543e989ab186e160c5a48e59176a0de457b889107fa01c44d68c77014e2d3445986e50dd61bb444f8763054a09240498b2d0d361c643f8424987fa0cb41b0835d0732092244fc6ed0dd61d7429b8535113e1e7a459ceb315ed22461fe80a7169a10d472d8977172a0aac02c8a8702e2205e375875e86f320b45a88317169e11543e989ab173630dc4d98bdb135a31dc2c18b49140e4134023888706f11c6618b8b4f0b062d2422a82c9065a1f4c4da8967135630dc4d98bdb135a310c50388b716961dcc7328a4d0cbe06340c489270b93163c24881ee80e32d4c4168b51062e2d3c22a87d31356315c5cd8c370672160c5a48b3b1dce3a6c67385c915ee4fbc55780710e31202e02c875e8f3320b45a844b58ee208ea053c82116a611144168b51096a029c4d98bdb0786383c564470193922e4a25ac74b0171111618b8b4f0e561ccc1bcc70116950cbe5858821062e2d3c2c18ef116a211543e989ab18ae30dc64f82a7082615545a68b49140e2d4c7f28e9b19e238544e487c4854f0a9c40b8317169e2d4422a87d316a20a9c25a86ed0f322d2c197844515ed0cbe4d58b9b135a115418b8b4f054e12d421186ed1b5a0c8c570928f06f20cbc11e8ac900d63fc4405479993562e6c4d68455062e2d3c15384b508461bb4369879915ee36b4570832f00d62cec1918a3306f22b2440582351fe11e6615384b50dda111615692a50f2e1d82153c4b508462d4c1538ef116a2121c4d58c371ace1ff2153c4b508462d4c57b82a716961e645a8882d08891e6618b8b4f0e56160c5a48a0708aa1e643e886790cee26b44d989ab18ee2f6c61b904d110d12d62c18b49062e2d3c50384b516961cac7788b5108aa1f444d689b3135631dc5ed8c3711222d4c5da88b315c2232c57b87751c86413452648cb855a25dc58548b3862e2d3c39584550fa226ac61b858316922ed44d98bdb135a31dc5038775000a3a5457b8a4d0cf2366225ac4b51123208458544b58dda009418b8b4f054e2bdc1568e5b04260fa40cb853910ee01dc250885f198a3824570821b0e524032153cb531fae0c5c5a78455054e)) (q (ReplayFast.packedGroup 6 0x1bac1ee876508ee009c8629034804f03440198a6307ba1bac3b2847709da137442a8027065a057441888b300e2047c040877b0c3a19844098ecd1dce17e4093d10d0ff50346019806f0102058c531885501a2049c0d185a50b4e066c2ee819e8347126c0e18078833f00cc013811f14c602042cb866109da067a094c5a30b4a126c330412780662154037808102c6009c03880d114c60cb418c86eb08be047c8a885e11062068c5d18129038a0a943ad807909fa126c544859f177218743c684ad0ef600cc0938ecd0abe255c3e687fb13a2273c6588947125a24cc1648b0f0b7617dc36c8c4f0232060c53841c58dd60f8c3b28bf908ee167a013c0271751068e65d819b8fe6397c71d4129823e00cc0408b09024f1e745f840d1806601bc04081630dd6215408f8127034604040cd82f901a220c4094419f951214f42624127806601bc0408163024e11dc3ad90c50b4d049e019806f0102058c531832d0dd6047c3b283d1024e067c4098a310f2e255c262860d0b2e069c0ef8438833f00cc08f806f0102058c37581270bc203442ee88550eca009c0388a6307a20bdc3bd8ecd0d423b9c0cf87f5034e255c0ea880103be1fec0f989d4833f165c0cf8a8903a614f441e412780662154037808102c61bac3b2802700e6047c2d19159033e049c094c78d0d42074c400412780e2047c040810d024e1e343bd80330252055e3ce87ea82533b341d48a5f1611047e040806f006615ac42a811f025205ac0b141298ad6174c523807300ea00cc375849f08ee11d447682f70b9617140ab8101236e15d4091853f0d4d047e019856b10aa0204037812900f214cc170811f02c70cd46c38ce0823f00cc2b58855025201e429985d301021dec53186eb093613b41968a8916e62ee417b9151095a006c0918ca30cce058c0e28ecd0ff6047c4e8805512fe25ec0ac83a9197e2c3a170c0c914c61bac276925a825300cc2b588550ba601bc15281290b3e388c1ec81c38f7e0cd423b931a825300cc037856b0ba604a420582a500ee070c85287bf066a4c6c5d4847b0cc2074636185c4838700cc037856b0ba604a420582a500ee21541e983cb038504a615283df07c61efc19a931b175211ec3454081a58e03f40e882a501021efc19a81290ba6097e3af8b8509da291c03c412983a202041e8832d00de04a418b844e83e7259c38d8b0c8253074404083dd066a0cb43df803300de4b1c01382ab054a03f440e81290d4207cc2f080d104be45440cd81d31c96006a12fc03301021efc03792c701fa07441528027066a04a40f985e101a2207435083dd0556097c2d3875f09da13cc03c8cad1079097e0408b85066907ce4148b85039f167c52585150ebd04a62ee9159170a167a040c03300de4b1c0e88027055603f4531846d116e1d7424583e104be23fc04083ab0b3e168c893851727061e4c26181cf135e207422c854d0251073e019806f258e11b412f8a6311fe07440408793098603f42d1938301f622dc2cf91270a2e122c3ae80270556209c40988290d4207cc094c54103a620f2040c825006601bc9638a63091603f404080d718da20cc1d340818bba174c5d1803300de4b1c0e8802700e211b4531825f11fe1b4405980fd116e043409481cf035220444198ecd1612157c2da853b05c225244a6832506de0d942178bdb111e00045878b050e5a020212fc06f09160f841f48033258e03f453181d1004e01c4152861d034a38ec8ac807912ae097c28c80d70a66043430b88111d9a20cc47787f08a77157c3da85b48a330744155825f107a00cc03792c7004e0a9471d848b07c2069403c851b22b203f45318c6d270603dc2cc83a7103a11640e987130d41097e019806f258e074401382a51c76122c1f081a500f24564236875d01fa298c04d851918da4e0c2cc83a7103a097c29d85928a3303f430080d68917074401992c708da1d7407e8a63004e0aac152816b019205c403c801b0a661ac48ac851909151ac601992c708da03f453180c903a20a940b580790a660aac0b8801b0eba009c54f85a70bba145c245c4c30a822064350402785560a9401391a522ea006c29b90b311fa0f746a741d180de4b1c01981d107961efc76183348797298c0bb83e683a301bc963803303a20f2c1ecca6301920f9a1e5c3cb03a201bc96380fd0f7e0cb419a876708ee167c2f09151206220321e5c1d100de0f649638cd90ec2445c8ca919d0f7e1bac06483a683a30f2c0e883d98a2a1d8a0e8c06f079643140e843cba58e03f401985a7199234fa0e8c76100de01e496380fd0f7e1b948c786b1038720c4330406f8066070c1ec83db0392298c0e880fd02ee032445b883300de1ac41e588130cb20a0c5e943cb83860f6c0e880fd00660f6453180c9116e0724419806f0d6205ac0bb83cb0506206c24586608d6334fc2d343cb9066070c1ed803307b2298c0e880fd02ee03240e4806f0ec613e46dc85150b4d074601981c307b2298c1ed88550dda15b43588c82838700cc0e881c307962154156843b1a3e1cec21a8825135d1b1615688768a3b31742fa43cb904a0f2c0e1844f92ae10e60158ad8879710e422783ca887310d40198a630dd613cc1eb8764879710e40e88829086e10d407e8033066a2f7467083e5054a1d743ac851d01ae180436283cb02511b162f08835094a) (ReplayFast.packedGroup 6 0x16ac58688a9162a27dc3a585650ace0c8c3958ddb1a7a0fcc1f889b313562f6c5cd877304760a2c43f89930fba096c7318cbd0a5a1e2c3aa80851d220dfc1c6811c819b2e7458440cb80322c4a052c4b70149031e00c918d1625016640f819f1042031c096881517660aac3c692c70346033c372875f09ba0054038805908820f341eb8b77003613cc4028ce10aaa03f434d87d3135a310c49985f517d23bec605869880b300640cf8821018e2ecc3c692c70dca1d7c02c80cf01963824387874300aa33ac64b8353222e101c1ac8515218622442f240cb833e2084063881517661e3496386e50ebe01640d180cf002a01c461c8db90a260cd429c8537237e25c41f080f30f720fa406b8b750fa604344d689ab18ee315c06587f1019a2d6a065c8150346033c00a80711172157c77981ed1375031e40a81a3019e1b943c6875f09ba005403887f7018e1eac34d8e35135a24cc02485f4818f006406587bb0f722ecc3c6819f258e1b943af8059102a033c00a85eb100a073c1f080c70a26445a065c0190f1a067c96386e52116033c06580fd0bd6097c5ee40cb8f1a1b943af819f102a2ecc96380590556005432e81b5102211041e683d7003607c445b84f309d2032c0d38538836b205400a869b0fee033c3d581a30dca1e343af84dd00e2199c29b85f51b72254c6f58e08833f1b943c6875f17663e2c13c88210e521e34372875f019e068c26e88150092005403887cf135a26ac4998c570a3a005403888b90abe4d7c3118d0d163d033e0d186e50f1a1d7c26e8bb3002a1f244108815019e3e2c0cf809d01320bd41788db9055220443d686670e5206d42ea81ce836b0054038869b0f9e26b44998bc90be9067e3c68bb30dca1d7c0cf87c9002a087440881b51b72110a0dac7c90f1a20445d986e50ebe4a140cfc7c917aa4b1c155801b0aee08740cf40cf8f1a1b943e4881510421d7c5d98015036a20446be80cf08824b1c1ed83cd07ae006c0f8857700d613cc29a84e90b9e197429c915d034d033e3e4878d036a20446be86e50ebe2ecc533870f019e4bda0dac78d0dca205441081a30ebe0054038874b0cce087417884dd1f161eb439487cf135a26d44998967162a1bc40d28ddb0bf22c3416481830d6e27dc582854714b906963118b0c834700649e7419f89e614d40cdc9950b9d05fe00c925e82c70cd45ff415780321f3c5b6412b90161d82094c0f301ad049e3c5860f133503365068b44807f00645b68b45247616cc6b28d3c8067058428d84551fe2381c88b916c803320cc00c402b896e157c70e4019904a255c21c882512ae0bec00c83a3106200cc25d8c3b0bc2040c5bc805504fe15c40b1803f06c603f44af869f02510066600802b00a638ac00c80b881030054038402b903200ac066401980320202066c8311746033200cc12b1032055c00c81270055006658488191d9a20c45d1812b003227444a38b7e8033006475a4171928e0ad2066cecd003222845db80cc82af3b3400c883107020e8401588a11746033626380cc82930d446d0412b9062006401983a30256020425d8c3b0bc2040c51b881300aa09fc2b8836301fa296c693412b80323b340a4812b185601c43368eb513a2251c412815682c7040c2b8899701fa4d120abc1491d9a30ac038866d00660e8c4ab89f9036a176c2f08550825720944ab81b502562c1a0a4c8311619049e01985d313f100ae4128957036a00ac583411f8cee25f2015c831103200aa066c019185a0c8c5e28f2f1f222c22015c019185a00ac0668bb6805700646168ecd0056033609581aa80571e4c30e8aa7003230b42148323161a2c14560873504b22a1402689dd11ba237c3c4878718fe259c1378271182629d2013c04d208d00666008019106600aa00cc831106600644128957174606d4013803316122b6458380cd002a3b345bc8b05269e2a9c4e889470a4d03365868027162227dc00c8b09104a255c5d183b700e222a42af8b051e3e31044a28c77126617dc3b7817f152d026e1048694807f1d4c01f4035972e0a5a00cc027120e033408f80190136217200cc0cd006a009c41888251032255c76680190b222ccc5628b190a9e1cd4661411f819a0202069c9951bed033606686e7174d03362b5803300da033419a85d30ad6009c08f93830b46034c03981a51489034e2b5811f270614cc03c80d30ba62094418892e81a7047c4ca856b2706014c2e985a30b4a14cc0668335004e00cc0698b991b5605242368dbf0fd21144177870505120eb208fc5d30ad600cc38640cd8ba615ac08f80c9019a311208fc56b178503465848dbd154d026e0da8c0081030bec6004027906620944ab81b5004e2c1a037cb070c3e2c32013c06f01021dec08f80270aaa15b419780fd04260574068809b1052204c7668fe514ee33ec26e903f139d026e068806f004e03f4109856d02ba0cbc2aa811f0102026c1de881d14ee3b345d1877b09ba049c2fe409b80de009c07e82ad12ee034408f8ba30ada0cbc109815d0aaa29dc26e85fd12a6251c04d85e115522c2204dc06f004e03f4109856d14ee396c0cb8021013636e43628081006616a41aa815681a301bc01380fd042615b472d8197004206fc36281cb0bba209c3678835077a445c2888a76804f0204019885501a2009c0b88800804f0344037803314c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73c0b89099048a0e6c1fe831906ba394c30381250b02322c24e870905de060c0f887b30f620ba417082790c6620846b88bd908c1060e1aa817127de0c6c0f64171863205fc0e78355063607b41fe81710306187415085ed02fe073c1aa831b03da05c40c1899f05420c64993857302fe073c1aa831b03da05c40c182a10c3a0ff403b851b0b1617ac6ca42a18a9a14fc03c82451b020a8422981d994f6024a0c1c17102fe073c1aa831b03da394c17783fd064e0c940ef831905d20b846278ccd04f21dc40c1808105a635c416e81d90c721f143ee845f09ce0f8403885510a6e10d2273c16f02ee1ba411e8cc50542360216ec0811ae20b4c1c482e90cce19e433b85510ada0964273872908c209bc4c08bdb009a214c4e9827119f20b744fe44e782de2ebc2d786e902ed0766170876f06360c8c1748c4f0032361465889d5131e259c0ec8a6a830720841708355063607b4666827905d2188c3b78323189e35c433684e7003232c40c1898e88c31ca4707417183e20ba418d81ed06aa15c466682790c6605fc0e78e5305de0ff418c817108c217e41b085ed813617ae0ae84e785d220846b880190bd511860f882e9063607b466682790c660b843b7877102fe0c9c192832303be073c62780811ae2006412c85ed08c2199c33c867719f2154421784e682e307c417482790c66077c0b881f105d209e4319831b03da0ff40ef87b3063217e46af836104120e8c04d8d6102ba2a022fcc1f105d209e431981ed0f66313c06c81950b1231ac49d8d710bef19b415a41718102131c0b88d708ae305fc0e78355063607b472982ef07fa15c42f7c82d04f115c630e81f102fe0c6c0f68327064a0c8c0ef81cf05d20b8462787ed0ee21dbc2b880811ae2006412c85ed0cf219dc2308cf9084610bc64b84e786a6065422f8bad02ed11863d989d1139e24ec4bd8c770b12161c65087f108c2139a2f6c76f1b0a32c44ea898f12ce3baa0b8c31b05d2313c10483a302e235822f5c7b30cda260c3fd409b8f3e038404d45e58132026c22745e1804614ca2eec2e90cda3d9a2edc52b09de006a14ac29504b621ba2e9c63512e9172e2b6925500e116ee7be8e1f27ae15422dbc91b056505fe378817f0b6b20b406540dd81ba110a23cc479157116664108ad88b2f1b6c3bf8c268b2718a42ac8a3a8327064c38445918dd6120a2bbcf11003515d602c80b8887f1cdc21f425f8dd6097a101c72f04050ade3a582b680070c7c00140c18f66030201bc7b1006d0676339819c823712dc08d412ba58e04aa2b9c5ef0cc100862f78020804717bc01145718bde197227cc5ef09f115be2f786a080e31864038456d8c2601c22a8c61500e105de0bb807082db05b4038454d8c9201c229fc64d00e114f632880708a77182403845398c0601c20b7c16f00e105d60ba80708a6b192c03844eb89d601c2299c64f00e114ae34b80708a431a34038451d8d1201c228cc68700e11416323807089ef190c03844f58c8201c2278c4f500e113be349807089d313dc03844e389de01c2254c4a900e1131e2b9807085a715b4038425f8ade097a101c01104050ade37882d28007000c15b44c5870e1c7225dc38b170112e63f68d0e892f1dcc512448b8ab22f7a23dc5ef17ad11e65fa827888af115c0f643cb8796272a094c5770251112e3a1844a88ef141424b41fd8e7a07f2236c39519e511660168b8e88ab1cf4611444f8a562a8a125c66d0495110e0188a48805f00bc520443980ee36fa20dc6e509e1101e19688d287bb0e6429042df85be0ba21edc69104110f66515826e87af4ccc0e743d3911207c21e8cc7311490f3639c827887973b246b843bd911a313a1dac9c1189d0ec677482ee835b06b442343af8c3601c2094c9950251006600c9258828700640a143ad80324b121d4c0190b6d00e600c80388747006436543a1803211e21b7c01927010d9600c8b6e86ab00643a843538032285a1a8c0190d790cbe00c841a8243006409042fb803230d217cc019181d0bd600c8d8c85e300641da42ef80322b42174c01916b10b8600c8b66855300641d8428980320eba13fc019107109e600c8b6c84df0064592421d803217aa104c019168507ce00c85ec83e3006459a41ed80322ba20efc019156d075600c87ca839f00645b041cb80321d22060c5f50bf606dc06041c595d6188c57141c389c617ea067c4b9019e38f20cfc0fd01260eac98585a4810b096c7318e370a5a1e2a00acc77002a01c46988c2915f223045714059803220549e78059002a1d2c0cf8821161e2c54454808500321cac36989f7002a01c43fb8de1063631f43e883f707ea1dcc4d689b3135608ec159893517b62e6c4c9891b04b6398c65e852d1d221e2a079c737203d02160cf8821103e016458780850f1a03ca019c0331bcd03ce00a8071076e2c5445480f30f921cac56c832d13ee1dcc3ba92c70aee376c69e83e9140226b44d989b5031a06240e188b118862f6c4b386670cd619bc2f886bf10222c1c2a189b114c6290c0598c6d113e2c141b08541043612b464a80d51979070e69e8c9f1c2903ce39589f70092376c69e8c9f1c2a03ca0dac72b1505067e40f88ae810b208404240f38ee6263a042c059103e0212067c2e90f150216587872b0da62bbc00a80710fee0c8c9c48b0f0da61cac5778323019a) (ReplayFast.packedGroup 6 0x7141c283ad106e2b8c09682670e9616d41eb87430dca20b457587cf135a26cc4d589b50762310c63b8cf5186e259c5da8e5921de197c42b804f0bc20f4c8eb8e0916fa0f6407b84850942135c22584b70a7e24e41ed45e18c1e264432f863305920fe43bb904d108e452a2dac74b070e166457681c5075a20dc57189ef0b6a0f4c3e7882d135a26cc4d589b515d6310c3b98bdb186e259c3198e65176a39643ba865f04760fcc1fc45b5870e166457681c5070a0eb441b8ae3025a20b43e78aeb136626ac64f83b10ee62f6c61b8e65176a396432f85b50ef645242eec3690ff916d61698ae313de04b43f7877507d608ec33380a902fa0fcc2ea8ad706fb4b1c27d87b70dd60df227dc75f2116138c03c41c589f60f5c0e2838713de166457683ad07b21e1c4168aeb0b0220dc571458184ee26b44d989ab18ee2f6c61b87f11cb21dd431c8a4c89f70ea43a183850b02475c1d48b7d01ee03f429c81c50ef60e1c2cc8aed075a0e0418a87ad106e20b42a18ae315d61f3c4d689ab136a31dc61b89670fe218742d3893909422b7c0548e4d09f5071629c81c488070b4c8eb8b7d08dd07162a287cf135630dc2c083870b322bb41d68ae317262b5c0e28aeb08061fd44948534838b0e1c3e789ab186e16645768ae317262b5c4da8967135a31dc2c089ef070a04b43f687f10ffa350c3fd8e590a1e18740e28639085e104c33386770cbe21243e287750aa2050c1eb817510021b940954581870e1604575882d075916061e983870a8a2b8c31987f107b2270c64f82be8ae31fec40186b68a8b20dc1d645398e620f6229bc42f08622122298c8470d7514465be84a889f732e4673842315ae467422e44e780f205bc2a844cd88c212a4264c4f10a3a15b2255c5bf02021e821d8c9ab186e19b43118382869f138c2b641c78246078c1a781c70a56074a1c8c33907220ec21c2c4ab03da0e140ef44b3886a0f82237c1770aa1118627b850500f10c9e029828c861701341c4827085fb10bc32f42d7906e032a006c0cb106e0032015c3a304de00ac104400d801a068c6b8429d8bea28b435c429582c2127c4af856b0baa0584890851b0ae64c9c0cc823d025109a61ae836104860bc2084c2e9189e08241d187c6801b003406540758e862df201ac4c70db61d0c5be80350cce176c6c2830b139e21ac03a81090a7a14cc3f9807904820a7416b41098fea01c48ca84dd175e14443ab83350f5a0a4417e83e680eb14e44f88176806b1d0c5be803502de05dc3738baf0e12112c28d856c806b1d0c2a883af0a7a14cc5d784fb144e14c403c400d905a05fc0e78075001a00d408482e103e209a472981ed04ce006417482790db6313c14a89cf19f22ed472c842f0c1e197c3ed89250f8a37d41fb80eb138627144678f97125a261c1a4886503f2347214ac6330ede1dc46278c4318ee26846fa87c504f60a2c431894f052a33e45da8e5918190a5612d8c4f13a227544bd89671cc6328439f84cd0992163c35b86bf01d219e452c426982fe073c0068035003207c417488a501962e4c4e78c77105a09e431983c305f107d63078353124a3522084c2e10bba07c201ac0cb03ea229417782e10db6006400681f100ea0ba412c8269084610c42178035185e330c69b85590aba156c2ab867712f226043ed878506a632a443588e1123e220c68e829103f225dc0f683a9183e042408e4035806a0bba134c2ef05c233e44e8897b006a383a0fac2ef05c21b6c00c800d03e201d41748c4f08520964065882d04f218cc785914f17263d044ee83f313ae09a43e2829510c500360bf81cf05c2032c2da800d114a006413c81f507861d1c0f641f585de3d0401ac73504dd00362da8279019605fc0e7807505d20b8400c81f5001a08241d18a3513a2236c01a93ef1ca6077c1778259191100d651a89cf18ee27444bd8c4f03da3a5479687c504f628e44a780351cc61cfc25b82a184b6328201aca3513a225ec36d88e704dd003613c876f0ee216ac00682ef054209ba006c6db076e15f462783c30e8607b48eb8335001a2df4059817705ba27444e7803512590b7616987fb19f2199c211855107c215348ce40358db61dbc3b88c7710d63a543e28375117615a4237846b0a8900360f6876f0ee215f4627897918ee268474a80350f8a003400888a6854316ac36d82790e6a1f7c5ed89030afa313c01a800d00220b7201acbdb13a61fec33c8bb519f225e443586db076e0a8401a846f0ead0a8616986db076e313c4bc8bdb18ee21ac4e987fb19f22ed43338679006a1d5c68e84dd124a15b403382a11d2a07b201ac2e300690b7636d8569002624044918255208a330c4bc86790cee21ac14987da83eb1b6c13c82e913ea27444e7897b1342178c2aa855f0ace08240fa82ef1aae09ba0fac9f5139e31dc0e78c4f07861d0c0f68e950f8a1f740fa82dd23ae0cd4259826f08c20c9c0ef87090baa03dc25085a30d0a035a259c6230cda313c4ca81df061e09ba230c6230cda313c18742dd878607b4311866d189e01dc0398241089609bc53d8327132a0b72193c26f0c4619b46278df70baa0b7618781de83071d0c1218c110b921c420b8c10300d61724259407581960d540b8831902fe073c18d81ed21320ff41cd81251916160403a8183102a1fd42f285e10135060e18d81ed02fe)) (q (ReplayFast.packedGroup 6 0xa9a068cb170196033429a8e3b05721874415804b01a204b41d68c21082e0a7c3fc82eb0fa626d44b38ad916222c1458681a1077a1e0c09e86210d721f6c0c3828a83430eb46108417053e1fe43e989b512ce2b6458281a1077a2c3409e86210d72062452c40cd9056012c06687f5232a103406582d10ade0eb43e989ab18ae074c5ae8b291e3e2d1a0e9c3ad0fa626ac61b82d1082e0a7c211877b258e0cfc19a81d30b46169c10e90090a2e34fc15583d50986035c2a0857683a74b1c07b81d2867f1bac53e41d3843a3014818915120f2167c0e990090a2e34fc15584c311e90b4627180710087010c0ba8800819b003458b838505a2169c242804b075a1f4c4d688b115b22c4458786d5160a1cdc37f87f507d2068419f80cc81a30eb4068438580960eb43e989ab05a2169c804856d0cce4d42168c7f507d2012c06c83ad03430b443e941978342065c2d3900900e10b9680491270ec907ee28c805b85a640e42b6404b902a012c853865901960f5c6f3805b08120b945878b17160a1cdc3eb89ab186e129406582e50096429c32c83d71bce2c24582805b161e1cdc3eb89ab186e102458b8103070a19ec75a402f83f600ba068cb0d01a21f4a1ebc81507ad10e621c808081a326ac62b80d087af20ac025840901960f5c58b88a11c6a26ac61b8c6716190f5e227804b214e1024450865900b6032c16984e30ada199c1eb8b16894b012475a444f85ca032c02584090a25054616981510b450e1632c8384887310e462b80d1161910e64d58e3487a7308414fd0890ff619b459e428380e23df42a8415185a6172c2dd859e809720543fa8e3b099a267c0a886590cb614d432a80cb05ca012c08183d3221e0154141843902c217548939009094a335414f8da502461eec54d443991421f5c4d58c37082e2c5a141c32d231e0a9421c844f0506008c27c83ea80971fd42668655133e14d406582e5009622843e989ab186e14dc586429f8dd620043af876109e60a7c00d44cd902a13322a2c441004514de6338b168a27228446687d2899b1fd417280cb0caa14d43e989ab186e2c34266934f162d13363368b16882f319c5088b3c844b22846338b7b25f5016e8538409082e128402d82250b4d11762c6807886df298c636836080972c6c3f98e3b065a1b2417a804b06dd10562b591dc87d720043b143d3882a212a172c2e5102a2c5a172c0c7070e381c22382e507020f4c4ed80cb0fee228402483d7961e2c1439b922a87a7102487d43a98bce032a1c3d29501950e1616985a30b4e1b1c289856c86fb19b46f6436d89e215b21b4c2790be62d6a142c05305090bce4af8aad0125092e3df86ed0dd631520e2c4e30ec9050e5d6835d01fa424c4af40df86b61efc3e0870f25ee172a04fc12b1729010e1a992c702ed00ae0a181c501be15141d1802b010235fc104826f013e1dec3fd84b70086274204fc1c5013e0032021c94712f6010c2dc409f8a8a00ac04081c5075a20b413c826f01be0e8c1748d7f0412313c1c2812d07520e0425b809f0e521d0c1eb8773049625944e88e150eea14dc65c424b928e25ec5c685b882870ea412582f30e86050a179c545005602040e2826f0f5e037c1d18d7f04121dec3fd89d1128e34320a1c3ad0752151418a87ad1f161b443af86db0285092e36983d680870db4393402b838a0eb42f780df075a07140f68385025a20846bf802b0a8a0ba431182090cf6157c6278369128e0bcc02189cf13aa31dc499824b12ce3a544ad820b0ee63e621b4c9d1041219ec17486231cb20faa015c1c5075a07b418d80df106e00aa06fc1c503460eb441b80de83c703543c28f451106047206fc1c507020eb41d48385099a20b413c874b1afe09bc18a81ed189e0ba40f1809f0e521d0c1eb86d3023e1dcc03080df06560da472c87db0eea0a2a1b4c353098e07141d6882d04f207b41c289d1139e24ec00288a5258e0cd44ca817701ae036407b83d3024231c21a9c4e9102d0d2665f8e63095a12c43ee80b309d22e142c8432b885e1e2412e8a9081bf3a544de8c3721de3a544de8c371cb2271c4b3831b0da6270c496897b119e25bc31c83f702fa047c2d587db0f0a148c195866706a632541a48bfb01be15a21a9c8bd0e96313c11182bb10ca07c42ea8353114a10a42a44353898e0df2195c6d3189e3abc3ff88a506d24b1c27d8cbd0dd612c471780b318f61f82030c6d3023e09e418d8c4f0c4619b47a5832b00c20fdc6a2832f138626f43c4892d186e159c2b28e5906a61f6c06a822310ce22f414d432b8cda1b4c3b9811f0656270c4e8895b1cb206cc532432b8ee61dd418d86d3125a3d2c16682b30656230c48d87890536088c12d8870865719b43fd832b13a1027e18a809f0f590cae4bd86d30e5a1dcc4968e630b6d0a1e3a1838683c720b417482790ef620043c7874703c6048c452843508ba0fa414381d302ea188c336832e850f0ba413c86670a56188c197409f862a3e2c3d18763041e0a1c195809e8bd71efc375817707c914ee152931b086a14ec5f345dd89e210d22dace630a721b743f045399cc61c8438f825d0d51135e73186a90e4913360e2800c87b713c43f18a7709990f6619a8662870f475c5be80f70ce1071629c83870b322bb40e281431a2e1f3c4d989ab17b630dc2ee927e838b0ea41c3859915da) (ReplayFast.packedGroup 6 0x18449c489ed0ab6078a1ddd2291e5105d626385db02e90ea62ac861f00890e1e30e855082eb0db42a8817500350de6263856d0aa229bc7df42ed86363be2112c7311631078633783bb0d71070e2f184a71269037622c83470de6160a05bc2430e3101be36d83a8807b15646218587091a16246058197126624d4191803d112a248405b81c280172054005403b8ba6037201ac61f0cda15644d689ab136a04f46218933186e259c00e85870bea06cc84384630841002e0658b17006a00ac0f0882b001627dc5838b0d00de2b642ac866d1f521f4c18d8f29135a04f449a82250dbe1b74417403581962c5c17681e11056002c01a8b07161a01bc5778559070e102419689ad007626aa01ac1e1006a0bb441583b71a8e106c394868f24550bb60658b1703c220ac0058b07161e262c58641e1801600d40f082ed06f220ac57780a703550de6372841b17de138c97b924b11e20de20f0c1e101950bb601a840b006a010c8ca843b09520bb41f18c9d055617ac69743e3a32a0f8c15283790fe90bb6021919505da0ebc15284e91b05049e2978126881714cc27182d114ee12a2176c2ed0aa20de629e807885ab0fa407041e1962e20ac00582d5075a0bac3e989ab186e2e6c1bc88a11d122c1c5868b0f15b22bbc369837703c2390c5da898c86f3002c41582d5075a1f4c4d58c3705d600d45838b0d161e2b6418d8379085e10c41f5c6d30e561f4c4d58c37135a2ed408a938910ca1f6a1c2c6670cf215447c4912286f31ff43ff877b0cce0d4c963804b0a7a14cc03c84fb232a0a942f542d5806a20ac00582d5160e22844fb8b0d161e2bbc3958d3d0da60c8c195922b271226ac33b86730cf2156c2ae8b9b131a078c1c68f3a807b1ecc4b9803c85ab010c2048ccd0f3e14f42999160806b00d4065401d8c620072112c55918860de201ac03505aa20ac00583eb162e22843788b07044a273c4ea893312ce2c442ac8b0d0cda187c20583852455102e2ac8c670c3e356a1f5cb17006a0b541c389ab186e20ac586866d269d0e1e3e98e3507020eb41c38ccd1916146c16543d78e662b2a1b3c733158900d601a8b1082e74a3c56740358db600d2048cb0d146a2c2201acb1701220b54415836702e60eb43e989ad136626ac5ed8c37269e2b6496b831b0efa228449a8035011a2b020b9c82b05aa02441b3877d07ae2bbc97d82c513a22b0464f8c11048638d43df81731fdd0f5e3be82d5065a102401a8b7715821f4c1eac73320b50d9e0248b09269e155c38b89d1139e24d41b38e9e85ab032c16a8b16875326b449a89b317b626ac01b89ed0cea2e2a1c2c5f50d6e118c26f84d108ed0de64998589016e41ea16ac2d5162211f4587431f9b0a2d5a16ac00b05aa19dc33c923713ee2c1c5888b0f0efa1cac69e89ad136626ac5ed8c3724fe4b5c18bc98d0afd0c1e4e88c9f07510bb6299834e85d70ef44f742e7990e280a16ac82b16190b3e190844318ca1bfa153c5590c563af2147d2d90fa5095e0ba85210aa1074e4588c43126a31945fd40578aae015a0d0c16d0aa1065e2ac8626815b0ab40b1409180162c1a02dc1bd10e5012e254846e8017032c40a882b00962c5c0488b0d075a1f4c4d58c3712b20244577882b162e012c56c83ad0fa626ac61b89ad1952002c18e805b0a6a1d0c3fa83e90686086c359842925ad0246582882b00b62c3458b804b075a1cc415f89ab186e02441be8c6713ea1dec2118b11258e0c5c3729195094202b2048c82b00b62c3415f89ab186e26cc5ed8731162e012c56c89f7075a14d416980910fea2c4496b9195176a34dc6c28a8b05ce06f425087850962065a06dc0db021e04e20cbc379030f0c7c12b4151a0fe2cf202dc81500b5034611189b6819b003c2348968812314d43fa82d12329016e025882b00b6024458b80cb019a0b4a048cb170196016c169882b1fca03f402583ad08261f4c4d58c371b322b645878b050e6e0c6c0488b8680b72c5c065805b01a2012c41580cc829f45dc3bc40cd875a1a3c183405b819620ac02580d1019a14d402d86670056053c744852b15b220041a987f505da0de20a7c53502a23ad42ea89a713a1053690087da81a32c5c065814f1056034406685ab00960eb40a685d5030e26743e88ded13561dec61b92c70ffe1f9c21187f3054d061e2ea866d0cfa19fc5058b5515c626743e8831b0da60cac4d689ab1b1624143c2822312350536025882b075a053c3a580d10fda1f4c4d58c37029a1ffc3fd84230ef60c5c1f4919509fa2c341d687d3136a32640008ad9161e2c1455387370fa626d44b38625201a08ac514414f801a012c1d68c21269e0536415868f01a32c5c41580cd009614d402d852b0bb60534068800c829b14d415583eb09c6466a068c82b019a012c29a805b0cce0eb49a987d280b7016c2a8856d0baa40c480483a0819b2c5c066804b01a2032c1d687d3135630dc4f08eb481a305340688b16829b14d4066882b00961fd41f48e39032e106471282cf05aa0b942d3859f01b2172c10e84e9029a053c07b86ed0ec21e7414781ab1c22229456b83ad0695034606580cd0a6a012c1d687d3135630dc06885a7201215b43338eb481a3012c41583ad0a6a05442cd8eb50a6a02a49d4831d06f1033606680d1162e032c29a8e3b081620ac02583ad18420a7c20b877b0846))) (q (q (ReplayFast.packedGroup 6 0x2c5b88a1b168a00fc67888f8803f207c00f807f106e1cac3e889ad116230f458b872b0fa226ac61b89ad03f60b4c27a8ad9000a1da45778b1104ae010c2a880710cce147427487ff00360cd413041fb8e561f444d58c3713662f6c369826b135a31dc3ba8b9b03f62b62114c55f1af107ee6a284de836b19fc21887fe829f1cac3e889ab186e26cc5ed814d07e636ca0a6c7750e561b4c1358a4d029710a476740e59952268407285b6809f002c65488b10da61cac50d860f0f0a26440c3893522ee246c111814a803f002c575801f00fe002c356872b0da61f444d58c3716e226cc5ed8da3009e06d400585d1164e07ec3a586d30e561f444d58c3713662f6c1358da3173626b465488b1029a1bfc64a850d18ea002c50d860f0f0a26440c3814e829b002c3a589330da6286c1118c750a461e140a688971236018c28789351e26140c060414d845605320dac00b16e2002c5a286d30e561f444d58c3713662f6c1358da319ea099c3568c91164e142c27c884318ae2e6c1dc8ed4809f002c5b887d1135630dc4d98bdb04d626b450d92cd071e37b43fe81bd0f0a013c439831b1cc608da027ce630f29007e6c4801f1ada0b3c30589ad221e22c461e89ab173630dc4d98bdb00fe20dc0278c770eea0014577838709c9013e3b987750d5a15f45608229137e2c24369804f01a206d20fdc4f503f50bee5cd8046859f02e400f42a7844e1bd418d8259178a35ec0dc834304da3e943bf89fc803f002c569910f0c1626b44d988b119522f6c167800b15d62b4c4898ff90a1a1d2c00f800b14360a9c21042cf80161b4c5b892cd1af50a9e1f68c02803f286c00f4237923624d2102c9ad000a2bba0a0c1412551007e18d801e83a7013409f41c3936a259c4d58c370c4615c20b1c163003506463368e1481e701340794115855605d2079c9b5193226ac61b828b0566226c43d8cb3016903ae2ac81c280ff00ac03f81a30016064403f82e903e209bc13c863303da073c627872d05f616ac18d8a570aba156c075800b04f20ba4319831b134a0fd41f783ad1ae2073c3698c4f0ee60cac006848904761d2c1118f5504b622ec10288d080ff002c03f8add16622cdc58c8277135a0014579839100fe2cc40c88b2f163211dc02c8b39160e002c59b8add04ee26b463b87751d2a27fc3b9828b118e0acc0028af3136a259c4d58c37136631fc65488b10e6e2174562919104e63ecc64a804d1092061c78e813c80ff00ac005819100fe283c5b1922516aa2b9459087d3135a26ac4da8c4318ee354461b8b9b12ce02e43f8874b00b20fd452e8b65091e452c09e8fa30b1e03a4262884680ff064403f80f280af002c5ad8b71186e396450d923b00ae2d12079c00b0b322bac4f78ae315da2b6c31987d30e6e124407989ad135626d409e87750ee631f43d98c43186e2e6c4b3858f1f46063414590e70fb503760058b1480ff01fc04080590172002c2ac8b5b16d237a430f89ad1886427c3b682a708c6161a03fc7d3135a310c65480dd0eea0454411807f0e5613ca08ac7d3135a1ec43d9872b059d037600587d3136a259c4d58c3713662f6c4d68ca914362dc45ad872b0da604546d1831b07d624d48bb8679036204f443190370c6a08ea03fc7af0db21b5c03f80dc832306440e781f103da09bc090831b034600ac005872d0da609e462786ad1ae2074c11b839304461164115848888b30fdc31e893e872725045fd423780161ab462782791ae2074c2ab855b0aba1cb4075c0e901d61dd43b9828b08b2220408a825b11b2307c1bb81b90239074e39686d303a6295c1c9890520d624544bc863b12d61dd40718c6f17f6088c11b448990c629b21d6c3f70c7a03ac4d2439387ee18f40758c4a85f7002c10485571ae21b4c13c8c4f18b60b3c4a28979139e33c46d1865f06360bec4e187751bea29b2167c8b1188631dc08a89350eea37d41674191801606445988b371cfe136c0058b370e562b743e789ad000a2bcc1c98391875a21741c8439380161ab44ff8add166e2c640278b2b0e561f3c4d6800515e61da459989b317b626ac61b826b18ee1dd45cd84df070f35141fb8519098e31f40218386846f019c11d892b0fba152c24484b109a5013e39587cf13662f6c4d58c371cca09ac3ba8cf5096e06d42b08563197a1ecc27c8a4d0cbe278c11b844310ae0e4c02744f98d0648ac0dc8e4089b715d459c40d18ac2158c068444387ee31f40c78be081a3019c11d890d0fba125406841919e9235b44ce81910f9e1b4c4ce89ad116230f4221802b02290646005899d0d5a286c59388090da61f3c65b89ad136608a4111822b1886074c67a87b309b6218c0318857124e26a44f48191187e013a279c7d1135a31dc08a87730eea37d411d88631e311396369826b09bf31d452644438eea31e43b9823b10c64e24190844309ca26da268c3e91a7511f623e87ce805f26dc163802e899b1f4c4d58c57186e33c419944c39612129e62b8b9b186e155c37d8ba519e20a2c26287da894b1f4c175847d94aa26b223bc00b23a111be005857a858b0b1459c4469822e2f2a231cbbd0885113e5658b5715f20b145ae400b905a002a21ec6770f0637b2210cf6f1451106e5298952883300d43e7440d893e3f72205c6e50a7613c43f1440988a210f21f1c785123621ca0f1c3230da6) (ReplayFast.packedGroup 6 0x366421180fd045200fa111c1870ee61dd43b483b70da6313c74a823b11760c6c195829b077227444e7892d1472088c32243b9976a38fc32f40c18ee61dd411d8bb50366366432f80fd036200fc62380c0810f061c3b4808680c3000c0e783b900c10bf64e48ea10cbd086672c82190ff61ff433b82fc87731cb41374369800a23643a387151e75001e00381868183002433686230ee61dd45da81b3107e03043ed896103621aea030c00300fe01840e7400b80160da214ac00b05290e9e00584788727002c2b94391801611ea0e0c00b03810e3e0058c90856f002c15b438780162eaa197c00b065d0d2600587a88687002c1d3433d8016202219dc00b13450bb6005841c858f002c91d429780164a2a13fc00b2599055e005815684f3002c978425d80164da211bc00b269508ce00583cc815f002c057422f80162da20e1c00b04fd061e00582788303002c575412f80162ae2085c00b164d03be0058b4481a3002c33240cf80162d8a054c00b160101860068d7105d207b42be874b010e023400582e91ae21d2c13c87730152270c4de89c712f630dc4b38da31cb20184005827909aa0d32060cc37001239643ed40a9801609e43b9877505d2188c1db874b1ae2313c74a87f1001201841ba8897056619b436980a912c625e44e7826b1b461ffc41f92eb0fb502a648586d3116202a42f18935092a31ec48d40a9926632a445880c1067a0cec280911e811b15ac01f8043086a13bc14b408780161b4c0f68279189e22940028979139e09ac6d18e4301161f6c46183ef063a1dd40048e950c7226f44d28ba11836060450a40098eea1c0a001c00b00062d8c2ba800880c70b4c27a856c8013000c0048b0e809f03542da87f906ed002641b8008808b0b4c021803f0bba01c2004c003161e002c0018b5516c62d945728a0f00fe00249148b3f0fa63a6c4d689ab24ae1df463b8933000a30dc57d87ff1b32108c07e803f0abe082a01fc1fb008646745f383e1054a0cd403c84e90a7e01c200fc66d038500260018b55133a002c0018b6316ca2b9450787d1135a26ac4da8c77186e259c74a800912b627d452e850906990026005800316ca2d8c3e889ab186e2ed457289ad000a2bec5cd807f0ad616ac507846f03f6010c8ce843b1782002487785a10da21b7436f87db101e02cc176804e8013002c0018b6315ca01fc2be8bc100120fd4163900c8013002c5b187d1135a24d44d58c37176a43bc5cd85a10a463f643ed88ab10f231dc74a89b512ce26cc5ed8ca9021618dc2848009045e333c05d80ef0ad211ac35b914b025e1c7a004c08d0d6d000e005800300b202e458a88210007000c00f872b0fa226b44588c3d162e2b640058b1500121cac3e889ad18ee3a5458640098e561f443ba89ab173630dc4d98bdb09c9000e005801f00fe00fc39587d1135a22c463b8c3d0eea01140318b5d1d2a1dcc0438b47248e0b344cc823b05661cac3e889ab18ae26cc5ed89ad19521b4c2be874b0152034451c8009000502a649a8c15019e061a043c72b0fa226b44588c3d13562e6c18d808700733a4412e8038810f002c39587d1135a31dc3ba8e950ee60b344cc88fb056608ec00292470da61cac3e889ad126a15ac2d58b0313562e6c4d98bdb0e96021c211843506ee08cc28f825b017e1e2c74087e0810f1cac043843306ee08cc12d80bf12361f8402181fb08be0f62043c74b121e1b4c0d4808710021e2c963871f1cc611ac25e891b0691018e39587d1135a22c461e872b0fa226cc5ed89ab186e1dd45cd831b08861392022c03f0e561b4c00f87d1135a22c463b8775187a26d44b389ab173630dc4d98bdb193e01fc2be8aed15c609ac73280450aaa1ecc03185ab046e413431c8ad701721fc41f48191008610ec2d087db0a4602a44558fd904ce08b437f84650ad202cc15a82ed89d2199c1d740a98f662af422b825906f611ac05f856880c71cac369826b0ee62b8c3ba80a915be38542ce8067036213e48014045803e2b8c576872b0fa226b44588c3d1356315c61b89b317b631dc64f86d3007e01fc49a831900c615ac11b904d0c722b5c05c87f107d20114167c04307c2038421a85db052f13c41d7423795da1cac3e88775135630dc4d98bdb15c61cac72c859c80c72b8c395877501522b7c70a8cf10b39013e6f68d990ef602cc2748767075e0aac2ed403f8016007c03f857d15d62d6c5b8872b0da61f444d689b3135632a44358bdb186e2e6c1358da3007e16ac11b87b322ee0b3c1db804f0b42148c307808b1fb22494461829705da1d2c03143218bb60eba031c00b0e561f444d58c370da626cc5ed826b1b462e6c3d985a10c1e26442918fd911e621f44d68ca922ee26d44b38a1b0ef2018c287850907f60d1405d85ff002611ac8a586b7197e04be09787f904650bb60058b7116d24b341c7846b1a39013e005872b0fa226b44d98bdb135630dc6d186d304d62d6c4fa8e59009d0b3e005872b0fa226b465482370f6645dc4d98bdb135630dc6d186d304d62e6c4748b5b1602390c291808b112e230c9a58f3b1e5e33e4633826184b6121a027c565009d08de39587d105da26b201fc00b16e21cac3e889b317b626ac61b8da30da609ac62b8b9b135a286c5a2803f0ac2158c71f80d5045728bc71b403f8da624d484f8321007d07ee2a682d0807f)) (q (ReplayFast.packedGroup 6 0x475c25080070896199c336853f0341003e0e1800f00261f4c0838b4715aa287c08d8b28820f003c0d580130fa6041c5058b1f167a046c565410780061f4c03489ab186e05ac0838adf20ea3a6a083c7d3135630dc4d98bdb176a079c12683bd1cb2399c0838b4083cf2b3c51a8ac682d7079c169804503f6102c08ec53f00f102fe5ab824d159501a64f98af5157e046c5784013801e06ac0098aed15c62af456b811d0e662b9c83a87d10db630c49ee40138b56003c2be800300d23f4c5ae8a1f15aa4b6c39987d1165226b44d989ab136a31dc6548c7f17b62e6c4b38e9502d62dac36d85971c321bd4153831b10a2087c0f089a1096202fc00941738c4608520b5cfd30e661f444d68c771d2a26d44b389ab173626cc67a8a1f0de21d2c046895b14ba1bd4284850d1e8e043422a84d30cce2aec25685d50b8d01a600781ab00d20a5c8138e8d0fa61ccc4d98bdb023a04a6707822e823b0874046406982d6047403482df16ae2b2c1ea87d080d31f4c001816b023a1bc44d689b3135626d463b8ca918fe30dc4b38e95077a2ed472c90ef0cbe2624094806912b60d344fa85090eed04a632f83350606475c53d83f50e52086c4fe823b0ede43245674069935630dc4d68bb513662f6c8778e590f0a0c6c00185ab0afa01a436886e70dd224d40bb80b3114611ac0948eff1a5a2b3a0b7c7710ede086411d4069800626b463b8e95135630dc5da831b1cb243bc32f8069004a29ec5478423251e33e456740698636000c2b582290e521f0c0b7870f0942088c1828cc504c6176c15c8605009608ec0bb80690ede108c0b9416f8436273480683e907ea08ec1f284fd02ee05bc66942298e121c2c8eb84a1044627348ce807907ca213c0bb411d800616ac046820d043a0b7c58f8acb24f61f4418d8169136626ac9478c7f17b630dc5cd842f0862075c1bd89fd0a4609b41858885043604740628a7b016508760018c2103cf19b43728c670ff6064e6cc84230ef6422c095824714f6331419a840107c105ae4f98af9157e1ccc3e889ad136626ac4da8c7718fe30dc4b38e95176a2bc412c8e5921de05a43ed828b13fa151c31b830b0889003e00781c281ef0d0c06b40bb8e8603dc8eb833481230b1c6c2822e80ff0244588400f80061d0c18a800f15da2b8c05d8adf1d361dec03f90748177003c571818115da0c54001874315b61cc415f801f135a26cc4d588e910d62f6c61b8b9b176a43bc72c808b0c1e148c4618925112e02ec1db808d15ce41d40a9c6db1a6e2a2c25886811a3902ee0c08ad71d124cbc2148f3b1e5e1d2c811826080c3096c14c400f862a000c3a180611fa6003c16387d3136626ac67a8c371b0a1fec117877b1c121eb4242854302160e3c39884d2801f01848138fd319ca0c5400187430636054c2148237086210bc08580870e620afc117827f135a26cc36d843d1cba32a44358bdb0e424e2429c808b0c1e003c05d88c3124a34741a282bd2145054e08582bf135630dc67c87fd045e02963bd807f8dca0cc2030c00300c2064c0ea83bd0fa601fc250849f066a03dc11480a481ef1d0c3a288b680ff064c3e983bd0006018418a87431c12029403f80f705a608740b5859f0dce153411440a58fa626ac5cd89b317b60ef45ae8b6b16522d1c36d8731096e029418d8c810b2e1c8c2b1856104b628f40a9880f1076390207bc7431c121f4c1de81d500c20c5403f82d300da475c11480f70a9a169a0c9c00300c21d0c2b580870326128424f81e700a60ef43e989ad136626ac4da8c7717b62e6c4b3824116ba2dac5948e950e620c6c640859703c22df412741e18c460784546424f893e0cd4250919d044605dc1f0807908a21aba120c7d3077a127c250822900c1088e0b7822284530cd48ce83150e862df4059822902ee0f9407083e1041e10241584229935630dc4d98bdb003e2dec18f82df16ae2c7c33f86db0a71088e29f828283cf0e942ea81e701a71d0c2258b7d01a5079e0f382868327000c03080870e8603041de87d3135a26cc4d589b518ee2f6c5cd896704462d745b58b291d2a1cc418d8c810b2e1dbc38487bf0dce1ba4388821b048240340c983f50c460784532422380061d0c06087d3135630dc4d98bdb077a0184043831502d61b443df86e70dd21c44059821b0482064c00f8b7b063e0b7c58f867f0a71064e0bb8193034f14fc2a6807883270e8420180d90bb60b541a5416b8e12000a094c77d05b903062ea8192810f0c543a186e51c122df48eb84a1153a0cd48ce844b02d604a41f0805308a20a3203fc7d3003e2dec1e940618e8601ec4f98b0315e201fc7048061090a2bd49d4824e80ff0c6c4f98af916062bf457883010db61cc415f8ded023e110c3b789ab0cf230dc17e84b480c31d0c3728e090e162df48eb84a10436112c03d80fb062a2be45818af10e620afc806801f07d214fc0b681a7153a24e422d83268007000c030403fa116232a001c8370006068c01f80618006032a01fc087000601840f6807f039e003411188a50da608241d18d7105d2061c627857d0eea1dcc37e80c113a2273c46788db18ee3a541ba887d063624d41a385550abe17fc48b803e81831ffc21180c107ee18e418d8ba0844735c41b48186810f000c0308209074635c417481cf00fe07b404386d3001a088c4de8c370ffe) (ReplayFast.packedGroup 6 0x103402540458e661cc4561401f801e13d416982570dca20040ea835319c1003e27a82d30ba2415428c801f001e15b42558a6f109e05042e3401f89ea174428c83788033001c3e98ad9040a037200bc07502f5003e27a85d10a320b4c0bd8378800f20dc002c003000e00140d5800f03da35c406581f1001a0ba40c38633114a313c378801713a2273c4ea893b18ee35444b387f107d20fd400f4017914a1b9417481870c661bc45da831b1cb20eb400b8013041204240488d42802f156433687fb03661dec3af84dd053a17d420d88468027131c02180130802467427d84e30f220c82009c4c7003201ec18685da801f003c58b800f161a001c002800f160e06ac06e801315dd003e002800700061bc40078b391fa62d7450f833b15da2b5496d87d30e6631e44d689b3136a31f46218c7f17b6259c16483e91a9a007c5b5876f134238643e2828b10c621644639076801f00140d580070006003c0228ae3204e282c57c8acb0e661f444d689b3135631dc5ed8c37173637d405f86e5010e49ec8778c7502d2075c00b865f04761bec59e40878c5215646858a54808b001c002800f00061f4c4d98bdb008a0a5c0c08e8d0e6604a439987d3135630dc5da8ce5173626cc5ed8c7f0e961b9401a8043063609649478c7521ce307c211865f0fb6183c291808d0426231448888850ef612a482384bb208a37b4392813b10ca132c5498384808b001c002800f0fa626cc5ed89ad18ee310c64f80030de218cc02f819d0fe20fa40228087157a0ad456f824d0cce19b457384c700f5021e37880868113093455040458fa626b463b86330fe20b244d58c37136a259c7d1813d1886017c4d98bdb18fe06ac55f8ad70e66093474a8a5d0a1a452c2c3858f0f5e03a41a08227108d003e56e902f13fe2cbc56287330fa226b44d989ab136a31dc63f8c371736259c74a8bb50a9e43bc63a8169183e197c11d89fd113209c48a5813303b50016003800f1ae2032c0f881ed00060014006831505d2061c3198c4f0e861bc4372831b0112011410483a3021208e43fd809188461dec0464089811227444e7893b1e6e2952044c66d0c661fec2b8877b0b26258a022c6e5098e00641f4919d17420b4410d851b0e210066263804300f610ec27785db153a10d43c882fe800b0ba40c3863303da000c3a188a505f20c741f780051712270c4e289a5139e086c4c380e31c862ed435982e100321b6c4fa8cf91f2e10ac0fa400f800e000c378800f16723f4c5ae8a1f06762bb47f987d31f522c0c4d689ab136a2c5c6218c7710d635445cd89670fe20b241f48d4d003e2dac36d87c504f6268447b891d10c603ac2ad825b06ee307c0dc843301121e04149401f8e962974284850d0d6e161c33385550ab201ea007c00f161a001c007801f160e0374009c7d300061bc456c89ad18ee18cc3f883e90592310c02f8d51033a2c240228013162101164da8967135a310c3a5803514ba010c26385090a1a10ec35b858f0cce036407483af154e13a419a8d58803f01143e989ad18ee2b6400f80dd0c66483a00fd02f000a2bca007c007001e217400f87d3135a310c173809115c6409c59e885b0fa626ac62b8c3719e226b463b8df5195243bc1ce8a1d06650246003801f0fa626ac61b800f10ba0c5400187430de20294048819d010e2b7a052c7d3135a310c17389b512ce26ac62b8c3718ee1d2c01a80a501de0b1c0578cb903660dc410340a5808618cc3f8857107d2199c21d84a900f5007e610800f000e217400f80a516ae2dec505902715c60c7c3fe87d3135a26cc63b8bdb1bea1dbc3b8823b063643bc4d0886d014f0a8443140a590ba007c505902715c6000c37287d3135630dc5cd831b21de31d400b86290ab212948438fa90d55005e2d584c70086005c211808d0f22176c0ba80a500f5023602182130ec21d7c27d8353055613c42008162803f16ac18a80030e861bc43e989ad136626ac5ed8c371736007c6728181176a023411786db1b0a33e433c831b21ce0c5c49a860f1a6e32842ad89110e6212f2046c9b512ce26ac61b874b0dca00d42638043011a199c03d8551014b0ebc28a919c811b1fec2b8877b0c3a04543b0401f936a259c4d58c3713662f6c4d68c77188616ac1db8315003e18cc02f84c7027a1fc47d1857107d20b24333807b010e2b9c36d8cf90ede43bc18b8a010c1e34dc650818d12221cc4351858e810f26b463b86330fe20b244d58c37136a259c7d1813d1886017c6a8801300be18cc52e850d229643bc2c780e9108d01ee02183af09d213c419a84b2801f003c022cae3204e01ec57c400f801e011456b8f5f15cd0116022807b045e1f4c4d58c37046e33e2022c0a913e62bf400987d2801f001c0538002800f003c065800f000607b400381ab114a0ba46b8808d04120e8c00682ef0dca021c4e8826f128e25ec78f873520a201143bd853f09f5023645282e9001a0bbc001826f0e6a07b462781870de21d2c046866d0c460c6c04389d1139e275418788db12f631dc4998967178a3a544ad820b086210bc52e87af0a1231bc29840878dca1fec0c987fe800f032c6b88007010e00340ea80ba810f001c043800c802726b44d58c77186e3a540b74007862a1d0c1748187114a00144e78007041228d46a180a505c1001e452800d0ad61d0c3728e0916fa)))) (q (q (q (ReplayFast.packedGroup 6 0x26cc5ed8133008e2b32099c775000a011c565412b8006443c30589ad116230f44da8967193226ac61b89b317b62c0c55f8af915f6447419582590eea1dcc72c8bb523fe293432f877b0c72249c63e835307d206240c6895f15de4994552846d03dd03a667280a91fa6033c81382370e561b4c191832b0fa226b44d588e9186e2e6c63387fd193633e47218f3b1e5e022c29186f90e82230c44b846703d20aec4db40c38ad6042407480c3133a03c63e889ab186e03c45b28f7b16a903c63e889ad116230f44d58b9b13662f6c07883f107e6053c36983230ee61da401c893505660b3448d89990109030e4ce80030ad616ac05c80c30f6e1eec04b84e305ee0402061c00301ca1f444d688b1187a23a463b89ab0732099c2be874b02522d7423f86d306461dcc8268775120a0dd415982cd04763f6445688c3045a1bfc2338107114e0fa4061939a82531d2c3e889ad116230f44d58b9b186e23a40948b550c222ed472183231e763cbc21487db04b6408c44988bd090d04a6001857d02520fa41f9824b0f860c643e8877513562e6c61b89b317b616842ce41298fa226b43ba89ab186e26cc5ed88e918fa143c002863f023706145f941158006040c20a853f0a9a0f72084caef13e62c0c57c8afb0da61cac3e889b31356327c5ed8c370eea09ac72c8a4d0c7231f405c83e90322041e00183990496041c3dd8579012e138c66a410780060e6412583150f861a944af8a9d09d233542de8284820315342ed802a81f703945b28b5501ef188c2fb40f18fa231f44d989ab0c4618bc5ed8c3714162d740a68b5481d327dc5878aef162e2c343958d3d135a26cc4d58bdb186e1dd400240e58672000a071c3ff1c41036e263851908c200ac27340d5a0ba1332069c1b10dc1017e02f89fe8183043c35540bb854a1182058c2570992006a053c683085a1ffa043cc810b2e0782015c4c7069d000e0158002809f054458f401987e618bc3f8400598ee4134721859c8007000c0d18004802b2c245828ac1008a1f62001c005103e0064002859900b2000c00a87d3009e0204077822f0abe02c2027c7d3135a31dc04086f1009e351417587c50636021c2b389a0810f0c6c7ac87dd18ba19d200ac01901ba0064002859901020054043406d8c462cba00ac019000a166402c80810afa005458887d305d626b44d989ab17b62e6c63b831b1a8a1f143b78771008a02ec64080e504b6398c1bd877f0a51005605380190006001402c82a90ad61f242cc80810e86014c58887d305d626b44d989ab18ee00545ed8b9b1a8a09ec18d806d23ae34e4059821b160a2a9c36d85e30fc2096c43a837706f61d3c17181130e62135a053c01901ba006400285990102021c053812d003200142cc8059010215f458880bb808a494c4d68c771952351418d8c1704f6268443d891b0bfe378c56040a78032037400c80050b3202040538087960e156404340a780061d0c00287c9003201642b585d50182128424f80d300e6040434f89390c3a0664053833500da2912057ca1316822c8c77f80e9159d021e3148c530949013e5ab8a131682188c334855f0fa626b464f8c77126638544ad85f50a06297200cc8210009005e6408597009a05ca007c3e911162c1a003cd110fe10016057800f000e001458b8b09011a2c12002c007162e001c56c8017000e003c00280dd003201143e889ad13ee035200cc10701b5005e0038ad9000a021c2e88007001e005c02280dd05121f444d58c37210e01143e889ab173630dc4d98c7f00aa06a45828ac102d2096487789fd183e0c2c08681e5154d005e00280070032003c3568003002e013c06e4087800e2c5c0038ad90176001c00c800f000a000c06e804501e21f444d689b51932038c0008087160d038e03a85d10ad6200407192c70f4216fc12f80fa81e304b40788b0713ee2c14398847c81e317642b584ab01c601d65828ac100ea2c42071c6e51002422a05dc0070032003c00280dd020e02ec06dc7d3135a26d464c800101ab038c58340bb820e1ab4027c56b00061d0c4fb8aa7160a47e4398831b135a26cc4d589b50886178c5ed8c371736326484390ef18ea1e14291889d03ba036c2da80d5009e1dec60f8377269e03c408684230dca02ec09591d70f7603da083c003025a005c2528b06802f17643a1856b002e03043298657093e034a058c6db016103ae59480e982361f52071cc43184a17c2057c0070195029e688920e814b1cc457840918fa231f44d989ab07e62f6c61b861114a10236398884d20fd003e00780cb001e0064002800300960032007c0051b1200140078d6c80eb0f54649400f800e03743e9800f000e01d458389ab186e4d3c4d68c771bea2e6c4d98bdb13ee2c4496b831b098a1dbc3b889a110da029c11d4075800a000c00c800700ea003c06e8b070fa602344d68c771bea310c17389ab07b61b94770801b0a42010c3a185110aa2118415c84c2811b1f4c4d68c771bea310c17389ab16122b04253873302d101d602186e50a32131c2a883af0c3a141423084e909f60a9419a877b02ce0f9c1f48423229e0372025c6e500860f6c21a808d04262004254825709ee102c230401f93662f6c13c4019800a006416b400f800e032c0038b17000e00140018019001e1f4c4d58c37003e13d416981d5269e01b4333817b0aa2) (ReplayFast.packedGroup 6 0x1d7c3b0895f09c61f0c25482d30b160a8c06b4037800600dc00283c30089011e1f8823b0e02297201bc003008e00dc3e889ab173626b463b8c43000e001437883c3017a23ac314888b0ab20fc40fb8dd50a1a024452e40bd92da2fb2023c7d1135616ac00380470d5a02f205ac003004a08f45d6895f264e06542a84069810a07cc0688378808f000c01b8005000e0f0c26387d1136a32644d58b9b016a000402386e501aa021403980d70b16454c274895f00d1035e97b82af0945035600181f3010a46a403c80d1048a0352023c7d1135630dc3088b9b135a31dc227904d008d03569d685db06f102d60018037000a001c1e185ab025a0e6c05a86e5010a018403980ff0b9a37444af80d389d2454a05ac7d1135630dc2278e4313562e6c61b89ad08521be45c94085800601dc26386e509c60bdc8a985db004a162c67e856c80c3000c8d4807901a2091400180df06c5011e7218bb50fb6224c45e8507008e0182034c0f902da3e1406b40378fa200dc41b8003000a00e44da8c9913562e6c64f800707860004032927b1e75019607280f6806f0014003800300721f444da8c99000215f44d58b9b186e26b42d586f10786021401b80bd01ca1f444d58c370c2226d464c89b319ea31fc4d68c77209a390c5da87db0cbe224c43c88ab117a39cc28388c500c2013482380b504aa01a403283f109321ad463e406981ca08c4139406193562e6c4d688e9083e401c19184291e760f248118060806f011c5614007800a00dc00380370fa2000c1e18068806f000c39983c3157d001e00280370fa220dc00340c384b2034c053d04703ae056a003caf3136a259c4d58c3713662f6c4d68c4315f20974003813d01ca000c5da83c3157e09341fc90ef0cbd00de00187d113662f6c002856b006e2be42e885ad0b7e000c03b840f048a0f0c189911d14f64a244af809325e900de00187d1135630dc5da8039154a26cc63f8af1006e1ff43ff87890cf20f0c32f8abf118a018e0268259208d00de01c8037154900e6001839b0baa1e6a01bc0030fa226ac61b8bb5136a32644d98c7f07862afc02680d31be6096453c4005806e037401b8b17006e2c3c01b80390e561f444d689b3135622c463b8bdb186e30f43ba800515de2c24053859d11d62c1a002c003006e1cac3e889ab186e1b4c4d98bdb04d639944d688b10eea30f44da8c9911d200e4031814f000a0b4c3b48b09014e1f6c2ce88bd07e631f430e818f030a062c58693c5154e04e408880c30f6616c49cd83c703fe32f2061cc5711d21b4c49a8329040223e41df871f0ff216ca031caef006f00e401b80a91fa6033c07786d30e560c8c3e889ad13560c2449a4037807200dc5b28afb106e0eea01bc039006e287c5a38b030da61cac19187d122f626b44d58a33167231dc474893517362b543ba85550ac6157c2b0822b04b628e43f088bf0ed202e43b9810704760fa43f88185273500de031803700721cac3e889ad136626ac4588c4318ee2f6c61b8c3d0eea39940a780c280c700dc01c86d30e561f444d689b3135622c46218c7711d22f6c61b8c3d0eea399413580630d5a0424061caf524f2035457940638e561f444d58c3713662f6c73289ad116231dc3ba8c3d188600e4061800500c500de01c8037106e03943e989ab193e30dc14f84170ff249c41da8623056900de07482d309ea1ab4369872b0fa226b44d989ab116231dc4748bdb186e30f43ba826b006e042605e80a7149a0fcc08d87f0806f000c9e28039154a4ca457a8c5717362bc40bc8527096e12bc3fc8037147903a600182d302560e6408480390fa626ac61b8b93135a1dd44d98bdb05a6075439583b50efa04a40028b568183000c169854d09c6172c16d835e80c72cf4597885b01a900e60318039161e018c01c8b1700c600e457785ab0e561f444d689b3135622c45ed8c37173630f43ba813b000a02f2031c0630b5602a47e980cf01d240bc369872b0d5a0c8c3e889ad135624d42ac80bd88520c8c61b8b9b1d5e439c64d814a810b02f412d8f3a807320dc01c406781ca222c27f85f08073039403187d3135a26ac4da8c4318ee30dc5cd896700722d945aa8afb141e175c59892250c2239645da83231e763cbc3be87f10bc2263406040398fa626ac5cd89b317b626b463b8063029a2ce45ae8a1f16061b4c3958769209a1dcc191877500ce08ec01c893513360214431414d8fa626ac5cd8c3713662f6c4d680630b561b4c39583b51cca1dd413580c3029e001493883230297168443940c381ca1f444da8967135630dc4d98bdb135a310c5798af904ba2bec7328bb518fa1da41fc813d0cbd018e06180631fa6033c369872b0152339435685ab0fa226b44d989ab17b630dc5cd861104d60c8c7578f3b0b4224d412d83e281e3000c11f823522b21172031c99d018636243e889ad116230f44d58b9b186e030c07880630b5604ee0a5814f210e175c19184291e761be42f1874081e320dc5774063818615ac2e884f50b3e14648048062818716ac07480c30c16443c4d689b31356327c4588bdb186e30f409580f116062be457d90870eea39640c88a4c8257443c30589ad116230f44d58b9b13662f6c63b812b02762d7423f8ad507961b4c1918773209a1dd46bd8bc50516050629687548277443c30589ad116230f44d58b9b186e)) (q (ReplayFast.packedGroup 6 0x23ac2ce8a69085200440fc922b036e2762014c033000500660028019005201061c6812e8053000c00c8fd301520014085823707163a341e180cf106e1b4c398812d1fa6339481382bf023e01044d689ab245630dc5cd82c70ce619e408a81e3205d009683f8b18803320dc0028019005235ac02380190052013c37880051da601143e789ad18ee01544da89671ad604b41e889ab186e390c8268611176a211c8a58b930ef607541c0805f0156009202fc00305a6040c5398245034e000c0748143082202f2027c0051ad63b4c1c5804e8053000c00c8267078600a44ce87cf135a26cc4588c7717b6013c5948c3d16062d745a38b65096e413419186d30e464e243ba877304b62a52027c99d0f9e26ac61b89b317b633d4096804f16aa49c459e8b1f10d2368c71f852f108900a60028029071a2a92027c9ab186e2ed44da8967135a23a463b88b1025a267461e804f209a184472188472296212419186f6809f00149d48af515e248ac1b58e40808f01143e789ab18ae013c64f83b100ca0e544f54025935a310c06a89ab186e31dc8268e43004a19cc9c98046804b26ac61b83830ff618cc6764019800a0064769812d008a1f3c6b580550762009202ac38b1595009600c80051da601143e789ad18860e0463b802b00be029482680250de226ac61b8e431e4e199c02a809d008e1dbc9ad409d878a18cc1628ac4808f011c3f8408580061734039806080ab000c0028ed307021b94042806123522f9407f823d19aa161408c4025803201143e789ab173630dc4d98bdb135a22c40528c3d004a2d540998b5c804b000c00c80051da601143e789ad116230f40e5838118ee00ac4d58c37025a029482681271e4e199c05c80550ef600943db875f1cd2138c03c8313066101562eb81110ff90096263809d00aa009426085cf02464db202ac4c7023203e43af402b8006131c02a80390baa44840b081c70a9a402489380a08033000c0528005078600a4096802b133a1f3c4d688b118ee30f400c847d0146049c4b6810c8147000c2d580050702104c08485d5020605843df81552012028605180b8805300a42f489ad136626ac5ed8c3701420e3455840a1871a390c63b904d13ce2acc5da88868057000c072802b0786099c05285ab025a26743e789ad136626ac4588c7717b630dc5cd8c3d01ee2cbc5aa80a116ba2c7c93886d304d61dcc47581e3005e29a421481bb04b60dfa07bc003078602e400180a5005604b41e1899d0f9e26b463b904d024e3c9c33389ab186e23a426380050702046c3db8129046a15e41f480f682531eec3db81290ada0bb48a941298006138c27480f504f9049e07288b1187a310c5b28387089a2ce4369877513da163c3b987988237000c1e1899d0f9e26b44588c3d135630dc63b802b014a3c9c33386770236049c3bd85d7092e1ff2093c0030dda0094263809d0ebe130427185c50b9e46a40a282808237000c26381190ada187417687f107d2454c3df86eb01ea4b2208cc4c709d229bc0cd40f98dd6277c0cd409d898e027427784f101f20db2015c003078602940028115005217a44d58c37017200ac7cf810e822319dc24b410f8006257c2748dae8057000c04b854d1d0e00aa086c041165d042600185d5012e448428d8160814b000c072800513e62c0c57c83d107860e3457d8aa515e202943698d3d023e0cac4d689ab136a0ec42c08c43186e259c08a80b91cb22bcc12e874b0cbe0fe207cc2ed20b103de3f8825d172610a4191877b204a0f02077c0030736177c3cd40e98006169c2d18707093e085a068c4230ffe4e12036c62900d9021e00184a9046a1652003c2430e8603a2002c005000e0372002c007079e001440f80d1000e001402c87d1136a3264000800501021f444d68c77136a259c4d58b9b13662f6c5778b0d209a2c440438b0481a3034440f800481d7000c1218743073e03a60d7870a81a30344003800500b202043e889ad136626ac4998bdb18ae03a45868b090c46157c3348a0d162226842fa83730e9a49fa074c003000a02043e889ad025a0a544fb80df94aa2c1a043c323010d035e605847c81a315d40024007904200160038b170006001c450800515de0c8c9478ac110820a3a055c0030dca0d4c3af895f0f8612a497b858a81230df48134037a05e3f4c81384190efa0df2003c0070152001400183c31d1a1ccc7e9815705f626aa003c003000e2c0c50f80050de20f0c56a8733006e024405580eb168d02ae56a825906461ccc50f8b2900aa324c4d989ab18fe33d45ed8b9b178a02ac2128427021a035c55d80d11d61035e00181eb073617640ac40d183fa043c02682c113fa135c296852509b1024659c825906461ccc50f8b5d070e1f449478c7d136626d4212842707e60fc45ed896701222974284850d0d6e37540938bbe81231f444d98bdb0a0e2f8c0a0927e806f000c1e1883715aa09641918733143e2d743e8928f135610942138b9b18ae02ac01b8b4702321b34519403795aa1ccc3e889b319ea31fc5ae825900722aec594836503fa01341608cab13f9001e01b8007012220dc06840d585ce27fa068c7d3135630dc21484168123000c00283c3008a024205ec0030b5e475c3df86e916be0eac2d3870517ed0246001803703aa1f444d58c37000a0f0c0038b930ef61df405786e506a6) (ReplayFast.packedGroup 6 0xa0a6c95f0005052e2d68002828b1e7c0014097812e000a0a1cbeb000505063648002827b4fbc001413b88a6000a09cc2f5000504de8f7800282673744001412ba352000a094c1610005049e072898e824b445c00141239cd2000a08dd119000504666a08002822b3b5c00141118d4a000a086ca09000504267298002820b318c0014103820a000a07fc0ff000503f65ca800281f30d6c00140f781ca0e5a07ac361000503b61ae800281d30cb400140df81ca03b206bc405000503561fe8002817b0d6400140bb86ae000a05bc245000502c611e8002815f090c00140a18732000a047c39b000501b6001801501020014041832d02e201b2041c01b01ba15d400a407f80360372019c1d5016d005600d80dd014200cc0758045002a001401980eb0036020c94a87d1136626ac5ed8c37011e01fc0ea80a9015e4d3c33d93468153000c19686e5041a2fac521407f8006176408181610ad612ac2508e1a802b00cc075801b016201fc05487cf135a310c06a8014816f02dc001407f800602c4019801b000a1f3c4d581d500fe02de01484a91bbd01fe61b807e8163001401980eb00364a543e889ab186e020c05887fd0ef64b5c372908b01b502c694a8005084601d4001832d0086429406d40a588c2011a051c0d501bd00ce00d80dd016200cc88780830146023e047801b0691028e001910f00364a5400280a5014631f2058c0030036020c00281030bbe02c4001832d22b202e42028473054a4a2434e8167033e120409b40b18006177c0818005278a16a407e900914ee02e2054c00309ea0b4c9e240a381720fa402180a3008d02960528004808f000c1968046814b000c196861d0172011e0218029008d028e05d879e8143006c58b40838036070a02ac0b9000a00a400f40338036037401980830036154c02a402d935a00b452a4055825a028431480548143000c002832d0dc6006c58340838036154c019808300db01b4047c01b025a0154583408380060e7c00d8005065a42b41f48553034a376a02ac55900a900ce00d80dd0066001405c804980060cb4364804300521184023c4a900e202c427180828067006c0238b1701720014014899d003d00a600180430051007e00187cf135630dc0028043065a12a400f879f01c2325c2118c9d08921ff41d781cd0ef600ca023c003073e00141968447215a445c0fd80b880671d74274804909f500a6156843b0dda071488b401f80061f3c4d68c77000a0fa488b8ddb09721874168401b9042000c00d800527de40bc023839b065a0ff41ae80d90b86011400f88370015007e001800507fa0cb402385c30736322c1ae8125008a006c0858fd31d1a01dc1ad860709521f0c01981d51ac6001c00f401b8006011c1cd8005065a0ff41ae80d90b864fbc0968045003620dc3e789ad193e310c01485f113fd006e0018047000a0ff419685c30736322c1ae812501ea127403b835b0c0e4fbc09684a909d61f0c24184ad03aa001c2e084bf0bca15b400d861d05b220dc001800503aa001c022832d07fa0d7406c86f10f9e26b44d98c4317b6023c6ed85890f5e0274050885115a9028607289b512ce26ac61b89b317b626b463b8c43017e04f47d18a8b0bc102764d98bdb16522b0c1268b22811f00145628b39049a2ccc00381d480bf310c63b8066808f017c04780470065023e001800527de0e6c1fe812d106e2174410804719ca3f4c067810b067a409c39b8277135a26ac4da88b1188630dc4b3839100ae08bc15b876d0ed6086c1b180d90b1e18d4430823b1136307472c8caf05f9011e0018005106e20849f7812d133a1f3c4d68c9f008d017e001800527de0e6c02f8821011e3a340678233205e042c19e87a5135a26ac4588c43106e000c085902f000a0ff4813839100ae08bc15b876b04360d8c06c843f0b1e156c2ae86350441015e002800700ad023e001800500be20849f7812d221e1f544d68c9f106e011e62180b9008e00a460589fe805311f40148b3880bf000c00293ef07360ff4096883710ba208402f87d319ca3f4c067810b204e0cf44d689ab0e6e22c46218c3700ae0e4472c8007045e10f43b582b70eda0bf410d823b06c618d4047405f800a21744ce87d3135a310c05c80d7008f000c00283fd0086001c5ca843b08e2108c254922b0cce01ea003c003098e0ff419682ce800b00140038047018d013e0ec8002808f001c00292950006013c0238004809f001c02780dc80ab3754018847c800f2084003404f8aea001a024cbcf000500ce1c58e8c8053295400cc065165d00467468395025d001e00180050702006494a80c711422c5c00880290066001c13a40338006037458b80c7252a1b8c22383b30206177c4af93c5236e169430e884b07d224f48a78b91162100a60018005162e22840639295070201249158729016e2672008c003000a031c94a8381000e00140149295018e0374019826713ee2c3c39580108067000c2ec86e3088e379c0b087bb12be11d40e840298b5603740148033000600140639295008f0e040034033960e00141c68aef13ee2c3c586872b1a7a18cc91589ad135604f433b8c371736078a014c003000a031c94a83b3005217540b087bb12be11d46248667060e3ad2008cb0501ca1f3c4d58c3713662f6c4d688e918ee22c45778b0f160e1b4c5fd87730eea))) (q (q (ReplayFast.packedGroup 6 0x2f6c04e8025005f0b0c5ae40258016001408487d1013a006400a89b5193200044d98bdb18fe009456a8b6b009a096470c876f0ee2138454c9046804b001400581090fa226ac61b89b318fe0edc5da90ef1cb2197c045860f118a230c492806313662f6c4d6886b159e29fc0a94013802a1f444da8c990016000400289ab18ae00bc0098b39006a2cac01d8b2f004a012a01dcc9f000a01940194035801600140848ac50fa226ac61b89b318fe001c8438b19009a153c87781b514f1004e0058035106e004a01ac005021200a2009c00b002a1f444da8c990002001408480d5135630dc4d98bdb18fe327c0038087041a050c01a8013163e096487781b5009a029a01ac365043629ec0278136805f005455d8aab002620dc55840138dca00140848c9f00ca004c014c1d5015100664d98bdb002a2aec0448ab48017005400c812f005240bc017805900821f540408559045e26b433a8c43019e207c813800b0c3e1db401d8ffa805f006401780dc8063029406b8034805f0064017822f1fa609fc01480cf002a01046f489ad136622c45ed914904f209440508315050a086c15b402f8032033c7e98015006201046f489ad136626ac67a8c37003200a4002902f01aa00d42ac80cf0da624d41928015025e310c0cb89ed0e963394843832b036a1f6c01e880f0c5612340178a19021500d6074804302be0292018c74b00323f4c014902f019e409c0ab803500ae26aa014c01901ba20840188019005200540978fd304fe011c0248e8d04f22f6c4d98d6f021501263568005002a03a4050805d022a03c40858041011a0702023c0191cba409a018c01901ba006401480811fa609fc067801500623a340088f008063001406a8019005202047e9827f05a6005407480a1012a025c076854d012613ac2b68667008237b2014c01901ba00640298e8d000a096400a8011005201647e980cf025e33941db908d135a26cc4d5832b126631fc5ed8c3718ae38dc0eb81b508d21e1432f890f118a20dc8239027009a19b46338203097a246c066402980b20014051802900fe006a014c00500fe02b200fd08b013e4b1c21a8161020600fa00cc575003202e200dc2d301d203540ea802d0316423c00d401980be006400f80150f9e00c44d58aab16722cac62b8468803f0014021801f008e02ec230401f80aa001401484a90086005400c801f01aa01ec07e86671da6108c305922b13562b5455d8b47173609640a3401980be006402480050086020c06d80bb81ae0a940a240838032015658b805f00a90066002800700be20dc3e78031193e27fc00c8b3880bf001400f808300be02ec056c0e905a607ec0218125015a051202fc083000a007c074856b01c217440a5820d01a2187482a859f00be1bb406282ad1dc202f434e40e1800a028c04181a501a3007c00a82f1042200140748c7d07d2061473d869d015b423c09c40a38ad603a40fd8043024a03840a28175054a0472041c01f000a03a404181d514c6026c40092c7012604340b0845101c5026e06a8151086e02b2041c01f002a0014769860b135a22c461e8007010631f441b80151da6182c64f8087000a0edc07d8773024e06244da8967193226cc5ed809b00ca1afc1e58abb1652133c09f409b9562074c58f408795aa01945654083800a001c00a8ed30c1615f430e86230c5a18bc04185d1163e2d545658b5d15621dd404d40838ad616ac002859f1286040c02f92c7055a0544400405f82c601e415282e4803f02e402c80b900be020c00f804980622c1a00fc00500be020c0248029003e2c5a02fc0b9000a020c02f885d0f9e26ac61b8c570062001400a80a101aa021c021807b01fa199c068405f81720014041885d014600c62ac8629000a0edc3e78ddb1baa26b416480310a1a017a051c0070009020e05c80590172028c04140bb8f9e26ac62b80e48147005402980c68107020c3e889ab18ae028c05d80e5802a2c5c5538469161102ee05c80050282025402e816103aa0522051c7d1135a22c461e80b90106014c00280b90282001405c856b0fa226ac61b89b317b6327c0748b17161e421c3ba86d3036a29340be862f00f231f41f48065161a17443d080f101f2001407480bb03161edc0b382ad0126126c276833f1b22120a029c0050282005407480d501420c5404a809702c206140c08ee109da09940298bef0519020e05c807f85a6001400a80e9009205040fd8043024a025c03c83e1020614fc646406d8a9a14fc09d80b700f100b607482d30f85006e37685ea802b01fc00a881f002a006c04180eb252a0204096802d0fa626b462180a3010603ac022801b005a01b45058acb167a1f6458f406d802a02040028059005a006c074808301d64a543e989ad126631dc31187f107d205bc001815d19b62c22016c005010600540748171003603ac94a8081025a01b41b383d70fa600b48d3402f81ca00ba04dc0e501e5000e04d8002831f162c00141838306000a0c6c2cb000505c60b8800283170dbc001409f813e000a0c2c24b00050606179800282f709a40014179882a000a0b9c311000505be6d2800282930524001416d9082000a0b5c5c9000505a642f800282c7163400141618492000a0adc0e50569025604a800282b323c400141558786000a02ec05d000505462038002829f2d7c00140938126) (ReplayFast.packedGroup 6 0x2e0008009106e00e4174800b03bd003e000800902aa0bbc1c482591ae210a477289dd11ba236c3c3878918fe2744721808b04de232439a802680170004004800b005e0032005c003000200240aa82ef071209646b888a506aa10a477289dd11b2237446d87870f1223a463f89d12046390c4fe826f0e6a0c2a004c001019620dc00180050002002c0e78d7105d2004400483b701d2035400781f1075224dc4de87730eea019a007c00100060014174866d039e1b4c09e81df001e0bbc397838904b2004c3bd8015041236f400bc94700c9005600180050002007c3db800f05de04f40ef80d501d215ac032826f031622d40268d28802744c43fd400f81aa02840c2801f100210dc07e81bf02090026000800b05d235c4336800903e215641a84009800222946b8800b05d219b400482ef06aa0d44007855f03be082409481790246146c1c940098006001400088a5039e002c17486231ae219b4133835506a210a475785670aca27444e788db18ee1dcc8268775001208ec47187dd04b63b941bf80f7026a3022008c00102fd002e41b80050002000c0e78d7105d2002c00881f10026124c10480070171004e00080130086001c07e88070411004600580110026028c00d401380020032008c00100160b4c074809703f60032005c00105d235c4452835500160004001800503e218cc21481cf0da609bc090872d023e1dcc52b825306561dd42ae83f305160acc3ed887b1cb227444ea893b12ce163c60980de801700041aa88a505d2073c6b8800b05de1cbc12c800f03be004410483a319ce0d444e888db12f63d142d88cbc8023000c047802a801f00040018005039e1cbc195825908520e2454289dd11b2236c3c38c7713a21dd43b9904d1c862992005c003000a00041aa88a505d2073c6b88267001608241d18ce70dde0d444e889cf0ac6236c63b87730eea413411d82cd0fba239412d8f3b1e8a045c07b400b800235c40068001039e09bc39682d300160534274810f10021e442958101075e04ac6e181c90209002e00080a105a622940e780970a9a138c0388107018205741f4896b18362fca002c001189d000e0c3800180060004002800b0e663a3408480dc8017002c00083370016003c0018015000a03a400880130ab218a40638e350d8226b406c8c7711aa05ea009c2250001004600180af00021ca400a80050022144408c801309ee04ec6e38710802700140b680af00021ca4385818d0dce05dc1414011802a003c00180af00160004394800501d238d44d68c4318ee2c1c00887f107d203d46c787108023002c665800f8016000c000800503060cda005c00300020014084804480072674000c00100220372000c0030022001400080810016005407492a3135a310c007817b01b217c4583400f8022000400a92a3135a31dc001800f0101000e008800b002a0014074801700061ef40b5814f02f6169c32981248007005c00280010026004400a8081001603a400c817b0006040c05780250882013c01087a7004500960098011000a002c00a80170032000c05780e902f6040c1ef820f009e1814011c0790942063a00cc1250ca605a200bc0010022005400b8438800700140058001002a0bc4012808101d205ec09c81030162006400185450191006604080e907be0f8415880c90132008a00bc015018e0014000800b01d201ac2b5816b029e169c268817a8027016400040119042000600080dd002a000400880410faa26cc5ed8fd3001600140848279005e20dc01b40118002037400080150016001408480111fa6004c00b827f106e024200bc00502123a3412c80d5002a03a41068143074e086c02780f48027000400a800b000a04240088fd3002e028c8f38278800300040058013002a031a009c005002a04247694001802600043e8800b00322c5c3e889ab186e26cc5ed89ad13ee2c4496b86db1a6e09ac2188316803326b463b8c43002a0014074801911160fa45e6817a803300c40e140138026000400c8b06804b01dc05b811a803300040058005030601d458b40138002002c002816d002600a45834013801605b400087d1135630dc4d98c7f002a001458b8ac1154e2c1c0518b05210e01340da90ef04b209c453a8c0680031f444da8c991356315c5cd800b002a001408480130afa00cc00c8001004a00b456a8b6b168e1eac12c807d00dd00b63e8800b000a04240098033002a26d464c8019000200944d58c3713662f6c4d6802d1b0a1b6c69b8cf904d606f418b402d9356315c5cd8acf168209646b080510ff2051a012c00500261f4400581090066006406a89b317b631fc00a80e90b560094356809d005a2b545b5836504b238642cb821b0ee20c2c07a89fd01b2044c652402d805a1f444da8c99135630dc4d98bdb18fe43bc01a804d018500d64d58c3713662f6c56792d519f2165c02d40258066002c00281090fa226cc5ed8025017e2d72012c013006600b4012403380260014005802d005f001c019402d802a1f444da8c99000226b463b8c43000a0edc3148559111611f47fd80e70a1a049a00bc2d303aa00b40b5814f00da169a009c7d1001600140848013003200544da8c99000226cc5ed8c9f106e00d4043809d005e013400a87d1136a3264000896713662f6c64f806509c2005c5b540358016001408487d11366)) (q (ReplayFast.packedGroup 4 0x40658001001a000400480070016229400788370002000c002874b03e218a43788d7105d219b43fd832f059209bc4ea83f314ba259c310400f906e001400180011ae21e243c380090dca05541778007001607c43148559114a0ba4336826f0e6a019449d88db0be2161c242870f04360d5412c8eaf1e8a3024098848b0359002e00080cb000200340008009000e35c400582090abe003c000826f02da0bbc0778a6103bd003e0008003000a082433d855f04de0ba400b8d0c801700044528009106e00e41aa82e9001e077a003c001019600040068007005e0022003c00101960004006800100161dec004815505de229400382091ae209bc39a84b704b2365c5c9400b8016002400381d50155002e00486e5000e0b4c0ea811102e6127c274815922a5001e00080cb0002002c003800c80170004006800100060014452800b03e200240aa82ef0de235c43a586e506aa09642148013172627744e78381071231dc47481df11d6408c41b8a5d09fa0184008807301fe053409980d28027000400486e5001605541778d710ef61e1c3c480ab0ec21d7c1a987bb0522138c41b8001000a000c09588a508520d540f884c705d218cc00881df150a236446f88db18ee23a44b3815b209a0f2460986670a4601a444b80b501660592008c08f0109) (q (ReplayFast.packedGroup 2 0x2400388370002000c00280d503e218a42ac80e9076e35c4174866d075224dc4de8961003a222c35c8189024d002600080cb00020034000800b0012060c177813d03be1b94137804d0e6a001c6b8883705d219b412c8389001e1dec40087fb0136274453d88b51a51003e074809f086a114408a803e8017) (ReplayFast.packedGroup 0 0x2068c00080cb0016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h51 h54 h58 h59 h61 h64 h91 h100 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3237 u59 59) u61 61),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z809 1),Z3918,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1510,Z2304⟩,⟨⟨(R u7 Z292 7),Z3424,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z995,Z3995,Z995,Z995⟩,(R u65 Z1685 65),Z2399⟩,⟨⟨Z460,Z3621,Z460,Z460⟩,⟨(R (R Z1187 u32 32) u56 56),Z4088,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u6 Z1912 6),Z2570⟩,⟨⟨(R u6 Z638 6),Z3792,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1375,Z2124,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 (R u120 Z3299 120) 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z849,Z3938,Z849,Z849⟩,Z1533,Z2331⟩,⟨⟨Z315,Z3479,Z315,Z315⟩,⟨Z1035,Z4015,Z1035,Z1035⟩,Z1736,Z2429⟩,⟨⟨Z504,Z3665,Z504,Z504⟩,⟨(R u57 Z1226 57),(R Z4106 u100 100),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1965 7),(R (R u51 Z2616 51) u59 59)⟩,⟨⟨(R u70 Z676 70),Z3835,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,Z2165,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z3957,Z884,Z884⟩,Z1576,Z2356⟩,⟨⟨(R u1 Z385 1),Z3522,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1069 6),(R Z4035 u32 32),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1795 u100 100) u115 115),Z2462⟩,⟨⟨Z554,Z3715,Z554,Z554⟩,⟨Z1286,Z4127,Z1286,Z1286⟩,Z2005,(R u120 Z2684 120)⟩,⟨⟨(R u71 Z717 71),Z3875,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1450 u61 61),Z2213,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3375,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z3977,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u1 Z1644 1),Z2379⟩,⟨⟨Z428,Z3579,Z428,Z428⟩,⟨(R u7 Z1122 7),Z4054,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1874 u5 5),(R u57 Z2505 57)⟩,⟨⟨Z599,Z3758,Z599,Z599⟩,⟨(R Z1320 u122 122),Z4150,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u57 Z2078 57),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z769,Z3900,Z769,Z769⟩,(R Z1477 u125 125),Z2265,Z3087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3247 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z3922,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,Z2311⟩,⟨⟨(R u7 Z297 7),Z3433,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z3999,Z1000,Z1000⟩,Z1696,Z2410⟩,⟨⟨Z469,Z3633,Z469,Z469⟩,⟨Z1194,(R Z4092 u32 32),Z1194,Z1194⟩,(R u54 (R u6 Z1921 6) 54),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3810,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1383 27),(R (R Z2140 u44 44) u58 58),(R u51 Z2824 51)⟩⟩,⟨⟨⟨Z35,(R u128 Z3303 128),Z35,Z35⟩,⟨Z860,Z3943,Z860,Z860⟩,(R u27 Z1547 27),Z2335⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3488,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,(R Z4020 u100 100),Z1043,Z1043⟩,Z1744,Z2433⟩,⟨⟨(R Z525 u91 91),Z3690,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 Z1234 57),(R Z4112 u100 100),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1974 7),Z2647⟩,⟨⟨Z686,Z3854,Z686,Z686⟩,Z1420,(R Z2169 u122 122),(R u128 (R u120 Z2903 120) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3328,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z3961,Z894,Z894⟩,(R Z1585 u91 91),Z2360⟩,⟨⟨(R u65 Z399 65),Z3550,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4039,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1802,(R u128 Z2473 128)⟩,⟨⟨Z563,Z3721,Z563,Z563⟩,⟨(R Z1294 u58 58),Z4132,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z2034 u56 56),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R u71 Z726 71),Z3879,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1454 u61 61),Z2219,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3382,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z966,Z3981,Z966,Z966⟩,(R u1 Z1653 1),Z2383⟩,⟨⟨Z437,Z3591,Z437,Z437⟩,⟨(R u7 Z1129 7),Z4060,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1881,(R u121 Z2523 121)⟩,⟨⟨Z610,Z3763,Z610,Z610⟩,⟨(R u27 Z1327 27),Z4160,(R u27 Z1327 27),(R u27 Z1327 27)⟩,Z2086,(R u54 Z2758 54)⟩,⟨⟨Z778,Z3904,Z778,Z778⟩,Z1481,(R Z2273 u100 100),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3263 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z832 65),Z3926,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1519,Z2320⟩,⟨⟨(R u71 Z303 71),Z3441,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z4005,Z1004,Z1004⟩,Z1707,Z2416⟩,⟨⟨Z478,Z3651,Z478,Z478⟩,⟨(R u120 Z1202 120),(R Z4097 u32 32),(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1935 70),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3817,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,Z2145,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 (R u120 Z3307 120) 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z870,Z3947,Z870,Z870⟩,(R u27 Z1553 27),Z2340⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3508,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z4024,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u51 Z1749 51),Z2439⟩,⟨⟨Z529,Z3701,Z529,Z529⟩,⟨(R u121 Z1252 121),Z4116,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1988 71),(R u51 Z2655 51)⟩,⟨⟨(R u7 Z695 7),Z3861,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1424 u91 91),Z2185,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z163,Z3337,Z163,Z163⟩,⟨Z898,Z3965,Z898,Z898⟩,(R u128 Z1620 128),Z2365⟩,⟨⟨(R u65 Z409 65),Z3568,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1095 70),Z4045,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1811,Z2488⟩,⟨⟨Z574,Z3735,Z574,Z574⟩,⟨Z1303,Z4138,Z1303,Z1303⟩,(R u120 Z2051 120),(R u54 Z2706 54)⟩,⟨⟨(R u71 Z732 71),Z3883,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,Z2250,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3388,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z976,Z3987,Z976,Z976⟩,(R u1 Z1659 1),Z2387⟩,⟨⟨Z446,Z3599,Z446,Z446⟩,⟨(R u71 Z1146 71),(R Z4078 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1889,Z2541⟩,⟨⟨Z618,Z3780,Z618,Z618⟩,⟨(R u27 Z1334 27),Z4167,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u121 Z2100 121),(R u54 Z2762 54)⟩,⟨⟨Z790,Z3908,Z790,Z790⟩,Z1490,Z2280,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R u120 Z3295 120) 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z840,Z3934,Z840,Z840⟩,Z1528,(R Z2327 u125 125)⟩,⟨⟨(R u71 Z311 71),Z3469,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z4011,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1718,Z2422⟩,⟨⟨(R u27 Z490 27),Z3656,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1216,(R Z4102 u100 100),Z1216,Z1216⟩,(R u70 Z1946 70),(R u51 Z2607 51)⟩,⟨⟨(R u70 Z668 70),Z3824,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1412,Z2156,Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u128 Z3313 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z876,(R Z3953 u32 32),Z876,Z876⟩,Z1564,Z2345⟩,⟨⟨(R u1 Z376 1),Z3515,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4030,Z1057,Z1057⟩,(R u51 Z1760 51),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3708,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1269,Z4122,Z1269,Z1269⟩,(R u71 Z2000 71),Z2662⟩,⟨⟨(R u7 Z703 7),Z3866,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1430,(R (R Z2195 u44 44) u59 59),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3352,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u51 (R u27 Z907 27) 51),Z3973,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u128 Z1629 128),Z2372⟩,⟨⟨Z421,Z3574,Z421,Z421⟩,⟨Z1110,(R Z4050 u32 32),Z1110,Z1110⟩,(R Z1824 u44 44),(R u57 Z2497 57)⟩,⟨⟨Z578,Z3749,Z578,Z578⟩,⟨Z1312,Z4144,Z1312,Z1312⟩,(R u57 Z2070 57),Z2739⟩,⟨⟨Z752,Z3895,Z752,Z752⟩,Z1466,Z2256,(R u128 Z3083 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3413,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z987,(R Z3991 u100 100),Z987,Z987⟩,(R u65 Z1676 65),Z2392⟩,⟨⟨Z453,Z3608,Z453,Z453⟩,⟨(R u71 Z1153 71),Z4082,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1900 u69 69),Z2551⟩,⟨⟨(R Z627 u69 69),Z3786,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u27 Z1345 27) u59 59),(R u121 Z2107 121),(R (R u54 Z2777 54) u56 56)⟩,⟨⟨(R u1 Z798 1),(R Z3914 u32 32),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1502 u32 32),(R Z2300 u61 61),Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3243 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z3919,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1511,Z2306⟩,⟨⟨(R u7 Z293 7),Z3425,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z997,Z3996,Z997,Z997⟩,Z1687,Z2401⟩,⟨⟨Z463,Z3623,Z463,Z463⟩,⟨Z1190,Z4089,Z1190,Z1190⟩,(R u54 (R u6 Z1915 6) 54),Z2571⟩,⟨⟨(R u6 Z641 6),Z3795,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1377 27),Z2126,Z2820⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3300 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z854,Z3940,Z854,Z854⟩,Z1534,Z2332⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3481,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z4016,Z1037,Z1037⟩,(R Z1741 u100 100),Z2430⟩,⟨⟨Z507,Z3666,Z507,Z507⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4108 u100 100),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u7 Z1967 7),(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R u70 Z677 70),Z3837,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,(R Z2166 u122 122),(R u128 (R u120 Z2893 120) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3321,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z886,Z3958,Z886,Z886⟩,(R Z1581 u91 91),Z2357⟩,⟨⟨(R u1 Z386 1),Z3524,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),(R Z4036 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1796 u100 100) u115 115),(R u128 Z2464 128)⟩,⟨⟨Z556,Z3716,Z556,Z556⟩,⟨(R Z1291 u58 58),Z4129,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2011,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z720 71),Z3876,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1451 u61 61),Z2215,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3376,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z949 u91 91) u115 115),Z3978,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u1 Z1647 1),Z2380⟩,⟨⟨Z431,Z3582,Z431,Z431⟩,⟨(R u7 Z1124 7),Z4055,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1875 u5 5),(R u57 Z2506 57)⟩,⟨⟨(R Z601 u5 5),Z3759,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1321 u122 122),Z4151,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2080 57),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z771,Z3901,Z771,Z771⟩,(R Z1478 u125 125),Z2268,(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3255,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z826 65),Z3923,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1516,Z2313⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3434,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z4000,Z1001,Z1001⟩,Z1698,Z2411⟩,⟨⟨Z472,Z3635,Z472,Z472⟩,⟨(R u120 Z1196 120),(R Z4093 u32 32),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u6 Z1923 6),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3811,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1384 27),(R (R Z2141 u44 44) u58 58),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u128 (R u120 Z3304 120) 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z863,Z3944,Z863,Z863⟩,Z1549,Z2336⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3489,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z4021,Z1045,Z1045⟩,(R Z1745 u100 100),Z2434⟩,⟨⟨(R Z526 u91 91),Z3696,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 Z1235 57),Z4113,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1976 7),(R u51 Z2649 51)⟩,⟨⟨(R u7 Z688 7),Z3858,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1421,Z2170,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3331,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z895,Z3962,Z895,Z895⟩,(R Z1586 u91 91),Z2361⟩,⟨⟨(R u65 Z403 65),Z3563,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1086 70),Z4040,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1803,(R u128 Z2477 128)⟩,⟨⟨Z566,Z3722,Z566,Z566⟩,⟨(R Z1295 u58 58),Z4133,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z2035 u56 56),Z2700⟩,⟨⟨(R u71 Z727 71),Z3880,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1455,Z2220,(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3384,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z3982,Z972,Z972⟩,(R u1 Z1655 1),Z2384⟩,⟨⟨Z440,Z3593,Z440,Z440⟩,⟨(R u7 Z1130 7),Z4061,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1883,(R u121 Z2531 121)⟩,⟨⟨Z612,Z3775,Z612,Z612⟩,⟨(R u27 Z1328 27),Z4161,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u121 Z2093 121),(R u54 Z2759 54)⟩,⟨⟨Z784,Z3905,Z784,Z784⟩,Z1486,(R Z2274 u100 100),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3291 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z834 65),Z3929,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1520,(R Z2323 u125 125)⟩,⟨⟨(R u71 Z308 71),Z3443,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1017,Z4006,Z1017,Z1017⟩,Z1710,Z2419⟩,⟨⟨(R u27 Z480 27),Z3652,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u120 Z1204 120),(R Z4099 u32 32),(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u70 Z1938 70),(R u51 Z2597 51)⟩,⟨⟨(R u70 Z661 70),Z3818,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1391,Z2148,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u128 (R u120 Z3308 120) 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z872,Z3948,Z872,Z872⟩,(R Z1558 u32 32),Z2341⟩,⟨⟨Z368,Z3509,Z368,Z368⟩,⟨(R Z1054 u69 69),Z4025,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1751,Z2444⟩,⟨⟨Z532,Z3703,Z532,Z532⟩,⟨(R u121 Z1260 121),Z4118,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1993 71),(R u51 Z2656 51)⟩,⟨⟨(R u7 Z697 7),Z3862,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1425 u91 91),(R (R Z2191 u44 44) u59 59),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3339,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u27 Z900 27),Z3966,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u128 Z1623 128),Z2366⟩,⟨⟨(R u65 Z411 65),Z3569,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1097 70),Z4046,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1820 u44 44),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z575,Z3737,Z575,Z575⟩,⟨Z1306,Z4139,Z1306,Z1306⟩,(R Z2059 u100 100),(R u54 Z2707 54)⟩,⟨⟨Z735,Z3884,Z735,Z735⟩,Z1460,Z2252,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3390,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z977,Z3988,Z977,Z977⟩,Z1661,Z2388⟩,⟨⟨Z448,Z3602,Z448,Z448⟩,⟨(R u71 Z1148 71),Z4079,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1890,Z2545⟩,⟨⟨Z619,Z3782,Z619,Z619⟩,(R u27 Z1336 27),(R u121 Z2102 121),(R u54 Z2770 54)⟩,⟨⟨Z791,Z3911,Z791,Z791⟩,Z1491,Z2283,(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3296 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,Z3935,Z845,Z845⟩,Z1529,(R Z2328 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3470,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1028 u5 5),Z4012,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1724,Z2424⟩,⟨⟨(R u27 Z493 27),Z3658,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4103 u100 100),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1949 70),(R u51 Z2610 51)⟩,⟨⟨(R u70 Z670 70),Z3825,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1413,Z2158,(R Z2858 u115 115)⟩⟩,⟨⟨⟨Z88,Z3317,Z88,Z88⟩,⟨Z878,(R Z3954 u32 32),Z878,Z878⟩,Z1569,Z2346⟩,⟨⟨(R u1 Z377 1),Z3517,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1063 6),Z4031,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u51 Z1763 51),(R Z2459 u64 64)⟩,⟨⟨(R Z551 u44 44),Z3710,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1274,Z4123,Z1274,Z1274⟩,(R u71 Z2002 71),Z2663⟩,⟨⟨(R u7 Z704 7),Z3868,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1431,(R Z2196 u59 59),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3353,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u51 (R u27 Z913 27) 51),Z3974,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u128 Z1632 128),Z2374⟩,⟨⟨Z424,Z3575,Z424,Z424⟩,⟨(R u7 Z1116 7),(R Z4051 u100 100),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1825 u44 44),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z579,Z3755,Z579,Z579⟩,⟨(R Z1317 u122 122),Z4145,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u57 Z2072 57),Z2742⟩,⟨⟨(R Z760 u32 32),Z3896,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1468,Z2259,(R u128 Z3084 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3415,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z990,(R Z3992 u100 100),Z990,Z990⟩,(R u65 Z1679 65),Z2394⟩,⟨⟨Z454,Z3611,Z454,Z454⟩,⟨(R u71 Z1155 71),Z4083,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1901 u69 69),(R u54 Z2553 54)⟩,⟨⟨(R Z628 u69 69),Z3787,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u27 Z1346 27) u59 59),(R u121 Z2109 121),Z2806⟩,⟨⟨(R u1 Z800 1),(R Z3915 u100 100),(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1505 u32 32),(R Z2301 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 Z3244 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z814,Z3920,Z814,Z814⟩,Z1512,Z2307⟩,⟨⟨(R u7 Z295 7),Z3427,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z3997,Z998,Z998⟩,Z1693,Z2404⟩,⟨⟨Z466,Z3629,Z466,Z466⟩,⟨Z1191,(R (R Z4090 u32 32) u100 100),Z1191,Z1191⟩,(R u6 Z1918 6),Z2577⟩,⟨⟨(R u6 Z642 6),Z3803,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1378 27),Z2135,Z2821⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 (R u120 Z3301 120) 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z856,Z3941,Z856,Z856⟩,(R u27 Z1545 27),Z2333⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3483,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z4018,Z1039,Z1039⟩,(R Z1742 u100 100),Z2431⟩,⟨⟨(R Z521 u91 91),Z3670,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4110 u100 100),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u7 Z1968 7),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨(R u70 Z679 70),Z3839,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1418,(R Z2167 u122 122),(R u128 (R u120 Z2894 120) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3323,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z889,Z3959,Z889,Z889⟩,(R Z1582 u91 91),Z2358⟩,⟨⟨Z391,Z3545,Z391,Z391⟩,⟨(R u6 Z1074 6),Z4037,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1797 u100 100) u115 115),Z2465⟩,⟨⟨Z557,Z3718,Z557,Z557⟩,⟨(R Z1292 u58 58),Z4130,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2016,Z2688⟩,⟨⟨(R u71 Z721 71),Z3877,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1452 u61 61),Z2217,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3378,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z3979,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u1 Z1649 1),Z2381⟩,⟨⟨Z433,Z3586,Z433,Z433⟩,⟨(R u7 Z1126 7),Z4056,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1876 u5 5),(R u121 Z2519 121)⟩,⟨⟨(R Z602 u5 5),Z3760,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u27 Z1323 27),Z4152,(R u27 Z1323 27),(R u27 Z1323 27)⟩,(R u57 Z2081 57),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z772,Z3902,Z772,Z772⟩,(R Z1479 u125 125),(R Z2270 u100 100),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3256,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z828 65),Z3924,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1517,Z2315⟩,⟨⟨(R u71 Z301 71),Z3437,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4001,Z1002,Z1002⟩,Z1701,Z2412⟩,⟨⟨Z474,Z3641,Z474,Z474⟩,⟨(R u120 Z1198 120),(R Z4094 u32 32),(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u54 (R u6 Z1924 6) 54),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3813,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1385 27),(R Z2142 u58 58),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u128 (R u120 Z3305 120) 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z866,Z3945,Z866,Z866⟩,Z1550,Z2337⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3491,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z4022,Z1048,Z1048⟩,Z1746,Z2435⟩,⟨⟨Z527,Z3697,Z527,Z527⟩,⟨(R u121 Z1249 121),Z4114,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1977 7),(R u51 Z2650 51)⟩,⟨⟨(R u7 Z691 7),Z3859,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1422 u91 91),Z2181,(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨⟨Z161,Z3333,Z161,Z161⟩,⟨Z896,Z3963,Z896,Z896⟩,Z1614,Z2362⟩,⟨⟨(R u65 Z405 65),Z3564,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1089 70),Z4041,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1805,(R u128 Z2480 128)⟩,⟨⟨Z568,Z3724,Z568,Z568⟩,⟨Z1297,Z4135,Z1297,Z1297⟩,(R u120 Z2040 120),(R u54 Z2703 54)⟩,⟨⟨(R u71 Z729 71),Z3881,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1456,Z2221,Z3052⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3385,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,Z3983,Z973,Z973⟩,(R u1 Z1656 1),Z2385⟩,⟨⟨Z442,Z3596,Z442,Z442⟩,⟨(R u71 Z1139 71),Z4062,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1884,(R u121 Z2532 121)⟩,⟨⟨Z613,Z3776,Z613,Z613⟩,⟨(R u27 Z1330 27),Z4165,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u121 Z2096 121),(R u54 Z2760 54)⟩,⟨⟨Z787,Z3906,Z787,Z787⟩,Z1487,(R Z2275 u100 100),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u120 Z3292 120) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z835 65),Z3930,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1525,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z309 71),Z3445,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1022,Z4009,Z1022,Z1022⟩,Z1715,Z2420⟩,⟨⟨Z481,Z3653,Z481,Z481⟩,⟨(R u120 Z1207 120),(R Z4100 u32 32),(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u70 Z1940 70),(R u51 Z2601 51)⟩,⟨⟨(R u70 Z664 70),Z3821,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,Z2150,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u128 Z3309 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z873,Z3951,Z873,Z873⟩,Z1562,Z2342⟩,⟨⟨(R u1 Z370 1),Z3510,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1055 u69 69),Z4027,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u51 Z1752 51),Z2450⟩,⟨⟨Z533,Z3706,Z533,Z533⟩,⟨(R u121 Z1261 121),Z4120,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1997 71),(R u51 Z2657 51)⟩,⟨⟨(R u7 Z700 7),Z3863,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1426 u91 91),(R (R Z2193 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3341,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u51 Z902 51),Z3969,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u128 Z1626 128),Z2367⟩,⟨⟨(R u65 Z412 65),Z3570,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1100 70),Z4047,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1821 u44 44),(R u57 Z2493 57)⟩,⟨⟨Z576,Z3739,Z576,Z576⟩,⟨Z1307,Z4140,Z1307,Z1307⟩,Z2064,Z2713⟩,⟨⟨Z739,Z3885,Z739,Z739⟩,Z1462,Z2253,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3410,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,(R Z3989 u32 32),Z981,Z981⟩,(R u65 Z1670 65),Z2389⟩,⟨⟨Z450,Z3603,Z450,Z450⟩,⟨(R u71 Z1150 71),Z4080,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1892,(R u54 Z2547 54)⟩,⟨⟨Z622,Z3783,Z622,Z622⟩,(R u27 Z1339 27),(R u121 Z2104 121),(R u54 Z2771 54)⟩,⟨⟨Z792,Z3912,Z792,Z792⟩,Z1499,(R Z2297 u61 61),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3297 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z846,Z3936,Z846,Z846⟩,Z1530,Z2329⟩,⟨⟨(R u71 Z313 71),Z3472,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z4013,Z1032,Z1032⟩,Z1725,Z2425⟩,⟨⟨Z496,Z3661,Z496,Z496⟩,⟨(R u57 Z1223 57),(R Z4104 u100 100),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1952 u118 118),(R u51 Z2613 51)⟩,⟨⟨(R u70 Z673 70),Z3830,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1414,Z2161,(R u128 (R u120 Z2890 120) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,(R Z3955 u100 100),Z880,Z880⟩,Z1570,Z2348⟩,⟨⟨(R u1 Z379 1),Z3519,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1065 6),Z4032,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1768,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3712,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1275,Z4124,Z1275,Z1275⟩,(R u71 Z2003 71),Z2667⟩,⟨⟨(R u7 Z706 7),Z3873,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1434,Z2202,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3372,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u51 (R u27 Z916 27) 51),Z3975,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1634,Z2376⟩,⟨⟨Z425,Z3577,Z425,Z425⟩,⟨(R u7 Z1118 7),Z4052,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z580,Z3756,Z580,Z580⟩,⟨(R Z1318 u122 122),Z4146,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u57 Z2074 57),Z2745⟩,⟨⟨(R Z763 u32 32),Z3897,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1471,Z2261,(R u128 Z3085 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3417,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z3993,Z992,Z992⟩,(R u65 Z1682 65),Z2396⟩,⟨⟨Z457,Z3613,Z457,Z457⟩,⟨(R u71 Z1156 71),Z4085,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1905,(R u54 Z2554 54)⟩,⟨⟨Z633,Z3789,Z633,Z633⟩,(R (R u27 Z1347 27) u59 59),Z2117,(R u51 Z2817 51)⟩,⟨⟨(R u1 Z802 1),(R Z3916 u100 100),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1508,(R Z2302 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3245 128),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z821 65),Z3921,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,Z2309⟩,⟨⟨(R u7 Z296 7),Z3432,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z3998,Z999,Z999⟩,Z1695,Z2409⟩,⟨⟨Z468,Z3632,Z468,Z468⟩,⟨(R u120 Z1193 120),(R Z4091 u32 32),(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1920 6),Z2583⟩,⟨⟨(R u6 Z644 6),Z3806,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1379 27),(R (R Z2138 u44 44) u58 58),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 Z3302 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z858,Z3942,Z858,Z858⟩,(R u27 Z1546 27),Z2334⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3486,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,(R Z4019 u32 32),Z1041,Z1041⟩,(R Z1743 u100 100),Z2432⟩,⟨⟨(R Z524 u91 91),Z3689,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4111 u100 100),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u7 Z1973 7),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z682,Z3840,Z682,Z682⟩,Z1419,(R Z2168 u122 122),(R u128 (R u120 Z2902 120) 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3327,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z3960,Z892,Z892⟩,(R Z1583 u91 91),Z2359⟩,⟨⟨(R u65 Z396 65),Z3546,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4038,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1800,(R u128 Z2467 128)⟩,⟨⟨Z560,Z3719,Z560,Z560⟩,⟨(R Z1293 u58 58),Z4131,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2022,(R u120 Z2691 120)⟩,⟨⟨(R u71 Z723 71),Z3878,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1453 u61 61),Z2218,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3380,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3980,Z951,Z951⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨Z434,Z3589,Z434,Z434⟩,⟨(R u7 Z1127 7),Z4058,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1880,(R u121 Z2522 121)⟩,⟨⟨Z609,Z3762,Z609,Z609⟩,⟨(R u27 Z1325 27),Z4159,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u57 Z2083 57),(R Z2752 u125 125)⟩,⟨⟨Z777,Z3903,Z777,Z777⟩,(R Z1480 u125 125),(R Z2271 u100 100),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3257,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3925,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,Z2317⟩,⟨⟨(R u71 Z302 71),Z3439,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4002,Z1003,Z1003⟩,Z1704,Z2414⟩,⟨⟨(R u27 Z477 27),Z3645,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1200,(R Z4095 u32 32),Z1200,Z1200⟩,(R u54 (R u6 Z1925 6) 54),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3816,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,(R (R Z2143 u44 44) u58 58),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 Z3306 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z868,Z3946,Z868,Z868⟩,(R u27 Z1552 27),Z2339⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3495,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z4023,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1748,Z2437⟩,⟨⟨Z528,Z3699,Z528,Z528⟩,⟨(R u121 Z1251 121),Z4115,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1978 7),(R u51 Z2651 51)⟩,⟨⟨(R u7 Z694 7),Z3860,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1423 u91 91),Z2183,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z162,Z3335,Z162,Z162⟩,⟨Z897,Z3964,Z897,Z897⟩,(R u128 Z1617 128),Z2363⟩,⟨⟨(R u65 Z408 65),Z3566,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1091 70),Z4043,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1806,Z2483⟩,⟨⟨Z569,Z3733,Z569,Z569⟩,⟨Z1298,Z4137,Z1298,Z1298⟩,(R u120 Z2045 120),(R u54 Z2704 54)⟩,⟨⟨(R u71 Z730 71),Z3882,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,Z2222,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3386,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z975,Z3984,Z975,Z975⟩,(R u1 Z1658 1),Z2386⟩,⟨⟨Z443,Z3598,Z443,Z443⟩,⟨(R u71 Z1144 71),(R Z4077 u32 32),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1886,(R Z2537 u115 115)⟩,⟨⟨Z616,Z3778,Z616,Z616⟩,⟨(R u27 Z1333 27),Z4166,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u121 Z2098 121),(R u54 Z2761 54)⟩,⟨⟨Z789,Z3907,Z789,Z789⟩,Z1488,Z2276,(R u54 Z3178 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3294 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z837 65),Z3933,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1526,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z310 71),Z3446,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1025 u5 5),Z4010,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1716,Z2421⟩,⟨⟨(R u27 Z484 27),Z3654,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1210,(R Z4101 u32 32),Z1210,Z1210⟩,(R u70 Z1944 70),(R u51 Z2606 51)⟩,⟨⟨(R u70 Z667 70),Z3823,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1401 u32 32),Z2154,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u128 (R u120 Z3310 120) 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z875,Z3952,Z875,Z875⟩,Z1563,Z2343⟩,⟨⟨(R u1 Z373 1),Z3512,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z4029,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u51 Z1754 51),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z538,Z3707,Z538,Z538⟩,⟨(R Z1263 u91 91),Z4121,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u71 Z1999 71),Z2661⟩,⟨⟨(R u7 Z701 7),Z3864,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1428,(R (R Z2194 u44 44) u59 59),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3351,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u51 Z905 51),Z3970,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1627,Z2368⟩,⟨⟨Z417,Z3572,Z417,Z417⟩,⟨(R Z1105 u118 118),Z4049,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R Z1823 u44 44),(R u57 Z2496 57)⟩,⟨⟨Z577,Z3746,Z577,Z577⟩,⟨Z1309,Z4142,Z1309,Z1309⟩,(R u57 Z2067 57),(R Z2726 u61 61)⟩,⟨⟨Z746,Z3886,Z746,Z746⟩,Z1465,Z2255,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3412,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,(R Z3990 u32 32),Z986,Z986⟩,(R u65 Z1673 65),Z2390⟩,⟨⟨Z451,Z3606,Z451,Z451⟩,⟨(R u71 Z1152 71),Z4081,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1895,(R u54 Z2548 54)⟩,⟨⟨Z625,Z3784,Z625,Z625⟩,(R (R u27 Z1344 27) u59 59),(R u121 Z2106 121),(R (R u54 Z2776 54) u56 56)⟩,⟨⟨(R u1 Z795 1),(R Z3913 u32 32),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,(R Z2299 u61 61),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u120 Z3298 120) 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3937,Z847,Z847⟩,Z1531,Z2330⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3477,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z4014,Z1034,Z1034⟩,Z1727,Z2427⟩,⟨⟨Z501,Z3663,Z501,Z501⟩,⟨(R u57 Z1225 57),(R Z4105 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1958,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3833,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,(R Z2164 u122 122),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,(R Z3956 u100 100),Z882,Z882⟩,Z1575,Z2351⟩,⟨⟨(R u1 Z383 1),Z3521,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4034,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1783,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3713,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1277,Z4125,Z1277,Z1277⟩,(R u71 Z2004 71),(R Z2673 u56 56)⟩,⟨⟨(R u71 Z714 71),Z3874,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1449,Z2203,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3373,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z925,Z3976,Z925,Z925⟩,Z1640,Z2378⟩,⟨⟨Z427,Z3578,Z427,Z427⟩,⟨(R u7 Z1120 7),Z4053,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1866,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z590,Z3757,Z590,Z590⟩,⟨(R Z1319 u122 122),Z4148,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u57 Z2076 57),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z768,Z3899,Z768,Z768⟩,(R Z1476 u125 125),Z2262,Z3086⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3422,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,Z3994,Z993,Z993⟩,(R u65 Z1684 65),Z2398⟩,⟨⟨Z459,Z3620,Z459,Z459⟩,⟨Z1158,Z4087,Z1158,Z1158⟩,(R u6 Z1909 6),(R Z2565 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3791,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u27 Z1348 27) u59 59),Z2122,(R u51 Z2818 51)⟩,⟨⟨(R u1 Z804 1),Z3917,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1509,Z2303,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
