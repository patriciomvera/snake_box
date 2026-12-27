import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2458643 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211529) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 10201735192) (lf 55528894308389) (lf 55528894308389)) (lf 46734143692867) (lf 9298167940976811344076)) (node (node (lf 385031) (lf 3309873) (lf 385031) (lf 385031)) (node (lf 129204361715875) (lf 128654940913716) (lf 129204361715875) (lf 129204361715875)) (lf 128106595131529) (lf 141302345474265)) (node (node (lf 10256777031044682629126) (lf 3391835) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11363464594523139899412) (lf 16644915306) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 53331750395977) (lf 16712016041)) (node (node (lf 12684861595) (lf 1105925) (lf 12684861595) (lf 12684861595)) (lf 12685107373) (lf 136903762043081) (lf 136904835801273))) (node (node (node (lf 1597587) (lf 3195157) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 15033573472) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 125907840344261) (lf 52232909938767)) (node (node (lf 401425) (lf 3522875) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 117661166649416) (lf 1433647) (lf 1433647)) (lf 120410416455883) (lf 6913024035)) (node (node (lf 31337759301641) (lf 3375461) (lf 31337759301641) (lf 31337759301641)) (lf 1515577) (lf 6107619411) (lf 7181475917)) (node (node (lf 6375596059) (lf 14362386518) (lf 6375596059) (lf 6375596059)) (lf 1432179320012783646) (lf 9150593986187843141784) (lf 1794235))) (node (node (node (lf 1122439) (lf 3277083) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 109961363914776) (lf 15503581351) (lf 15503581351)) (lf 56630687948871) (lf 140202833862815)) (node (node (lf 10134659219) (lf 3408201) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 138552693194836) (lf 16040452267) (lf 16040452267)) (lf 761933) (lf 1892455)) (node (node (lf 7969822190145161576584) (lf 3309933) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16711622837) (lf 121510599237781) (lf 69826438291503)) (node (node (lf 1318945) (lf 17046741118) (lf 1318945) (lf 1318945)) (lf 12819341473) (lf 53332555817045) (lf 1153061708313116862))) (node (node (node (lf 630789) (lf 3260711) (lf 630789) (lf 630789)) (node (lf 101716705222821) (lf 119858042454056) (lf 101716705222821) (lf 101716705222821)) (lf 8486466157489704943750) (lf 1585320401457348688)) (node (node (lf 117108257235091) (lf 3162451) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187603) (lf 139652607492186) (lf 3557187603) (lf 3557187603)) (lf 7449731143) (lf 136904835916005)) (node (node (lf 837756402579759250) (lf 3219847) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051498) (lf 12617996332616565440534) (lf 16040927409)) (node (node (lf 2886000675) (lf 14630469639) (lf 2886000675) (lf 2886000675)) (lf 1153025970560958624) (lf 105180088500219139439820828) (lf 2105569)))) (node (node (node (node (lf 548871) (lf 3244301) (lf 548871) (lf 548871)) (node (lf 125905424130211) (lf 12080783412) (lf 125905424130211) (lf 125905424130211)) (lf 46734412161093) (lf 9298154428528259072156)) (node (node (lf 1302673) (lf 3473717) (lf 1302673) (lf 1302673)) (node (lf 1053944579064422562) (lf 109963645616186) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7969930299079227113608) (lf 9445746397716005191888)) (node (node (lf 14429659287) (lf 3178845) (lf 14429659287) (lf 14429659287)) (node (lf 103366442524820) (lf 17047683198) (lf 103366442524820) (lf 103366442524820)) (lf 14027448525) (lf 1925227)) (node (node (lf 14832378013) (lf 10201636888) (lf 14832378013) (lf 14832378013)) (lf 103916399665309) (lf 136904298930389) (lf 136904768684216))) (node (node (node (lf 73733) (lf 3211543) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 15436226662) (lf 56628003282983) (lf 56628003282983)) (lf 8412634141899923931268) (lf 69825364451359)) (node (node (lf 1450129) (lf 3309887) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 126457259802696) (lf 7449485359) (lf 7449485359)) (lf 120410416439491) (lf 1876069)) (node (node (lf 10330428900450345598996) (lf 3506533) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1515701) (lf 6107586579) (lf 8389435469)) (node (node (lf 86441664369572614550798358) (lf 15033475168) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819325087) (lf 51133398278171) (lf 208915598639164))) (node (node (node (lf 40134926082057) (lf 3211553) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174537) (lf 123155503644696) (lf 31338833174537) (lf 31338833174537)) (lf 118210990497987) (lf 140202699579599)) (node (node (lf 1220629) (lf 3539273) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 125358687682646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432133) (lf 1612349146651181094)) (node (node (lf 32437673615379) (lf 3309935) (lf 32437673615379) (lf 32437673615379)) (lf 12416524441) (lf 120960776315028) (lf 16040943791)) (node (node (lf 10625756950164884652048) (lf 10201653272) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 17248542905) (lf 51133398294605) (lf 17249067233))) (node (node (node (lf 1286289) (lf 3424553) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123400) (lf 128654135607336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 44535120437257) (lf 1585320401457250336)) (node (node (lf 99516339658901) (lf 3391829) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538930286643) (lf 16644833376) (lf 33538930286643) (lf 33538930286643)) (lf 14027448519) (lf 15638257865)) (node (node (lf 2214830107) (lf 3441021) (lf 2214830107) (lf 2214830107)) (lf 11584834533905444192282) (lf 122609976533143) (lf 15638077617)) (node (node (lf 6644129827) (lf 15301927012) (lf 6644129827) (lf 6644129827)) (lf 5570601027) (lf 139103322218715) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 13422960712) (lf 99517413531813) (lf 99517413531813)) (lf 97926681079912863791333380) (lf 53332690034767)) (node (node (lf 1433735) (lf 3211577) (lf 1433735) (lf 1433735)) (node (lf 401453) (lf 123157785346106) (lf 401453) (lf 401453)) (lf 8560262142083443753096) (lf 9445746397715736690848)) (node (node (lf 14429708439) (lf 3318163) (lf 14429708439) (lf 14429708439)) (lf 12819308695) (lf 14027432137) (lf 7181459531)) (node (node (lf 8117414157133615939732) (lf 12080685108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16980091053) (lf 136903762026649) (lf 2072811))) (node (node (node (lf 1122437) (lf 3408153) (lf 1122437) (lf 1122437)) (node (lf 11342766243) (lf 2031761) (lf 11342766243) (lf 11342766243)) (lf 1630279) (lf 123710025195735)) (node (node (lf 1812111379) (lf 3490115) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 139651399532616) (lf 4228243495) (lf 4228243495)) (lf 1679437) (lf 6778560549)) (node (node (lf 101715094462613) (lf 3424615) (lf 101715094462613) (lf 101715094462613)) (lf 1515689) (lf 51132995624981) (lf 1639378440795291692)) (node (node (lf 14966595743) (lf 15436128358) (lf 14966595743) (lf 14966595743)) (lf 17114325167) (lf 12765570287955625000986) (lf 69826438225983))) (node (node (node (lf 6198790635083801870468) (lf 3391779) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920688686960707141640) (lf 16644243480) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 127008023060679) (lf 9371954918371161129118)) (node (node (lf 29139004497941) (lf 3260747) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702697) (lf 138552827412566) (lf 11879702697) (lf 11879702697)) (lf 1695823) (lf 13208364209366475784230)) (node (node (lf 10404368998033204142098) (lf 3391859) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 52232641470535) (lf 17114718415)) (node (node (lf 15100813471) (lf 12080701492) (lf 15100813471) (lf 15100813471)) (lf 17248526521) (lf 68725718605853) (lf 141304224751841))) (node (node (node (lf 1417373) (lf 3162411) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 102266661453876) (lf 58827831894059) (lf 58827831894059)) (lf 1477220814650114056) (lf 141302345490653)) (node (node (lf 6641530511650192507012) (lf 3539285) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 33538661834773) (lf 128658162139236) (lf 33538661834773) (lf 33538661834773)) (lf 14966972619) (lf 128108608430249)) (node (node (lf 2214830101) (lf 3359103) (lf 2214830101) (lf 2214830101)) (lf 33539064504349) (lf 122060220711062) (lf 140753461969072)) (node (node (lf 11476983971) (lf 15704580202) (lf 11476983971) (lf 11476983971)) (lf 6644359235) (lf 121510733455517) (lf 3326211)))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 14362484822) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 117111747289283) (lf 69825498701911)) (node (node (lf 1695919) (lf 3391803) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 16644522042) (lf 11879686309) (lf 11879686309)) (lf 58829979607107) (lf 6778806339)) (node (node (lf 13745439023113) (lf 3440993) (lf 13745439023113) (lf 13745439023113)) (lf 12752191638) (lf 5839167571) (lf 61030076801067)) (node (node (lf 4228128799) (lf 13422862408) (lf 4228128799) (lf 4228128799)) (lf 9298010295745849426076) (lf 136903761928345) (lf 2089179))) (node (node (node (lf 73735) (lf 3522841) (lf 73735) (lf 73735)) (node (lf 15503532199) (lf 17046839422) (lf 15503532199) (lf 15503532199)) (lf 47834058006599) (lf 123710025162959)) (node (node (lf 3422740499) (lf 3162439) (lf 3422740499) (lf 3422740499)) (node (lf 11879702695) (lf 125358553464916) (lf 11879702695) (lf 11879702695)) (lf 5436448837) (lf 15571132580)) (node (node (lf 119309428007061) (lf 3391851) (lf 119309428007061) (lf 119309428007061)) (lf 16711622825) (lf 1531270608053633044) (lf 61030076833839)) (node (node (lf 12819095703) (lf 2031749) (lf 12819095703) (lf 12819095703)) (lf 17114325179) (lf 14967087323) (lf 1720444884026638398))) (node (node (node (lf 368657) (lf 3309861) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 102265856147496) (lf 97318121824421) (lf 97318121824421)) (lf 127008023109831) (lf 53332690051153)) (node (node (lf 83417800140907063963435012) (lf 3178833) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450157) (lf 126458467762266) (lf 1450157) (lf 1450157)) (lf 7449747535) (lf 127558852591782)) (node (node (lf 102814874558611) (lf 3539315) (lf 102814874558611) (lf 102814874558611)) (lf 33539064422427) (lf 12617996332616565440534) (lf 140203773452463)) (node (node (lf 8264866511433774596240) (lf 14227767303) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295642878112) (lf 68725987057741) (lf 17249050849))) (node (node (node (lf 253969) (lf 3309867) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 119858847760436) (lf 102816082665643) (lf 102816082665643)) (lf 128106595147973) (lf 141302345490641)) (node (node (lf 1237015) (lf 3473751) (lf 1237015) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 128658296356966) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16040845519) (lf 136904835899593)) (node (node (lf 6241361941) (lf 3473791) (lf 6241361941) (lf 6241361941)) (lf 68723570810925) (lf 119311441764505) (lf 811059)) (node (node (lf 55528088969251) (lf 16912539772) (lf 55528088969251) (lf 55528088969251)) (lf 13624713411) (lf 139103322218701) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3227913) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 11274616849) (lf 55528894341157) (lf 55528894341157)) (lf 55530236715075) (lf 8265136760400524181660)) (node (node (lf 385055) (lf 3375413) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 16644472884) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107668971721) (lf 123709890961569)) (node (node (lf 10268893331) (lf 3440987) (lf 10268893331) (lf 10268893331)) (node (lf 11363464596172608667668) (lf 138554169589866) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12396576851988690042896) (lf 15638012073)) (node (node (lf 14832345243) (lf 139269) (lf 14832345243) (lf 14832345243)) (lf 12685107357) (lf 119311441666201) (lf 140754200363224))) (node (node (node (lf 1597603) (lf 3227925) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 15301640209) (lf 1368103) (lf 1368103)) (lf 125908377215173) (lf 69825364451415)) (node (node (lf 663569) (lf 3277117) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 119860189937736) (lf 3288719403) (lf 3288719403)) (lf 129206509478091) (lf 7181459523)) (node (node (lf 18143619751945) (lf 3391845) (lf 18143619751945) (lf 18143619751945)) (lf 31339638497305) (lf 5839151171) (lf 7181475885)) (node (node (lf 4228112407) (lf 14630469637) (lf 4228112407) (lf 4228112407)) (lf 1432213954964602910) (lf 9150593986187708924056) (lf 1144052859522465978))) (node (node (node (lf 1237127) (lf 3522845) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 116558433779736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 98530627489893313900199942) (lf 122610245099727)) (node (node (lf 10403094675) (lf 3424585) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 139652204838996) (lf 12819226791) (lf 12819226791)) (lf 14027432139) (lf 61029808365639)) (node (node (lf 7969822190145161560200) (lf 3342701) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973658265) (lf 119311307415701) (lf 13503516619794991923246)) (node (node (lf 53328528793625) (lf 139271) (lf 53328528793625) (lf 53328528793625)) (lf 17248542909) (lf 53332555817037) (lf 17249067257))) (node (node (node (lf 368669) (lf 3309863) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 123156577386536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1646665) (lf 12986944728738600452128)) (node (node (lf 99516339626131) (lf 3227987) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959840803) (lf 125359358771296) (lf 3959840803) (lf 3959840803)) (lf 7449862223) (lf 128108608659657)) (node (node (lf 981871590655615122) (lf 3375485) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051482) (lf 122610110881991) (lf 16040730801)) (node (node (lf 3422871587) (lf 14630838362) (lf 3422871587) (lf 3422871587)) (lf 1153024871049330848) (lf 105181121517887267174711324) (lf 3162371)))) (node (node (node (node (lf 286739) (lf 3260685) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 12482723857) (lf 99517413499043) (lf 99517413499043)) (lf 55530505183301) (lf 9298167940976408625308)) (node (node (lf 1433745) (lf 3506485) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 116560715481146) (lf 1417261) (lf 1417261)) (lf 8560226109437932765320) (lf 8302034753247350751392)) (node (node (lf 10671546515) (lf 3195229) (lf 10671546515) (lf 10671546515)) (node (lf 101167217803412) (lf 139654889193596) (lf 101167217803412) (lf 101167217803412)) (lf 14027448521) (lf 7449960547)) (node (node (lf 12684861589) (lf 11274616837) (lf 12684861589) (lf 12684861589)) (lf 12685058221) (lf 123709622493337) (lf 1153058409375531192))) (node (node (node (lf 172037) (lf 3227927) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 15704342545) (lf 56628003266595) (lf 56628003266595)) (lf 8412670170696942895236) (lf 69825364418639)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 128656283091016) (lf 3154468903) (lf 3154468903)) (lf 129206509461699) (lf 6778806341)) (node (node (lf 10330428896601853558792) (lf 3539301) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12416622761) (lf 102157552558725185994768402) (lf 8389435437)) (node (node (lf 10805829787) (lf 15301640197) (lf 10805829787) (lf 10805829787)) (lf 1564847) (lf 52232909905947) (lf 16980353213))) (node (node (node (lf 79791760533807327459983364) (lf 3277089) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833158153) (lf 125354526933016) (lf 31338833158153) (lf 31338833158153)) (lf 127007083520195) (lf 140202699579551)) (node (node (lf 29138736029715) (lf 3162443) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 126458199326806) (lf 1450033) (lf 1450033)) (lf 14832771277) (lf 13208364209366475784230)) (node (node (lf 50031738740763) (lf 3342703) (lf 50031738740763) (lf 50031738740763)) (lf 16711622825) (lf 118761551593620) (lf 17114718439)) (node (node (lf 10805829789) (lf 11274616839) (lf 10805829789) (lf 10805829789)) (lf 12819243169) (lf 68725718605909) (lf 2105599))) (node (node (node (lf 1417361) (lf 3457321) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034107016) (lf 16644374568) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1477224663142154308) (lf 1585320401323032608)) (node (node (lf 117108525703317) (lf 3424597) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638579237) (lf 138553498501216) (lf 31339638579237) (lf 31339638579237)) (lf 14966989007) (lf 15638257833)) (node (node (lf 1946378261) (lf 3473789) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 122060287959238) (lf 140753462165712)) (node (node (lf 87650737709102135901454371) (lf 15435874311) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 6644342851) (lf 123709890977949) (lf 3227907)))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 14227767313) (lf 125905692598437) (lf 125905692598437)) (lf 112713432342723) (lf 69825498701915)) (node (node (lf 1695879) (lf 3227961) (lf 1695879) (lf 1695879)) (node (lf 368677) (lf 125356808634426) (lf 368677) (lf 368677)) (lf 1663051) (lf 9445746396616225063072)) (node (node (lf 7895918115861830975622) (lf 3342687) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416508055) (lf 15101206733) (lf 7181459499)) (node (node (lf 1302559) (lf 12482723845) (lf 1302559) (lf 1302559)) (lf 16980091037) (lf 136904298930377) (lf 2072795))) (node (node (node (lf 1220741) (lf 3424537) (lf 1220741) (lf 1220741)) (node (lf 127004935774371) (lf 16912449553) (lf 127004935774371) (lf 127004935774371)) (lf 43435608825923) (lf 123710025195727)) (node (node (lf 3422724115) (lf 3178821) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 117661971955796) (lf 7449468967) (lf 7449468967)) (lf 5436448843) (lf 1603336999258325028)) (node (node (lf 119307280507029) (lf 3457383) (lf 119307280507029) (lf 119307280507029)) (lf 1515673) (lf 46734814781461) (lf 1957999)) (node (node (lf 10671579287) (lf 15704342533) (lf 10671579287) (lf 10671579287)) (lf 17114325151) (lf 12765570287955624935450) (lf 210015244632158))) (node (node (node (lf 7379382255801213173892) (lf 3424547) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724715757726105608) (lf 138548666662936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 118211393151171) (lf 9371954918370892693662)) (node (node (lf 46731190542357) (lf 3342667) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702697) (lf 139652339056726) (lf 11879702697) (lf 11879702697)) (lf 5436465227) (lf 131407277777063)) (node (node (lf 87421711769747) (lf 3424627) (lf 87421711769747) (lf 87421711769747)) (lf 34638710399019) (lf 52232641470487) (lf 17114718383)) (node (node (lf 10805813401) (lf 12482723847) (lf 10805813401) (lf 10805813401)) (lf 12685025441) (lf 53332555767885) (lf 17249050873))) (node (node (node (lf 1679517) (lf 3195179) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 109963242962996) (lf 58827831861283) (lf 58827831861283)) (lf 1477224663142154248) (lf 123710025212065)) (node (node (lf 7822122132367603810436) (lf 3359063) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 29140480991253) (lf 16644866148) (lf 29140480991253) (lf 29140480991253)) (lf 16040714443) (lf 16712016101)) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (lf 68723570860085) (lf 123709622509781) (lf 1153052362061512880)) (node (node (lf 93469629776035) (lf 2031623) (lf 93469629776035) (lf 93469629776035)) (lf 6644392003) (lf 123709890928845) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3326223) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 14630469649) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125907840311491) (lf 53332690001951)) (node (node (lf 927837191354318982) (lf 3440955) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 138550948364346) (lf 12685025453) (lf 12685025453)) (lf 12175256455500821782594) (lf 6778806307)) (node (node (lf 31337759301653) (lf 3490145) (lf 31337759301653) (lf 31337759301653)) (lf 12349390998) (lf 6107603027) (lf 13355938164155175485482)) (node (node (lf 6375612447) (lf 14227767301) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 9150593986187843240136) (lf 2089147))) (node (node (node (lf 188423) (lf 3162395) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 92369177608216) (lf 11745419427) (lf 11745419427)) (lf 56630151028807) (lf 140202833862871)) (node (node (lf 5570224147) (lf 3211591) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 126458065109076) (lf 12819243183) (lf 12819243183)) (lf 6241787981) (lf 127558718357668)) (node (node (lf 6789122479188201341064) (lf 3441003) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622809) (lf 12544200348022960848916) (lf 69826438324303)) (node (node (lf 14966579351) (lf 16912449541) (lf 14966579351) (lf 14966579351)) (lf 17114325151) (lf 14967070875) (lf 1720444884026638398))) (node (node (node (lf 630801) (lf 3162407) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 109962437656616) (lf 128104447402149) (lf 128104447402149)) (lf 7896134315035445444742) (lf 53332690051105)) (node (node (lf 83418980732527781374738436) (lf 3211601) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450153) (lf 128657491050586) (lf 1450153) (lf 1450153)) (lf 5302214727) (lf 1071984270166769830)) (node (node (lf 120407060603027) (lf 3252619) (lf 120407060603027) (lf 120407060603027)) (lf 34638576115739) (lf 1540282755446358038) (lf 9372022478413690945710)) (node (node (lf 1335331) (lf 14228185172) (lf 1335331) (lf 1335331)) (lf 1153025970829459632) (lf 68725987057693) (lf 17249018081))) (node (node (node (lf 385041) (lf 3178801) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 123157382692916) (lf 129204361732267) (lf 129204361732267)) (lf 119311039013063) (lf 123710025113761)) (node (node (lf 47830433718291) (lf 3490135) (lf 47830433718291) (lf 47830433718291)) (node (lf 11363464596172608782372) (lf 16644882534) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8781650092566125297862) (lf 136904835899561)) (node (node (lf 85837127663781805736280084) (lf 3506559) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810909) (lf 123709622509769) (lf 679987)) (node (node (lf 55528894275619) (lf 17046683655) (lf 55528894275619) (lf 55528894275619)) (lf 13624729795) (lf 139103322218653) (lf 3514795))))) (node (node (node (node (node (lf 548869) (lf 3178765) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 11275477032) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734412128323) (lf 9298167940976811344028)) (node (node (lf 647199) (lf 3391797) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 138550545711156) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107132035209) (lf 123709890896033)) (node (node (lf 10671562903) (lf 3490139) (lf 10671562903) (lf 10671562903)) (node (lf 103915996881045) (lf 139653681234026) (lf 103915996881045) (lf 103915996881045)) (lf 12396644407632502292496) (lf 136904835670185)) (node (node (lf 10805813397) (lf 1187845) (lf 10805813397) (lf 10805813397)) (lf 16980091067) (lf 136903762043033) (lf 140754200363192))) (node (node (node (lf 873787397950718084) (lf 3277077) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 25841275035683) (lf 15302008932) (lf 25841275035683) (lf 25841275035683)) (lf 125908377247941) (lf 52232909938719)) (node (node (lf 1187977) (lf 3162431) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 123158724870216) (lf 3288719399) (lf 3288719399)) (lf 120410282221763) (lf 7181459491)) (node (node (lf 31338296188949) (lf 3424613) (lf 31338296188949) (lf 31338296188949)) (lf 171527639564312) (lf 5839151123) (lf 8389484621)) (node (node (lf 6375596055) (lf 14630821978) (lf 6375596055) (lf 6375596055)) (lf 1564859) (lf 1794139) (lf 2072701))) (node (node (node (lf 1368199) (lf 3522847) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 117657945423896) (lf 1384489) (lf 1384489)) (lf 98531217785703672605851654) (lf 140202699612375)) (node (node (lf 10403111059) (lf 3457353) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 119861129461846) (lf 16040452263) (lf 16040452263)) (lf 13758980293) (lf 61029808365607)) (node (node (lf 1269787) (lf 3162479) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 121510330671253) (lf 16040943847)) (node (node (lf 53328528777241) (lf 1187975) (lf 53328528777241) (lf 53328528777241)) (lf 12819308721) (lf 68725987057755) (lf 141304358969569))) (node (node (node (lf 630813) (lf 3375401) (lf 630813) (lf 630813)) (node (lf 8560118009301034123428) (lf 125355600674856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 44535120453701) (lf 1585320401457348640)) (node (node (lf 117108525670547) (lf 3277139) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840787) (lf 126458870415456) (lf 3959840787) (lf 3959840787)) (lf 100949364644900102929465414) (lf 128108608659625)) (node (node (lf 981886983952629915) (lf 3391869) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584834534455803985946) (lf 122610110881943) (lf 17248886993)) (node (node (lf 6644097059) (lf 15033171975) (lf 6644097059) (lf 6644097059)) (lf 1597507) (lf 123709890978005) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 3293453) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 12483436602) (lf 125905692565667) (lf 125905692565667)) (lf 55531042054213) (lf 1826911)) (node (node (lf 1695889) (lf 3522869) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 117660227125306) (lf 3020251173) (lf 3020251173)) (lf 8560262138234951729288) (lf 9445746397716005191840)) (node (node (lf 118208171532435) (lf 3277149) (lf 118208171532435) (lf 118208171532435)) (lf 103366241058964) (lf 15101206735) (lf 7449960523)) (node (node (lf 14832345237) (lf 11275378728) (lf 14832345237) (lf 14832345237)) (lf 12685058205) (lf 136903762026697) (lf 1153058409375531192))) (node (node (node (lf 303109) (lf 3277079) (lf 303109) (lf 303109)) (node (lf 10846892702916925472774) (lf 15704662122) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 8412670172895966150788) (lf 69825364418591)) (node (node (lf 1204243) (lf 3547567) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 16644636744) (lf 4228243499) (lf 4228243499)) (lf 981897982156300482) (lf 6778806309)) (node (node (lf 10330428900450345598984) (lf 3359079) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12416622745) (lf 1744981) (lf 1639368545190641708)) (node (node (lf 10805829783) (lf 15301910628) (lf 10805829783) (lf 10805829783)) (lf 1564831) (lf 50033349713947) (lf 140754468700348))) (node (node (node (lf 79791760605864921497911300) (lf 3293473) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89462576903014139050622984) (lf 126454038577176) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 118211393167559) (lf 9371954918371161194702)) (node (node (lf 46730922074131) (lf 3195211) (lf 46730922074131) (lf 46730922074131)) (node (lf 1369121227842879504) (lf 128657222615126) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14832738501) (lf 1612345298024710182)) (node (node (lf 50031738707987) (lf 3482023) (lf 50031738707987) (lf 50031738707987)) (lf 16711622809) (lf 120960574849172) (lf 16040911055)) (node (node (lf 10805829785) (lf 11275395112) (lf 10805829785) (lf 10805829785)) (lf 12685090993) (lf 51133398294557) (lf 17249067233))) (node (node (node (lf 1679505) (lf 3506473) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 138549740404776) (lf 1400875) (lf 1400875)) (lf 12101424440460528091144) (lf 123710025212121)) (node (node (lf 117110136316053) (lf 3473749) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579221) (lf 139653010145376) (lf 31339638579221) (lf 31339638579221)) (lf 16040730831) (lf 136904835915977)) (node (node (lf 4093878299) (lf 3506557) (lf 4093878299) (lf 4093878299)) (lf 1548349) (lf 122060287959190) (lf 140753462165680)) (node (node (lf 11208532131) (lf 15436144742) (lf 11208532131) (lf 11208532131)) (lf 5033746499) (lf 121510733455565) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 14228267092) (lf 125906229469349) (lf 125906229469349)) (lf 117111478853827) (lf 53332690034719)) (node (node (lf 1433759) (lf 3277113) (lf 1433759) (lf 1433759)) (node (lf 499757) (lf 126456320278586) (lf 499757) (lf 499757)) (lf 58829979623499) (lf 6913040483)) (node (node (lf 1253401) (lf 3375457) (lf 1253401) (lf 1253401)) (lf 12819161239) (lf 15101206729) (lf 7181262891)) (node (node (lf 2214846491) (lf 12483338298) (lf 2214846491) (lf 2214846491)) (lf 139100905971885) (lf 123709622395033) (lf 2072763))) (node (node (node (lf 1351813) (lf 3473689) (lf 1351813) (lf 1351813)) (node (lf 11745435815) (lf 16912621692) (lf 11745435815) (lf 11745435815)) (lf 47833655337027) (lf 140202833862875)) (node (node (lf 5570207763) (lf 3195205) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 119860995244116) (lf 7449600047) (lf 7449600047)) (lf 5167996997) (lf 128108474179749)) (node (node (lf 119307817394327) (lf 3506535) (lf 119307817394327) (lf 119307817394327)) (lf 2039993) (lf 1531274456545771588) (lf 69826438324327)) (node (node (lf 12819095707) (lf 15704563818) (lf 12819095707) (lf 12819095707)) (lf 12819325103) (lf 12765561280206010400794) (lf 210015244632126))) (node (node (node (lf 7379454313395251101828) (lf 3457315) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218145800) (lf 139648178307096) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 127007486173379) (lf 9371950412022486253726)) (node (node (lf 46732801155093) (lf 3359055) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450159) (lf 123159932829786) (lf 1450159) (lf 1450159)) (lf 5436465223) (lf 130857454854342)) (node (node (lf 102815008792731) (lf 3473779) (lf 102815008792731) (lf 102815008792731)) (lf 34638710399003) (lf 52232641372183) (lf 131407411994799)) (node (node (lf 15100813469) (lf 12483354682) (lf 15100813469) (lf 15100813469)) (lf 17248526513) (lf 68725987057749) (lf 17249050849))) (node (node (node (lf 1679533) (lf 3244331) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 116560312827956) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1477224663142137864) (lf 123710025179345)) (node (node (lf 7822230218758660702340) (lf 3408215) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538930286613) (lf 138553766936676) (lf 33538930286613) (lf 33538930286613)) (lf 14966972615) (lf 15638241481)) (node (node (lf 6241394717) (lf 3408255) (lf 6241394717) (lf 6241394717)) (lf 68723570860077) (lf 119311441764553) (lf 140753059315888)) (node (node (lf 1351717) (lf 2031751) (lf 1351717) (lf 1351717)) (lf 97322144410151951708749891) (lf 139103322218709) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 3522835) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 14630920282) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125908377182403) (lf 69825498701903)) (node (node (lf 139273) (lf 3473723) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 139650460008506) (lf 12684992677) (lf 12684992677)) (lf 12175328513094859710530) (lf 7181492323)) (node (node (lf 18143619768329) (lf 3514795) (lf 18143619768329) (lf 18143619768329)) (lf 104465954029718) (lf 5704933443) (lf 130857655943338)) (node (node (lf 2080595991) (lf 14228168788) (lf 2080595991) (lf 2080595991)) (lf 69823216705583) (lf 8265118743802991411352) (lf 1925339))) (node (node (node (lf 319495) (lf 3195163) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 98966247473176) (lf 127005338427555) (lf 127005338427555)) (lf 56630687899719) (lf 123710025162911)) (node (node (lf 5570256915) (lf 3342663) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 128657088397396) (lf 16040468655) (lf 16040468655)) (lf 663629) (lf 15369535652)) (node (node (lf 7969822190145161576596) (lf 3457387) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622761) (lf 1531274456545656852) (lf 69826438324271)) (node (node (lf 14966841503) (lf 16912523388) (lf 14966841503) (lf 14966841503)) (lf 12819341497) (lf 999920078253801626) (lf 17114718431))) (node (node (node (lf 237573) (lf 3211559) (lf 237573) (lf 237573)) (node (lf 128104984289447) (lf 116559507521576) (lf 128104984289447) (lf 128104984289447)) (lf 8486430125394151096454) (lf 53332689952801)) (node (node (lf 83418980840616371454885892) (lf 3244369) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3959857203) (lf 16644784218) (lf 3959857203) (lf 3959857203)) (lf 7449731147) (lf 130857387475110)) (node (node (lf 102815008776339) (lf 3449251) (lf 102815008776339) (lf 102815008776339)) (lf 34638576050203) (lf 1540278906820018198) (lf 17248936169)) (node (node (lf 2885984291) (lf 14362001415) (lf 2885984291) (lf 2885984291)) (lf 1153025970829459616) (lf 68725718556749) (lf 2105593))) (node (node (node (lf 647185) (lf 3211569) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 125356405981236) (lf 102815948431523) (lf 102815948431523)) (lf 128107132035269) (lf 141302345490593)) (node (node (lf 47830836387863) (lf 3539287) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363464596172608782356) (lf 138553901154406) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1712209) (lf 128108474212521)) (node (node (lf 10805813403) (lf 3539327) (lf 10805813403) (lf 10805813403)) (lf 11658617006051033448476) (lf 136904298930391) (lf 203416228479026)) (node (node (lf 29140078370853) (lf 17046757502) (lf 29140078370853) (lf 29140078370853)) (lf 111063963566275) (lf 139103053717709) (lf 3547567))))) (node (node (node (node (node (lf 155655) (lf 3195149) (lf 155655) (lf 155655)) (node (lf 95119098552483) (lf 12080021521) (lf 95119098552483) (lf 95119098552483)) (lf 55531042021443) (lf 9298167940976811278492)) (node (node (lf 9961593105864873607174) (lf 3424565) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064430763) (lf 139650057355316) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8560262142083443769540) (lf 123709622460577)) (node (node (lf 118208171548823) (lf 3539291) (lf 118208171548823) (lf 118208171548823)) (node (lf 103366442524836) (lf 16913465468) (lf 103366442524836) (lf 103366442524836)) (lf 114912858317001) (lf 9150634525732254580904)) (node (node (lf 12684894365) (lf 10200743941) (lf 12684894365) (lf 12684894365)) (lf 103916399665325) (lf 123709622493385) (lf 140754200232120))) (node (node (node (lf 1089541) (lf 3162391) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 15435874321) (lf 56627600613411) (lf 56627600613411)) (lf 7822338331541218279556) (lf 69825364451407)) (node (node (lf 1319057) (lf 3277119) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 125357748158536) (lf 4228259887) (lf 4228259887)) (lf 129206375243971) (lf 106993846205060452603936802)) (node (node (lf 10330320810210796666888) (lf 3457381) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 171527639466008) (lf 6107586627) (lf 8389484589)) (node (node (lf 6375858207) (lf 15033171973) (lf 6375858207) (lf 6375858207)) (lf 12819325103) (lf 52233044189211) (lf 8389369917))) (node (node (node (lf 1630343) (lf 3178785) (lf 1630343) (lf 1630343)) (node (lf 22542605918217) (lf 119856968712216) (lf 22542605918217) (lf 22542605918217)) (lf 113812943986883) (lf 122610245099679)) (node (node (lf 84672462880915) (lf 3490121) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040583343) (lf 123159664394326) (lf 16040583343) (lf 16040583343)) (lf 14832738507) (lf 1612349146651181126)) (node (node (lf 50031738724379) (lf 3285391) (lf 50031738724379) (lf 50031738724379)) (lf 136901614280857) (lf 120960776315076) (lf 16040943823)) (node (node (lf 10625473221738958618640) (lf 10200743943) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12819308705) (lf 53332555816989) (lf 17249067257))) (node (node (node (lf 9887797121271134814212) (lf 3408169) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118005452542083208) (lf 126455112319016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 44535120453641) (lf 12986944728738600452128)) (node (node (lf 117110136283283) (lf 3375445) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 128657893703776) (lf 1482805) (lf 1482805)) (lf 14027448523) (lf 16712016103)) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 119311441649815) (lf 17248886961)) (node (node (lf 3422904355) (lf 15301640199) (lf 3422904355) (lf 3422904355)) (lf 5033730115) (lf 123709890977997) (lf 3195139)))) (node (node (node (node (lf 548899) (lf 3326221) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 13422362641) (lf 125906229436579) (lf 125906229436579)) (lf 55531042086981) (lf 53332690034775)) (node (node (lf 1302663) (lf 3178809) (lf 1302663) (lf 1302663)) (node (lf 368683) (lf 119859250413626) (lf 368683) (lf 368683)) (lf 8560262142083443769480) (lf 9445746397716005126304)) (node (node (lf 14429642899) (lf 3342685) (lf 14429642899) (lf 14429642899)) (lf 846777897163456660) (lf 123709085556937) (lf 7449960491)) (node (node (lf 14832607389) (lf 12080021509) (lf 14832607389) (lf 14832607389)) (lf 16980091061) (lf 119311307448473) (lf 2089213))) (node (node (node (lf 565253) (lf 3375385) (lf 565253) (lf 565253)) (node (lf 10847144907794593103878) (lf 2031633) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8412670172896167501956) (lf 105784551419033653416149022)) (node (node (lf 1543675923) (lf 3424579) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 138551887888456) (lf 7449468971) (lf 7449468971)) (lf 1053955576194228418) (lf 55531981545509)) (node (node (lf 10330428900450345582600) (lf 3408231) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16711622837) (lf 51132995625029) (lf 1639378441197944876)) (node (node (lf 12819112095) (lf 15435874309) (lf 12819112095) (lf 12819112095)) (lf 2089151) (lf 12765570287955625001034) (lf 2089087))) (node (node (node (lf 110512261243017) (lf 3359011) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724719606218145828) (lf 128653061865496) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 127007486189767) (lf 9371954918371161194654)) (node (node (lf 46732801122323) (lf 3244363) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702701) (lf 16644751446) (lf 11879702701) (lf 11879702701)) (lf 990906280989769924) (lf 1612349146650951718)) (node (node (lf 10404224882845128286226) (lf 3359091) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614182553) (lf 1761367) (lf 16040911023)) (node (node (lf 123705863954585) (lf 12080021511) (lf 123705863954585) (lf 123705863954585)) (lf 12685090977) (lf 68725718605901) (lf 17249050873))) (node (node (node (lf 1286277) (lf 3522857) (lf 1286277) (lf 1286277)) (node (lf 58827831877675) (lf 139649252048936) (lf 58827831877675) (lf 58827831877675)) (lf 12101424440460528091144) (lf 123710025212113)) (node (node (lf 117110136348821) (lf 3490133) (lf 117110136348821) (lf 117110136348821)) (node (lf 33538661834789) (lf 126459138850916) (lf 33538661834789) (lf 33538661834789)) (lf 13893198023) (lf 136904835915945)) (node (node (lf 6241361947) (lf 3539325) (lf 6241361947) (lf 6241361947)) (lf 33539064504365) (lf 118761685827734) (lf 130857454665904)) (node (node (lf 11476967587) (lf 15704342535) (lf 11476967587) (lf 11476967587)) (lf 5570617411) (lf 139103053766869) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 14362001425) (lf 125906229502117) (lf 125906229502117)) (lf 125907571876035) (lf 53332690001999)) (node (node (lf 1695903) (lf 3359035) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 128655343566906) (lf 11611234469) (lf 11611234469)) (lf 58829979639883) (lf 7181475939)) (node (node (lf 18143619768341) (lf 3408225) (lf 18143619768341) (lf 18143619768341)) (lf 12752191654) (lf 8265082710607389065360) (lf 61030076801099)) (node (node (lf 2214846487) (lf 13422362629) (lf 2214846487) (lf 2214846487)) (lf 139100905971869) (lf 136904298930329) (lf 2089195))) (node (node (node (lf 1613957) (lf 3490073) (lf 1613957) (lf 1613957)) (node (lf 127005338443943) (lf 17046683665) (lf 127005338443943) (lf 127005338443943)) (lf 56629748359235) (lf 123710025195679)) (node (node (lf 1812127763) (lf 3342661) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 123159530176596) (lf 11879702699) (lf 11879702699)) (lf 630859) (lf 15571132612)) (node (node (lf 119307817394325) (lf 3539303) (lf 119307817394325) (lf 119307817394325)) (lf 12416524441) (lf 1531274456545771540) (lf 61030076833871)) (node (node (lf 14966579355) (lf 2031621) (lf 14966579355) (lf 14966579355)) (lf 12819325087) (lf 12765570287405265141786) (lf 210015244501054))) (node (node (node (lf 237585) (lf 3227941) (lf 237585) (lf 237585)) (node (lf 10920724719606218129416) (lf 98967321215016) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 127008023044291) (lf 1843297)) (node (node (lf 46732801187861) (lf 3457359) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686313) (lf 125358956118106) (lf 11879686313) (lf 11879686313)) (lf 6376005711) (lf 130857454854310)) (node (node (lf 120407194837147) (lf 3506547) (lf 120407194837147) (lf 120407194837147)) (lf 33539064487963) (lf 1540282755446358086) (lf 140203773452495)) (node (node (lf 15100813465) (lf 13422362631) (lf 15100813465) (lf 15100813465)) (lf 12416589985) (lf 53332555767837) (lf 2105597))) (node (node (node (lf 918828892453732484) (lf 3260715) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 117659824472116) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 114912455614661) (lf 123710025179297)) (node (node (lf 7822230220957683957892) (lf 3424599) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339638464533) (lf 139653278580836) (lf 31339638464533) (lf 31339638464533)) (lf 16040714439) (lf 15638241449)) (node (node (lf 4093878293) (lf 3441023) (lf 4093878293) (lf 4093878293)) (lf 68723570860061) (lf 136903762043093) (lf 811091)) (node (node (lf 29139809902627) (lf 16912449543) (lf 29139809902627) (lf 29139809902627)) (lf 13356277955) (lf 123709890928797) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 3178773) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 15033171985) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 117111747322053) (lf 69825498701855)) (node (node (lf 270353) (lf 3506491) (lf 270353) (lf 270353)) (node (lf 846773498580123812) (lf 116561655005256) (lf 846773498580123812) (lf 846773498580123812)) (lf 113813212455107) (lf 6913024067)) (node (node (lf 31338296188951) (lf 3195235) (lf 31338296188951) (lf 31338296188951)) (lf 12752044182) (lf 5704933395) (lf 8389484645)) (node (node (lf 4228112411) (lf 14362001413) (lf 4228112411) (lf 4228112411)) (lf 69823216705567) (lf 9150562459341049888920) (lf 1925307))) (node (node (node (lf 581639) (lf 3244315) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 102264782405656) (lf 15503515811) (lf 15503515811)) (lf 56630687883331) (lf 140202833862863)) (node (node (lf 82814444134824463330082835) (lf 3375433) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 16644735060) (lf 11745452199) (lf 11745452199)) (lf 630853) (lf 127558718357668)) (node (node (lf 7969822186296669536392) (lf 3506539) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622745) (lf 121510599237829) (lf 69826438291535)) (node (node (lf 8191210140627843104918) (lf 17046683653) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819341489) (lf 1810525) (lf 17114587327))) (node (node (node (lf 368645) (lf 3227943) (lf 368645) (lf 368645)) (node (lf 128105521160359) (lf 117659019165736) (lf 128105521160359) (lf 128105521160359)) (lf 8486466154191170060422) (lf 53332555735073)) (node (node (lf 99516071190675) (lf 3342673) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187619) (lf 138553095848026) (lf 3557187619) (lf 3557187619)) (lf 6375989319) (lf 15638257893)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 32439015923739) (lf 1540282755446259734) (lf 16040927441)) (node (node (lf 6644080675) (lf 14362402902) (lf 6644080675) (lf 6644080675)) (lf 1153025970829394080) (lf 68725718556701) (lf 17249018081))) (node (node (node (lf 253959) (lf 3244337) (lf 253959) (lf 253959)) (node (lf 102816082649251) (lf 126455917625396) (lf 102816082649251) (lf 102816082649251)) (lf 128107668906181) (lf 123709890961617)) (node (node (lf 10256524826167014998022) (lf 3359067) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11363446580124630417428) (lf 139653412798566) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 53331750412361) (lf 16712016073)) (node (node (lf 10537361557) (lf 57349) (lf 10537361557) (lf 10537361557)) (lf 12685107381) (lf 123709622509721) (lf 141303956185305)) (node (node (lf 55528357437477) (lf 10200743953) (lf 55528357437477) (lf 55528357437477)) (lf 1613893) (lf 139103053717661) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p2458643 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184c2e2866497db1b9c3c14beb8cd22fa626c87b297ab00b4014870517a92f9e1a0878697cb259c4424be38c6215b25f0c5150e061dd2491c967124520de48e883697bf1bfc3c14bd78e6a1b4241dc95f1075138e3db84e30f692f063c989a2930b021c0a8881300bf258441e4003833a03e408f800300be26144d38bc107360ebc4df8619136e0cd43db89710ffe219445f88e70fba2f46017802d00522f4c3c3899b0b1a094c4cb898b08e210f45dd89ae9683127c1fe4985838201744c180010cae072442387e51076053c5ef89b70fbe26144dd802d17ae2f445a5898e930b1f7c016802b130a263c16e8bd705fd26163ec898513020eac1d6809b004e0e3c19483e3060e0c6c14c81ed04b2086c121850d0dbe2d043b54bdf805a00ac4db83350fbe2f241ee898f06da2f5c1814bdd8aae13843d94bdb871e0ca41ee4bd985b60f825ebc02d0052221444587f50ff6219c4778bd3133616243c3833917ab094c4c54bd3805e00ac5e54bd1805e00b4015802916ae0cbc3c385890b26266c4cb85190a7223a43fa88671182094c5e7c471131610f411c89ae979b109403b4bcb8a3214e25e4c32f06312f1e3fc886a978b1df44418973129d2f0e20c854680bf017c1cd80f9178326dc5dfc33506312ef62ea853c97771bbc5dcc34b0f092ece44187ff12e21eca5d8c1ef050925964b3896480bf267c4db8003023e067407c805d000225fc0808827105220ac3f287e90fda211c43d883d102a053c02f8150973b15dc3c4405f80ba260c016802b00522e744c5805f135e07245d189bf0c262ec45d189bf130a26044c1802d005225fc5ab8ba704820eb404d84d108b2021c2b7857713362d7447388e90ffe1fd44b888670f760aa4126405f9316045402f8983005a00ac01486c1174626fc5d989a70c262edc4c782dd05fe220c44287ff0fea25c443387bb049a1d041664bb7866a26040138b57174e0b0c121801f03da0c1c185838d078603cc5dac5770f0d2ece016802b005215f45d78bb1931e0b7417f88850fea219c1294baf865e1f6c3c34ba3866a2e8a5cec339173a26bc5d6c23906352e7602e8983005a00ac4bf8bad137e07243098baf131e0b7417f88830ffe25c43dd873f17392ebe4c28981130625fc5ab8ba7046a0eb404d84d1010e1d043dd89710ffe239c5ae899b168615dc27a856e96bb00bc0158b5c975b0ce40e087c7075e0c741f0825d0f092eae1a08784975316043c14ba786520c625d2c9bf17470ebc18c4ba18c8e15c25cfc2db07c5000e07c80031316088c4db833906352e763a08086911b1ff44464b9b8dee1ae25ccc34b05b609a25cbc39100ed2e5629c8b938ff623ba5c8c9230d652e3e3598b8d8a722e2e493894d11d92e2629c8b8785fe2e164778b83923a222a5c0c96711d12dfe17f86b316fb2cdc4444b7b88461afa5bcc97312e12dde2e287a896eb10ec3634b6d8d2a1aca42fc95b10bd0ee63e982f9866a1e12001c0030446047c0ce80f900ba260c0168029000225fc4db82f904ae219443387ff0fea25c44428b751326053c5b6883d063e13443f4839b0772204c4df808705661ed25bacb5716df2dac4c74b6585ba0bfa17cc22316ca0a945ab898f00ba260c000897f16de021c40987e9107a053c16e8b6305f22dce1b08b718ffe225a5b6cb6d063d2dbe268898513020cd418e83ad0756026a5b6c98513020edc1da809a96d70b745b4c02d00560bfa5b3c3350f0d2d961cd833506392d8e16581c106da0dcc4dd83350fa60f8a5b0c45116b52d7e37a84230921218623887ef10d9217623887ef8ff6231a1afc8f712ba25da1acc34105571f743c2427588a21b62001c19d055609d41ac835f0446047c07c805f00ba260c001800112fe21740a887ef133e148443082f90ffe23cc4a78621010e204c3f4887304ee2d6634e877c96a3265c21e84708c43148431084410aad0be6016802b11060be45ac48618a420aac1118983005a00ac001897f135e08bc42f87ed102a021c31089b716ae263c17c8883110a1ffc3fa88f311822d44376855708621b623f7c2ab044603e402f8983005a00ac001800112fe153c0808829105620b43f487ed0fde21cc40a886104ee021c117869d0e6e26dc5ab898f05f2220c44287ff0fea24b44608b5f16a32d444cb4b5f8b0215bc21886c696bb146c29c4b5b8aea15ba5a8c02f00522d425a7c51b133521de1c783e290bb0aac11180f900be260c001897f107a21043f487ef102620a442e8877010e09dc5a78b59931e26dc5abc32f06352d563738b538fb61e0a5a7c11f005a00ac17c88830ffe24b45a74b5188e2135423a4b4f800600044bf8101045e110434e87370d8d09d602f805d000600040a7827510822d364a3887696970b741b982fa969325cc4964b47881a1aca5a2c38b00ed2d0e2bb856c967f13dc59f4b41858e1d3404d4b3f858e026a59ec6970e352cee496897310c924ce4a689329673032429b4b378ff2249a59ac40d0a692cce59788f29663033c29b4b2f8ffe239a596c7ff11e6155a595c223063d2ca62c1856e964f204c592c06716471fa440347e38fc60042590c01100ce1f8c4af8804963f257c3f14b1d88a215aa58dc40d15492c6600880870fce25844094b179026021a58ac7f712d12c4e084856e962308e436c4b0f88461ada586c0ed0a95) (ReplayFast.packedGroup 6 0xca41f14c61880610d42384c5f8f26195262ec7d50f59316e3eb87ac98b3147428f8b2098af03241854c558e661dba3f3c9610fcd2c9e593808698a71c6c25b849a98a3034417e4bcb81aa2f2a402c80500cd313e3ad8770989b08045a34c4b815602a43ba4c41988228b2624c5190fcb035429b47e38fca1f8a623c43d0aad31161d783e09887035417e4c418e3e28924a4c0870e862064488894884df09bc13985b10b5e051c0a68499092a2c82594c109165130fe06a820106460bfa465c95f119530f61fc84c5085930ee0f68313061530e634a869715f61d145804c378a261dd261ac23904d12e5e1c98b969867132435b4c318e9e08f436b4c2f86620c5a5f9c45917e530b626684269857115c36a85710e9e1d34088809a98532b8c2be8ac8984f309c552857d1541309e2c08593158d3096266842c98471d3c3b94c21814e02ac50c8a210afa1a4260fc323009204ba60ecad30aee2b0a60dc78f0f262c2460cc61315b911ee2b6847b0ae1305e0d681b907bd30562ca869098270e3c1844c11889e1b525cfc74b0da922165cf8884981f15e42b74c0d8c721a22604c2db07b5301e3ba82bd0ed52fd610486b8918b25344624bf38e9a1b525f8c41d0d6d2fa610786b897a72fc44d94bd186761e1a1a3c3470f0d217642e86c697830c843c24bbd96f2258a5d2c5850f112e6e4db8ba5173524b63ff892d0d992e6e00089871736267c19d87850f0e2ef447687f9124e260a5dec59117e52e6e00089870b0a2e6c3c34ba58fba26da5cfc96710cd2e6e000833b130d2e461af855691ef257447b4b3b9676094a5c4cb330aad2dbe4b988f296cb16145b1c7dd0f0d260e37386f3130626ba000c001136d260e4c189aa914f021c1d08817128e229a5a8c69d130310f43634913842a2e6a474c82712be211a463c4d717d121ae19e8b9e903717d43d647f5805e00ac5de47f386fe0c1a32ec9130aab021c3f9881a8003197400083210fba15544c78323131600bc016878517ea2eec37d88c1135e26ac3fa86951721155607c865d00020c843ee89810ffe1e1c4b8886b134e164c4cb858913362f241d789bf073600bc0148bd311d21fd4460855490d72f241d789bf073601723f4c37306c5009e4968973117d0006014802b01f2197400087dd066a2f544c987e9025e009c435898e912f14645c4486b866a2f544c982dd005a00ac01482ff1106221444587ff0fea1fec44b8867118223bc5e88b510446262c18e825707362d8c1b140278cba03e43ee8b67066a1e140148115005a2e9c5ab839b075e0eac11189bf174a262c129886d0ff6231c01389af0dda2dbc4cb47e9805a00ac41888350fea1fe4442886b118a2d943f44bb791e222341814b6f805e00a4432886d0ffe1fec4b888c70aab1edc2aa84708cbb267c07c865d0fba0c843c28b6f131e0c8c380898a96df0c843c281150e021b9c5db486f91d2259c48b465d933e03e4605857d0aee269c4cd865d073621bc47787fb11160cd45ea8bc916de264a437c02f0056301a32ec65d174626fa32ec57d134e15dc4cd8581132e00bc015802918122f0429e88e711d21ffc3fa897111821edc306865d10de11b2604c02f005600a46044c0b8fba2d9a604c12f10621fd44748c078a7a2f062ea85c1178226ea602c3f708b9300e1cd831898031cfc3d94bff866a1e22437c4310ae11ff63fe886e90d325744344bfd80061ea25fccb8d168d000600089b6962b01dc21286bc930700bc0168b6c84b7096c3ba4005875e2e9a000c0f900020e6c5df4003962a221a000c005000603e44c18321000226fc3e383af13022f2418e87ff131e24b4191878517f2262a42ec85d12692fee58a88ea800303e4001800513060c8408a87dd13021ffc49689710002263c1918ba51315218634a86c68003067407c8b5717922f9c11183ab0f0a2fe44c58bfb135e1bb44cb819d005e00b401487b700021554430825097f7262c111802d0052009c46387fb10da00041284bf9844608e438286fb135e265c4d5843d17ef1a5436649818642045445f8981131e0c8c4c58b5197ea1e124c0c8bf16ae2f245f383ab0f0a2fd401386e7135d009e4c0802f0052009c3608243003e07b4183830b071a03cc2c68b5097eb00bc0148bbb0e0a2d444d74bf397a6266a5f8c71f1355260e014802b025e20d43fc886b118a20bc3ff897113062d944c7866310621fd4442802d066a2f544c9835705fd2f561d28318979f08e436b4b65805e00b40148b57065e088c3c28bd504a62f3c4cb49838fbe1f1c4d389bf00bb18643db400180ba260c000897f0f6e1ed431586230552261241ec4510da91fa65b2898e800b01740ce800112fe040441487e9107a053c00180f9136e00141cd83551792263c33183210646262c5f7c7dd174b1c043c247f78f661fb65bc89148cc700b40158029025e0c0c030cbe5106100164db805d033a00044bf810110521fa441e8151029e20ac3f68815119a267c00180f9005e00ac3fb83210fba1e1c2be8577134e266c2e0851b0a7a239c47487ff0fea23fc4b88917174a01844c1800512fe184c2d7866309a6021c24e873d0f752dae161809a965f2cbc4b847f7805e00ac014812f106220cc3fa87f7110a23a448c8b6b131e2f245f78be70afa15dc4d3899b0b8214f25f7c3af0fbe1f4c4df89a71376)) (q (ReplayFast.packedGroup 6 0x36e01580da81bb00ac06e4205805a0812080c03b020103fe01d80fe845b00f4116422f807a08ba221c03f0885111601f8444882300bc208404b8052012a282c0a30a09140e0518502809b00a402640d980560362493c6f9124d349e14b8d2699330d043f948778fa621da616c585193130160238c04984b00dc6164461806e309222fc04708c1116e023845a88bb011c22f442b808e117202ac0370855010602080548a2f02ac28b40f1806603c207ac03301e903ce01980f281ef00cc07b405180820142029c04100a5076605381d8967f011c59f41138086044a213c037084d088601a822084870114121442d806e10b2214c037085110be01b842e843f00d410f421b806a086a10ec0350439086601a821899ab131466a4c3d806e30f26abc57d0f0d3556027814096b31a3c34481d70b3d25464b3895116b1354e27c84eb0ee535463b684ed0ee924f64a6893c9a9f013c0a14d4d842609aa443c95d110d24e64b38938902705f41ee48079a8a1cec043881312c2201c393872500cd352e20b83fc9a93144c3474d47819604a2408c811010d35162ed8d4386f61ea26a0c61f0f6d34fe068837b05f934f60bc82fc901b019c488880c9a77188c69cc5210aad34de2e28ab49a6b1a1c3ba4d3383620f82698c96511e934be34a8ab88fcf1f9c0084b2380ce2c8c43e4d2d83ea1afa695c0c905f922d64b088b49a531c142cc878a9a4f07bc10f4d258e6610c436a4d23809e16640a04d218e3e2af2288c5110ee9347e38285810f15347639a87b29a371bec3c24d1985b61db268bc7010f11345638287889a27114c2b54d1189560ff2687c521156934363f085150ee5342e21086b69a13088c07c831c9173257c45c4d0784720c5a682c7911579340e11f831e997f25a448c85db197e1ea2680c45b19ff13a427b876e99fb0edc59f4cfb8bfe17f403b4cf98bf217ec03b46178c2e19a426a855699ef0c2c183818b01e533d61d68105063133ce3cc87a1153933c601b86ba99df1c0463a4ced92a21df2675c4650cc12176024885c96d701145b54ce9806600dc2a54ce795162a245478ce58a362cd2671c58117bd33861008cdf881a333a66ec06105f90aee15d877099b715dc2a44cd993ea026a66bc6950d2e2be2408c95f102133561fc84ae99a72b742c68aa299131df46448556928b257c4a24cd185ba0bea667c53517172e2c3594ccd81f2157265ccc210aad28b665c8607145a1bcc05580a90fba1dd2516ca35144a1e7451649c58dfe2712665c2230d991fee06a87fb12d923ae4ae88ea924b2574492483392ba20ca65eccbd12f133263e38786998f1f745f64cc58fba2f9a661c5771815230e4ae88c2998315d458e4c41815602a43b887750e8a1b7c6204cbf82e6199265ec9330d8d32ee206853c945b1c7c5164cb98f26181a65bc43d1953155c3638c21926623e24e2c0ab014a2714046848f092210542304607946230843034c858152029c1cd8ca898ff323c3d948f3815602a438f876f0e8a28b2119c2330dad181e32288f300d201b43034c7b87360c5a63cc6e10dad181e05580a70c0e1f843484c2191e61f4c5b34b838dc62c3a4b8c6f5161d23ce3228c850cae1a044798c21146123be4778b8305f923ce642806900da28c42c4860911e628943c88c4a91e728c40368069190a162430485931422165c5008a15143a148434085bf196e28e431188f3141228042df832f0f0a31fc3d58c7891e703546398c7f11ce25cc47989710aae10c421e8a2918f61b5243bc0a9014e0d0443b4cb7990a01b40348a310b121e3c3044815902a021a65ac6df0d6d321650e806900da180c64286069967021c40b8947105a03fa642ca21015602a4518858d0aee284450c85210c1e1e3c3e78c850f9e02ac0548a29087a155c47d891d12f61dc463d8a3899631bd43ba4caf810e205c4a3884b038d246e48e891a8c8b19146558a30995b1b8435c4cab8f8e02a405383af19530cd41f04ca786e61ea258fcb6f122919b60088b1f108d1916322866d011a022432985e50ca932963d98ca38e661dc2650cbbd0f5119163228a30993f2ef43d946458c8a19b404680890aee0cd43c38671193d28361d28a0c993f16e43284c9d8cca1ea464dc965122d326605380a502120cec0a04c938192324a64bc7971459325643489188c8b01a4036863b0c8a1e3c3034c0f8212303a649c3ff0a9519b603680690cda16e43014c918b0a0d1a642c6e70ee931ee39987b2924f16043c447f981aa0bfa336cc85142a16fc33686710c62287428d8a310f0e1e0c5f68be714121bcc3fc833914091fe65148a250d2a080437f8a11081a2d1c49387f911da14ec06a8c7a991f25dc498c95d1261323610082fb16fa2d1a645c10906660502644c8f512ce2542643c519087a10342ab8b330a693216046808900da01a42dc86090f1e1952641c36d0f51320617f888b0ff71fec4778c7298ff146437c86e1142228a421e8b89971231ca63ec20116d91ffe47987ff122a199263dc33b140131e606480d50612282263bc5190a69313e3078660989731dc51680ab015202340458c4b0efe1b9c6274c77945a1c7c3c78a3498971c7c62587cf146931d61a2878498e7146429b4c71847e1b72637c23f0db131b639a86c698d718643d94c69865e0c1a633c43d0d99319639a86c898c7) (q (ReplayFast.packedGroup 6 0x22c45b7897b122a1edc1ce8d5e99db155c2ad84db08ca198448a8b790f6e2f061ce8cb28d5f14842e08a2313ce219c47a891712ea156c33287b701f207040cb839d1abe0cd41f08323023a0c74165822304a9119e16e8c6508ce146c6768a631406262c4e585c11b0a2e0447085350d2a10343578a6714b635bc3768bc09b0b297c6c1c51b1afd3606470897499db146c6328ced0efa2bac6be8d7f91ea2efe2ad80f9177d35f616e88e11af31a5c474c79115cd1df628d82dd0b8235e447a89170aae156c330866509aa2e6c0cb877d064623a42d8890311d635d442a48e9832e051c0a681c711d203fa3bec0a309aa00fc100851b0efa1a6434d8d7511ce23c4456888d0b6216bc6688147029a12cc6b34d758d361a6434a803f0a6a31cc20680cf1ae91df605182010a360b7442a88af0efa240c5c9888d0b6216bc6398cd1028e12cc06a836f1af7071c3f8884a9af3170428d82dd1702235c4708b5d0a6a31cc2d885af0d2a1a6434d8697081a103c06b80d5019e052c6bb855716de2454330866509a623460e3849d11a2212a6bbc03f09b635d62228011117933b6100851b13422b4c5688a19142e277456385c11ae6245c4ba87b7073e0e7419a8d5f064633b26b9c9dd142e267c16e8b8111c235bc29a8695064210345658aa10dda1e12233c2dd18ca2b8456a8a6115be2b1428c846706420c8c52387850f0e16645518d7311ea155c21e86e715b135ce4708d718d2e26963c88ada88cf14641008a1d134a286c4f089a31ade219c47a891712ea155c2ad87b70f6603e41cf839d09c20cd42aa831d11be088c127825305960f841ed81c1172e19a425884670a0535be16e8b8117ca238417f8cd10d321a6c06b80cf06de1f8c40285d31adb103c29a4c8199021e3c5834d6b893a35963f588ce9ac31e3c5684c8198ca2c2455f89b715d229ac4f98af315ba2a645838acf1506170428d82dd190225dc4ba897b11d6215446b891b1aca31ca640ca9905ba17041008a2f13e628c44dc89b71ac20c841998a5101aa3202693c6991a4d35a64e389ff1492357c5234d6786de2c826b2c6990d3616c433280b102d603543f1814b1ac7211c0e34d6185ba146c2e082010f6e1ecc1cf839d19da0c8c6af8919122e23ac47b885511ae14dc2ab86990d3616c405884e11631357e28d85c10cc21994463880b1096071c0b481710b6214dc6aec8eb120533b63db8d5d1232245c44388d719da33426aec7b7073a0e7c16e86610cca231c0e08b1707ba23341b68b9719a212c444188ad10a616bc34c86970939355e02f8b169a4f1a6c58c4cf18a42156a676c3550b6131966328ced15aa188c5634ced8c2618645624c6595da2b4c3078ae09837306c57449fd95d2171456e491189d613d424748ff91fe1c7c48849f981de0e3418449f595da171457049f185820b140f9423d847a1b724f6caf30e3e2c024f4c6e90da913c627a84f107f9278e02380430add277e27a845e93b71a7463249d5960a1c7c57b49d1806a33c24e6c0950ca5193e01a80330615193632780970c9927260dd81129323107c24440a5814a01024b9c143090201024b3c54b031a151a4b0c10f0631257e021804506392576039816092b7011c02286dc92a707bc4a9495984022d2a4abc30b06120a7410d49558852151a4a9c2970431253e3e28d56804b2684012494d933a25324a3c9bd128d247e4dc891e923b270448e4911936a2442485c991121524164c48904920326c448048ff935a23fa47dc98d11f523964ca88e491572694455409b806a349a020c03100810146018805080a700c4029404b813a012a026c09d0099012e01c804a809b00e4026401d803a026a00dc01b0135006600c809a804b277c012494d93b600924a3c9f90049247e4fa8024923b27f4012491193e20092485c9d1004924164e48024920327b401248ff93d2009247dc9cd004923964ea80249157278c012409181220092047c08f0049011e0238024808b0114012409381260092021c0430049019e4558066802322ac00840879222021a426c9111099202e4a3880a8fe3251c3f848d1928e2342422c95b10891fae4ad87ea9127256c449485792b6215a415c95b1055208e4ad88229007256c40146a792c21a9a471c961121523364b088cc90e72584439482192c22082427c95f109d22964af88a490e3257c438485b92be216a413c95f104d21564ae885487eb25741fa481792ba205a470c96719d920664b3881891af259c480489992ce2262429c97310a5210e4b98842901f25cc40748ad92e623fa0d4c8ad035105ee456817a817f22b405f48a1915a228241cc8ad1071207648e881c91ab247448248b1923a23ea272c94d09c907ae4a681ea8efb25643be48af92ae1df242ac9530ef9214e4a7877c90a325543be46a7923e1a9a295c8e50a55213e470852a908b238c29544e591ae1392421c8d509c90fd645783f4903b22c41fa41eb90aa07aa40cc85103d5205e42981ea901f213c0f541a9908a06a20bdc84302f502fe40e80be810f2064043480b902e021a033c80f00cd202640480668fe3202c03340118fe200423f5c7eb002130ae00e8c2a9a03011c68049c58b1a27125ebc69d17ad34a61a78d2899fb011c67e4d5b8df62ee2691c34f1a4535661998cf4859b028416641c7813e071a0e4c09f0391) (ReplayFast.packedGroup 6 0x170429b4d57844a36bc6ab4db583ea1ae26d9c69d196d36c61a6878c9b5f1bcc17c4dad8d3a1cd44708dab92ea1eca6d4c1ed18de1b5c27b845a9b4f13f46d2c7330ed5368e3c88aaa9b431b8417c4d9f83ea364a6ccc6e10da9364e37986b89aaf08945838a8316122b3c6328d5708ce1ddc6b9869d15f625dc47b85570dbe10c457d8c6f08622bec6c986d49b2f10741fe4d938e9a1ae435b82190846109416c85170ee935fe36f86d49aaf0b746ab88e10a422b726abc97508cf1ecc3998d730e6a2bec36f86b70ed61b54211842509d2145a112cc65044a2bd453e8af715922b5c16e852115e6119c4bb88550f222bc434e8d8d15dd119e3d983350f221e1457887350dce2bba112c35108ce08945838acf150631945748d7f1aae2b726c1c39f073a2c9a6abcb0914d614b410089b705ba148447089750f6e22bc46a88b110a6220c48a8d57191135fe34b8d738f222c026abcd830ab50896632822515a62b4452f8a770f222b346b9897710d2221c1008a17133e0cd46c88787148a16341918d57154133b61298ced04ad35ce3d987351acf0cd46c58aca844b08945708a6114f22b7c3c88adb177e25dc43488870402286c4d183351b221e1c5238cd30646355e0248cd104a6095c390872306e233b61528b2305992efe3d98735066a362c56c42258a42355c5df839b044a2a144fb8a33137629b458582dd040201744bb888711ee21542ad86990d3633b42e385c31ace233e6c88a52844b0e6c2908225150e263c4e78a0700ba36644bb897512f623dc42a88d71236155c17182e51ae61fac4678d930b5e19842d884db0966051c6bf4d93931e273c6b987eb140e171c2e188090e46365a6b9c43f086a29fc6be8a72844b0e6c29082dd1b26214c45788e110a2322448a8883116223544ba803f1aea156c3db8b9b138228e453782011ae6367c2df8cfb0b5e19942d8826f0516125c1f68495032e051c0a68b2510121fac58b822503d5367e1008d9114aa0c8c668836d0f59364e6c986971ae6080434d86990736148402e897712f633b444388f71236171c2e185570ab635d401f8b9b1ace1a5c6c88d84977f14845df8a87150a0cd43c887851502366c4bb88f70ab6367607c83189b371ecc39a86e714fd366634b8d978f222a026cac14d1641364e34b8d658f2229a2676c6970d361a64290897712ea23dc46b85570ab616c42d7803f173605346b28cec9acf0c8c07d8d6719a136462c88bd09b0b1e445274bbf85ba14846c288af11622efa6c7c8231011360e0d18d75007e0e743d984e110162044412884b1b1e16c433281471b05363e16e85c70b8620141b7830119a202bc19180da9b0b1a546c28afd1b1b0cd46c5c6e70f093626433891704ae19a46c3c2cb03820f826c2c6970d2a0cd43c287910dce2be26c1c355038e0c8c6684d7d8b1a35de37687829aeb028c04f86689ae71e445824d5795d629ec16e879115ce1a5c64486af866a1e1c3c2858d154a10f43738ae488cf119c1cd8d570d5d357e5718ac90c1e2b5a50eca1d003a006400d88aa99cf246c2ab8c818cc222ce1f884d50a6e14d40678465097222ca3bec59917a11abe63286af0efa2c243db897712ea25ec47588f712362ba456e8af3159e14842ab855b157e235c5ae85c10a6e16bc29a86610cca05c405783ed096a1034051803f1b0522e616e88e08d5f31945488a8b153a264c4e98a9314e22a3c54685c10f6e1abc28d89771702235c47b8ce718ee31cc2d885af08c6101c06b80cf1aed1df6632877d15862ae455a8ab314ea2b043db852105ba25dc6af88548efb31943be8ac915a6297c5628a77158e1edc100851b0b8235cc4ba477d8a321df45708ad714f22b7c3db82dd12ee35c442a477d8a321df44d589e715c629f457b85c105ba1edc4bb897512f623ac47b885511ae246c29a8c730aae0fc42d78661096a119406788b88efb14643be8a8714f6263c4e78a070f6e17044bb897512f623ac47b88d7123614d463985570ab616bc332840d081e101c0b880af1b051df664087b715da1df45374c8185ba14644bb897511d623dc42a88d716ba155c64085c10b5e136c6ba4c819afa2baa233cc8108ce355e3c78ac115362b7c5758a8515a229b457a860f0ef9119e632846715222a2c54e899313a6282c5498a71151e2a342e0851b0d5e2e0446b8ce70a6a31cc2d885af08c6101c06b80cf1aee22c45b7897b122a1edc3d986650332137415a8d57029d35de2ab855b1aee0674470814f05be1fac41f46af95162a44547851b0b82282c4e988f5122e25d42ab855b0cc219943db87b309aa065c15a85551016237c42086af0b62240c4758ce70a6a118c20785028d5f065c05b8169029d119e6328467150e29d453d8a7d131e273c5038a7914ee170428d86af1702235c29a85b10b5e103420784070296051c0a68d830aae22c44bd87b70f660e741ad84dd162e238434d87e69b07136c6bb88e105c61fac4678d7f90121c8c24e4d778d2a1a6c6bb46af94ea360c53b446785ba31942338ab915662b0455a85210d5e23846afc6971a0933b626d84b709391abe55a85211afd119e16e8c6508ce26ac53289e714462b8c57b8ac915ae170429086af1702235c470853518e616c42d783eb01aa033c0a584b51abe155c67688b989b622ce20888b311721f8c35084449abf)))) (q (q (ReplayFast.packedGroup 6 0x8942978c928ba7175c2e98b24934b0b746e1466d85fe14ce3bb85330d6514be2978ac115be2c1c30989a50f6e359433649a58b82146c4bb88eb0fca19b66e68a528a5f0b743368bbf0c26187c30e8ab51346278450d8add0a5e2b5c4d28b17102a204445a882b1b9a291c19180d519da35a468287e503fa23b447888c5111a0bf41b8880516ce16045518049081235c628084749ad3035419182dd0cb6175c2e9880506de07f418188831116214c5c988370a72307c1f5841099db187430f86130c1a1ddc28e851f13c2268c3f381f705ba153c19180d505fe33b44458581106e2a8c0248101025526961ce87b50e7a2692676ca1b13c2268c3c1856d0ad61be437080f908622a8c56c80491bae1b340958839126d2dfe46288348a5f184c16e82010a5e2dfc6828cec96ff14bc309865b19da080450d89e113460b7419180d51ade0bfc4188883183e214c55186950b0235dc56c452f8c260b742978b7f19db37345234b7f84020c8c06a82ff11162e4c29e840d19c62a8a297c777040214c42978ced148e16143c3832116fd2df65be82fe99db08041918b7e977f33b456e8bbf134933b63db839b19da2afc6b28dc714a133b63d987b7073a0e7c16e8ced0a3617046b28b670b0a35a43c88919122e293c42a88d70e2e16ba6b2c5c10a360b7419180d50fca239c47888ad111a16c41aa82fc9a0b0c8c5c3c0d5170e1f92676c7b305f2341439a8d648cdb25d446b897705ba19b455f8add0a36170430988550b5e1c446b9466d92ee0b7433686130c3e187455a8ced15ae36146b889a49b0b286c4f089a3110e20cc47582dd0f061e142c285810642291c55180d505fe0bf460f81f703fa0dc432d87e50a7a378c20488049ae3286c4f089a312ee24c44ba86e10df22b64551869d18da276c47084370a3e375a336c66d156a33b456b89a5143627844d1897b123625dc44388eb05ba35c42c28581148e2a8c19180d505fe0bf40fa81f703fa0dc46c288051bc636b429c8ad907fe379e37086ba9bc7147428f87e29b0b174c6e74d718de61e0a676c2dd1ae208044bb892512ea23846768581168e2a8a676c887124a1e1c19086b30a660bfa336c97711d633b43368d050a3617043f28b670b0a3612336cb670b0a1604336832106461e146abc6f3149519b64bb88eb12ea0b746ed897b1236235c4438b691aae146c2e088550b621f9433286a5028e05340a589c70cda071a6abc977110e0b745b48ab9153e355c6d68de29aaf27644bd891b1aea25d444c89771262355c6f1cda1157533b64bb88eb19da378c19083230f0e16142c08a4314822cd628d85c11669378e10082dd1bc625dc44382dd05fe2da44bd891b12ea1ddc6f585851aea341406a8de69bd71ddc4bb888705ba0bfc5b489750f0e341406a834d13fe379e4e38d6e9bc725d4470851b1a0933b6100897712ea0b7434b88e10a36266c5098b670b0a16045218a9f00921c84191888710d233441b8836f19d935963738aba992729b45358a610c26297428d8c931ac9377606a8a3a9b9b16145e84c9385ba36b46c68a6687d308941f48c8115d10fa611283e919022a0a40cc5290fd50fa611283e910311cbe3978067128520666498c811ae50fa611283e9190229aa233c27310310fa66ee8467044a0fa4649cc81160d0fa616e83e90c1a184c56b8add0d2e08042bb856b0f0e10c41908c93125e31b45f68ad89b8315dc3c143e99b9a0fa443389750f661cd46f18ce31b822bea6f1c7b31bce1cec3db839d073e08043918de29bd3289c4f58b269bc732046f14de585b21dc26f1c9f3145e2ab46f2808700922204166825687d33734100869705ba248c5f288e10d660fa46f382ff016a378a6f3c32106462ed46f2ca510af204246f0856f09ea35643284de384021a5c49186b3005e1c8c3908be50e120b741a88c9319a215dc2bc836d06e226e451889f3145e1eb440485ff19f61fac16c81db043a0a7c1448095075607641ef4dcd99022bca6e0c6e91b99324e4918be50d66324c17f44679b82119c5744de18af2377e084856c88cf119c6e08c191bbb37045844ddb8d46376629388e09baf08a41138b1888cf37042338b089ba315e42a344679b822ba46e08225160e119c5414d578a4e14a434e873505ba276c3638229044e10ec3f58d570fc620541cf836306e20dbc4028dcb8b86373a233cdcb08ce25ec48d8975113225dc49882dd14d62b746b987350d3a36b44ed86c70452089c2188dd1084615d45ad89670a9637560878dd3821203c26e8c527136e27cc29487eb0fc635d416e8aad087620546ab839f06c60db41b8836f0f5a20142df8dcf8a0219826e5cdbf15f6372c6e6ccc116c220f427c81bb0ca1372e51889d117e61adc61984250eea2e5c16c8cfb0f5937261ff86b6986730cc28b4dc78666371608483189b870dbc0fe82fa9b8332041124d578a52149c0a58b18990315dc5b34225844a355c6408daf160d339e28c897712f623ac47b8ce710a932066d78b091b5e2b3c6d78a8318ca36bc6e0879115ba2ba416e86a90a4232046e18dad1601370e3d9873315f61db436b86b905b208fc10c4dc195062b7416e85211b7e36b46b94c818a4225dc4bd88eb11ee215448d85570ab600fc5cd8abf0b8232026dfc6df15f536f646b87110b5d36ee1ff8d2c9b730d7c3d94db781aa) (ReplayFast.packedGroup 6 0xe741cf82dd06e61fd42028bc113fe271c58b8daf1496080418080cf1c1d2f064b18b7912da246c202896911ee221c475892505ba367c1008ded0602033c70686190a32156c6ba803b1781383e25d853310a938366e68b670b322a826cfcd9f0c3214642ad86610aae214c01d88b29b3f0be43798d9e9c171754653896d1236258c5bc896911ee221c475839d073e0b741b98b6919a235bc4d282fd03ee033c06a8e0b0c3214642ad8d7500760dba705ce071b9a38264ee8a1706dd381e4ff89c706dd38165358ae9073a0e7c1cd87a506a21754653896312da2de448d8c2d06420c8c4f98a2f14a2380c26cc6650f6619840e084d907ba0f84408829b108e0e640b381c69c070e6c30c8dc5159d30b62ea8ca712da246c4b18b7912d2221c475839d073e0b741b98cd11ade26945b482fd03ee033c4f98a2f06df0dbc202c61d18590dbe4088405162d0896112836f0f262a126fbc40d08e1361e374883c977f1a545a34405900a10143f344bb8d361a643f343f18c3236121b7c22506de1e4c575436f844a0dbc6fb8a6d16160fc45298b07177e12ea682c51d0a3e1f9a25dc0d505ba0c8c2d28b0709760bf4445883711062de45b88889178e28cc4fb8d8706c60d8402e87b70f6a06841578ad10c1a187458b805f1a0a307c0948aaf01f216042b64d058342071432d81510a3e3412700c0b70201361e1cd833506460be437f8aaf0092307c6c382569bff222c41b8b931112231459b80d5009210346f68dfd983e197c23a44bb977e0c8c06a82dd05fe222c41b888316f222245e3836d097601745688323066a1e1c2c08aaf0092307c12b81c105960f8a25dc39b066a0f6c1ee82cb0382093c6848128888b07c414143f194da11141908b071bfa045451989f705ba37341f8878705f22b442cc86190a322abc3798af504020c0406784bb11ea25d42ab855b087201745e0c39f178112ee4708695097537f62228b0706420bd451989f705ba37343c382f915a2166430c8519155e1bcc57a840d0a72239c5b78b7910a6155c2ad805d0f661a5c34a843903460e744a44dfb8c1a37e62c28dde888b29b45838445177f08042974445888a2efc6684445960e0fc64458b9311062de45b78115146627dc16e8dcd15a2186428c805d0aae156c6d787b310a60e7c1ce83f115ea13843618444977f29b4583836d137628cc4fb8dcd15a2186428c8df90f6e25d45df852e9bf337345688519069a26ec51989f707360f6c1ee82cb16ce0be409a86f3063a2bd41118bbf10ce093a6fbc793044937d628c8ad29be70bfc34b8bc4917b08fc22c8d64888b155440a88bd105603fc06784451be3103429c4def851e0d9a6f6c40d0a6a1ddc5a342a985520acc12744058a3a101429a4c2d918e1982500ca01185a28623bec9890efa26626f5cacd1b9a293a6e1c5811aed367e5258dcd1591366e2cc8d769b131bcc3c24d858a32156a6bcc51910a935be16e837101ae0bf21b7c22506de35ae3c98b069ad306c41ef4d65803a0064022498585fa05ac1b14973896e1c6a487c05f10e609dc1b388cf816205422f1c04908e9169e36f86b886df08942d2879315822c2c1b7861919022b421b7c36f0a5f36bc57a436f958229b41b78323119d0dbe5368ac119022b4410082dd0a5e01741cd83351b221e1c529858d155e01241b782ff1112222c5e3883704a63424095436f958232045688d9114a60cd43c3858d155e012417c805d073e0e6c10089bb146627dc06880cb06de0db4668888917ca2f1c4628d8904a631844638dd709771b9c57e436f87ba0f6c0e082cb04ae219c4368be5123633441b784ba8a5f29b4560820105ba25dc4bd8869110e246c66882ff06da0dc41b784bb019229b451a81c10a5e294c2c8834d0a9625cc3c644bb937628cc33286690976019c48785e28a5f0704091833507c60b2c12b43e9855e2612112c22507d214bc54385a715052ca62288b288b4f29d453d8a790b4e324e6d78a7c8b4f170428d8613140e273c2d3853711ce2e044568b79122e16c42d782f91b361edc3d98661029613741ce835b0966155442988d30d3212722d3c5c10a36184c4e7898f0b4e324c3db835b0b620cd4481878711d6160429a840d14e5324e17282e30b82146c4bb897512f623ac46b891b0a6a16bc3308407081e103426987e311d3236428145a78b82146c3098a07139e263c2d387b70f660e7c1ce83350f0e16142c08a3d14e60334206853511ce22b442985af0d321a6c26e8b188b4f170428d897712ea25ec475885511ae246c29a86990d361a5c2d885af0cc2103c0a684d31ad514be29785a715d117263a286d48b4f0fa42978ab715aa146c5318aeb15da0b741128c9311d235945718dcd149203542d388831116214c5c9853907fe1e44573869d15ca1b8435b45a78a360b7417f81f50f222b9c2d3853711ce214c34e8cad15c9169e16e82fd06e218a431385c90b4e287c4d389e505ba0bfc0fe8b250f222c5c573839d04e21cf41b487b5114225f26b2ca6305ba35944418d7910a535961008c9305ba0bfc676c0d51b9a2922649c32106461e1c2c28a48970f36bc57148e995d60b744748dad1b1a2b92297c3e9044a14bc5708b8716112efe1008d6e970f2b0c2e0851b14de0b745df8af71b9a29541918d9f170d2efe16e82011a0a373452a452f87d2)) (q (ReplayFast.packedGroup 6 0xa3c395829106ce054405e800b001a214c35386c5049d38162d2899b1486381471acdcd156538ce1ce839f0c3a186458b8e33164a1c9c3ce8dea9c67261c6e6899e9c4f290c6fc8ab29c3725a465385d90b7e0dcc6a2897711360e741cf82dd16d233444d282fd1c3622a40fb8805019227641b3887119b609dc4ee870f18d533b65178ced12d2221c4b6891b12c62de45b888f71186389a718c109027d38be39d82769c4f0dcc16e82fd1c4e176c69f817114a219941998e029c4f0dcc66881f705ba0bf44d28b690b4a38bc2df85d91c4d38be4f9839d073e0b741b984051c5b2c5c5928725121d38ae39a82cd045f08bc12a4ced994e35142df85d9145e33b444388c311ee389a714c549157d389e51782dd16d226943f8882506e60bf40648b2512b20e741cf8abf13e62bcc58b861d0a9215341ff8423155a13fc71280cb0092385c219846c9c4b2afc06d8a51016a02bc2bc855b159d387623a8a0e99db0b746768e1d005600a40008b691c47222c41b812a9c3b27cc4bb8ca70bb235141ce839f1c3a38863d98e1f900e213270ec39d073e187458b8b250e4e213270dc9771136329c2ec8d45073a0e7c16e837319a2269445481f7164a20341b38b1710f2187413b88070f6533b670d8ced14a1386e4f989b7194e17641b98d450b4a381270cc4230a8d385e66889a51c1307dc5904e058c32226c1ce839f05ba1fd41d18b25134a0a3c441836716de05446cfc525016e156a676cacf0736371a459c41d0a8d07960f2822e91530b744d282fd0fe202c44208150909b1e74580452b8016003c29543a392ee246442483a3162d1fd64bb8919108220ec40588470c3a0e8e46381c70cd1018e2d282dd044a0dcc0318aed137e27ec51b8a6f0baa329c4b4896312da23ac47b8b71123611a41918b0914aa3734569851918ee31cc3c5885507d6035c1d1836306c207a43f5883f02a2186c0ca866487470e8c0d386bb833219921d1cc7301ae31dc1f5878b0a320b741d182ad06ce054441f883b10561fac42380ff0d36071c2ae88b30cd50e8e1d188a9109a021c0e3861688d317546538969110e23ac51b89fb137e0b741b98cd11ade269417e8959161207d40fb80cf01aa2bdc52a8dcd15a6146463b885507fe0fac35d87e30df220142048ab080c70b74112837308d21fd44d38a1f14c62ba4031808319da0c8c5248dcd158e14643168e170f6d33b616e837319da1edc4bb8975110e23dc4b2889905fa329c1b180d50a620674524855b1b9a2b1a676c2dd06e606843168363158e226c4438ced05f9018e5748a630b4a0b741b980631c0a0c841918a491b9a2b1c28c8e090f6a25dc4ba885511320d843898d9e9c131d046c58ae49c0b287c4d382dd06e6382470287b49c130b741b98741055e2b941b086e71136221c668895903ea1ae4571406395d2298c50f89a713ca169416e83731c120c8c5248dcd158e14640318e1792ee25d442a89651132329c1b085dd0bbe1c4c0f4828f101a21e413b406393ca269c50f83730f6a138c40580871022210443c8063194e17742ef88050e562e1a031c2dd12d2258c443885516e20d8c1b081e90e3209dc03181fd02a2385606783009c130b741b98e0709c638164bb8975110e259444c8d6f134a329c1b185dd1c0a20ec4024e0785ba0dcc40588111082381c65385dd0bbe20145b9c9a5051e2dcc4414e0785ba25a44b1888716e238141b14d9f8f3a2b9a3fac2dd06e61754653896316e22de41b183610f6a1edc1578e110baa329c4b18b790f6e187430f87b506e60b745b88361055e0d8c4b6891b12d2221c47585a50fea1e2c6cf8a031396202c58b884102a2035c180853703ba34126cfc8eb0f161edc30e861f0c1a1ed4157805d110e169416e8e07064638244ff89c71b3d384e06b83009c131e2c2d28e091bf2285c6cfc80b162e21046cf4e099b9a2772703c8eb0f161edc30f860d0f6a0abc02e888705ba33446b789a505fa07dc06a8e071bf23822708c61d0c3e29ac02fc5a500bd381616e8d6f05fa033c0a8405f8baa329c4b4888711d60b741b987f513e628bc58b805f0f16367e0a880d7060214dc598c1f71a091e2e28f8b3088d308941cf839d1c0a11a45318d9f064629246e6878a9c1f24cc428478b958e146452483351b5e2b8c3c585dd0bbe2b1c50f89a713ca1cac402881114922d9c17c85990dce2a94572843917811e2e10082dd194e25a449288eb10aa37b434a8aa515ca1664376878a9c1b1a546464d9f866a298c29682dd06e6367c52480d505fa220c445888d172625bc65385dd0bbe38342a7851910a614e41ff86ab15c61adc3c386f90b3938361b982dd05fa222c41b8335143e269c6d78ae30e562c9442481c9183e2a946138e0b8dfe1e2a6cfca63143e269c4f28daf15c62564441888d16de2de44b78ca70bba177c395880510223734563851917bb18ac5ee4bc18c562e446004469873a0e7c2d283730baa329c4b4896312da23ac419888711ee2dc45bc891b1782367c19a89cb1316280c16e840510222c5c40a888f00be20ac19380d50fca0c0429e8c730a3e341452f810103ba07ec1b38a6502a2249c0e28a5b0cd611a40934d9f9396262c501839d073e0b746688d6f05fa033c06a8b791b3e07ec101836e9783382c19185d5194e25b448d896316f225a444388eb124a) (q (ReplayFast.packedGroup 6 0x202441d882507df367c06d8151060206740fb855f0ab60fbc3f548639a8a25a44b1888716e22612057c9d91426266c2d282dd06e602bc42c88270f6e25dc4ba8833110e259444c8959194e0d8c19a8ab90bb222a43c2819d032a04b437c8049153d21666a280031a7d209e30e861f05ba0dcc090896912c6221c5b88b7905fa0d8c1b087b501960fa2090c61d0c3e0b741b98ca70bb20474592880d162e250409087b512ee25d4443889911520d8a090c2dd06e61cf415783610e5a226c4438958823b0b745b940af9426266c16e8373023a186402e897712ea221c47b8965134a0bf46538d45015e17646c780da823b38d4521411980c61694112839f073a047452e8a6b066a0be43c38d910aee163451d8a5f14b6186408c81210bb635140e286cb92da246c33241219396280c0908b170c32262c413896d12361b2c362c5d91b9d048630c843909fe1b143d98977118623dc23981210abd046630c89cb14060b741b981191016021c58b884110b221e44318d3f110e32fa431c2dd06e6209c4b48963110e2dc466882fd019605441b381dd051a081438f8276904f262c5018ca70bb21b2e3658b248233186421c84ff0d8a1ecc4bb8887118623dc17e84730232157a365c72b0de62992362c73f0c2f1b9c53344e58abe155c05d80fe823b018c112811d10c6185c191832107471fd41ce839f07360b741b987a506a22d9c3c285910b1a216c4ff8987148218641d1896912c625b444388f716f2246c26c85d90bb61b1436581fd10420c0405780da874718644c389ff073a0e7c16e8373194e35142ec8827164a0e8c44388f709ca1fdc36544e5901a250430c880709ca1cb2413c72b1aad185e08e83230642290c6e68ab30c32284c4cd87f5073a0e7c1cd82dd06e61e941a8861712d2258c4b6888711ee2de448d87b309b217642ed86c503fa0c0405780db103e209c40880ff09c2157a057c0af0a4a156a362cb250d8a2c5a30bc6191426266c3fa839d073e329c6a285d91ace2c94414884907462c5c0e388f71c0a25ec48d86690c2e135429280ff0abd3816509899b0f66201c7024d678e56351e6d78ab89a1303242a44beb85b21dd2440c73515f5218e112835100c6047455f832314a208bc51789f306420e741cf839b05ba0dcc3d28247110e230c47b865f12c625b45bc891b09b216fc2ec85db0d4d197e1918abf048e23dc461888714a208bc1ce839f07360b741b98ca71a8a16fc2ec86a7122a2de432f87b28d4f0c8c5288a2f13e626dc55f86a70b1e2ab43658821164a38940fe83008d97212458b81c709fe19a2353c32314a228bc4f989b70642371456786a704021cac1808b250fe2212458b8825038e036c29286168d4f2afc51789f3136e2bcc7148e190192151c556830107fe07f41258b2508ea13fc58b465f945e27cc4db839d073e387a272c2010e560c0459287f1162e209427080db015e157a123ca51045e28bc4f989b7073a0e7c4b489771c4108be30686191bc22b3a08ecced0736047404f809d0142284c19a87871b2215dc4ff8a170c3235d448c883310d204b46848254823b0e6c2d2811d106621a41178123007600e401e812d066a07041f082cb04a9048e1b982dd110e0bf469f8cd103ee26945b48869073a0e7c123896312da2dc45bc891b09ca1ecc09188a9100a0d9c4388e2f1021048e3d9839d073e0b741b985d9080a19940438b170246218c4408e2b121d13961ce839f05ba0dcc30e8e2c848f0dcc16e888705fa032c69f80c912b226946688b69073a0e7c65385d9115220144068e171022250430e824706ce22844be87b3100e1cb2123c88716d234fc2ec88051022187443887f1105a16fc0fb89311066093c13b8855100e1c5429183ef0f6604044bc84e50cbe13fc09682470d961a9c66d8d668d4f2ae45598a9f066a249a117c88706e60b7417e85a50d4e25b448d87f5045e176c0b886650c1a18647138b2b96ce216e2bb8591148908be353896d1236258c5bc8b71110e269416e8b69073a0e7c11786c58c3a101446385d91af619a2117c373110e33440fb82dd05fa26945b488691016021c40a8b17104a212c431888110062c9448780db038e176405a866b10aa140434e82cd009608ba353c373110e33440fb82dd05fa26945b4839d073e329c6a285d91152201459287f110e2212441281c701b6001c05a881110aa18741278367113e228448d897d17d5093e3898276823b169444d891912d225dc65385bf1c362224441888b166e2f1c5b788370d8a047401f803b00722764095812d0192196c66d855f13b904760f28ca70bb20dcc6a285a51a8e04720f2c02b00520004095411d8f662dbc65385d90b7e35141ce839f0b4a201c35388c7180213843348e05073a0e7c1cd837303ca07f41488c811ace157c07c811d165609320f2c2dd100a2034404883b10b622044a082cd0e5a08040f28d670abe155c07d811d0a46054412687eb03c20d9a0f2c5770a8e0ffc12781e50d6538163ce8abc8d4f0e741cf880b162e21043534d47873a0e7c16e861d0c32196c4058b170cc621044168b25051e0d9c0a88e011a8d1b1636287f593b236444e346c58b4a386c4448bc7110625a465385d906e635144bb889b073a0e7c3fa8e3307461ecc70286a71b22261a353cca70bb20dcc6a2839d073e0b74592880703fa) (ReplayFast.packedGroup 6 0x2612091c36f11520e741cf82dd06e62da466889a505fa07dc09185c50c26329c4b4896312da23dc4568b7912362cac42c80cb0c2635d433288cf022e00fc2af8b4d99022772595cca712da246c4b18b790a5a1fd40b8cd75080a199440881711ac5048e29689e11436386c6c88123148d22a61ce839f07360b741b987a506a22b742e28ca712d2258c4b68887115a2de448d8b6919a2269417e81f713e628bc45489c390b2032c467c613080a198458b8b250fce12cc29385ae915328bc4f9861314a20ccc26c436f85ba0dcc1b788451346278450d8ab50baa329c4b18b7116f20d843da87b709c60abc30f8e06908b1714309881d994e2ef43db47198baa329c4b18b7918321eda1b7c2a706de2ad42e28ca712d2221c4ac8d4686df0b741b985d5194e25a44b1896d110e22b45bc891b16d233446b789a505fa07dc067836f0c26146c3d985af10aa137438b83f30e32004624e88d300ce270c0084719896619821b7c0cf0baa329c4b6891b12c62de44b488eb073a0e7c4f08a1b06dd0a9e6168abe80c713741f98b188013018c0048a6f15860a9c30bc323103a2c22153c06300122b0c5378a37137e2bb42d282dd044a0dcc15388631612185c44488831116223459b88c516e220dc4b7836306c2329c14785d90fe2210405b8d9114aa21142c68ab1009204b409581c3119d02de0ce80b702a1185e5618b0910c628dc4fd89bf05ba0dcc66889a505fa25640fb8af70e3225a44b188c316e20d8c1b080b11656185c40688a91c2e21e404182770d46215419a8523183a1e1a595cac3103b364452a471986e60b7417e80c910c628dc4fd89bf194e16fc2ec8cdb0a92153456985910b1a0ffc52a8ab10196012470b8523086a20744d2880d10f233440fb82dd06c60d8445480830342093c64442a780c600245618a6f15da169416e822506e62c24153896912c6221c4618b7119a20bf44ac8af71b22295430b885905ba221c17e8a55019629bc66881f7134a28dc4fd89bf0e32203470b836710f20ab413b86a310aa148c56986f31b81185e06481f51586185c60e858d156201242808b2b07fe11d2595c473087a379c57f46178a960ffc2118ab1009235c2153cac314de2c242d28373194e35142ec86171112222c59b8bc7118a20dc15387270f3a2c12153cac3146e27ec4df8b251b2229544228c1d0b1a2ac40248885130a0ac41538254930b2c5c486c4ff087211ca442c1a3033204b2422c5bf0a92151c42280c907fe2ac40248dfc908b151c1ff8e191aee2bdc63e8afe8c2f16fc51b89fb137e0b7466889a505fa07dc40680c910f2336c2a4854d15a616442c683ff14aa2ac406580491c2e148c21a86170e320d9c40ec89b118623dc23686590aad1c660cf88a88c2f0ab413b824f0e2a2074457400980c61694112800914c62adc30b832315d2198e6c88a488c2f2adc50f89a715d20cd43c38d910b1a2924552804900c20fa64b4888712b22e1a030c2dd194e1304057811902ea05e469f8061025d04662f087f1121902be0fe89a50522221412b400980c6169416e822506e604640048a5d1406262c057832107d21edc4bb897511ee259444c8ca71a8a0d8c1b085d9051e1fc44208a6b05f21e1c2bb858d14be296c6cf8151033a157c21e861687df16443c343e98642186452f8bb514d502be4c58a0305ba0dcc43180af0f6e25dc4ba888712ca226466882fd194e0d8c1b0828d03ba02c42ec8809101a1fc442b8879108208140a8871f010609da057c8631396280c16e83730c3e1874057896912c6221c5b88b7905fa0d8c1b087b501620fa2057c61914be183416e8373194e16fc32c8a6b0aee336c6e085470ad603241ff843108f20bf452d8889118a11aa004c2dd06e602bc0048321064604843db897712ea25ec44388f71132246c1b1836112ca169416e8373194e35142ec828f045e1fd45b3859110b635d44c38984845f16944db89f3145e294440487f11046210411783ef159d08be5188de11b8a191c32183ab19b1065600d891e82431864595811d845e2942004c0af0b4a0b741b988630cd2001c4b48963110e2dc45bc8b6919a2269417e895906c60d8402e87b50f6e07dc05882af0c3e054441f884110462d3406d82770e6a1c6442a88450012209c50b8a23144e1b846e0400790c60b741b98ca70bb2047400387b712ee25d44bd8833110e226448d8b6905fa0d8c0588d75164a06544044007994e196c30c860d0b7e0b741b98663000e027450b8de119b62d0c4ff80c901f233740964007994e196c30c861f0c1a0dcc08e85d910c60b7409087f1000e00ec01c89dd108237840a889c706c604b4419889a90c70b741b98862832b22a446d8823032919a62d282dd06e619a44b489631066221c5b88b7916d233444d282fd06c60d8402e87b50f6e07dc05882af0c3e054441f8841104620ac5a680db020209dc38c8855108a0024413809f013a04b2334c5a505ba0dcc65385d9023a28bc5b987b712ee25d44bd8833110e226448d8b6905fa0d8c59287f1016222a446d8825032b02140ce819501b619a409680490a052dce65383730c1a186432d8b730cc7198c4cf8de1130d2dce4f98120815f169416e83731336284c4ec8abf015e0c8c5218dcd1566186402e897712ea221c47b89651132329c6a283630bb2359c4c2c8050fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c53e8a7f087a1d0443043a3873e0e7458b436f8e561bcc53e424b92ca281c4c787a906ea0ddc125836f190229dc3328661038612f45928a07139e0be419a87870b1a29cc27f8b170de61b9c53e8a7f0d2a10f411486cc86df364451e4249800e0894543800914ea05ec53d82490bb2176c19287b705f20e7c1ce8daf14fa281c4e7898f0e560dba192c5bf0c1a186432d865914ee15dc5a18dc119b615ac3c3854701f20324218832102620ffc23c8a3d14e604a45bf846a8493002453a8a07139e263c53d8249147a0c944b6891b04961edc1cf839d066a36bc3c38a7d0b1a1014332866114e62c5c0e285010e562c92192c00914ea281c4e7898f0f520dd41bb83250f6e0be41cf839d07460dbe5928b170dce300453f432594f6092e30c8c8114ed09260048d9114e905ee0038a8282471bd435c41218f6e0e741cf87a90cc210141ba84bd164d0026503898f14f617540048a790c26146c541812112ee25d44bd896511ae246c3d485b10b5e0a5425b837706ae019c42a88d307e61c4424e84d30cc1048653c851b14f6184c2ea8a07139e263c3db87b3073e0e746d78a7d02421ea414a83a306ee0d5459285b1162e22b448a8404824325a44b188ad0b6216bc0a6835b09ba349c42a400994f6175452b8a83024225dc4ba897b124a23ac4b2891b0f52002440e836d06ea0ddc09141219506295c1b7832514f6175450389cf07d225a44b6896f11d6246c202817b0f6a1edc6d7861f109629f439588110242236403280d3038a14f4335840d0a0505ee2ea8405073e0e7423489cf073e281c1ce881510562c5c41988eb0baa263c30c861709b20ddc06981c50a6e05ec3bb877b1a0a0d7470081270496092440b43e994ae29ec5418009103a1eda192c36f14f628f454185d5140e263c1f4871712ea25943d4837506ee0c941d18b2511211c5e02e87b71bf629da1f4c5d50f4a0d441cd839f073a00244b1896d16f2246c1f446af8986145a1b7ca7b15061c5c1b7896912c625bc4198b7900ba1ed43db84e314ee18346fc8a3d14f6187c2ea8a07139e212c40a882b1b5e29f439586af0241212e19a87411b1629fa1b7ca7b14ae2a0c38b85d50f520db41ba837706de1edc4bb897b124a23ac48d8123931e281c2ea8661097a2c9446d86650382273c19a83dd07560eb441384d11b5e29f40918502904f282400c801d0036242a1b7ca7b14ae2a0c38b881c824329ec30e861f140e273c4c7836f0241207653d861914ee187430f85d50f520ddc1ba8a07139e263c19a83a3164a2c5c1b787b512ee24944758daf140e273c4c78a7d024629cc2c08e0a8e2f17543d2835107360e7c1ce800912d2258c4b6896f10662de448d83e9080a1c5c234c6170baa19940e289cf140e10142344717939e0e741cf8a07102a20ac2ea86190c2e1364357c37701a607140bd8e010251185e3958c9289b3273c5038469962e263c1d18b2487d30cd450389cf147a373453b861909b1002619a839d073e0e6c2ea8a07139e263c3d4836d06ea0ddc1ee81c107462c9458b861d0cca24545bc87b30e7600221d1c72919250dbe39e8008824737b4206872903f2316429a4121962e2c9439280098f3a2a02003c2250012001c53781211586185c53789f5194e25a4443895915ee36bc584412193ea329c4b6891b12c622b44b488eb15c227ec4df8aed05ba11a428d832310aa2c2452a81230b5e16c40a3814d02960fcc3328661038e134c42383e90d4a1f8a003c00906a208943d28007064204845318a03139629842e28613108a329c1cd839f073a25a44b1896d11d623dc5bc891b06de29745358d9114761e1c2bb866514be047c678436f8c260c8428d87e509b104860038009044a0c8c09083a315aa2ba45248d9102462adc3db85cb06dd0e8e4228add148e1abc091811710390dbe5de8ca68243001c191800905ba08941cf839d024227944d38a1f15aa2ba45248d9102462adc2e5851b194e25a44b18855115a2de42d785b10f6613740a68b1709762e1a090c00706460c84004822506de048429683a28d5f36445234121800e0c84191822500120dbc090839d073e0e6c1a887a513fa27cc5178ca712c625b45bc891b09b10dbe1ce839f07360d443d28063022e329c4b4896312da22b45bc891b06de184c3d986af1426276426c46af8c2623ac1cf82dd0a3621542d785b109ba1c5c1f9814707d314d43328661097223421b7c9e11436291c26c81239b9a319208bc5d51a6d018e1ce839f05ba2afc56e89fd13e628bc28d8613194e25a44b1896d10aa22b45bc891b0b5e16c43d984dd0e2e0fcc0a385551016234c425849d038e12cc333400780120b741128373000e298c501898b139629842e28613108a329c1cf839d12d2258c4b6888711ee22b45bc891b19a20bf43d98a6b066a018c52e8d910f0e28ec2bb866514be045c67840638a36033c42a85af03be018a003c009044a001c56a8ae9066a048c55b87870aee319456385211b5e2b8c4ac88830d5e2cb2091c5cb07d2329a003c009044a048c4228add108a286c4f089a310c60dbc2968859148e209c3db897512ca001a42cc84510b2258c5bc805d1b9a2b1242cc8450a5a001a091c36f073e0e74454812311122234462896f194e351426085c51346278450d8d91066a291c3c3857719a62b1402480af164a) (ReplayFast.packedGroup 6 0x225c64949d185321ae244bc5930afa165c3ed839b190a27445e289ad131226844cc8201112d2f163ed8df30f59274637989d097671f6c3eacc930b1215f4559879305f21e4455a86e7157a188c2908dad157504060038bb302022c1c1b682dd137228c45cb85f90a262f1455f87d51ae62bca61cc3230cb60354441888b172630e43bb8519191a2b3c2bd8aac9873214c29c86951872103457d876b0dd22ab26b9c2010f261e4456e8b010a361a5c42989211106196c5288595168e2ab23eacabf0faa1e4c3c88add1602146c6b98a510b2a15fc6ac8acf16b2195431184f91b5a36fc3b54d738cb60354441888b10a62e4c34e853915f60ffc65a4bc585ba15cc2c58d730f262b3c5288add0a420c8c3118dad15f6380c57982010d2e2f146684e03884a32d2700c0a3013a38726fec5f50bf217a4303899d172d04060808b06966311cc23888c7166104061ce839f07360b7440d8101157d37ce34183df05b233e238bc3ff0e2d373e3118ac897670e741cf839b05ba001c6e789b914622c1c3ea810106da2e5c2fc85130d121a4c30683d303ae1dc452887331766196a080c7d516fe294406a83230f261e4456e8b010a36040457982011be5040651889b90f262b7428d87d50f222c0451789f313a21eb437a86df19f22ab457d82d91b5a1a741ed83df0c4e188c470832106660704405883114a220b4080404183ae0ccc1f0829b0732063c0c58693028614540204dfb8a261a4a6fcc7b318021ccc57e86df0daa1dac35f85150a260fdc21349d18faa1eb44e88cf905b20f7c34287749be30b641ef4de78a3616c26e7c39b000e26e45188b07157e1f542fa854918ba2e5c1c985130d260f3c0eb83191b1f03040784d718e42360a6b7ca530fc22dfa5afc51516bd206e3ea881a851b0774146827683bf077c102465f8cbe2c5a5cdc1190c4e360a5b4c89b12ee35ba4c3c7df1b2100a6015802917362da4711898691fb20e447e4d6f86c21c3c3da45cf8b9e17446c14d63915a16ba6abc8a112dd351e3ce8adc9a7b05340a380da919f10e44674d378a72349e5c988ae99db075c3464cdd8bca152266ccabd1556146432ec0d51be118be32e862e99a736043da4cbd8092146406a832305ba23ac419888710aa14e409582ff02f6269420483eb01f6382261fcaf1149e30fc55e4c9b86461fe2649c7df16cd225e19180d5081a225a640cb850a7131ee28d8dac98a315f45b34c438fbe30b62c98b66983b2cdc4284c19807200f44f3820104a52ef606a8c1e96ff075c19983dc8c8b2dfc05380ab0c8a1a4a4fac1d713e92e1e34b8852806f00d401b86bc96ff029c055869096e700fc01d855c966312e46c14b2d84ae094c15282cc9657019c46f4b1d85ba0dc47094a098afe377a4fac57f191523460f08276800f001c3ee88d0938710f44dfc6c70eee155a4c5c5db06ee1ea24c2c919197e1b1440248d190c22a0a148c2910599233e1ce839f0aaa360c4a587270e8522a635082270d91218e1fc84c50851218600380090fba2c2242cc6a30e591b2e3658ca69097246c333482b844631ea40ec51b0a69140621a85008e33108c353471781921532353c5750a8d19a63c98ae0849f15e42a441e983d2093a32fc2011c2a12ea001c003194d196e1918c428cb3000c17e45d98e7e10ec65e8c008a03148c2ab44d9980a152a157c02b005a0c02153c43d0abd091e6538c9b0cc108be370878882e314642ab416986761e2208ec5811639018e456891480bf0c8c0bd89a51649002600387dd001229ac57482a706420c8c08e8abf00be2b74031884480bf2ba42ea8ca712da246c4b18b7916e225a444388eb06e60b740b487b70f6a0d8c1b084e30c3e0abc02f416994a228bc4f989b715d20b741cf839d1c0605c420283010a6e2cc41d1411d94d60024153832315d20dcc08e822f13fa329c4b4896312da221c5b88b7902d108be5358009054e2ba4191811d0a5a0c841b982dd048e25dc4ba888711ee259444c8ca71a8a176426c836f045e0d8a26cc00914d60a9c123897512ca2ba4296865e848f29ac00482a715d20c8c08e8373048e329c4b4896312da221c5b8816992361edc1ce839f0f6628bc4f982dd02e210143328301074620440fa81f703fa0804439884715e6071c0b4836704ee1cd42d38afa848f002453582a7064616fc57485db0bb204743db839d073e0e6c296837305ba197c123896d110e230c47b891b0d4d0a9e5748a6b06e60b7426c82a7157e1c642ea8ca712c62dc45bc836306c21ed428087b689b328bc4f989b715d229ac1b982dd09b22b744fe8613108a329c1cf839d12d2258c4b68887115a2de448d8b4b05fa26940fb89c302e1185e3f383a28a030abc70844d98a5a33b4431852d19da19a2004c009000d134e2188c0e87d3171c1f4446996021a5c57943f38a8e38641ff8c7d15e504060248c1f025a032c08043e9828e16c2192c04908e1092e07c812a849308ec18b422582fe030c07841a985ba0dc469e417b85ba0dc462840098fae2c1a003c007044a2a1c0048a7514f6295c0bd824912ee25d44bd897d1066230c47b89311236092c2ec85db064a06a21b7c375051e0d820d4ca75140e273c4c78d91147a0cd43c287870aee163453b8a73009224341b78b251012208c1d183e9162e03f40e181a9024e367c06e43e98de6)) (q (ReplayFast.packedGroup 6 0x2de00d801d008502be55f8acf0a322ab43f08b6f0ab615743068431087a2d6457d87690ec61b52030ca2f136e0dcc1cf82dd0cae0c8c03080d50cb6220c445888d16e22e4c41b896f194e172c2ee85df07d62ab40248c1f02560724423884910762c9405b8dee80c30c8c51789f3136e0dcc1ce839f05ba195c55f85870ae62ab4567804900c225a44b18887118623dc5b88b791696269417e817b03ee032406580af15ba17942a683ff04da11b446383a31b06243c3f384b30a461a8c1fa426d886a10e430b406180920c8c51789f3136e0dcc1ce839f05ba329c26080611106222c5b88b6f16f220dc1368c1f025a034406583f30a4202bc31188530aae1a8446787b287e713042f0811912120a3c41d80b706cd09b60ba81c9108e212440888e30c5610e469c85e080c30dcc653832305ba2d2c17e817b03ea032c2194041800e0d4408087a502461f84322839b008201840808b3107e50186003835102021e9409187e10c8a0e6c0308041808229420f2c1d70285018600381010fc219141b9839d073e0b7432b811500a2018406a865b137227cc5178883111622345b7883712de329c0f285bf0b96177c5568add183e07040e4868d108e18343188811159e10e40b84061800e040409187e10c8a0454028832306e60b7455f8b5f155a01240308969110e230c5a582fd03ea07dc06480cb145e27cc4db854b07fe169c57d8471087610dc30b40af96f2148431185ab0f66155c36f8d2480c31f84322811500a22afc5af826d11062dbc45a8ca70b7e0d443d287e10c8a04540288abf16be2ab40248a2f13e626dc191839b0cae2b3c4a08afb015e01824a0c7e10b4e0a7410c8399003e340c0c389c90d1909b665383730b7e0c8c13648b58f4a0d4465385bf0a92151c0c580f10732030414e856d0ade169c31c8c0483cb26c4003412382020dcc1ce82dd000e048c4a088b50cb6079457982910fc226f628a8c38916b0e6c4de41e586e60e7c16e865701aa196c441888b111a2e4c4b78ca70bba07941f5cb790fc228bc4f986a908c614542bd86f5159e1dac28c87330a72214c3d983eb082218ac45a83a29283048c080839b000e25044de8b3186e60b7432d888d12de329c4f685cb1a8d25061cd8007128226f63f089bc9283048c0808373073e0b740038657022a035432d89b914622234028896f194e26c40f2c1e51559173e21386be8247040400381230b9e2344528858b157d23461ce8323157e161c46845cf87361f844de8abf06461f8432b85870ae62ab45678049166202bc2e747d58e8a1b5a2e7c88d12de329c260888316f22dbc51789f3136e1aa41cd82dd00c22bec2d387d501a204644a0852110a5018665380490646173c0304b31809228bc4f989b706460dcc16e817b1696269417e81f501962dfc653896912c6230c5bc8b3096ff0dcc5a581f50cae10ca598c5a715f610f45984433934a28bc4f989b70982169c08c8e171b062bec2908433178126c63f086450a2a1bd424884210ed61dd439982d900ee075434986910b7e183464f8ca68247001c3f0839b024626f41f9c00702020e741918abf07e623464d8829186460dcc16e8889110622345e38b7112de329c26089b7145e2ab4579804904021c7c395825304ae0a4443d887d10e22c940b788d106cd0fce1f98b7f0b7e25a46534b7f8646221c4d8c95915e50fce28a87e10d1218344d8888911062cdc5bc87b30e661dac37483f315f526c619189b084db0b741364123800e1f841cd8123137b2dfc52849b185ba0dcc136cd0905f9048e4dc8abf000e1f84322811500a20404091888d12de329c2df826d13622ab24a0c4c1101a2e6c4a087b30e161cb24d8c88d12de26c465345cf8c42173a4d8c5bf073e195c68481e5945e0c8c445883703ca01242608c1f02ea072442480af16491f56024888b106e0c8c60f812b038203e41ef8d0305b20862297c50d18190abe3ce8cd50b7909b63f086450a2a1bd424786930eea1dac35c84f703a20b5416c801b0431048e00387e10c8a0c8c080837307360b745a582af05fa07d40fb80c90196048c55f8cdd04da169c2a4854b0b7e17dc2f98ca700ee258c16c83df0ce61a143b8852f0ad613dc602452f85ba2dbc429852f159e2b742d5c6230aae00fc21e84350872289c30b452f9546283c4eb8aa915421a7c310861684db1f84322837305ba33742a485bf0bee17cc653807712c60b645b88b7907be0a7c342826d0ee20d9c39987b30b562b72080c2dd000e04043ed87d5112e2b044d8836d1926165c2be859314a62b4455780d50cb614644458b930a72103429749b18faa1f6c44b8ac1066a28d44dd89bd146627dc1cd82dd1ade0f741ed83230382075416c8077096203545b3857d0b262b445578cbd0a32307c4bb883117022f9429c805f05fe10341d181f515ea18ac6fc48978b122d9a3eac2dd112e1f54649857d0b2e0db43ed839b190a2e1c4c489a105f2196c28c86f30dce220c42989ad0d2a26c25c3c5930afa165c1b686570f262e5c3c88bb3178a220c4458b93106e309c5258a47149e146c5c34c278a5a0c8c06a8c3f184e214c34b8cd91599309e3bb8519191a309a61fcaa7066a01241258318978b14b432d8c3f1496291c520869704022d1c28d8c1c97671f6c3798785079a30da3eac7db05ba1f5244bc2dd1766) (q (ReplayFast.packedGroup 6 0xde61b983790742229440241738d8a198433284ff02e62c9a696c2db0ee933ee28a87e10d2533e603389430e5904060c580f08027004c08045ab802616aa05bc013016d048e0098122917b004c45e4cf78026359258ac013162902460098090811f004c04740438026010a4afc01312bd024e0098092808b004c02249e38026278a023c013008d256e009895a99d3004c67d4c09802633e25cbc01319ed2e360098b9680ef004c03b4b5f8c461eca599c18102c1270614b82829373004c022804306520c6a4d6c18507bd06260c481d893530c2418683450435268630c8660933b08a415486c883ff07fc0fc8b20933334b4181499586620c724c6c5931aed26263a9824292df035445549058b26303247dc1110631225e3ef88968007000c5a540318092178c26a8470802f06cc08940158dd62f3a009c017002a004c0188335123d22ae2068b8d136121862c987828efb10f4290860f0aad193e21e840d064918ae0248b5e84bb18a43db41e582220c7a01ac62b180100c600b8015002600c401a89c1123e1bfc14840358062005c00a8013006a309c48f403583ca00c400b80150026241401a88e517aa03e448f8017002a004c3278c0d121616342c98581133a26a44d085d507e22ccc624403583ca00c401a8017002a004c4dc864f181a242c2c685930b020b741b9899d135226842ea88ee83cb005c00a8013128e07946f7891e83cb00c437f89b8806f0ae41f04031802e00540098031123d00ce2908ce8806326244cc8035002e0054009864f121600c4019894d03ca1df4604803704ba2f5418c8995075e218212ec0150026044c04a86e7048500de009831706360eb40894033935200dc4d680150026005c327890b081a302447d825d12de24a45c985350b8217544558793128d00c601b89ad002a004c00b864f1216266401987df120a225c4ce840d01aa381c494892b1726223429e85390b7e1dec28d851905fe22ac01282010c6215f44c6856b0d1200c4274842a9c0f005c00980150c9e242c3ef8897133a25be01b89ad081a25ba4d8c20113621de45a34989855626e212ec037135a005400980170c9e242c3bd8519137a009412e89889c0b06b41f04dff8e6a1ed26fcc4030d321aca6dfc22304cd33a6311855a980714343b54b5f886e11c24dac0f91805243e31187b680df1484307855a806b005c00a8013006a253448f8321002e0054009864f121601bc3bec59119d100d61908017002a004c4dc864f121600d4037c905064630244c64035806a27043be897511ea26e41908017002a004c037839b006626a402e802504bb1614487406f86420c6407c810913420fc401989a8806b1df447a832113720ebc18c80f900de00cc08489a9006a2682037c321075e0c5c18c87c7002a004c00b864f121601bc4828323131a36fc12e83e1035a044c4a781d88efb00540098017064226e4327890b16be27043be8905064637cc4c6477d8642005400b80130f8e248c327890b006e26b408a8df311f608043cb877d136a1a5c5a34df38f8e2ee63808bb89873175463b4b5f8f5e00540098017064226e4327890b006e26b45af88fb064608044c480330012239461c803313522e044918037135a309c2ea8ded13312d7e4dc870116bd37be3e9878496bf0c845af4dbf86420a463e38784806b361400b80150026183c3cc88aa806300c401a86ef052136de28c855c9ae706640cd87b69adf035465e4d41866604245ea4be3821215fc5f14d258586090a684c2c504853376121831e89ab135428244d78cd6135c2814cd98b961ea265ec51b0b9614da64fc5d5194d32162bc854a89bf137c3634c8183fa382263ec62b0872155a61fc5e50a9923be06a88ef189130e63ca8946937b03544de40338b2e00ca613c34d0b3230363ee8e0a936308044d84c098e022d7a5e6c73b10212f163eb8c0883cb15dc6744033869a00cc01881e49767165c0f248a386160ef4186449b87ce126a35dc51b1765186e30d86ba86fb1fc4451837c976703541f94b9b873e35025c3c23507560c725c2c7451b0d2dfe5c088e10d5614d25afc031006a0b6c1354b458afa2eba598c6990d361f8a4dec2011bfe0bfa4d8c40d168e0bfc3bb8c8092df005c00a80130dce1c044808c7d11f52506477853c921f00cc0188e3092131cac34c869b164123f647e812a8eff1a3c3bf868a91c71b3407e8dd691a3103c2038b20919f214c4b148b58ae61522423c0ed061120ae2ae86a798421b32351c43d00921b3432fc02708e5185e37f84908bc310fc2208b188b570e541cb80768967146c6db445f87ee117a236c82b0f6910d634d82df11c110ce197831687eb15dc2b543f386e6172c1f5c2fd170a14da148c2390672099a136c0cb05c20bf20e4c7dd1b5d048e2a4854b031e2f32080c9f9168902be35a84ce80c3107c353404182020dcc3d2839d073e0e6c16e800706a2048c3f0804100c226dc4dc8a3113e628bc5798201039229442ca857f0b16075c19980a5155a2afc1f0840d05360b541cc818f031604ec07c8105020602bc05b89211106134432f86b283932bcc1b9839d05ba0c8c4688959137a0a42030c3510f4a1f841cd89b91462018452885950afe162c0eb8333014a2afc1f0829b05aa0e640c7818b027603e40828103015e258c65385cb15ba02dc286863316b1) (ReplayFast.packedGroup 6 0x39be3b2868c87070e0c1c080769cdb12545934e6b8e3e2b32734c3a5062d072e21e8c8880d301a40e5401380d2004a2d5c0690b55048e0348122917b01a445e4b1580d22c5200dc069003500660348018803b01a400e4ce980d233a267ec06919f930260348c08985701a46154b8d80d22e32028c06900a1014e0348052967f01a459f407780d201da1bec29506f917c603485f10bda01da730c32d1cc119a63c786689ccf0a7410f419580d200740ca4e6589ea13e46384e639aee0c7a730c0690026211a6ebc06906361b646eb86d69cbf10ec27f84729cbb01a42f985f700ed396e00f8b57065e03044ab4d178f72323c71b48e580d2006c00c801d11c930861a58d168de330842af43fb89de0fec25642758de209d272cc10f063d395e10489f09cab00840894de9836637a2729c6df0dad3946226856a9c9f1cd45404d8d8e063632726c7e11a31392e0eb869090e321c44024e4985b20f8a723c0691bca3022722c0690eda1dac16c851318122e343d6410d821a023a595c5d50c32321c28c897712ea25ec47588f712ca246c63b8c730aae1ea44d0840f02ee11043958b2a8d5f139c3574e438cf61dc2720c235185d38fe12086d6929323844ba87ba8c2f13d451c41e783ce09da26ecb79115a1edc3d985af056a13744a4446180d21bfc28a8593181a1a241a6834b00a2185c24783f708c138f638f8a809c732a4c1008a589c5f01c43054de9818a058205bc069003202da08bc117156e172c56a494780d2006c00e8019128d375e0dc8b3e891b0ffc2464d8d809e09a26bbc2c5137928c6088856c937b01a4518404185ce0102302c32313790fce28d83f280130b9c00446018c0201cc302437986f60de2020c245008107fe01681fe8bc300fc2f043f385ba0fca004c7af001133de01e8dd68d770b7435d4caf813e32ba665c9af1bd131b634e8c6c914b1d3c4524b8786622e1a0f4c28f03d1111615f8444992f13bc71749c183de2702625c48d09d21242480c0690036006400e8900982330444ad4017818a005a4adc0690032007400d895a96d729ac11c8afa947301a45b54a31803633da512c83911e101a60348a25039228c251ac243145b0ca41d78316945317546e48c769443007c1078b96943b032450cc32f061128564c58d8294231ea433282951ae605ca506c6130b8a19824e2cb8118ed255630c88f38abe0d7c02e487782120cb418d4827803e03c240ccb971c52007c70547739c2631aa303c6f306b10c0e30e8c0085630d3c3c440ab8f8e3642054c1ef04350226118831680d301a451c878f146a01a40448a38814f1ac4181408d803e07b45cb408b804610b2044c71f192d01b6064836d061101ae3a087b5056238da034ca31138a21dc50a8a2d0d5201a4036806b011225542a488f31401022603588f300d6312c05580a90dce1d143b9406b938a21dc50a8a2d0d5202a4053806b00d201b451486950fba302c6258089004210a42a680e70f3e1e441cc833507c5022651488191432284421e85910112044c0458607144202a4053834107c20e6c02e897716ae24c4665408b8b2220640448113145228643038a210c32284421e87af011a194c51680a9014e022c034806d104e03c42a6842907f20cd45ea83e102c228342de8c890a422872500cd9117ce03c24aac02112a92066516806900da336c2bb88191b9a2f9c214802101e1271643b8a1514022712502cc8f0f7127163ee8ce31389280643b8a150b1a35dc479c7d311e521de43b8a2911e621dc51487d31b1921de046808b011238e451a8877104e1f4c34a80a9014e0cd41f083e3141a0db43c28bb90dfe28145088201191a2d1c1918921140214644294e399c72181c51085d50fba0cd405480a707c20f8c1cd836d1c7732843da4e39815602a439987dd0ee138de34a86c891e728d437388f29c6b07b410d4e3392ee23dc6c24e3184d609a40f6821e9c5f0fec21546078fc2181a70dc5210c46311a322c01f02c1181e3038a150c8a16245184cab8f6e068c2ad4ca58bbe1ea2204c5dd081214d2303ca310c0e32ac51c4b7f8dc21e12208cb7f0821181e3f080ab0152029c717868f0c1a181c6524c41887a238c45f46079c3602ac05387e11c5e1a3c3068607146a191428c897711ee28c42c98a11188e31045144e2f945a28c2716c0fd0c5a156a715c3311a0d2f765b78b7917b9386e50c8a310fbe386a709c97711d6384a62fc1f504a5181e3ec860696231b9458846078156029c303868f0c8a02240468a310afa1e3c62f46078bd2181a714c30b01822e5a713c1c30cc9097e18f825f0631389611387ea96572cac2814e2391b6140a710c93312f231aa70fc519196d38765b78c469c3715f43224a0d85ba283270cc5211b02243a70bc4310b9138561cd8ba69c27372429a4bb181da152222fc48f08be124215bc3a5065201c4708817f030a0dac1ec879f056e2ec41834e1186520c22705c31b1a4a0c62704c02101e5238e5a48b6f137e155c2af873f0eee148c29288e2937f2d245b789be9c0f23544bd48198aee151a0d5c527103105f62de87a1035605f40b044bb91ae16bc6f387b709ba067c058816b056a202c40a8b1710821fac25d814f05c623826f7c2710e35359628a85870d1122963758237846e1b5a0e5c7dd114a0f740e58076914b1f741d0c2d907b5)))) (q (q (ReplayFast.packedGroup 6 0x1bcc103448199b615dc060856e840f0ebc0da86df123a108c24082071df2242c77fc39b1ded004e1948013060d3be61d781b50dbe2474211839b1e023bda42ecb01155a2bec5358acf14a21a7439a843d10b93bbe5558a6915f22b3477c8a4e9b6714646d9491d836a1bcc0da86b5075e3bfc103891d07561bd437b86df048612041d58ee70c66007475c8eee923b3a74194830709f213ac1df83c30ee1242e1d586310c86247400e801911ca3a7448586f700113bfe1d583af090206d435a8eff1e0e1bd437b8ee70fc22d64264850d003a109a783c1b50dbe3c02782c4c507f2109a780c1b50d6a12041038eff07560ebc37a86f71e023b9c28687e10d1e0f2c0ea83c70b36382c2798f039bd216f2780c0b7180a15c277fcee106521314185817f0b793bf673d830c9df72a6454182dd06c53be621e83249def2c245808aad159e2bec6ff843d191e31b2240c09719aa120277acabf15322c045678afb15060b7428c8d818d3a36046ff4ed9800e2a720dac7a10f2606d271cce3914e13a0e0608e0a855f0abc2de4e4f9c9e29fa157c17f0a9106d60da82af08f3225c76543c58652255a157c799036a0abc103839b07fe3a0c3068ef308fe150c23c865309f213ac1e28ecb0e021b9c3ee8771077e3b6223cc3ab0c8611e2779cc0b1d953a0e1578ecb0dfe1c0437387dd10c634945b385bd0a863a0a778c56d0ad602dc0878453008d3b9674a8af8855f025c1574ed587ee116a741ccdb0b221e0418d80c5022530f6581873515f91d7623e84c90a2d06d63d081b48b77087414f41b58f2606d223cc01d003223fc4a341b587563a7c23c8c3d040e3b540da895d08fe1bfc2dd81b502fe1e6437487031a4a3bbc27d875d0d123b941948e829ddf02dc3ad83c506353b5676586ff07561e6461e85bd037a081c765860d1d3e0ffc02a842f003a01d4321863309f20cd41cd87dd0e021b9c3b8821b077e0c1c76a4e7f887a39fa772c7991dc905fe061817e9cf33b1c0038e7914e13bb63cc8ec69dcb1c0c773495d80aa10bc010895c9d3f11f4264842e88f311e41fb8054840f081c74f82af837a06d41574eb78e3e2be274fc3ab0035166e3f08770890306f40da85bc840f1e842cd87991dca11fc240841f0f3a081a73cc00915362a4c38f8a96840f026404b85491dd639e43218633040e1bfc7734e798a923bac37f8eb6840f007c118833106363a7c1038e7902253ade3818eb71dcd3bae77080ef041601da0bfc17f02c13b963d087990b363b9435a84251dc23bac31986f30dee3b9a775c01f0dee1bcc773850d0fc21a3c0be83cb1dd313cc3b84e9f83e63a7c1314ee7800e2a62772c0970f421e642cd8023003e10a403984c5099205842de879d0f261834321863309f23994765839b07fe0f1438087dd0ee21e1c1df85431db30c2476a4c6795a62bfc6338ab09dab001c5388a9d1c723b523f4c2dd0fd1166e0118ed90b36128437a84269dc71a74364459b9db21bcc2cd4ee19cf63b7e19483069dbb2a3428c8a8a9db7008c00f85bd02c201cc2138cf388fe11e42b5459b8f421e6476c86b500461bd437b86df084e132404b801f00e6058403a80a501321e4c3ce85bd050e1834321863309f207cc2cd83c504460c5476d83070f3a33cc57d8c7f160133ce0038cf29db73acc1e0814114413b6601180550dfe3b5a75dcebb15713b5e3ce87931d953b567698cd7124a24c43598ed09da725dc3db4ecf99ae3b3a768caf115922bbc553843d18d93b3e359871f07932a041008a68878b0f241e287709d9b0cfc4234ecb96022bcc38f8b06910322045804ec995e21cd45774ec793aa2c2a762cb0b15a218645754ebd9d7a2b22761c0f90635335e66b8af10d3a2bba760cad315da30e45614ebf959e18645744ebd8c322b8a75dc5d515c53ae626484269d6f1f846b24b9f8dce2e7a75ac43d0a3211ac3f788ae9d6701cc03a83989c971f847254eb1838619940d2812c8e7308a439c86c8923b006c48e4dfb8fc237ea168c2d11d5f0eac1f04ead85b61bac1344e7d87b60f7c19981d88987104c24584c307f939c603b8e7b1cf9305628a8c149b2b0b944294c8581da32124adc6e50dad1efe0a38d94877739c4566423d8c9619243df87bd12b6090418f83bb0ad208f236ec3150db939462ba8e509d4f152c4b380f09a43348455c4275847209d267ec10506391d6622b804687770edc18f8e590eb23a9c02143b7877607921dac45919fa0ed41db895a9d571b743a6874f00353aa608883ad063d3a6e22c83ad07563a6a753c4570db93a9611c83310dd63a82751c83904960c7a750cdd71c55247600c801d12393a7e16b82869d3b0eb451c8329075602dc18d4e9b80363a4274cc85710113a5e1b68b769d2b1c7c5774e938e961f2c3e04e9188ae116400c8046804b007400c801b00493a3e12088bd0ae13a363a88d769d17127c27d84c907f913560c680f288eb11c426a84749d132e5c079807104353a1e38f8aaa98231b5c1208c109d0b13a422d47598eae1d6405b4e8386160c244ab80af1cf53a0610b86bc8fef1fdc3334e7f8a3232225e6c73d179936ce39a8db29cfb03a418445b58b9616d273dc38d071601da73cc0eb00ed39de3ee8ce28f131c142c683390f1139d6120831698ff1cd463f89da9ce7083c35e4e718e3e2b22140c2810035) (q (ReplayFast.packedGroup 6 0x143478340f18f3203c40b085e50bde151426686f30e0210a4011879d0f4239e44aec32f12ad21be34a89808903120457140f182c217bc6d9841d01e11e0637986ff085d0f261e48af08de321bc63b468b96a210f437843c98792333a2dcc5b902c3004c07889f10f261e041fc80230f4216f437986ff0e021b9c0b08f3f12b9120638f8ae687eb39fc54241618dce1c041fc80230f4200840be83f707ea1a2c79f8160855f16445d841618dce1c0437987990b7a05840bf8b33055e01c44d484808d1716243454e7f955e2b045368af515d618145294df58dda0292500ce87154d27364e68ae68f0327c400980f100460fe450086e70e021f743cc8b670f020c6418b8df50aca090c04c8652940303c400989f10fb60084500867716cd280631887db0de6280474f86930f02165c4e4831894031f6c2c485490d261da44d68a009cdf2a9c55c8ac91cfe2bba4f8c0f113e21e4c3cc879d0f42004c1ff8e6f1e261bd4209841519e61ba43818ef51dcd3c4e1fc87930f32008c3ce87a10b7a00847a08f430dd63c746fa8f129e3b0584038821b1e3a39e27a1c5bd02fa1c1c7a18b331e793d061fc879900461e842de80210d6a1b7c37b8ee71e7e3c765998f1c9cdf1e4c7a08db28d1739bc3454f439bea097a7a0c01301e2008401183f913e21e8436f86f70b7a05f479f8b330fc20f7c3b4868e9e7f02546fa8cdc93e31e4c4f84f39957e14645674ef599ae0f44731c1f51dc127c607887a10f321e744f88db38f3a3b2a4f8c0130d6a105c20e841b0dbe1bdc79c8db30c6e0074318802105aa27c433d81d70b36044c73149f18c6e18c479f8e7b16122a6477a89f114d53cfe3f0863307be0b5400e4f3d85b60cc41ec485f94ea080452e422d90be08b279dc519188d3cbe1008a6a9e331c7c75d44eb89d613e43b84f1192ee1a7449889809c7b38f453e4f0f8a3236b2781c7530f963c3a6d9c60d0c8636cc5844e259c4a2022777cf1114d92d663f08b5881e31e840784c41945627bc5558af91366293c5348c411ddd374e1bf8ecc939b175455e43d195e61acc4858abf160e175457440f18f260f4437380f08f0f37d408940f19e7a0f4479d8f350f32004c37f87010852218c03984cd0f0e03c42bb84818f021e747638007062e2a4454a8a97151a088c78c40f18a9203c47818643085615bc2408dd281e31e74763879d01e204c411180071e5d03c60788225003e03042de831f048602644e64787885201d438087dd06821e1c2a1830b1c6a10ca79ec3d1112e3cee1e88f350dfe0152273c5bd0d12139c66a4f358de60f42781cf030ad93c962cb8bae9dfb0cd46644ed795762e867928afc87a31e641e884cd1dae1ad437a86f7184a15142f28a991dfa001a277c56b086231b2213c33107b50f463cc8ed70dbe1bdc37a8ba10f3a1ad400983d1084e13bc77387991dae2e841e880130d6a1bd436f86f7084e10947704427884e18c477383291db7371440c4427884e01cc7828edb0b7a37a42b8831f0856026412143d18f323b5c3ce8f3507a13ce67708ee69e6b1ad437a86df0dee10947708f3482630c5c098831e9e6f162c5d843d18f323b5c36f86f50f3a0f445848ebf1b672bec5808aad157e36cc56743d19dae1bd421384c91e0a1e6436f86f717421e7435a801307a23cd65848a9914d63bdc4f8c04115050f461e8817f0b7a18cc1948f1705aa166c6bb89f11e4e0c721e8c3bd0b3e0f42799c56d1e6313d421544ef8c6215cc1578cd509de15aa062c0c500852e863ce87991dae1bd436f86f717413cbe54b8a91152a3c645464ba1812e33546fa842b17420ffc5848d5910b93cb654d8a910baa2a2a6fac1bb1be93afe75f8b089beb06cc2de495f9bea2b0a156c29b073109de1b38363055a09da409c33112bd06060c088129e572aec5598c47153d26b60c589ac9e5335d450f4f278182010a792c5d515c9057e0af808e9e47084418343d186160c341e883cf0d253c860e88cfa9e3f0dcc1b349e38ade03044f14f1d82fe0c3278dcad115fa311c5574f198c3231fa11dc319062e010c11d80b69e2f02dc18c4f158e9e0b542cd4e6b9cd62b4248ece79123a082c77e447d88fe11f43444f13974e39e2788c20115093c3e16a87709e17007c10d4f078c6613ea214c6f30dfe10a2009c7a10f3a004a0daca99194e2a0a009c1b50b72004a77fc5eb00ed0c46560851915a1081e54c8a8306e63c2a009c013036a1e4c3cc8207083a105c1fb86b5099a1bdc36f86f31e0217ac03b85bf1e0e1a0c33f868106223bfa786cabf15322c045678afb1506146463b869d05ba349a188c39b0ae20c4416c8de507c61ccc1b68f089e172afc54c8a6b14a22a0c06a832305ba2502784cf090f522c1a784c96316f21ed45844f078ad63bfa780c60b1dce336e0c68cda80271e640da8f01040e1ad437b86f30bca3b9c26680129e03081c0da86f51849336e0c7830c877b0cb418542078f3a081a15dc2c70575081e3cc81b5040e17bc2a285e5099a336c1de87051cf20d0473d8308877b336c1d581b5099a081c29f85f10852008c144870105b21f743c38be7077a16ea77cce7b1c21336e0da82070bde3b2a48ec3c51cf123fe4a3801d0036006447f42078f26081a3e9c7d31b99242e4948b93157e31dc5674207836a133421786ff1d9506d63ce87a1036a) (ReplayFast.packedGroup 6 0x3af470f44a193aa1c7c5668ae7139a10a630c8c86844b335c55b8ab31516266c50989d9153e2ae45618f4d0c3231ac2ec89751dea3d420bec0f10a8d009e0138f430cae1bcc5b3857d1cd630a2013cf430de605f40138e9482fb17942c489870a922ebc2a3822509cd009e3cc8f430e021bcc37f897d11fe2d9c2cb817d16162c0c5608aaf15ea29b45298c3d16a2009c327417d9e860e6c37986ff02fa28043798f5087932a4c45c8a7c82fb14342a78f430dfe1ccc1e485e709421dfc0be8429004211724bece9519ae0cd46ce8a9b16162c0c5608aaf187a2d4428c843d125e25f445c80f917922a126ceca01066a335c21e8f57130224d44588d210a3236742ae4f57887a335c7a685191eab36744bec97d105523fe1d583ad11fd3d4e569873515993d4666b8981126625e43da89d487933d0c44b850d0de6335c38086ff1e9a14647648f4f079216fc34783cb0b35398e7278a868793103438f8ccf1cc60f227a7caab0e6a2ac2764cec915ed3d3655e873515853a5657c8e9515f93d2e14c829d07bd35e66bc8ace9e93044405b4f4794fa1a5453f4f45835e06e40a0494787620ecc4a34f438f3202fa7a0c75307621f02513ca271d3e283a79fcf3f154d27364e68b029e7f2bbc55c8f3b15913cde0ea868e9b5722e46d5409b81361c72773c39b1dcd06160c2818706113cd605a80da9c830eac7204d959bc636543f14f1d873e1eea789c39b129135a60de8d689e230b744294f0d91ce3122721c2d50e92390a784c3910f593c1e1c183a707bd19b64918be50cda2382780c01f01e502fe3c980be9dff2aa468e8aaa8be30e6c2f84ef78662204e0448961102536ce54682dd14ed270e54882dd14f520b6051809f0cd517c65c68331178902fe05f8db289cb10f42df85f1051613944bb897512f623dc49889651236270c2af87a90cca1d040cb817289cb10f434a85d90f661edc5cd87411dea202c47a8917105a1b1433284e5038a360a77ac9650e522852773c0f90446265274fc0a3013a285c21e84729cff07ec13b4e2f85e614e250ac72b1429316629e853501ae3162305c61d0c3e262c50a88050c161ed26cbca8106e62a5a652c18d00ed0c3e0c6830e97c7066433349a98e7e1104363497d84460c5a0f3c8990e5620345928879162e06841b281e706c51b0e361855692e730046c187b684770ca422684491d3a258411d491f84521d0471b487b807e00f4366478786f63292054c2970151168e3c98afc89371f840eb8c1488db14542bd8688817f02fc58441a58e6a05864b4896312622de40a4c46d1dc502fe3d08a990f261e7400986f70dea06941948e81017e27e42f88e2f0a9a01dc58a80ed041e382c48f8de9094a365c2de85690f0d02fe009879d0f261e8454c86f70dea06945358329155a2bec58087350d3a2c1c51789f3136e2afc24d8ae90baa168c4bb897512fa24c44b288a90e72058477187a9131610dc21d822306da0dd4392880906360c2459288050fd603e40648b171bc60b940a480be8b471cd434e87b30f6a2e6c30e839b073a168c4978965127225cc3d4449b957e1e4c009879d0f422a6437b86f5034a0ca47408aad15f61f844d4887b1dee2b3c1cf843d0a322f0424d487b90f60ca45f1863114421a3c70581d5021e01dc48f84a502f906965358afb16021cd45838a83000e0dcc16e80410f6a3bdc4bb8887034926a63f083290a261da42868e7b1d3a0f6a317ce9d0631168e18b82230c1a1e742d289db0d9e26a451589ef155610c421d8acd0ad618bc6e286570b4539e654a8735152d38be073854c987f040c021485d8aaa237c42e41a597c62944191865b05fa2afc0648c3e833706940cd4df1819633da6f7c37305ba0d820cdc19b0259217623884730972141224dcaad15f62c0439a8acf16a224d4458892f170210f44f989b70cae02942d2849b022a075c6f88abf0a3225442ae82e301f204ec17280c901fe14e441484010fcd126e5568afb16021cd45678b51126a1fbc4978939087a1a745358a2f13e6294442e804908e612e428288d91196204424d8dee9be3179479b497386ea0ddc1a989731b0533ce191812a99b72abc21e8ad094231d443b8491d8ea21f02485c5090ee1065600c819490f7179c77f480f8afe392a3c0c7b70f660ad479489ef13662c0c5558abd15ce175450846818a8e153407685a08cff3c44635460b8e8220422dcc81110f60b3223fc735195110be0fb82df044e203a216c0751c5d0f466f28076853f14346f2416195f631b458040f18f321e4c0098161099a1e743d086df01e215142f885e50dd62472078c6e9085d004e3c980f102c213343c080f102c21334009842f0e061e7466b87990b7233cc3d083ff053e182c73c83d103ea336a14fc3ff002603c43ce81610b7e133421685b9085e33cc3818023004211fc74f85eb1c9603cc1e28b0712163b3c57940138026058426680f10f01004e3c98012840f356478b40138f321e7407887a11e6a1ad42dc816100261bdc1ff85bf040e008c2668e7f0bd601dc14f8e7b1e190a7e16c87e107be0a7c342828905823792103c4cd07ee15ac2df83ff1cfe17ac340867f0afe37c403b8de506da39ec3998f09040e2a145858a9b008229b273fc4cd1e0137c62f586830d022cce6f8807693e31a141ef49a99dc61b3c21e8aaa8853))) (q (ReplayFast.packedGroup 6 0xbf42068a670642346c5774025806a017c3198637004a239476e8a8d18862a2421e833507563d52012c79305ba00d402f86350c6618dc30682e7025200945688519115e22c479d8c43155d03de05b86ff01ed009631b86330c6a1834173812905ba02dc01283d70a3222bc4588f3b02061bcc37f8aa6820703dc08143d783922b22081c51911c232244ba843d15621e7477f40f78b261454610805108bd02de3ef8db103ae0d342cb8c270e0202940a18141020602dc07b82d5075626b2012c37305ba009438086ff07ae291452f817515410f5e16e8519191236fc21e8a40804b1aa41b982dd05ce0f5c0128a45048e2a8402987fb1c1d0f5e3ef82dd0a32315c42988e112c625d465387870e5616fc2ee83d71562283c4cb89d712e50f5e3ef85930a2a33ec1eb8c0c8253253456085a50252194e0e48ab882530b543ef86a90ca604a40eb834d1d5d04a635487df0cae014c09489bf8e021fee1a58d351841194e16a86ff1a1a1d2469042478fb61bfc0d8c515180d017e01a805f0f26194c5658abb15ca2a543bb860d05ce2e8457e8799137e1fec1238ca7036225a455488eb11ee30e42328556936b0d343c246538d2a194c0e48a928ca71a543cc82e7136a1bfc32949b58f26183417389b50de6194e3298006936b2bd475d8f3f06e634c43d446538fba0d2c16d8d530ca606f4699405f80be2b2c55d8a9515ca3c7c2d1405f806a1e4c3068f51151a3b745458a911e5a1e6454e89b5147e309c0e4805e936b1f944738b7916de0cd402e89b51b093d4617387991a453d3637f82f89e3f146477a4d238fba3c7a4a6c019003a25320d8c599009e1c144888653037606c4691494d8036253278fcbb9000d3b3e291843f191100d66208afb1aea00d21ebc3d70ee900d63c98c41160e1e7401a4dbb81aa2f2c6dd8300806b310455f8a9905ba2b3c28c885512ee214c4b18afb13e628bc4db8b010f322c243c38dff006a1c9c3928d829aeb1a7442649d5957e275454c4d6b81ae175c29b49d595d22b3c28c8ef51ad512ee28d84ba900f1cf440345b5803e27521c4c51b0b690ade1c482b6824335d409044bb805612ea0b9cd7502e534d63f08d349c8f1aa476740418f5e01025e0c441178116e605085b89c871f8472344618fba118233ec67d1c851ce634e8738989f17046274e458fc23912217c6a1085d22f616e8f1e85a30cc41684241848222f2784c7d71e113d063e58f4098270ca46094ef585ba17544678ca69daf186468e4ec5816209da75ec1331c153ade3ba8d510a2d3ad616e897c9d2b0bf478888829d0f09cc6294c8399062ce2735c4cd0d6d1fee76b8a4d0ff6329a733c7db17550d3e2cb834f0f1921863ef886098af146434a8c569c4b1f7c17c4db18fbe165c6d8496f864625ba707c17514bd36fe06a837305ba146442988e711062f2c358830082532a7c5598ac3087a04a269ac2db04d209ac0f68e671a6a0f8a62bce0f18ad369e0fa8dbe9b3b2bbc3ce8eb6991f0a7403b4c41866a310262bc695081a21bc6d38eb498832d4415542b18b0a0ac25fcc79d152d2ce63bd8b3906112f4634a840d12f9017e02f8a9296a31e4c01349d5821e382a4dfc007152925f66938534921b2a1c5588a6f12be338247fce0f13011ec61a08cc88f4f02541d6824308651e062f285890a8d197e32f86c68c173c9c4ab4553881a2ac2272c1f518ad009e3ce8026885310f4024832311c6219444188bf04a626940bd8473097a3892157c59717a1079e45888ae82eb0c8c64641618d2a1c0421e8129081a14645e0816102ea295c16e8d27179505d628c840d0d2a193c46088bf12462e0445c8b4916de260c3948c77139e281c437891f188e177c3d387b103cd058651e8a3b05ba08044298921168d04a634a899b1426276452e8a7510be290c16e8373064633440018d670e52220c445811911c6214c41b80d102ea154c0944149881a0c2418380c903ea2fe202fca8d15162a245488f2d0851009e7a187dd1e861bcc74a8149004e1e647a186f319ae1c0437f816115362c2c58189bb13ee28cc5578af514da2bac61e82af1d8a2b4421e89811b2226fc345893314a6220c45f80f912f201243dd8471121a0e6c1d1840b1792017c54242af8aee182a0b0c7991e861bcc4ea8f430dfe1bcc3808799004e05240b08cd70f023a1c47f8a97136627bc5158acd15ce18642ec84e5000e0abc5668619087a29a451589ef1366293c62088e30816258c3958a1513160174402897711ee24c42af891f01fa204247fcf430dfe009c37987010f32052438f81608f0315dc38f8a970c172f9c003416195ee2bc4549800717ce15dc75e8ed1191e34720a4cf430de63a5401387991e861bcc66b87010dfe058454d8b0b16062b045578c3d02923b14273ce1f15a1052657a8aaf15822c2c6e68335000e20640fa8b4712422de45a4814882c33d0c37980270f321c0469084e71356279c57b8a2315e22a4c5328ae31d763b24003833502c21ea41b6830901921c94393898b100a182c4bb88eb126214dc4548de28c17182c68e44e79e861bfc7438f430de61c043cc80270dfe12846908cd709ce1c7c54b89b313de28ac57380070e561ca45f383410b0a20640fa8b47124224a459b8b79123625ac305878089cf3d0c379879913a912861128a0119ae128457b8ac91d92) (q (ReplayFast.packedGroup 6 0xcf44fc8e7b1d4d0246049809100313b062a98ec09eeb300c00c4f738dd634627b8c38307520f7a7b7c2390dd61f527b6c34d0b0a1e324dac6e713693dae55f85cb15b93da63a7874d00313d9e347868d0a2a167a7b2c62315bd3d8e2b9856a9cb3113c4f44e57948a297c5508ab312de2b226decb0718822c226dcc32d1b892e463e4863b0f812cfe14e85a6921f188c5c8890e92b7256c022823916222cfc0dc831a9a5317143bb8dbc856b1ecc15a87b697b30d245ec4b0f8dfa2c3a47fc52111fd32e63118e1e88ff188c23f4c8393fe280c5178d29141d06562068a40803300640ca4be1974e001a5efc2db0fc22f825ccccb90d9d264601986231b7118d63808b98803b1b9c2e4401b8b1a2f7a00cc01d0036006419a86348397183c0e5450f8a1e2642244c515091122de0c7860890b31324266868e8e5b2b0c2ea8b0a89df15a40dd8bee897712ec3d94411926613ba022cb1108ae08e43728ba112b639640228d031cae3d220bbc4f7091d036650d8799146d00364b28b810a36336429a829502ee12fc40287f100ce209445b89430e5a003406c82f119062164470400d801a02cc208472d9702146c29a84bf11ae1034200872d1906036405980b111c21c441c44c83970214d425f878b19061f8a710ce2113013d86585861315bd3d7e38685ae938b271447a4dd7847e375c18b4f5d83da315a7adcac715a217145624c5792ae030462b4f598f9e1eb27abcab7163614d21afc61900ba0d7c0b8495f92be1e646114f078dce399a611cc231e0e2aca7aacad715be1c7c56d4f51997a14e47a7caaf081a2bd2687c0f3031a1eb2611cf071a1d0ae615c8c229e9b1b9c1ac4f31997a3c8e512812e9d4f3c8c03b4b438a963a9c060802116863cc42b747d18fa20aba7a3c77d15c13cb65b7877c9e3f085c03b4f19886e10ec58c4bdf8fba2f7a07bc5c701ed353e55c8ad70b822b8a598c11715be2bac2e08ac090b32cc442c4c83886a0b7c39686a511c11bbe3778784891b10c42464bcf8dde320a272c4e50a712d065e78b11075a2cfa4dccb410039037e06f89b883a7074c6a74f17888e122276ecf071dba14da783c51b0a322b1277fc3af07b93b7608b85c115bd130e22584c29a0f341c11c8dd69d9f13b427c86909d430d044fc4e898a362b822a9cac30aa62bda707ce0f157d384e392872710110a5e14b8284868708541a1830692b708e44ad4db7807e00ec6db89dc9c1f2ab42068af296372adc58d8ae29b7f1ae410980769b3b1a5c6444cb3807632ca6bac6971e21355676a86b69aa72b9455b8aa51e762b1a6a6c2990edd34d619b804f05a534ce1a48d549a632c0c34b8af49a3701442454d158d6211aa602cc050d6d33b634f8ece9943162c67642d785ae353262ac4fd18a90ab61ee82ad07c1083610686b88b771f0c6c54289851216ea3aac7c705f108de3aa82369927116c5f74c8384720ce47504c579d12255a618cc310035310665087b2857b13d427c86d485730af415c86d6980f0afc16086d6808f2fbc51c8b3f0dad011602280470db12fe65618ab1150e29bc52a896f15ed243634b890c97df1b646bb86d497431b5c27b86d897130e0c1ee4a299e9e2aa21a7c7db0e020d3a426c035004a18c43d08c408ff7164c42640b78fb61c043fd834f00a500de3ed8bb8804b00d43d08025188218cc31b8037016e29c2167c2cf1e0d2756029826a8cef0b543b64035806a1f746e687a11882191c321833516ce061c2b28676939b0354180418785aa0eac0c349b3936627bc5158b26937f26ac4f38a23164d26f61a58bee8cb3042419d86591b890b4e169823504d126b657e8bbf15e90ac638082b087eb2b0452983f5150a2bd45368aaf12e71dec4b7494d8f523c644e64901949e1c7c52548e596ae28e45e4484d86723452361c39b1bfd19de4de831a82071604081465994720c6a31ac043008a0c6a0c3c3e107b6061c0ec45a38cb21ea2273c695029112863ee8f4c87af1f7417c42258f8633ba0b0c519171104a610b86b8806b1e8401a40f7838a199201bc3410fbe324c74e83170cee00dc78b40b78392310431a8a870c6618dc3068f4714fa29d453b8a7f0fbe195c2d28793016e03dc5428a731c3e1cd40b082f8817f1bcc5d5403582522afc5678afb15d214643cc8b09017e3afc01a869515e61e4c58385d5044a384c47a86c30f6500d6094879916122b3c01a8a8315d21e4c55f851915f62c1c2ea832900be25d476b884c844b2e045144129825207243ce8cd6825304a43c98afd03923672094c7dd0f321e4c620860d0252072417c86ff0f3a12845858aaf187a139a094c7dd0f321e4c56081c905f21bfc3ce822480bf2e044b28c8311c100d601a8025157e2bec54c805f0c6e18cc31a8195017e04a434e8b0103631f8416a87490ed904a631a80bf159e2bec31b8633032a183428c88b911ea3cec55687e10361017e0128afb1aea2754012c03500be00940948a950d3a2fe2094c6350c6618dc306812912021f7c16a833503920eac66b867d07c104a63c9877905ce1a5409483d705ce02dc0e4805305ce2bd45648aa714960dcc79d88f517ca196c4df8a6487af0b9c07b410386961c143c64025806a017c3198637004a168c3ef8abb1596146454a82dd10a6220c4578b9305ce0dcc05b80f7149a2aa406a8bcb0cb6) (ReplayFast.packedGroup 6 0x10c3bf83b90dce13543c88cd70f2a1f3c5b383350f1e14b401487930dfe1c04632859d0cd204d418c831b07360f0411189490f761eb43648db312ee16fc0808e1f11d6339457740438efe0ee437384d50f22335c3ca87cf16ce0cd43c7852d00521e4c37f87011d5e11745c6838f0f56010c3e9872f18ca19a428481f30446090c0118055099e124c14383c90d9216d453e8a9305ba39ba364caa9151229cc36488b9125d16d608085c119ca119e6ae85ae87932a9456a89c315ca23fc563428798ca335c2968a291c9e39e43e881011172170447a8d5283e70c5c18d83bf194633d2021c7930a5a1dfc1c983b90e02135422e838f04422e343ca87910f9e0cd475782870dce335c5b3878f00521bfc2ce8bf90a9e16d42148223062e0c6c0f98ea9073615942b3804300320f247458d4f0e66250c6694429885214b45fc8cd708ce353c4a188e1125e1b244ed8a291c9e37ac534860515cd250e2968fa513861704582446799ae14b43e886c9125e2e047d58f570a6a3874233442995de10a4554445d8f9e0ee419a8eaf0efe2d9c29687930dfe1b9c38087ad07ba0f8c1d687690ec200644a1818d0c06131c22e859d0b6a03ca22ec77f066a1f3c5b3878f0f260ee437f86e70e021f4c099864d1c1613ec011845c92870cd43e783dd07360ee43d685bf0efe1e443ca878f0a5a00a43c986ff0e02029437384d518260f243e9813b18ca19a407c8f7b0fa2250a1e4ccd70a5a2fe41e487d199ae28a47278e791d92103475a477f8f9e2d9c19a8e330afa1f443c7879307721b9c38087ad171a144c7538eaf0efe27241d68f990ca9272618c83171d062722753c3d3078207442cd8319062e044c1628e83803e090a719c6831c9126462fc8b8c87930f244c88e33115e25f45c98e1d163538ce7d289c30c262c165518b0514f10f264a487bb138625dc4ba88eb0a6a0f2470ec52d081a065455184b314e533d607c813507c20e6c4a489438f7638cc6d9472f99ea0062233ca7d05ba2a4a1a3c597068d10a653f8a6712de2932080cad7158a298456c8a79081a25bc1008a4716da0abc4908c651c3900a63c981010f9e308c6e6842907721c0443186ff12861b9c59d84d511861dec5b383350afa16d41c88fa9064600a41008e8314262ad455b85271d4e1e4c0808ab513b2284c1dc870110c61354461820106461b9c59d86ff12861dec3bb87a512462f9435982fb05fe102c14a80d10f2a2a2c3bd87770e5e20240d5822708cd3a9e19180491062219c46082531cbe088c7618df09d071dec28d860515a92e5e7538ab496772b6428d8aba92872a8c28d8a9e91872b5c28d8ab890c7298428d8a5c8853290c28d8a46872701d403886031e110e466098943172d04063e78b670202304c1c78f5882031e4c3c788970f9e2d9c2bb8c651f5a1e4419a8d910f2a0ee437f86e70e0213542148ac91542297c5658a45159a29dc0248f530646080408083ad062e088c59d8ee282030cd444b87cf1b220ee43738701072604045c687ad19d206241c841018bfa1eb42a68101003e3a0a214c5210a46149456b8aa314c2268c53c8a4713c2286c5478ad9040210a21c9c8970f9e364419a818700321e4c3c78b670aee19346328fad0f221e543bd877707721bfc373870109aa0ffc29f88630f5a0db41c98b8d03b212c420c84c908ba13ec399876107c20e6c3dd897712ea249446189311132260c5138ed10d6638e4149836306c207747d985211546260456c4fb3958a277429387be9f6303f467b4faf86822f9c1c783091eb315047ac4fad95a614845704fab99ae2382486ca5b14be311c53346698f221e3c3348aed0b8224327d4ca790a3629d272bce5714ed3e9e04b80950eb53e9652c82dd14ad3e8e4418cd0818f031c0474fa187660f7a7bdccd7129239bc4be840d14512c1616e8a8b12de28fa085c10b0085243657b8ac3121a2c12744ce891585373e6e78ad6823b16043768451023a13e47bd4187812a061a685c6f51a153e7e1d783171f3e18fc3e08e930ea235dc12181d103da0f8477088190ec617cc3474f9f9e823abc33d8f0287630b541d883e087ab1dbc1ea876a9f3b29a438f8a649f3713ac3484e4998120e461c88e489f331eb41df84ea9d5f0b547574f9790a624844738b4705ee14e2799c1d70fae0cfc1c783e305b230247c94e0783ae16543494daf8d4223840f186cc832b06545214d0f91aa24fa63ace070b61250e1828d0e8df71bec63a44d58f9e36ba060c4d50042030479989e281d303a419683088e63250c39840e381c6023a7c9c38f18b93ae623b8eb88c7f18fc7c94df1864604b409581c31be13e5678f830691e7186407c88f29f27190400c4d0791aa227a195c32b1a0d33f619b8cfc9aab16245a946d99742355436c47498e8e1d2400c4f91835e06b418f4f8f86622f520b4c59102d101b648c891711d625947a8806d19b13e3647385368c97192c00c40e581ca023a47ec8fd1b093e2e47b88eb1846354c76e8f2a9f1307d440c4f87830a076279bc7e11e6d3e163ce83fb0e39376634f8dd89f070ecc1d880189f0310542434f7f88ae3df62b586391ef715bc277856a9ef31ae435b8217084a01da7bbc0ef0bee1522753c613156d264657b8ae30c262b5a1d4c3a90031243e5848acf13222b72048c521121d023e04780908127)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a4c71a8a97030e0dfc40c871f0aee2be45668a9d155501a603a838b00d22c1254bc3a11f3a240476583230fba0be437f8aa70642362c5778e3d11462f2407c84330446335c6058a95152638d40c3837f103215dc4e48a971591228e1d583ad00320e941d787dd1b16228c60543a1864229b45298323150a3b2c7a687dd17ce0e841d78e9d075a0e94451cb05164231a44518ee110320efc28485410a863ba42674b21843638d45ab81130aee21343d14b058fba3d3403a838b05b23b84631820b1f0e382c44b8c568743294c5368ecb0fba0c8c5428321160a0e2c1d04b0594da294c7658323150a2f2407c843304461f745d586ff155e2f9c1908f4d15fa34c454a8a931c6a061c1bf8e290aee2b4454ec9c9152f10f4013882b0a423d5254ac897086638d440c4a939d9610cc71a8c6895231f8473d83dd07b6075416c8076951f18fc3e041b386fe0adc19483a517aa0c5c0d9836b057e07c414b87f283672a3c0d9883c951f03140d980208f9b1f346224a8d83a23e8226fcc010e7e137a545c73f16e92a260eb87e117b129c63f08d2c94b32fac72e41a383461eda51fc6ed17fd256e19c895a945316245aa49a5884a39ea4c9c32f062e2d5c0dc8e54910b06e408940ad815a217637383d6904707b410c47ff8dc23722310c539144a04aa06ec73901b9155e3798b52815b072405643918b8a049a056ca93015a1e3c54b41278c1e1ffc3be40dd887a148446088f50aba188407e885c815b26945468a9300522a6c54a8a9d072214b434a89931416274c44b87dd137a364400d83351522296451f8a890c32012421e8e210bb2238c3a0882f117e1ca43958c61017625dc65f898500ba2024408839b0332208c0c980fd110a0c6409383231caa044c05680dc817723dc49885570abe2fdc05d8fb0934b330c1c8c84d151e0e445488a8b0b8228a454a851b15261a5419a89a51512103466781f50fba2ee440c8e38934b1f7437f8784872328a4582884d151e2a546218a9d1516146c5498a89134a2a345a28a71016e0e42514cb05152a21345148a8a960b2a4c0148a9795361c7c3cb8a9694d3183c6434a29951e2a4c1a68a9d184e2a244d28b65151926963118c870b9600a454d42ab8de60aaa0d3c1fb034e10d24c1c1d706660f824b0c6f50ed5250e30f8e268dcb1b945a08e2a801b2e040068cbc834f1ddc3bd866c834306840d38efa921b355c6f7486983a21a3a338c10b02a6031a167c5f31cba19c433982ce87cf1a5409a42879e4614da066c51b009225a44b688eb106621a448d8cbd0a6a3ac406480cd08020c2c67b8c5e82c700ac1f3415d850e29fa073c52d1db9023e073808e82b30564047415382a6023a087c15d011d03d6087808e81c3038404740c38186023a056c0ad011d00860108162803f007c07a483d803e058a089c01f02251f4e53085cb14b91f46104826304ca1bf402947cf95be2bac3078ad08eff032407c813e8e5b1cb457647598baa1f920adc15b011d1b565f480e306111b2614a8d7a8cd302945d9465d887a148423fc69d08fd0ef607683bc8cb30d3466445b982962c9a1f3c5b10b5e05ac1f38b20872f0e5c18445b5810602143a145698c32175461c88e7170223ac5bc891712d21edc15a86c50f52186c1bc44d597fa0bea18ac33b0b0a377c589831512c2135218ac585162611646ef81bd0cb1011e0238ba1057a0c5474744d58eb215a46814493837a011a22ec7010fba346210fc21f00ea3ada08ec11d107910e661080b70b3910a65e7884c8817164c5aa418987c60f6c0d781888793115c36a439394c625bc5714391951628fc5448a5912de2a4a0cac7e50a6a065452542a58fbe31420f9ca5315822abc5428a6d12de2bd20e5cb9310d905ee259851b1a4d03ce3098d1c8087125c73640298f9e13541dc87010dce1bfc3c9802916ce03cc3ca80430f221e3c6c885770b12335c632817b15de27ac5548a67149a2b2c54a8a7f15fe2be4100804906460b7409b88b91b3a22c443384391c5a095c1298723054a16e20bdc7930f9e2d9c02185770b121e3c63283b90dce1e543c884d519ae364407980290dfe1c040e589d7132e2a9c52d8a0f1b462a845588a4114e62a245148f1119520c8c16e8949110611044d2817b1ae1072e3738cd7050e07cc0e58ac91d9232da0f9c1f315190a1e53b8e63196d072e37386ff0e020b7409b88530fde22c44908a27188e24344c18a4515a6080414340438f2a03cc3e7804300521e4c1dc86ff0dce135455c8a9f156a2aec53a869515160b741c882af1b9a2adc0e58ab28723010c3ca8a8b01e6135455c83b90e02217c53a86e71576297437f8a9f1426266c0148a43050e1e3c56142878646012416e86951172214c433892f1242220c12b891f0d6626940bd82cd08162c8a079c3350f9e2d9c3c983b90e02135460980f3071e1eb46348e33072638d45ab8e5b02660e420f9ca9d1cf232da09bc2dd115d04d621e86a7188d04061118c7e81e71f3c7d740558cba28ea021c52d0f260ee438084d50f9e2d9c19a877f0726010c02a838f18260c1c0c281371e1603ca02ac77f0f221e543e7878f0a5a00a43c983b90dfe1b9c38084d5020219a414380548203010c3bf83b90dce13543c887950f9e0cd43c780290f261bfc380854f1b9a10a411183171f220f040c487ac80ab) (ReplayFast.packedGroup 6 0x230448b8eb11cbe03dc32c82291f12094a112c7a51d960034690834113da21347aa851b0b96335c02f41cb8f4a3b2c00687dd0dfe2eaa0cac71f14561cac05984810f4a3b2c0068d2113da21347aa851b0b9603343ee8b2317a62a74643840d19ca37ac47388ed170223ac45688c5122e261467785af0cc2232c7ce84ff0c561272059c7a51d9600341a08d2113da21347aa85cb019a2c8c1258b45120a0eec6438a00801b34843d28ecb13da21347aa851b0b96335c71e800d1d8e1e6c0568ca705ba233a006ce3d1a421e9476589ed109a3d5428d85cb019a2c8c66b87af039612041128f9d001a1bfc5008ce115e202cc68e8b2f0329003659187a51d9627b44268f551a4203343ee8cd717a60b1c39987350ed627bc51584fd0b96283448c891711d612cc00642c78a36172c3d98c4112ee23ac42a82f1197908963d787dd0e020d2c16d82c71a321dd40e0873309fa1fda0e5ce3d0f4a3b2c11281cb048f1fec05b42258f4a3b2c1258d2113da21347aa85cb0fba309c5668a0083973e743d28ecb049634844f6884d1eaa146c3ee890100a225bc50086ff0a2a091c2c984610ed624443ad40cd8f4a3b2c3ee89ed0c1a033476381cb1a4221347aa86130c46172c28d84810776092c2308b45140238f405b8acd1f3a25bc48041cb8f4a3b2c0e588970901072e3d28ecb019a3b1c3ee89ed0c2618647aa83bb1b9a338c6e0857701e205266628b42819b1e9476587991eaa1e6c05680cd02921204307825b077638f42bb87b082931e9423c40cd8f4a3b2c306879b0f323d544f68cd71a42172c28d80cd0902092c230871f1402103429a88eb12d233641b68d9706820522066c7a50f323d54690851b0b963b2c3ee879b015a0e844808b2317a62a7430886150c1e096c1dd8e3d19c60d041128a0100da3e74012882d009203345bb898b06da19641838309045207d4064825303963d421d0c7a50f323d5476587dd164627b40558c2701663484500871f0b960e84566894f1c792d761d787c0827f038409f4b558b06013c69a8c8b039a377c4888018858f0b6c68c83c9058e0f82325c6490c952d0672e8d64964f17446a14b2393da3b92590c4eb15292be672e8ca08f1714343c54aef867a0b6c1d78e410f9a2a3c18b81d11d192b362068c27069a146c2cb834f014a2ecc064853b11da2cdc5f38e46876719041d94a9d8e521c9457849ed90ba27b2508c74d1cb1253e12d84809187014c756478b8f9628421e4c76d1aa21d6a12dc7a507921b9c12d8d21109a1e2c7aa425b937a0b9c32b87a504b6253c7aa425b8f4a26f401283c90dfe28047ce86e704b6330c1dd478b87921b9c66b86ff14021e944de80251f3a0dcc16e8c8d0d7602cc48043c98fba1e944de80251f3a0b9c32b8a9d1202230c3cc885d1eaa0f241dd8dc10f152a76003834d0521253e3cc8006918726f41738657000d1e2e35d8d20879312042e28e3d06e60b7412d8a01184e006c48088ef1a41096e16e825b0e3e256457c8f2d1105096e2908af115de1df44a888f48497092c37383c88497225c69087a5109a3d542e588c3016624045778cd70cae0cd44828a0104b63b1c7648cb9159230a45a28c211c7a00947ce80d50d76012429b80ad11e22f5441c824a84b70cd469089010fba096c3cd89bd129e38f454e80ac84b70ebc002832915220c5c7148f9f0a26096412d43ef80920a1a0f1cf4d01670cec0598b6282c7172c00640b395de335c57887250e4e288c4f387a50b2e16142c8859909023aec1dd8d21109a28045668519087a3d543c583ef02c223d447c80b31702235c4998c390b5e058c38681e30da12b3630c8eed1abd263616c8e5c91fb1f847b48c030ced0f261e487e11b62355448088fd131a280247ecd211e0e38f406a83bb0f4a118c05b80251f3a012454e80ad0f361e847638dcf11fa2aae07c833517a92a767ce87a5004a0eec28c8af10e4a1c9c51189ab13ce1aec1b982dd1eaa196c47787991106221c2ef8ec7164a2f741d18b6887931f841e484590cee2aac54e87a50766074422b8e9b037e340c087815f0f450ece1d98e9287932aac2b8811118de3da41e480f495571f8431c863d0cef3da433b8018953b115c22c8111186203d24aec33702122eb2485c053186919663168af10e5626ca316c7270e3e26fa012c0251d95102673d83bf121504ce2ca8cfa80d318b46554025804a01a4190813287df308c4be88af081a22c43c541338fba3d3460582af1b2200d40d983ef081204cc61d87a3075e10ca204c1b3000a1e8a1f7cebd12b900961908ecb0fba362c01280691f3a38f476587dd06420fbc6908c271402373466b884d1eaa308c2e58ce115e22b24577843d081211fc2cb86591d8d102666b840911ce23b45b78b37189a1e2e6af8f3e881332f429a878b16ba102406b840d08022bc44f38a231592357c39388090fd61a94577822702692a5e3ee8d8a804b01a41908d3115ea00945428eef1d96309c3ee8aaf07de2b047a78b4712522cdc5c98dcd15820c4429c82ed10a1009657a8069004a3b2a54ac3ab075a0062549ce9d1b71009661387dd1e9a2abc6488d9115fa0094534cac119220d1c56887cf1662321a1d0cc91068e2b345348ae680d30e844808f9d064638f476583210fba0be46058d8b0dfe335c45184331792088c07c8069152a)) (q (ReplayFast.packedGroup 6 0xace3ef8be505661b9c6d842b3956a0dcc16e8a470566196c17e8a6106421bba14dcbe512ca0dcc16e829b0a662ad456b86530fbe1a64523865b1ab6298234cc7df055d194e3d28b31194d14ce14d865312ca0dcc66c429b853626bc55d89eb15b22cec38f87290e5602ac44c8be506e60b7445c84350d321ab43df8277163a21c214dc7af12ca0dcc16e869511c2308c14d8ab50a66218c6108025194d14ce5f28923040214cc180429b92ca329c3ee851b184622645f283730f4a0b741738351166216a4012836318420e6c42f87d3053633441918a42929f0c8469540ab929e284c5178be501562d2c0fa8993140608040e48a2293273084380834b05b616442c689d481571f740558a37112e2ee400440ab815626f44ff83231405257e3ce800c8cbf10f439a865e929f2594653852d17ca17542e58a1f143628bc426894f019203544ff859712be155c511495f8b2e2f941a78a0312b20c845d98df516a5253e296884d00fa01ec03c805b00ae01641b982dd05fa0c04190895f13fe165c11789bf0402253a4afc52d109a0c8c4a7cbcf1405077e35681de921b1e644f049018092178c25e847485770b543f081d705760f82467c8771a4a3712112c9bd0449228e2a2853f02451be636f8f428d4f1bac7a1460b86e209da2a9ce75040d0e5637c8ba8844b072435382250052233a112c225072a1bb41ac4395844a39dc1128c27068208941ca84331792006c239c08d18ad0e561a083ad072a3954239439586820c6c705808d03da163463483c317cd08961ca890d11462a1c1a081c915ee3d3457f8695044a22fc5a48c6704462d5c2198993075a11ce089860a844b228c5438a6f15621a9c1ca890d039229547a68aff15da0d042a98ea115ee1a54569843d009211cc23884fd07fe00a43ee8c0b07ae2c2c0c38225001a2a541d6874708122c1450c80770a82128c267455395ee2bfc34a8ab115a62b0c4af85531202139447a48a3914600a4585891183920032451c2e70d4e228a486c3950d4e05a43ee8ad315622bb401481c916163b044738b6f136a240657f884d1e8d233e585800d11471e7c76c47fb81da048a1cac3950e5b1f746e6439580520e52302c60501590e5666183950392154a302c3730b4511e64b98604872b330c353872d16162b0c5378ab114aa012423c88310ff60e5454347fb866a0c8c06a812b0a7a03e44758bd512d2329c0564395866a330c353872d15861fdc744853503921f746c588ed15ee2bfc40c8b3707291fde7a6884c88f32e044b2853d0192035423c8a86829315dc66381488d4f225c35347c58f3e0032353c7db0d4e2fb43e2884d1d121a9c3ed8c430aae0abc5fc47c5975e1a9e561802916161f6c6218ab114de15f42cb8ad312be295442e8aff109a2b842e586a7150e2eac19786f310322bdc2a981f50d2a333a353c029161610f4353447988f21ea23d8c79f01591a9e2e5833506461aec62480ad11ce2f545b78ccc890b07447b8429b9b620d340eb83e107ba3acc14d8077031e062c3498bb3090a029232cc7df1ab5189607e80fb163118564e2817085230d041484611886234ea272c9231702139435944ff8b122eba01ac0c908f100962bb857d09fe045c01a8f4d004913fe08b8bcf006911e61b68a1888c304240ca8de1170e18e400c41238616085c09183088017036c0058ec4872b07d45b6430d99d20e546748217061a33a410b85450d790a9e1538efc887301dc72e86890992151a1ddc79700190e860e88018858f1a542068b95026d0a9e1d7879b054d0ae671f8a8e854f02b43cb85970b121f143cc8029054e2c0c56d8abd149e0034379878506421aec5d58a80854f0a9c15c87c50afa16242cb8593015a1e6456c82c714fe00a457e8797017e2c8a163ca4d157600a457e82e70d760c8c5338d5b08710ae63e2874b151e1f04373867505710a9e19a82a68567291c06a8ab4854f1b0434e857d0b12165c2c98797054e091401487af12be0acc37982c708662f247ae8818858f00340f942b38f8a1e12153c0ad054e165c3d7857d0b12257c3e28799066a37cc0148a6d14ba28ec3e982b31e223c32159ca570f0a20642198bc90de63d72153c7970afa16242cb87c50f322b145598a45054e0034379878506421e6c05686bb175629da153c57d1ac1096e4868ca684971b9c3ee8335030e0ebc5d183171392090c3e081130ec23812112cad315fe0cd42198bc91392088c12181ed01f232644158b511f590376024892f01b905de0bb875a83c7148431280fd0ab5072e2248f80832b18f451840cd8d9a0acc3634025800e1e84056400d964627b466b87a51d96033400680251c7a065450081cb0aee16241dd8481087a096c0568335074a0c6418b80f904461a9c2af41cb8f4a3bca0cac7a509423b2a012c00d0f4a3b2c1a080251402163460640258f4a3b2c3ee802511f224cc5d587a51d9600340b48b2301660eec21e834113da335c38086cd0446228c21941698fba3642012c7a51d96003405983bb019a2c8c62380250a4224047aa81690b2203c45864025822a0092059c577198900963d28ecb0682003406687dd16462ee45f388a3063215dc07c82a70775003606687a51d961f7459189ed153a34844268f550b9600341a080b30902072c500819503c624046778f9d004a0124112883110ce) (q (ReplayFast.packedGroup 6 0x203443c815b14d6077c16d88e1066209ac0298b7b15e63b2c0fd871f086a09da0adc2e7048a001a015c00b01e2056c01581f504021ae457940b58d3a197a015c0f102b602d453587e1066200aa0adc00b005a03c4055889906e60b744f98a5102f22b740ad8a6b0dee1bac5798afb040607ec6ec869511c21ca40d587bf10ea1c7c13b415b81e2002c0bc8add01562f941b982dd04020c8c5798d3f04da1bd436f815b155a2bec25f8049097a12dc0f4843b0c4e1cfc42188bf08dd07a6078800b02f22f9416e837304022bcc56e80ab064634fc136815b0e4a07f401689f303ee1b7c57d8dd90fd621d444c827702961f8c46c87e70dea2ab402484bf0cae0e8c67b86751bde0a8c12a886d0fde24020bcc6f90d4e3cbc579415b93e600b41008c8115e61b7c6ec8afa816b1f8428680b501e227cc2688097001600b4055896506e61ea4260829302b62b742e88d830b722c0467c874904021dc416d8a6a82b71be44af40b58a1a1f840788be506e60b7452880b5157e196c0ad40b581e202d4005415b9a5a29aa05ac50d0fc207d40ad8a6b04022bcc05a850d0fc2354435f82d9084a397479b807682b7143453840db8a1a02d627c876a816304ec09e8595014900ae16d8a9507c207445ef801900a60b4a005c2dd01e202d4055896506e61ea42608be5060200ac00586a902f202c467c87d30d82334419080db14a203541918abf14d62dac5c188c281b7045415c80f1161225941b987a909822f9416e8301005605e405580b1164a224400586a919f202d4668832701e2226416e88e100821c4c6f740b197ca0b741b9830112ca1ea40bc8cd1057203c444c828f06de0d9c0cf80b101b6172c4e68151107e224c0ad8b0882371f844c140db97ca0b741b9830111322594147836701620dbc3d4817919a20ae40788b09157e046c06d88211122056e02083268237002c0788727160225c416e889906de0ae4584839d17ca0dcc180828f06ce02c40a2819f016a0324668832101560454191805314d61bbc37b8f6f04121adc1698afb083a2384350869f0cea031c268810b003102d60058be505ba0dcc18089650f52334415c80f10156226405a8727051e0d9c2d48d47160102d605a85310d5205e42df84c1019200ac19087f119f2209438480db022a0c8c55f8a6b05b61bdc2a68549083a109421180530dca0b4c13583c9042608243f0807713fa16840ad80f5018d002e5f282dd06e60c044b287a902f216fc26080c90056334415c80f1015622640068709001614c405a81e901b6046c19189f316122bcc55f8a6b0e563dbc4068afb10f210d41b188bd04ee360c00781e10e7e198c2d289fd116a243a331c73f100a1ddc08c884f060611044bb89310da110d62d48d4683d325941b987a909820ae4055889905ba207c412883b0fe21cac147836f15ee0d9c1cf85a902a1002e5f282dd06e60c044b287a902f2130401580f10156238400580cb13e62424579400b85ba00343848be506e60c040788af312ca0dcc3d48179098200ac055889905ba1cac21a87f1101a21044128879001609dc2e581e88537195c08c41e992ca1e1c1b987a911320b7429880cf11c205440cf8def0fd20a6c0f4465392ca0dcc3d485d1098202ac44c82dd0cc6194a146c28d1bdd194e0ef88e0876302ac4b283730f52174470984c1015622641b982dd0ca6198c47042b992ca21c4384800d06e61ea42df86ad0f3203c45f282dd1ed61a9419087c9075e0c5c15c879917ca1d7c1d88573032a3a32352cb4b05fa07d406485a7116a1d7a15cc74b0dbe0ae2329c6a50e4e194a42cc695159114fe3a9863f0ea214fc00c475f90c62b7233ac9f3136e2c621d8c7c90ebe18fc781866f0cea19ec2a4894f07611d7e3e487c11f061e2c28682d90796397434743b3876623f229fc6bd0d721f240e888590f321d843af8a8d0d1e1a4429f88b690e303c43cb8b008b7303c44db89f3015622646f787e904e2051c2dc4863959e2bec2908950840f0ccc1d78f410f821d4410347d392a22bea377c6f705b60cc413546ad8f3203c44b2837313fa1ea2329c8991bb61c4c32946638b5206ac0ee88bc8ca71efc1b340f181e2124e0e483ba83bf0a4c74c81de81e303c411242bd884a3ada123c2bd092503c60788897048d03c61238be506e603c43ee81c915c6194c66886631772298a331c3230cc5194e0fa82011326298a078c1c912ca0dcc3d485bf098235145bb824701562f9416e800d0e12194c56b89ab0fba33e414983010192153407882f88ca72594006870906e61ea42608d4516ee091c055872b12be268c40687f10fba21e4412865303ea08044c98a608ca714b444c8be506e60b74668830100160c8c5dc8a608537020c0a8424792ca091c329829b193e0724571429b85362594354824706e61e943564653848e0a6c4b283730f4a194c35486ad8f3a2532329c373109a2f9455c86e10d7207d466882b386421f745bf4247853621343ef82b3048e368455c424785660a6c4268be505ce1aa43738db1048e14ce52187d306462972159c29b109a2f94356837305ba0c841a5834d16960bf43e981f501aa32b4525429b92ca194c14d8be506e60acc34c86ef06420d2c5a581f50fa632b429947d386e60b7417e8b4b05ce25646ee885e8ddf0a6c356c7df1b1514ce4b28cd91571) (ReplayFast.packedGroup 6 0x206210ec0e713e60c846c44205926a20dc10289d913e6039c00989dd007200ec6e68d5b138e272c06a8cf2840b27cc0738013169905c619983af1b890526324891c824f14544b040e78fba27ca051c5c50f42278204fcb7b042633a2008c16d0021004e04f89e10a42004c01e8039007625fc01f89f3014627dc05b856111ea23e44b288d7118a24cc5fb86cd0d9e279c34e87330d6e0ffc06c89e50fb61dac27e851508de275a06cc0250b8a1ea42d785b1052a12dc0b68cf8816f188c3078225054e2792051c09f13c2148401e803b007e1e444f7869d1055027e4f980130d82027c6aa884c813f1e644fd803d007e027c47c893317ae1e744f7409f8f3227ec4f28619007600fc2af40138d8200f401d803f13e6028c4f38bf7126a22c404f89d9016e27843cc801313f61e044f286190abd02de4f986ff13ae00fc01e80a313ce2fdc49a88b1007614843be856113ca188c153822481471bcc4f9409f8a9e36da03ec9e70d2a1bfc38089d7139630641918201168e1f743fa407b91ae379a03cc02915b9016e7b28ad080b3329c1b98969110e273202bc0b7005900de2ee8d6c804b00dc517805701b2087c50b80251406287c0a48f29122a2de4635873308b9015e0b8821d1466087c50b807900f6016403e805700b608146658a2f004a280c04f80a30b4a093450f81490b8a199c48c8917024e23ac4b28a0f0f12284c3d484b301ce0db450e8a06849b0874519807900f6016403e805700b60814665821f142e28bc0128a03054e28dc311824d0b12164c5098a0f0b96321c32c8a22806f28bc0128037140509361268a2f004a1c04501424d945e009450183390fb61e320b8ca2f004a280c4ff8171069e287a0b8c21f142e28bc10289ff049a213450d8255146e188c509821d1466172c03c807b00b201f402b805b19960094501809f0146313c0938919141e23ac47b87050b32013c61c848d02e109564ff824d142608745198a2f040a213450d85cb004a01e403d805900fa015c02d8ccb043e285c04f82a7143e049c3e38c82849b28bc2c880251842280a10fca2f004a280c10f857d1841087e0128a03145e1c0461087dd1eda16046ad8053005908760148a2e840b00945018bcf145d07f65c6881a83ef143400c41e98be637ea0eec2db069236320a4c60f0c32036208ec6f7186d00960128a2e81570e3c76f409d86523e7c103863f03ae3aba013c2231459009610287dd013a027c0128a070942283c0138e01144e0ffc6e6814913fe284c42680d51436307c5128cbc804f01e403d805900fa015c02d8025140e2304464800b0ffa282c19a81c9074a0c5c4df822303f900963ee87a500f201ec02c807d00ae016c04e8ccb05f2072460586ff137e283c34a811d074a0ebc51b8025142e3a7c055843d117e088c5b78b571a7603e450d855f0c1a009a012c3410f4a2d140598025143e284c426882d143601b628d806c823b01e403d805900fa015c02d809d199607244df86950fba0be437f8a0f068209142198bc9044602ac6dc80b308e502ae50b8e9f087a24b445f40a1882a151a04eca2f03ba016402d807900f601f402b809d137e016403e805b00f6015c03c89b30e3e081204eca2f00523d345198a07056602ac51782b303ee07d410e811d043e08747a68a07005228cc3708a0f0142027404f824d04461b6466381e90aee161448c8a1313fe20cc5de421f805228cc436891b03d2331a10ec0291466028404e809f01461ebc153874b0b76036450f8c7906421714111821f0cd5047610e811d145d08865ed82099e96086208ec6e3081600a45c18d99143e28cc5098209023a285a10fcc95049908762288a1708961b8c0fb8245145e102c0148f4d143e28cc5c18a1304121b5c35b81ed1d72353410c42098baa1464399874b0ee628da0fbca2f03ee08160148a3283ef016403e805b00f6015c03c81dd03ee26ca055c6e7013a027c6d88a2913fe284c06a812f10622e040558cbd14161e8450d41f780fa01ec03c805b00ae32b431641dd83ba3d3451741e9943e28dc794882d0c32009450b41dd83d207742d38a2283bb281c3c88a3303ba088c0fe8867015607da0fec2010142027412841dd83ba1f520f4c1dd048a254c0f4821d044207b403a87451f0a1b6a0fbc79f1415077e0ef86b683d309144a981e903ba1ada0f4c1dd03bf1d143ce871d098a0fec2e441dd8dce28ba0bcc8a9044e2fdc27084428107135c332402d86961f7416d87010c6a33bc13581ed043d002e07882b900162c22015c58b0afe3ce2005c0f113e600ac005802d015622644b283730f520a4c260817903d237bc0ee8083048a080467c8713001600b44b283730f52130414980ab100a0ae416e82e7076223840038de30535020e4b283730f5213040058293005a02ac40480f113e60b740ef8653010623820f4c00b005a25941b987a909820a4c055802b02f21fc444a882501e204545f282dd0082077c19382fd11c214c479a417981e222645f283730f4a0b74173835102ce176c0b781a915d20d8c19087e103ae0e6c15640838016259414983730f521304055802d101a21e440488570fe2210444c82dd040a1c7c13b80bd02a2020c0cf828c82b7014c377402b92ca03c43d2802b06e61ea4260800b052600b40fa82b90156226416e89fd15d205e464f8d45157e)))) (q (q (ReplayFast.packedGroup 6 0x291c19189730ff100d632b89bd0a7a02b40038035156a1b8c523859119891b8e11281c915ae01e456f8f4d15b226f453086950a7a02b401a8ab50cae268c00d80b315462b146328049087a176421d8963117e1cac394898b18c20e5405d8ed28a7b01e40e4879f1ea900d632b852d0dc600a456f872d148e2cc40e48ad7137a298419a8e77152e2a8c56c840d08f229e440c81f516da24a459b8b9312d614f401a87a88dc7195c5628c6509422a8c03c81c915ae10342968657044a268c56f8b31190e14c456c8f4d14f10e5e1a28604857706341cb422d845a0aea01fc971007d1b866d486b883bf1b7c0ef46d3888a1c743698d088db70e543dd46d791ae23d2031c3e900c603da277cb8d18b907f66c38cc116c21ba43a684ee807f1f5c70186df171a07f401f447f887a11fa368c6e90a2a1daa367ce55011d1b2607a8e0a8d8b023c3d38e548ceb19d424e46ad833e16c204fc6fd013d152604785488d4f026404a8c928d4b0c142a646a1934a153234fc27308e119d646682f88cd70c4c063466393a21dba091c0ed065a15e4091465f9e3e3b8232ccbf31ed238fc00c4653884a133a324c0670e61166618d83190446166231ac28d0f6d18b63e58b5c8c4b262c302c7270e4a0a422f0cae9159e3afc307879915b9108e211860d0aea15ac4b3854b0ada112479386bd041e37522e9c3e9008516ee2db85b30356171c14d45b994ee148453c45a19a5e2aea2cec859159516661cd8d168b270d044824581868a0a422b4c7290521158615c8290804b009433a4163804a33e2009c013004a058a2acc013004a189206ec013004a0372021c0250026010a05dc025017515560098025114d14c6012856889c300946f844dd8026009478c44bb8026009425d44d78026009446844c5804a384a25cc025196512de0098d94891b00940098a1488e700940098c5888e3004c01287be88df004c0128bcc88bb0094595437d804a0df2221c013004a13720d5c013035510ee012801311c505ce009817283ff004c01281fe886b00944c2441d804a17821fdc0131a090ee60098de2876300942e943a3802600941d14395804a004c6c14119804a04621bcc013195d0486009812086df004c3f3435980261faa1a2c0130fc50be60098025162d0aee009802510290ae6012801310210ace00980250aa90ab600980251015021e0098025010d0a8e01287f080cf0094033429b804a2022149c02516490a460128804851b004c673426f804a33da136c0250026201a130c013004a09ba12ac069163e186a117c43d02c1087638f8af5158234c47a786b2840b1c742638f848267165468d40f18636221418b40e795be2bd4560851b1e9e333a06fcb5708660abc44240a38b06028a045c08b043502de06f83088147145472582bb010318e431e801880ff075c099407d842e228c35e403f9d6e1eb416c8ce8807b0b64604403b9ab200e67b48c10802727cc00989e500722dbc01e803b13b9004e00989eb145200f401c8b6f1b6e276201cc01313d600e44eb86ed10c2239c00989eb0072275c37689e5007e1e6414887c713c2273c6be89d90966366c4e3403f802627ac01c89d70dda00fc1ac89ce807f279400989eb0072275c376803f077200944ec88e7007a277428c8d6b13f6186448a896300fe25fc4fb85d518721d644d087a90cca12e4364403f802627ac01c89d70b1a28fa01dc03b007e157c037861900f900e601e89dd002627ac01d803f005227dc01c89fb0f3216ec4f08521016e156447a83410f36273c07889d2807300f44ee8039002627ac51489e5005227dc01d803f0c32157c4aa88f511ee2464362802512ca00a44fb801313d6020403f897f1e9a273c07880ad06f2028c3d440398072271c00989eb069a2a5a03ec90d13f500e6231803d002627ac08a80e7064200e41178b7f0fbe167201cc9e713b2103401e89dd0a3200e401f807c81cf00f44ee89d90a32118c01c803f01ce279c206807d88e201f445f40e7822a276401e89dd002627ac37080e7139e0d04733859d045d039e28c803900760354095882f00fb2dbc5b9403d802627ac3ee8bbb01ce271c00989eb0fba370c4eb807d13ce272c102857d0aee27944ec84790079081600989eb0fba370c4eb807d13ce039c4e38be7139e0c8c60c886712460cd45da89d9020703544d840e780260c544f5407d866a004c4f5803d002627ac3708b9d00fa27843d089d3045e15f44f28ba5138e276406a82dd12b6272c3c9832313ee1754302407d802627ac49389d7007200fc03e87ff08e101f600989eb0dc22e744ec822f0afa27945d289c711822e04259803d9e9a273a009c01313ba27cc073803d007e01f434e869513de279c10286cf0e661bcc6c9876d0f0a098430383951b821adc35c8f0512a61c7203ec9f301ce004c4ee887b125e24dc49187fd040a040c10e89cb00fa30641918f6d138d087643d820513ce24d43f789f301ce004c4ee83391a3e275c00989dd13e6039c01c803f04a9040e43d820513ce24d43f7801313ba27cc0738039007e273c10e8103068a275c12acbb51bee276210ec9f3139e21ec10289e7125e248c073801313ba1b041978be7043e2ed42c081f513b22d1c4eb4205926e1ff400989dd13e6039c360803d007208144e786fb13960874129824d83ea087e648832f176a) (q (ReplayFast.packedGroup 6 0x1f6c5dc824d00f2146c1558055154e292c532804901aa0c8c1f98f51015a23c441c8aab02550156155824d00f2172c28d802d0fb62ee410e81f3036614b410f8969124a23ac02a82b1148231241528e56856308046f6421f80f2172c10f800c8557093403c85cb0a3600b43ed8bb9043a07cc0d98657131e29f45398a3d14ae1034024853511da23ac46289690bc6003466c84bd0e5611d446d829306ee1ec2126c1f312bd087e65387b0843b1a6401641f38de6389401641b3988600b20bac8ad1bcd058e22c86dd0ae101b6011842a805b124c01640359b6a000a016c1c9137a00b40038174805b00b4112852d07ae1b9c42680790c26146c37f89bd0fba072419a87a50baa01b433281c11d5e06cc1fa843307361edc4bb8975006a23ac4b288d700be14d43d485af1a5212d4355829502c506ce01682250a5a0f5c373884d00f2184c37f89bd0fba0cd43d28c690616087c1b680c919b23e2c4b4419f8c262de445687b7056a0c0c2d8819f0aa905d63e280ac82c726ac0b1402d894214b4016834d02ea2a5c42641758fba14b401681171b9a14b40f98b1b15c606cc5528ac7066e05d43738e170c2907ce016834d055506ce016834d055612020bac52d109a2b9408b81b2805b00b453d852d14922a944d386071e9a26f45718b1b109a2b945318079022e1a54024851b1eae333c47388ed03ea07e439488c5193211d431580ad096e2362016c52d14922a9417381f300f221343d080ad13860dcc0e48bcf15c600b4531877702e907ce28d81c9005b014c5248aa5005a0e4a0d9cac7066e321a073c377072902ee2be8be680ab015452d405b80520076250801c80af23d447b8b8112ee31dc29b8407097500d64ba88d712ee23ac2e6853702d616c200ec01d00ae0c4455780bb03922bd47a68afd0fba29a200ec0570676072457a80e7014a3bbc00e8585021237145898ddf06363d1430b401d83660c440e480bb15823d3c5578af5049a2c2c568805b006a2cc4643861515fa10c400e4035955e02ec560805706760934188803503923d3c58585970fb607cc3c686e7135907ce28d8921067224a2073cbcf15fa015c1888aaf01762b040e48af5049a0d3c5758b311ec2321c1588ad080af02ec560824d062200d428d81c900a6039c02b81f281cf3d344de824d062200d45858aaf01762b0457e81c915ea0cbc7a7851b0d2a139447a8e1b15a220640fa80e7054a2cc20d9c0bb1582093418880350a3607247a78aaf15ea2c2c5818d31062a2a6c0d9821d15fa107c0f9832f09ca139c40c8975070e38d4214441f81762b040e48d31049a0c4401a8aaf043a2bf45858c3d19722b4418a8d41153508760d980bb1582093418880350a3607247a681f3083e2abc05d8ac10676072457a81b314da02946988b03049a0c4401a851b1e9e2c2c5428eef19c2087459889211252165c19ccb6f172600cc3bf853883672f3c19c81c91a6209341888035155e02ec5608af516162bf461e8cb915a206cc2c281091bbe18342cc41b3955e072457a8afd049a2c2c61e81b3150a0ce405d8ac1062200d428d8f4f14a6014c06a853911ce23b43808b49166e38dc6d389ac83670c5454d8311036510a63618316862b093418883510f450c4605d8ac103922bd442687a1015a141c54282dd085229b4777879d16060874495888d06220c5464d8a5286230c44270450781761fda270caf5160634c460e821c817702ec44b8aea817702ec6618ad08177072457a885d15fa1a54126816914a62c2c4dd854f0c32302c2c68aaf19b617644de833514da012421d882f117e318405d897700ba0e6c18c80f90abe23e44998bf7044613842198a8489970e6c4794491918e0ae4474444f89ea0c6c0de8a38849b09343aa43f583da090a126c6ff054e1e6403c8aaf049a1f3c56885210f2e1e6c05687550de61b9c57a8d3115fa3c6c1f388b1044604dc5168a84849b1f0c1268afd0dce2fb45f98b9f0e96251c2b187c0849b09342bb8efc849b07243cc82a716621f0c4de879716061a743608dcd01ce09341fa441f862a2b421fcc3f90d6d105603b8e7b031a0c2219bc3371221102e357871c866f1e743cb8c6484d3114c68841d381d60d240e94267889e142c2474103809e0cdc0818019046a099c03b841f0922132c2a3413f820a34ca081c04f066e040c03b8c4b082a099c1188c3f027d099e133829904d1040e20f8507092101e601a81c900521e5c7aa40358c9e00d456a81c915ae1bbc55a807914f22d141a08f070b26308c56c84e7154501e63778ab5006a2b544de8a6103922b5c03c8ad90dce16442058db111122a8c5238b370646040a03cc53d015a01e456f837305ba26f453081c915ae1bbc55a803515aa0cd44828aa31c1a0c8c34c8a468c9f072456b803515aa19a427f8ab50b262a8c2068b4518462b143ef8347148e0d044de8a611e0e2b6434a864f09ca2302334c03515aa1f7c4de8a6103922b5c53c82010cd2222459b86ed148e0c8c3778ab5020630b455146ef806a225c56a46ed83922b5c4c38db1184e2ad43738aa3177e2b62334c07915be14f405682dd137a29840e48ad704020db401a8ad516960c041908323019224143348a468dc70cbc3ed8f0709fe0d1c40c44858b3614342898485003116464de8a6103922b5c100840b14521b9c5518ab51b62) (ReplayFast.packedGroup 6 0x383a249c01b1af111fe00d868088eb006c5ac446180363bea0dac01b03690f9e00d8b6a8083006c02043bb8036306a1a5c01b14d50d0600d8ae8866f006c4db433580362c02157c01b160d0a9e00d8aac84a7006c567424b8036167a112c01b157d087e00d8a8283db006c52841c980362bea0c4c01b15e505f600d870682d32e1c1d58be08293184c26341218f4201e208bc2b50971037e3cf8456817333c429080b91b3e22bc46a85b081b30ed433040b38e06013c2ca845e815b0ae439581470521023600d879900f22b3c29085e1160e27f42d7405b80363b2a02ac2b3129500b65c881490ea60062014c63b06620b6c1d787cd1e8205241d0401d803626dc54c8b01029a051c219401b803600a400e805b0c0e257a00dc05b198a00b427f8029003a02cc19b8f4d0fba33bc30382e700361184056807901be089402a87770a42267c5658ac9158e3d6c42d817d14bd0156016805b01660d047a680df044a01e427f8029003a0cdc0b487dd19de181c1738055149a2b944d78acb0b8a003415584b70e1223dc07881e303da110c63489631d2d0156016805b01660d047a680df044a01e466284ff0052007419b801b02d21f74677860705ce11840568055133e2b245638f5b10b6167415580631262215425b872b0e520b8c17280f10522088c1a2843717ed015606f822500f2016c01684ff00520074059833706823d3400d81690fba33bc3038e1b08fe23d44b288d7096e03c411183e713560364571402d80b6006c2318461015a023402a80290fba181c7a6801d19222134016833700f22cc4611899b156e2ae45598abb1e560f9c47a88f70446259446b891912ee28b41f481210449015602a801b011a016c1738461015a266c55b8a4300521f743038cef1e9a00742d08ab914ba213455d811700f2037c1128b9702fb176415589310e521cac48f817d12c625b45bc891b0f6e03dc1ca417d88c202b44c5848d05261edc17c897b1236250a06fc05b0052007430383ba811b016c7a6808d00b626f47928e67068210a43798c56811b016c79287df168a0d0404680de80b7217402d415d83121eb202dc7dd00b605f43c1405b80b61e6442689bd08c202b40be815d0bca001a0bec05b109a26f43cc8461015a1624003415d80b605f4426405b839200a400e83bb00b6195c2308d230159016e02a815d00b6330c55b405b80aa0d2c2be87df112e0abc02a8a4308c202b402d8a750016219c16e87df00f2006c2ab8c210b422ae452e853310be0124191888304a6214c1138d67043e124a0aec0790036092c23a82a7044a0cd453b8a7f150216e4311869d02b911d603c87dd0496015455b8a7b15ca2b1c5738d911492006c23080ad137a00a4531801d07af002c06e424b80aa092c19a889714e90cd602a83350697225c55d433580f20a9c1128055066a1184056805b001623d470d801a866b225c559424b80f2006c23080ad14f62b9456387910a42007419b800b11ea311a00dc01b09422a7c02ac02d00b5006e00d8055154215dc77e80551542089405987dd08c202b4539889700aa2a845da834b0011015602a801b112e2a9202ac01b005221740b489bd14b6153c554801d132e0cd432b8461015a29040e48aa707ae092c00682250e12001c25b879d01e207b403c8ee118d214842e284b106da015423a4151810a0542272c471097513863cc8078898f1e7403c44bb8b76170c2d944b792ae1b1470544b58f2601e224ac61d0bb105ce4a1817286cb052c1b2429783de0a5a249c87f1659079e29081e70ab51206263871c88eb258c3d444618f3e1e54230419983321552230c9110039115e0568a98887708945844433893212542c044298636023470543b58526388a09cc1091bbe15c422b83b51b8a0c7c68181390cd6043c12040e9865a16ac0748f9480f301e456e441f866208e475643d9865236e45d383d902223e1a206c1870c950fce1948316857f1d1472981df057e1e7c1d4c9c10b4d02860508548874f1db433c876e87270ccc2a943878fc23524277411d85b604721bec0c5063d0d3e3f0834f171a17e4289868f07a61dc21a7c3470a261f8472284ef0ed227c21a3c7e1068d0d361d383a8868f390c3d6433b85b60cf41ed43398e520a4a197cd0b0cbd06b61948a9507b23e1c0d6862e8113024c2f980bf0fc237ec344832f078202245e18548865f0b6c59083da83a7075c2c581e91cc102763e4809c839b02944fa413f919e04245498db91d3613c42b841038b1e074c09f858f0e06040a09fc1cd027d0c562c584608623020450442ff86d6301c14242b187560f7a0d7c2db07b621ac68c81af1ed1033634a8bf7019a08b2155c91912d225dc65f86610f52048425e837c854b1c2434e84691afe2bea126c6df0ed5087e5a781aa843b15ec22886e91ef90276577809c83e72f7c544859e839f14542c38f030c7e2d0434882d903a21e2c00c40bf8652144c2868a95152102ee15a855480ab188c34a8b4916de22b421d891f135238b42d7843f0ce900b602a802d0fb602fc05d802d00aa1f6c1a38cef1e0e14b40e7857d0dc60cbc1fa8b5701be315a0e7c055175e00b205dc055005a1f6c05d8095013200b402a87db068e33bc296832f11ca044c62b4141839e04140a041b385fe220c445885317261aac29d4055836600b43d281f3043a))) (q (ReplayFast.packedGroup 6 0x25d4443889912722c741b480670546234c420815118a5119e21d86971291076634b8341066e07621eac7230d2e0d0419b839d073e12d428d85c107aa07b425d84b30086119a25dc5c10a360dc448183e8890710ec34b8341066e094c28c8d9d10aa04dc4a4893b17262cf46b584db07290d4e21d87230d2e0d0419b870f06a50f564ae834b19c22ca4153437181ae23ac443853b0d622c721b2c341066e25243dd83b912ee0a4447588870bae2c74358847286bb1f5c7b943558d52016c19b833506821a5c391849908760184390815f00360d4e0ec84b485130c8c0f641d98a36170442a894912060e741cf85d30b5d057e354852d066a10ec34b83370ef60b7410f815f00361f5c1c78e11065202ac3d683bb096a16fc0c6859f07ee01d44ba87bb07360fcc5e28e3482bb03e4084815c82bf1aa421d869705ba087c3bd852d06820cdc3eb838f1c220ca405587ad035e0eec25a85bf031a0fdc2cf88f500ea38d410d831b1e0203e443b815d87e2094a030c4990d52016c19a82250fae1e5422b806102be1eb467482d903b20b740ae41d98d52089402d87d7066a1264030815f0f5a33a416c81d902bb087c766832902b90766354805b0fae0cd424c806102be1eb42df82250f2a115c25a83bb08761c8c390833703b20dc414882890e761c3c2b0846f072a241c0a588a106d10a263eb87ad19d20b642fe84b507760cd421d869705121bac2f88eb7129207f42f04289866e1e5422b837105360b9c3eb87ad19d20b642df84b507760cd421d869706a60a2444e8899127a25d438d84970db50d4e25a827306a606ac4a4428988ae0cd41448497167a24fc49e88d512f216cc1aa87ba85130cdc14d829108ae0cd4354839506d205340a582b905420a240ed81ab08662cf468785ae83b31f5c3d68ce905b217f42df879508ae12d41dd843b0e461c8434b8341066e07641b2834b04020f5417d8889110624f45b888ad09ca125c38a835c87ab0c841ed839b04bd0d9621d83370be2097a0ecc73b0e1e1584683835c82bf08943ca8457096a0eec3eb843b0e461c841a0833706da1eac1c7821f05ba057c399873b0e1e0d7444f88d503b23dcc1a5435d86ce0d840a3839483b3080439d82dd0e461c8434b85610b8e0a441ca836503b2226a0afc2dd044a10ec39187210d2e0cdc12f839d073e3a941a5820103b2057c44d890307a9076649288870d661c5c180415f85ba051c1ae82a30086209438d893b110e334418083231a790186354805b044a1e5422b84b507760cd424c843b0e461c8434b8341066e072400d815f03b20db41c78b8d043e0b7412f839b073a0e7c030813710aa235449d83e900861c6c1ae85b680c31c8c3908697066e1484293852904a601841538483125e2a2c71b822304de30bc1a5448391ae24e424185ad0b521392241c8d711320f561b3871504e612ea12fc7bb129225d4293889906c61a7c1b041d98876006c3ca87d70d520cd43d685ff19d217f416c81d9012e02547d38c170792379428b875d0e06120c2a585630aa6209c14441d98fae1eb467482d90bfe1e5422b84b507761a5c354825f1aa20f540ec815d07be318c198839b043e05f416e8e5112921786290825287ab3b346f08333043e094c1ed82dd0a423c4a12fc7d70f5a33a416c85ff152a39f20afc6a900b6089425a87d70932057c3d68ce905b213ac6b485aa82bf1aa402d8225096a12640af87d7171a01841ea85ab012a06ec7d381bd0bc2097c68c45e182fa0f241e6831887ab13ac28484f905b605f41ea45c38f2a115a272c71b0b5e09cc29384e48ac31cec39e870d0b66052c0a3856086cb1c3c1b2846e89331aa43c7805a87ef235c1fb84990b5d103621f84070c290fde46b88e11bce0b8c238423d82e218b419487cb013a10320b1c3f7047a058c74943f78f1e1e5c10f83af07ed116e3e48a8e87ef016c3a585491afe1b7c71f823f0d6e04a41fb85c308b60064685807701c619c22e1c4f51d25058e7c18757047a058a2dec69d0e6e2dd21d0c33105b639041d083e086931d44316418b86920f8c0c5813c889f0424589844f1bbd16ee16e8e94858721dc1618db880af188c02b413f804604fa0d7c6eb035d16962d286548b7316943d145ab8b4a19422d0c5a50c11167e2d286028b3b169441e40218b4a00822ccc5a50c0112b62d284ac82cb16940b2415f8b4a193203cc15f00f112a625480788b2f17b403c415782ae01e22c9c5ef00f1129625280788b23191c03c458d8c6e01e22c4c63300f1161631880788b0317ac03c457d8bd201e22bbc5e700f114fe2f2807882f3190c03c40578a42015a09fc32d027d003e0078178835f0cf40d7448d80461b82204c78f0a7d0dd6394848c81cf0dd40734089867a022202cc2dd00b100ee374803a87870f0c204456386661cba2acc7d71f31121e37b8dbe826704cc2434001800215622abc70316a9135e3ec8e48805f00bc26b4393952a0e4a133c6e904cd081e3e58206839715d40e54553865218ba287c5870a1d15263a58e5280c317f4030453d87ee3ae200acf69002914ce2de807888f715c4274847b0855141e16a876e89ff0c5c1948331000d006e00d888083e7006c0f942a580360a92278c01b0bc1009600d80248057006c0154469803611a20d0c01b0341139e00d8f66896f006c6de44a18036) (q (ReplayFast.packedGroup 6 0xa4c4ba8dff06060e8a074c67f039103965c18e030dbe2fc407482db090e2fd407280ff1a022c4207fc6df17ea2fcc4528671003103a62d384570f5e03a4107800681d31b7c5f88e0308ae1ebc003808f1df1038e030818901c6380c36f85a707062fc40748bf3069a040407f86588203169c36f820d03de30c403b815506d503fe04a810f052e0daa079cf690a0e3a42074cb831c061b7c5f883830b4e1b7c1d286a7091a0a5c1b5810f02b23da464980771afe13a433140e3807e009c19a801b024207241578341066e184c079897712ea25ec498891b12a23764290852904a6038c1a588a9068a350430280f703d9038e2e281c901e625d44b287a906da25ec48d85c50c2619940e083a51e7900fe3ca8061031203a425a803f08ae01840c4802706820cd407181ed0c261cd434e87a503120cdc0798dad12ea25ec29088991272246c12980f70e320a9c6e58649052a0a3c38d85ad06cd038e1a086130f5e36b429082530af2093c6e88bb101d610942438006813f1974129403f88ae01840c48335004e038c01f81c903da0d042c9861319d20a2c0c4830d0f4a1ebc19b8d1d12f6246c003809f054e372c07b864881c7038c074c03f0391038e2c980e912ee25d449880e281d303cc1a040e38e6a1a742c988e10a42094c26986c681a7048422b40bb8c26048205bc795055d01be16e879b08ad017e16e85c2808f12f426084bf0de22682013c77b0ef201840c48341066a0cdc0238115004e0894069845705ca0b7410f80b7055e1c9c39285d500be038c12984f107ee23d448b897500de03e400280bb0875038e1a082af0baa0b7410f833302e236e421d839b0c26038c3db405f855e0894270843b0682175416e821f06660b9408a877b0ef2017c07188f5122e2e6c0ae840501d236e416182a310ee35641cd8e8f1bfe0722074c77b04a613c408b855a816f115c16e821f06660b8c1728225022a0d0419b838f182602ac07483430192083c05b83e508360dbc09f882904a613c425a877b0b8231cc4738b6f115a36142d8819d01fd034e069812081c71dec3bc897712ea23ac4b2805f0a6e1ea4178821e81a71e541a08027044a17040238d4109e2094c08a877b0ef20cdc157879b0876004c47a891712ea02e46c280bb856a101403484b8804f011c3bd806103120d0419a8337004e038c0698dd3043e0b7c1708d4104a613c43ca82af0f361c9c2e280ba81c7009c0308189008e0484069c45705ba0ccc10f884701da1a82013c047004e165c09084571cc20b7410f4027808e1dec3bc80610312034c22b82dd0666087c4fc87fb061a048c2c78f7904a613c415386df039216e4013813481a716fc023877b00c2062419a83371ba6087c16f82e11a82094c2788795055e1e6c39380bb92e2038c153860508660d142d786d70a0101f630982aa808f0cd410a82af0e4e07b43bd8341066e011c2df807d043e0b7416f82e108ae1e6c090843b0c26038c21985af11ae245c4ba8943080a02ec3db407d808e0854030818906820cd4173832912260d2c069807d13f23de420a824d0dbe165c21d81c90b72184c0808e6881a716fc15781ed0ef61de41a08335066e1664112842d09c2048420a843b08ae342c735805f05ca0b8c15386df122e24bc0e4801b12861b1c39c84dc808f085415781ed0ef601840c48341066a0cdc0c2821f008e0db41bf838b1cf60e3422b8d0b05ca0b8c153826d044a17543d4896911d614dc29a80d308020e5a136c4250d4a2c52126c91306521f2c0b18a2d030e090c1fa8b151441061619a82af0e4e07b43bd8341066e0b7416f82e108ae1e6c090843b0b8a184c07184330b5e235c46a891712ea25b43d9894304d9038e157877b164e0dec4b184b7115a3d7a023c215055e01840c4833506523844183820f008e061c071824d1e4e0d5415b81851dfe16e21aac65f1a16106c70488b308fe04442b389b8849b0ca45ea80050b71038e4898329066e048422b82e505c6038c32f82bb1e4e023c2a984290a121d3412642bb9a16106c70484a5116611fc70183fd0ace382a023c06103120ca4183820f1c2208541578335066e1f2c15d85b908ae0b94171804701c7059c071860507ca0d12023c7cb08760ca4183820f122638441738341066e197c1aa82251c12175459c8f2711d60c6421482ab075a1b7c02384f086ab083c0478f79094a1d9405742bb9c220ca41d28bd5056e3c9c32f841b1c12342c35b847f0ece0f6210ac06103121e5422b82dd043e0e3c62d80ab042e08541078c1306520c3415d84151c12133479386b70dbe10a21a9c77b0c2631d43d9417582ea239a030c6a900b601842e141af9a8207b20afc3410c2631ea09cc13902a30a8c3a78e3e80c31aa402d83bb00c104de44383b105260dc458e81fb07f5018619a87210e461aa402d849900c2057c296869706aa04dc10f81af02a10a8e2c88179003106be3eb838f0156304c25a81af0f5a06342cf8075043638d443b8f0082a310ec1298519115e22c46c280f91c2a2154769413788761c8c390869706820cdc1a981510e761cf415182530a32215409b889b172622c46b58d8505260e5417c819d06d10a8e399869703b20d741a582011aea24845a38d87054d076628d84b482a30d4c21d87230e421a5c19b848307aa0764233851f0a3a0d943dd81fb12ee) (ReplayFast.packedGroup 6 0x1bd434e80fe807f030c10f81ed06960c8c1c185130f3610ec3f0833501e61a3c0e081d1079e0f4c01f811317a903ce1c183a50fc200841e68bd5139206ec062c6df11f900862898c370ee213ac36f875a803f00743ca805b0186087c3cd843b074a1f840f68335003e0f7c1ed81d503a20c84198834b004216741b5827d04fe03dc03b80491a160a9a010c3a50fc20f6c198834b06420f7c0e881d5038200fc062859b0a2601dc13c836b0592008411183130cf61db427e86df0dea0724153869d0d4611ec12940c5813235dc160831f06d60084062403f86961e5415783a50fc2121400c874d09da13e46a881c904861a2437a831f054e03e432e804904a604b42b98831044a2e046b7401f803a1e5402d80c3055e1e6c21d80bb074a0cd419b82db05b20b540798167098a007c10c82850d72169c1b5876904863cdc18f8081002d007e07981d505aa030c1d28335066e076c0d5810f003205541b58191052e007c35c86bd0a8600fa087c7e10a1a3cdc3068e65010213e427a81c904a6049c15280ff996e0a9a079c0c3043e07b416d834b06460b5416c83a50fc201dc2898d0b054e012407980f706d616740db886881ef07b414b81f1162a1af418f822507fe03e406a851b0c4103ce10c82850b4e1af41b5824308360df2061c3a50fc20ca41bf82b70fe60f741ed8309042e083c0e882d5050a0dac09080210185038e28685890d1d03660f6822507de0a9a05dc01d0fc2003419a83370e66006c36f88fd0eda1dac0c982d90a2611bc03b81670c0901e637b87e105b6074461b8f7080db312410f40618f1e10ec399801b0dbe3912023c89b12ee0d8c1b0814b028e1c3c13882910f76189c15c403f8fc20b643b48e5d162a075434940278dbe0eca00ec03f08761e3c01f843b003a0cd40308027008e01b40c481c90d3a01e205bcd0b025239c203cc6f50682138411285c109c2146c03c86b680db0cd415787250e4e00fc21d84e1003a08943e58061004e011c0e4869d03120a9c036870d017623fc129879b02e2115c0f680b7008502ee3e580ba80db0abc3e5806d01771bdc16d86b70eea132475b406d8f36115c1a082a709c217040e4833700da0d2a05bc64b0f7a061c11e8321011b1aec10f406d8a361a74457885112fa23541ff840107121af423881f504e6089c0f5401d807e10ec03081890f96011c00e860d09e2108c04680439e820d2400c83b70222090c0368570803b00fc21d84e1068201840c4878f055e17143e58335008e072419b801d0a42149c294825312e20a9c021896912da24c448d808d06961ce42de817103da03dc332860503860ae2046c9710dee0b6c15e86b6808706243cd845709c20d043c782af0b8a0cdc0da862512260d140ed823d131228b200ec03f087601840c4878f055e0cd43928727004e011c0e4869d011a25c400e88551205007601f843b0f36115c27083410b8a0cd4393804703921a74013806103120cdc2d785b104c20fa400e814b03b6010c150822b016e087c0da825b12d2258c1cd8817085e371c0fa815b069502de4898a34811b13841a082af0b8a072434e833704a6214c4578963122a22c446a87a90efa02342d8816d092e036203cc3ff12f9011e0308189007e10ec03c86df0b4e15243a586b71afe02dc2748046816f198c3b78259104501e601f843b05ce058a023c477186500fe030818901c6011c10f803f041e169a01fc061004e0cd401f822501c6011c10f80b701fe06243d786df0d6e0ffc09c807909e2043a03cc6df0d6e2fcc66a85b9017604fc228853d184a03cc2c880790a6504fe5f781110aa504e60c486df0d6e0ffc07f83bb096a146c0ae8534821f094c28c8c7702be239a07fc3410baa170425a82ae816f00fc1128341021e02dc030818901c61b7c35b83ff007e089429a88e7007e089401383410242184c28d815f0669011e0718061066a009c01f813f08ae08940878046817705446154047868202ec02382250682057c473813912ee25d442a88d70e2202dc0c486df01fe089209cc15f11ce062436f82250f661c2c38688af11aa02dc07fc7e50b5e04e40f64047844a0d0419b825309e21464023815f11ce245405b8c7701fe0a34330861b0f660ad424884650e16322205bc5d5016d057e5bc88530e161eca0aec97d11ce1c446b1413f8012018407186e5031103fe1a0833704a613c431a40e58dee2fd2071c027007e03fc090845700c20624013803f01c603fc19a81c90d3a006c112834101ca0abc2ea8913043e06d477a837312d6147c28e8c411c7624f430f861d073a04d2072c0e5044904d6159802511a63a1a07fc3350392057c11240e381c6115c19a81c9007e0894013834101fe043e28d812081ff02ec6d640e984a613c478740e3866a009c01f822501c603960e483bb18f612d2071c34b00361ebc01f8225004e01840c48341066a0abc00387250652039435b80e3054e108420b8e7b0daa197a071c1c90d3a0cdc07140e583921a7419b86f5054e038e24a81a50baa18943d480e71bfe36044bb83b9126222a201fc7af00c206241a08335007e0abc393872501c6115c072801b12e203fc15386f701d2001c1298123065216e44fc865f084a165c739854d05761b2207fc7af055e0d0435b842501fe001c7bc832913f103fe0e483371226121c10f81670016))))) (q (q (q (ReplayFast.packedGroup 6 0x47600e80210a5a0374286811d069210ec129818f025a072400d813f0272264402d413f8a1a1f846a8876b05b60b6427b80770aee133431181331c3e0a9a09cc5190dea0a9c4c08cb9125e15dc1c18e7b08ae22e410f412d803a14343f0874d1c861dac36f805a823b0cd4234869d01b6044c0e440dd8a5a008400e8335007a11a434e81c901ba044e0c786df0b4e39ac64740dd8dbe1f8447e81d11ab2139a01ec25301ba146401e40dd803a089406e838f1cf60e341c5805b0be609b206ec2250226115c19a801d0042094c04a843b043e03742fa8e5d00b62cfc05a40dd843e08940898457066a00740108253012a10ec3f08d6501ba13bc02d80b50dbe32d42d3848d1daa0a74588821881bb2a543f085131d661a3c1a780dd03a23da2089c021003a1f841c183810be62be400f40dd952a1f841a78b8d1bfa1d6c289838701fe0f3c18b40b58036072402d82af12e2002c153892f1301025654a87e10cae13843c7879b040e027474981cf055e115c0f683a1043e0724153800b01ba0d2a01ec01d012a1e6c04e8457007a087a04ac52d04a6008400e843b012a087c1c780bf1cf6016c15780bb016a036e3f0868f08ea0f4c65840b588761f8419a8577099a188c65a80f3186e1dac16a875a812b10ec129836d0042007419a803d08ae0e0c1c2805b055e00fc05d834b012a07b400f80d5064616fc2bb84cd1892188c47880f3111a266204ac5130fc20e4c0eb8c1503921a3c1538cb90aed00f6173825306da2a54010801d0fc20d4416e8f1111ce220c01e805b012a07b40eb833313063abc16c8019073204140c081be812b36ec32d86f7069500f6296836d0fc22e3428985f90d1e1a240eb81f303da196c1a54021803a008402d84690079018654a83de807b1f8401e808107560b5472080b509de1eb428987751e2a03fc0be83170af60f3c67d403d8f1e00f40f6879508ae12d40c487e104a614840308a95074216941a581d103762f6c18c821f06420b74788820111060bec3fc836d10360892030c1ed0f2a115c3f0850d09d613e416d8e4306963e4c3d6821f06da3c4410083231f4500f63ca8457096a18343f08f3303ae0ccc6ac821f09ae3abc16e80810032094c2ac831901f2079a010c01d012a00f4030878f0fc202041d582d5016a13bc3d68513004203fc2b28317079e37ea05ac6730f560f7a01ec7e10a2a1bd46858775007a13ba030c7e1096a094c29080610f1e183419a80f31c8a036c35b86b9152a0e842d28ed503a23e9c6378220812b00743f08657066a0abc08986df0dee1bd40e4834b054e047404a83ab05aa046c0f680b509c21e6c04e802d08ae087c1eb8252816b007415781130dea1b7c0e486f70696047405a858508760eac16a811b03da0a9c30687e1027203fc05f866f043e0c8c0964139855e044c37a86df03921bdc1a5811d016a00742c2843b054e0eac16a811b03da012430683f3043e0c8c09685bf0272089406a851b0a6e3a8c47841398b0a0b3c2dc412d843e02ec0f683350d3a1c94393801d066e007c22b837300160b7435d892f04be089463685bd0ae610c41ca88b50ade059c6c740b5887602ec153801d07560b5408d81ed0092025404c83350d3a18343f082530b4a260470f80b50d1624bc11284fd01f214fc07f801f063a115c194800b043d047619a82a7003a18fc040843b04a6047400c865d0b11047632e858c822700743f083350226072406d8a95023a1ccc39a83a708760b5422d411d803a1f8406d8a95066a0abc08981c90d3a1c94393860d066e047400c82d502361dd43b681ed0a2a02fc337867b0ea60a9c10f801f05a23abc1ef843b08ae0d2c190836d001624bc4ba8ee3130231b42de87bb04a610dc1cf83950b0a09bc06885290b75047619a81c90fc219042c6863d1f4e10ec12981270cba0a9a089c7e111fa091c0e881bb174e340c08982090d71044e11c899481e71b7c079410f8fc21eb41578457066a0cdc087839b075e2a5421d850d1e6e1a3c32f807703820f2c10f8de51aa2002c3a686f70dea20c4497897503923b8c636834b054e1eec45482290646012460f819b01961372087c4570fc20cd408781130a66047400c84af03a20f7c347876907f104763f0850d09e63cdc1e841138fc21eb415781130032143479b86890cbe01dc10f82d91bca002c1ed8d510e9a24bc19086f503921aec153869d130208942b9825282271f8432b81d107be3cf41ee868f037e0d2c19485150ec60444189821f054e394c129800b01ba0722087c4570fc2043c08e81d102260f7c347843b0ec6116a08ec01902ca143479b41138fc21eb415781d107be0f74347868d05b20c8419485150ed201dc10f82a70d76002c11288f50ae62fc41298e8502a6386c63781c8821f1f8408781d102ae2cca087c7e10032143479b80771bd2191416c8de507b61d341988cdc803f007c09040218a261f8418c831f079a0f3c07f80210d1d00fe3f0811c803f1e54157879b087602ec02d801d003e1e6c3f0803f0dca1bdc16d8e41079100fe1c185130f2a030c10f82af0fc207b41a58323007e03dc07f80810d1e1a240e0857b0ae60a9c112804901aa3cc207fc2d5058a1dc207bc3830a260e943f08e69063e0f3c6fd85650d1d00fe1c185130f3610ec3f0833504a61484311803f05aa3c5461b80f38392) (ReplayFast.packedGroup 6 0x9c11280211aca1434343803d116610ac2b5402d804e0894010801d0fc2328400f8d65066a1a3c3468387017e14342b9805b055e2a541298095087602ec016803d0d3a072436f8cb50b4e123476a8b11041100b63f0868f0a1a2a542898ca103da0f7c16a810e804f008400e87e10a5a00b401387ad055e00fc34780bf0a26143410f8a9507be0f7416c82d506420ccc03b801903da007c273845702221aec0ab81be807f00b400e87e1004e1eb402d852d004207540e881d703da007c22b80c5007e0ebc1d58a9507960f1c1e4850d0b361bdc37a868909e6092c04e821f060e02bc32f403f83aa14b43f0803f043e02fc19d865f02a2342c23a403f866a072434e81d703da07540e087e10f5a0abc296800b06e620c40228689007e0d2c5de82a70086094c28c811c807f00fc0f9404583ae07b40ea81c10fc2145428982a700ee2ef416c84270695009e016852d003a1f8419a85bf004e15f460485f90bf6146c16c802900c207040eb868503da0d1c02283db06420cc4194834b043e035406c86f50312080402f81b2808b07447b481c90d3a075c0f6852d074a0eac1e38457008a087c60980ab0422197c78083f518ae0c6a022c51b01aa0112030c01d004e302416c857d0a3616fc01687e1066a0f7c63183e3074a2a5410f833308ae04b40f681c901aa1a74022cf111f1900a63f087751aa21a1403040278b7e00b42968021003a1f8402d82af005204b436f802711fa2a5421d81d11e7a0f7c1ee82d906420ccc19480db03da087c06a804504a6188c62486bb02c2239c22b8431115a31bc6f3814505fd01160e886df0fc208740888c2b1a06309410486be80530abc02d802d004200743f08045054e01b4014808d01821dd41e486850561030621d85bf0fc20b2c16d82d9014a036c4fa80c103d9023621d85bf0fc21bdc05289f503da023416582d901b60306060821f018616e2060c51b06960a9c024833503921a7415780d50646027422b83a5197a0a1c47388ed0382214c5e383dd04ae0bbc089408d8dee0d2c15380a513ea07b4024852d03921f8419a808d01aa0c8c04e8457074a0f7c0e08683025e104441a409d86960c8c06a82a700920abc0058373106204d2046c21f0652318c183820f1c221a0c060406d866a072434e85bf04a6027404680dd0e661d844c0892f170201b41d783a50876115c32e800b0aee160432f821e80db1f8408d83db03da0ca403640dd8fc218b46f2843b0cba036e2bb858100ed02763f085130a1a1a1454a83df05b21d8c03b862d0b02197421d408d8392094c21e8519066a1a742df87e10eea1dac16d82d50e6626044978935170222c463b855d07fe03e435f83f5011a0d2421d813f0cba1602046ca95063d01160e482af00b600b4010801d0fc20cd428a86f517be049c24d877503da014416a804304a6011434180db152a1d6c1ee84e10f360274190808d08ad036e24d81ed0e662f7c28a869d055e1c9439385bf066e13441a484f7087604cc09f83ff02ce160463b86050526188c473883b16f22dbc45687bb03c602e46f383a3029d011624784f708bd010e37a87e10a2a1dd416a8bdf0936014409380290af605da016c021003a1f8406d802d1322016c02280430a2a1bd42bd877507a61a42021c18f007e0d2c014843b00362644157836d054e02944fa81ed009203741c0838b08ae087c0058043064620c44ba839f03361eea06ec52d031e00fc05289f503da07241a582a7005210ec00d8991055e16fc1b6833500ee15dc06e81131032087c1cc80d51cd232f411188e716923b8a089c51b00920cdc1908329043e035465e83eb050e239c47882e105be2d2441c873918da04ac0cb84dc81bb00fc05289f503da0abc1b681f501ba044c1908329043e03545db8cbc8227146c01f802902260e942dc411386960a9c05289f503da012429687e102a20f8406a832303820a1a06ec2d5079a0efc1fa83f31cd20e6201fca0906621bdc5ef803f00a60b5c03b4045803a2644089805a805b036c2968021003a1f8406e8153005a087432c83ad03a20444022868f174e340c61585130412173a016c15301ba036c010801d0fc200a409c802d14120cc416d815b97be014c16983c882730eac1df83c8805b054c06d801d0fc200b43b5876d0a1a0b541e680f791f60062016c01d0a5a036c06e815105ce0d2c01080290876006c0a9836d0fc23e9c01682d5058a046c3ba8c3701ee07b428a84ef08ae035419182af05ba0bf40058883008625d45b881a11e3900b606d8021003a00646e3801f027100a63f083af0f8200b47a0802908120fd40f2415381ba036c1b6852d0042007436f86f70dea0d2c05282a713ea07b400f804908ae04e454a815105ba0354191865b111620dc09acbbd0256065c021c34b05ba196c444893d12660cd40e4869d054e047428d851f0a3a010c2de87390876006c09a41518fc2087c19480bf1db60fcc07f83f48273115c0f6833503921a741a5836d0fc20d242868f370d1e0f041e783d30632166c6f484f30a66146c08e821f071e16e208ec0d5064616ea06ec0db004200743f0805b03120e141c78b8d070e115c10f851303a2075c1e0868903da0d3c2bd80d51ed20a9c0e481d9058d036e2968021003a1f8406e850d023a036c23a868f00b60f041e98b8d0a220d3c23e84f3099d)) (q (ReplayFast.packedGroup 6 0x134336829b0526219c48b892f12ea200c43e88db133a1014596808305f2070c02540658ef60b7c1708065005e333a037c05f015610ec1578037868217540c4801d170a131c12980570289005620f8053047200541d68cfc80571f840eb8eaf0621004616e8d4108ad003e0c4801103921a54112821f001e0a9c250803700be00ac7cb851b00cf131c00e402b8156072434a82af066e195c21d8067005601bc0fd80a70406028a053c37b0bbe2502037cb7d168d00ae0558657066e0abc21d80670a361464129858501aa07b40158dde80cf1a540618bd1026a214c69b88c1125e1774490872b019e2a2c5a381fb00cd00de34a8225008a00dc037843a808b1dec17582ed171d00de34a82250ef6030c4978a8b11820b7422b803711562e3c1a5801d03ea0e945448044806f02ac17082df0ef61a5411282af066e195c06b82f319be17743958066801f017c00881c9044a087c0c4843b001e0c8405380370a32146c129857b032a031409f8449089a03d400c83ab049100de05582af0e5600da097c3a508ad00de05582af044a1a5442988e7006e2484470892f10ce118c10f812f0a6e16fc03f805b83da0c8c02d412f8d2a0cdc06b80d5019e0bdc14986b3100221f4448802f00960c9c48f8227059a0942053c2dd0271003e008800f0449019616f877b00ca1e1c2ef80d7014e04ea02dcbdf0695003e21d81c9043e062407c805b001d028e1dc8568801f02ac157872b01560abc10f800f009b0dec2ef80d70b45003e05587e10af6153c28a8463055e0cdc051851b0a3e14742c2849b0d2207b40e0872901aa0a4c14d880111760d640d38831125e04bc007804c814702ac2318695055e0cdc4708853106224bc4ba888309be01ac394829310020be46b980a303da03543fc812f04020132053c37b0bbe029c29b405b8156087c16e84570f3e016a09dcbfb08e504d61bd85df01ae0faa053c8f1111a029a07cc0ab04a6146421d81c90d2a0abc19b8bc101c623d4497897500d201ac15c80f9092625a439587870ad103e628c8695066e0b7c170841d004a15740668407097208045c58bca81c7248c5c08965034e2384395878701c5019e033829111be0d142828403086e11aa022c7e105b60cc408d80610e9208d40fb859a8023017c09a8011165225740e64011844a087c0c48135003a051c25080ab054e1c24129851908760abc19b8f6f0696080402280c90a72239c47688f10e561ca45b788ad166e22342638c7d168e37e42e586230ef21a6c2d885af0602367c00840459ede029428c87e103ae0ccc757813b01f2041400c80450a6a239c5b78033098d01162df8044828f02ac00e8253087608940c482af098e05142e58056828b1d14263861113d104fe2c2856c826b04d411281ed003a02ac5c282a7043e06241578f6f0f3e0d2c22b832312de0b741b98777191904e60368456826b1f840c4821f044a07b412980d50a3204cc1a5812d064622ac3a286d1054d04ce3f082db0662046c00a412d8156016a051c333014504ae0a6814b0049047631181e6823707441d683e082270b6c198895d1215043e20286610cca12440328378805b2a5401640f785860fd443b40f38666113c6e340f187ca0092071c2e1005e38bc35940dd8afe36e4196844e81b3189c26d85ae818b16142b540c392462e044708e2f168d03062c6801880ab01543a140bb85ba06ac23888750c160a6a05ac661015f183c3098ad281571e4400e409f844631fc1f3409d803621bc0e4409983ae162c0f4409580fe26344c1408d847e03c2038c77b06b616c2036c79f0039018613182650e06014a02fc7970039011e3d98c550cc101162e580e280870d6446e403d8b9a051c0ba8534805b39d407b40299c36094a013c6231e75008603a80710b41007e36f8658803b007419a8021004e089400f85f51cba016c15782d9005a046c01e804304a600a404a80bb0875010e4b885f70be6197c2b9856d1ec606546c780c509b100a601e801d004e089400f8e5d05b217d402d853f00420cd41298521012a10ec31180f300520a7435c403d803a009c112801f1cba17d402d8971054e14fc01087e1066a0d24286812d087637940e484f71ec6027a016c027044a007400f85f500b625c415385f70be6197c10f8335055e1c9472e82d9051614fc3f0833707360ebc1d28a950876115c0968d510176002c1b982dd03921bdc49780470d3a097c1a586c711521ce442a86290a52137200fc027044a008400e87e1194207b400f802d007a0eac54a83c10796143440d859b00b61ccc2798653021d00f600e802d03a207543f08027044a00846b282a7066a00f43c78f09069e10ec25a8f690872072401fc573013d00f600e802d03a21f8401382250042359402d80c5007a15cc2b5868911661434215403d807a0cd400e805b005a074406281c90d3a009c11280210fc2328400f845704a600fc00c809505aa10ec1ed80b50652087a01fc253007a0cd400e805b005a074406281c90d3a009c11280210fc2328400f845701320d2421d80b5043e0ca476f833b1c220fd410786cf063900f619a801d00b600b40e882af018a072434e81d5004e089401087e11942007c22b8d65054e0f4c01e86890b3615cc3998253130224bc005821f1cf60e2c136403d866a007402d802d03a203140e4869d0fc2) (q (ReplayFast.packedGroup 6 0x25c1c9409b8dbe3da47ba4079800600a40338015016202cc04d822503da028c10f86bb08ae01e4067409b8dbe2fcc54a809a81671f8436f8bf30ced02c63f086df17e619dc2b987e10dbe074431e868d0ada397435c81b91e9500a60368028813718f40e887e10afe041c407868d037e144c0c180c28053115c051821f001623d40e4843b0232019c00a809b054e00a40e887e10c7a04dc09d857f101e041c0e6868d0a260b6c0c580c2813707443f084570146087c1b982dd012e000c4b88135044a094c2e588ef03da01fc24d80b3004206ec0de833301620f740c6809a826b07443f08515026904de2b98194826b18f42bd86908233115c001801500ce087c09b82a70146002c47a81c908760464112802704a604ec0e686f7026904ee11280a30d7607b208cc003002a019c10f8137054e028c00588f5039210ec01480150fc2000c03381370232007472e85730fc21d246f2850d0cde006413d82050ad504662b988b50a8e22cc2978425085612b408c801c826f1bd409ac055003904663a4871d0502278a06dc6df03be06c41d440b38a2a02ca055c7e10dee0b6c08d8054806b1f8437a851500aa1ae40e8858d075a3d2c06d868e802b00541128067068200d4036851b0876184c05185c5043e1b0422b81b506e6211477a8963014e1c2c0554015800600d400a80cf803a031e0ef89530b4d00565c18014806b033c063822500da0d0405185d5043e000c37b803508ad004e5c085cb1892004a063c003043e031c067c0070271031e21d806d05b61bdc0e483410146115c005891712ea031c1298ed718d60cd4399876f09fa283426340c788ae02ee00e80878dee2fc40a480d480d31bdc5fa8bf1187e038406386b702b21094243400380061e5c096404d874a075c04c83331711012e03b829f0031010602683a5019e114c77b4037844601a2001c01d009610ec043821f0006131c0c480a3066e00dc09b400383120724384825301461cac39480030f3e14843118695043e028c19b845701760b746d585d11c321cfc1ca400381460624394872b0d2a021c32b821f001e14b4090845705ba002c4978975135201ac09a834b04022564020800311061edc08c88530aa21b3209ac1890146087c00780870242115c005892f12ea01ac34a89a911821ca439586570a5a0b6c5ef82a710de10f439986cd0b3613f408c8d1500050466051821f08ae0dcc16e8337023206a40b7888316e2214c45e84610a4614940f0839f0049012e00e843b001e021c10f818901460cdc2638135009604de1a580df0402002c001804110ce25d42e887b70f6a138c041862905520be209ac0a30312131c394872b0e12087c0e48695026a1e7c05dc21f01460cdc22b81b505ba000c4b4896303f621545b88527017504d60c481c901461ca439583370ba2020c06f8695001624bc4ba84df00d60e5412e82f8810f017c043410d8f3e0cd207cc72b0e523514149408788760d040c4808701e304e47528006810f072403680a30e3e021a071c71f06690356051800b12ea1edc1cd8ef6819f3e3c7208f48810b02140e183b50ccd025648c897706060ad404a40ab915a1ab4221402181560082062c0ab0b71030e05585a0814f02ac25b40a381560aba04dc0ab073102563db83b517c60be2043c0ab0d2a087c157833708ae002c497897509be01ac5cd808705f221e41b982dd0e56020c6a285db12c6168c26a8b7102d639fa041c72b067101be2e2819e809b15cc720804c80d3003c5ef82db06620c540328061192e026a032c5730ad6020433e82d080ab1f843a4876b0eda1434008404f893601fc04a8e5d152a0b64275404d810215aa025c5730dd63dfc3a285c9046e08cc7488081021a15b2023c5c5008d01165b78b790a42188c5af8bdd00d20ad402a40378dd600343a28e4c805f1f84374802f0a2a2962017c6e90b0e01fc79080511ed2099c686801185aa0062007c05f015600441578225001e0d042ea821f03120cdc21d803703921a5401782a7094201147cb804b0e561ca428f851d0146091402681ed064e35044488457036a04dc4b4404d81561a5424a82af0baa035465d88e711da2e045bc8b49166e245c0358b47128607ec012402f806e0724007843b00220d04112821f0312012c017855700dd00be0c481c90d2a10ec10f81ed06460d2c0178082809702ac34a82af0682175419b84f104a6146422e8bc11dea1edc15a82550aa900de1128189001e00dc25080a6806f02ac007843b055e00dc112401180be003c112804b054e087c0c480c3039203e405582af06821cac34a843b0e52175419b80a3002201345e8804f052207b41dc8d4103f6000c22b4011802201940f640c3801e089402584a10312029e055843b06820a9c157821f066e14c41298015014710ec1a0834b001211e40d784568097003c025822480df350400484568097017c10f806f0095013e05582af0682175406a817b0b460dcc069402f81560cc416d8703055e175410f81890ef60b7416f82e108ae028c3ac85351ad607b4017804f051638c2051c8e7033e0482025c0ab066e0abc0c4834108c6072421d804b06961a5407c855703da0194041c17b00cd019605583310d2a0abc2ea877b05ba0b7c17080e308ae245c4978975074a10144a1806b01e2204a025c6950baa1cac100872900ca) (ReplayFast.packedGroup 6 0xca44fc87450fc2074c05f808d1e2a37941e2828300ee023c253871c800f001c0b140598252000a02ac0030dd20ca46eb85c9142200e422580538216154a027c00300761ba41948dd717060cac76f8a1104360a640d64005945a001400180ed18760f12026c9130005011e00180bf0652244c37a804700a20134039838d0daa2a4420b8a95088e122a026c32f0005004600187e1065202fc4fc865f084a17cc739854d099e023c24f86bd152a0c141ee83db03a20042025cd590e91011e00183290dea02da021c0dd000501060018913065202fc0158a21085220643648111018a01543a486b50b3609a40084037894a14ca005c007001500d60018913065227e432f8075084a39cc3648bf1018a129c13486d3152a0fca018c123000500be0018587014100a62c38088803707e431580430061003616d8003017e1f84194811b001a00663a48770802b2a5427f40138fc2000c2b98f77032a004c54a83ab0c7214bc77884390be6082c7704013800602fc19485731eee0fcc5488075087203fc040400f8112000a005c5c500f9002600180f70779001e17380038012001c00181330696002c144821e8017000c003800902661f84190809b03ae003c757802f0b1602640528143028203ac7b4804a8013017c078800780be000c1908007043e004c0f6832306960b6c3f08029000e087c009800904a6072421d80a3031200541538019066a027432e892f0242002c22b401984a6087c05180190016037a00cc8f51c36131a00ac21f00b6000a009c00904a6000c1908007002a006c052801903920a9c21d801d044a087c00988f5004e131a009c3370146002c00980d280331f840eb8eaf0b1602640a08143003203ac2868ecf07a1006e0018321000e006c00e86f50b2a01fc4b881d700aa00d40828021027a342c652401b800e00543f0800904a610ec10f80a300060c8400781890b16013422b800b125e006c15380a502fa02740a0805480371f8402740158fc20b6c54481d7152a354428686f7001e162c7cd40078012000c10f843b0682094c278800703da0c8c1a580150dee0b6c0e480a30036002c09c401b84a60d0421d80a3122e25d476b8335006e131a00ac21f00060c8c1a581c9066e028c0c48695002a10f471085d90e82006c4b2800b01f2115c17c812103860e4200dc8f5125e25d42af8bf71dce1eda00ac189066e028c020869505ba002c1b98ced12ea1edc60083a306ea25a444388550a4a0dbc0fd830101a2020a003c047001213c41298341039210ec10f800300a60a9c00a800701be0cd400d867e802b072400e843d022a0d040518015044a14642ea822f0f3e0d7c5e082f501ae115c1cf839d06f23272029c047001213c41a081c90876087c051800300a6001c22b8971044a17543cf8335003603a41748c4080a7118c08a84f1068210ec0518b0f03ba089411185d518fe0cd43cf845706e602c43a080a6808f045400484f104a60d040e4843b043e0cdc05181890d2a011c153843d092a38843a08053087a0d0421d80a300060c9c122800708ae04841c881990121014e4478891057203e44b4896311ee2de40d1855e808f13c412984630312003c1a0843b043e0cdc05180030206001c020c4570d2a04842e2852100de1ca439589631a8a03e43d4809505d2215201bc0af008d00564b880690dee0b6c35b8bf10d7203942128c3f01c2084c2438b87050619c43a4840b018d0026004821f00060c8401581ed06460d2c00a80ab003900560e4818900060c84015821f03da0c8c1a580a3003a000c190800f0082115c005892f002900a637b80ab02b500563f082db02361d240328431006e2fda004c06d08760d040148009002a184c05185c5043e000c0f683230696115c0da837312d2029c475801b0966021c112401580060c8410f81ed06460d2c16d80cf0dee0d04051812108ae02ec11285d500b207d4030826b046a014c15180b30ae2044407a801909520052004c029039210ec10f800300d604541a080a31a82115c0048845001609141ce839f12ea0c9c18182b9111d01ae21d8d4101b6115c03c800880530d040e4843b043e028c0018321001e062434a810103da0c8c1a5806b0c2602f401482a7092a1ca40658e69013e0432065c613014617140f6821f066e115c0da884505ba0dcc3658969073a0e7c0e28125110e0ae41488203060100a638180b30aea072c5ad856b0a1600a205ecef701aa04ba035c21f000607b4191834b0a5a0d0419b80a30a9e041c15380d30d2a125416e800b06e624bc4ba806b17360be4156887301f225a44b1888710aa2dc429580cd045a13744ed80cb017a0c041018276820f02cc2ba856b1c820a8a080c3211bc2303c27a81010b5606f46e241019bc20a8c06dc1091a8205a422b40cf84621f42063c7490edd02ce224844d152a3bda058c00b12ea245c3658d73021d01e616d86f702120a8c2b8807919fe2a5203cc55702120a8c2b886f71dee114c6024029822216aa001c05f000500562248d4a800702cc03c8003002a00a43f080b1075a074409986df0db208fc10485a68167000c00a802900f21f8405881d1026602cc06383ad012e1b7c6858f7107060b6403b815502020bfa059c015000600a403380db018902c636f8f69182238fc6bf801908aa3a143b5409b8fc2075c1998eaf0136)))) (q (q (ReplayFast.packedGroup 5 0x94c2908623001e07240c480ab00a2094c3f0869500fe02bc01782a702fa369465b400f816e10ec00481c905b601943f080af001e046c01482a7003200fc19a4013802600260c480610f3e0022027c8f7001500260518337031202dc1a085c50876184c0e4869508ae0024112851b009e0a9c038811500ba094c22e805717820fc405c8b9b022d01c619b80a3044a146c22b83410c2617140c4869503da01d40058c4110aa0d5c1a9405d8b0603ca027c0a3066e062459a803b91d6002a004c0b70076028c1a5845708760d0430985c50392062434a804f03da002404f825306da14845bb896912c621545bc88ad00e20172027c0a3066e062422b86130b8a1a5403a87b318821cac394897712ea25ec1b68377124a24c446b891b01420a6c48f88a90d8e07d40d580d916da33ac0274075866e028c22b86130b8a062439f87410e561ca402780750f6e25d44bd8965123605cc5bb4075866e028c1ca80e7038a3272027c0a3066e06243958729009e25d44bd89651236262c0428086809f028c19b87290e562e6c3db849106ea0e544b681c5109500ee0c480b700c2072422b803b012612c4027406181c6028a027c0a3066e10ec1a086130b8a062434a82530a42002c5e088f710aa34e405c8c4705c610fc1a2836f11b20e8c281805d0fda02d201dc09300ea019416d804f1c8200ec3a384a30e3a270403040b78146062426380e2816701fc00f408781060be2018c0990062021c4ae823f0435000e739800281630fcc00140af817e000a055c1d30005029e7408002814b384400140a19dbe000a04fcecd00050276548800281370f0c001408f811e000a04cc3bd0005024e0498002812b0c2c0014091878a000a045cee10005022673d8002810f21dc0014081974e000a03fc329000501f6076800280f30c1c00140778716000a032c33d000500ae19f8002800b0014001401f800600ac0098077005a025c3a684590c72007c6388c5700c901de3758275022500a60148002805f000c05f8587005e39742f9838b15223b847088a950416151478b808e805f000c3f08d65005e008c4ef850f1cf63bac70840738006074c010841480df1624060406b8006010c02880130af604d411d848900d600842668e7b0186022c187406b800615ec09a823b0086014424487e108da14bc0408a9504922a4420986c880d3000c54a85630aa6092461f4061888a0182029c1791a25013e001857901262ec42668c848077000c7a485528073000c3748329007607f4027808d00a239ec01c8a110986014a02cc0031c0639ec36f805900ee03bc708406580060ca418d8ba70ae20eb4120405b8006) (q (ReplayFast.packedGroup 4 0x10f447b8b9912ee088c3dd839b016100460e4800100ce002400180470019003e05186230b96146c399873f0e82049c1538027087a23d447c861511ae24cc2008de71b5e04aa006c43b001e0032001c01d0002019c0048041066e028c21d8001009a019c00482250b96146c1a0800b11d632f429a80c907fe029c35b800308ae01fc05286c90112129c13486d30029003e0518337068208942e586f50d6e0ffc01d881c801300044b88067087607240048011001b028c19b82530c4614841538341009e311a004c067006a000603680a3001202dc0e481890876115c00782250b9600341a5801304a6188c64382a7003a0064051843b04a6188c0e48189044a146c2e5869503da10340108ca90882008c00d8851023a24cc454800080470e74502891e8043028c19b81c904a610ec31181890b96103428d86950e7e1d0400d8493023a25f448180fd081e02b46f3401b8146188c2e582e505c600040128033029601ec47a40198a2a1f84703802100961f8403f81d71d5e01cc2408283138211140118069012a01e404d81308027003405b800f08ae00240518337039206241a582250a36172c32b869500fe01ac02182a7094207b40098cdf103a0b944768729118a006a006c00d0011004e1128bd1054d003600680a2801f002405b843b0026) (ReplayFast.packedGroup 3 0x12a427d400b800201fc00f8081013a005c72a81bb006d00260518337000a0d2c1a084570876000c0f6818900021b0403f800904a6023427880910072023c15383e5009204b438484c70b8a1484022800b0e52018c48a886511ee1cac3328cf10526047c07d887d03fe2cb2004c00100fe00b404b874d08b231c4048817f011e002406282690956106438e80a9011500260bc80530952150429940059d4a0002001c0ab068200ac03e8001013e026475280911ab201dc71a800500623aac058831b0876094c21884ca8003017c00e879f00ce10ec00182530c46000400482250a36115c0e4800d0fc2003c00882a7004e))) (q (ReplayFast.packedGroup 2 0x1fc11280b70b96146c36080b3005a1e7c1a084d108ae2cd430988e711da2e04475803d086a2de445688c5122e020c1ca88cb128a1ee42d78665109216d424e81c707da0c92001c00100b2017c03680050012000c000807f003e0234048808f0016016c062400b815e000429f800b07562a54037874d08aa) (q (ReplayFast.packedGroup 1 0x15425080070876062438f8225016e172c360800504a631dc02288e6800b028c19b8003000204b402a84a1054e3dbc1a5800708760624394872b0e3e) (ReplayFast.packedGroup 0 0xe8001057e028c0018001025a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458643 : (runProg 6 (evenMask 217) (s2458643,get4 s2458643 0) p2458643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h52 h54 h58 h59 h64 h91 h96 h120 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458643 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3352,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z860,Z3980,Z860,Z860⟩,Z1695,Z2376⟩,⟨⟨(R u7 Z293 7),Z3550,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1043,Z4058,Z1043,Z1043⟩,Z1841,Z2473⟩,⟨⟨(R Z500 u27 27),Z3735,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R Z1294 u58 58),(R Z4159 u60 60),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2022,(R u120 Z2691 120)⟩,⟨⟨(R u70 Z667 70),Z3896,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1509 96),Z2257,Z3098⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z4000,Z897,Z897⟩,Z1731,Z2393⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3596,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z4103,Z1110,Z1110⟩,Z1880,(R u57 Z2503 57)⟩,⟨⟨Z535,Z3775,Z535,Z535⟩,Z1375,(R u57 Z2076 57),(R u54 Z2759 54)⟩,⟨⟨(R u7 Z701 7),Z3920,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1555 u27 27) u32 32),Z2274,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3446,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z942 91),Z4020,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1763,Z2418⟩,⟨⟨(R u65 Z396 65),Z3653,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1152 71),Z4121,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u54 (R u6 Z1925 6) 54),Z2594⟩,⟨⟨Z578,Z3816,Z578,Z578⟩,(R u96 Z1414 96),Z2156,Z2824⟩,⟨⟨Z739,Z3938,Z739,Z739⟩,(R u96 Z1616 96),Z2330,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3503,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z988,Z4039,Z988,Z988⟩,Z1798,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z451,Z3697,Z451,Z451⟩,⟨(R u57 Z1226 57),Z4139,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1977 7),Z2675⟩,⟨⟨(R Z627 u69 69),Z3868,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1450 u61 61),(R Z2196 u59 59),(R u120 Z2892 120)⟩,⟨⟨(R u1 Z804 1),Z3961,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1638 96),Z2351,(R u120 (R u96 Z3310 96) 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3375,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z875,Z3984,Z875,Z875⟩,Z1704,Z2380⟩,⟨⟨(R u71 Z301 71),Z3568,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1056 u69 69),Z4078,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1847,Z2482⟩,⟨⟨(R u91 Z510 91),Z3742,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4166 u60 60),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u120 Z2040 120),Z2700⟩,⟨⟨(R u70 Z674 70),Z3904,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1513,Z2261,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3424,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z4004,Z905,Z905⟩,Z1742,Z2398⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3611,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),Z4107,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1889,Z2541⟩,⟨⟨(R Z550 u44 44),Z3782,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u96 (R u91 Z1402 91) 96),(R u57 Z2083 57),(R u54 Z2770 54)⟩,⟨⟨Z709,Z3924,Z709,Z709⟩,(R u96 Z1563 96),Z2283,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z161,Z3470,Z161,Z161⟩,⟨Z959,Z4024,Z959,Z959⟩,Z1774,Z2425⟩,⟨⟨Z421,Z3660,Z421,Z421⟩,⟨Z1158,Z4125,Z1158,Z1158⟩,(R u70 Z1944 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z592,Z3824,Z592,Z592⟩,(R u96 Z1418 96),(R (R Z2166 u105 105) u122 122),(R u120 Z2836 120)⟩,⟨⟨(R Z763 u32 32),Z3944,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1620 96),Z2334,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3510,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1002,Z4043,Z1002,Z1002⟩,Z1812,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨Z1270,(R Z4144 u60 60),Z1270,Z1270⟩,(R u71 Z1991 71),(R u120 Z2679 120)⟩,⟨⟨(R u6 Z635 6),Z3876,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1454 u61 61),Z2214,(R u120 Z2904 120)⟩,⟨⟨(R u1 Z811 1),Z3966,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1649 1),Z2358,Z3320⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3382,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z3992,Z882,Z882⟩,Z1716,Z2384⟩,⟨⟨(R u71 Z309 71),Z3582,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4082,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1851,Z2486⟩,⟨⟨(R u91 Z519 91),Z3756,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1354 91),(R u120 Z2049 120),(R u54 Z2706 54)⟩,⟨⟨Z682,Z3908,Z682,Z682⟩,(R u96 Z1522 96),Z2265,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3433,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z926 91),(R Z4010 u60 60),(R u91 Z926 91),(R u91 Z926 91)⟩,Z1746,Z2409⟩,⟨⟨(R u1 Z373 1),Z3629,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z4112,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1905,(R u54 Z2560 54)⟩,⟨⟨Z556,Z3787,Z556,Z556⟩,(R u96 (R u91 Z1406 91) 96),Z2124,(R (R u54 Z2779 54) u56 56)⟩,⟨⟨(R u71 Z721 71),Z3928,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1569 96),(R Z2299 u61 61),Z3231⟩⟩,⟨⟨⟨Z188,Z3479,Z188,Z188⟩,⟨(R Z974 u52 52),(R Z4029 u60 60),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1780,Z2432⟩,⟨⟨Z433,Z3666,Z433,Z433⟩,⟨(R u96 Z1194 96),Z4130,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1958,(R Z2620 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3835,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1428,Z2181,(R u120 Z2840 120)⟩,⟨⟨(R u96 Z775 96),Z3948,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1626 96),Z2339,Z3302⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3517,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z4049,Z1019,Z1019⟩,(R (R Z1823 u44 44) u52 52),Z2464⟩,⟨⟨Z468,Z3715,Z468,Z468⟩,⟨Z1275,Z4148,Z1275,Z1275⟩,(R u71 Z1999 71),Z2683⟩,⟨⟨(R u6 Z644 6),Z3880,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1487,(R (R Z2222 u105 105) u123 123),(R u120 (R Z2909 u118 118) 120)⟩,⟨⟨(R u65 Z830 65),Z3970,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1656 1),Z2362,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z892,Z3996,Z892,Z892⟩,Z1724,Z2388⟩,⟨⟨(R u71 Z313 71),Z3591,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),(R Z4087 u60 60),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1869,(R u57 Z2496 57)⟩,⟨⟨Z529,Z3760,Z529,Z529⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u57 Z2067 57),Z2713⟩,⟨⟨(R u7 Z694 7),Z3916,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1532,Z2269,(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3439,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z933 91),Z4014,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1751,Z2413⟩,⟨⟨(R u1 Z382 1),Z3642,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1142 71),Z4116,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1918 6),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z569,Z3803,Z569,Z569⟩,(R u91 Z1410 91),(R (R Z2141 u44 44) u58 58),Z2819⟩,⟨⟨(R u71 Z729 71),(R Z3934 u60 60),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1573 91),(R u125 Z2305 125),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3495,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z4034,Z978,Z978⟩,Z1789,Z2437⟩,⟨⟨Z442,Z3689,Z442,Z442⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4134,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R u7 Z1968 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z612,Z3841,Z612,Z612⟩,Z1436,(R Z2192 u44 44),Z2850⟩,⟨⟨Z787,Z3957,Z787,Z787⟩,(R u96 Z1634 96),Z2343,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3524,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z4054,Z1032,Z1032⟩,Z1828,Z2469⟩,⟨⟨Z474,Z3721,Z474,Z474⟩,⟨Z1290,Z4153,Z1290,Z1290⟩,(R u71 Z2004 71),Z2687⟩,⟨⟨(R u6 Z651 6),Z3884,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1499,Z2253,(R u57 Z2927 57)⟩,⟨⟨Z849,Z3976,Z849,Z849⟩,(R u65 Z1673 65),Z2369,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3353,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,Z3981,Z863,Z863⟩,Z1696,Z2377⟩,⟨⟨(R u7 Z295 7),Z3563,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),(R Z4060 u60 60),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1842,Z2474⟩,⟨⟨(R u91 Z503 91),Z3737,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1295 u58 58),Z4160,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z2034 u56 56),(R u120 Z2692 120)⟩,⟨⟨(R u70 Z668 70),Z3899,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1510 96),Z2258,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3415,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z4001,Z898,Z898⟩,Z1733,Z2394⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3602,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),Z4104,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1881,(R u57 Z2505 57)⟩,⟨⟨Z538,Z3776,Z538,Z538⟩,Z1389,(R u57 Z2078 57),(R u54 Z2760 54)⟩,⟨⟨(R u7 Z703 7),Z3921,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1559 u27 27) u32 32),Z2275,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3458,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,Z4021,Z947,Z947⟩,Z1768,Z2419⟩,⟨⟨(R u65 Z399 65),Z3654,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1153 71),Z4122,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1935 70),Z2606⟩,⟨⟨Z579,Z3817,Z579,Z579⟩,Z1415,Z2158,(R Z2829 u56 56)⟩,⟨⟨Z746,Z3939,Z746,Z746⟩,(R u96 Z1617 96),Z2331,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3505,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,Z4040,Z998,Z998⟩,Z1799,(R Z2457 u44 44)⟩,⟨⟨Z453,Z3701,Z453,Z453⟩,⟨(R u57 Z1234 57),Z4140,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1978 7),Z2676⟩,⟨⟨(R Z628 u69 69),Z3873,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1451 u61 61),Z2201,(R u120 Z2895 120)⟩,⟨⟨(R u1 Z806 1),Z3962,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1639 96),Z2354,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3987,Z876,Z876⟩,Z1705,Z2381⟩,⟨⟨(R u71 Z302 71),Z3569,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z4079,Z1057,Z1057⟩,Z1848,Z2483⟩,⟨⟨(R u91 Z512 91),Z3743,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4167,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u120 Z2043 120),(R u54 Z2701 54)⟩,⟨⟨(R u70 Z676 70),Z3905,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1518 96),Z2262,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3425,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z4005,Z911,Z911⟩,Z1743,Z2399⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3613,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z4108,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1890,(R u54 Z2547 54)⟩,⟨⟨(R Z551 u44 44),Z3783,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u91 Z1403 91),Z2086,(R u54 Z2771 54)⟩,⟨⟨(R u71 Z714 71),Z3925,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 (R u91 Z1565 91) 96),Z2289,(R u125 Z3194 125)⟩⟩,⟨⟨⟨Z163,Z3472,Z163,Z163⟩,⟨Z965,Z4025,Z965,Z965⟩,Z1775,Z2427⟩,⟨⟨Z424,Z3661,Z424,Z424⟩,⟨Z1163,Z4126,Z1163,Z1163⟩,(R u70 Z1946 70),(R Z2617 u52 52)⟩,⟨⟨Z596,Z3825,Z596,Z596⟩,(R u96 Z1419 96),(R (R Z2167 u105 105) u122 122),(R u120 Z2837 120)⟩,⟨⟨(R u96 Z768 96),Z3945,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1621 96),Z2335,(R u120 (R u96 Z3299 96) 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3512,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1003,(R Z4045 u60 60),Z1003,Z1003⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z460,Z3710,Z460,Z460⟩,⟨Z1271,Z4145,Z1271,Z1271⟩,(R u71 Z1993 71),(R u120 Z2680 120)⟩,⟨⟨(R u6 Z638 6),Z3877,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1475 u89 89),(R (R Z2217 u105 105) u123 123),(R u120 (R Z2906 u118 118) 120)⟩,⟨⟨Z814,Z3967,Z814,Z814⟩,(R u1 Z1650 1),Z2359,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z3993,Z884,Z884⟩,Z1720,Z2385⟩,⟨⟨(R u71 Z310 71),Z3583,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4083,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1852,Z2487⟩,⟨⟨Z522,Z3757,Z522,Z522⟩,(R u91 Z1356 91),(R u120 Z2051 120),(R u54 Z2707 54)⟩,⟨⟨Z686,Z3911,Z686,Z686⟩,(R u96 Z1523 96),Z2266,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3434,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z928,Z4011,Z928,Z928⟩,Z1747,Z2410⟩,⟨⟨(R u1 Z376 1),Z3632,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z4113,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1909 6),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z557,Z3789,Z557,Z557⟩,(R u96 (R u91 Z1407 91) 96),Z2126,Z2806⟩,⟨⟨(R u71 Z723 71),Z3929,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1570 96),(R Z2300 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z189,Z3481,Z189,Z189⟩,⟨(R Z975 u52 52),Z4030,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1783,Z2433⟩,⟨⟨Z434,Z3670,Z434,Z434⟩,⟨(R u120 Z1196 120),Z4131,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u7 Z1962 7),Z2627⟩,⟨⟨Z607,Z3837,Z607,Z607⟩,Z1430,Z2183,(R u120 Z2841 120)⟩,⟨⟨(R u96 Z777 96),Z3951,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1627 96),Z2340,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3519,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z4051,Z1022,Z1022⟩,(R (R Z1824 u44 44) u52 52),Z2465⟩,⟨⟨Z469,Z3716,Z469,Z469⟩,⟨Z1277,(R Z4150 u60 60),Z1277,Z1277⟩,(R u71 Z2000 71),(R u120 Z2684 120)⟩,⟨⟨(R u6 Z647 6),Z3881,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1488,Z2250,(R u120 Z2910 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3973 u60 60),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1659 1),Z2366,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3390,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z3997,Z894,Z894⟩,Z1725,Z2389⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3593,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z4088,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1874 u5 5),(R u57 Z2497 57)⟩,⟨⟨Z530,Z3762,Z530,Z530⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u57 Z2070 57),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z695 7),Z3917,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1534,Z2270,(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3441,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z935 91),Z4015,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1752,Z2414⟩,⟨⟨(R u1 Z383 1),Z3644,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1144 71),Z4117,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1920 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z574,Z3805,Z574,Z574⟩,(R u91 Z1411 91),(R Z2142 u58 58),Z2820⟩,⟨⟨(R u71 Z730 71),Z3935,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u91 Z1579 91),(R u125 Z2318 125),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3498,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z4036,Z981,Z981⟩,Z1794,Z2439⟩,⟨⟨Z443,Z3690,Z443,Z443⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4135,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R u7 Z1971 7),(R Z2645 u123 123)⟩,⟨⟨Z613,Z3854,Z613,Z613⟩,Z1440,(R (R Z2193 u44 44) u59 59),Z2858⟩,⟨⟨Z792,Z3958,Z792,Z792⟩,(R u96 Z1635 96),Z2345,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3545,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1034,Z4055,Z1034,Z1034⟩,Z1830,Z2470⟩,⟨⟨Z478,Z3722,Z478,Z478⟩,⟨(R Z1291 u58 58),(R Z4155 u60 60),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2005,Z2688⟩,⟨⟨Z656,Z3885,Z656,Z656⟩,Z1500,Z2254,(R u57 Z2928 57)⟩,⟨⟨Z854,Z3977,Z854,Z854⟩,(R u65 Z1679 65),Z2371,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3372,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z868,Z3982,Z868,Z868⟩,Z1698,Z2378⟩,⟨⟨(R u7 Z296 7),Z3564,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1053 u69 69),Z4061,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1844,Z2476⟩,⟨⟨(R u91 Z506 91),Z3739,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1312,Z4161,Z1312,Z1312⟩,(R Z2035 u56 56),Z2693⟩,⟨⟨(R u70 Z670 70),Z3900,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1511 96),Z2259,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3417,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z899,Z4002,Z899,Z899⟩,Z1736,Z2395⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3606,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4105,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1883,(R u57 Z2506 57)⟩,⟨⟨Z539,Z3778,Z539,Z539⟩,(R (R (R Z1398 u27 27) u32 32) u60 60),(R u57 Z2080 57),(R u54 Z2761 54)⟩,⟨⟨(R u7 Z704 7),Z3922,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 (R u91 Z1561 91) 96),Z2276,Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3467,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z4022,Z951,Z951⟩,Z1769,Z2420⟩,⟨⟨(R u65 Z405 65),Z3656,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1155 71),Z4123,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1938 70),Z2607⟩,⟨⟨Z580,Z3818,Z580,Z580⟩,Z1416,Z2161,(R u120 Z2833 120)⟩,⟨⟨Z752,Z3942,Z752,Z752⟩,(R u96 Z1618 96),Z2332,Z3296⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3508,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z999,Z4041,Z999,Z999⟩,Z1800,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z454,Z3703,Z454,Z454⟩,⟨(R u57 Z1235 57),Z4141,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1979,Z2677⟩,⟨⟨(R Z630 u69 69),Z3874,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1452 u61 61),Z2203,(R u120 Z2902 120)⟩,⟨⟨(R u1 Z808 1),Z3963,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1640,Z2356,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3378,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z3988,Z878,Z878⟩,Z1707,Z2382⟩,⟨⟨(R u71 Z303 71),Z3570,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z4080,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1849,Z2484⟩,⟨⟨Z513,Z3746,Z513,Z513⟩,(R (R Z1320 u89 89) u122 122),(R u120 Z2045 120),(R u54 Z2703 54)⟩,⟨⟨(R u70 Z677 70),Z3906,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1519 96),Z2263,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3427,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z919 u27 27),Z4006,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1744,Z2401⟩,⟨⟨Z368,Z3620,Z368,Z368⟩,⟨(R u7 Z1124 7),(R Z4110 u60 60),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1900 u69 69),(R u54 Z2548 54)⟩,⟨⟨(R Z552 u44 44),Z3784,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1404 91),Z2117,(R (R u54 Z2776 54) u56 56)⟩,⟨⟨(R u71 Z717 71),Z3926,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 (R u91 Z1566 91) 96),Z2294,(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨Z164,Z3473,Z164,Z164⟩,⟨Z972,Z4026,Z972,Z972⟩,Z1777,Z2429⟩,⟨⟨Z425,Z3663,Z425,Z425⟩,⟨(R (R Z1187 u32 32) u56 56),Z4127,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u70 Z1949 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z599,Z3830,Z599,Z599⟩,(R u96 Z1420 96),(R (R Z2168 u105 105) u122 122),(R u120 Z2838 120)⟩,⟨⟨(R u96 Z771 96),Z3946,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1624 96),Z2336,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3514,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,Z4046,Z1004,Z1004⟩,(R Z1821 u44 44),Z2462⟩,⟨⟨Z463,Z3712,Z463,Z463⟩,⟨Z1272,Z4146,Z1272,Z1272⟩,(R u71 Z1994 71),Z2681⟩,⟨⟨(R u6 Z641 6),Z3878,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1481,(R (R Z2219 u105 105) u123 123),(R u120 (R Z2907 u118 118) 120)⟩,⟨⟨(R u65 Z821 65),Z3968,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1653 1),Z2360,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,Z3994,Z886,Z886⟩,Z1721,Z2386⟩,⟨⟨(R u71 Z311 71),Z3585,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4084,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1860,(R u57 Z2490 57)⟩,⟨⟨Z527,Z3758,Z527,Z527⟩,(R u91 Z1365 91),(R u120 Z2054 120),(R u54 Z2710 54)⟩,⟨⟨(R u7 Z688 7),Z3912,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1525,Z2267,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3436,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z929 91),Z4012,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1748,Z2411⟩,⟨⟨(R u1 Z377 1),Z3633,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),Z4114,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1912 6),Z2583⟩,⟨⟨Z560,Z3791,Z560,Z560⟩,(R u96 (R u91 Z1408 91) 96),(R (R Z2138 u44 44) u58 58),Z2817⟩,⟨⟨(R u71 Z726 71),Z3930,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1571 91),(R Z2301 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z190,Z3483,Z190,Z190⟩,⟨(R Z976 u52 52),Z4031,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1784,Z2434⟩,⟨⟨Z437,Z3680,Z437,Z437⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4132,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R u7 Z1965 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z609,Z3839,Z609,Z609⟩,Z1431,Z2188,Z2845⟩,⟨⟨(R u96 Z781 96),Z3952,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1628 96),Z2341,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3521,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z4052,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1825 u44 44) u52 52),Z2466⟩,⟨⟨Z471,Z3718,Z471,Z471⟩,⟨Z1281,Z4151,Z1281,Z1281⟩,(R u71 Z2002 71),(R u120 Z2685 120)⟩,⟨⟨(R u6 Z648 6),Z3882,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1490,Z2251,(R u120 (R Z2911 u118 118) 120)⟩,⟨⟨Z845,(R Z3974 u60 60),Z845,Z845⟩,Z1661,Z2367,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3410,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,Z3998,Z895,Z895⟩,Z1727,Z2390⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3594,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z4089,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1875 u5 5),(R u57 Z2499 57)⟩,⟨⟨Z532,Z3763,Z532,Z532⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2072 57),(R (R Z2749 u113 113) u118 118)⟩,⟨⟨(R u7 Z697 7),Z3918,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1549,Z2271,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3443,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z4016,Z937,Z937⟩,Z1754,Z2415⟩,⟨⟨(R u1 Z386 1),Z3651,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z4118,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u54 (R u6 Z1921 6) 54),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z576,Z3806,Z576,Z576⟩,(R u96 Z1412 96),(R (R Z2143 u44 44) u58 58),Z2821⟩,⟨⟨(R u71 Z732 71),Z3936,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1614 96),(R Z2324 u105 105),(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3500,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z984,Z4037,Z984,Z984⟩,Z1795,Z2444⟩,⟨⟨Z446,Z3691,Z446,Z446⟩,⟨(R u57 Z1223 57),(R Z4137 u60 60),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1974 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,Z1442,(R (R Z2194 u44 44) u59 59),(R u120 Z2890 120)⟩,⟨⟨(R u1 Z798 1),Z3959,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1636 96),Z2346,(R u120 (R u96 Z3308 96) 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3546,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,Z4056,Z1035,Z1035⟩,Z1837,Z2471⟩,⟨⟨Z481,Z3724,Z481,Z481⟩,⟨(R Z1292 u58 58),Z4156,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2011,Z2689⟩,⟨⟨(R u70 Z661 70),Z3886,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1502 u32 32),Z2255,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z856,Z3978,Z856,Z856⟩,(R (R Z1687 u105 105) u113 113),Z2372,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3373,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z872,Z3983,Z872,Z872⟩,Z1701,Z2379⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3566,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1054 u69 69),Z4062,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1846,Z2479⟩,⟨⟨Z507,Z3741,Z507,Z507⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4165 u60 60),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2038,Z2697⟩,⟨⟨(R u70 Z673 70),Z3903,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1512,Z2260,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z35,Z3422,Z35,Z35⟩,⟨Z902,Z4003,Z902,Z902⟩,Z1741,Z2396⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3610,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4106,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1884,Z2511⟩,⟨⟨(R Z549 u44 44),Z3780,(R Z549 u44 44),(R Z549 u44 44)⟩,(R (R (R Z1400 u27 27) u32 32) u60 60),(R u57 Z2081 57),(R u54 Z2762 54)⟩,⟨⟨(R u7 Z706 7),Z3923,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1562 96),Z2280,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3469,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z954,Z4023,Z954,Z954⟩,Z1773,Z2421⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3658,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1156 71),Z4124,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1940 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z590,Z3823,Z590,Z590⟩,Z1417,(R (R Z2164 u105 105) u122 122),(R u120 Z2835 120)⟩,⟨⟨(R Z760 u32 32),Z3943,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1619 96),Z2333,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3509,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1001,Z4042,Z1001,Z1001⟩,Z1806,(R Z2459 u64 64)⟩,⟨⟨Z457,Z3707,Z457,Z457⟩,⟨Z1269,Z4142,Z1269,Z1269⟩,(R u71 Z1988 71),(R u120 Z2678 120)⟩,⟨⟨Z633,Z3875,Z633,Z633⟩,(R Z1453 u61 61),Z2205,(R u120 Z2903 120)⟩,⟨⟨(R u1 Z809 1),Z3965,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1647 1),Z2357,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3380,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,Z3991,Z880,Z880⟩,Z1710,Z2383⟩,⟨⟨(R u71 Z308 71),Z3581,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4081,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1850,Z2485⟩,⟨⟨(R u91 Z516 91),Z3749,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1321 u122 122),Z2048,(R u54 Z2704 54)⟩,⟨⟨(R u70 Z679 70),Z3907,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1520 96),Z2264,(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3432,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z924 u27 27),(R Z4009 u60 60),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1745,Z2404⟩,⟨⟨(R u1 Z370 1),Z3625,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),Z4111,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1901 u69 69),Z2551⟩,⟨⟨(R Z553 u44 44),Z3786,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1405 91),Z2122,(R (R u54 Z2777 54) u56 56)⟩,⟨⟨(R u71 Z720 71),Z3927,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 (R u91 Z1567 91) 96),(R Z2297 u61 61),Z3211⟩⟩,⟨⟨⟨Z187,Z3477,Z187,Z187⟩,⟨(R Z973 u52 52),Z4027,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1778,Z2431⟩,⟨⟨Z431,Z3665,Z431,Z431⟩,⟨(R u96 Z1191 96),(R Z4129 u60 60),(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1952 u118 118),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z601 u5 5),Z3833,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1421,Z2170,(R u120 Z2839 120)⟩,⟨⟨Z772,Z3947,Z772,Z772⟩,(R u96 Z1625 96),Z2337,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3515,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1013,Z4047,Z1013,Z1013⟩,(R Z1822 u52 52),Z2463⟩,⟨⟨Z466,Z3713,Z466,Z466⟩,⟨Z1274,Z4147,Z1274,Z1274⟩,(R u71 Z1997 71),Z2682⟩,⟨⟨(R u6 Z642 6),Z3879,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1486,(R (R Z2220 u105 105) u123 123),(R u120 (R Z2908 u118 118) 120)⟩,⟨⟨(R u65 Z824 65),Z3969,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1655 1),Z2361,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z3995,Z889,Z889⟩,Z1722,Z2387⟩,⟨⟨(R u71 Z312 71),Z3589,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4085,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1866,(R u57 Z2493 57)⟩,⟨⟨Z528,Z3759,Z528,Z528⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2059,Z2712⟩,⟨⟨(R u7 Z691 7),Z3915,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1526,Z2268,(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3437,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z931,Z4013,Z931,Z931⟩,Z1749,Z2412⟩,⟨⟨(R u1 Z379 1),Z3641,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z4115,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u54 (R u6 Z1915 6) 54),(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z566,Z3792,Z566,Z566⟩,(R u91 Z1409 91),(R (R Z2140 u44 44) u58 58),Z2818⟩,⟨⟨(R u71 Z727 71),(R Z3933 u60 60),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1572 91),(R Z2302 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3491,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u52 52),Z4032,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1786,Z2435⟩,⟨⟨Z440,Z3684,Z440,Z440⟩,⟨(R u96 Z1200 96),Z4133,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u7 Z1967 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z610,Z3840,Z610,Z610⟩,Z1434,(R (R Z2191 u44 44) u59 59),Z2849⟩,⟨⟨(R u96 Z784 96),Z3955,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1630 96),Z2342,(R u120 (R u96 Z3305 96) 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3522,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z4053,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1826,Z2468⟩,⟨⟨Z472,Z3719,Z472,Z472⟩,⟨Z1283,Z4152,Z1283,Z1283⟩,(R u71 Z2003 71),(R u120 Z2686 120)⟩,⟨⟨(R u6 Z650 6),Z3883,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1491,Z2252,(R u57 Z2926 57)⟩,⟨⟨Z847,Z3975,Z847,Z847⟩,(R u65 Z1670 65),Z2368,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3412,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z3999,Z896,Z896⟩,Z1730,Z2392⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3595,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1105 u118 118),Z4102,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1879,(R u57 Z2502 57)⟩,⟨⟨Z533,Z3767,Z533,Z533⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u57 Z2074 57),(R u54 Z2758 54)⟩,⟨⟨(R u7 Z700 7),Z3919,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1550,Z2273,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3445,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z939 91),Z4018,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1760,Z2416⟩,⟨⟨Z391,Z3652,Z391,Z391⟩,⟨(R u71 Z1148 71),(R Z4120 u60 60),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u54 (R u6 Z1924 6) 54),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z577,Z3808,Z577,Z577⟩,(R u96 Z1413 96),Z2154,Z2823⟩,⟨⟨Z735,Z3937,Z735,Z735⟩,(R u96 Z1615 96),Z2329,(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3501,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z986,Z4038,Z986,Z986⟩,Z1796,Z2450⟩,⟨⟨Z450,Z3696,Z450,Z450⟩,⟨(R u57 Z1225 57),Z4138,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1976 7),(R u120 Z2674 120)⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,Z1445,(R (R Z2195 u44 44) u59 59),(R u120 Z2891 120)⟩,⟨⟨(R u1 Z802 1),Z3960,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1637 96),Z2348,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3547,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1041,Z4057,Z1041,Z1041⟩,Z1839,Z2472⟩,⟨⟨(R Z495 u27 27),Z3733,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R Z1293 u58 58),Z4157,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2016,(R u120 Z2690 120)⟩,⟨⟨(R u70 Z664 70),Z3895,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1508 96),Z2256,Z3095⟩,⟨⟨Z858,Z3979,Z858,Z858⟩,Z1693,Z2374,Z3341⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458643 ok2458643)
