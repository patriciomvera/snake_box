import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2314630 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16711884985) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 13422362629) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228341815) (lf 121510733373595)) (node (node (lf 253969) (lf 3260687) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 13422362641) (lf 3288703013) (lf 3288703013)) (lf 5167980613) (lf 123709890961617)) (node (node (lf 118208171532435) (lf 3473723) (lf 118208171532435) (lf 118208171532435)) (node (lf 483379) (lf 125356808634426) (lf 483379) (lf 483379)) (lf 12175256455500821782594) (lf 8121000009)) (node (node (lf 6375858207) (lf 3228009) (lf 6375858207) (lf 6375858207)) (lf 105565532897448) (lf 101553901283135817486237712) (lf 139104127590605))) (node (node (node (lf 1335443) (lf 7449862207) (lf 1335443) (lf 1335443)) (node (lf 8486322024707362447494) (lf 16643981317) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 864796144030826654) (lf 1135030266232520860)) (node (node (lf 1433759) (lf 3391773) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 16643981329) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834057990211) (lf 7181492323)) (node (node (lf 50031738724379) (lf 3178821) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387141674337452068) (lf 117661166649416) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 1679437) (lf 59930565173291)) (node (node (lf 35736342732825) (lf 3359091) (lf 35736342732825) (lf 35736342732825)) (lf 11584834533905444192282) (lf 679955) (lf 7449960495))) (node (node (node (lf 319495) (lf 1157563659344281824) (lf 319495) (lf 319495)) (node (lf 101716705222793) (lf 12885426183) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389089) (lf 6376087583)) (node (node (lf 3422724115) (lf 3309863) (lf 3422724115) (lf 3422724115)) (node (lf 16040468655) (lf 16643981336) (lf 16040468655) (lf 16040468655)) (lf 7896134315035445444742) (lf 13134568224772871192612)) (node (node (lf 120409073868947) (lf 3342673) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579116744491030) (lf 138552827412566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906480325) (lf 1071986469458493610)) (node (node (lf 3422871587) (lf 3375485) (lf 3422871587) (lf 3422871587)) (lf 68723570860077) (lf 1540282755446358086) (lf 1974385))) (node (node (node (lf 368645) (lf 3482023) (lf 368645) (lf 368645)) (node (lf 129204361732267) (lf 16107044871) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 1843297)) (node (node (lf 204821) (lf 3375413) (lf 204821) (lf 204821)) (node (lf 91882494649641645356941328) (lf 105565330604086) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 119311039013063) (lf 15503769766)) (node (node (lf 10805813397) (lf 3318163) (lf 10805813397) (lf 10805813397)) (node (lf 31339772715033) (lf 131956697071716) (lf 31339772715033) (lf 31339772715033)) (lf 14966989007) (lf 68726792429613)) (node (node (lf 95119098552483) (lf 1089543) (lf 95119098552483) (lf 95119098552483)) (lf 864795044787617948) (lf 136904298930391) (lf 1085498367919390896)))) (node (node (node (node (lf 286727) (lf 25502392428) (lf 286727) (lf 286727)) (node (lf 96218610196643) (lf 14630469637) (lf 96218610196643) (lf 96218610196643)) (lf 4228309023) (lf 122060556427418)) (node (node (lf 385031) (lf 3211543) (lf 385031) (lf 385031)) (node (lf 7315234853) (lf 14630469649) (lf 7315234853) (lf 7315234853)) (lf 112713432342723) (lf 123709890896033)) (node (node (lf 963857191810515078) (lf 3162431) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3691405347) (lf 136351925076026) (lf 3691405347) (lf 3691405347)) (lf 120410416455883) (lf 8121098281)) (node (node (lf 14966595743) (lf 3441003) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 132506252353743) (lf 8855504637150434525356))) (node (node (node (lf 1089541) (lf 210014103650366) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 139271) (lf 22542605918217) (lf 22542605918217)) (lf 35738356260897) (lf 53332690034775)) (node (node (lf 1187857) (lf 3277089) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 11274616856) (lf 4228259887) (lf 4228259887)) (lf 98531217785703672605851654) (lf 7181459491)) (node (node (lf 10404368998033204142098) (lf 3211591) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1387141674337337364) (lf 126457259802696) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 5436448837) (lf 58830516477995)) (node (node (lf 87045020344130017658339344) (lf 3506547) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 104466222637210) (lf 6107586627) (lf 132507192090855))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 828759099802173576) (lf 14362001415) (lf 828759099802173576) (lf 828759099802173576)) (lf 106115557171377) (lf 123710025195735)) (node (node (lf 3422773267) (lf 3457321) (lf 3422773267) (lf 3422773267)) (node (lf 12819226791) (lf 105564391079976) (lf 12819226791) (lf 12819226791)) (lf 8486466157489704943750) (lf 129757741613220)) (node (node (lf 1286173) (lf 3490133) (lf 1286173) (lf 1286173)) (node (lf 104465954168982) (lf 128657491050586) (lf 104465954168982) (lf 104465954168982)) (lf 5436465227) (lf 62129722712165)) (node (node (lf 87650737709102135901454371) (lf 3473789) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8389140541) (lf 1540282755446259734) (lf 7584210993))) (node (node (node (lf 630829) (lf 3178761) (lf 630829) (lf 630829)) (node (lf 102816082649251) (lf 16912449543) (lf 102816082649251) (lf 102816082649251)) (lf 5570617411) (lf 193520556818464)) (node (node (lf 1237015) (lf 3506485) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 123157516910646) (lf 132503030849705) (lf 132503030849705)) (lf 7969930299079227113608) (lf 8121016421)) (node (node (lf 14832345237) (lf 3440993) (lf 14832345237) (lf 14832345237)) (node (lf 8120705081) (lf 131956831289446) (lf 8120705081) (lf 8120705081)) (lf 16040714443) (lf 132507057873101)) (node (node (lf 1026913085091496068) (lf 1089553) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1135012671898615964) (lf 136354476007638) (lf 811091)))) (node (node (node (node (lf 548899) (lf 17249050861) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 15301640197) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405471) (lf 139103322218715)) (node (node (lf 647215) (lf 3408153) (lf 647215) (lf 647215)) (node (lf 12684992683) (lf 15301640209) (lf 12684992683) (lf 12684992683)) (lf 918844288368394372) (lf 9445746397716005191840)) (node (node (lf 31338296188951) (lf 3375425) (lf 31338296188951) (lf 31338296188951)) (node (lf 4094107699) (lf 119859653066816) (lf 4094107699) (lf 4094107699)) (lf 129207314784459) (lf 13282196221107966115880)) (node (node (lf 12819095703) (lf 3195245) (lf 12819095703) (lf 12819095703)) (lf 33539064422427) (lf 132506252353737) (lf 62129856929895))) (node (node (node (lf 565253) (lf 141304224751809) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 196615) (lf 3825541157) (lf 3825541157)) (lf 96716463925156082222497824) (lf 6510338135)) (node (node (lf 663569) (lf 3178789) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 13422362648) (lf 7449468971) (lf 7449468971)) (lf 127007083520195) (lf 6778806309)) (node (node (lf 102815008792731) (lf 3195211) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307680295) (lf 138551887888456) (lf 34638307680295) (lf 34638307680295)) (lf 14027432139) (lf 13355929156955920744490)) (node (node (lf 123708011454621) (lf 3408249) (lf 123708011454621) (lf 123708011454621)) (lf 1548349) (lf 22817685524) (lf 132507192058031))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 32438613270563) (lf 15033171975) (lf 32438613270563) (lf 32438613270563)) (lf 106115288670369) (lf 123710025162911)) (node (node (lf 10403111059) (lf 3260715) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 123156577386536) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 7449927719)) (node (node (lf 2214830101) (lf 3424599) (lf 2214830101) (lf 2214830101)) (node (lf 1515577) (lf 125359358771296) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 59930565189677)) (node (node (lf 93469629776035) (lf 3383707) (lf 93469629776035) (lf 93469629776035)) (lf 95509714830349899919622172) (lf 119311441649815) (lf 132507192107217))) (node (node (node (lf 1679505) (lf 3195149) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 11274616849) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 123710025212113)) (node (node (lf 47830836387863) (lf 3424567) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607917) (lf 131953610063926) (lf 132504104607917) (lf 132504104607917)) (lf 972891882211803272) (lf 7584145481)) (node (node (lf 2214846487) (lf 3309923) (lf 2214846487) (lf 2214846487)) (node (lf 35737953443865) (lf 136355146301546) (lf 35737953443865) (lf 35737953443865)) (lf 8781650092566125297862) (lf 130307900350637)) (node (node (lf 30239321546787) (lf 11274616837) (lf 30239321546787) (lf 30239321546787)) (lf 4362592315) (lf 52232909905995) (lf 2072825)))) (node (node (node (node (lf 1597573) (lf 16980484317) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 15704342533) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309471) (lf 139103322218701)) (node (node (lf 1695889) (lf 3162395) (lf 1695889) (lf 1695889)) (node (lf 15906250925) (lf 15704342545) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 6913040483)) (node (node (lf 10330428900450345582600) (lf 3522881) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3422855189) (lf 128655746220096) (lf 3422855189) (lf 3422855189)) (lf 129207314768067) (lf 61030211084387)) (node (node (lf 1318945) (lf 3342703) (lf 1318945) (lf 1318945)) (lf 11584834534455804051498) (lf 8855446076609906933904) (lf 7584210991))) (node (node (node (lf 1613957) (lf 141303956250849) (lf 1613957) (lf 1613957)) (node (lf 101716705222823) (lf 12214255623) (lf 101716705222823) (lf 101716705222823)) (lf 11806208974138999439392) (lf 52232909938767)) (node (node (lf 1712273) (lf 3162407) (lf 1712273) (lf 1712273)) (node (lf 91277957943850287122169894) (lf 15301640216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 118211393151171) (lf 7315693637)) (node (node (lf 120409073885339) (lf 3342667) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437260579666835947558) (lf 126458199326806) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027432133) (lf 130307900137643)) (node (node (lf 2617548835) (lf 3506553) (lf 2617548835) (lf 2617548835)) (lf 68723839311931) (lf 1761367) (lf 1080995317913796782))) (node (node (node (lf 237585) (lf 3326211) (lf 237585) (lf 237585)) (node (lf 58827831861283) (lf 15435874311) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595480224) (lf 1008928926708973726)) (node (node (lf 1677893651) (lf 3211569) (lf 1677893651) (lf 1677893651)) (node (lf 62126769446953) (lf 131952670539816) (lf 62126769446953) (lf 62126769446953)) (lf 5436416009) (lf 131407143297191)) (node (node (lf 10805813403) (lf 3359067) (lf 10805813403) (lf 10805813403)) (node (lf 8120639543) (lf 136354475212896) (lf 8120639543) (lf 8120639543)) (lf 7449731143) (lf 62129722662989)) (node (node (lf 3020234789) (lf 3506559) (lf 3020234789) (lf 3020234789)) (lf 139100906021037) (lf 118761685827734) (lf 141303419347121))) (node (node (node (lf 1417373) (lf 3326221) (lf 1417373) (lf 1417373)) (node (lf 1417261) (lf 12482723857) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 123710025179297)) (node (node (lf 84022336846697872777953286) (lf 3178809) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827497320592) (lf 109963645616186) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979623499) (lf 6912811049)) (node (node (lf 4228112411) (lf 3408231) (lf 4228112411) (lf 4228112411)) (node (lf 106115288719529) (lf 138555109113976) (lf 106115288719529) (lf 106115288719529)) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 56628540153895) (lf 12482723845) (lf 56628540153895) (lf 56628540153895)) (lf 4362592303) (lf 1558295504352788506) (lf 2039929))))) (node (node (node (node (node (lf 286725) (lf 141303956054201) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 13422862408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228341807) (lf 122610245001371)) (node (node (lf 385041) (lf 3293455) (lf 385041) (lf 385041)) (node (lf 4094042157) (lf 13422960712) (lf 4094042157) (lf 4094042157)) (lf 6778593349) (lf 141302345474265)) (node (node (lf 118209782145171) (lf 3506491) (lf 118209782145171) (lf 118209782145171)) (node (lf 417827) (lf 126456320278586) (lf 417827) (lf 417827)) (lf 12175328513094859710530) (lf 8120999977)) (node (node (lf 10805829787) (lf 3342697) (lf 10805829787) (lf 10805829787)) (lf 136352328261814) (lf 114912858317001) (lf 139104127590573))) (node (node (node (lf 1597587) (lf 25636487262) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 16644087928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 860289795624386718) (lf 1135028616763637916)) (node (node (lf 1695903) (lf 3440925) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 16644186232) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 6913024067)) (node (node (lf 50031738740763) (lf 3227973) (lf 50031738740763) (lf 50031738740763)) (node (lf 1387141674337452052) (lf 119860189937736) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 5436448843) (lf 59930564976683)) (node (node (lf 53328528777241) (lf 3391859) (lf 53328528777241) (lf 53328528777241)) (lf 103916399583387) (lf 6107619411) (lf 7449927759))) (node (node (node (lf 581639) (lf 1157563659344150720) (lf 581639) (lf 581639)) (node (lf 828759099802173604) (lf 12886007872) (lf 828759099802173604) (lf 828759099802173604)) (lf 141300197744825) (lf 6376054863)) (node (node (lf 1812127763) (lf 3375401) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 16912449560) (lf 11745452199) (lf 11745452199)) (lf 8486430125394151096454) (lf 15906676901)) (node (node (lf 837756402579759250) (lf 3375445) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091751) (lf 123159932829786) (lf 105015777091751) (lf 105015777091751)) (lf 15906611405) (lf 129758144315562)) (node (node (lf 6644097059) (lf 3391869) (lf 6644097059) (lf 6644097059)) (lf 68723570860061) (lf 12617996332616565440534) (lf 7584211053))) (node (node (node (lf 630789) (lf 3514795) (lf 630789) (lf 630789)) (node (lf 102815948431523) (lf 16107233392) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 53332689952801)) (node (node (lf 237589) (lf 3391797) (lf 237589) (lf 237589)) (node (lf 106114751783085) (lf 109963377180726) (lf 106114751783085) (lf 106114751783085)) (lf 114912455614601) (lf 130857387475110)) (node (node (lf 12684894365) (lf 3342687) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136281) (lf 136354743648356) (lf 66524279136281) (lf 66524279136281)) (lf 16040730831) (lf 110016382146554406048989228)) (node (node (lf 125905424130211) (lf 1106053) (lf 125905424130211) (lf 125905424130211)) (lf 1135012671898730668) (lf 136903762043081) (lf 9445818464107209818288)))) (node (node (node (node (lf 548871) (lf 208915598770236) (lf 548871) (lf 548871)) (node (lf 100616656707747) (lf 14630821978) (lf 100616656707747) (lf 100616656707747)) (lf 96111964126363120197550110) (lf 120960977551514)) (node (node (lf 647175) (lf 3227927) (lf 647175) (lf 647175)) (node (lf 7315365933) (lf 14630920282) (lf 7315365933) (lf 7315365933)) (lf 125907571876035) (lf 123709622460577)) (node (node (lf 963870386419851398) (lf 3211583) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3691405331) (lf 138550948364346) (lf 3691405331) (lf 3691405331)) (lf 129206509478091) (lf 7583899689)) (node (node (lf 10671579287) (lf 3457387) (lf 10671579287) (lf 10671579287)) (lf 34638710399019) (lf 123709085556937) (lf 9298226494919463764140))) (node (node (node (lf 73733) (lf 210014103650366) (lf 73733) (lf 73733)) (node (lf 3288670247) (lf 1187847) (lf 3288670247) (lf 3288670247)) (lf 35738356228129) (lf 6510338139)) (node (node (lf 139273) (lf 3359011) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 12214255640) (lf 7449485359) (lf 7449485359)) (lf 98531217821735768226848774) (lf 106993846205060452603936802)) (node (node (lf 10404369013426501156891) (lf 3227975) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1499191) (lf 128656283091016) (lf 1499191) (lf 1499191)) (lf 7315529805) (lf 13355938164705535475786)) (node (node (lf 87046200935750735069642768) (lf 3539315) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844155546) (lf 6107586579) (lf 132507192090831))) (node (node (node (lf 1630343) (lf 3195139) (lf 1630343) (lf 1630343)) (node (lf 828759099802157192) (lf 14362402902) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115557171361) (lf 123710025195727)) (node (node (lf 82814444134824463330082835) (lf 3162411) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040452263) (lf 109962437656616) (lf 16040452263) (lf 16040452263)) (lf 1646665) (lf 1892455)) (node (node (lf 2214830107) (lf 3539285) (lf 2214830107) (lf 2214830107)) (node (lf 101167352037526) (lf 131956025983066) (lf 101167352037526) (lf 101167352037526)) (lf 5436465223) (lf 68727060930667)) (node (node (lf 11208532131) (lf 3506557) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 12617996332616565440534) (lf 7583965233))) (node (node (node (lf 9887797121271134814212) (lf 3211529) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 16912539772) (lf 129204361715875) (lf 129204361715875)) (lf 6644359235) (lf 1585320401457250336)) (node (node (lf 30238247673875) (lf 3522869) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607919) (lf 125356540198966) (lf 132504104607919) (lf 132504104607919)) (lf 936859236700815496) (lf 6913040457)) (node (node (lf 14832607389) (lf 3490145) (lf 14832607389) (lf 14832607389)) (node (lf 3825541145) (lf 136354877866086) (lf 3825541145) (lf 3825541145)) (lf 14966972615) (lf 132507057873069)) (node (node (lf 1026915284114751620) (lf 1187973) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1564735) (lf 136354006221000) (lf 811059)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875314855) (lf 15301910628) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372719) (lf 123709890977949)) (node (node (lf 9961593105864873607174) (lf 3424537) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218155) (lf 15302008932) (lf 15906218155) (lf 15906218155)) (lf 1026930679425286276) (lf 9445746397716005126304)) (node (node (lf 84626873552489231146975240) (lf 3408193) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3825623061) (lf 123158187999296) (lf 3825623061) (lf 3825623061)) (lf 120410416439491) (lf 13282196226605658472488)) (node (node (lf 14966579351) (lf 3342701) (lf 14966579351) (lf 14966579351)) (lf 34638576115739) (lf 8265082710607389065360) (lf 7584211051))) (node (node (node (lf 1122437) (lf 141304224686305) (lf 1122437) (lf 1122437)) (node (lf 89462576903014139050622984) (lf 1105944) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11806208975238779568176) (lf 53332690001951)) (node (node (lf 1187977) (lf 3195173) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 14362001432) (lf 4228243495) (lf 4228243495)) (lf 118211393167559) (lf 59930162520133)) (node (node (lf 120407194837147) (lf 3244363) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307680279) (lf 119861129461846) (lf 34638307680279) (lf 34638307680279)) (lf 13758980293) (lf 13355938164155175485482)) (node (node (lf 864779649745649808) (lf 3424633) (lf 864779649745649808) (lf 864779649745649808)) (lf 4362575931) (lf 186922480205844) (lf 131407411994831))) (node (node (node (lf 79791760605864921497911300) (lf 3260675) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 15033491552) (lf 58827831877675) (lf 58827831877675)) (lf 7121298999747529801888) (lf 122610245099727)) (node (node (lf 84672462880915) (lf 3309867) (lf 84672462880915) (lf 84672462880915)) (node (lf 62126769446959) (lf 125355600674856) (lf 62126769446959) (lf 62126769446959)) (lf 5436416071) (lf 61029808365639)) (node (node (lf 4093911069) (lf 3473751) (lf 4093911069) (lf 4093911069)) (node (lf 4362543159) (lf 126458870415456) (lf 4362543159) (lf 4362543159)) (lf 6375989323) (lf 68726792478797)) (node (node (lf 1351717) (lf 3408255) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 122609976533143) (lf 132507192107185))) (node (node (node (lf 1286277) (lf 3244301) (lf 1286277) (lf 1286277)) (node (lf 1053937981860438178) (lf 11275477032) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 141302345490653)) (node (node (lf 47832447000599) (lf 3473719) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607913) (lf 136351656640566) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 7584145449)) (node (node (lf 4228128799) (lf 3375461) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023577) (lf 138554169589866) (lf 66524816023577) (lf 66524816023577)) (lf 1712209) (lf 139104127639757)) (node (node (lf 56627600613411) (lf 11275378728) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211759) (lf 52232909905947) (lf 2040037)))) (node (node (node (node (lf 1204359) (lf 16980484285) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 15704563818) (lf 127005875364007) (lf 127005875364007)) (lf 864796144299327662) (lf 139103322218653)) (node (node (lf 1302663) (lf 3195163) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 15704662122) (lf 12684992677) (lf 12684992677)) (lf 47833655337027) (lf 7181475939)) (node (node (lf 1269787) (lf 3547567) (lf 1269787) (lf 1269787)) (node (lf 4094107669) (lf 131954281152576) (lf 4094107669) (lf 4094107669)) (lf 981897982156300482) (lf 61030211084363)) (node (node (lf 35736342749209) (lf 3408241) (lf 35736342749209) (lf 35736342749209)) (lf 11584834534455804051482) (lf 712787) (lf 7449960551))) (node (node (node (lf 1105927) (lf 141303956250817) (lf 1105927) (lf 1105927)) (node (lf 97318121824393) (lf 12214919222) (lf 97318121824393) (lf 97318121824393)) (lf 106115691421873) (lf 6376087639)) (node (node (lf 1204243) (lf 3211559) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 15435874328) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 7315693605)) (node (node (lf 102815008776339) (lf 3391821) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835947542) (lf 128657222615126) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832771277) (lf 131407411765419)) (node (node (lf 2885984291) (lf 3539321) (lf 2885984291) (lf 2885984291)) (lf 4094124077) (lf 52232641470535) (lf 1080995317913600174))) (node (node (node (lf 368657) (lf 3350935) (lf 368657) (lf 368657)) (node (lf 10994520702001000833058) (lf 15436144742) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933327044768) (lf 1008928926708908190)) (node (node (lf 172051) (lf 3244337) (lf 172051) (lf 172051)) (node (lf 91880723694654925561987088) (lf 136350717116456) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 114912455614661) (lf 15973802182)) (node (node (lf 10537361557) (lf 3391835) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558569) (lf 138553498501216) (lf 35737953558569) (lf 35737953558569)) (lf 7449862223) (lf 68727060930637)) (node (node (lf 6778331173) (lf 3539327) (lf 6778331173) (lf 6778331173)) (lf 139100906021021) (lf 999917878962077846) (lf 132507057660081))) (node (node (node (lf 1679517) (lf 3162383) (lf 1679517) (lf 1679517)) (node (lf 3288703019) (lf 12483436602) (lf 3288703019) (lf 3288703019)) (lf 4899512387) (lf 141302345490641)) (node (node (lf 84023517438318590189256710) (lf 3359035) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855301943827497287824) (lf 117660227125306) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 58829174300739) (lf 8121098341)) (node (node (lf 6375596059) (lf 3424615) (lf 6375596059) (lf 6375596059)) (lf 136902151184567) (lf 62128917192781) (lf 132507057823917)) (node (node (lf 30239724199971) (lf 12483338298) (lf 30239724199971) (lf 30239724199971)) (lf 4362592287) (lf 12765570287405265141786) (lf 25233924152))))) (node (node (node (node (node (lf 548869) (lf 140754200232120) (lf 548869) (lf 548869)) (node (lf 88859811120682653817520134) (lf 14362001413) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 4228341791) (lf 122060556427466)) (node (node (lf 647185) (lf 3326223) (lf 647185) (lf 647185)) (node (lf 7315267629) (lf 14362001425) (lf 7315267629) (lf 7315267629)) (lf 6778626117) (lf 123709890961569)) (node (node (lf 118209782210711) (lf 3522875) (lf 118209782210711) (lf 118209782210711)) (node (lf 417811) (lf 128655343566906) (lf 417811) (lf 417811)) (lf 12175328519692063703115) (lf 6778593321)) (node (node (lf 10805829783) (lf 3359083) (lf 10805829783) (lf 10805829783)) (lf 136351858475176) (lf 123709085573321) (lf 9298240007368016167116))) (node (node (node (lf 1597603) (lf 25636487230) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 16912449541) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 1135030266232406172)) (node (node (lf 1695919) (lf 3178785) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 16912449553) (lf 3288719403) (lf 3288719403)) (lf 56630687948871) (lf 6913024035)) (node (node (lf 50031738707987) (lf 3342661) (lf 50031738707987) (lf 50031738707987)) (node (lf 1387139474911428628) (lf 123158724870216) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 5167996997) (lf 61030076801099)) (node (node (lf 53330676293661) (lf 3424627) (lf 53330676293661) (lf 53330676293661)) (lf 105015911211163) (lf 5839151171) (lf 7449927727))) (node (node (node (lf 1122439) (lf 1157563658807279808) (lf 1122439) (lf 1122439)) (node (lf 792726454291169416) (lf 13422362631) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115691323553) (lf 6376054815)) (node (node (lf 3422740499) (lf 3408169) (lf 3422740499) (lf 3422740499)) (node (lf 12819226795) (lf 100066832859176) (lf 12819226795) (lf 12819226795)) (lf 8486466154191170060422) (lf 130307497435301)) (node (node (lf 981871590655615122) (lf 3391829) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642742935) (lf 125358956118106) (lf 105015642742935) (lf 105015642742935)) (lf 8707854109071898132676) (lf 130857655943338)) (node (node (lf 3422904355) (lf 3416479) (lf 3422904355) (lf 3422904355)) (lf 4362575917) (lf 1540282755446358038) (lf 62129856946257))) (node (node (node (lf 368669) (lf 3547567) (lf 368669) (lf 368669)) (node (lf 129204227498147) (lf 16643981319) (lf 129204227498147) (lf 129204227498147)) (lf 6644342851) (lf 193520556818512)) (node (node (lf 85771907383428) (lf 3424565) (lf 85771907383428) (lf 85771907383428)) (node (lf 132503030849709) (lf 117659958689846) (lf 132503030849709) (lf 132503030849709)) (lf 119310502125705) (lf 130857387475110)) (node (node (lf 14832378013) (lf 3375457) (lf 14832378013) (lf 14832378013)) (node (lf 4362543145) (lf 138553766936676) (lf 4362543145) (lf 4362543145)) (lf 13893198023) (lf 132507057873125)) (node (node (lf 125905692598437) (lf 139269) (lf 125905692598437) (lf 125905692598437)) (lf 1135012671898730652) (lf 136904298930377) (lf 1153054011731607728)))) (node (node (node (node (lf 286739) (lf 25502392380) (lf 286739) (lf 286739)) (node (lf 127004935774371) (lf 15033171973) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405495) (lf 122060489179290)) (node (node (lf 385055) (lf 3277079) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 15033171985) (lf 11879686315) (lf 11879686315)) (lf 125907840311491) (lf 9445746397716005191888)) (node (node (lf 18143619768341) (lf 3277119) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840803) (lf 109964048269376) (lf 3959840803) (lf 3959840803)) (lf 120410282221763) (lf 8120770601)) (node (node (lf 12819095707) (lf 3506539) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 132505178579145) (lf 9298240007367613317292))) (node (node (node (lf 172037) (lf 141304224751857) (lf 172037) (lf 172037)) (node (lf 3825541159) (lf 1105937) (lf 3825541159) (lf 3825541159)) (lf 35738356162593) (lf 53332690034719)) (node (node (lf 270353) (lf 3457315) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 12482723864) (lf 3154468903) (lf 3154468903)) (lf 113812943986883) (lf 1876069)) (node (node (lf 10404369013426501148690) (lf 3342663) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 34638441930775) (lf 131954818023496) (lf 34638441930775) (lf 34638441930775)) (lf 7315497029) (lf 13355938164705535475754)) (node (node (lf 87046201075363972919820304) (lf 3252619) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 103366643761306) (lf 5570600981) (lf 132507192090799))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 14630469639) (lf 1400875) (lf 1400875)) (lf 106115557105825) (lf 123710025195679)) (node (node (lf 10134659219) (lf 3195179) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 117659019165736) (lf 16040583343) (lf 16040583343)) (lf 44535120453701) (lf 6913024039)) (node (node (lf 1946378261) (lf 3359063) (lf 1946378261) (lf 1946378261)) (node (lf 855785096552431766) (lf 136354072559706) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376005711) (lf 68726792478821)) (node (node (lf 11476967587) (lf 3539325) (lf 11476967587) (lf 11476967587)) (lf 8389107757) (lf 122610110881991) (lf 13577312605488510795824))) (node (node (node (lf 1286289) (lf 3227913) (lf 1286289) (lf 1286289)) (node (lf 129205167055019) (lf 196625) (lf 129205167055019) (lf 129205167055019)) (lf 6644392003) (lf 1585320401457250336)) (node (node (lf 47830433718291) (lf 3359031) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751766697) (lf 126456051843126) (lf 106114751766697) (lf 106114751766697)) (lf 972888033719779464) (lf 6913040425)) (node (node (lf 1302559) (lf 3514795) (lf 1302559) (lf 1302559)) (node (lf 8120639529) (lf 138553901154406) (lf 8120639529) (lf 8120639529)) (lf 16040714439) (lf 139104127639781)) (node (node (lf 1026915284316102788) (lf 196613) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 35738356244535) (lf 136354476007624) (lf 679987)))) (node (node (node (node (lf 1204357) (lf 17249050813) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 15435874309) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372703) (lf 139103053766861)) (node (node (lf 1302673) (lf 3490073) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 15435874321) (lf 11879686309) (lf 11879686309)) (lf 1026932878448541828) (lf 9445746397715736690848)) (node (node (lf 10330428900450345598996) (lf 3440961) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4094058533) (lf 125357211287616) (lf 4094058533) (lf 4094058533)) (lf 129206509461699) (lf 13282196226605524254760)) (node (node (lf 14966841503) (lf 3285391) (lf 14966841503) (lf 14966841503)) (lf 34638576050203) (lf 8855378520966094717072) (lf 7584211047))) (node (node (node (lf 1220741) (lf 141304224686273) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 11274616839) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238779568160) (lf 6510338127)) (node (node (lf 1319057) (lf 3227941) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 14630469656) (lf 7449468967) (lf 7449468967)) (lf 127007486189767) (lf 59930162520101)) (node (node (lf 102814874558611) (lf 3260747) (lf 102814874558611) (lf 102814874558611)) (node (lf 30239992635415) (lf 123159664394326) (lf 30239992635415) (lf 30239992635415)) (lf 14832738507) (lf 131407546245323)) (node (node (lf 1008894837821505680) (lf 3449251) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 35738222026797) (lf 186922480205844) (lf 131407411994799))) (node (node (node (lf 756683911430455428) (lf 3285391) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 58827026554915) (lf 15301640199) (lf 58827026554915) (lf 58827026554915)) (lf 9445602264933595545776) (lf 122610245099679)) (node (node (lf 1220629) (lf 3359023) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 126455112319016) (lf 35737416605737) (lf 35737416605737)) (lf 44535120437257) (lf 61029808365607)) (node (node (lf 4093878293) (lf 3490135) (lf 4093878293) (lf 4093878293)) (node (lf 3825655849) (lf 128657893703776) (lf 3825655849) (lf 3825655849)) (lf 7449731147) (lf 68726792478765)) (node (node (lf 2751766563) (lf 3441023) (lf 2751766563) (lf 2751766563)) (lf 106115557187741) (lf 122060287959238) (lf 141303419363505))) (node (node (node (lf 1417349) (lf 3260685) (lf 1417349) (lf 1417349)) (node (lf 1053944579064430763) (lf 12214255633) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624729795) (lf 123710025212065)) (node (node (lf 47832446984211) (lf 3506487) (lf 47832446984211) (lf 47832446984211)) (node (lf 7084346957107568115856) (lf 138550679928886) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 43435877294147) (lf 8121016393)) (node (node (lf 6375612447) (lf 3391845) (lf 6375612447) (lf 6375612447)) (node (lf 66524279021593) (lf 136355548954736) (lf 66524279021593) (lf 66524279021593)) (lf 53331750412361) (lf 139104127639725)) (node (node (lf 30239724216359) (lf 12214255621) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211743) (lf 1558297154224275530) (lf 2072805)))) (node (node (node (node (lf 1335431) (lf 16980353213) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 16107044869) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 864796144299327646) (lf 1135030266232520908)) (node (node (lf 1433735) (lf 3244315) (lf 1433735) (lf 1433735)) (node (lf 15906218149) (lf 16107044881) (lf 15906218149) (lf 15906218149)) (lf 47834058006599) (lf 6778806339)) (node (node (lf 32437673631771) (lf 3391811) (lf 32437673631771) (lf 32437673631771)) (node (lf 4093943829) (lf 136352327729216) (lf 4093943829) (lf 4093943829)) (lf 1053955576194228418) (lf 61030211084331)) (node (node (lf 53328528793625) (lf 3457393) (lf 53328528793625) (lf 53328528793625)) (lf 11584834534455803985946) (lf 745555) (lf 61030076833871))) (node (node (node (lf 73735) (lf 141303956119745) (lf 73735) (lf 73735)) (node (lf 101716705222821) (lf 12482723847) (lf 101716705222821) (lf 101716705222821)) (lf 106115691421857) (lf 52232909938719)) (node (node (lf 1543675923) (lf 3227943) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 15704342552) (lf 11879702695) (lf 11879702695)) (lf 127008023044291) (lf 6778560549)) (node (node (lf 120407194820755) (lf 3178833) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437233557518980268054) (lf 131955757547606) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906513101) (lf 130857723322570)) (node (node (lf 6644080675) (lf 3187075) (lf 6644080675) (lf 6644080675)) (lf 4094124061) (lf 52232641470487) (lf 1080995317645164718))) (node (node (node (lf 630801) (lf 3416479) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 15704342535) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602263833815416992) (lf 1008928926440472734)) (node (node (lf 1946361877) (lf 3260721) (lf 1946361877) (lf 1946361877)) (node (lf 91882494582086001678942224) (lf 138549740404776) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119310502125765) (lf 15973802150)) (node (node (lf 12684861595) (lf 3440987) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558553) (lf 126459138850916) (lf 35737953558553) (lf 35737953558553)) (lf 14027448523) (lf 68727060930605)) (node (node (lf 6778363941) (lf 57349) (lf 6778363941) (lf 6778363941)) (lf 139101174472877) (lf 122060220711062) (lf 1153054011731837136))) (node (node (node (lf 1679533) (lf 3211535) (lf 1679533) (lf 1679533)) (node (lf 3020251173) (lf 12885426193) (lf 3020251173) (lf 3020251173)) (lf 5167947843) (lf 123710025113761)) (node (node (lf 84023517546408279781031942) (lf 3391803) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8855301943827363070096) (lf 119859250413626) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 58829979639883) (lf 7584129097)) (node (node (lf 4228112407) (lf 3457383) (lf 4228112407) (lf 4228112407)) (lf 136901614297257) (lf 62128917192777) (lf 139104396091597)) (node (node (lf 56628540137507) (lf 12885426181) (lf 56628540137507) (lf 56628540137507)) (lf 34638576148527) (lf 122610379350219) (lf 17249018073))))) (node (node (node (node (node (lf 155655) (lf 2072701) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 14362386518) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4228309039) (lf 999920078253801626)) (node (node (lf 253959) (lf 3522835) (lf 253959) (lf 253959)) (node (lf 4094009381) (lf 14362484822) (lf 4094009381) (lf 4094009381)) (lf 97926681079912863791333380) (lf 141302345474257)) (node (node (lf 819742003734659206) (lf 3178813) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959873587) (lf 131953878499386) (lf 3959873587) (lf 3959873587)) (lf 113813212455107) (lf 8121098313)) (node (node (lf 12819112095) (lf 3391851) (lf 12819112095) (lf 12819112095)) (lf 136352328261800) (lf 132505178595529) (lf 9298240007368016167084))) (node (node (node (lf 873787397950718084) (lf 25636356158) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 16912523388) (lf 26940786663461) (lf 26940786663461)) (lf 35738356260921) (lf 1826911)) (node (node (lf 927837191354318982) (lf 3211553) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 16912621692) (lf 3288719399) (lf 3288719399)) (lf 98530627489893313900199942) (lf 7181459523)) (node (node (lf 10404224882845128286226) (lf 3162439) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1387141673934684180) (lf 125357748158536) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 7315497035) (lf 61030076801067)) (node (node (lf 53330676293657) (lf 3473779) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637226) (lf 5839151123) (lf 110620845065368920025317422))) (node (node (node (lf 1237127) (lf 3162371) (lf 1237127) (lf 1237127)) (node (lf 828755251310133384) (lf 13422878792) (lf 828755251310133384) (lf 828755251310133384)) (lf 141300197744817) (lf 105784551419033653416149022)) (node (node (lf 5570224147) (lf 3424553) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 102265856147496) (lf 16040452267) (lf 16040452267)) (lf 8486466157489772093574) (lf 15369543845)) (node (node (lf 981886983818403986) (lf 3424597) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104465954168998) (lf 126458467762266) (lf 104465954168998) (lf 104465954168998)) (lf 1695823) (lf 1941613)) (node (node (lf 6644129827) (lf 3441021) (lf 6644129827) (lf 6644129827)) (lf 4362575901) (lf 1540278906820018198) (lf 7584211025))) (node (node (node (lf 630813) (lf 3383707) (lf 630813) (lf 630813)) (node (lf 129205167038635) (lf 16644104312) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 1585320401457250336)) (node (node (lf 10470203524) (lf 3473717) (lf 10470203524) (lf 10470203524)) (node (lf 106114751783081) (lf 119858981978166) (lf 106114751783081) (lf 106114751783081)) (lf 972891882211819716) (lf 7584145509)) (node (node (lf 12684861589) (lf 3408225) (lf 12684861589) (lf 12684861589)) (node (lf 4362543129) (lf 128658296356966) (lf 4362543129) (lf 4362543129)) (lf 14966972619) (lf 139104396091627)) (node (node (lf 774711505958748292) (lf 1187845) (lf 774711505958748292) (lf 774711505958748292)) (lf 1135011022429847708) (lf 123159866687688) (lf 1153054011597390000)))) (node (node (node (node (lf 548883) (lf 208915598770236) (lf 548883) (lf 548883)) (node (lf 100617059377319) (lf 15033475168) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405487) (lf 123709890977997)) (node (node (lf 647199) (lf 3375385) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 15033573472) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 8302034753247350751392)) (node (node (lf 31337759301653) (lf 3350935) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959840787) (lf 117660629778496) (lf 3959840787) (lf 3959840787)) (lf 129206375243971) (lf 13282196226605658701896)) (node (node (lf 14966579355) (lf 3539307) (lf 14966579355) (lf 14966579355)) (lf 33539064487963) (lf 132506252353741) (lf 1957999))) (node (node (node (lf 303109) (lf 141304224751841) (lf 303109) (lf 303109)) (node (lf 3288670245) (lf 1187975) (lf 3288670245) (lf 3288670245)) (lf 35738221944865) (lf 53332690001999)) (node (node (lf 401425) (lf 3522851) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 12885426200) (lf 4228243499) (lf 4228243499)) (lf 118210990497987) (lf 6778806341)) (node (node (lf 87421711769747) (lf 3162443) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772698647) (lf 136352864600136) (lf 31339772698647) (lf 31339772698647)) (lf 12249124497688531386436) (lf 13355938164705535279146)) (node (node (lf 123708011454623) (lf 3375481) (lf 123708011454623) (lf 123708011454623)) (lf 104466155389082) (lf 22817685572) (lf 132507192058063))) (node (node (node (lf 40134926082057) (lf 3227907) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827026571307) (lf 14630838362) (lf 58827026571307) (lf 58827026571307)) (lf 141300197728433) (lf 123710025162959)) (node (node (lf 10403094675) (lf 3244331) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 119858042454056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 4899528773) (lf 7449927751)) (node (node (lf 4093878299) (lf 3408215) (lf 4093878299) (lf 4093878299)) (node (lf 104465886920854) (lf 138553095848026) (lf 104465886920854) (lf 104465886920854)) (lf 7449747535) (lf 59930565189709)) (node (node (lf 11476983971) (lf 3359103) (lf 11476983971) (lf 11476983971)) (lf 8389107741) (lf 122610110881943) (lf 141303419363565))) (node (node (node (lf 1417361) (lf 3178765) (lf 1417361) (lf 1417361)) (node (lf 129205167022243) (lf 1187864) (lf 129205167022243) (lf 129205167022243)) (lf 97322144410151951708749891) (lf 193520556703776)) (node (node (lf 30238650343447) (lf 3408183) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833321) (lf 128655075131446) (lf 132503030833321) (lf 132503030833321)) (lf 972891882211819656) (lf 8121098343)) (node (node (lf 2214846491) (lf 3195235) (lf 2214846491) (lf 2214846491)) (node (lf 8120639513) (lf 131957099724906) (lf 8120639513) (lf 8120639513)) (lf 16040845519) (lf 130307900350669)) (node (node (lf 1368103) (lf 1089560) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 1794139) (lf 203416228479026)))) (node (node (node (node (lf 1335429) (lf 141304224653533) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 15436128358) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309487) (lf 139103053766813)) (node (node (lf 1433745) (lf 3522841) (lf 1433745) (lf 1433745)) (node (lf 12685025453) (lf 15436226662) (lf 12685025453) (lf 12685025453)) (lf 1026932878649892996) (lf 9445746396616225063072)) (node (node (lf 10330428896601853558792) (lf 3473729) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094058517) (lf 126456722931776) (lf 4094058517) (lf 4094058517)) (lf 129207314800843) (lf 1925227)) (node (node (lf 8191210140627843104918) (lf 3309935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 32439015923739) (lf 8855446076609906966672) (lf 7584211023))) (node (node (node (lf 1351813) (lf 141304224555201) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 11275395112) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238511067168) (lf 6510338079)) (node (node (lf 1450129) (lf 3309861) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 15033171992) (lf 7449600047) (lf 7449600047)) (lf 127008023060679) (lf 55531981545509)) (node (node (lf 120407060603027) (lf 3293515) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307581975) (lf 125358687682646) (lf 34638307581975) (lf 34638307581975)) (lf 15906480331) (lf 131407546245291)) (node (node (lf 1335331) (lf 3473785) (lf 1335331) (lf 1335331)) (lf 35738222026781) (lf 22817570836) (lf 1080995317913796814))) (node (node (node (lf 900799099506311300) (lf 3293443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831894059) (lf 15301927012) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545760) (lf 1008928926708973774)) (node (node (lf 1677893651) (lf 3178801) (lf 1677893651) (lf 1677893651)) (node (lf 62126769446957) (lf 128654135607336) (lf 62126769446957) (lf 62126769446957)) (lf 4899512329) (lf 13208364209366475784230)) (node (node (lf 10478020867438799962132) (lf 3539287) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 3825655833) (lf 131956428636256) (lf 3825655833) (lf 3825655833)) (lf 6375989319) (lf 68727060930661)) (node (node (lf 6778298403) (lf 3473791) (lf 6778298403) (lf 6778298403)) (lf 139101174472891) (lf 122060287959190) (lf 132507191877809))) (node (node (node (lf 1679493) (lf 3293453) (lf 1679493) (lf 1679493)) (node (lf 1053944579064422562) (lf 12215001142) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 111063963566275) (lf 141302345490649)) (node (node (lf 47832447049751) (lf 3522871) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855234388183685070992) (lf 105565599039546) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 50032947060803) (lf 8121016361)) (node (node (lf 2080595991) (lf 3424613) (lf 2080595991) (lf 2080595991)) (node (lf 94300641436780481776779288) (lf 138554572243056) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 62128917192783) (lf 139104396091621)) (node (node (lf 56628003282983) (lf 12214902838) (lf 56628003282983) (lf 56628003282983)) (lf 4362592311) (lf 1558297154224275482) (lf 16913465572)))) (node (node (node (node (lf 1597575) (lf 1153060608667254972) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 16107217008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 864796144299262110) (lf 1008927827197264028)) (node (node (lf 1695879) (lf 3277083) (lf 1695879) (lf 1695879)) (node (lf 15906349229) (lf 16107315312) (lf 15906349229) (lf 15906349229)) (lf 56630687899719) (lf 6778806307)) (node (node (lf 32437539397651) (lf 3490115) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464596172407341076) (lf 138551351017536) (lf 11363464596172407341076) (lf 11363464596172407341076)) (lf 1053962173398221003) (lf 59930565173323)) (node (node (lf 53330676293663) (lf 3482023) (lf 53330676293663) (lf 53330676293663)) (lf 11584825526706189451290) (lf 680003) (lf 7449960527))) (node (node (node (lf 188423) (lf 141303419248833) (lf 188423) (lf 188423)) (node (lf 101716168319113) (lf 12483354682) (lf 101716168319113) (lf 101716168319113)) (lf 106115691389105) (lf 6376087631)) (node (node (lf 1812111379) (lf 3260711) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 16107044888) (lf 12819243183) (lf 12819243183)) (lf 127008023109831) (lf 59930162274341)) (node (node (lf 120409073901723) (lf 3211601) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579666835849238) (lf 136353804124246) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832738501) (lf 130857723322538)) (node (node (lf 2886000675) (lf 3219847) (lf 2886000675) (lf 2886000675)) (lf 8389107771) (lf 47834326425623) (lf 1076488969238724782))) (node (node (node (lf 237573) (lf 3449251) (lf 237573) (lf 237573)) (node (lf 102816082665643) (lf 15704580202) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 1004422578034032798)) (node (node (lf 1946361877) (lf 3309873) (lf 1946361877) (lf 1946361877)) (node (lf 91882494649641645491191824) (lf 102266795671606) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 110514274869385) (lf 130857387475110)) (node (node (lf 14832345243) (lf 3490139) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023607) (lf 128658162139236) (lf 66524816023607) (lf 66524816023607)) (lf 14027448519) (lf 68726792429645)) (node (node (lf 88255274378863047984037892) (lf 1105925) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472861) (lf 123709622509769) (lf 1153054011731837104))) (node (node (node (lf 918828892453732484) (lf 3244303) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009387) (lf 12886089792) (lf 4094009387) (lf 4094009387)) (lf 6778560579) (lf 141302345490593)) (node (node (lf 100615985488019) (lf 3440955) (lf 100615985488019) (lf 100615985488019)) (node (lf 450611) (lf 123157785346106) (lf 450611) (lf 450611)) (lf 58829979607107) (lf 7584129065)) (node (node (lf 6375596055) (lf 3178857) (lf 6375596055) (lf 6375596055)) (lf 136902151184553) (lf 101553310987325458780586000) (lf 139104396091565)) (node (node (lf 56628540203047) (lf 12885991488) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148511) (lf 122610379350171) (lf 17249018041))))))
set_option maxRecDepth 524288 in
private def p2314630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x316e2cd85b298af308c0888031005a1fec4d789b110ce21744e78945104e16f42d948c987722032430c8611191313e3f788e113a22682624c6530a2e18323c1c78300fd308e61183eb01d2312462789fd18ae27d462cc37b0691315e088802f005a0ccc62ac32511d2218c4a48c53806200b42db4c5191c2219c4e78822989f05dc02f800113ba0fc41fb812701fa226c4df88889893308c088817700be00bc016800113ba288462480fd1112213444d8127072630da626c6271045312e1bc834898930ccc5f98a20988f27144e14c458ff630fe4d8885d11c60ca261dcbfb11c1308e001811102ee017c00089dd184603f4444884d1136049c61d8128987b0df461c4c3b805e00b4180832511d2218c4a48bea9873084c1a54beb806200b45f54c23805e00b417f8325067230365cf88e0980b18ac4134bf78c4e175a5f9c02f005a30da19bc6550bb90816018802d17ed01862eb8627104d000e088817701d2018419b80f3040a27d44f881ef00be000c00089dd07d60acc10088bb109a226c0938393071a0d341be8a21005e1b3661a8320840b03a4030833701e627d44f881ef040a308a31cc78f10490816074817702220cdc07989f5040a07bc02f89e50002277418089f9024e303444d8547109a21f43fd8093135e0ad45f642058222018419b80f303de05dc02f89e5005e00b4001800113ba0c94470886711f625344d089cf0d9a081450a88b91176212442688a51136049c09485a317e618e43148c05035a0ab4603c3b307311b3636686d1180d308e51088eb86fa0d2a45fc5190c19215643288ea866f01840f7811102ee03a402f80030002277419b89f501fa2224446884d10aa226c45f81270402081418082b3055a30e4510839711c2219c47d8c2307320ecc4fe4337940a01844f8811101d20cd419b8c3b144207bc4f389df005230f450a8be700ae28043f98a110dfa287461f8a0d034e27f4621c37f18830bcc1244c3f93ce277c2f086e10dba175c25f87b10ca2029a61ec02f005a1b443f98a110dd60c9450088e10bc6219c2eb89cf0c4e20aa619cc33128930ee0f78c39187628525f0c9d517c2217c4d24c3b805e00b436e878f18120c9261cc6d1183d30de1928c3591c630ce42e8c3193621fea617c3dd00fd30b6431894898570c94614c949184b25b44744c19938a2512607c9af17f727444e74bf7981626c2030c1ef022205dc074806104562fdc07989f517f62884607854703de017c4f2802f005a00044ee8c25024e226c1a5834f109a0dec1f5887d13fa024c15a8825139e219c470832907923062613c5890d2530961cb830111c2219c47d8c2313fa0ecc1f8839898470dec1a54c0f981e30344fe89f907660e5c471885d122630861f8843297f707bc37b8a150dba1e3c5fd8c050566307e4128c1d939e306e4338c17935e1fea602c9e500062774049820710fe22f64d688bc97f71bdc50a8709143a27d40f786dd0e1a280437084b5181a27e44f389df0f62029c2dc81990236017c4f28003000227740488643040e22e445d8849109a229444d81290bde168c60283eb07e2065c0d686610cad2fde03081ef022205dc02f89e5000227745028bf714422fec07e888911162234426885110aa226c43f88bf024e0c041cb88e110ce23ec60b809305660e641df8c198fe2289260bc1ef17ee288400189dd0122081c3768bf897f707bc5fb8a2103f22fec50a4bf78dee2fdc50a4c15856a2092609c3991823219c47d4c0d981a0d3a607c9e713be0dec1a684150826029a606c9e713be106420b80a6981721744a285b297fb17042ac8822872f0c041c8c02f005a0c9218fc7ed0b6501860888177005e00b41568061072a0e5c1c88bfd0da20c7c604cbed11c1301e41585bd0fdd2ff60bb82ad00c20e540f7805f13ca000c00089dd142a2ff410388bb117a22fc426885110aa226c43f888d0252024c07e86390b46301636e86e10f1e12642e08c03905630064a88bff936a27525feca1503de03cc5028bf714422fee5f38a010e0a2fe63f98a1097ef1c345f38a00925726b44954bf58d421fba5f9c5c109321b825f8cbe9135d2fbe4d78bed90ce273c4124beb8b3a16ca5e5cbcb11c52fa643389cf104d2f9e25b86e080c3018402f80030002049c12d8be5913e23464ca88d097c70c041df832097c316743f74bdf88c614942808487125e26f44904bd18ada2f425eec26f0e892f6e10686e097b31ea43a24bd78d361d343954bd593822f4e4e8898497a30b340534bcf8d361cca5e6c5370c152f2e4e289b0979303dc07a8bc4978f038455b497d933e25f25e2c1fd03fe2e465c88012978705043044bc188220ea25dfc1db15a12ef6079833a977717142d88bb9976625325dbc85d11c60c8a5dac84b00252ece43389429743004c0ee8ba09763185403f4baf8e7e1d1414f853700fd2eb616481d0975721f45d4c06b109a21c25d3c84700252e9628c87429747004c5d0c06b108e26f44374b9f93a223b23bac7750ee601fa5cec40110492e6e3ab8b998792202a5cbc4b70ba92e562568b938a2611da5c8c093109626fc43e4b8f90fa024a5c6c8091717217c4e34b8993a226ba5c3c4730e792e1625b8b8384261b825c0c35f0ff52dfe1ac836915c12dee5bd8b7d96c62dac3738b7496f72dec5ae86ef16c12dee37486fb16d1) (q (ReplayFast.packedGroup 6 0x20344e08d0990ce273c5ce46678b1e199a683c3791a0b084c1244c2f87be30ba681c2170dc134063d88cff842e1b7267ec379068d33ee38586f3165e12dc5b54cc5897e331267cc54300fe186c3c54cf78a7e124267ac4bd19e61b6c2ee87b10f5e04140534cf3804a12f436d86e10f620872678cb510bc22cda677ccef164a17845904cef8bc6179459a4ced8a7e1252675cce119d62b2c37f8b2699d71c2c37e8ad299d31ec43f24ce7816a02e45438a8f0bc21a52672c06f00e202e43c587e699c333845b04ce386d6013c08c4ce1965a1c1456c4cdf99ba2ca43828ad499bb1bac3768aca99b718ac5a64cd98c1a18142ee80d10c2e050a66bc5d709c2177266ac185032211625d8c6171761334e2b4855d0fc917c640789c110ce26144d0872b0be21fba668c4b50db5320e6418324999f1e3c4114ccd85e61152665c3690ff533263f382c10fb9331e32784b30bb533163d786da99870fac4134cc190ce273c6304cbf83de1b9265ec4990dc932ee200805e997328643a68a10996f30644d84cb58f1e32ce1fb8824996307bc36e4caf90ce273c4154cad98be2812655c867129a1702654c809194f2fec4e04ca1800227b264fc867139e324e3188c6099070bfc4fa4c6187ee209a61bc05f180330042e04963936a2542486cbb90b8123ee4e8894c91c72ecc41142058126102c4408995121900060008a2106de00bc01687fb1362217447183250fda081244ac02f005a0bfc61b48858a9a225242dc2e708a50e3e4b180618126216c442400181d2000403080f313ea31841a8836713fa32544fc838f10ce23ec3f88301069228941f58c63877e0e6a630c06101e603a44fa8c6313fa0dec64a8c6113f1318e017802d18c531fe1f5805e987b0fac1a44061940a03a40308c7f0bc628043f98a1106ae0dac4fa89f1187a1bac50a4c7f86a2324c1ab89f498ab25144e2896680c328140308c550bc2283465089fd005e00b401587f11002314c5128945128e252442e885f10c622444e388e9023220341c88be303320ec417f89f908ae10344fa4c55940a03a4017802d190627f463f89f505fe3152641c0e9140a00bc0168ca1141a1fc46418a2512920f2443188e906510186018802d00c227f4418883b144a327c50e406180c20fac07483f713ea32963ff834880c301844fe88311076289450e8031005a327e2db894710be271c404875717f101865028031005a00ac03085e1193e2832651c4990bb9018650280e919422834641806112853286018802d0056327e0d381191122327642e89450b6d326e0a083ae99331de403f4c7f86f6324a62ec7a31045231e4da88c6863f2e2c40640038c6a20a2000c00300020c7c5104c598efa1f9a333c7790fcd00163be8c7e8003000c00280f313ea03a400083eb0cce31644fe4b8b97162392333c3eb02360d9c33383b1071a317264bcb8b128d000607481770006001407989f500020d441b389fd192a27e41c7886713420dac18089f10fe60d2c50882130b36285434c87ee871f250c62f4001805600b408c866711222174471802f000227f41bd8c9513f20e3c1924c95881a0d224f2c2130db90006015802d0232223c43389cf1126217c48a800080bf18c44134001886e017c4f2800113ba209c41286430c760aac48540058006001418fc36f063d0cd625b86da863f00b40158334800b017c0bb800113ba0c7c19580fd1112213444d8127000603a400283eb071a199c1a883489917208c428cbfb12c9199e017802d005604641948063865e2242002ca2100be05dc00089dd063e0cac07e8889109a226c09481271116214443f8931140a000c0748031005a322c1a88c930bc228342ce85b712862514433885d12b2273c4b3806313ca00144ee862b0bea199c2a480930a061e844154c9393ce277c2eb85d906960d240ca856b19230b240534c8f90be25a2646c949101a218c4e54bb39766273a645c02d00560464448885d11c60e5a643c32f12250c7e001802d005627d418f832d0666321a644c6350cda22562a78822866b046444a886313721fea197c9c511c50c7e001802d00560c7c1978335190f0464448885d11c60e42642c5df0bad320e5f58a09190319242eb4975938a25d263fc77f00fd0c7e001831e98fb25b444a431f86ae00c4016802b0232223c448886710ba23b44a2831e98f72ffc4124c798f2a209263bc4b70bb531d61d883a898e71e6c36b4c7190be26ca637c6d1104931b646b8899937a2262635c9b3136a2452030c867139e0182633c1950841308e413855b10490c7e18f83389217024c094887d022326fc44d400382ee03a40888c2301e6000c6338a0d12160fac3188827139e219c4a18c5297e72fa4470490b93fa27d44858c591441242e4fe8a0d17e61fec4d78867139e017c0008c6b024e226c426890b0c62209c41182b7081531ae51287fb13622174471802f17c52fce08d8bf3060227e4634c3d70751319e02f89e5000219840d688a5109222640938c61805e00b41808c610649315e5f887fa987f1e5c4114003984603cc4fa8003022203a462b842d08520fac017802d005630fc3fd8a210652238c42e88c5046627c4632c37d069130fe017802d187d315e6118111005e00b462b8a2118c71fc45128c6107920ca2630c8e910c6252462fc031005a316a62ec3a913f1) (ReplayFast.packedGroup 6 0x256c4d189d5129a17d42fb8823104e17042e282b70ab205f423380c3012621f44df889b1262361c2d7814d0a4a049c28183930e4a1fba6f2c36f14dd378e03680710c3d378642886689a8b25a4337437586ea3514539496b92da25aa6efc74b1011377601181411b012f565ea872c9bb337645394ddb877e20326eccd07152d375e0e782729bab0f246e74dd3939a21541904dd18f7a1cf26e7cca7101937364048dcb994e208a6e2c3c91a2319a44068bbb988e259a433c2ff0641205e5dd86271b962a7c43388230f1e02e405b87e5102e1f82433c9cf10ce26bc6dc80b701661fec1a887f515261ba43818a9714e609246e28d109b972eec3fa8bbb0fe22a8c37d8a929b931e544114dc7896e2a5a6e2c7fb1b870d8c5374dc1817202cc25b85e309dd36fe0d386689b7b03841924dbb8afa19926dcc7f1154536de1fb8c61067236d64ea88f1936a23c26d9c9d512f726d44bd4db181c230ce61985b09b5f0dcc3fd4bbb977601c403686250c92188a6d6c95512da23d26d5c94f138a268a6d4c59b093e120c6d1c5c1177216ba5ddca8717762a8c5378d3b1b1726c442ec85d128a351a647cc8f13652eee5438bbb1b4629bc2cd862701c2361c4a18867129a273c6cc8d8b14ed369e1d8880c9b472a1c3138da314dd218e19288e910c625246c34da5921a361a6d1c3510b3603846c389431292219c431894d11d2366453b837b06fa29fc5398da18fe21fcc5538a930792076c1944d9f81c229ba5ddc62701d22a1c2cd8a6f01c22eea6cec86312aa17126cdc8fb135d366607985c49b2f250c0798867129a17126c7cd8f0645365624185ae9b27166c2d74d91816e02cc1be8d049b1f23ec4704d8d8f26208a6c5ccc30691362631886649b0f166c2d84d45816e02cc1a883631a89361610c86e49b0708643704d818a3a18326bfc3f1180935f605b80b30e06092c539491993b610d4432c865123135ee28e860a9af31e4c6ba4d778f1e35d631888229ae7325c4074d7187ee0ce26b7c0b701660df41254d6d86a21fea6b5c0f31ad30fb419d4d678b3e16845d148ed91da27444474d658e9a202a6b1c3070fdd358619c8c7b98f623c26afc8231abb1e3c36d4d5b86a2356617f833c89a3171c26881169aaf0fac1a7484b937e212a5dac3f714fd2136426847f17692eae5d580929aab03cc2e34d53850e0a0421c4d5185fe0cea659c7330e5a149c2804c5b8f3632ca60dc0dd06452e260708c5a930b03a42ee485f86d20c041d98320902b217c3f88aa3171229fc3fa8a93102a26143748a96930b1fc455183690fea2a4c54d87010e061bec5418a73153e306c3fa8a930d3602e405b89cf130a204441987e1151e1e3c41188250c620fdc5438b8514ed26164e78985017202dc3f387e50e8e1e3c3968825049a0fac1f883a714f5205642f87f115461fd440a8a929a9b084c1a74b8990be1fd454987f115462e2440ac815103634a2437c86f00d534a605c80b70df634a25c4ca9b1712217a68ac6270d252e2668a87f515261fc45518d51171235326a8c0b701661c0c3748a73152e341c53b8d4f86b21fea6a6c0b7016a35346a7845d106a1e4c54f4d4f8f1e02e405b84430f261f9454f4d4d939e34e61f588249a2b1fd4549869b0fe22a8c05b80b508b2114c4098837106a0d445478a9f0e921e4c3fd89af10ce26144e7872b104613cc313862b1a712e9e05b80b506a20d64229840d14ed217e5d38a8f1a2a2a9c05c80b70166026404b885f0fe62a8c6a08a7f1a9a1fec1a8835906da29dc539824b1a0e1b0c54b87bf0dde1f8454f4d4d953602e405b8099012e01c403789af1362219c42e89cf1386202440687470e960ec41df8a9f14f61f843c7882510460fac313862b074e2a2c1398605004a14726a5cd1f101935263c787e09a8b0924688c21314ed217e5538a9b017202dc038806f15261e2c3a68d4515461ff43f38a9f1012271c42f89471a22178c5438a6f1a8f166c69a4d458ff21fda5d3caa7174e1ff45518a6f06de1fec54d89b11a5e21743a589c31a872a7c41f8d1b14fd35061b48d3f8ff634f64d8885d1386346a69bcd371a770dbc3fd4d398c0a2a2a69bc9b110ba251469ac0e10b6134ce1948d3183a61b22697c9b11a2721744e1880899cb0fac1d34ba7816e2e9c55187f31a252e9e68a80b9016a1a4c3138ce51a5e2a1c2ef8ba7150534be6728d15017202d434986270166166c5d38a8314de0dbc07087fb135e26c4433885d129a25142e085b3093234b623c84ea974f02e405b80b30e0e1c3454f8a730fca1f9c3c786c31046092c4e78351183521264248ba69a4b0fac1d884589a43127c2e04d15954e01c403686250d0634545518d211506177c5438a6f0b3634925c6cb8d128d34ae1a883b108ba29fa692ca9b154e02e405b8d250e8e1d2c694c7e7153d339605b8a9319ca349e37d8a9e9a4b20240708d23939630b42d84d21817202dc05987070e1a1c0454f8a7315261f9c3a386c3049620241a88d1f938e347642f89b30ff53456038806d1a29346e1e4880c9a330c0468bc0e10645345605b87f10fe61ff43128d13952633942f28a9f1a231bf4541499781261e9c4418961132d343e12982590bee17d4090812509fe13e45d1492f937a24ba1f2c4730a6612521f1c3e500f20f8a686c6990d362dac3d48b709a17))) (q (q (ReplayFast.packedGroup 6 0x8860248220843b012410e40e78072124201ac03501cd0be605b82f883db00dc0f642238092088a10fc049043d125601c8494892f00e424b41eb806e07aa0f4c03703d1079e01b81e69c6b02d471a40cf806a033a6ffc5331bfd0f9601c83e4908f1a6435186a50026077c42389bd11613a460d3836708693a3e0b586251d1b01f41f44bf5897e1b924d1c9c513462fd2745c56f0ac21f92744c7df0ac61f9a743c5170f661cf2742c3571779262e4cf898a9387270c3fd4e83896e1772740c2c7074d39fe20388249cfb07941254e7b983a35d273ccbfb1b1939de09f83a891cb26d44724987938a261a43ec15908ad21c6733879f012621f44df887110121d543a9806a9ceb122c23b49c3938626c2739c183075139c60c783a89cdf163c3494e6d8ed21dac03f4e6b84ce0e9a43dc87b012539a614982729ccf0f3c4064e65856e0ad419c4e638812398631b88269cbf03741e7832290ef01ac4b088769cbb18ec2d185c09cb71d2c405468b8d161f9a72cc7df0a7a1f9272bc18908b53956623894e9ca736346538dde9ca306c422c484b9096004a491c9ad1245393e15482a70671390e13683a6997b074c721495187620e9a0adc9b512a21712072c78f104232f2067c0cf02b6039265eccbd0b9139360e681ea9c97073c1d34e498f1e391e24c86da9c8b329c40549c3938a270c4054e438e8e1b22720c5e3100938fe3158e3d8f36208a71dc26f074d38e625785d89c6f062c1d44e35830605640da4e33833219b2718c1af027e065a717c159075138b63b287670fed38ae41f85910fc932661d783a702ba2eba3c3c77b19311e163c2807d0f0d249e4de89269c53084c1a34e27842633f2712c30708020e6a711cb9d104a38861f88ae0883b08641a7441b883a028420d4e1f8ff6366c2e44e1d938e25a44068e1b82a619a270cc4091c2f19144134c2195a22d5c57f82d918413856260855f0ada1f82709c41917a1384616382729c1f186430d807e847f08fc27843e180f601f41f04e0d960a0ee458c4e0b8a7a164a704c35b060e0fb419c4e0793461fba648c049192136562ce8d949c0b0c0417f8ade9c0706442ee4dab8d321a6c5b34d639ac636ac6cc487b937a21ea6ffc4730a39371e3f78dab0b81341e24c8d069b43024c07c8881132a22326a1c3010641341e07485c6939f04346c34393995235d2038c74d101101b61c98a97102e01b403887f10fe6189454989cf10721b9c54f49cf8fe62a4c05c80b50d2a17943758a82872701b403883930fe218921c9c0b9016627ac03883931506179427784f109621fcc24a4393884e273c1c98611154e166c2dc80b9016e01bc517809900e2132c68387a9153e26cc5c6c7571719251e4da89469a0f1b6c26085190e7a1fcc3c688390fc9339e3ab859b171b120c5c685ae939f205403680710fe2339c4e788390c49339e40b80b9016a01b40388e04976b1d2c3188ca91b19273e54d87f1154e2a7c3a5807100da1894404883d138229fc4e88793139e20941fb8a771b2229cc37f89b38fe62a4a4bbc9b512ed204e4aa896d13b2208a213c42715461fc44094893936a224a409c813084e2a8c543806d00e217843124813902e2a1c2138aa30bae03a44098a77154e02e405a806d00e2189434a883d14fe0fdc17f8d1b06a637fa409caa7084e2a8c40b88130cc2339c41e8a6f14fe0f2407083671a36271c4da88e5065236840e98d6f14e5204e03680710c49109e543806d00e2204c5da84270c4a205c05c80b7016a02cc4d986950bbe2a0c53786f50e1a36bc54b8a731a0e29fa4d9cdc7153e20fc53f8daf14dd109e7018351154e371c54f80b9016e02d40368071136226cc4e289b513862754404880d0e8e0ec43128d4308ba1f8c53f878f084e2092701c7fb154e380c03680710c4a350e4d889c51386371c6a14e03954e371c54f80b9016e1fec700c9b1138a270c6e1ce0310112ed65538dc7153e29dc7008dc3176a1fea702c6950c492ed605c80b7016a26c44d989c5136a270c4ea8809101a1d1c1d887e30f1e2ed44124dc39b8629da701c7470fcd380653b8aa71b8e2a7c05c80b700da01c47008625107e29fc1fb87fb136226cc4e289b51386275440488250e8e3522700cdc7153e01b4038835f0c4a20fc53f4dff938e23c419d481390262a1a65fc78f197d23de48d88f69027371c54f80b9016e204c40c87e69b03008c0688d809a4b34944124bb587d611645da4dfd88020cea6fdc6ef152d37e607085b69b8f371c4098dc70fea2064694cd291525371e6e3806d00e218946fbc5df0e0e2a0a6fac023097a041c2ee4df38eae20226f3c78f0e7d378e24185b69b8f1c1c6e38a828727205c05c80b500da01c41c98de71526187c31186951066378c54f86fb154537c624c85d49bdf076c1924ded981e208a5ffc7ef10462ffc4d24deb817202dc3a3874d0fc21ea454d4de9841a1b726f3c06d00e21fd43114dc7817202cc3778dc709dd26764cf899c9bc720bc34a4cb7996e16ba1c9c81700da01c46f186610d060e4c5438ce70bbe2a8c3118a830e0230963fa8a9292932524612832297930fc4412439380da01c41c98aa30fe2188a4a6c795093e2516600882287272a2c31d839291370cec5e4833890ff21fc04943939516168c51580a91bca1fec4d889b3135e27144da89d1128a) (ReplayFast.packedGroup 6 0x3aac6b68eac9e172754784cc711e0f34ec5544f0581c22aa2781c405104d3c0654a8a5917553bfe3868b269dfb133433245a98b5224ea77dc1a90cdd07de0fb81f317213be62bc86649def0eec0ec83208b5716ac2d4812317213b862cd89d513b2251c4b18ee1115932ae65589ae9deb296c74e4bff8d421e6c5ff4ef393a6208a778c56d09813bbe6cc8af09ddb157c2c94eeb880a100c5d54ee981d20d22773c12517453b96425888901f13b8e05880ad0cd92a2e545801f003600744b04ee192d6170476886649dbf121c00989249da311ac2a585b10b5e036c26685291da13b76180893a9db72b3c5a68ed986da1fea76bc91b17a6343c3964ed5909e2272769c6990d3e3b02768c4871242249c42486a509513b3e2018da09d9b222c43f4ecb8fe22b72764ca4b1d8f24ec4e94ec58fe22d6a75fc69f0d3a1a6402185af1b0e120c06d8ebe9d8706a442c88a8926b06a4281893511513b0602185511d7f12a4009892c9d7b1fc45a04ebb890a16ba75cc6991275218e07088629d6f22940d44eb58b3a1994334888510ea22a40d4814b02a217dc2d88eb3928e25725f9c3f117e6277a758cac70e062c02757c111171d3ab64f98a7310461e3c37d8ad91d5a25a44a388ad0d5e16ba756c6650cd215cc0cc87dd08ae0f7c0024eab936226e460c891f127625ac2d885f70bea1a7434f8665017e15245c84ea99262140a753c59d0b893a961b4836d15913a8e1b683591589277e1d989de9d433a7c5a1863b16693a7e315863116653a7618383389d3715842b584ee9d332b2437f8b1a9d2f09bc64c4e9594422d645328aa116ea2b04334866503460674749c57b0aee2eaa710caef0e9a2baa705c2c705960742703c2170dc931a65798a4b161129ae736873c94cf012c02385d88217064c0854a63955a292c5554a5f820e1762527ca57149d296e1f8840115c1295e4138a4b1c41294e5258af11b1a2bba527caf718c22b7a51fca3f16de1d345b04a4b8802209a32cc0a10cb9195e32c80a30cad291e04f809b0cb9290e0c9810891e71bfc3848b62839307244794a3f8e961d5c5af4a3b956a03cc5734a3782060d22519c28d0e7d28be1df875713c628b65c5880a9417012c02486e48b7f16fc19e49eb8e7a27143c649bf839a26fa4f1c1db17c5277e180836503b60c824e8c51908ed271639e82930e890dc60d38371087126fe14781e6804f287c01349ad940e26b24d5c9ff135526a64fb89a8934f289c4d349a5941e26924d0ca231341267e50d899e932b280c4ca499193de26424c0ca17130125c6509897092df27cc4b7496d93f625b24b0ca0b12c126f62068c68814f27ac053495f93d6257a4adc9e912b5011601980448077278401d490f8052243a4dac0371c150156019805480af00cc02b405181560142029c0ab00a5014601e805080a700f402940a793c6029a00fc01f014d007600e80a68037006c053402794c6009a4d6ca4b004d26ae5218026935328ec01349a794d6009a4d2ca53004d26865338026933f297c0134995948e009a4c8ca33004d260652d802692e3295c013496f946e009a4b6ca3f004d2586527802692bf28bc013495b945a009a04ec09d004d026e04d80268097012c01340498092009a022c045004d00ee01d8026921f277c013409f813e009a023c047004d01ae487806a8027243c009409392c2024a42bc96110ad24de4b0893690eb265443a4859932a2162429c99510a524d64ca893491bb265446e484f935a213a4acc9ad130122d64d688b4911726b4445486d935a21b2355c9bf0d5525564df8990926326fc49848cd937e2332459c9bf116524264de8908919726f446548b9937a22e2456c9b5115924ee4e28e068a5f2714297446f938a11ba0abc9c502ad247e4e2895a91fb271447e48ab93a222aa15cc9d1057122064e88880923727444ac48839236220a065c91b0195241648d8904912f246c44b488792da221a48ec96d12bd23564b689548393267c0e447ef93561fba457c9a90fdd22b64d287ee915726843f748a3934e1fba355c96f0d5522864b886aa8a5f24ec297446f923a11ba443c91f08dd0ae646a82b8839322b40e44883915e0722440c8ab0391055e450815690f3228c0ab40cb910e032a049c883012521d6440809280d721e4035487390e601aa42cc87500d5004e42c801290af215c009485390a6004a427c84f002533d600f8cf499e7007c6794bc580822f12726c7fb16b138560258e149beb007c6fa4847805e211a639c6a118e5384e0258e1299f71c2467d489586b2225207dc03f01f50b7e05782de85bb02bc16e42e1815e0b820d4c0ad035106b605681ac835702b40d542db815e0b6a0efc02f03bd03f601f80fc81f300fc07c42038082080a100c0410401081e0208206894f010c25344ab808612aa254c0430951121e018848697bf00c45ef457f816215fa028c02b00a11606058858080a700ac0294e0b851e393267bc0b91c1533b601c8cf697a300e4676459981721662264c04b0991130602584c0898b012c26244c78096131a261c04b0985124e01c84928b2702e42c945978172165a2cac0b90b290bde05b82f685eb02dc17a42fb816e0bea17ec0b705f906ce05a81b280ab011402a4057808a015a0dac0b5036912460258bd0820f011c0834109808e0422085c0470215)) (q (ReplayFast.packedGroup 6 0x1fc47b7c36d1edb0dac56046af843212fc79645798b363ba42e2452f890616ca27ac7f1060217bc27a84250a5e3dbc35787fb136226dc4d789b9065e21845fd896b07223cd477b832501b603843818f6b1eda3b1420284031eb218d43188f4d10f6004443488a511ae21bc0d4866f0af215ec02882df046607bc0fb87f5166e3dce5ae8f7197ce2c9a7accf59035219a2762c3010ff626c4197832501c2036c77b8f35072226e44b589af17f626dc43088fd104a209c31b86351d8a3d3443d8b8f10d2229446b886f022206a4094866f074215e42bd81bf00a20b7c1194ec585560ac415a8233074204a4386889d10da0142357cf79080a10042018aa314463dbc7ba8f7710461e3c3578c5d0f2e1e7c5b58b7516e21d9c39e8511185e207c30b80351d891abe7b78f770fea1d642f78f7311c223a4616896b18222a845328b8f022221fc51083011ee23dec03283bb0d5e167c2d08129109e3df6128839e8d5f16cc35788aa9ef721ec49e8f650e0a199403388f30b013dde3ac8aa114ca2a8c5118a210602189c31a86311ee623844748c11185a31f45608f7b04f20eec5d886090c0a046c1cf825316e21444617881f0dfe3dda7bdc0e110fe222c7b28f0f0346168407e81149ee70c047b94f799ede3dd4412805f167e1e3c3ac87050dda2cbc19a8b6a9eef1d9c5ba4f75860227544728f73864a3dc60708ac09edf17bc01781db03aa07643ac87fb136226bc4dc832f17f625ac79a8f6b1eda3d4c7b48821080a100c7ab8f4d8ff626c460c8f4c9edb1fd452a4f698ff626bc5fd88270c6a18dc41289b1065e3cd447e8c1903aa00bc1808f689ed71fd45484f699ea23da42cf85af08ca24ea7b4c853109e227c43f81291ed11d663fa8b628a5f0c0456d87fb13620cbc2978f05064914be3fa8ad3146a27c453885ef0a5e075c7a987590c6e18d44108f5a9ed30ac41d04f5b83ae1fec4d8832f1e6a23f41808f511ed20c747ad4f698ff626c460c8c331ecf16dc785848510dd3d8e1d8811b07351d6653889f1146a1fec4d8852f0fea2b4c0eb8f53065e3cd44dc896b135e2fec60c84250602209c1f58405080619a47ac81990352038419183b108b23d8c40f8f650f2e1e7c3ac4f6590f621bc24285b69ec728d44f989f114e629c45d8866505e23a4c56c4f538ff626c41978f35135e2fec60c8823104a18dc31a84031e9b21ec43f886f08fa3d4442744f58fe213d47a68b1d0e063d4a7b0c3251eab03845574f518b42036c619447d8b3e11f42d74f4d86020fc41d988dd0fe23d346a1885513761fec5604f4d8bde1fc427a8f5107e220941d98f550c6a18dc18081db0fea2d8c52a8a910ff63d344d84f5d860229945508f5d11c22e7c608833b1d9a030c1cd4f5d86023cd419180db14ca2a847668f5d11dd3b3619d8e651d9a03ea7afcac114da28c43fd89b11ebb23f47adc39b12160e627aacf510602209c202840307e22c7453e8a410ff626c44dc832f12d63cd43348f591eaa06a27acc8a510f63d5e44286649eab038419281db1ea71fd458a4f5193aa31c47a887fb16393d464ea88e513b621941f883b3086608bc6a14f4f9e72097227ac3010bde29c451a8adb15920fc41d984f50ff6209441389b10c6e18d47a6c32f11fa3cd4191839b0732036c4854f4b8f2a2c5a7a4c12917ca09727a3cb610f262d7a7a2cb190f262c6a7a1c69b16753d061bd8aaa9e7f05dc19d4f3d845e1f3279dc5e309e13ce62cf86a7115923760708e91190e0c8a132c2650e7d13d64ed886513aa23941d983f1146a27c453885ef1a86237429784f49e63166c2e248dd8766067c21a475995ae1d9c56c452f83ba3aaa27ac9d511ca3cd44ed886513a623f418083f107663cc4219839b0732350c1918091017e06ec094889d113e22d442788dd10b2077c23f82dd09ea1d642bd852e9e6f166c4564f3586020ef4799c0e306453cc64ed886513a623f44ea88e506020fc41d9839b07320c8c21980bf02520a947574f2f83121162796c01f00360122795c72d0a4e1cca794c111119a09741cf8f27817e04a2762c81917621cf439f86010a2e1464146826104ca282c00d8cd501a5242e158890a97e72fcc5ad8ec51e4b2d6456887030fea2d42791c6a30d4a2e4278ec4b71e1b1ea436d4ec597e63b126b6c90513b52fce6b68bf31e1a18ac78e4f218fea2d1278fc36d1def0c0477b4f0d9ada0db43fd89b1135e26e45fd896b1e1a3c763818b451e371fd45a74f0d904e0fc420184051dc6208c48f8c19060216741c68eb5127617d42d785b10cd2002c04587250a4a038c49a4bf39e1a2d3c5bc862b17e6209c1c68ac297e718ac2ce8a2514d20c044ea89d313b2251c456891f12d634d42fa85f7024204940918bf31e231fcc5b24f0d9e1a3c443158f129e331e545ce4f1783aa07646b34f15981a277a788cf111e271fc45a64f11904e1fc4560838d8b3a0c041b580e11a6a250c4a5891b10aa17dc1c683229e1f0dac615c0e1185634d2786c30113aa274c4ec8947123e25ac3fa87f116c628845328b4d0b3a18ac4568d350bee17d4090812502462fce2368bf30d361a7c4258013114e24e40d4866b0a4615242814f0b8b3e16844244ead9b762afa6b6c30115ba2b3c3f88adb1e1635b4755c7f515a535b6315882707e22b24201840507d6167451a89f114e2) (ReplayFast.packedGroup 6 0x2adc7ee8ab4926b148c1b58ab70a460dac1b288f909ea376c4e389c11396246c5fd896b156a18ac411862b128e1014180859d115a17d42fb85550e4a11b409085af0cd2199429489348a4723e418084f5077e148c5688a7113e228d4567862b1fba376c2028403138e2704472891b17f6350c19188231e4f167406d88ad0bea06f47eb452389ea148c7d48ddb138e31c4726452391f2148c27a4eb790f6054475b452386020efc2918fdd149a2a246ed89c118222fec1cc8825104e308c15886371e4d3f763158fbe9fb3329c4134cdb9bb6271c4e08c7117f61fec66d88268a473e4c1f88403080a0c041df8ddb138e27044e588e512362fec4b583911a863cd477b832313c6075406d80e11fb218ac2ce88230bea22b42aa872508da148c514c503127201ac51480128a470174291866b0352229443d8fdb8fe629527ecc7f316893f5e2aa846d17213f560bb80c302513ede0bc8fb69fa7239447f4fd1803a25ba7e7c01d13413f3644a89f49f97272c4b586688b4f02f42d385c49f932ea47ab8b8e9f8f0bc43f34fc58f362daa000c02d0056000408b4fc191d231f408b4fb387e2100c2028fb29f7b07545d14fbb8b4e030c2e24fb38ff626c41978ef717522e3c31a8fb29f6f0c0477b832310b202fc44f81289f6727544b488a71f662e3a61acc351e3d3ece44281a90cd93dbe0b9866891f313d447c8f6f15a23edc7dd8fb31f793efe7dc88269f7b3efc4138fbd13a93efe18083bf02f63efc1cd4fbb9f6e2b447dd8fb31f823f0e7dc88249f830c041df82b107323efe47f8fbd91ca278c7d64fbb95a22a3452885ef1f663eea393c301138e270447288ad18220e6c1cc81c70e4e097403281d90252036c1934fbb9e4e308c7dccf9513a53c9e1df8875113e3c9c6ed4c1398262382793c301138e27044728c111e4e0e6a7dbcad106020efc5ac836d1c9a26c44d78c4711fa2fec4058399104a1d1c38e824d0f1e1cfc5aa4f9d8e4e09727b7cddb13822fec41386350c6e20941df830118220e64158839b139625ac4e388e5128e17bc6298f911ede29c451a8875171e227c09480e3064e16c40dd8f889edf251c7c888270c6a18dc41282b111ca17bc1808f6f06d629b45188f9c9f6b038c1934f9d90ea2e3c44f8fb49edf251c7c888270c6e209415888e50602350c79a8ef7064607547ce4f078c6a18dc6ed89c718e23dbc7838ada9edf17bc7b74f2786023cd479383229edf376c4e388e5128e0c041df8c531ede0db45328aa1171e04447c88fb58252038c7d5c3270b6207547c44f918b42036c2d84f6f9bb6271c4a38c53139625ac4e08bfb18e2239418083bf0ff6350c79a8ef70646299455081d501b63e4247cc4f51ede23e45688fab1f670dac55b4fb18c8617127d7c0e11f4e0c8a7d6c7f316a13eae5688fa98fe62d444f18fa790aa27346ed4bfd8c862ff27d1c5590b813e863218c0118b923e61f88403080210141df8ddb138e27044e5894711ca2fec4b58fa11f460dde51a89f114e21fe41808f5710f62e3c47c837701c234d41938f8903ae3e963f98ad29f470c0478283229f433e841b583511bb6272c4b589c117f6271c47283f10806101418083bf1eae29b4518887b114a1fcc55c81db0e0a0c9c55880e3035219a43188e4115653e866ed89cb12d627045fd89c711ca251c201840506020efc1c88d431e6a3bdc19181d501b63e760708f9c9f3f1fcc55c4f9d94da28c47c84f6f9ede3c2656d8ddb1e12271a7b7cf6f16b23e6e1b68f998ff63e5e4d88f95988e376a7b7cf6f1f25153e33488230cca06642a7845708b621ec14b88a507ce05240d44f939bb6272c4b589c117f6271c63888e5128e100c2028301077e350c79a8ef707220c8c0ea80db0ff629945508f919f0e3d5e31a8f5688fb21ec5c7847d1f1230ca23ec0df01b221bc23e884a9f1f12dc3724f818d3e1a744254f538c623cc227ac4f516b61fc47924e3396a61e6c5aa4bf396ae1e4c5aa44f586022fcc27a8add15860dac7198b1f07e23de2719cf5316f23e047194f8d9a6a3e262cf85a1109538ce070830106d617bc7a98b791c660c8c4748c7d11c22fec6088aa514d23e241cd839900be209c412817b05622d043138635171e04447c58ce3022a2cc407485e30bad3e2e0bd81a3025216847874f8986d62a9c513838907d6100457a837b0fe60d1c1a48b6501d204540cc845708b60a5c15e83e70dda05ac0ae8b6d0c16182410c81930ace3cb2719cf8107760ef41d880e106d628945528a6906020c9447388e111d221845fd8c2d12d61fcc5b28e3300be209c4128b410c6e18d43c78f650f4a0aac15a8b6d0466013c19a8b309c6728945528a6907d61014200840315ea3d941bd8635110a38cc22b4f8790f621fc427847d10dd3d4e070836b144a2a9453483010bde0e2469d89b1135e26e4197870317f625ac79a8ef706460c945b283b1076607547b48b1f1ea60fac20284030f1e20847a6866918ba1e7c3cb819916da2dcc5bb845905e20bac3b2873f0dba3e160e782709d9f10147674f8380be27544a38d869f03076c7884bf791de274c19d882701d22fda7bfcf6910bd3dee3fd89b1065e3bdc79a89b912d626bc5fd81d51ed23d4c202840310423d6227ac4f517e53de61d988dc9eeb25246c344f58fe213d47ba8adb1eef0dbc5544f7589ea)))) (q (q (q (ReplayFast.packedGroup 6 0xfc420184051eb13c9e6ed89cb12d63b8c4e08bfb10460c041df89c711ca3fac48d8c11080610144f18be306463bdc0ea8fdb1e4e0efc18088e50646038c4118301077e23947f58403080a036c7f78fd71e523ce44254fef8f2e1fcc5b04faf877e0c041b58fae9fcb271c4728d169f6f2f8c7db8fe49fdb16942e04feb805a00bc1934fe99bb62eec3324fe781623a4a7f2c39f03aa09727b4c3671ed13ece0448ecb011213d43f88fb3163e0fc41b28f6915853ece41d8f9396ee1fcc37f8b649f1712647bfc59b0b813dee3738b6c9edb3e2449d4f5f88d612a27aec5e3172d3d6e48d89649e4b0dac60d8ef717513bee1f888269d8b157c2cb4d458aca147266dcd450c0902260448ec515b63db45ac8adb077e0c047c98cdb1bb627046088bfb07360e644128efb104d3b167628f0786da3dda77dc2b11e0d3b167cc8089811213d47628adb1eda3bea787c0e31b0d3bee27a80891d8a3bec5bc47598d321d6277dcadb06022b044ea88e501c20c940ed87589d8b27546388ec51db22b72762c9d518e23b643fd8ea5106a3aae56c86fb1d553ad65b8869b16c53a8e1f883b31d213a5609085f69a8b063c3054d37835233ee43a88a899b3086c3724c8f81d2045a61ac4f30e79242e10a8346811302247928b5a88fb0c04191839b0732036c0bd890a871b1c245ab4089860213d423e8089104e208c202840307e20e3456e8a71146a2b3c56d8ac90b3a20d456c8d8d0f2e3f5c4988d37191d0e3661a8827071a3a5261ac82707e2100c2028823060230d45bc8b4d14ca2a8458e883516ea36343cb8fd71262323e2ce8eb512d2259c4a388ad123e16bc2fa84650a4a140a61aced91ebe26e44b58ee2811318ac31b8635141229345448acf169e2d340448c351db23f8c76289b908060fc44b58875162222a441a81a916963a4c3374c69919a097223ec5ef09ea0e24647847d149631a45628a751d2a3d7a23ec3010c6e18d4318847d14e227c451a8adb158a3a8c3fd8401173a3d444d889af18320cbc5cf8ecd1d3a39940708d35171e0c940dc8f8888fb33641b586350c6e17bc18080e11a8a02245bc8a2114ca2bcc2008cfb1739022631a863708fa100c0444cd99ef618c431a86370bde0c0466c8b7914422994579840106aa2e747ae83b3077a0eec58e883516ea1e6443d8e93114a06a43378969128e23c47c88ecc99b30c047f18ed9135e2e7c66c8ec5007e01041a08a389d8b0db476c89b1065e0e5c7bf8ec499b30db476c89b1065e0e5c4dc896b18e218d431b840108060fc452d8af5147220d443d8fb315e222942bd8efa991f17bc18084f5191e3364413840508060fc474a8add14e227c451a8adb15920dbc69d80e1106a26c44dc8ad9065e25ac79a83230cca0eec7494e9586d6209c1f88403080a208c18080e11a8a3d6c5bc8a2114ca2c7441a8b750f2e3f5c0888e950776076477b8f0f11c216847c48c1104a20e7c03281289d2b2994510836b01c23a544b4894711ca3e347bec1d506493d6e1b580e11a8a34ec23e89b912d63d5a66cc5ef060218dc31a8cd915ba29c44f88a3515b60dbc69d80e1136226dc60c832f133a16dc79a8323064a0ecc1dd8ac9106a2b647be88251eb63aaa7bec6350c6e100c4108fd710f63a4c5d488d70a5a0b6c3e64c1b86020ef460d4cd986d618d431b85ef060203846a28cd9104a02245bc8a2114ca33ee7b48b1d106a2dd43cc8cfb128e23947c88ef71e6a0c940ea8f869ed30c047bc4cfb8c4e17bc1b580e11a8a02245108a231546299447f86370c6a2e3c67d878f06021e543c98b711ed205241de87751fbe0e627b4cb7114ca0dac0708d45171e04444b488ff144217bc1808e930cde3da41928f8b11d20e84616824d1eca1cfc3b68b629ed32334088830103b6075412e8f891f1a0e844a181291156003c355408981c20dac31a8637060234ec23e89b101120cbc7b483249a8b02c405680ab0cde0464449896899b30fc420186350c6e11f45bc8b1d106a2dd431386370c6a100c23e8631167e0e2466c4cfb860209e41dd81d917623c3c3048f8902363df266ccd45020a33ec66c8aa314461bcc5b586db1b061b8416585691e59351667d85dc88fb03841b583011a7630d44d889b918320cbc63e8397064a075423e803f007a045a647caa909ea35147f28aa1191e3b8a7f2cf5f15813f7e126873e9ebf209c1f88403080a0db461a8fe31db226c44dc832f12d60e5c7ac86690cca29a452081a9106a229c530857b1751351627a8d45104a3d7c7bdc0b1015a2a843378c8f991e3b626a2cfdf1fce02c40568d44846308c41934f5f9fca18d431b85ef06022b044f68a3106da3d4476283b31ebd3b161b68f7b1d893f7e7f38fe51fbd3f9e6388ed915813f965608fe386da1fec5e58f349fbf25a47ef8ac1186b0db461a4fe19d263bea7efcfdf006200b451085b706da30a41cb4fdf94620fc420186350c6e21ec45281a90cde3a4c5618aaf106a2afa7ebc40508062e3a6fec3071bf93ea64138403080a203440486651eae0f042958baa926b0e641ce830f025123e629885928a9f0ee40d384348a47043433444f789ee17d227ac8f9071213d44038523126a2b445388a35159e3f746ed83eb080a100c1f889c71382272c564894717f625ac31583510b3a34d42a749358a4623e427a836b126a) (ReplayFast.packedGroup 6 0x18ec59b4bf987e20fac459830101123ca45118aa316f22c744198bf9076230bc30c858f0efa1a3434b8627089a1f8c560878f18a209425fcc8331546288c560836b01c21fd45fc8b630c22206470781db169a0bc4192859d08b2238434488ab1a1a1f8a794c30106da3ca41d88bcb15863e6e180836d07622f2c3818f9a9f3f163c34b4f2986da0c04794870317962b0c7cdc7f515713ca61b683f1080210141808661077a3ca45348a251586038476c89b1137230641978c7d133b0c940ea899c9e9f208c62e878f16da1b6c3ee86c90b22163c79ec47101cd26760708f511a8e30cc7c4899c9e530fc438183eb1066205c3fa8b1514262fe440c8e0f05e2116434487e697f320cc40b881f000a06c45fc4f0985e2116277bc59d0bed3aae17887e297f311643ed8696933b222445380fd035a0452459c0891d56071c56c899d116528be5f68398916728d44f88a71077e0c044598adb17f2209c7fb882518461e4c51789c7138223946088399073605ec43a8093171e227c4698bed064e3ed406d81290b3a22b47c08fa4945f0efc5174bf9877e274c6238a2f90161d5c7d248b3946a29c41df83011f7e376c4e389c111ca30445fd839907363fdc611817b171e22cc7bb8a2e9797038469d8bcb06452fb60dd827d04b928be37d8321037609f40ef499d88020fc45628ac91e1240442f08aa9159a25166ed89c7128e351a24ec797093a2512393c37b100916ae0de81de89ef03a4232c59b0b8a366c3fd41c79d5602247cd846509ee16ac0e346ab97da27020e3cf290dfe0efc1808fdb1bb6271c4e0894718222fec1cc839b1fee2094611817b0f261e543938b8f0b3a22b40e38fab0d5520c607081168b57119427b86ff0b56208420183bf060228bc5fc8fdb202e376c4e389c9138223944ce8c1117f63cd45f183231dee075406d8f4f1e7a1d6c3a58eeb0c7e20c27a7c947080610144428f8689ef119427b8a9d143a29847a7836b157d3d3e1df83011bb6271c4e088e518222fec5f183231dee0e641cd88251846075406d817b056221fc049884f11a63d3a767c8ff13aa3b3a27bca9d143a298480985e10bca2afc59e8b2d2006271c6ed446589ee17842f28f9f1f7e0c041df900b1bb6271c4e088e517f6094451884651565402e0568a6d20162a027e0c02d005632841c88fc113d9255e44b89569f3f0efc1808abf167a2cb412880e10b36238447488fb185a170426785b289ef13dc7df4f298dfe405a27bd0150dfe13dc2d5c36b1f3d13de2018405077e0c045178fdb17f2405c6ed89c713822394608891b17f62f8c1918ef7104636340ea8797171e233412e839f029a02fc5d48f29109616ac27b50178fe62a4280acfbf202710041f88af1163640461bd883d1009403e14b82f6a0170384128806319c53b3e1cc871d104911967d3859b0802208c6c687950f2e11946ed80db138e3b3c0ad4f9b9d56402c7cd500d93aa258c798500b877e0c047d3870904a22b027cdcf9b16e911967eb83bf06020c9c0ea81db1bb6271c4a388ad0b6a11943554f939382246c2fa4ecb920a2732755ceab1f263b2a804c5b3200f30b44574d1786ce345a802d005171d191e070852e871f0e3c32350059f0222aa801c04f0b3603841b58301128e224c47288ad0b66045c1928c1b1dee120423280ed1f79400623a856509813e4e75587f11f253ffe2ce8bfe9fc31fc45bb4eab9fc22b747558ada9ffb1bec5694ffb8ca2193c7964ff981c2338a7fbc4030f071e6441247818f021e0a40bcff7016a02e440b86969fef02d405c86949fdf010c01f85c69fd71e4c4124fe19fd63fbc7f04ff580d625027dac301077a3ed27f5cb751fd62dda7f9c70d16593fc61b6836516393fbe3fa88f29fd71c0c3fa8b609bdf03846f74b978bbe2e5a7f0cb790e122dda7e5c75b10113ede1e1880c87830f047d9c75d1015273e4b18947139e3cc2291c82313aa27644a3896312d6361c2918f30977719945dd88089eb31e3c60f4cfb8512202a634c755101530865dd866a89eb3f2c6ed449b90da21ca1bbc49b1fd902f605e80fa846333ec0d540898462022427a837716b60efc56883011f4e094455b483190ee234c1df83011f6d0dde5688a8d14a20c041c48831105a2c4c5ab83f107660d9461089151226244447288fd17f63bdc6a1839b0732209c611882503aa05ec1588b8f0f2631a2118c08906023ecc40383bf046229c451a8ddb138e27044e5894711ca30445fd896b06ee3f741cd8399104e308c412817b0562189c5c78111159e046c304860d0a6a18940a48f9102510dde18084050802100c1f88aa901c20ddc1914f27988e23ba118cfb3011213d41188fdd077e3ebc7df86370c6a376c4e08bfb104a28c4536872786022704608839905620e6c4e388e51fd6024c43a8b8f11a6227c39385a11f1204a40ea8fb484630efc18083f10462376c4e388e5155e09461b58d16846320ec1188faf14da28c43158abf06020efc6ed89c711ca3fac4e08c11128e18d420184051fae21fc0888f2701b6038c094839f1eb209447c4884f115a3eae23285ae9eb30c046ed83bf080a038c31a840310ea22a44e388e51fd6272c4b583f11fc13c9e7f58faa97172e2c19142319f5e3c9c1188a610dfe3f6a118cddb139625ac77189c117f60c041df89c711ca3d6407182309eb3)) (q (ReplayFast.packedGroup 6 0x6400b8077002a1b6c36e8335096a087415e851d0142103c1618e2b0cba0ebc3128605028942be3cf887aa137006400b801512de1c0c84d50ad90d2038402850ab88120cec0bf8826a0e702fc0935067827e1822812cfab171d3ece1e68fb29b371024077833a920f1bbc4c043d18ff6366c2e342b9857227dc01c80330032005c00a8037204a0bcc1e88a0f120e26542c882451c5613ac16586d904450f461ac82ff13d2278401487fb136226bc4dc8c4717f62e7c4b5880d1012399c7318f57079a1d1c1e88a130ebe41ca812c3590032005c00a80270df6284c50dc039006e1b243a39076920f0d643fd89b1188e20243a383d109ab1c0450943d1807200dc36442b993ee0d6417f8f6d0712109400c8017002a269c1eb8991204a287c41a80e12156286c3088a0f1a762f2c61989b1135e26e460c832f17f631f44b585b7064a398c7ab82870572241c49e83d100ce054c337811909aa160250dc0e10032005c00a881f0fea1d9c5098a1b0d3642a42cd89ad007200cc00c8017002a1c043749067132942ae0708019002e00544b0859d0fea284c358881f0ece286c34d90a9915e1fbc61688550b661af419246b1802a006400b89610b3a038403980770c3e422c4a1894b115621543588324a04b005400b8019204a269a852c62b104e17dc1f58e4f82360ea215ccb9f13d227840148f0b10f606e40dd84071c9e399415c46b78d6e24ea84dc7f5142540963fa909a999b20d46664f6d93ee27ec81290a51eda27ba853c70313413db600c8017002a26844d387f5142603841b18401060e27a44f080291a7626c44d7832f17f62e7c1928a4b104a308c19d8339037205fc73280eb171e3e047b650a5802a005c00c902521471fc44d350a18d32371a812c9fb13ee428400c8017002a428c8128f991341409685183bf08020c1c00c8017002a42942f08a07132203cc0709024a14b20f42008019002e0054402837f12de071c00c8017002a0dfc4b7899121460c1c3f98a1313c623845cf833b067203a407981ef03f226b450b85d7198a1b7432887b1014d428e1ab89eea14327ec4fb80150032005c2008a0f1fba25841df88071bb61004183807300ee27045fd8c1114960e6c313811b0c4a182284fc3591f3142762318500a1371bec5095055a0aa23d2849c59d21253dbe3198f6ea13303dc2e25097827e183439d83aea12b014c08b509381c23f8a848c8ab135d39862028e60a11f0dbc5e5508d8c763cc2845c019002e00543088961211316742d850878f2e000a842c43702a610ca841c5291b254206840843502a2361a840c1551b0d41fe3cb86351045330666089ae893b190c24e507d85ce0b3a83dc3bf138541e61078413069941de69787faa0eb07741e28320a0e72ea45c79071880e3994412506f84da1cfa836cc471012306449d86b30b5d41ae19290698d7e16da833ca17066a12dc3e884eaa0cb16040d1866ea0c300cc01b9060a0c71644278506185e6092a82fc69d0d3e212282ec075006600dc123824b057a0be282dcc1917ed41668298026a0af255c08b4a2d945a0c8a82ac8d51aa9414e37389809b1f166c0708d8f1b3141463b3873c9d8b13b476284f0a09f069c6a3904d98aa19a2825c6e7004d412615b8baaa08f06343065045890a11fc5d1504391562702820c59b207f36645dc8d34a07b1dc43b7807ea07701ec03c878aa073128c2528b90a06f0fb4813833aa06b167469a503391de302e2cd80e1181540c62cd80e1205f25242d9502d8b2213ba815c471099140a62c88696a04f24ec477502586762ede5db88eea0470ea414883aea0430ab40df825aa03f0f2c0d08438a03b1fac190501b831206ca4d2ca8f003a006c4d250198c1218340b5853500fd405634f830311592e860eb8ba0a0270f343b0880aa0171a7c181893a9f5f010c5d48faea0072e7c455833b06721a8c07580ef17893f8e1df8c29864630a42d84fbf8316041a7d7c55703022e3a7d5c33b05660cf27cdc21306fa091a06bc0d7060a0c8a7a7c01d003e011a792c63f18b93c4623c86c88e5f3c44560836d1f321cba788cfaf0e5d338e07386c8944f1c0c55c499d8f521b72397c3f1080222cc1808089133a1fc457a8b1f0e5e0ec451385e10bca2b0c5a08b3101c209442cd88e9185a16cc2418f10944f20e4393472f8fe220e42008af507e22c7c1bd8aa7144a289c5528a6907d60c04561845708aa0dac0cc81b105e201fc29080e10e4e17842f28b411662400c2cd8ce3131227544488c19065e16cc1288f25064a120c1c58fd703a62d9439786431e9d2fe62248666933b22cc180808917f226741d88f9b16f20db45e58ac29f370ec41f8830110663e6c5118aa3163a30bc2c7877d0fea2d8c560825111c23eac2cd8705167e177c5974fab915634343ee4f298c7e208a4cec3f10802101418086611e5229a45128b7915860db476c89b1137230641978c7d183626727d2c70d16611cbe3a387650e5e2dca794c3f107d60c044198fa514462a8c58e8ac106d603843fa8b6303b60c944708f291546288c419881f0ece00143768b7103622dac34d845911561f6c3e9859b0d261b6c2e68b3e9f4b0fc42008405060219841b68ed9136226e460c832f18fa0e447f187030fea295455c899d81c22672397c79f1046154c3974f298d0a11641788e0e98a3) (ReplayFast.packedGroup 6 0x288e074834e8c7b03c431e8f30940f16744554a03802a006400b834314261bb44b749ff820a0d3a4fdc0e106511ade1e780dd06511ac687389a0814f190c62e407593fe029c03a44e992c63d4a03ac019002e00544b78343142601d437f802680eb006400b801500ea25ba26aca03043d01d626a89ff0686284c0398019002e00544c8807512da325407490a71ece17942f18a0f140e3d4c5dc8d4680eb01d426a89ff143613a45118f670bc60c041df8949140d13a603a83431426286c3fd89b1065e278a03ac9ff14360d0c5098019002e00544d387f113421fec4d8832f132201d44fd8301014e37bc4b740a78686284c03980330032005c00a803720b101d600c8017002a27fc3f889a10686284c50d87fb135e2fec4dc8c7d136201cc03a840d192a26f41eb83a7068e062c16180a71c6a115c229883505ee009c1099052814f006400a801713220cbc60c8343142627fc26a8a1b00e6029c2ef8a070212166c0708c950b6627ec18086b70649029e4ff88370032005400b899109aa286c03984e9014e0d2407480e1211642f2053c8370686284c039840d082627ec05383010b0a1a3430886b089d3189c6618073007200cc00a8349068e04242e9864f09d2029c33e82bd08b5280e16590d889ab280c4ff83431426006400b801509aa288c830870512dd41861a18a130032005c00a906089ab13545015059848e084c82c51038f362092880c9e100520c141818848a1ff0b4421950e786861ba450949ff802e005400c8343142627fc4d08073006600dc38189f3048e084c87350fd8b121f7287dc1a7022913561a184d493ff005c00a80192146005c00a801913fe286c68d89c7128e264487cd0bf21ef1fb469a4c3d81d230f287ac3fb175543ce31d8826a1df168c31485c49437005c00a801906a2286c5118343142626441b5836713e626ac830d0ef20b3418482c50f18a2e1eac39e50ef80e600cc01b8f9a94370d441a18a1300e600cc01b86e9142e286c1a187031425439e3748980943727cc1098246920f166c2e3434380e6006400b80150fe6268487380270686286c1b689f30426241a50dc019002e00543f989a10fea286c4d350db8c0a15bc39e4343802a005c00c8343132141760b98175104d0d0e00c8017002a1fcc4d087f5134e439c013834300e60d1c1a887fb13620cbc62380e113d227840148d1b1866203440489ab0fda0f3c3ad8cfd064a3c5c4b743438032005c00a87f31342439c01390db06861c244b7434380ea43bc0398033006e41741a18244a1df0afc17c50db806e00e4364874707d6006400b80150fea269c873802700e600cc20689fb077e22cc40583791382091c5fd821321b5439e00c8017002a1fcc4d08039006e43cc3fd89b1188e439c87889fea1cf006400a801721de26043f989a121ce1bdc4b750f38032005c00a87f313420da41b689ab21ce27ca878c6c9002a005c00c87f5134e1d1c5cc50ef8032005c00a87f313421fd44d38039006e1b243a390ef13fe0da468f8b98a1df005c00a80190fe62684873896f06da1fd44d3803700721b243a3807321de103483d89faa1df005c00a80190fe62684873896f06da1fd44d3803700721b243b2874700ea43c43d890eea1e3005400b80190fea269c01b80390d921d1c3f989a100e601d436e821b21df09cc4e18015002e00643fa89a707620efc1d3896ca1db028408450eb988e244a874c1ef069d439e039837920c1438e15990e2a1cb07040dc8320a1c70a9c219509ba1362682870c30b0b4224ea86fc66f0a9a16025d1c47b174534560cc8d1485030f1419082810865032e06d80caa1bb09b41d750db98f2260286cc2c30e7d435e0e190d5917a080a869c26d0e894346166842080e701cc4f750cf879223bc866cc471019432e1e483f705fe0d4c4ea89db21932394478886506420ce41138fbca17718ec7ec8d1a9b6f18ec6db4fbd879210ca1fac2ff06a60fd407b833a9e6707647de4c6b878e3cca5e5c7fb18d610d24fbc9c7101901ce4fb82ff00e627fc1a98019002e005485d89a121922f2c4d350c980e627fc4fb83f70fea284c4fb82ff01c201cc4ff83530032005c00a90bb134236bc4d8832f064a076c4f989af173e0e0c0198037067207bc12350c7904e308c1c74bcb87922f2a862c3e90751430e0708118a18318a46cc50bf879242e285ec11503321a42268c59b01c240c419188e111d223ec63e84d0929303844a48d46a17701cc4ff8015002e00643f889a7079227dc17f83532173038485bc32311ca0ae64e38d1a80e7006400b801500e6288c15c90a29b2f16746a3863b1b2d42d62f085d6a163045c476833c9edb18c482042b98572284c03987f314450ae615c89ee9ecf20ec40242b993ee005c00a80191eda01cc51190b1142e3d9c4b790b50e8e1d5c3a68a1f133e1ea415c873ea16b0bfc1ab80e103b642d41924f6781c20d5c17f89e913c2006400b8029002a0dfc83080270eae28b41e783cd216a0c940eb8809138e251c7b385b0a16b2394859c9c7101142c63738a1f0dda27cc1bf9060a1371c0c4b742b984da1ea403bc21d0db901ce7b689f700ea00e400c8017002a00dc1ac82b912de1c0c509909b134e1c2438686f70d92287c4ca8a170e8e1d9403987b10f5e09cc053841112a2270a039c03700721b243b28f6d00e6))) (q (q (ReplayFast.packedGroup 6 0x274c6388c471b5e1fec695880c9b47257c0368097153e20bc5538da312be205c04a85b90bd62a8c04b8a9f14de02dc05a8daf0ff629fc1a8845b1c560fac31c4da3817202dc7004d8b86ba03841e482ff176e4512693c7991cfd2ff62ad8fa2936723ec5fd8bfc92bf02542cd8a6f012e2a7c41c883f154629fc1b98db0884f0fe404cc7a51049025e04b8099150602542cd8a6f017202cc2138aa300da179489284f109de11e424c8da2884f1fec1ba8dfa813302542cd882f154e1c1c5c689b31545025e04a8d8b14dd025605c80b5012e025404c8a87084e257c55185e10d1e1924545859d1a4e26ca8a3c7470e7944ee070912f9a36412664b90889a4f20bc553912f10722a7c3738a971b822e34541495f94de37942138a87105e2a9c51580b9016a02a404b809513ce02644af85df0d1e189c3248a8b0b3a1fec61989b1135e037c60c8c47123e2fec2d7880d10123bdc2fa8823104e1494824495f94de37948a4913b229a20fc54f8a83150e451c8a5882f154e1fec4d88c47101a20bc55389af17f6025404b80991516109c1df8a7b0c1218140a08d27104636343c78a9b0e7e14644af514d9bca20bc5538d3f14fd452e2ce8db0a28f20bc5538a2b0152025c04a89e70132189c3249146a293109c543882f154e28ac05c80b50152025c04a89e70132205c34985df0c4e19245419147951616743fd8c33136226bc06f8c19188e247c5fd85af101a202477b85f51046209c2409049851605e42aa9048a2771d1c4178aa71bca41da6fbc3b91015349e54380b5084e02e43138df70d1d20be693882f22762a8a8a2c3f71779450e28c8604a28330746c6513f84e21d12694c0530231349e3f88aa31a52205c3fa881515261d9c693503186d640c26dcc7e5199f2fec6674d299b721fd4694513b906644ea89ec8a5035544ee6938c2492bf09bc4af5139833a19a2142c28508653a461f58e90a26f05041d65135988e399a7facff50b0144ce8758434a2630504305512f8bc2205a896c93b11de2ef2895ce4b043944a624c8f0c9efb0c0c7be5127880e1e644144d5d9aba37b2892c0b9016a189c318868f151d40ae277902b09e1448e3b7848d0e7a15b423b512185e61f7a88fc7490e5516fe3f685bea23b09bc3a145598c62208c2e0855909512eb639a829d175a32623c1c2a90f05446e404880d0eb60f0c4374f419a8e3d0288cc91d13b1445e166842301461eea88ac54302d601fa889ca77096e177c2c8911309de0cd466286e10f62444432885db020201541068044a227009436d85d50dc21ec47fd4ef9923e17d477b88270aaa05e405f814d056e21d443f8b8f113e213c7c08127061a24ea484c2110db9102e1df83cd0816242443741539df21994334857502a62eaa888ca77003a006c00f89a8a21f20d4886c2f30fcd442e4128c2320ba0aac5c751098b2220fc34b51058dba441436d51078962012a882c4b10432012a880c06b13261d8a873c6b5203932fe2008b9d197e0ce286cc0e3203231546c3499194de007400f801b1321428617f90a0a17b0bfc1a983388af715ec6c45019834a19a216bc2d717553fb62308fec802b005480c4ffb802a3fea7a7c0151e9d1e0600a8780a07b005481e46af802a1aba796c0151e593a5e00a8e96813b005404e4a47802a291a535c01514d5026e00a809a808f0054023409f802a027a024c0150091299e00a8a66809700540254a0b802a282a3c3c0150f0d383e00a8e0e9933005464c4e6d802a39b267cc01519f1001600a8004985f00546174bb1802a2ec203fc01500fd2ebe00a8bae8eeb00543ba50a79456279c84dc0e1034e1b8c08c8f8d10d6014a84ac16b02be0eaa845c63b104541be3c786e4a0c30a3c1384a1b802a286a7d3c63b1bd92e860b281b4943f30745254a1b8f1e1e545058980942f06fc1014a138c8a0fec4144a0f890a11fc5d04a038f521b7a4f9c59109d527be07886450b8927a607885c502ea04524f0c1990d2526861bc840d1c511b8e0eb830306490dc61bc834c868717947b34075820a0d22039cfa717c5005600a89ee80731ed483740378f521cf2019c18b021100a631d8d8c80331f443494017938e2e6200ac343142601d40398019002e005401489ab06f60de484d402981c20d0c5098075143600e40198019002e00542128029078a41641978913136200dc4b7838705aa0dc43828a0f132a179427885910dc6009a014c42501c20d0c50980751436006400b8015005208940ed83871342252c42a83290792428a4d0ca1b0052109403a8225070e006400a801721f2428a371c3430dfe284a358c78f196100a63588a1700ea286c0398019002e00544f9837d134200dc4d889b918fa00a201bc019002e0054039807506fa268450d87fa805327cc0708343142627a401c80330032005c014801518320cbc830832518d6075c01b8485090611fc5d4899513c221ac4d68053096e046427681a70bbe283a01bcc1900e6084c1a18a13007200cc00c8017002a00dc2d9859b0e0226b437d8995096e09142758a1f0fae1b8a358c0150032005c039807514060df4358506181c20d0c50989e900521fb42d98485090611fc880886910de014c0d0811893c327a44f0802910de2ea4424886b01da425282cc3c503ba0ca2829c5a30c521702661c4c30bb92ee62d1863b1a41) (ReplayFast.packedGroup 6 0x23e62ae88f8a32310041838340a31f0dec8c6c193032a0d228c5c28d05e9462600b867d036239b43f15187841e33f2064c0c9024d46164008248a307178c5d351819792329c6fb517f841a091a8bec101027a034a8bdc5e10ba945e610d86dca2ef10048bac93b22e7274c41551719b9601c28b7c1950dba1b6c2b58a6ea0fb072c83e81eca2db0a6c1d3516b802e14642888139028201fc5d6809ca2d30bac3ef5167994e3bea8b2cbfb1236209c41185f5056e15544cb5163842e07428b0c0170b2217947b3868d06fe015427884ef08e22f428afc5e509cd457629a851c9ad30d4c6b4515b8b3645668218808a2af2c1c58086e71605455658081db158d454e306860502be050a8a8c0790c49453e5838757160145360688142a2931bac3738b2ca28f005c00d8f4ea28b2c5c4f38abaa24b137c2718544a24709a41d3511fa1f61834302815f0a76189287dc55d0a62165a87cc3e50c1a18140af90f78a7e1892826c1a7209a34d285fc20f068d424e070836721f541e600b826d193141860b383e89137166c6e387ef094a128c47b889aa07312cc2ea4fe385fe166c0708357177a23bc60c85b0976f2edc5de49a7802e007400f801b134d3efe27684ef0a7212527d1c7470e7a28fa7c2c19109213cb61658a2a9e2f04142eb4ed19bb22aca515c017145532fe1838cbe9d831fa47684ebf8b363afa205c3c90815071e11281c69b1f167476047b986ba45123dbc2ff1b1d18863db80a50f71187630e807b0c413c062ce85f488170f3c205472f844a1cba507c02f141d3b4e02190389d830c047f14eb7805e3c5a0fbc04103ed3a4e28391229d0b0c048494d8f86ae363a69bc0ad1a6d37ae50a8f009bcb1a6c88f4dd986ce42fa6e0c4671d81367e2368ed29afb1ec44844d5b86f241e2648c2c31f092e9e2b28fa2954f07348304aa381a23efa54bc4ed0abe13c2549c017003a006c00f8980950f2e3457149ab802e007400d801f13552a0e6688a7e806703440194a7f802e006c00f801d141529de57a87f115e529ce56d821316d529be00b8c909457007479640a99ea62d0200bc017152602a43fa87f3154e2a8c1b48a83057102d644b894a8153005c5498a9714fe005c5498a8714e6356c5158747015226c460c8c47065e2e9c05a8a7705fe29bc00b8a9301c236f464ec5b714f7074c78840b59bb629ec6d380b4974f02a44d88c471bb629ec6d38ba6950f0db45438aa71db228ac3a38017152626c46be86c908f2367c64e4d7d83a629bc1978c1921ee36f26adc7f5154d30962008e9c953f288c2e34a978fe62a8a433c35310cd2a3e315866488e711cc0734a87802e3092515c01715261fcc5518a2b20ed2a0e00b8a930fe634745514a2b9bca2a8a416c3bf145920560708357064516fe31a8c5c86eb0efc40542a987ee42f205cc5bf1b3102de137873e8167082c1a3406d886a10e415482dc802f01b4551882d13620cbc3748017152e29dc537837505fe36f4537801714ee01b455186fb153e1c0454186e9152e1c0c539882d135e2e7c05c80b70166074c6be824503de356c0798a87066a12dc3d4881509dd02d605b80b506f21034229482d80da2a8c054cd3b14dd005e0368aa3002e29fc05b80b30e061ba46ec406f85fe3a12036c01714fe01b45478a2b015201bc54b87f1154e20b440489c71382272c4bb894717f625ac6f58a831b822a1c318805f1aea361c3348f571ede0adc4e78eb69bd702dc05984830b5e1fa436081d30e0a29cc1bf824a80df37ac037801714fe1b9c54f883b1d260dfc3768a729d2702dc05a845b08ba0fac700c3b11bf7373c412406f802e29fc05c80b70f1e1e5454f883b0fc9005e00b8dfb00de2a1a6fdc06d151e29bc318904e9bd71fc45534d2b8c62166c69585c09b2314ac337428385060b726b7c63715370fec413406f8d5a01bc54d8aa31b222a5c3768a7306fa35bc89281ea9b232a6c5518d911b8229cc3828a8295371c0c374870114e62a5c5c28a8293cf0d9c87c482d8eae37ac54f4017905a1fc400b8a730e062a8a416c01714e602e405b8aa71bf6279c3ab874d153e2a6c41687e093cf29dc553801713ce29ca6fdcaa714ee005c539874713cf0d6c0ed82ff0792374c5cc482d8f521bb454b401794ee02e405b89e7153e38043c78e9315461f943f0882d0e8e2a9c1fb8dfb002d449605b80b30496072c1244e9393ce2a7c700878f0ff23a4a853c62b18c13e8e23a84c29d27109403680b9016e1f943f088111085380653b83f7104a29dc1fb89d51bf723c447280b701660d4c17f90bd03de09140e98dbd14dd279e5378a7707ee01b45478a2b0152279c0d3835d1bf618dc700891512d210d421b828305a619bc1e38e929c0329dc1ae86fd11ca224c4a3806d151e08948534dfb86ba01b454781a707ee31844ec89db12d6219433687cb086d368e4138d2d82fa1712695cd13129d257e1e5880c905f12042d748179baa209216bc35f067d043e16982d6812f17d4404809589e6451a036c95f017202dc05a8097153e01b43498627012a208c3c787e4812b025405c80b512be01b43498627012e2a7c40b859b13aa251c4b18c710b8a170424c810f0bca2a0c6908a971e1a2052087c59b14de16e405c80b3154617ac3fd810f1a5a16ca036c82f154e257c53780b7016a01b45518da313aa)) (q (ReplayFast.packedGroup 6 0x2c141f88b18a5e7006c0a14e0da58e20340388e0ca5e34bc43ca879316cd4bc65b4879b16dd432e4ec896b219636ec58652ef8c9615c2976cc191b254bae1338742a5d32cec3188b549e873d0c59b52e7803a4a9a972cb4115ea01bc56152e3a4ea099c970c73f0e86145c3de52df8322451a96ecaef0e962bc296dc5fd0e7a15bc3de4ecb877e3b2c6ed52d99bb62c2296bc61300fd4b562cd8b40a5a70c0484744238146108a968cafb259f03cc556444396622db43788b76888311042218694a59b074404e52cb967e2bcc7f18ac0a59306440c680d301353b2e7658398a58f2c044648b14a4330b3490c4423814a108a947c2f1251d49ee56a927b16b9432e5788ad921962c6a962caeb06c62ae26d9cdb322054b0e00d85672261089e8728226a4630c0491852c19546177295fc7bb14fd11ce2998472a547175c95185d4a57b2c24180839aa57722cc58552b9800227b295bd26515f6366455652b5961a2c5c3788b1aa5670c041d9839aa5632c245b88b3f16d60c042cd92af8d423b1c88152ad8766423a1cbc39713f14aae58c9103162d4aa63cd882a9b6b2dcc57a8b4116da2b0c3cd806f1b6a20aa953c653003e006c53352a5a28e4a8e08192a18972012a94fc69b16094a764168b06a53711c4260529981a2042294bcb730f362db294ac6fb160d291e5338a46a527006c013529196fe2bcc1a98b1ca51f20d43f1528d82ba4532945c9050fdd4a2651f880aa50f0f2458a52858b9a1302941c2d9162949f651f927d16c94a06164927f84d2074293ecb730e922dda93dc6ff16d149e63818acca4ef2c248478aaca4eb0b34162873ea4e72b6c0e38b08a4e320fc3f1526f8112455a936c089161549ae1808c62a4d32c1c58d8b571ed22afa933c59b167949962cd8afa9f8b3f145b8526396be1e6c5ae526196ca2db492fc6ed15b949765a0863116b549369268b36a4b72d4c3188b38a4b32cf43188b56a4af2da424f8b2ca4ab36ac5af86a116b9494e59f863116b1494656c8b610e062dd2927c6e716a549363188b50a49714e407350038272059c1d64f23a00622ac2038f22a4932f1419c504ba09625c2923c5430e79491603f851114d5490e0c8818b075d4906164842087ff01ec03e83e687fb0ff41ff8b8e9f3f20fc7cf523f8a7214fc34b523d85ce104c22d40b9929e23bc05c523b8f561eb48a352399b2616bc2ce8b32a46f04042ee4ee782423b9a91ac2c9043948ce1f284ea871b0e345685231877e0dd4917cecb073548b6107834ea45712f40255229879210d2913cf2d0dc148960828415069d484625f841508264842911c4bd0dc948861bc8c38a43f10341d4521b84260de490d521d985e207a90dcf851c4d486615f87e2a42f15bc0ca82cd0039485608185dca427451c1a55211803a482a907c7e50fba0a6417a520d916a21ca8e1c5192385482e25e84bf0036012a904c163036526b600f801b003a26b2903c21b0d5e1772283c5070ae214e423b52058e122b52901c249048e0a5417c52018dba086c54151ff8abe13028fec2f51c2946e632691b8a34f1eb417487e084fb06e4156827d234d322e645866aa3f7063c32e51f98b36371a8fbc37f08aa115c176816500fd42be3d090aea1c7182430281390a2201fa113c3c921c610cc1908281044e469e10191a703bd1b561fb86d5102d321e2198c87064147d61be8054a3e70f64735501b8d2e406c3464ef18dba3bc437051f184d600728f7c3d507a601fa8f6c3db07b201fa8f5c4f9175547a634d8d650e9a2f528f3c40d068d47964128c23132d0a16145828486b70d6c18481f11ae12eb65d68ad30dee2d725d6c6e90e062b5200bc0171759445600b9114802b005c00a4ffb802e3fea7a7c0171e9d1e0600b8780a07b005c81e46af802e1aba74bc0171d2d29ae00b8a6a803b005c00e401b802e006a00fc017003d1e1e00b87869c27005c7094e0f802e383a64cc017193139b600b8e6c99eb005c67a4cf9802e33e2002c017000930be00b8c2e9763005c5d84055802e015202bc01700ad124600b849080ff005c03f4baf802e2eba3bac0170ee9478e3f88ac2a3c3477c5b287f116c5477e3fa87f316f147762cd9091a1221fea8edc59f0b422f128ecc017074e0ea4133813900fd475e3d784b50dbd475614d81ea81af0d9c06b4fcf802e007c7e751d387ee2c6a085c5d30215474634886950a7616528e7cc1d21e5473600b805509d5472e00b87750e7d1f3e08385dc80331f3c00c4fd1802e007c7e84f85802e0d2c3708f850db947260af914ca38f2bb457986ef15e139c60ca8e70a38b0b2c10e51c38e861cf41638270a383005c00e801b003e25b28dfc2c504e146f61bf8f66a377159423a851a8a2b009428a8272a373005c288807f0c2604cc30451b782060d3a8dac1e31c1545360c5914ca36720cc3ee51b182720eb28d7c01710322ec4133873ea35b193c81c51ab85e638aa61bc59b186d46a61798e8aa34f22e445850738bf217d40bd9072a34b19d422c51a385e211728d0c01710323aac707519f802e1f7c3ee82f10b1e383c617881ea33b040404d519b928e364a8ccc19101a53fd63188da90b3627544e989d9128e258c623896b1b26361c2e08809101a36242428155094a1d847fa4bbb8fca1f7c2b987471775465e8159195802e090402a51938fba) (ReplayFast.packedGroup 6 0x2692a47d1ef081e1162a46c8cb2041522e8108cb2a91347b440f547d87d60fc42008b1d28fa2bcaa43c379016628dc9a8548587660da4219548386022beaa40c30115fd51fe05880ad0cdd51f66178379199951ee206945ca8f30c642d94d678b6e16bc0718d66a8ef0efc5825475a1ca08028f8d0f123e200728e1c025238547c63d691f0a8e7376c57f54719606232458b546f8a2244728ccd40f2332006aa36c51921e250149f9546b82721832a2fc93f28bd51a60a0940f18920ebc32a826d0035519e88e8e3b0a2247ba87ac3f921e951962c08664a8c7103c2088fcea8c3106420b8fcea8bf2e3c2c0819f0cd5505628c9414a8bb47bc8ec545b815a02bc21b545981122c027e8c01b1fa1515e49e8580a8ab47cc5d85065927a4192a29c0e902295146133807ea89f26c4623895ea89b14b440450f592be43d2a25cf2b08ce129c28085bb926224a2234c5570b7611a4253544987ae207aa23c3c7086951160c1944382b206caa20c5910bbe1a32a1fc2ff127550f620683a6a877040c257804aa8732c0c3cd8b04a86f193430454359316275aa17c631161d4b8626a942f042a4b82a19c747286323fc4ea8399104a379e1268de6a85f073c26a542da11e2aeaa15c3bf1a1550a68f7921ea84f209c41191d30f2a4e5aa12d2f11049508e1e98293074d110e4e98c4708864ad65cc92b4a8432fec9e0541f82720fa272ace551a354b0e9618bc2a83b13cc39952e98832105c00e4be997f62fa492d910325d1506e1d782cf027e0072a0cc51908ee1cf42b6937ea82f447413781d10a2e1cfc16587bc995332a44125415895e11daa09c6090c0a04e4286807ea8230d441a3540f82822f0c81183a90c1a4b5c0b585350c49503609f9409a0465022a05c3d31c964e82a04c01507512e565ca809ea7eb26fc9fa81e69f9f006c7e74bef8f1e2fbaa03d2d721c5390e93a8e42a5af183c96b5405a4ea5002a01d16d03cd50063d690789987007c8a38cc2a79f103c9e74c69879a31a29ffc3cd101922060ea830303e622029fec513003d454603e9150a7f72db456e86f716f14fe614d83e8a7ef18340a0826304be012c25c93f2a7eb0a6c1d553f3803e04fc30653f1a49a4ef29f7c3c916393c26784807ea7db2c249b98b1ca7d71a2422c53e99a362c629f3c74d1629176e02580470bb54f968f783aaa7c72d6c57f916716254f863cd9170a7af4f5c5bb53df8ca6195400f53dd8ade1eea9edc64b0c9a007a9eccb3115ba1c145b253d796621bf45b253d5967a2bc43db8abea7a70e9c15d8454a7a32cac3828ad6a6a747bc9a9807ea79f0bac22c53cd90461e6c9da53cb85e60de422952f5a5ea208a9e4c27305860b1c37253bba7762caa9e3cb1916aa424c55e53c581e635629e1c3d326a54f0641393b51b1a474a9a9c25f26a54efe57983f716394ef658a8c6115d54eee5b38b3b2773166c69053b784be0e9a2b0c5610ade1f8a9dacb1918c22bba86dccdb21b64cb400f53af85ce4eba9d9ce3d15ad4ec688e860327210e8e30583a30e854ebe10482cea75b2b543cd8ad6a757166c5ff53a9a5e2208a9d3caef07ee2c629d2c13f075d4e8e93f821700394e8613181d0a73f4bc46e54bd58e962f5472d539d83b62b729cdc09d013e026c95f5399904a474e8e98af0a72f2c5c1fb8aeca72b069c55d539384c601fa9c8c26f075d4e3e58a874d16314e36104927ea7171e6c7fa8d74a713007410a927ea70f2dc49c2c70315ad4e0e09f864d0c0d49fe93f801ca703447404f937f8e7a4cb43de4659814a19629bec09d013e026c825537b8dce2c029bcc21b068d4dde45991569ba34cb486d8dd0a6eb0efc1285167a2ce23229b9c8c9194e2f229b8c795179138260fc8e08a6df20341df8d1b15ed4db61df933ea6d7192430253699df63d2c411536781e637f297bcb5315fe4bdc589535595f20fc458652f5904e4d5497a434d9456451c1a653558f364d7a529ca5326aa2c129b2c8b3160d4d8e0688046a6c3022457f535f96060fc458b535d95d24d6e3188ae4a6b30fdc57b5357a64e208a9aacd8d160d4c369868824a1b7145c86d535385c60a829a8c04700920dc29a7caff0c622bea7a5cf4b16354d364d58efb23814d2e5fd8a4ea693145c3258604a59b1cfc79692cd0f794d1e59c8d9915754d1659a8b89156d4d0e1cf839b055e09729a0cddb15f54cfe1e48af690fb057443e533d95c63484576533b842a0d3a99cc079026e027413853379dc62a3299ace3508b14cce47888fea5074a0c5695331860e2bca703ca7f1c0e282a997c0f51da54ade95b8ade819b0334023532d8e7a0b1c3a1532b86b20dbc555532996022e745755327a64a1e545788a4b160d4c965818a4b15d9412e00d8a93003a412a991c261013a08240e8532196822e24561531f83c2074298ecddb160d4c6e09e809aa6331d5c1ba4f4f9e9e4a661079299069d4c5e32485d4a62b2bac3738af0a6271b9c58d531185ce1152927cb51249e2d5a987caf7261b0fdc56f530b835e44226b6cd6d073147c68f8873e84cb04cc09e807f04ca026a984cb4116da3484598530796762d5497a805ea60b0d241a38047042a451a981c21b069d3d3e00d8f4f14560d3a980c40115e54bfe585840115e94bf658083f116294bee02f910316a94be658583f1163d4bde3cd8bc8a5eb))))) (q (q (q (ReplayFast.packedGroup 6 0xee4a4090b9156d35a615c88f11ad142e61b390b89d970c1c49d88ef0f7116b66bb85ad1d95543e58b83011bb22aea768c35317ed16b66bb85ad1193543c58545ad9da235dc464936f138e251ca9c85d70baa1824302914d08ea159403d81490a3a16b4ab18af6aa73178caad95309da335dc7689546aa13166ca7bcefb28e73b744e94ed19aee3b429f1c6eb161935de4648d7706a20dfc1bd93e32a5930362008c0d1d394f8ea9c93e30bae2a8c30453e38bc654ea6bbc8c928e635dc5ad8b512aa62d4a6bbc8c928e620ec9f18b0316da2d74a968b3924b60c042cd82f320da2eec4e98d76a8e720ec40285e30c121814a908ba70bba04148a6807b00f221f420991470a2e15a42ae878b0fb951c61ab889aa7c7232430487f927c62c2c8f08b411c120c04a8453e39c6a046c41d87c127c627e453c8afb160218c47fa88271c7a208c1f58b050f1e116c43e82f124894f8e41d808906020efc6ed82f31382116c60883eb0735318e16087be919351cc41d85ef1d96318c5ad8a51151a2d4457f8b1327c6232434c83b907e24dcc2ad89c713821e946089481073622b40bd859b071d3b2e5b68e23a8e2271c4a3914498c751cc41d95650ffa1ffca7b85d50bae40e425791c90a6a147431281492ac216b604495310d32559c52d954914b61a6418087170bde4dbc76589c7138209344568bfb182216847308e2318c604a43c787a5113e1cfc468874717da16b2ab3c5d7020604142ed9305083e29bc8f883eb05d2090c3a381d32a9216b6180936f077e45644e3897711ca1b042d68326aacb51cc41d8ed18f823b44aa7c9f914f22bec585926516022bdc3188ff526de208c02f89c70f4a0fec4a38963202a3e44aa6ced30b81548e1808dd8a8e75534a91880506a2153c40283510bde553c2eb91c90a6a18940a48be516b629445468aff162651cc9f183bf07e24dcc4e389c10ab62394608847c97cb17bc5f29560aac7279c5564be586a202241be95310d322f92a91d52316062d4c58b935f1ed22aeaa91d54f0b72178ca98955b16b633bca399523156d556eaad956196162bdc556955fa6de557664b89e6aab7543c180936f138e251caab8dd92ab31bac5585557961a2abcaaac0e11bc5553eaa78b5b16a2554e59a948128e61a642cd9042aa9f3b4457d8af70c62553a768c3012a621a6476895519682497458f904f15853b469b789c7115a166c7688b0eaa9f413c556554daa9a0dfca2c554daa7e0bcca2c554b96021bb4563454f96062db45a98b1726be2aeca3890eb0a9d2f9652d8be52a932b0c7b48b1e97cb296c702936f077e271c4e088e5115a2fec60885a122063984412839907362f8c3d28bed1e6a2f92aa3cb0316da496c8b38b16aa8b3fd4649554396a255063768ad0aa7f54f4a9f8624aa7b150ca9e553f82d6059422e553d8a761f9aa9dc08919ba2c02a9cce05011249948aa8c2b155954de59386f915a554d659b86ff159954ce8e99268a8b351640448ac70dda54b2a98cb1516022d4455c83f11ed154be5d98de2aa5b0224581552ba00e16baa94c2d9190d549e1aa836b15553d260eb8f48aa4b2d845968abf263a548e24180e1138e251c2db55218c121814a8fcba725815476459937aaa3745245b095198de22c9aa8bc79516ed54563ca8b60aa2720f422a551196162d6ca87cac3163e543697c8f689c133824561550b8a861e32a84c6990b36401a949c01d2525541e288860f0c09533e00d94cea6f74dec5834bb596c22d7c5a88bb5166d4dd61809374aa0b23844ef55038e0a2b32a80c8d5115d53fe0e58048a9fb166c56654f7a9ee175aa7dc023020d53e62f08c8129ef17545d391c8a9eb1e6c59d54f38f362caaa78c295053611628e4c60523921832a77c0f306c20cf2a76c1e5054153ae1f68f68a98f038ca63522f91fe0e6a6fbc307077237dc1f6922e9e6f3cdc59f54e995fe2bdc8498aaca9cf15a428e41438146008c28981430c193d262198435054a05bc7a44be597ca04a2a72cd351555538e2b6856908ee027aa6fd03d0e6a184ca6f54e1a5ae46e430254df8266181a6c0c6a3090d03460688d810c1a14d430454dd8a2e2712a6dc51713d54b1e9638809101a453c3ab83b9163553665b48df316b9491e2889246a9af0bb422952f38a861812704cd471681060e7048b6a82b3060c0ac92f2a9ab14d430654d39cda43c2704ce0915e55346183893aa99f007400f8970a99b2c9c5ae93b9166d532e590859b243953260d8869298db04a463682dca1b7146486d48c99626232457f54c781b6283aa62c1710355246648c9102a9871fb463554c18b363bcaa4fc649293d52c6a588b1aa97f0dbc55654bd84ce44daa5dc2c3039e088aa5cc1930cb93bce76e8ef2a96f050404f54b58fda16c2a59c3f91fcd52c6a558b06a95f2feca13530d9c464c3457b54ad86d22c5aa55c3f107660c04a1854a98baa12bc1bc94a7946e02cc9be54a58a424762a51c3591aa1528614d8e42a6e32ddc58f93711615527e2ef85d4a93b183c2c5868ca9371b9c59e533587ae103c99a83a8a9330cbc43354978c4e19240d88b3f08b2166c1f591749e5f06547975495a36204e4a49c2c50751487618088aaa3130bac3d6918887471d9c878921d103e182c66d83a3265a0f7c979521d8ece144490e54918efe0f7440f49a5803e) (q (ReplayFast.packedGroup 6 0x1b3c8fc556b89a23b5676a8b089df3167477c48718f4221c288dc3c1223541f683e81ea976f0bfc5db52a78caa4a9a9e9c6610111032e18280caa4930cec07b80f524913ea67718fa8a1370d9c84d4ef9805a3be223ec55b08f9198e056866282a73b8c0a9468b907e1a2a8ccc1412331442e057910a91bb0d9c46e4ec180863b0299ac2e7266941f64da907c9f4312947d05299881e4f4a8d0c0a12531412e00f904aa2d71ce48b55189907e46828b0c83b22c1005e13780168cff19fc8c454df8c9a537a8cfc83f233d20b6180882c8197168406543a3906a0e8a440c6a511014ce609c9338a51f1dfc947523d86f248f28afc59122bd3df61b68f7c8d5f086c3575569884a2322a48c83529214a162b592848a2b029428a509d8a4a427288ac29f2229410e18090431bb506a62cd8d350cca19bc31981a8aa9b02b405784389dab17bc76a4663833e198caa65567833e19a2ab2c3f90f4a20a2ab1c8230da6477276aca2114ca2dac5ac8b3f163a494c2cd830107660fc477d89d513a627644b188ad11fa25ac7a986a30d4a4af480c8fd51f763b52aadc6311c7955663b290f089a31fc42685355a6aa2c945868f6915613a8e5928b0d1d462ac2aa3d547160d460e2eb91830bb93bbe9338b3d157e49647775347a68e2bb23c4c5370f1150ee2f185d728761752aa3cb1b07e249a2a92c7e71d12164aa87c323243a23827bccae91ef22aaaa7cc899025113463f984d0a96352c437c86f115b152c659686f31595510e12c8cb2a6e33cb41245197928a2aea5dbc0e106ae2eda8abc795285542e65ce8ae8a0c7128c63950558f2a4602772cadf1b162ab26d5c49f0b3623944b188ad064e4ee42e386a30d4a036c0bf8ee48a4705940cb44d18a4613445b68b651b56178482a883d100a0dfc92f50558bc2175c5b28b6d295253e46aac8391aa936ae2688b6516da148c6d58d77107a2d948b094a89b5713445a0859b16da2d9434c8b0b0a4636aca3993709b572d945b68d691aef1bac5984d69907217948cb880489a3148c2688d770bc235a441e90629ad313448ab8d6916ba415458a4d699aee148ca7c950f1aee148c8bd84af096617842eb80e909a235a46d58103020a176c8259305042a0afc162951d04924c7c27192d70d1e510c3044d698dce2c6c57883071ad135de26885231aee42e45ae8b6116025464a19c83d0bca4dde402837f116542e626891570a4635dc268937716d22ce485c8abb0eae2ca424183bf1ae62e2285cc83d21714dde26891490a4635dc41e84d121731794831c80506fe4dda6bbcd7716ba2c0458a84d120ab54549b94d7789a235dc8ab4f8d96d21bf45944d779aee543a6b5c30706ba35aa6bbc4d10d3235dc37392669b570df4a8e4d77877e0c0445689c725120dd43a38757296133be24c857309cd134629188391f1a0d44677837b22c20dfca7c8e0519be2c045758b3715722c9c07983bf09a133be291883919de17842eb94f91aab164434a868d02ca06140d94cef8a463e34677837d1aaa2c0456387051b5535567c68cef23ea0df429183bf1aaa2d7459c8ad515760c043829031165211e42f290629aab0efc6aa8b1515720c0485c4d559f1a148c1a88d55232e35da6aacf8d19de0df429185e519bd33be2918f8d19de2c049328adf15f62c0c5568d551b572be42f291969aab120c24f8d551816253a677cf8d06a233bc5ae8b1715da2ce41f683070b3636ac5de8aba9b570ee447788f1188e24ec6d59433101533be2918f8d19de2c5457583ed060e0d4459b859b20aa2ae40798bbd11ea23542e3849f232e2c9a82ac5e5164e2ae424f9055177933be2918f8d19de54948cb86eb164154961a891972a4a55628cbc8390b221a54346816525ae06cc05180a1232e1f9c3f2876b0f7d33be2918f8d0cc2551c3758ceeaa8f1794aac83512a4b296c702859b0d3224ec4778bbd0dd62b8a7c6c5231f1a2c0ca928b00aa731c145635525907220142f286eb15f13e362918839100a17847c685e500ae198418083bf0d16549456a8b5d15762ce4594848320615496a9b86992ab25494a818ceeaa4b03841df83010b3622ac4a189c111c22e241ba86bf064d1a2e17982490496072c8ea81eb08ba0a743454f8d8a4620e440285e10bca0efc18094cb1f1a2c5c85c8abaa9970c041df8b1521722ae27c6cd772ab20d9c9f14d77877e1a64180955901c20c8c47086eb299523261a98357155d16b64708dbc8a9f376455645238b5a148c937854f24de54741be95330dce54c2291c5ad249e3e342d6924f1aee23242d6924f1aee211440295390b5a148c927526f86fe49ba6bbcd771f1b16b45b68b5d16d253644e3894713822fec4e5896b16060c041df88e5152a296450a8e611fee2aec0708f57064e2e3c0eb8f8c9d7f285459c925b0b36456c2e08f571d7d35de2d68d7729832d94a54c6e716ed3f965a0925d298135de2d685230b5a4dec6bb8fe50f2a376c3738ca726513f967028af1157e4c741df83571fc935de2d6926f1aee549437395189aef178c2eb85d52952041425984af0826412a5f2c30122b5148e9bd852329361b9c3188abf263a13d44e789c68a47545459b8ab9249a148a2d6cd770b5a153c5f295468a9f0d442a74be58b5a35dc5f25553962a1bb45645549915a0ae22d6cd770b5a551e5ad8aff1626) (ReplayFast.packedGroup 6 0x19343258fcf05d6164471587e70f1e001440d94968cf319343258fcf0b36189c5bc86792ae22dd233cc3bf0b363b744a793b9165e20fc17585910fce1d1c40743fd88de15d45848b3f0b362dac31383fd0d322d8c3fa8b1d22ce2de21fed4f7163906a62378b0916d62cfc2f7867f0d322d8c33c84250fea1a845b8869916c62d645328aa114422de40d4876507f919fe2378b5916120c0459f859b16d615d431386791dba47e44a789d31ea619fc40380e923c21b3c376882b15b60fac2008c4b15e519fe8218b788cf33b54237c57514f611bc33c8b030d323af233cc64b0c9a189c36a87f120522ce45498b6d077e19fc5b488b3232e202c3ab8678a32f271c4e0896317f63cc499280e91ab519fe5498b39107a189c1758abb0f6e2bb41bd87f30826495433f845aa0531fc43f586992052465c3f9894d8d321fa459b8b61129a2c9a8cbc7f300ae2d9459b8b2715720efc9dc894f065e09443458ad2a05320f42f294ab26ed1d661bf88048dab1fc431386d5162e459c5b646d58fe61a64a658b648a0b1b546b8446f88de14143f88b6c8a0b2ce42cd85048cf31fcc5ae4505a0862c0a237c57514f6192c32686270cf22bec93291c108de470457d850515f2127c8fc8e0506f6104c1a3820f0df22b1a282d4ab267111be2f787f115ee0a8c53c89f9147a1d6457c849f277247e47d0894f12c60c0c1828c1913aa20bc4138e3d07f601845c789391096141423d846e8eb34ce42f28af7161620e46648747100a2e644e389c1115a2fec70292f506fa1d94aa546798fe219e2393c5e5205119e6180857514f6192c3268627232e20f433c8b410b3622bc49d88d513a64ee459885e52956545c415872725fd19e6326864b0c4e465c3ac883d0c4e22cc1bf88050cf2179402b9257135a0b9c22d8a6f0491495e180859b1b8e55c492b4759a32e0c043ac950329565332a81c7f3166d53362cd88af11aa1fcca6654ab8bca16448de934d80aa40aa3acc6ad0eb24d3459080570d16540a9a6c5e5237a4d063768acc8d170dfc34591bca32f465c587916716814ac66278d16a32f166c18092b1115e22ac49d88d51382274c9dc8375269a1d1c8cb94ab199320e42c88cc8a32f3bec5864fa9962a345c55c4db985d21f7a53dc57514f61fc46dc8b391606465c5b64db98d321fc475e8db92a9e189c7d48b3d16821e546e593409f531a643f98fa8aa9f022472bc83b06fe0bcc745865d032a395a7d4cb65128a2ae275ec7f3160136e634c87f32a6133de3f28c3d99ee1f7a53dc5750c4e29ec52c8b53142a2ce4581859b06023b7445688af12ce274c4e38c2d2ade1fc47d48b6c94f715d43138a7b187a36e459e87951046274c62393411d7936e661e8db9267151c63768ad89b7330f43f887592a2e3f9261ec6271b722bec9328aff155a34d4820894315be2fec47d837b00be30f47984db98fe220ec31394712a9e2cd45a093411fd202244e0857305e636e2aa7c3010b36553c55b88ab1286351aaa7c59b0fe60c0441d8759154a29a45618b651dba1fbc455894f10aa250c05493212ade03b45078dbd231e0dac32e91a915b951c6a388b4115ca4d046538a4aa8e30c043ac8a25154a29a456192ff28e22bd2a84c033069152aea399368a863006c00f801d13294d0e1b38aaa94f715d453d93430fe22c2a9a1c57514f6189c3f892b1963e54245a04a7ba56229ec99cc7f326f54ac640387c114f62bfc3f9954e94f7189c3ac8a7aa0ab3bec5894a7ba2ce2c3a3acc59b208515d62688b6b0aea1a645b187f516f22c2459f8945158115d6268857516c61fd42688b0906022cfc2cd8b791156270496c457d81c22e2453d83268aeb15f42ba84d116120c0459f8b6b0d5a1d6482a8b7aa387262c45150558c2220dc2cd83a3115a1bac5b8860513122cbc3cd84f30b221cac3498747103e348e22687e68eb30c045bc83bf167e166c45588e112862b040708b890d7a0c9a2bec4d116d615f43ac84d116122c7459f83b30602166c45588e11a2e2b022bec4d10afa2de46918b1c9b57123c03f4d2389a22dac3508b710d4a1a645848b3f0b36299451085ef1b562dd482a80e31a46257a82ac6a50d461a848e1875d20a915362ad854d0f99470e1d983010b36346c4e389c1128e258c6088f91109e227446793431faa04a40bd85c49b5713445b18b09167e166c5b58a65154228843b28fa12956251c6d5956f26e63e448b387a50c8a3e1a6d5c76509a22c242ba827925ae470c9b995070c1253843c7807f23e24ce439f492190de21cc42488b501b60c8c193836503bd15f62688b1d09a215f45bc43ef87de4aca2bec4d116120ecc59f859b060222ac4e0880b0e8e22b41f89431256115d62688b0916d62cfc2f7956d0d322d8cab584250aea1fd40d4cb750d422dc434c8b630d4a1a8c5ac8a65154228845bc83bf101a0ff44e389cb207a251c4b581491b263e4442488a5124206a4294857d090d15d6212869916c61fd434c8b630d422dc43b28b5914ca2a8451085ef16f20ff61df86a50d461a64180859b101a25144e389c11396251c4b18c1112d6364cab78f9108f22124427884b0d922294490889d03a606a42948ec1090e171c6d585751faa0ff4935556d89a255b45844c598b1a3162ab6d56d16d555c63ca8ef2aadf038c2d8556d967e166c18092531de6))) (q (q (ReplayFast.packedGroup 6 0x2032367d0071a6914962348c72865b1fcc27487f10ff2056c19692550a4a2d4c5ae8b6716da1d34404915b138e0bfc4a38aed0d9e3d042068ee88a4b0cb43f887f31d7e49542cd8f83141a2a345a88b5516b62ba43cd82ff1346228c3f788ab11de253c4c5885512862f5c9a28ab70a4a0d5c0798d99102a2ef472f8fab0b8e0f347d74f83a4aa166c31893770f364cba75fc7f902b613a41968dd7881a0dec1a48347006650241d790230cb2375a367c59b1ea64fc44a78c191d750cb63fc815b09d21b3c3f987c10fe21c5c84b832d132e550c3fc815b09d21b3c3f987c10fe21c5c84b832d1d7e48ec34c859b10761f0431893770f1e2eec178924500f60f547c191d8932f1fc441d82f306fe395ca9f90e30c1201e41e9813f036a1172196ca59152a2d4c5ae8b6d15da166c17f906d11de253c4b389d31ea63d5c6ba8e6300be0cb473289969f070fac7c1805f005a03845368ff4a6ef35d44ea8947115a0bfca72523b95d618c48208ab89d7f497475f509789d21fe40ad840d06f60d1c1a4945d00f601f43b4946f248a135491d8e57212d3afe57a904115851b3e3f986cf0fe249f4927938b10124ddc4e046cf8fe613a43f8924f27161fe40ad946b0b361b3c5ae8b6915da0bfc3ab906d1012253c4b389d3138e251c75f46cfa62a525c5b08a9d143a3fd43678d74a92f18c43ca86e71aea284452a82ff1dc151ae927832b081a0dec64a945d01d214849f8c6311ea6253c4b18c19188e25a44ea8c5f101a4cdc3348d7500be417415b840aa7171fcc6ea537797f618c49d453398a2e182a997cabd20822bba806d00d1c794bee97d8b60a6130c2c42752fbaa322d7296ecb5d16c21bcc56952c3a5e220a26d2c59b1b4943c60a0842100364b0c1d4911521e12f363c6950b17994b6e28c8dd128324cb496d90f8a4af0b0c1215197a5ba2022827c3031dbd40a681182729fb304e41d7450585fe0d4c282889a9d930bfc4564e9186ce069c33687cb087210dc1e283c707f652ca274c7f30fe213a2715c1a30cd1255e84989571e6121364a3889311ca426a274c84d0ff2056c1c484e91bab53045b64d658a324fca274d24f09d22d7458a924d2a2a372c68d44e989d22ce492d8b17209e2aea274c6e709d2526a331d1512a1513a63318d6513fa29f47fa805f1ede05f427489689b5339c4811906101a535962cd86631f4227f45208a7d1fea017c6ba82b70d9e08125f4c2ff07ee0d4c44d8e630676209461180c71d9927d6413882307d61e3c74b489b85fe5522367c6310b361b3c85046638c62166c68d89c71382272c4a38963202a2fec4b58c531f22559433286630cd121363f88be90fe2226c4fa85670c4e151c3e087f902b617bc42694d321e204e43a3860b1d1e0ea41f58c7f2aa22d6a63fcfd91011213692a884d16b62db458f8a2514d22a948f0929716e643642cd882317fe27544e98303060a251c4b189871d761704251884f126621cc28087510e55213692a8c7f16a62c5c5ae8b670b36213263fcdd518fe0f246d48b551aca38f26d4cd1b1b5227047158bfb2ac935966538d6491371fc444d8be9961e2d0468d89c7128e279c559489b8fe227d43fc815b21f229ec44d87c117d22d6c5b68b1f144a29a455291e124ba2dcc2cd8e3d17fe43644ea89db06060c144a3896310ca3aec98480a90b82161c0748499094613ac42791f510e60d2456183c51d212fa692a85470b362fa492d8b53162e2d745b3884da2e2346c3a687a1138e272c8ad8d2b202a25ac1828d8909a621325f4cdd517d231fe7648b1297d337542cd92551a3631fc4e389c1128e2fa42d783f9090638ac5924c7f8996375492a8d1b138e27044a38bfb1a8e4bec1fc8e2b156d29ee28b946b29a5226e4fa80a501461fc43e087f902b61084a04813929a6226a4fac7f10ff2056c4fa865d0cb239c40c78193032a3a3c1d790230c160fa403d816701a629ea4fac7f10f821fe40ad8c4b13ea31fc15184171daa50247a7902922af2db492f91e0a05340a459c9341166d40a692a859b2052496c5a98b1716ba2d9c56a8d1b22e21d344e3879f22b640541828705109940a692a8dd50dd640a26eacb15249a2d7c6ea8e3ca0535504715c59b0c623e847158303060a2134764c9fd14fa4e2c58c484d8c62166c68d89c71396251c4b1896b1d76364c62f8fef1dc62134a2f4e2b91562ffc4e093e898ff269c00d8a931456451c00f801d134a26b41a78971121e256c7fa8c7e93eb1fe40ad87f118961f047158ed5113749544fa8b4116da2c7c57a8a2514d22a9492e83f706a60bfc44d49f593ea2ce45878ae51a3653d41fb86aa93eb166c76482ff15da2ba44fa8a7515d64e2c5774ed5a80a1dac73690e31d1e5252764d255115624ec4e089d310124fc43a693e89c57269c00d8a93003e00744d589a5135a44444b8890f12b65512625c0a1027e182430685351d1e454431283ad02d2466453dca7b0a3a00941394a7b8a3209bc04d46d581ee4cba33cd313162915d61838ec887fb092c12382bd044506a627489d482b715d4313846f167e2dac584859b035219343258fcf07fa19e434c86a116c62dc43fa8b790cfe2dd43ca91571166208c5798d5b13aa03a40ad467f907e0bac3b287ad0fbd19e61808b3f0b362dac3138edd1e6e253c4e393b9165e19e43fa8b7b106e) (ReplayFast.packedGroup 6 0x2c6246ecd7721e10406196823f1402178c26587f3044a1fc49508a571daa189c329865502022fa44d59401280a0fac63f410195862c7c57a810107ee0bfc13791f111ba39b41d891b09dab3b5481c85d71896451a950c5e306fa4b9c95090bf207251be08291469c73299c0838e3897d343c463089d313b2311c4b58be8a1e3526c5554101944a2b0c5b28b1f15ea29a417f83f7109a23744b483b10202189c6df41018bae375c2ed810128d243c41629136a34f4b043064be99012199433487470ae6069c8d38990940351bc3f9823f0fe22fa45004d7785fe0f241fb8353219a2fda500ca01162e2bb455d884516d9280652b8225065a16e46bb8a012967274c62394b1a7d201c4a57cd1b162935de5618b65163e2bd4598929701c20fdca97882497d31fc419687f917d2189c32986551aee528658b8f2716d935dea508d7698ff1d1c63f54a1a7c63c9e68d89c117f63184413911107d650026bbcd7723c12fa676a94a0940328049f143fd83d60ff2500d4af0d322fa43758a0097d329b45188aab1a363c9c5f454af95d6211455c546f8fe608fc196837d217e1fc497394a128de2c5c5ae8abb16da2d9caae8070a8df1fc43f9946ea5434b9c1be88eb0bba460c1a4820b0c1a1064537814125414b9e1be90bf25ce4b82a50ca7b1896330a973c37d217e4b9aa37d46f27c74f8c58a546fa8de525ea4b949baaba346a500ca4514022c9c42682b8a92f2ac43758ab8a8df35dc5b2546ba79a4e5c413509783a60912748c5d50bae375c25990969bab17542eb8ba71ba9295e5898b5b15d22adc422c2ff1bb1165e27784ed0a72165a11fc845047e13443138e052a66295c4ea88e528d61fcca9886e71d214d6619d8dfd26b151ae57f8b13156e4c9e1d98d1694af4c9c52b930f10514d56a6c8b6ca2bb4d5457c4e919d222c5a711cb5116ae1bf45924845847e1fc4422926d1c461fcca8e48458fe2211419687f325f63e327a0c08915ed3a469af8abb1ed22c0a11fc32d047e178c63dc7f31f190bf6a588b6915aa1c2c594423f8fe208fc19682fd0fe649f474892611e8231ea84bcaa31dd318348ae860898f731ec96e4e91847e1fc43f98f8d0996493c17e832d044a4ddc3138e91008649f4774909716ca2c7c5128ac327e321344ea53778bae40e4068937685fb08fc3f888450c420cb43f98f8d25f60bf4313927d25e24b746e6938b96ee4d1637f8adc85fb17542eb943b09660414974801d04d208541d382fd059d4bee1be8e409f1b4beca8d8f8ca683069c42852e78ca619542e78a2b11d53a46112909713aa27644ed8947112623944bd896b10ca4bc492a8e9125ce132c9a086d70dce010458d8b57143a426c55f5341942a29645a98b1721362aea973d1491f193a465088a55162a2d445b08e9115710bf614b82fca5c3194c32a92e6a17f105c85f4c7ba5c231ec74c52e195e21bfc5624c7b87ee175c0748d5125e231ea6a8c3531aa14b6e0f286c890a319b44288e3ca163038485852c38282040c20b80d3075248ee0b3803480c7018c84950cb95c22ba48498aaaa12f4b0c9cb92c31c7a4e9a6ebc5d50bae11d46eacaa30c1914f620b8419209508fe11f87f309d2201c1968dd70bc6425c29e937d1baa432c31386530caa3ba400e87472715432e84b93769feb505c7218f83853607b26eac32d0bc6375433193f10bae40e43028609020a45ac8a34dd7847e1fcc2748807065a375c96d8ff526fa200486586530caa00749c587470cc63e0c9749304a1970cb491b9417219607b48a89520a46f198c3048605027e145c8b58cc2a19709bc970911d0e7e0d1c28b82cd0f793fd619687f309d2375c96d823f100e493ca348141189220042619341246e189c7fa94270792432a91bc32d02823124a9085dd246e4d126ebc7f3047e13a4403832d0a7a48ec6eb87470cc63e0c52f93f18ca619549c4829d03d9297e2ea8ba70c0914f63f984e925b60cb211fc4e9100e21143f9832d14be178c720837d25b6425c533826f26ee194c32a801d04124c7c0e8938b0f1a14f42a0823ea71749d49d853778bae40e46258106a12f51a40a08c4926ee195484b801aa6ef050462485d71786312c9a2ce8f0cc6390c8a34ff59b9e509a52fc4e90fe6201c196805725b64d1452f880126ee3fd41378021282e447439f94ff0a2e1ef41608248a6ef529c10584172405297e010832d1bae198c9bb95210ca619542618a5ea6ef09bc1be94a704164ba498f865321c54d169be923b28d20504624880126820ff44da91d5226d4d060818417083228ac1a552db900e146496d86632286182c9ef813904da1d14166932f874e4a9e14f83e8a4774df4a3481411892130c2ea85d90caa451c84bc26d24ea44dc5e6c29f17993fd63a386631f0754847a0c6271dd32024a5789c09baf09bc88e873f0a2e2e9c3de82cd276217526eac32d25b637541379417223a1cfc0f6851729421ef26eac5e326fa50ec953841728d113a63f984e8932f011c024834a89d31fc46ea432d865a2cd427487f116822ce43f98b370d3229245428a050ff2056c4cb8b3b29ea1d340389171138e27244e086370c6a251c472898b17f6375c396882515662b9415780e106ae34d45c786e31f11265e19684e91dd22ce43f98b370ff2056c4cb93409dd30cb43f98ebf966e526c59c4b8b9716)) (q (ReplayFast.packedGroup 6 0x412c8a2c3eb25c6536c3a3878f1951447696b94bd1c763fd240ac2ff1029265655d8abf0dce2ae200bcbc30c0a4d248718ff5003a005c721829b282d26064ca80270de22602869c51922864b5c88a92ea9f7f4e5c8e983f71f7d3fd69be85192286183c24b89eb13a2538c26346798cf22c5a7dfc6e71629110e978844310493e3682e84349c734b8c13391150759375e5b6914916c9359698a8aec99bf0bfc1a98b8a98f7165c09f940f2722026a2cbc0a101463592196c13f0832408c96b94368203028c6254015865a040400a84d10ca619543f98c7b0bc6165c8de94588b2f1fcc3f886270ff249bc825859719be4d54653932499bf4d5c4e98c47228a376c9bd45978bc6104c1a483470ba6083c02a859698f71fcc196801509a21954329810118f63374a9d952c99bb20ec1bf82f319ee015c9b847bd9456484a11fc0e1064d08861ab8d60819b01ec03c878c802b040419687f9047e337c3f880cd002a178c11086270ca619543f98cdd107601546eb8e39003a09a420782eb074e47bc1e987bd1cb1375e32a86530046050400d8fbf23e2174c9a54cdda4fa455c9cf880884430cb400a85e3019a08fc74840158fe2337c080832d002a189c329865505fa20ec3f992611bae08849ef840f05d633dc3c782c719860e9a110ccdd0441375e17e801d081e0bac13483a707a607b47058cf699bb20ec0a0801b081e0bac1d782c719ed330e1d88bab9b9e208a110c99512de1be44c040158fe2337c11f8101065a54848a887f303da00540108bab0822103c11081d1074a1834083918297570054012823f0fe2040463d883b065a5484a04813925821894261856d0abe150c3ee4a199432297454c8baa948f284452a8a91175500563f8832d047e54848a880cd0202291c208840f198609cc00a857127fa12e48d340158282005489b4a47819a08fc3f8810118f620ec196952122a2503c7a094090ae204e496086250972007c175953c8ae3012c02385dc819b1fc411f8101065a15c42f18a47019a194c32a90d319ba3e3453340cd8bae40e46eb8aa3019a50240108411020d291e19685710bc61fc466f81011fea194c32a8cdd0fe6412c207826d20f25174796807d0a2207b43a1927f0a8250545234ff58bc617542eb84b3095e033413792430fe6412c2078ff520f2508c3dec1ed1c1503362ed80cd28d2103c8cc45718fe2337c11f8101065a1fcc3de85710ca619548698cdd174a3e3600e840f2801337632a865328d2103c00d4ba592de265438289708ae30cb4a90915119ba15c4012826f14f607b426181d12582088400a91f08ae30cb42b885110ed2469ca36804a8f7b1fc43f98101065a2e943f887bc8ae30cb42b8952099bf0cb4080837f047e1fcc66f86530caa44747c685e31ece1884825840f05ce48dc1348209283548de71c814120460ebc0f592569f1b0dfc7c682f300ae09241258a6f14560b0c10491d5074d44761968cdf0caa194c31387f302021fc41bf87f9223a178c7b3904b081e41e4a2e878f0a224dfc3a38dcd16da4516a5491e0a23b0cb466f86550ca61fcc08087f106fe2e9417990d300ae09241258a6f28d253fa5d2c6550ca6189c8258ba5081e41e497393b099bf1fcc19681010fe20dfc11f8cdf228a548266fc7f3065a04041bf823f0bc640e47b385d715465024208840f20951ef63f98101065a337c91b826f223a519c39f8517081e1ef29a5c0d307aa00d29a0caf505fe2bd4561930586ae36f25d2d04b081e09b4a34937d0a322e943a292e78e8e1e3c6e693d6a4db2ddc8b6c6fd166145167c6883b05e654fa7a0c0a3014204fc04d93f304e614d49f24cdf865a43e411f81012a42198ca0c937d19bb51a40a08411081e312466145718c4a04e430691830a32011a11fc101081a0cb41bd8c95020a28dc1a387f3047e194c2e9834d260a0af416183a7075e47bc3018e3508ee116c244883b1f1908fe11f8101081a1fcc1bd832d192a04142b8890b9216337c5ae490b99ba54da2b8c5e3287640e4485801c847f0cb4080837b192a04142068a37068e4b9c85f80b314564d4428984b90c1a181409c87f10c4a14ec29f85430ae22744310883b2219040608084d10c4e1fc411f916c883f4d2c4e0423f8fe2040420f926d047e3d0220fc7f10fe60cb408084d10caa194c313837d083e083c1a393412a224514706534187d6107ca888c7f24e9107e20f834ca6770ba41078248a5c32db43758b64a2db5444793ca4f1dab274c5f4cc4726dd08fe044949b1559040611f832d02021fc43f9916d17d2189c76a9261296651aa76ac6550ca6189ca5092611e4e554a5f4d16d0fe20cb45f485e3047e3b5474852c38dda2b128b6c7f10fe608fc5f4832d0bc6040402a937722da189c970841725864cec25784ef0ae64d04a589145938e27044a38bfb228a38f455e89e716314d065b68b5b163e2dcc9a08ac2a6773efc53385d3267545b63f987f10bc650ec81c8c4b25d24e244da916d03d94dde52b92e11da947c6a4983aca1a714649ef87ad21a52fa63f9810114021fcc3f893d9079220344e38947292e451252bc417280128069f18b1691bb1f9c3ee82c105e904063f9832d1402178c26582250ff204043f892a117d2189c52b88dd16da28948f08ac3163e29a49f893cc97d31fc42f1937691bb237458b8b1527c2) (ReplayFast.packedGroup 6 0x19341a694ab20960b8c9a6434d8fe60d3420794cf135a2a4c88894310b36127c850434d8fe60d341c0c68b12150d3641e8d6520963afc4ca87b7076249bc48540178482005441e87f30fe2005c2f29161293a0bf4208840f20961614220880485fb47bca04940f05fa0e9c09f81390c421e149c142fd898e517200bc7f31216090414987f30fe200543458d6505fe0bf41f58411002e495475f859b115a0f9200bd149002d0bf600a82410fe21fcc345837f052620f4a04940f027e04e417e91ef00fe0bb4a8942fd8c1e131c1fe860485270054206837b192a0d1c17e82930c9619341a642fd85864f9a149c37b081a2532120c7f30fe2005417e88390526192c3268443098a17942c8880520560e049929381048113163f9890b08860054149864d0c96189c17e88390fe61fc402b92b505d213142649325248243442c782451b720a743c544c985d21fcc3f8934b14ae40ec6dc44c5a802501413683eb0e8e39b4a6594192361110e00a82930c960bf441c84430bca164440291f52055110e00a82930c96193419687f312150cb626284c885270bf43f980151ad2242c19680150fe60bf46b487f1088620e43fc8057130229ec1f58d070c264b5c17793f10f1e1f7c14e92a7052609141d6813f2481341e41c8609027e511421092410d220ba48c24a7b90721fcc3f89409027e04e4a228a57256a1624988869525ae2004177824b053a3a2252bc2e926961f7c72c93550f1526068f08b310dd62db2196c0150fe60bf46b4832d121523aea798b28865b005419682fd10721fcc2628d69099216244c08141288a00cc34988eb0c1e4b5c105849705de538c3f249818c12183496b82ef19a52536a8494088993451c92b444385fa1fc400a8a7b098e110ca03876b280a29ec95a813f18f653841f582670ed6532c1d6873f07624ec2221c7f3002a295c196801f228e132424a925722be4f3217ec7f30fe2005417e86270c9619348258443129a13144c0494da4fa49849d489d3188e4a245cc9313250d13161be90be88871fcc32687f10c96412c221826d098a44c4a6690d1129913161d383af027217fc30192a721b50bf63f984c505fa26066b282ff1aca495475f859b115a3efc1f2c9d528490bf6262862105fa1fc43f98015065a26041f584170a7a52a4a5e80150fe614f42c285e51a0e05041d283e526fa15941058605263e4b5a683c6090c1a2f442b284e6930300543f8832d0fe6131431082fd2812503c4c08d0687cb16142f287f325de0f942734d078fe6280696e927b0dce51c24c0c37d1e9e468405994a926f913163f987f1002a131426384e91c725334166894d8f1a0a7c4f58507a2d647c2274c4c72812503c09c91d921a64a9c9fc941726f9131e03e860f21c5131600a87f10fe613a426283eb0a7a4d2428b860f25ae27ac971878f0e8e52ca262c0150fe20cb43f994090272131426393490a2e183c96b91d9254e4baa263d04b04da41e41d38f2d28d913161be950885fb1fc43f980151bae0bf4313864b0c9a412c4a6844324fa484a221c41720f209b47968c9b14860d3a17ec7f10fe6375c262862124fa3afc221859b14020fac1fb8b992812503c6b289c7027e258c17e837d098e341c1a444c78fe60df47a780b326fa144c283849708ed131600a87f10fe6375c88e8981098a131c8a2914293034b347fa91311c72533424b826d0f1a0a7414f89d1250244dc4c04ff5a81e524c7fa80171c763a5c8a28f2d28cd4b3696691311c72533424b826d0f1a0a7414f89d1226e4c8a966d40f29263fd400b826f1d2e4b5c8a28f2d263d447600a87f10fe6375c19680170c264b5c13391450a7a4474a0792a727f2434c9665145a5ae099c309860f228a145c88e92a70e85502ea0d83a7075e0a5ca0f52e1a5c22cc29a6c83d0bca1d649a642e38b1619f48f782e3292a01fa9c1c9b500fe502c9e1937d2952412a120c241256a1f943f382c7265f40ec9975325a1a24c94210538184824ad43d687e4a263183c288938321a210841628744a1b744c486d9380a9b31a843965067a7162d9271cc4210c9a04fc8338e3929c1533693a92e308424b5c32690e2a9972d0457a8ac300de23bc60c8e08a9832cec5c48abca97b49f49789261296720944e98c4710164a1c1e49313a6262c5a763c2ff1d8d52a62c284ad27fa4bbaa50cb0f15c22abca4bc59b1b31524e3268c7aa8db503c05290d3013a519e93f9459937e3f667ec93f8a86f1e546b053d1a7a22d7aa13ce510f0d1a2e02b868aa8330ec4722ce45104d50561a793e780660eba9d3ce21274e0fdc9f353f19bf60f2450053e18e0a2b729e6cfd1299e1c14a1853b18f1e37ea9d7c2f5051a0a5c1d3539f853a07aa9bbd2d728254dc62cd893b11de35c419e80f3155d4d5695393b6a697028405282c71e5a0ebc1d3824502724fe2992c2bf0fc94c563b29404a6231a4ca228608a5cf2f0c134825f2826027295ac9ab134e26b48888d8b13210b8e171948ea4df0dfc9884b9b84ce40f43a1494d9aca509c75f89d513a6166c62382ff115a253458b8b5d17362da292bc37d11d629bc1a4523791c2219a909d3a913a6311c95a43fd80ae18841fe91ef00fe4a6417693fd049607849be43fd80fa14241fe904b081e09a49d751838b362b928abcbfb1c3145266eb860f25ae47bc88e8411081e)))) (q (q (q (ReplayFast.packedGroup 6 0xfac53d8419082204fc1d683b1175e0a6c3c781d1041a198a283cc7b0a0e0a749d144c782021fc400b84c7280e01e453b80a10b2e026c01a919894ef29eca07850700921dc428c801f0f6a27aa331cdfb23c22ddc53b8add163e4e7417f83532a510f960a08d551785040600b866307ca35a40128d010202028c3d78cc505262a0c36d821923fe108441d87e5087e179c4024db980f63a326b4c0170cc604043d782e30db6183425d94b69897499c2cd95348cc71fc433181010fe643e488f801705260834625498184c60eb2331c101002e0b8c08080170fe2198c302860d22a204e40a0807f013e260424684bb08ed198e00b87f31d0e145c33186049aab53546ee410187ca005c080841114f504063f883e5002e040453dc2fd14de124436e4a5f82d247c48cc4a0b859a1eea3c5c7930e921a6c221c72b286a20921f2c01707ca1e2c66284428f170f943f8940f002e1e2c05180a50f5e0a4c1718a830db612ec2af809f041a073c72583af0272282c41d91ef25e61f72505d3af254e38523c5c0170887110c505883b0fe2503c00b878b009225348a88f4105fa007c25882eb0f6233da221c0170886282e680940d0039110e3f8940f002e1e2c024894d088611d49f9860d0f6204e436e8625057a150c29d87e0929b1814304813f05fa11d4025478ba81e141c3d48e6d141604e445f44438fe2454400b86e10db61ec47968273027e3a3c1d543e5802e110c3f8940f07ca1e2c05184bf0bba041c1bd83470fe6086487c94e30db51e2e00b84430fe20f943f9878b129a502409f92bf274609a410b83a707a607b41bf8be705ce015c124494d802e1fc41f2940f0fe6297c3c5d40f002e29ec331860522861cd474b857087cb005c22187f1281e1e2c1f287f3129a2604149802517a2392c10691ef0a76312e6758b93896a47324c0c017273643e41fec4bb17250f963f8940f1302355401280170fe21fcc93e84e90882126426087bb1c160b1c1fe81d3074e0ec41f287b71012271c4728c4b0fda166c11f8ab29aab260400b84430fe2503c3c591510fe64e6c7a0801f09d212c40f58ceb19fb0dfc10882e7048526063c5801708861fc44c086630a0d26063f885070ede51723c5c01713021e2a1c9cb5516760e4c5b94c4b9a0e1edc72d89c71382251c4728bfb1b1a53946258d351565312e3188815156d1ede92e8b4115ea1edc561478b88861fc45e180170ff2181430484f3027e1e2c95f92e718964e6c28e83a72746085c03e87f30762074c0f6907d19fa2f6c3c7849907ca35a493e8d071bca35526b4c989131623944e49289268135565da91e09a0f2d5459d8d2b16e5312e973941307a60e9a3c5c4431786005c8a190e307a638ec024c04900961b82221c0170fe6110c3c587f1281e198c87c8c4b014612fc74385dd1a0e360c0834c4b802e110c3f8940f0fe643e43c5866314f6341c6258e8f22464afa683d151273648ac23b85350c4a4f2484a4a7ba81e31ec01c8a57803e00742b8478b978618143048a57097e1e2c2b492c11b0a15c252bcbc30c121fc409c813f14ae4afc97383a727f24e8c52fd22b09d1295e3048139027e18145e191430a2215c48ec84c9a7f24e8a221c443014a028c3f98017099212d4541856314ae1fc4a078a5f004a2f6c5e891cc94bf43e45ca4a578886005c4c0c2e30c09132622180a50fe6005c3f884c9129a454474783a704e6073c14944c98fe213224a6ce8728aa198a264c7f3002e110c26487850f16124c5e1809f129a47fc2b285450c0e04e403f8263074e4fe49d0820d19d5253600b8bdb19d51e2e05280a327fa181229ec2ff15d513265e187b322863a5c04f44438fe6005c3f8940f1896110c26486631d1e141c1d392bf09d209a488344c9802e110ca0481390fe2312ca0784c9257e13a497384b100960e9c9fc916288871fc462587f3002e14f43318e8f08860e9c95f862185860b1c36e453d8fe2312ca048139281e005c2648605257e4b9c1d393f927464e6c23a84e88a0f503c63d8039003e0074025846e8887503c3f9801718f600e400f844289d31b8436d82cb0f75134610886e08993503c00b8c7b228611bc02584c59d2e1ed400e446fa44e381a221c4c11c0e1ed400e9431135a269ca678ce7004d110636e8217039e4e9453f43fda20a107487687ba87cb49649ea434d966e49347bf42fd8dc23cb436d424189822f6c12042e38ad2159436d42938dba15b43704241898201243704209aad24d0a00bc0150ff2005c237864909a1005e3f987f1002a005c32485e122f6175c1718209107a090481c9161293a451c20782fc8483192452f8ba70c1e4b5c8f793f7074e10346ea4209802a005c32485e10bae09046aa8017002a178432482412072175c1719147052645ec25787f30fe208248688e91098e501c97189eb00f24a9c28342099aca19242eb82e3228e503c27485710c4209a4a05820925ba49846bb931285c704fc0c8940885271fc4a1d92a1020a4ba49c489bf28b20e9a120c017002a19242f08dd5002a005c324917b174e183409f85e114be184c3f981b3048220e434a8589065a242a120c015002e19248bd8ba70bc2297c96b93f70bae1fcc120853d068a4a8c98f890a848319248bd8ba70c1a04fc3f9890b06fa0cb425c94a6802f1fcc00a8241107a0a4c00b86270c96) (ReplayFast.packedGroup 6 0x25460f482e30c1919663da89088c07130417e45ff84260df47c28e28892f3b9457b44418f262cec6738b2a85330b8c23a82fc842f084c1be86dd0dc2124471441438f6a1d12080c60d0c0a057c0a140778202125c3268017042e0a6432a8e57032a04fc050918f08821ea49c880768883005c14c84970202193432a813f032a463c0f487f10c4e13242208e710f1e0ec45d587b6899302845c94497802e040410b81e9092e1316680801c892f0a6400b8217107604040f482fd092e19743f984b719ba12f453d8ceb0cb22e9224bc1e9092e00744a844978f620bac6748e590cfa523a10bc7f30202085c32a84c50fe2193405186270992125c24c84c108ea336c8a8950b0e7a1e3c2ff44978202085c32686550992065409f84c52722005c3f881930c4e1b6c3c784970136034c73880d507622eac5bb8b4116622d6c6c38c551b75125e28c8477092e336a264c101042e065409f84c52722064c264809b01a648ec73845ffa7ae208c4ea89d312c6311c1f28df30699125e29f84968993131428c8101042e005c14c819519b612c423b853f28b913160808217032a04fc0508017172602840518dd689270a341394217842e1fc40808017092607a453d82fd0cba12f42e6946914ce1fcc5e6801c8927005c3258a7b05fa13143258a7712a1085e3f88017020207a453d92bf0c42326c4bb82fd0532132401293a3042e0ebc1d387f30bfe180c8f787851f060dfc12491250482124c32485990a89132600b810103d229ec95f862119360bf4025922b09620e9c00b86211936040414c8a430c4e0ec41e987f3260607ac9ea8cfd27b24a244e08e7927a10a66080801705321fc40f484c9004a340400e864d027e065473893911d1e36e46bd44c9802e040414c81e90fe213243d48f0d09ca491409c8c4b0c9a36a2703cb1f07ee2bd26eecae523061702625ca7b14ee29fa264c01702020a6426480a1189513260f487f114f61324024801b0cb3188464d44c983d229ec011801f0cb21ec4310897710721fcc99787de85331fc414c43e5967a499c2e042998532040400b83e50fe61324050813f032a4e446ebc7bb0881132653d801d274609a45e68fd909912f3601c87b504da1d143018bcd23e1196632e922b05f90f961f282990202005c32c8dd70cba0bf453d94692455375e32c83e5002e040409f8da9832a36a4024851919b63a3c1d44da9832606546d44d69901220343ab928699d7197490582fc8cb30f9414c8101002e13a467580a10cb2188453d8c9b245533ae00b829902024afc625c13f032a2e4e81483ae87cb005c14c81010c9a0bf453d895114ee1fcc1f24a778f6a09b43a28c9b0a32012a4a8c64d27b624de00d804887cb005c14c81010c9a29ec32492bf0c42326c1f2893702124c0a49bc1010c4e24dc8338951251125de16082bd0db924dea1089c087cb040400b864d05324afc53d82fd04221b741638c9b009612c453b4299802e04040f4c56f0ad61b6a080c101002e0f940f488390f5e162417187e50fba0a642634507966e2bac0378ab883d3005c08083e503d21fcc012829305c608343028bd10a0e33aa331c4bf22f5141e2c28b9283d304041f281e9002e0b8c302860d0c1e050404f84bb08ee1b6c2b182fb0fe6125a17dc83d0bca13bc3ac805483d304043f8801707ca198c2a380a507121fe42f7829305c607bc302860d0c1e4b5c08d814104f2027c6aa845f097611dc36d84790f1e158c625893705f608743f9850724fa1e1424b81e910120a842f284ef138e27341d2804d23ea0d246eb80e9079225da49bc6db0f1e09e4109847903de1fcc49b8d6907924a1c5878b1915c21a6c17f88c926e1312e36d878f08f20e241d887f3092e1794277893700a925de0658dfb1bae251c62585b507f625da6ebce99162925de01688c707f225dc52a8a9116c22b4c941887f06ca08cc0ea884e92ef00b480a83190d36297454c8b90863325dc3608319115924de93e82131ad220344e389c9138225dc4a388e513162feca608dd517ae1a6c8f486c103ae37ec9e082af0302096c46988cd126e140402e8dd714822e3a6ebc3f707f628e40494dd58a7a3ea2331c5170f665374263d2d70c090f960808017098e198c1f280251a0200744a6c13f1dd10f9600b8101098e198c41c83e5009225349bb860f1baa47bc1788ddd003e104466a8e309bab040400b84c70cc60f9402493771baa37749f98dff08ea457c6eb4ddd8142097c53d83a69baf375400b84c70202198c1f28d550fe21b6c17e878f027e1fcc1d483eb083235a46fd882507924a1c4ea89472aad375600b84c70202198c1f2894d00924ddc6aa87f110720ec414b91150fbe1e3c3d8801f027e50241f584191bf6532a331c7a9280e1396133876b0e7d13260e581cd0dba282c1d344c78cc604042638017004a3ba409f801d042e09a49d187f30fe213a453d844105820e9c264829b107a07b41bf8249100a139402b44c9804a36e428e86050c1a184c09f84c89aab48ac8bd4663898e04043f8801709d20f94025894d08ea12c430792d727e6028453d86630fe61e146aa883d278647bc8fb81e89aab1fc46aa4d6995ea2c7c1fb94ca9aab005c36e8ceb14ef0b0402b934a8cc708443f98cea8b2f2cb43c98b2a8a0f4e2c8f044c7898e09bc08087f1002e1fe4a0380790a0e)) (q (ReplayFast.packedGroup 6 0x1fec4d788fb003a007c00d90c10ae124de2ce8c2a8d8f11bc7e786c7286224dc37a8a928d8f007400f801b0096011451586c70dc22f8a363c2f3107e164412284eb0fce1b1c4cb4be39526007c00e801b004e11bc3778fce932f150424a497188de4e947e74813929e120c605446f803a006c00f846f00921fcc9be47bda11a18ec40945db928e40d2237c5db1516007c00e801b0fe625c449b8a930d321ef4888859d08de26ac44d90a28bb7007400f801b009628ac370801688df28ac00f801d0036011462193c308de01dc545801d003e006c3de911100960114816865b1322365c4d685e30bb511be3de9111003e006c00e896d08023f441aa804b0fe61fc44b889a703b62f8c4708b9f1d3a07e42378a928f7b007c00e801b0f7a0dec4cb47bd803a007c00d87bd06fa012c02293c5135a24dc00b93c3205a178c32d85d4a7873f44a18870527854f1600e801f003626444d5804b08de2a4c00b8a8b0c76166c070801d003e006c02580451b4a127ca18902d209a2692816c5e520594f0e3f994ce926f007400f8936a74b1fec4b78ccb135525be1a8801f003a006c0228a2b12de2a4c37786f7274a08c24b7c351003e007400d91471db225bc1ac8c391351472e03c8267239516962d286a712754ec600f801d0036209c02f86270ae315c44d6506fa0de208a9d2cc4112dd4d0e9a18b5a98ef177c63b53a182d6188a29cc5390a7e1a4a815ccf72056483a61ecce912ee1ec461e539b8ba6064c17e538b8bc64e2625b93838baa07a417e81930bb14e0658686611562457403b8b230b3a18ac8264ef99df2208a8e2d1c50dc14a8e1e48367138546de3f6836f064546d65c184bd04260a4c4f291b7009210748da946ea0bf1a3434a81650365264e2b684ee8f3b13f43ce872a818320f42f28758801f311c60c859d101a20242d7828b02aa14b4437806b124a264c9c0800f062e4a8c82f893a801f003c060906d090d4e0660c859d0b5e11ec951cc190b5e14b47c892a310914dde5558ae12a46038424b908900ee2b9a815c59300fa0bd21dbc3b720554dc63158b4ea6ab46ec39e534b97f6429a9a1cac3163e2bd45a781a70c563784853533f8b362cd261bc631186d4cbe1d683a7031a4342973c4c123fe02949734a33961e166c519530f94b64c3a991ce2115e90cfe74e92d1067d4c4e5a28b4f0e9a2d2251dca3b16654c46598848316c94bce2c788dca5df2b9c1fb8b10a5cf1ebc9074df79bee2d02674c97719d142d632890b4a5c7422496ec0b502314b3e416933f14594186811906107514b36574862b15cd4afe23084a6a56b21241e3886ea0bf417c3538762a547402c181876325431aa449d50b7879242da949c317101937de5728afb1bee2c3a941cf4726514a0623a927b85c614726d0c061125a166c79885c11b42003c254526f8492091c17681eaa4af27945c184150921160e258848b09d512b637d8af08913122400f84ad0b0549063748b36a4771b9c5a552338b62489e2ce859b1665484e5ab86fb16a1160e2c184eaa3ef38a41098f848ac7158c2b78694a3eb283c2d950c987920fdc68d82b9219227328f4c37515bd43062d190c08b9b20b458441738ca61734274417182e605c419d51b186c61fea8b1c653096e13a268ec9d506be3472519cae1162a2abc18391628ed71dac51987de8463007c949414b82de052c11851a18ea61d54439499f803e006c00e899ea333233c499948aa31f32c419c518591ca219a84ccb1915ee2c5434d9098a2d711d42605163961e2c645de869b204d457e46a85c68ef71dec3f0514988f216da833d067160d295e00d8a56a28b073c10e51378dde2d4a898c69b223b0d6488e510790e621bc427910701ea3eaa892c849109e21bc44e8253077604a41cf512396a61ba45a8428f851e09ca317c4a50c5d447617f91dc920f010c01f89071491441e43d884901ea3ec2317c62f1efd43b638387091595438e1068292a1b73ff49284e879d0e2d827fec8f31ffa2b6a869cd011e822dd26bdc701165934066bd8d01165d4286597848316c5426658f8ae1060e456c58747cf80461f3a84acaf920fb1c045804d7b8df635ea833caf90dfa2c023e7c4af0f9d412e5a986ef16ad40ee0f2807e8c6718cc84c43b5a1f648ca087d45b021e2ea41da8432a0570ed45d450298d36371a7f7c03f1b411b5658386ef16050f9e2cd89b1135e26e46388c1911f625ac70e8d871efe3cc47f786650cd2152c814429f8b3626c44d7893b11f61a947bf86d51e61058e22a845b23de0a7c0b183e6a05305c40868d369feb487457b4fd99c162ca47dfc70116b93ea63808af885b30b6456e4f838d3648727a0cb2d0e022d82772cf3116691f663ec82bb0e7d3a665d084589cf339e43064e918dd234ec55c4e8d9d4a1fea743c70315b139f65a08ac315ea0dbc9e24e798aca11d47744e5b96ee0efc5834dd79bae2c0a72cc19d1fcd38e629486649c632dcc34d8b6484cb450c30286090a2204cc73682649c2b0bb473e4d498ae63522705c6e90dea2c9a6ebc3bf16d936a609e8ee896ff2dfc3fd4d7b8e0e2c9a680c6fd16c533ae1ba8afe87fb0ff400f4ce796e22d8c3a68b7899bf1c043818aca99bb472428e8ee900f6453264dc2110dbd312e0d28434979b069c55c4ba588ea1b6a53bc3c919bd299e57d92cf15bd) (ReplayFast.packedGroup 6 0x34d42d7863915710a4617882911e5d533e05181af0ca24742a66c8b31605532e1b583671591532669a8aaea9832c7c5618af516b653ac58554bd82620eba49bc2ff126d52de81a859d200d52ce55e9035169152ae69a8abaa95308345f354a7a7ba1eec0518df4a94b2bf481a8aaca3d713f48f5549d860222ba323c6471551290e75985f48d0b0d241a38a430042087a1eec68507b9525630c8c2ea9270fb49fc54918b3a2d12a47c07d00f2187ca48548b958a1c145715471968a2c8c3828acea8db4874a825469814602843df546786022b1aa2dcad100be2b32a2cc0d301353de67028ae11ef22b7aa2ac15f075103fe56487051619011e07f804697672ecc69a52a988024aa2a1dcb390c762d1a628cc51168950d616582bd0fbd50c62f184b71eba15bc8d753b1988e247c40685f70762046c1d5444f8fc2113c3ee51a395ae1d3456945438a8644549d843dd9c1e0f748d152b58dc6416495a8328a38b471436d49038742240c2fc4e598cd23964332498d923a2632a12c9bd15e5508641b881ea83f452427541a9835235e2a0dc29505e9492e26d924aa82f15bc32e4903923a240aa09c56b0326006a8afd15f115d3bc60128ef0a81f1eac3d6801a99b746e466d540ba0b20c943718329060a0f1c82251058042360c882856d0f7550260c38185069d1b1e05186c6a7f30c1c8138e9c994f20946538374995f32bc4e053f78b3a50fa9f9c73f0ad21d0a5fac7b317e914de39f87450a6e146a9f8cec718c127ee1e489faa7db0de464a50dd882e43727e8c62b1fa2428a2b8cb69165215c45ae53e7965a36545b04421875a0e9c0c68420a7b31e5484553d5961e2b848208aaea79b1674826503f966a40fc55b53c996222d0c8268ab4a78b0bfc36753c38c5637329d8c3a92846057c03f530587ae0e9a830c2ff26092f0e8a18bc30135415e82b8f30819f033c8305049a09220225d1c59d211216bc41780df01b22e8a9d2c26f07594df63d2840310493e4e7c98808a6a32ba45258afea63f20fca6445a98d4616a21d1c43d241107860f083a3263d4d169f68b78a66712f48dfc5d50c9e46be2ec939b0ba9451e0c2868ea27f1e4c55e511783d20bf2888cd57168943fe05287b3227d31be29b91bb18dd428e5a8862b168935ce6b990889ff716745a28fd196961bf45914fcf88220e9a7a0c7b31c731ed400d42c5a37e0b14701c411003537465a7863b1681108e6e8842308aa0b9c11a86dd05261eea211c187084629ea6e8c45d08ae08d488b86dc9b8b17742eb84b70bd9355e37d8b4a996b06547014c79a58a1fea4b6c79316e902762d1896c8137026c04e409f9a023d0204ec09f013a006a637c7350db5306e099860a98174ccc1cc4c018ed2163c3ee4befa3de104422c4be384262672549c7b10f5e006a53fc6930d2216442f54a579ff61772515c7b31505286e3818ac6940f2b345908705166d280e5d58b78935b2d1437f8ace93574d145b249a996962cf455f8b5716ee18a40d38dc485ef0a3417b49a795f60c1c57249a58c56398c4cfc2b702a526463c7918e92e303cc5de8dad211925be0e5821c92db18ec60090f288c3212c7c484610b6512464f291b504262e0c24881910695258601f80411ab228e215bc823056e209a4add08b15c9243e68b881515c11dce34c8a068d8f0294210463989062ac22b8c0271b7511be2a3801a80932fec48d90a4804f31546ca401f8ea6202200dc01b003e007401380491525097671c85ae804f009c7e8846f0dee3f3a0d0c47913e501b62d1863b0bea17042338502804f00ec4d5897118e2009c15c89a68097235c022c1a100d9009e8a3801f003a28ac00d86c71352355c00e801b003e01140138971135e2fec0258a2b04ba1b9463c8a9284bb2fbc4b840458d8e25c44d78bfb228e007c00e8a2b0036097431c8045134a25c44dd8865135e2fec2378fcf007626ac2b88a932206267c3b383690ee62a2c8798827181626b2363c971135e2e7c5fd803b13560fdc3638a9318de42f23b9c8330c22207c3ef83b121fd1b1e01d8971135e2fec53f8cb5135515c64b889af17f6007400f801b009628ac31c86de808b11bc7e793a5007601121d1c28d0489011602289af17f626ac00f801d0036451c5158c61104e09766ab89a8807711bc7e7801f003a006c01d896f06b226bc4d48bfb17c500ee2378fcf0ff626c44d7832f17f62f8c888899100760ec440a42318a221dcc30a83a31ba100ee4c8803b0d8e26942378fcf0ff626bc5fd8823008b189c3188a57135900ee00e801f0036012c515878f0076267c3cd86df152500ee2378fcf0ff626bc5cf8bfb17c6444417f8e650f1e007c00d801d0ae209744b689b1188e25846cd832f0096256c022890f007628ac60d83eb143608c41798a0321462a4c4d387a3048a399c43d81d306420f34a52886e9437007400f801b1435428e8d783a2983711bc7e787fb135e2e7c5de89ad17f6209c605c62714ad09762378fcf0ff626bc5cf82ff1b362fec4d888fd065e007c00e801b12b600ec5ce8dfd0802306c74e878f1cca308c5c78a7f022223345498fd5220607f41d08e2504fe09725f1c6c7134a007c00e801b26a20fac9d845718d8e26942378fcf0ff626bc5fd801f003a006c2f78c050cb60fac9a891110ae226424cbcf571a6e19a22b8c46f1f9e))) (q (q (ReplayFast.packedGroup 6 0x9de15c8b1a84eb0bfc0ed88ab246d090618f8320847b484420a86e1222e0d14903423b832a29ea0cecabf01c21fc45bb823b165a015c0ce8b4b002e01dc5838e5b263a0c044e38b8b11ca0d5c11f8af103a63e6a0ceca61143a18ac81a89431832251c5fd8967138e19a4406819d079a267a11dc7f116ee2afc3f98b6127162da400b8699169640d42ce8943128e410c5fd891b138e4dec6d390a4846b3bc4937421795261b7a0f5d39f03d601f4a92417391922aac1b38ae0827b19249998c810cc63372068c0170fe204f4068837f10760bcc6be81730412030472b953f0c12181471a8cd308b6063400d4209a37a1a2c2f34173802e35f42ff82f310760dfc8de85e10bc63314a9f8057003633dc62186550db24b0430440d1827a005c0b9823501a23d747c786551525034600b81730bfe04f406882e9042e034402b8209047a04f4174807705de09d411a81d081a3015c11a801702e617fc09e8249048a034401290e3098a195411bc077100233742eb40d1802e07ac9cf807d046e17843248c8101a2355211bc35100ee4c3c70287f12a223834a928f79188e200c5fb4235802e05cc2ff813d041a084410b4209802e05cc2ff813d05d20824123820d042f005c03b87f104763314915809b00360cdc8d786db27be03a48e485e10f1e13cca9895111c1a271c4e4889313162f5c9e34209827a01dc00b81730bfe4c3c3f882350dba1e3c3ea88050bc254443558e0c82e7005c03b87f102e6015c104837d04263e6c6828ef1052a07aa104d30f046e381410b820904ee03841208e21259d09de55e8ab115722acc15c90b70d361d34241859b063109061e480e11a2e362c96788e516763b3c57d421795c2232451941738fe204f400b807702e6179441c8591100a17fc10b878f261a3b5411bc2411585085e36e82390fc905cea9895111c1a271c4e08bfb260e1a6c3a68173042e526c5874217928e166c4f38ff482e72ab45f28ab2827b005c03b87f1027a05cc2ff927d042e08dc120ce3116164b545a08b1f1d962bd211bce05098e03847a28367259d085e55f8ac3227e2ab48c08aae82e704f410b801702e617843248c8101a3198c0684173802e01dcaa395312716388a09ec2170042005c03b837f027a08dc0b9824104ee092c67e8057003619547ae427786fe008400b91d503d601e401a917d14f606d4229423786fe20f406080570bfe08dc1254173802e01dc3f885ff02e5090610b80170ca612fc7ae9215048104f6173813d107a085c00b80770fe217fc11d817284831fc4a7993d724fa005c03b84bf0db61e3c654840120cd08ee010823b0036482c0f482a08477195413b4173a17205cc7188b0b1586358c57a41738a9e51da09ec2e706fe085c00b80770fe220142ff813d02e6179c85c83b1048243e488f8277003612d4149823b09d505ce010817304ee006c90582a185c6469a13bc023014636a2120c1e90cba06540c48456827b0dfc40280230182178409e81e9250a13a209ec2ed25ae030401184970c120b8c09e8602846f4754211421780ee005c10b84d10dba07bc70287f1046e2dcc5618b7715ea4bfc3c98220846f01dc1208025002e134436e821104ee32bc50593db042e1b6c23883fd174a1fc43c2927d046e0a84263883d035e125c823845a898f4c3c653916285431fc493e8785002e09045d28caf1416009410b84d10dba01dc36d84b104224f6c13b823700ae0a8412582d1092e4c3c7a28b99041243ac7de449785da131a150ce0503a647541508f45107a108a150cb99079208246e9423780ee1fc41bf823704720f8c98782a125ae181c08d8df72462125a268c017048232bc505821700ee38143f8927d0f1e341c268821112ee12c402b8249048a0d441bf81d3261e4c344ea89d311ca23c46238f6117324b92683c017174a01dc9ed87bb0146454a10bc017042e279405180a10f7532be012922b29ee13443708213294d282e3f88241002e49f403b8a0b093212c49eb8d070bfe153e702854f2171282e93e86e10db6084c3c78e0521720e4c2a78e311fca2c2a2a7cbb50d360efc55692650d9d090600b87f124fa01dc04d90e3041a2f6c36e87bb0582282c0508caf0482457425b8109083a42e41d8854f06fe114c71a8ee88a9f381484c9511077e153a8aec01721c6083436e87bb058201dc02b824906fe551c8ae95308483005c04d820d048217845f38c8100ae041c1be82488483005c04d820d0dba1e3c871807704820424060841d261e20944ea89d311e2311c972837522c7125c57d4caf802e026c871820d0dba1eec0508a0b0f1e1fc493e80770c4e458c32482410212030420e93c1261e275465788f112c64b941ba92b6a2c7005c871820d0dba1eec0508a0b058201dc32e91632736015c20e824906fe49a25d2c50d1749358e92e8d62a17349f494490b924b14a2652989d513a6258c62392b7251238c45618af51ac74b546b18b40a173497440589c117f653fc3188bf397e642e457f54ff95ca2cec57d87931a15457637e915c9743117422a8187174153ce5758af127031bf45714a3394662bda934d30f24d254c4711ce230dfa4e025d2d4f3174a49eaa7bc4bd0db553ce2b487bb29ce028414c54eb85fe43261b290c8a9c70bfc1fb8c8698570bfc61554e195a21c145a854dd95f22b1c3828b00a9ab) (ReplayFast.packedGroup 6 0x40456f8aad1a8e251c4e38d1b0af22bdc1bd834304125372080cbd7161204044ea8947047a2bec50dcd47155915e68a78808847b1fcc5808aad294a038400b8de327162be2080ca1b17ae2c243f98b0115fe2b7c4fc8a790af22bec55680e129362bdc1bd823d06920d1c0808afd294a18ac8248c19128e209c15b875f12ce271c4068be5081504060828017043608648e081030ca64ff4080423d87d6209c3158afd047a005a2bcc05f07d62ab4318949b1a8e2bdc4a1837b11f615e263fc6270ba641ba624c637183741743344be58c6e44e25ebca1b174a2ab25e1c6e916012e963fc88070fee52fc69d80e1136230cc60c8c47065e1fb42db88091b7a11e465e4a95a3ee2c0a007cc19001e422250dcadf16161fd43f88b011612286c58587f116121fd45808a9506d22e9457b4a9596162a543fa8b010fe22c245d2d21b172b1ba45814a9596161fc458487fb0fe22c243fa8b010e022bdc4dc8c7d13620cbc60c822515fe27e451e909b1559297e18280db064928de4608202895b12b45754a3391ca345a515c5df237d27ee96e85b088fb3cd423e46ab8b721aaa04fc7f9013d1f661958ef48f3b1fc4a3e44c986ce27ea160c6a10f39051e16087d8828b04ec26441358f5229aa04dc135013504be097809a827704ec04d41038206026a0a0c141013502ee05d809a8047008c0a240218042051a505c0210289041e01081068213008408449a99f4a2b724cfc80d158523d60f1824291931bbc37b8ad89053161425984e690074ddc572480196662acc07090488fab2d3c5ad862916811f1e4598afc8aef2ac455b85771d591e169138b4f15ea4b945618b4111ea03cc31d8d9c8edb2ddc55f8af1108a2c6a39cc59d16211cd613682ce8d8726a458d46aba68e4cf42e28d2101e62ac2331c63b15ca180e1fb8b0e8aef2adc3158ab48a9f495c8da44f78cb20f9a268cd2b1b123b048ad44c79a762aea261d2ff25c9050e51b80b3013504de96b8cda803b1fcc3b28137003a2dd4069c36f157d007600e814301a6056c09b81430dde0f061b78aba826f00743f981430eda1d943a384c3026e2cfc3778b38826f1d1c3b2876d207a052406987f30286007409b84c302b61fec4d88c1918be26bc5fd8c470b3601044d986ef16062db454a8ff71f960f046f58eeb1c2d130e5bb907716e904de3f9876d0eca034c3a384c316ee2dd468f8e5b101500763b892d7207a4dac324801d0c12146409b809a8987050c3f984c316d6347c0a1876d16da034c3a38dd71015130e3f980d3078a1d1c3b687f3098e1e5465387f302861d1c3b685ef01a6198426387952302130c1f5840508061bbc5328aa1163a0dd44e08bfb104613441c785b902b513463b892d70f2a1fcc41186272286029c3798b3f15b600741bc8a370135131e3778b7889870f143778af3060e1004a1b43c58dde2c22135cea526da270a00ec1430ee24b5c9b5934923721ce400e826b0c9218240128aa305b3175c2ee85df098509ae10a86c303a1050e16c81430a2e1cd41358cff003909ae0a187712371050e16c877101a6050c135874519221b72135c2d90f66537c00e414384d6050a16cc77125ae0b6404d914327b61464310814285b31db43f9877125ae034c81e8747026e18249a4860b0c4e1924326873500360bf48bc849905b22de45a08af506b205f216cc3c505b205f47bf894f12c6311c4ea91e9149652fa16ccb0905b22bca1e2cae515f60b6620083bf1c8905f62cd8cab0ff5034e3f984c702fa1934325903d02721dc496b801b0c1614641368735193229bc3b791f123de0ec480190dd0c921db43b2862709a22ddc5bc8af5163e4a441e280d3013649fc0e981e305b2538a1e2c4f7168105f62638627207a1dbc3a383c502fa20244e08bfb0a9e189c09c882707d6180c8ec816b2671153e41383eb28ba4efa0bec3c5098e05f43138c7e82fb40f409c83eb18ea0f143a3880b138e31c43b2876f207a131c31383c502921d1c0be880b13822fec411907706d20d647a5947b238d05f6313880b138e27044e5896317f625ac411878f1a76208c15b817d14c22d5c6a086691eae417469b417da66e1c1c3cb817d0f8e19920bec6cb1a76294459283351c9a2cd4772835902fa3682268c7470e720ebc1d683eb28310f163b68765098e40f43b78b7716b62de45348a250c4e0524268854f15ea0d643fd89b1135e26e41978bfb173e25ac89382ff0cd219940b885771fce0f1414390611a6d153e09c84d107624e94313866289a3189c09c84d10a9e2bd4331d4290c062c7c624933906d22d040b4846508461c1c07484791662034c5ca454f954a29a4512814905fe0d642a7908f0ff626bc4dc8bfb173e25ac89386690cca05c42bb8d368c0704e486e801b1ce210640b583af0e72306a2a7c3690ff626ec43289af173e2fec4d8832f07ee0bfc4339127217a421c21a82810372067c7a644d1a7224e941379217032a47bc3a28b1f0ace0da43fd92e914de49fc4d88af503a65262263d03d0272131c9d2816b0c11131e81e8139117e1dc43b68bc3098e026c88a8a5e898f2f0c28b860d02be050403f8e930135125e2cd89b28847166c65b87fa87fb0dbc9518cbd13f50f9e515801a868b177c6634321880e3994414431b8636203218fc9af07ce2fec15b42e785163b0a150d0cf2179)) (q (ReplayFast.packedGroup 6 0x1a54348858f19e6339c4028351046e038498986232742363ca2a807099e728fc3a3883f1c2e12fc6e984b719ba38846eb8cf29c43201c85a87f69c2f201c3a38a3f1b8645ec67385dd172e337467981051b06383654994f70205370e41f864f0ca2374a679cc9d147e1d1c6e18cf3107e064c3278dd299e728fc3a3883f19e637de3d790fc99e7201c9918a3f0e8e374c0c28cb51bee33cc17984590a7a0ec48474dd3952645a400d4dc39546201c9918c9d06c6132c51f8747097e12f42e98dd3162a37dc549801b05d61f7c3f0883f11f2164c3fd853b1362181c6e14df781d20d8c3fd89b1135e370c5cf894d1bfa2c026ebc4bd097e041426281029ba732741b987fb1362201c9918aa31cf2370e60c8b5f0eaa2a445088a55100e4c4ca488ba31b530c249504da78a76164a6d1cd7d003535de6bb8b509433368c5af87611431368e3aa874d148d36862dc86311aee49326ced1a30e1a33726bbc74d16a9358e3228da29a632cec3a68b3699bb2cac3a68b269957104c20a801a994f329c64e836b2345329e56e836b1585327655e874d15713206178807e974b161c3ee4af98c56287a54dca9b0316282a54dd3630316008a54ac2ef0fcd27a67c283468203040457c8229161227a43fa907c93d32c2c11487f713d22b7c58483590ff626c460c832f188e20243a38aad01c2327483049e984521fdc5858b0913d226c460c8c47065e20243a38aad297e038461985b70fda11e46988dbc943741740d649e984522c240808af913d21fec37a8ac706a22a5233fc35905fe42aa26fc7a907fb26743b58c90867f0bcc89087e1107e23e210ac641153500ee40d803a82030cfc5818229161204046558b0a820308a440387f704522c2408089c718e20f12080c33f1606040410a8c8115ed08561148ca71611040610a8afb067e2c0c0808a1b04522c2457f87fb135e2fec0808c931b3a0ff210ac33f160608a458485b9042a040450d84df084a2f0c080832b04522c2457f89f914f228f43fa8e0516161fec83b8ba51ea226c44d789b9188e2fec5cf896b1cce20347318f57079a19fc2038fc91a6e364233fcecd1049137e1148b0915ee329c26f4215867e2c0c1148b090bbe085433f8bc315ee1fd46bb8b0a8cff085419f8b0309be1fd4585867f188e32061148b090dde1bdc5838ac7182b20fc2c882f31b8519fe50d822918622c2226fc33f16060ff61148bc31611085656f833f160608a45848bc30bbe0854556833f160608a458483fd13623064070908915fa527c3248c81096612bc0828cdd238219fc3778b0687fb08a458483c59a762ab210ac33f04522c2457b83c5160e08546d78aac842b164419f8af7136226bc6238bfb042a189c32892f5281e0ff411487f71c5a46ca1fec7f51a362c2a10ac9b1065e177c19f8b0304522c2481c85d50bae12bc0828aad0206470410a86e90dee2c0456387f503c60ba4585824509be0ff21e2c229078a2c0a19fc33f1456040419a84b70dc207bc3c7822916122ab41b187fb135e2fec5cf810104522c2455683631046189c6e280e91ab128ae25b8a2a943708a41ac8b08867f286c57d8c150fea0cfa60acb0104522c2494a8da11436358c1958afb182a0cfe114833e982b08a45848c151c0a477434d8b051c5a1ea48cf4da194362bec57f86311b4226bc5fd88fb1efe357e24c8d5e9b4308a46a78b089b3b18c41148b090fea2c2c1ac831f0ff5358e1148b0915ee0d7c3fd89af173e2fec1958e0504522c2457b835f06564c3c4c8930c9aab104c9bc4a1b94362bea663c591107e33a45498a8293d308a476c8b088af30fac8da42299d7a08a456f8071160e331c2ff86ff158d08a6556857915f64b441959265198e1b2c53c8a3d1c0a03841ab8d471286252c5cf88fb112e21546ac8fab1f62045c4f49061037221fc11490d48af3331c9c587f316022ab40388af901c2378c4a389c70fe215e45854d2183de35c2104cd931832259c6c44071955a01c46908af680e301c4663883b237a20143f98ac722aa0dec5808aad15be418438288e915f230b49c58d4715f501c603885e50bc62bfc5568afb1eda0822038caad15f2348457b8d55138e331c41d87f1161620243a387f3160201c458287a9224254e26aac0e1128e378c75e4d218fe22c2c212955e9a3f06440844d078396079a67fc0ed01b202d62d980b5022d30fe3218c3e99fb12dc98b4cc78fe6331a66dcd47192e346a663ccdb198e040266dccc715be2c0c67e8cdb29ba1a2c9bd4cfd802e2bf455687f116164dbc67cc5db138d336e1bd834326f5331e00b8afd16022ab41958b030b3a1a6470286ce996f156c155887a80770bcc2c891ab0fce1d9c3bb877f000a33e498f81b10ade3cbc22c82cd007530561ac8ade867f2c2c5848aad06c616e49688a79147a1fec23289af0c8a190c5fd8b9f196e2e3c2038c15067d32de5848aad13f229e46638cb71601331e2cd8363197a32bc5d487fb1362311c8094cbd81be30ca65bcb09155a0d8c2dc92d1065627e453c8a3d0fea2c2c70287fb195e49dc23289af079a0f3c3228643173e2ea48124a1b84122c24a5f8a1a808f08640234a1b84122c243fd89b11832286a657c7fb1362311ca268422994f1fd46534cab8fea2f0a653cd4116152f5e1fd8e16847b1e641fc8824841316e43f88b0b0fe6) (ReplayFast.packedGroup 6 0x26bc6238b9f20e201c2357c0470e8e28fc6c786291a622a4c19a45878b0e006a314c80726460d646bb85d11b4239ec44a87fb136226bc4dc8c71188e2fec5cf915712d6387415b89611dc621c45af87611f910e062e88e6319a101c661188270ba228fc3e08637143201647db838100e1179e58283818e9a2c02038ca5d23c9011e40380470e5e27948d18c3900e20dec6aa80710d5e1cbc02384cb147e1d1c1bd883b0fba201436d855f00360e042f34071900e011c66c91a300e230e22e8c75f0ea62d7a038c80719b2329c8d1938f0d5e34c43978047147e1d1c1e4862900e20fc4044830110721f7c168859b1f7a321c2e8891503b622b438c8b5e8c5318a451f872f008e132c3578cd91bda45e400d80250e8e10648bc93af17261f7c0c58ca49bdb130436d46298e5e1b6c51f8cd9271e1abc6988807008e132c24c84bb25ce20e46d080890c5208a46ebc0772625336639789e48d5f38346f68a3f19b21abc6eb834e99b337b47068105069e084c1a480a1097e1cbc02384cb147e33641bd90b50ffe40aa66cc80719ce3834082834f04263362706cded2422201c25f8e1f003610643978047099628fc72a821323463b946bb902b1c1a210a772c105100e42d461c4e558e5e1b7270fc72f22f138364d280709b0b193c328801a89c73614a7b810309c537b639786da9ba7084c36f4cd99c2e011a668c2b7143130e63868ce68e5f1cbc61c938e8e5f011c4038cd119ce28fc549872f1a6204149108e169873201c61c8cd1947e2a4c3978d31020a327485a8d77134a08a420c834906f6307ea4d938e8e5f307c397878f1aee36846ba89d513a627644a3896312d64cdc2dc8a3f0f82201c7118c5f120e003c9894c1f947e1cbc2dc8a930f1e011c2658381271e0f242ff85d0870328fc1c08a578d161d349e8472f900e28fc2dc8a930f1e011c67387010e5d17468d184cb193a1c142e894dd00ee31445d544e38dbe086c52b4047947e337402380f18f5e3342023ccdd008e383469884e3147e03c425886db05fa1e3c60f8cd91aee02246ba822913a61064623834906f652c266cc0552059307e64e8807147e12c436d8ce71c1a34c43c784e3194e1fec02a89b1135e30645fd8d751aee27cc23c8b8881e328fc66e80f1183e32f65498cd90035307e2718055193a383440391a3183e32f467387030ba22c0265eca3f205a01c44d28d76983f360c20c81448b873e9c3fd40f1893233747068d31100e138c6538c9d01e2170c6738da102f9170e7068d310b8635da314c5a31caa17022e1c9a50452201c03b859b1a6a4c4c4a188fb1cb903c62718055147e1d1c403859101e2170c6738cc90bca20e400d84f1031248fc24a45c38c4e12640238e0d1a62201c2718ca70ff626bc5fd88fb104e17041f585a3069e4c4c10d864d003503c651f859109c6015464e84991c1a34c44038ca70e8e170c67386290fba1f8441f82d1271e1fec4dd88650b360f440be8cbd01e2190c6578a1907f210dc0868c328c53011c40384e3194e1e3c36c834f07d6307a2e1c5910bca20e431440479c1a34c440384e3194e28fc3a38ded093212d42588047271e01540198dd319ce170c66485e50b2220e4a09862989e22f4434645c381d234c44038d7729723ba498986290b4639542e14dd381d2166c1e840479bda12c425a849901d23834698880709c6329c51f8747008e339c6e98d8f0b2220fc0d781930fba1a4c3f3878f05e24b5c3de93129ba703a46988da11c3d011e655883b06f6374c02383469bdb383440384e3194e015436d878f100e03a46988a3f1bda40b44f98ce708f2108a6f6c8071b4237b43de87fb2626388c6734e0d947e12dc6c18ee5020a3832772c80709c612dc02a8c9d194e17742ec86270bbe178c6bb8ce70ff626c44dc8c1912d619942b980e1283d138e51f88070e8e138c1bc938f06fa30e66a08ce689c7084c8eb8e291872064400d8a93057e4cec64d84e30fc11cbe40384cb0e5e1fec6538213100e329c1a88a3f193a015c1b98c41271d1cbe51f89af17f6209441183eb0c4e31449268ee525fa1cbc5698ef186f2084c02b8c409dcb04fc81192d70c111cbe3fc872f160105a60b486249dab1954329801a9d83337475ece0b1f7d3ab63ef8e890f7d395e5ae874d16cd26969e988071cae4e3c4d280d12625395e4038a3f0e8e0bcc41d87e70ae60344989862b1fd126964d28367193926967428c9c8703028451f834306f6105490d8349068e32740828033043217445c980708687327411b8d77100e4c8c1a18cdd147e14f41c08b5f0eaa284452a80e106ae34d44a1894b18322fec42a896706460efc0388077134a4c4a1c0ce2329210d0e11b8d77271632747b68d30846f28fc3a38343046e363a1a1c80724aa327400b9313292203841a1853d1156250c8444343947e0dec1a183809c8b44345d64e2d8e3617d2711c07701a2388604482289b3b201c3a38a3f1b1e08dc673883f224228fc2c88d9c9c2f1c348d14d8f907e2a4c87e8dd2846f08dc51f883f0e8e32746c78cdd018245841a185910ba21f9c03884491ce1363e51f80e11a62201c265868b194e468c02785d100e201dc9898c5120ae365c074932319e70dec64a45d1900e329c69883bf0602252211bca3f107e201c3a38dc31c2e12fc25e8dd3035e38840c885d1193a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ec5884cfb8c762eaa66ed3550db50b261d3932f08420b2436e4cd9874e106420b801a892b179427884ef08e21252142c5911072179402a902d09e211c414284958fe61252668cdc10be9165e7bf92ed129d11065908b41171a2cda0ecc4411fc2110455f80e116de076457882ff0b2e01dc668859d2092422438c90068b2f2afc1ab82ff01c2201c1148e5b253a329420088e51d9d076622092f103b217fc9b241d983b20dec97889a1192a10341a3937904321104978878f0fe633845c9818b150507662208abf01c2201c5b787a125e23d143b6952307920d9c583807719a216744068b8b138e0c1447284c903b217fc56c44418f26110466c8ad688834bc43c78441066a1fcc2cb86fd1e8d11063c987f116e64bc43c78b3b0bfe1fcc93e8f4701a21b6c4048cd10932270431d8d2b17f611045aa80c12769336637f87f31e8d1f163188d890cd21f144e790b299a32d2c3c98b48997336b45de4ca79a1226ba652c3bf102932764e389471ff616c2132c6590f52331476a82650035321e3d4873e98ef02949c64c4f8f26379261cc3cd19f6407260fc21510f642bc79441d9953a287453081d906ca0e2468d89c1139a2fec48d8865042a307c117901e983f47ac2fc85f5024e18fc7574a998c42462c3f04191896e1b848e281cf15322e5c2ee8aa3020e064404483af02012a6637091c5039e340c19a94310f1e189c0f491171daa08ec328818f01122a644d8917316fe4efa54ccc19075e529252bcc3d205528fe5a59035157d28660f28244934b0b3496f499387662eda4c2c0e1156924fe45982289173271c4ea8e6310e122562d188179f261c948ac4047808e32723ebc9930f7d011e0238c1e8c530b443f145e78ca23c5a2e8c4cb1d7915ce1fd8f8c88a744cc406428580f6163c29f901a846f038431d8da4811b498c4114047846e35dc1428807011a339c02380172626114c51f883b24aa32e43e087470ba21e3c3cd87dd14ba2a642b98a8f001e259a2e8c59d10462eac4ea8947115a0c5c8444237900e02346738a3f046e03043454237a346201c0468ce7046e011c51f883b0e8e01543828cdd0b2233242f291610fba3a6c3df4453947e201c0468ce7008e189c00b93130c5635dc11b916114ad02361428e0b011a35dc142804724aa132c22986e916be295454892630bce26c44db89af1372261c4be8bfb12d616fc71e91030c5618dc64e85d105660abc639944b0e6516ee65985bb094d17462e88a3f0f82286443d90648bcf3a441424331866224ea229c08d1b4235dc2658285008e32e42e88a3f0f822eb437482f316be2a4493187551c7a39ec4ec835112d64b142f383b11c3636243348ba9033224fc22985810a8e32aa2f3c08d050a1ba46d08b5f1b9e38f21b1c83f05e60d0e2c887e6811b28fc023808d0b223b02142c0471cad023651f883f008e1d1c722407185fe313c40a4047993a201c023932300e2339c142938f05fe02344ea88e506c6034465391a31bde0d0a046c363100e011c991808d0f1e01c46738b9d070301dc1144363900e011c9918a3f011a2a4c0b6878f0ba24c4c142938f193a0d8c4e389d51046209431f838086c723944a3880700e2339c023932306ae0bfc1a180e10b3a36f416bc6bf0b690ad64e9908a850b201c0239323011a1e3c1fb8816811b201c0388ce7147e023441c8d7710764e3c02393231c4652c4989813da6962702046c807147e01c467387470fba15cc0468229027a32746bb880700e2339c6eb8a8f02ab176c4b4413d900e01c4673808d0452011c991807726260bfc2ce8c9d06ae038484489431296251c4558855138e36f468d86b5046e4e3a046c807008e4c8c200808d1aee3274403807119ce0efc1c4804726462edc1ab8d311d0a178409e9312811b201c03889a519cd01c6038938f100e011c991808d289e2e02046c071271e011c40393231a3a01c402393a70ba2308c046808101062862046c071008e4e9c9c7880726460d7c5c0808d13762194142408d8ba201c49c7815519722ea44538807008e4c8c6308627274e20946bb835f170226bc4dd8b9f10ca179c04687a1056a0aac5af82d7086e03a40d580f31a6231dc1b145e7900e011c9918071271e2e044d78b9f18c2189c9d38c2302aa35dc1af86cb1972174450c8bd702fe42ac69882d70612179c5cb8cdc8bcf21bc45c870d04050556038938f100e011c99185d1170226bc5fd8b9f02aa4e9c6498e6318c2513c4128c231a62189c50c82a3056a006c16b84bf1309055664e8807008e4c8c038816d271e2e044dd8865137225ac4d78bfb06be17440d393a71912513c21b882505562862038c15500e235da1c0c4071cce28620aac807070218a402393231a9e06bc51f883f0f1e05b42e88747100e26c44d78c19188e2fec5ce8823104a179c31384070e5e1a4c3f382f1101a4b5c98990890c7e055450c472f835e20fc3eb858f17dd0e0651f874700e235dc41f87dd0b2236741b1c70119b901c640383812626198431483630ff626c44d78c4717f6203403883b10d5f104473b4363900e011c1b193228703201c023932307021fec1b1c36319390e0631589af137231c45fd896b1c3a3d5c1c046298e8e28fc6c780470c5234c43578cdd1c2e28fc54986db097e368a038c807008e4c8c2f38307080235dc36587fb1362) (q (ReplayFast.packedGroup 6 0x1ea44ce820d233a42d405680770caa099498d841b248e148c31240ad8fe2467485a87a9271605cc9a180ad0bae1ff4057812f14d639b48c940af99ee0b44a2c803500f605842c981970fba0fac3a38809138e27344a388651f7a1ce4a6440ad8fe245bc0c7945901aa033c7028d30815735a45a78b1f15ea2d0417f83531b6d021633180772619020e6dd8df3164d02065a087d52622165a02eca8715d5016e02c8b430b3a2d5c1ab8a0d16b642245c590491286252c1e7875b115621542d5906080570164015849b00a5016648b8aa10156016400b8a8880b329b40f68a85015a02c402c8a8d0c620554335405994da0204041805b010a016402e80ab1bd607b45428917154218ec05785e51502127c0708da4815f245c55080810106016c042805900ba02ac6f580af14e20a7453a837d0fe620145238839176d0a7653681ed1b2e2a120f6c91715420a740578a71122e2a840f6837d14ea0bfc536835114f229f41e488c5146624520f6c917154202ac00b8a89153a2a3453c8a7d0fe22a941e481ec953b379448b8aa10102020c02d808500b201740558deb10722a743f986e7148d379648b8aa10102020c02d808500b2017472087f31502291c040808300b6021402c805d01561bac6f54a79922e2a84040808300b6021402c805d015637ac0578a7114f217843f991bd148e2ede3738a9c94f302bc5388917154229e454e91bd0bc61fcc02b81ca94f3245c55080810106016c042805900ba02ac6f586e7202d02ae0578a71122e2a846f280ab150a39dc55289171542391c544807714f20efc2008bb714d9391e0558a851b2e29b21b2c78f12c6391c72e40ab922e2a840578a7106ca2a342ff8a75145629b454080ab015a03841ab92dd1d210d9648b8aa10cc239e41b285e312d229b454089471d23245c55080850106020402e805900b61fccaaa8a469cf3245c55080af14e239e453e80850106020402e805900b61fcc8de8a47153a4e2437e8a809cf339dc55280af14e2245c55080ad0bfe29d41fb83530792114a73bc9171ced2ebe41f84590fca06bc5d74d25936226bc6238bfb1a4a202a643c62717b330744114bc18b123a2c346494d929a1fea5d7c589003500ee01d83629533026c03f4a9180660d3a4a6c9b918fa430a48bc9170ff626e45368c7d122e02ac05690c2922f0dbc53641ed815a02c43158c21101902be040808300b6021402c805d015e37ac0f686f7154123161e4954c90fb53c40f340af815e07b45508bc1154a1c2454e8ed9136226bc7ca8bfb11f629e43868a8110fa1b6c3c78a93104a208c1f58627118a503454448c58c4e18ec3158a85172e2a3243ecf9514f2126425a84b1096e2a147bf862710fa3974544487d929a39e426281408ed733a454141ed83da0a763f88aa483db0a7405580ad14da038408c889118323e5484481ec86cb51fc54641ed94f201dc54440af810a020c040805d00b2016c0578a9d03da1bfc52341ed815e3a4454e40af83da2f0411287a9015e1dac1b28a910eca1b2436e8f0d0c421cf45c381cf0a66492c8dd87e1153231ec178827086cb1dac0578bc1154a08944ce862103de073c10e8c8710fa29f41e4836490fb2f04552899d03de321c4628f9514f2103490f8703154201dc1bd883b192a218643e8a9a86cb218448b83652a991dae05781ed044a0214041808100ba016402d8baf0ed6291a5d7c7a90eca1b247868b872496113c54c476b97822a941d8899d03de321c86688c4815f1ea45e08aa5010a020c040805d00b2016c7578a4717b202bc3b58c86815f0ec405780ad118a21847ca891714f232645d783eb07aa29f41b2843097b3016c02e80810106021402c8eaf148e1ea45e08aa5133a07bc64388c51f2a29e41d68bd90e7e39b409c8c6e990f076c05780ab04660a761b58a6c83db089404280830102017402c805b137e3af452381ed053a1bfc6438a9c9d7b08944df8e91153a3abe3b28c869d231c243f98aa097832f047b54e778fe22a825e0c7f10e062a823b5c1ef133914c63d487670e7e1cf43ef87dd0ed60aec2ae853105ea006c617807f103e057c5e084de9cb7271487f42db8f060b6a72bd0df0cd139560d78689281e49c2621c64d0c96006a0f5c2670759072e1bf883b05e6310c12581cb03d533f62ef8cfc9c8b423c55f4e1f8b123a243f28e8b222a006270dd40f0e7d385e34c8b36972329945108b908b570a2490685aa847707a411d4e0daa4e2b141ab8aa89bdf1ea41fec3fd0e7d37b63828aa88a5f53f42978aca93c70efc180832313c63c126f2c5ff14e916ae35a85aa9baf01f403c86229b9f0c5ca5a4c7baab24c5400d84111ce231ea316c62d2acd2ed634f830d115509863d6873f04c249121c9c1d924fa2ed48b88392883f107c9634d03961e340ca5046639046198c4124d6b98a22ae45759497166d0e0658f8ac31c0e2bd45a0882501e627543de88f1169e35ac1c04dad98a250ec31d923a9b3b493c8518d9d0c5636863738b469b3b2d2c3158b569aef2afc5a58af11b2e2cf2486cb41158624345c446638cc64bba6aac58b091e13c2677cd9308f219946778f7e98bf27644b589d512c6251c6c98c5f0af63fb47c8904f1dc1353e54c873e9a6308a4684c3bf1715331e0d78bee97a3179414285910fe60bec02a8cc7096213c45e8930a9a07) (ReplayFast.packedGroup 6 0x865848271060200848ba8221260102be41a87670162017405680ab103e042c39e8743281e08dc5d880af0d5e0a440ad91c919ad08de41a87670fe202c402e80ad0156042c39e940f0f1e2dac40f86991e2608dc178948f1caa117422c8363082a0e1211bc59d1c1e01fc5ac815f0c56088457982ff22ea0fac20083a9161108864de8b0915820c04367410b80ba1fc45b58767106a02c405680ab103e1a64279810b1e2646ec2ce82211c1e01fc5ac815f0c5617d44ae891d115a527417f94251611088641a87670fe202c402e80ad0156207c178948f1caa16449388459281e0fac65a84152595042e41a87670162017405680ab103e2ec430b94d304c202bc2fe82f1003633543578cd702b5033e38280b1900e4782056c7f1015a2cba057c8351f8e2ec2056c7f10dd62daa055cc2f0ece1fc42c687f516c601745b586ed221e2b6a02ec7a9106a1d9c890853080b719643f987f10bfe02ac02d805d01820f9c05180ad019e1e3c36d86dd093212c41068221006a042c9138ea1046e01f4057874718de1d1416280b1192108de8dd89ea821701dc98d94590216472430485110c490886055805d0fe61fc42ff805b015a033c3c786db00f601e43c680ae819f03041108077019d08860608ea103db208c4ea89d3128e258c91394e51c120bfc8368d6a826f37cc6b540cf845203544ea89d311e23e5426140b182760ea41d887b7019e2004695903e815f1b74106805d0962016c05580c10fe219641f380a30bfe1cf439f84f3058a324403b813b244e3a841d483b10f6e20344e389c1128e246c91985f5130902b602e80ab06fe1ea47b3883b1e1a0bcc27087e480bb02ac3f9805d0f5220ec78682f30d16020667b855f0fc90176055837f010220f402b85ff00b61fc43f98659015e02c402e8c430159017602e92ff0f0902c605780ab06fe016c3f98057046a07bc2ff87f100ee489c02e8af516824c445618b89121a0d5c60c80b880bb489c6bb8441016201746cb8ab9171a2ac2058ca3b156a2d1459188131e6102be055837f00b61fcc02b823503de17fc3f880af00ee31446e88d770eae200431d8a3b15ce2ad459182ff06ae120c819833c815f189c055837f00b61fcc0408057046a083441e85ff0fe2196411480ad015e1ecc1718e5a815f015c11a820d003606bc058878f0db602bc2608475138902c609b83ff016104de2ca8693274202c622b83eb1f861e12056c235041a541c05687b3003606bc09b82ed08ba475412540ad8db6536c8b589ea8103016c2ff87f10fe602b43c786db0102189c926925d10423a8492c875700ee08a4918811b117e254426040818bfe016c056878f0db612643f887f3010202c44a783e51bba292c1148077244e3dfc22040b18fe217fc02d80ad0f1e1b6c24c8081104e1fcc60c80b104523e5497f40b180ee02c2040c05b0bfe1fc43f989d513a6258c1a68ddd05fe07b41148077244e41b404041ed9f2a10045a08c3716b502b63f887f30ff202b403b822901aa274c7ca926d23c105a637e8b7681ab2e749ae8822815b3a8441189d5128e02c202dd38b015617fc3f887f30cb2015c05684bd097e006c0ce805b00ee195406a81ed04421e3c36e820d2636183430494590a2205a2110c12f0fe21fe4110916d23c1088609782290fe63e541df89d31a164e0499441ed8fe602ac9c58057033a02b425f8659003617fc02d87f100ee381411484bd06fe467410686dd048e1e3c0e981ed077e07846858aaa83db4bfc604934083c3376c1df89c711ca08fa06ac1af01a9067634581ca80b7016c0d7865101ab178441e91d080b71fc43f98225025e06743cc8ffb0162250c4a58c19173e21544b3857701c2035402e82ff06ae2054830805b1f8225841438e2b1cb1017602e8af4833b1fc43f980b1128630645fd89670aee208c06ac0e1259a3f4417f805a81633feca6a40afa4de09c436c874518de1cfa056d38b01561fc42ff87f30cb22f6c78686e10db607bc3c787b3003646bc65a85e10b3202b409780af1ff602c406a85dd0c4e238ca6a40b19ce24b041d440af8452381405783bf25fe2bd41108ac2815f02c405780e9138217745fd8c4c825f06745ab40d58762187492191ef1ff61cdc39d854508f216bc4a58c19128e21544b389c70aee203440a8af4816308a405789c7139623c44b5919115c62ba49668dba815f38144cf880d25fe088457a40ad866e195455188bf233902ae3f885ff0fe619640568f0d0db61db43d9801b01564e2c8d785e1016202bc32a90f913a102ae05685ff0fe23c343f980aa815b1fc42ff87f3093205cc05680ab133a07bc06a8077025e05567038784825f489c067812f155e2c3c6cb8b10825f0bfc0b983c9055223bc623832f1276202c8738dd4819f2b94555823715cd02ae0b9876d019e1e3c36e81ef01aa01dc05589c7128e23c44b18d030552200c57a40d584524c3c70280d5163e2bd45618993168103567ca88ef184a2b846ec8aaa819f1db41c0808513a6311c6b440ad8cb212f425f938b0036015c05680af0ca2178485a919d030a08348e887ff240502be2ff87f10eda4e2c02b81730fe619640588077015e3814a60936d041a078412082f9212d02c69a18d69139632744b580e10aed02be8ce817300ee4c6c70294c126da516406a8b8a815b196400d85ff0fe2))) (q (q (ReplayFast.packedGroup 6 0x17fc5a3880d138e251c6a38de316662c8c97d80c114fb20ec373812e94eb1fc45a789f781c229d44fb4a7981c22c441b383c9057229d64a388e50b621fb41914a71937e500a536c7650e7a15743ee4a6b888222f41004a69985e5082532c77d103d298612b8253118929760c2834894b324ac2204a5194a2140a52ac1790bed2946498849a949b1e3c4f24a4981d237f2522ccc5152645e400d496d83b225b242dc0a506f232ac42d4a3d947a006a520c6e918f128f620c8b929473372c51ac047101125b64b68b708d9b4cac3664a318612209a514c2351155283e3aa87530635277674a88c493a353e418d49a792d633ba043c969010d267e260844089c3138444f4997878e312a4c9ce171671141615c88f10a09258624f831a92a7106c18d4951a3de1152057cdad1d7d001e00380ae815b001c056405980b22e422d5c0590b55248602c9100922f0164761490d800e317a007c00700b2003a483c00700b2431a471c00700b2307a45cc00700b222e2462c059000e47aa45fc059000e32da102c00700b20812230c00708c10ede02c83b690ff001c72c487b80b2001c95a487780b2001c799487580b2001ca054873800e01645d14871800e016477c486f800e0164822485980b2001c8fa485780b2001c892414b800e01640a5429f80b20a7a429c00700b2441a087c007021d213e02c911a909b01648d0484b80b24922424c0591fdd211e00380591241204e0038ede9007001c42647ff80b2001ca6347fd800e426a3fcc00700b2517a1c7c059000e0e3a3eac00700b243d23dbc059000e359a3c6c059000e47923b6c00700b23b9a3b0c00700b242ba3a2c00700b23c8a39cc05923b51cde003805922c91abe00380591dad102e02c840a82a7001c0a94663800e442a32cc00700b2283a30ec0591da517f602c8fae8b97001c7c445c9800e3c2a2ccc0071f0111f602c800708f9165e02c80071ec9165600380591fad163600380591d6d15de02c80071dd5157e0038d368ab7001c02c8f868a53001c7f34523800e0164766450f800e215a009c0070025138600388528987001c42544c1800e213a24fc0071091126e0038059171d1106003805910fd106e02c800710f50186003805900c10f9e003805910e9024e003805901250f9602c88588703016443b406b80b201aa1a9c05910e50cde02c8ba8863701644374309800e3b820fbc05903ed0be6003884685ef0164003887085cf001c02c8d0e858b01645e2429da85e2c4a148c49f1b4909965668b0f168253ac572426195d614f458a8ad321922d92123ccdf1dfe2b4a11bc34b1a3e0d1a11ad331161108c65fa8e388443189c328864f2752209c00d826d19c9067637b8b68818f103c1d540c380b2001c47e8307173a292c2008dfd20e242ac2ad8ecd0126031c06188d3127638941d0827f1f39056e15d82f682171fe47fe8e86816b1fb4318805f06661712045c92d0951021e00382b71c3a265a021cacd0e122cf2020c56f0fb900fe4d390aa807b0e641d0814f1fa9002e2ce8c32800f001c0054009896e177c27740078012001c47d8906800f001c522803d007e223c0208a41008603042f28a35202228c4a938830808729443f8805912860024524859b2ade18c402089651382021c4ee804314d2364c6958d351b122034334852905cd01064e08943001229243f98a550fe229a46c986b91731001e51887f300820d4426580570012001c52c836706d60d5c5208a351472084c11a40419fb60024524859b007a00fc241801d81c202d2004c009003a28c40038a59008200f401f85ff147205cc17f90b0803b001c52c938b00ae29143f98a550012067437e8a60801328d40038a59271629143f9870514a9001e0058009000e29243658017149a1674045801d14aa1bac3768a45146a4bec2f18759147205cc08589608117002c34c8fda803b1fcc005ca6514620dbc01e803f1a7626e463e8830801300244be89b7003900260048a650082010c63986ef0116311c3748a550fea29a47ca8a3d0016346c520400b80b229a47338a5514c229744ee883f14a2002c40489b9101a0a2c4b583b1220231ec2958a8f1499022e4d8801d8012002e1108a6480131fcc52a80090dce2982004c7f1107629a4520949b1461001e00e8a4d0b4600fc021863b0b96253c60c8c47000e29943748a5500121fd453440098b4600fc02183d106364222003c0430082007452685a3007e18ec2e5895312fa31cc4a7891f188e022c0058009000e27743f88a690bea17dc0ad8809101a1d843af814f1451056e00e8a4d0b4600fc021863b0b96258c4ea895312fa37243f88a69008231cc4a7891f188e277402c8809101a17d42fb828b0a4e053c880401d82b6299400e8a51008600fc31885c911aa26e4110cd3b146100760ad8a650b72010401f80430442298437a8a450b36241c1e886f70dd2254c51a8a5512fa31cc52e801d06c60da4520422182b61bbc532415b8d96005a085c2ff204d02be1849308815b016447d8f3101ea2fec24b8827056e0ccc80240ab84de099c09d81310a1e01fa02ec0a10146336421040218ece1fc441a80b100ba2dac05686990156207c057807b00fa08c429a86190a7e3c4c39e8743265a2d642ce878f0f56503c315802104de518c1d4811b02763bdc23b84af12ba126459f896320a5) (ReplayFast.packedGroup 6 0x1e3c0f64223839604be3f8807706fe16743f985e3271604bc4ea89d3128e311c81a8d1b132a46f458b8ae1162a04f634c8ec8825f4e2c2f180290fe201dc1bf862b0b3a1fcc2658823104e1e3c1f589ab13ea04f483c812f04461e547b98df3192e52aa09ec62b0bc6209c8de93bd272e1a642ce813d155e4f1457049aba75246f4a3547f1805208a47ca89d30fe226ac3158a752716005a4d5c5e3135646f452749aba7164d5a3f8cddb138e251c7ca89d3002a292c8c194e4826f27544e98963188e04dc777413d9a3604f487841cb805200549ea8d1b293643c44e08c9f156500a63f987f1249e26ac1bf87f116ae2d443ab81cb166a202437f89c115a22fec014805b16a9072e9c581ca9357072c9c587f100ee2d5c5a88757002a2f6c9a889d3188e33aa3f8c1cb0fe2178c3f9938916a2005c5a9869906fe167455b89ab15d20bfc03888ab07922384589906110761d645df49ab83961fc42f19389002e0dfc2ce8bc7156e1fcc5a887c1141a26ac41d8b1307920d9c68d8b8b138e27341818305128e239443285b50992416423f81db0cb2012e24f804a9357072c3f885e327122d4c3f98b5125f655023f8c7f116a61fcc5a88699267e005459a8ab7207e351c5748943128e23ec45589c71e62520468d80e919e62c4a3f8c7f1162626ac1bf933f002a2cd43e0913b16c91fc64d5837f267e005459a8bc72112250c47d8e5d0fe242324d5d33f002a2cd403b82291f2a253c4e990551e623dfc3f8c0e909322adc6cc8ae906f61b6c1a484151525072e4e787f10fe6072a3f8cb57156e1fc44d5837f00ee08a4a408f9511de274c5c68ae90bfe22ca5c6c35726ce10046cd8ff7120d072e02b8b25039653824e7cb13156e2f1c5c68077139d2e36897837e96cb0f24506837f225e42ec0078bab01b60fec1fb83f9129e2ff4424908c939f548c11449ab802e2d0c3f8cb250b3a2e347d640278fe2009a476c30117c22f22323c64715950d1619d88ed022d055626088ce804f009c4d58345139e2d945e8938b0bfe2ea40aa4b659586273c5ad8b1f171e0dfc9b893cc939f26ac1a280270fe62d9441d8ac3271603845a092d50f0a2d6c92e89cf15ba4e741b5904115ea0dec5db87eb06022c2c03b8c95181203a44a780a8976f0c9447088fb115617048948e30939f009c1a289ab27161e1492e8b41158617fc8208af48f0b03045e84345804e26ac3f98b6516da273c2f28345237a497a1a2c9cf1356009c41c85e5100a2b0c2c8801706fe16743f98b6516da1a6458f828506fa2bd470382ff00e21e1449d83b311de2c2c6a880e9068a175c85a862700364c948ba9401252d273e3f98b6516da497c5db8b41002e2d6c9b8837f0b3a1fcc5b28871139e02a402f80e9183e2bd4a4b91e2983f0fac6324bb7802e2d6c9b8837f0b3a26ac01385e3176e46f458f904d15852ede5db8adc9357009c3f98b6516ee26ac9c58f7a98130dfc2ce832f1dba0ca458583b110c126ae4d5807725762ea65d4801697b701dc0b4893e939f27644b589d50cd2273c56149ab96824b545bb87f316ca0dfc6e889ab0dce2db42ff8af510e2525c5614871929e258c60c89d51b2616c423f887093572ddc3f989aa934f27544d389d897ab04ec1d44bc593a6247c4ea89470b6205342fb435d842a0adc24d40278fe62d9459893e1004e17fc5e241698bfe005a013c7f316ca2cc49f08b310fe62d9402b816906ba0dfc9a181cb004e2dda1aec35d17531fcc068416986ba05a43f993110bc22ea40688b4e97532b0c57a8b4101e642344a78c1926410d765618af50fe64c441ae4ba3975206aa013c02717452f163f992e0976f1fcc112926082d31fcc9888af5158605a41aec0e105fe2f120fac79903ea35820b4cb310fe62d943828add02d2034602d80d082d31fcc57a8ac305fe03840b48b1f06ba381c988837f0f0a167482d85b282d32cc43f98b65176e05a25e2c7f316ca2db400b869906fe16748044bb78fe62d948de93e097631d8418d4885910a106ca2b4ba987ce22a22bfc57f00d625025c7cb8f163d2e8e5ad93711b752e4667e8016971f01dca868228954b0b0c8a24a89a01e115a3c8cb7916e22dd45b586a10f222f5200ac01515123a82550c05b011100567508077002a016c7104a9d919a126a54dc15d153522c624f88b0951b036c071896095131fcc7114a378a1e28da040c2f301021b6a425c9b1135e16a45cf884a950f494c92c86fb24992a1611194bb0f5a1cfa53ec88b088126b63868b2286ff0dfc3f98a75168626b453e8b4a950349c42c4858f198e006a430c37b192a1034430921e94fb0dfc56787f3168a1c143768b2317a22d1a53cc797093529d653c8b330cc23a8453a8ae720822ad253cc37f159e1fcc5a28a790dda2d1a53cc37f0fe64e2ca384a7586fe2b3c3f98b4514ea1fc45a78ab50e0a29e4591837b0bc63d9c5a593891b4129d659986611d42489c3f98b4506fe1fc45a78089045229d41bd8c9501d23d4c4a78c19188e41b4949923294eb19849e449a7928e258c4d3437f956a1fc45a78a7914ea0ec41df822914fa271c1bf8b4f0fe62d144048a350e8e1d5c5a582f31076448422a8411281d29f63f88b4f14f20dfc07087f3168a251c6a38de316662c8c9c58e41018229f45a34a758fe22d3c53c80e10fe62d1453a835715ce)) (q (ReplayFast.packedGroup 6 0x3364038015026e088c03b80cd039635a44e389c1128e23944b18bfb04c102162ff805b03b20212130c37f04c2340c2ff867884c30f241308ebf156617fc40a8ae484c318ec6a38c61132a17fc55541cb967a2afc66d8b1a819b00544038137044603341308b1a819b01dc1bf859d100e35a44e08bfb123654d431d90f32116072c2fa85f707d61e3c279811b0e7a0ea406692a684c3346c4e3894711ca09846a384c9166e076c5664261957e2aa437f8ab8844701dc2f2859110720874111868d0d2a417c6eb944502ca061c86242238bca20e4402822300ee197c73881891b724e8439342238b22028c82f8e8b232a3a6a10ec5910f0a458417d856b269904de03b837f002a179409b8591107246b4025875922c2015432884f102d3125400d85411991012e00a8839271608742f2880506a21f042ce84cb0cc20a14112804b162e2b844fe8b15155e0bfc34c80e100e222ac49d83cd079e250c470888f11de16d47b08d9b090a196419b802b01d6229c0d681128097167468d83c9138e2734623894711ca21940b4812f1baa2aac80a80e10992035c2da90590cb211fc025421d8bca20e440292fb06f60a1209bc0150bca04dc060938b0cf2346c62391ad02d235942f3832c82d30bfc1fb8ed0826f00542f29389140104be018802d0b6900a648d8ef6802b04bc00a832b005204dc114807706fe167431581690446087409ecbfb1236209c09e8822844718ac2ce8d1b079227045d58bfb12360adc10a85f50bee155424d8111010644ba10ec943299107b63158bfb1236209c15b85bf0bee05e41024169845201dc1bf859d0656109441d8861076220345d589c117f6246c413813d856e17d42fb81790aaa081209bc12f0f8200540148f951bb6274c4e0813712360c043f980891cc222ac2ff816924aa0dfc38b862b0bea17dc39b82b708da04942df86990d4a110450884c0825f0054014813d045204bc09bc59d011205a453a412f8052005409b89c7128e34d455f813d04520efc4e0891b0fe604bc7fb80891cc217fc0b48d9d06fe208c77d8e950f2e157c688413d8052005409b89c11236271c4a388070fe604bc195838900ee0dfc51f859d0c5617d42fb84f3027a072c4138823056e05e43c7879713d608142128db8827b01dc852837e826f1fcc097880d1bb60ec4114807706fe167409b8a3f1d66429209bcddb045201dc1bf862b0fe620341d88d691be6487c08d8ef712ba251c81a8ab8825f27544e98947188e247c7ca880d04520ec403b837f147e167431585f71ad2046c90f40b593b225ac6dd890d164102560708ab0802b1fcc00a4083817e05340934015802a04dc1bf8083012a2b8c57586eb15d90256014862b0b3a02544ea89d313b2251c623891f12d6202451a880d0bea17dc2938717029e0a2c09e812e812b00a4315859d10461e3c05a8943128e246c4e385f51012025451a40b5805218ac411878f0b3a02d410e81ed12ba271c04b421d8c5615c43ca93e683db00a43158823016a1c5c73182b70b3a1f040f68b2716ba20bc2df85af093611ec49889550a0617d47c9891d0ec6272c145880c83db167409ecd95027a2ca205ac8eb1b2a498a041c029026e0dfc315859d016a005436580830f8207b44e389c1128e2fec48d85f509e6087402382231cc64f0c39b87251d91088e5718d9515d5087641d805b0f523c344ce873d0ed23bb4674821d17ba38820f6c83b101228d43a3805b0f5226743ee943511f208740e7874081071b2c315859d0106072c41182b70e2e07b411193e715e2250c731873684472034404828b0f2e37cc7e58aeb1cc6399c52341ed8c56072c4e389cb128e25ac9f38dbb164e1bfc02d8aca810727544e989d9128e311c4b5808327cd072e0ec8a3882a704a4088849a816b00a400a80b514ea04de03b8229002e2a8471140b5816a167431593bd026e36544a18c19128e246c4b389c70bee19a4404880d02de0a2c41382b7085227f40a9413795c6429c58640b593a6311c09b80b506fd04de406807726d902d64e98c47146a1c5c4068809051627644b5891f0b3a18ac2fa85f70a4e053c05a812f964e28446dd8920816b274c623880d13aa251c6ca83c9161900563f98029025e005400b837f0b3a02d45758ad315720d84044853d0452038469a8b8b12860ec402440b5825e005400b837f0b3a02d456a8aed15760d840ed8c2a816b04bc00a801706fe1674961869905fe1b3c3768aa8802b4e2c3f981cb025e005405a83931c4201dc0f684b5096204dc41189f50f1e1b7429b826d043904de3f9812f016a388403b813683db471436d86e1039e1e3c3d98f2d19863f3a05ac0150fe604bc0148089045201dc1bf922703da3c340238a351002271c4e0894712c62feca7294b3104602d444a41ed893212d425881ed0e8e011c01c899d0f5208740e7853683db34ac40041cb8fe64e2c365812f099600a440380150396107c03b826504c21b0c1bf92271be61d5c4e38f931a56412480a802d01b637020e5c6cb100e09941308f270b3601dc1bf88711cba43bc24c8ca11e1a011c51a8f932092271c06d90151b8104be09781cb044604bc01487f100ee0dfc31587f303da016c1c9c8070725088e09787f100ee0dfc3f9822303da359475f8d97132907b609780290fe201dc1bf862b0fe6201c179883b1776) (ReplayFast.packedGroup 6 0x80a1eecb4f07d626bc7cb8bfb15fa308c206842915cd0afe15f87e483970afc41b81cb07ba1f945a543dd83960fac1bf8b4d0c8e0dfc5a68c1706fe2d343778b47106e0f743e08bfb173e3fac4138b490c4e19e470791cb138a2bf43e391bb0dca32fc1098ae68cf320dc40f869303621dd21eec37f169a01ec30c881f0f020f72323c83707d630bc21e86190d26189c62b41cb8c722d2c1bf8b4d0b222c8c0e5919e881f103c701463986fe2d34222c7f507bb1bec5a242bf8c721fd41bf8b4d07ba191c5a582bf169e1bbc5a3844513ca2b9c3838b230b0a006c208909f15f9197e3ad89528c8f0dfc5a682f30b2226b4567463987ba0dfc5a6844705e61644123444786fe44445a643dd86fe2d341ee91111e360dfc5a683dd16960afc1f58445088e10442ffcf9915f9111e1bf8b4d0dde2d1c4f28ae70036151c60e842985fe0dfc5a68a091a4e1fec4d889af1832311c5cf8fb31cce528c8558428888b0dfc5a68b4b087f1c2456743dd87ba189c17983eb104e303c15243dd85e62b3c222843f088e0dfc5a686950d260f745a78ed91362311c40487470fb905c60b881ac8bcb1c1c59145e39fee106c42745e18e062b3a2b8c701164515964a08e568a8338d49e5453786fe2d34297c36f15690a961bf8eda845f0cbc47e847c82df0dfc6658b4c82a70ecc18089151226239447e832307324acc158817b017e05340a9415187660c041b489d513a6276c47288fd10ca217c1918399256610d41408433045e0544152816f017e31b2293c6f7168d12c646b82dc863b1d1c78841d9862a0c744d88c471cce0cbc60c8a09101216c42db906b0b3e14b41a98ab512460764243449593620cbc60c8985296a0c92237c6a5098110a620d83e70636223465788091ea214b46fc80fa883f0dfc3fd8b4c87e71ba45a2439381ee0cec0c0846486fb1fec4d789b306f732bc4a9437585fe1fec4d78b9f17f641c44d8832f188e24ec61c8e67067636c45598caf07a217f4232436195562b849568ade865b2a4c36e4299896e0414081848b053211da18cc1e322fd0bee3d487e0850b064c8a34265937225ac07f8f570409021e136801a804f31c407f8086802b0054013426196f22bd48d88ac283073c540c142238222020a110c59d134508760ff83f3067107664c3832f06fe2d340708701168a0dbc3f487ed0b3e16848db8e5f064a0f340ec8b4b043a30646fc421d83a6282423c84810d920d4c03587470eca130449c8b4903761cb43988555213907661bf87071699072e3bb819b8e022d120b4c5df096e360c99981030bb104f61b185ea826f0bfc7d5412f89f217d207fc9b912d626bc5fd8c4881a31ba45b340cd907e0bcca13912081834ecc56a40af856e0812042c19b07f6246203bc3f70541016e0708abc80971304499403785c645aa00bc07d25e500563f9804b002a198400b80c106fe167401b8b271572038482485b10e8e011c4a1894700b62fec47d89c716ba376c4068bb904520ec49438b3719e2390c41e868b299e088400d85d50ada15947d140378fe6005c060837f006e01dc82487f301820dfc2ce804b002a1d5c04289c7128e23946f185b5165a1afc34584c9161902163f9804700b61d5c02580151a3602143458b0d0dd62c5a042cb2d0dd62da203bc0370fe6005c060837f0b3a012c00a86390b6a251c4e38d1b10122abc3ab868b157d00de3f9801701820dfc2ce804b012a038424180371012271c18c869b0d322af402d8aba806f012c04a80e10fe6005c023805b0dd62aea00bc7f300960054057801706fe167403b895d138e399c8098ddb101228d43a387570ebe338441c80851c1a522c17f80d113da2aa418d81db1132033483984f3006e242a066c0cd0649034607080cd1b7a1ad435f952a819b238447488ab185a1acc2da4077928e2394097864703b601dc070836b0b6a1b8c1948a5f0d6e0f3443740778e0a2ac200bc0af0096005c6f68ab0802f02bc00b80cd138d005e03b8229002e1fcc00a931906ea4d943a38047107237ba066c0e100ee08a41df8301015e012c00a894711ca278c1288e0d299614bc2f09010815f1fcc55c8ad301c202bc4a388e521120dfc03b9375045102be3f98ad315720dac070804b164e013c00a8661138e275473380cd084a20f4057853d15d603441bf94912092422440689fb1b2e28d46988747129630641d8905d140e33c47218897035a2fdc08b88a5080e03a420d90b508dd03463f98ad315720dac070801700ee08a441688b30e8e37bc02340cd938e1fcca5740af9bb6203411483b100ee2182042c04b1bb6346c40682290762218407f404b8fe600542f280cd0452021441c88051f2a253c057828506fa296c02580c106fe340c85d95231565030606880168097005404280af1722012c1bf40af8b2203048b0821d00aa193c32881691e7502160668229002a50cc0668229116603341148301002a02149b6880d13822fec4e388e5015e19e468b8994815f08a41808b970bfe189c4878a62810b033409b82291f2a24fc4e98085002e02bc9b44137802a0334060893e819b0054403838900ee04dc11180cd084a030409e85e5202104f61bf8d77027a271c4048757166e2bac6cb8ab8827b23944b18d6b027a18ec5598acd15ca076c830413d8eae20244e0859d0dfe04f45668d971551)))) (q (q (q (ReplayFast.packedGroup 6 0x3340568b4f088a2d1c5a18b4d14121c0c8888701159e2c8c6a68ae7156a34ec4d78c7117f6195c4118f1d11722d220b7c0cd0cb611140f48b46815b1fd4056837f169a03345a2816f169620d40c4865b235217820c4c835015a111c1bf8b4d032a062429b823105e63cbc22d83d706f22bf450f8ae6846302b4066808915fa0f5c73840ad888a2d1c1bf8b4d015a08c41b6921b159d142e1f58e2684630dfc5a68445168e1fec4d78bfb04622ccc2238d5f02f902b6573823116660dfc5a683590ff626bc8ab84471412489c3fa80ad168908c6223837f169a14dc3fd89af17f62e7c2b88ae7143e2bf41188b49104619fc3cf850a8ae30dfc5a68679088a2d1c1bc8b8509222d1402b8570888f14dc2234571888a2d1c1bf8b4d06f2084c6208d568a4f285c01e4447819a3a845a186350c6e111c5a4850b9e420dfc5a687fb135e2e7c5fd89b1065e282434d850b15ce0bfc838893b0936172c4c286e28a170dfc5a68445168e1c0c5678b850ae1111e0668ea1088a2d1c066850b088e2b9c57e84950111142e2228b4706fe2d3431387fb135e2e7c5fd823115fa2e743588c24892b084c5fa8cab1c4d111e2228b47019a2d0c74f862706fe2d341188ae7134219e2118c3d7088a2d1c1bf8b4d088e08c425f84bd092908c61ac85dd01d21fec4d78b9f1ab207bc3728e370461125671d83a9074e04ec1368a8a888f103c3d984bf0db50fce3fa83f2888b0dfc5a683f303b23c6a20fc2b304090dd639e88f90fc10afe0dc81de85430adc13241d986fe2d3429b87fb1362311c40683cd03b20dfc5a68537092a1fea04cc4070131066e3b08b9c82df1f0422340cd8a6e03345a7837f169a11140b740cd819a2c441e4837f1a962d320b7c19b169e14dc0668b111412107c4d889af18322fec15083f907f61fd45a2816f1666489c24b900b0882361c06d84c108fe48e20b7c37515ce033420f89af17f60a843fa8b4507d60dfc5a6816f020a0d3c1a483870dd2084c5a3416f969620cc066816f057e2c8c271c5910bbe417a15fc7f50c722d12150c37515ce20943c787f5057e2d1c4f282a0857f0afc5a243dd8dda29aa1bac37f169a066c5a787f5168a15c40668b1107ee0dfc5a6835f065605bc3fd89af173e35440748c8514750afe1bf86e9169905be0b7819b819a2c441bf8d41169905be0668b1106fe2d341b482bf15ce2d3c1bf8b4d02de2ccc0cd86270fea2d140be849906e90afe0668b1106fe2d341af86271982107a0b7cd8502de2d2c1bf8b4d0e121bbc1ee82be82df142c5a78537019a2c440cd862702de2b9c9778c6113a6276c62388650792202c219874705a209a63ef867b0fc105be29b837f169a0334588862702de2bf460e8efa82df36140b7826906fe2d34916834f159e086c29342698c9e36140b7819b06fe2d342e985cf0d660dd42718269168a2d1c08186f51646164424584e68d67336454d83ae8a171acc5738d8503361fd42858b448d6f4c0c10d8c7e8a17142c10782a08d670334588819b0c4e0fdc3fa8b45104e275447890bd03de142a323c1ab1795142e1bf8b4d0dd21c045a38f8f164505be1f5862702dd0dd61bf8b4d0e061ba45678dd3168d05be0668b1117e205ba150cacf06fe142c5a6422787920a8417f8226833714dc1bf8b4d0f1e321a066c37f169a03340cd86270f1e208c4ea8c710c8d0afe5a5837f169a1c1c3778b2317ce2d1a0cdc375169e066c15f437583362d2c1bf8b4d0e121c1c3778acf16462d1c90d8b97244e2b9c29b837f169a282451d8374833703340cd86b50d662d3a35ac7d10fa620fc3be8005185e186c0d884590d260b340ca856f00351ace29b819b0e8e0dfc83b8b4c83370dfc5a6819b16460d8c567836d0dee2d1c359898518651ace9138dc3172d19e6567850b8e063c820cdc37f169a142c0cd463986fe1c045a645ff907e39bc534450b907e03341bf8b4d0e1a1bd45678b4705e61fd454987e7169e1cbc29b85fe889f0bcc33342c59bfa366c07582c4854b0bfc83840cd854a03320e5c5910fb903360e5850b169618e433c80cd159e20fc1bf8b4d0fba16444d642a58396142c5a586390cf203342278b4f0e8e34bc15246798cf22d12345c0ab0e7919e62858b4b06fe2d343808703164646ac5674639889e2d3c2858b4b0c72163c8f78afd1f2a26c421446479a762ad231cc3b10c721d1c2278b4f0a6e0dfc4e18b4c8c73142c5a5883f0fb9113e79081cb0a162d2c297883f089e18e48cf867d0fb6116231cc44f0a162d2c41f81cb06fe2d348c4881f000a06c422c82f30bc1113e2858b4b185e163c3be844e8a5f20fc2978c2f0c32163c3be8693089a1f8a297c83f0a2a467c00287db1ca1145641f9189103e4c7c002450b8a1618e45a7450b8a5e072c21489b11f2e311c57e8e971a261d1c39e873f101a0ec41d480ab84da099c055801b0a16145454c45859efa1722297cb49085226c46238dde885314dc20f43dd968e084456742bf8fea111a0e5c37f169a14bc1bf8b4d03962d3c15f83dd1696162420785fe87bb0afc1bf8b4d03962d3c20f8f9715fa103c2c285e4857f10a40e582bf16960f7420f442986fe2d340e58b4f07d6198441f8b4b0dde107c4d889af1f2e2fec5cf8afd104a209c611840d0f322b9c17f90ab29460ce42208907117a16f449d81c30e12) (ReplayFast.packedGroup 6 0xb6c17040c98fda032218fc631063d282e3d58a6c8caf02dc32b462380f22e6a2f7c5ef0c45187e2f7861e8c1717bc50540238bde008a28fc5ef0a3d146e2f7851a815b182c05646098c1202b243ad31b015905060a080ac8a27144c05646178c2e02b2300c601015904ce09980ac827304e4056413f827e02b2286c50d0159185630a80ac8cab1954056464d8c9a02b2325c64b0159192632480ac8c27184c05646118c2202b2307c60f0159145e28b80ac8ca7194c05645098a1202b228cc5190159144628880ac90af009425e91c48cf71fac33d43598602215a152c359054907d620381f4806300c443a4a75814a30f2539c59d1789078618081e094e3168467f49a993521e02535c16b28a9298e73e8780825f16740974a61805a2a3202ecfcf00b9131e263875890ef00bc43b486f806221ba409c0311025296e93c8768948f104c8c345ab805e16aa51fc0a118ed28f63d78ba49053177c414403b906e00ea51dc169222509be2ef91ac815709bc0554a399f9a2002021c0430ed112b625687f0946b412c4024a29a95a1d62510d4bf04510e361c68804942f11c492543a3830e0e8a504cf7710590da61b4836f155d281e37a8b0c8c0b181405646078c0e02b2501ca9313c9183630680ac940310641a449fba80e02b24fac6f10eed27ae3e887590de620b24f3c3b31ad907a67dc8a4a802b00540f449e3802a3f120c1c015030504f600a813c84c3005413049cf802a2a1a4e2c01521b526b600a9252935700545144791802a1e4211ac0150469267600a8dc480b3005402c4999802a3ad24cac0152689264e00a8a7e930b00545014961802a434a2e6c0150b99255600a90a092830054680493f802a494249ac01519cd242e00a946091e7005479b4897802a4fea44ac015277d21c600a93ee90c300545be4853802a4af2427c015270d212e00a92d8908700549394841802a29ca41ec0151fe120ee00a88f2907300546864387802a0e1a416c01515b5201600a8b589003005451047f7802a2c722f4c0150bd11fce00a8b70870700541c14385802a0e123f8c01515e51f4600a8b748f8f00544204785802a210a3c0c01516f11dde00a8b2e8ed3005459f45eb802a17aa2f6c0150bd91d8e00a8e4c8ebf00545604759802a2daa3abc01516c51d0e00a8b7a8e83015c12247278e4e271c4a3801516f2279c5604727802a346c5bc45f99ade0adc20d45a78b36203468889c71382069c0cf894712c62fec4d985b10b8a169c630817b856e2122064c5f50bf205ec06446c39d4e168c0628fbb115e24742fb46b38e022b8a01bc0370db51ac600a87f68d172bac3748aec8cf71a7434f88528cf326c436582ff1096264c49d4507935e2e7c4d88e051d72141a331c30506fd196e53886c88caf1a2c39f463980c226622f2c307206d1786544845a8ba73e544e98d74811f023c0944581979a2c522b8c72d14c21caa147c9d5117235d20e6c1cd051d14de54e825a89f352346394447855a2312222caa5246a0eaa21fc5a32a02171221cc0a3014228f2217cf2506b910a61808123115a48ba194c02d005e0ca21f9c4f308f21512114c22916110dfe27f84f912c10cfe72187430e7e10842b48cd883b30da483a40f9876247b421c8521034a0c6a056c0ad03b22d3a056c37f169a02b41f98b46819b08040df8011196502b6066842f1d422ccc0568b11067e0fdc1fc837f169a2d0c21489af17f635bc4d88c1906d2119424b84411b0e222c06d80e101f110be55a85b9015a2c4419f83f707f20dfc5a680cd168610a44d78bfb1ade26e44b58c7d06d2069c64484411116424c7a880fc867f03345a18429135e2fec4dc8c7d00be209c5998627156a02b458880cd16860dfc0f4d09301d237120c4c3f10cc610bc088833704f624d2061cc23060e030c00685228097012c280416f860a1302056c0ad169e07a45a4837f019a2d3429b8445168e05bc3fd89b11f2a2bf44d78b9f17f606245a5833f0f420adc15288251d422b9c1f589a1148a33d4082841d02890cfe0668b4306fe02b45a78b4d0a6e11145a387fb1362311c0f48e6714122d2400f8c6900d625040c483371f2a2bf44dc896b135e2fec19f808f0c6e398c82e8ae70cda26842c0870d159d0cfe1188635093507a60f48445168e02b45a7837f019a2d3429b87fb13623e5457e818916961ea45a18c471cce26e44b589af173e2fec50480ff101220347ab874705160ec439e873f066e09bc24d80ab243e0a9457341e9888a2d1c0568b4f06fe2d3429b87fb136206245a587a9188e1484404874719b906260568b4f06fe2d3429b87fb1362311c7e58445168e03340c48b430c6e02b45a7837f169a14dc3fd89b1188e3ecc4d78bfb20fe399c7ca8afd14120cdc24d8d2715ce268421f418986fe03345a685370ff62d0c07f837f019a02b45a78b4d0a6e1fec4d78bfb056e26c46238fb31686399c4dc896b141214a4332416f831205bc0ca8627019a02b45a78445168e195c0f48afd1f2a02244e991b514962b9a0f4c0cd0cae189c1bf8445168e2d340f48b4b085226bc5fd88230f1e0cd42f241e9819a195c056816f02da189c5a78a0903d22d242148231936226bc6238bfb05ee208a0f4c189088a2d1c0b78195031e1d949c887a91e3a1cf4239833f27ea1b220c4cb4502de064c0ca862706fe)) (q (ReplayFast.packedGroup 6 0x167c3a7869b18e61bac35d84a7125224b449885cb00c2140412a8bcf1106263a008c1290eb21ab449a808f0fe62a243a8869b0e8e22b44ea9103100a1fcc114875913c62ffc31a86370c621a6c356893b12f222b44c4814d07d623143fb83f707f2126c22088cd12560f7412d81bf002231cc37584a687bb126c498869b179e32cc008846707ba31ca462c7f30eb2053441a8355260a185c30a89b500fe4d4c1788eac829b20143158ffe8253023c3f98129100a167434d90070b3a18ac3a8874f0d3620042d888ad12ba3bdc0a683e5113e2312474c0e10ebd23162ce88ad12ba27542fa8ef70e3602fc0938179105504a63f9869b02521da42cd88ab128605de6a3875e82531ab449a808f04522a243f987510e9e04a43a388010ebe05dc3fb88c5112904a63568a89126a023c11487f30ea21d3c4028747025224544ea81770c5d231635f811d023e22443cecc19065e101235fcd7d082e086c35cc387068d18be3fb8801104a308c2ae878f0f42067c18d8a99288d15766b78761104905de41a83d70aba1ddc0bb838a8abb0cd451e8a93081e154609f83a882531d443a788010e8e251c472875f01c210143fb883507ae0d5430b861500fe0bc4094440581c20d9c6358dbd0dc60c6c35f85c90b650e2e382882c86ab20d4a2441a3823a1ec48bc4177906a0f5c0f8910f103e1ebc6d3412991ca251c83583511741047e40280150ebd023e35687f3151224d43a8874f0d36201440087470602023c31389ad0c5618dc31a81770716047c47281a306aa126c12b88ad0d3616842cf840500d60f9449c889f196604a454e898e880b167c2d0869b077a3ed41cc81d71202004c4c5893919650d56472833706aa3ed40eb85ca8347239434d87a1115a3ce42d081a2823f1fcc40088ff1312047c1cc8551077a2ec208fc3890fe6200412b82590936172c19b814901c60ef4429811b023e182430680590c2a117c03f851d29ce15749478a9918510e2e200838b0fe105de4d688050c6a18dc3f9869b0eb2278c0bb8835080a275488184010fe21e74044455187421ccc08d84f30c1910163f9869b13c605dc3ac88e5115a3ce42d081a305461bb441682f31d5908fe2f685d48347200424d8059066e075c7da41778fee2f241f883b313aa274c4568f3911fa16841cc825704b20162047c7f30d5a24d45448301011e18ba08ec6550ca6006a047c11d0ea21d3c34d88010346023c3cf87a1047e1da42cd88ad293a23fc61688d52ade3cc419b8577093605dc1d0423f8f1e1d1c202823e89430cd43bb423f911207c441681c9866a1eda047c1a3023a1d443a7869b100208fc20284a10aa216842cf81c91056075c4ea89d311ca23f44c38fb5074201ac1f28939113e023c65945518d3645d2250c69b10022772202c7511002100c202838b0b3a1d7c2509035118a290a250c59d06aa257474a438b948a1954082899c847f1a6c40087690b3640a4456949d22ea26246168bcf2ade15442bb41a3823a1d443a7869b100209644f383eb07e20e2c1ca87f70346389c3b4882d0b3640a40ed949d0fde30b442a956f064e15dc2508a6083470fc43fb879d105a076c3a8874f100a20043af86b901c208fc2e488e50636068c43c46b98ebe038411f88e9185a1ae42d949e784b21c743a8874f0d360722444c80515421fda3dbc7050eed0d56071894711ca16d435f8fb4839320048ba882b0b92275418d894711ca3ed435f87b6823b1b2c3a8874f0d3620043a387f1080207244f382570e3a45d441585a10b36172c2e489d513a6222445d831b11ca23c447e83bd1e6a389440a8355023a080c07d834093cf07243f884010d3620044e889e710561e3c3cf87a103e220b470681db15820ef46098fb495830cdc18d849b0b9222b43f788ff11ee3cfc1d049e793aa274c79c88fd21c2127c1cc83bd063527463f8840107121fdc4f38a4e83931fc420083890d362004006825903ae15d42ce89d1039207c43fb8a4f076646144ea41f1906a44820e4c7f1105a38340f881c91d3927463c78a93105605b44ea89d311ca23f47da89d1074118be3f983010eb2278c31787f10d364aa44ea88e5080245d44ed87510e9e200456085c906361aec7da4ac18d3609640eb81fd110518be35689350fe61a6c3a8874f15120c044f1875915822b3ca4e9175185a2354317879d15b52b9e1b5875e8c5f201440087690c5e55bc2bb4acf90021a6c3a889dd0e9e167c2cd8769159e29842e4831b0dda20b43ce882b13aa251c47290691f692b3e34d8acf15b71bb44164acf84b220d4179879d1056274c47e89870e6613cc567479d86f20bcc41a83eb0f3a116c03d8349020a06d2567c37907420e6408d83b1174202b2560c8050fee2ad61f88aa19ed21d7a4eec59d115a45d44ae8403080a27742fa4a9d920a0e821cfc39f073204842bb4723873e1c8c2fd4a9b846a45da0cfc1a5033e254a54cc173107a279441643b787320e841db8a98873b0ec41ce4a998246126a546c91f151a13fc2fa4a8d923e24ec77b830d0ed9036606c886e951743b47f98ad895131fcc3e887490ead2a1e3f9874b0fa10c2e5a0817d0f01032648f8da913460c2c1bf80c8812f1674623891f012d29fe07a84c294df0dbc5108f9515850cb6537832c94db0c04a8749e9843227a233dc26f00350b863f4867a85b7) (ReplayFast.packedGroup 6 0xafe6be91e10806331415f801b0fe2495c109810506e1100e40288010ed226b451842bf900a0bcc3a38801198a006c15f878f0e3222e43f0833529ee1b744568593041a167429d8875064f047430442bf8eaa089440088251bf627541e788e5109a22d43af835720c20afc6b040dd80a200443ab87f701ba27943f886dd03de01dc8ef40dd8fee1d5c365878f0f5e03743f8889502e620944ea89db11ca219411391e081bb1fdc4028213156a08a448591b5069e1da44d6875f01d2255a028c08f00221d5c3f980510fea1e043aa8753100a1d5c3fa878101ba1d7a0ddc7f729361d7a0a6cead0fbe0b34740405180221d5c3fa8011011e01440a687f30eb215742018425044a278c402878103761fc42068379069242fc0598105020604745c9801b0a2604e425c860521ee11da0ddc6a11002134c4e991030b7e398c20380610836126c49c8a0f1cce0f3c07189c71392239479c88ad13160c9c2e581bb1965134e3a987550e96200460c8c471346399c507884d066e17244ac84d3220616fc73184070935134e0fe880113aa27644bd896b18e61c5426984cf0b6e199433780e10c6e245a201c22900221d5c047814d0fe61d6435089e3100a1fd43c0884b20860efc4e485a10b3e2eac6fd898b0c6e18d4201806100b224e4a21414d8fe605343ac40518fe6023c008882d00a2152e8f088710eaa1d4c406883d0482271c5c581d51e722982028c425011208a441687f30eb21a844f1808f00221d5c4028051065610342ae85b90ebe16342ce859f0b5a38f44ea89d313b225ec4c3896b1c561b3c63986f90a9602442e285ba8d9f20040f985c9141e47822a5c7f30eb238f44ec896b13aa25ec63986cf0a961992367c4a7125a2f9403045ad8b3e168419584250452201440086370c6a07dc2d682050882440c49589d512f631cc37c84688b5b168440088050c6a167c31b81f70aba1d7c20682a30b8a1be42d645c5849a0abc98283a71c021e022d6c7770c4e16742cf85a10d4220042d68c7312f2261c3998cb309e624e43068013027e06dc00d8141096639d22d6c59f0b42200423489290986220457381d50b5916363508bff115a18ac31b8635131227548818205055e1be43998bdf2a5515763b489ad275501463f88011011e15742038409105a1d640fc84250fe6201440086f90de638348f085c500a20b7e07183cf171501463a98755141e21341c0841b10da237c31a85bf00a20b7c5ff89d50b1a231c11945c581c21a843a98b8b0d9e0f3c2d0859f141e21dc20d8dbd187616fa2aec82d0eb21fc40fc89e31c1a358229bc1f929dd114e1578536825b14840968f2a81bb1fdc0d3880110e20d9c6888453171618dc31a83f901ba254a27dc7d52205101630b8404811f004404791e0892705041d7412d849a47b41d3408f811e1fdc3f688050fe620043aa8753015e0e2418183051a36271c4e089cb128e2fec4b5956f1ade04b47ab83f90ab505ee3b487ed12d225944b18bfb1366358c0bd42098a5614b4104417b8fda1da44d6817b0b8902be1808228811f023c17f87f0811f124c0478301045210343c0832b0ebe10943f688050fe602bc69a830104521fac4028801128630644a38bfb17a6259c4e38be5101a0bdc1d88823074e189c126873309e61812249c08f060208a420687810ebe1fb40088757100a1fcc40087471a6a250c60c894717f6259c4e38f5717ca203473383b1141e487c1d3841b02be0a8c31281cd01df14fc36440af860a0c0c18087810eaa1fb4400862b01de0dfc2fa891f12ce274c5f28f57015e209a077c7810fda399c1e789c1130a02c648d8e2c811f004405840298052250a008c8050e8e1ab449a8a89011e08a400887ed01de20d41eb835505fe1fc44de840d0236057c1d3875f1c6a34d422c8943051a246c03f86150c563bda0cfc40d074e479c94c84551c96124a077c0110fda023c3f987510e9e20140778305025a27544a3815791d216c2096c7f71002440c4128d6f1846209c2ae84fb0eb21e840cf862b0636044431780e3078e04b40ab89128a93189c4ce44fb904a1e841ee44058c2a01fa1eecd6f1846126a094c0a1039a0172077c7f30fee1fb4402880106060c141fd83f901de067c20d83e70636227cab780e3078e30644a3887912ce04b4315901881df1e7c31a882313aa274c4a389872ade0e0418d88d3093e096c27d8bce80231ab449a808f04521fcc54487510e9e2014400874702521d640a680110b42166c07783eb034a1fdc1fb83f907f61d7c0d3879d06ce038444889d3022a16fc53e80fc834b20d41eb83550752185c30a813f00fe0bc40da845881df1d1c3f986ad126a023c11481290eb2053454480ef0fe2069441a83d706aa26f420686170c2a38d478441a58fe604a43ac910313aa251c47281a50fed0d063758776834b1fcc3a8874f100210143af40ef802204a44f18759011e08a43f986ad151224d43a8874f100a1d1c19580ef0c6a20ac4ea89d311e2261c0d283390dda20b412a8172834b201431a859f0b42278c3ac82290fe620040fc81fd105a1724260831b119e40845e7854904aa1fdc0d28c8a84ab20d417993351d5903be2cf85a10d3605343a888051002095431b882b13a6261c07781fd09824662077c8050c6e20ac4ea88f1068203bc3af4255829a200439c8db30b36))) (q (q (ReplayFast.packedGroup 6 0x1d7c83080eb0372127a147c3570fe109d617f87f50f021d543a381fb102a1d7a0fdc3891002239c470898b17f62e7c41583390676189c074815511561a843ac8d8f027e06bc208819682ab1fa42d0859f0c0a13cc3999021037e055206ec077008e053c0088747126a2a24308835480ef1fcc023814f0fe200443a387f7112a05cc17f8077126a1d5c4cc8a890c221d243a787511066207c1d891ed0b1e037463588e11156166c3b4864903f31824a22869281bb0bfc330880106360cdc45388d903f21724456893b1156245447788e10672037419d41f985fe075c43388e1065e2e7c455891306720d6c2cd81fb0ed20b7432489e1086101de3f881730fe61ab48ef82ff0fee20043aa875310e20ae403b8a7711ca3ce487280e3108d037640a94c501b9056614682e50841037613a8431054e0b72023c0470f0216743f887f50eae266417f88ab128623843af80e105ae4182064c83707ae207c70782f1233e1f9c744872f0d1202e69e7801a808f16740a783890fe200443f988010e8e011c543875501ba20b40ac883f051e283c44c80b9036206bc6c7875903f203244bc8c730df212643bb85910fce47341788daa81731fcc3f8814f0b3a2a1c3aa80dd051e2004507889902b200443a380b90a7230646d4875f10020ffc2ddc8730eed14e60088661051e056421287f30ea620043aa8337114e2a1c0a780dd105a283c44c87470172363c0b681ad112214e43bb8ff90ebd16b609d81968a97101c20d453982b2004454387f3029e1d5406e828f1002283c44c874701721b2c42689590e9a1d2c265870e87ff1fc45158d970ed102e63f987f107121674416883f10021d641ff81f9019247bc4bc93cf18e61be43bb8e0d03961efc2b185df0ebe1da431d80b887ff163c3ac883f105a1f9c3ee82eb28d2006c2b7856d0a720f7e8e683c38df21dda147c0dd0b3a1fc470682ff079e038c6144209950e004441f87f310021d1c3c789e31b1e1f7c3ee816d05e2163c3b0807f0292283a0acc0dd105a1fc4a7587f681bb2a1c023859d029e1fc400887f302b21da406e89e30e3235f4662801b1136066c3fb40dd82b21da45438047029e004406e8d7d198a006c0cd889510e237ea0cdc83f05e606bc3338bee81bb2a1c023859d029e0e2400887f30e8e1d640cd883f05e60d8c3338ead23de4f3c06e81b12075066e3aa87f110021fdc44a8dfb104a0f2c4e98a0f113203220acc7f11b2e1d7a0a7c7f302b21e043a98755046a08a43f888010802053c14789d504fa0f0c5ce8a4b1846283c3d086410835053e0ac878107da082411a82290fe200443f9874707be0ffc6c7814f0e3250aa0a7c16d10021fbc456890513aa152c20083a10732053c0cd8a0e87ff0f7c11487f108021fcc11a92af0eb10f7e00887f102b21e041f68209046a1d1c1ff859b0ed2192441f83df0c1a1824307861300fe10f417885dd0baa335434094fb29ce3aaa1efc3df0fe1143621e92c087bf08a420083de87ff08a420083fe86af0d5c3af43ff8b361da4324878104520ffc7ca88ef07be183421e84758bba03a43af8357067510f623a8d4487bf08a408d926b11fe2394652875e82bb1924302860902ba453464285dd08ea2e9c25f851c82b3082400883ed107e08d411487f10fe61d1c2d68757133210042dd8611103e29a41d883df0b8a166c3b486490bfe1814304843d0a1a14248a681590a5e1ec416c45c58fde24141cc8e250e3a046c8ba86270c1116ee200859d115a27543f789050ea21d3c400854b07420e640a7812303360c6a2d6c80723bd152e45689d50e3a2e721f6ca89150e477a147c59d1e7222b435487210e3e1db4481427d91fe2754147420982e61fc411487f707da1fcc10489350f021ab47ca891313a61e043fb87f10572440c4728226841308a43fb83b302e61fc41f6823500221fcc403827d0c221fd48f089990e9e1d44104854b03ae09646098866841308a41918a6d11c2166c608876910a61924104454b84520ecc1f6880101c6298418d8f390b3e226447f85e51faa214a13ec80704521fdc1d987f10fe6167413e87590d4226ac47088670d76478213ec54b044a167411487f7076605cc3f883ed046a1fcc40086cb0b5a3b7490e88ad27f2274c47088ff10ce0e64144827d0e9e0a3a2d6c7f51331152e3fa84d3905a167411487f707661fc43ab899904e90a3e1cd83990246048438e8257063620ac31f841a8413046c30441579ec6182206ec83f05e6448402b8ead05960912047c8051b7e1fda028c5f51eb619a2008c011051e014400887f3011e037441684d30452082466281570b3a068c2a5840f092604fc32a84cd8c1a182429a927a8927006c26286210925068e42b81a319e9055e4168209198a201426686270c5633d48f0854b081e055c4a389c7101a0ec41d483a7028204fc4df93a2899b164c4a1815684131f0440288010ed226b42cd82090b26250c4b28d9308060c243328f6f10460adc44284cd0e32371a2c9cbfb11561c6441144d381ba022215fce850ebd037600880dd051f2a1c8f040dd80221d5c02880dd011e20143f98801057e134c3b489ad23c2486c3f8859b051e0c2445687191ae9134e1f58d7d198a46d400d87f1080208a4269820d0b1b05145c984bd0316063c2ee44d397ce1b8425e837103c605121b8c2f30e81) (ReplayFast.packedGroup 6 0x239422f834914c20d4416b887a83f722b44ae85f70bea046c38d917507d60fc48118228827b01dc02380110e8e04f449a8251106609f42f3946903f509f63ac88330eae138c1a042519c1e20cc3ab825100362a4c17287de84a305a43bb85e70d021c1454a882c847712f423b413d8fea011c03b87f700221d1c3c0813d072a08de89d875e83f71a043ee416b8d0e1f8209ec75f027a04142f385dd0d061a042ef816b097a1f9c0cfcced052a1b220b5d4690fb904f63c087f7003629144f189951216097c1d383b1053620344e380e106ce251c47283230fda3c442da4077833e004441f80470e8e04f40fd881f0f0205ac349858f0b1232ac22c845705e20bac1a8807f00361d7c03b8993045204147428133032d05ae09e8747002220fc0fd881f126a011c0d780770452363c3f987590d421d7c0d88199107e207c3c08f95077e22441d5882d1ff21ddc0b587690b360d6a0fdc13d0022011c3a381fb1c1e0bc441f87e71d121a2411d41fb827a067c008883f008e1d1c49a878103f608dc6c78cab035e4f2c22c845705e20d441ca875f04a21da431d8d471d0a250c114891b1c9e3bda128c1af107e05a40828cf5083a33b443e86c883f704f400880470e8e07ec3bb875904fa09421cac60f0c2601fa13ec5890d1232ac9e5820884a31d6441f87e705e608220fdc759002220fc3f987470b22072c3f382eb02d61da43df875f0f1e1d1c1b185910d421e043a987551002151c2b691cd04a211e40a486131b26283c19b863b128622645fd88fb123620ac31e86c31dee1654093416b907e16443f382eb06c601540e585df0fad04f60cf8011107e011c3a3813d04fa525449a839502d616442ef87e7089a1a520b5c16b075607ec41643ab86f20d8c0aa80571c2a01fa1cac011292a24d40cf80470e8e05a411b8cab236a33d467686c9148a0a6c683922484fb011c09e819f002220fc3a3827d072a05a45228415035e04148da8693083a33d42c7887d19c50e56008883f008e1d1c1d5839506f20bcc1efc36300ae4cec75643ab882610ec7564395808e04f4008883f0e8e0e543ee87df0b120bac224839f80ea006a1cac747002220b43ac883f28d20e5417587e70b220f0a1cac19f008e00443a3801b00ee08a43af87f30eb21a8441683b1107e162498f86930746112c226834924e245342b486070b3a0d6e070836b14d909f60cf8011107e1d1c49a8c2f0bfe163c69142518b1220fc74487dd05e60bc42b6882d00fe14fc1ef42378022162441f87470f5e1f7209ec3b1008e1fcc09e87eb0d421a6c35386a90eb2478490d882d0ed21d543a98a610ebe0dac7ba413d8ed2166c3b483b100221d1c09e822923de0f5c49a8155105a1d7c03b80e106d614fc6a3894b10aa34ca0fdc3c30eb104f63b483b1033e00443a38301243a250c470813d126a15f43af413d876220fc617858f0c321a3409e875f04a220b20cfc011008e1fcc4008747033e24d43ab89990e9e1d4411b87690b360d6c1d883d704520c04a4e87ef115a247448281fb04fa006c8c6875f06a20384536427d8c4e151c325839f04fa0e54391435b907e207c70786750ce24624178856f047732ac22c4237907e19246c2859d08260bac0fd91a5103d07ee209875f01c220fc1d883d7185e08a42c78237282229b20cfc7f5008e1d1c008883f00821e040cf875903f6006c17587e70b2219f43bb923d04131be441640418b1201020fdc759107e51a489081cb078620b20cfcd8f04760284326818f032610748c68b9306a2053e15f822880ef004441f80470e8e10341aa8935029e067c2a8921f074e04e40fd807f05e2097c540801b0ade01da0fdc40d033e0e9c2a8883f0b1e07ec00d864b0a1218120cfc40d107e47bc2c7819f075e04fc1ad80330c92082430282370a12006a1adc83f17f20d220aac83f089d053e3a38355008e24d40088155107e053c90d82f3148e3ab20a7d1ef0b1e20fc3af882d06d6053c10482371b0a1a4c34681990bbe1ddc02780e125c508de17582cb0fc508268f7858f081a20fc8f3834f08963e7c2e78692829f47bc41f814f05d6199a0a7d1ef0b1e20fc1048693035e11340a74209a3de103441f86670892325434281931b1d067e8f7858f07a6103441f81fb04e6067c0e78237069e112c08481930d2507ee17582c70fc5067e1e982731b0a073c349844b23cd055600880470e8e103441f921f074e055417882eb04e6392c0cf834f08a2062c019801b1b0a309a0aac40d107e11640d881af0c16103441f8459035e06c40a787df014a3cb4163834f0756008c9b1414f907e3a2400d40dd8c1e184c0fd40778ad21812023c0770022053c02380dd0fea1e04543874702aa183c30991ef03f701fc178883f1d121f9c20793ea82ab1fc402380770022053c06e87f50f0208243f98755150e0e24400874703f61d7c40a88e712fa262c1538d8f0eb21a84038859b0ed2192430481551546328c63942a7827e193430442758b12192c34941fb8fe207ec204840707d601dc008814f01ba1fd43c08a870fe620043a383b1079e283c20d854704e90a3e2a8801a84eb20fc13a801b033606bc1c2845684eb0bac22a83851afa05320fdc7470022053c03b80dd008e1fd43c08a87051e1fc417f82090fe61d5440081fb04ea0f3c4128d61141e27544788f390676)) (q (ReplayFast.packedGroup 6 0x265420b93b105760b1c13440418ed21d1c008807700e601f43fa878103a2189c3f986ad0eb21fdc4008e3d13aa274c4b18c472772257c3bb884d0b2207ec0f9867703961f9c0208c6283f725643e0871483e71da43ac8e3d13aa258c9dc87770b223e2c1128e3d13aa258c9dc877700aa13ba0e8c0730fe600440238077027a01f43fa87f713c60744416875907861e0441681fb0ed21d4c3aa8759100216440f98499094a473413e8479233507ce40087590f021d543a98769050a31cc0f9822d04550a164be897b13ae029c13e422d87f60fe42cd87810eaa1a84400822d141e3e8420d422d87f61e041e5895f19f626144e4864313161814229941c8457440c4ea89db12f62194639822b045a3ef20fdc7690eb21a8440083b907e22f244ea89d313b625ec623886511e6257c187830d141e127c2518c73045608b421941d18f021fdc142876910e233ec304813f0c0a07440e6851312163d3a0e8c20b03c607441d28a90839b050430441958bce4824348407d827a01dc0088747126a20cc40f807d00821624051883324121a4a03ec0730e8e004449a883300fa1efc0e58073019f1d5c1a0875880fb01cc00889350eae1d643a3883300f902c641983431066164490c82e9057a1ae203ec6ed0dd620b43bb82e9068501ce03b80cf126a01f40ca81e5105a20f43a38011008e02c405081cd0146074c0fd878119b201cc114419580fa1d1c008804700ee033c05880a1039a07ec3c087f705ea1e3c0518cd9050902c654989e522f2006c2c4941b0fc101f6067893500ee011c3a386c90162291414d807d032902c606789350e8e1e0403b88710d92011c3fb80a31bfe0d6c36e86db1532086450b80b10fc208a416883f11f2a244c219435b819e07ec3c0804700ee1fdc3c7835b0db24dcc11484190752062e0c5834e86b7033c03b878f0e8e24d436480a31bfe1e0402387f71b0602c4142d373045102c605080a3019e07ec09e80471ce210642c6860501621da20fdc0cf126a04f403b804700221d1c0fd86c907c636e414d80a3014210641ad82851b0616345c98769016204fa142c471142e1b64073834f09ba0a121adc9e50db64ebc50b87e085372a4c36d917915063cf20fdc047053607ec54982f593ca341c36e41fb808e01dc067829b0142073405183e307d2242ca5e41959526279436d917915064a6c25d91fc819f04f43a380111066207c03b80cf0b3a166c3b486490c125114349858f23da0572067c13d0e8e0044419881f008e1b2c03b80cf07b20a6c14b82290fea1d5c4cc8177105a21041a1874082ef51b43fb40cf8e8e04f40088833103e37dc02383b1100e05dc2c8858f0eee47b411480cf032a07ec71489a513c907ee18081fa819f0c042c88777019e0d2c0fdc3510ebe03846144195905a1c148f040cf8d96033c42041878e0a1d5a0bbc747002220cc3f38747002220cc09e8df7008e05dc174801b030e06540c98d4c830f1a4c0c281871a9905de3a3801100ee20cc46e413d80ee011c0088747027a16240bb88331c1e07ec3d7819f147a1f8c3ab877705de0e2a0fdc011027a05dc3ac87f305ea184403b87f71c1e18644f181fb0c761da4419835b08271ddc40386eb23c107ee350859d04f2201c2a3880103f60ffc11491ed23c20c14181841310560fac1fc83fb07520164229811b09fe2f3c4c68ef68827167413c880113a6247c2fa8a7306fd0ffe2ce83f11056274c48f812f15190bd63f987590d42278c00881770c22383c13c8833027a01dc3fb87470c4e158414682970fea1d5c3a782f513a620ac1f583f1074e08a217ac59d1002247c5468ef70452046c1d64177802204f42c48077008e1d1c49a8177033f029405187af15061b6c4f287e10976067c17a43ab838237c463941778fe61d6435089e30f021d4c3aa8077002204f42a387f70cc2200413e8947075621c44c28dfb07f60fe40bb838e8757151c2ce88ad0f021fdc9b988711a360c1418189851bf6272432083f91316114c02c84ff0e6502162dc87810fee21c41b389851bf602141fc838e86b7028c27142cf801e274a14ac0e3211109f64e389d509f5097e2ce86a1128e25ec45688730b5e07042678c72827b004409e86710ce6189c03b87f70fe620043a3825f0c923614328859d04fa383c13c82e50fc61e3c54987590d4207ec3fa87570e9e0a5213ec747243201dc02387f30f0229143ac89e31c7a26544e993b1058e1f7212fc7f30022011c03b87f7027a189c12f87690b3619c433988010e8e02c470787f504f21d5c4cc874f03f609f411483f1151a274c415878f0fb902c63f980770fee011c058878084bf184412f8394852b09f411483f1151a45ca09ec13d052a1fd43c0876900ee1fdc02380110fe602c41ca8d1b008e01dc3fb87f30f0202c412f86430c8a166c4e389c1128e0b3c11489950e324872167c8011216408c09f801b0546106c7878a0e84bf1e048b382291216408c09f801b04be0b9466c83b1130a1e3c4f1821b059d02c62cd88010c76459c114890b01620ec41e58a0f05ae274c48f8e4f0bed0b5e15b88e2816318ec67d880d0162270214ac13d0ed2166c03b87f700221fcc49a875713321844707863b03f602bc13ec7f30ea21d3c03b87f7008e200448583d920460e9c08d826304be0c141818ef7003625740a2818b128e) (ReplayFast.packedGroup 6 0x2c547a38b01183a2f22022c04516790dce23e8bc8862b2c6c1b98abe858f19ac00e8743138a12dc2ef8b97295219446c293330bb2326c9b18103058e43441d7401d8cd61d0c18a87f30fa225b43ab89990ed21bfc25489d5003912a63fb894711ca1d7c070836717121af4018401d905a166c3e887f71002132c7f5823d187e284c1f58895083638a46a684a910d20d44074875f08fe014c00e44a98d96132c7f5823d187e0fac2208d4d125605bc07484a922bd0c5618a8b3d0df62cda18ac0450ad2011437d8b5f1e8e0da43fd89af13722fec24b8c7d142615f47f5823d08820fac43689c50996089455c8d4d00a603846474045963628745b78b61127e1a6c11283690ff647744d889bb060a30641978865157e2e24070847f006241640b783150cb2236c02246878ebe03841b3902e8d0b184434386850c9a192c8e583a500360f6c09c91f08d1305bc8ee46858f6a1ecc342864d00351a1e3088685239619d2342c7b50f6619f600d813f0c1119de2ce8eba807f19dc1af803e8cef2f5c572403f807e03de32280f708c90e963ba83a48ceb184404285110a3247b403f81cd02724e921c9c3931cca18e631c87a68ce713cc338c649010919ae3fa89608ccf27bc3af457d962a2d7c5b0857d15d50fbe3c784991ba505be181816e8247048c1f7465f8d3a28da30dc91f2016186c2fa446788ce17d232bc139075118f65a887011649186e27f84c28c332c4c6308ae88c1714441cf80ac8be7083c12245bb8ff626bc5fd92f50c762c3c57d8b3929ea2f221cdc63b161e2bec7a183b307e248742f9839a84c701fc8f682630b760e9c32486c70a3a1812300c3f1160d17de8798b3c8b9f2ab48608afa8b8b422c411862b166916d62da92f716a916ee131898100ba182a2b3cb510a3f1c0c568423b8476147c05185671be916d631592f484fb144c13e457d87ee3faa2b7cc0521e62cd2161c2c31cd115b658d85698df62c522b0c6b315d514e658a84d38e022c321ffc1811a5907de400844103ee24ac36b86f9094d0a362ce87170082200445188ad13162574173872c84a31fc454d8228830f008c419855525520486313944081770fc441583ff13a6094c4c394d880471c5c3fa89990176008c11485390eb218442ce8e0f0efe20cc0208801024216442c4818712aa20b412882ef0ed21f7c31d878f0d5e250c2d741218e2e1fd44cc80bb004608a429c87591c1e1dfc13c861110661f9c3ee82f10f1e1ebc3fb8251100204843b441878b22061a05dc7f5004614e43ac86111c1e167411a8717133222ac47088ad131208a4020880104b63cd405d878f152605b42b840bb8efe20cc3ef919f05de134a011c5390c221674707877f0c361864419871723da1fd44cc828d04b61fc417f88ad127625744c488ef00461e3c3ef80c902b1008e38b80410e561cb427e84ff049a01741d683a70236008c30583eb0bee02ec19c8641037e0ab402c428d9c1e1dfc41987f50c3247b43ac828d030e20b442082ef1d12242c1288a9107510a362c88a3d0fce0a3466c45398826383c3bf88330b222a5429c45518eb2154420945558eee1bac3ab45518eb200ec29cc82d0fea1bb43ab44fb8e2e1f444b68d791de6275411488ad0dfe0bfc41689a10fe10e6ea41839b15f50426206821902120d3a0c3c1870eed029601280a51d2609ca271c4b7238913763af87f104b624da267c8390e7d1326398872d0f3e1402147c039051d11c63c787d112da1e54210875888bf146439e4455928e22b46c085b488a34fcc227c26725d6103c30093e4889b18ac2ce8dbb12d2259c4b28947123e2fec2d785f51b1a208c1ec848108f61554754428f881e0a3a225c517081d1126006812685db0bb41e9826729d910ee996801b08631934302429b8a2e188c14d4421807202dc39e85170a321444207801b07db47bc5ea43e38f3229e21eccd271cc629e441143cb879619ac645896712ca1e643cb8c4717f63ecc4048e630cbd0f2e6108e668773349c73188230f2e157a1d2c3a50e790eae39e84e5074b144403f439f827e503c32b438b906e184440f435b97f6125c70c849a86af208c6a4866484b7096c995835685eb03dc07a80588197032c26142d18d321d6215ec5170c090aee31d8e5285370e54142c51704fb192c3024027935e2fec315802684bf1444302425ba6561fc2116c139015908ae37986ef105907ce1b781f3157507ee69d8abb06de07ce3778abe83a3103c1d4404180820fb209ec4a3093d048631d83fe81bf47b41d44091824200a42d740858c22181203ec59d0c0901ce8448610808f4de41cf404180e6278c3a38011008e01dc03e87f500821fcc0e8875f0eb2198406f80850fe6011c03b87f7027a01cc3ac807d0e8e00443fa8781008207443af89e301be024447285470c0a37fc36481d3099102463a987550d4220044c489c713aa09f44af8bc9104a208c2a380910aa6283c11485fd0e66232c126902104b6336463981c5076225e41978d1681bf1d7c3c087530eaa1fdc40080df03e62754792827c83e716743af86a11002251c4bd88ad03e6179c2ea83ab003612cc2dd41f39002177c12f877681bf1e043fb87530eaa200415181f30c8218fc13e841b128e283c06f908883e71e043fb83c9130907463fa87810eb21fcc3138d850c92278c71e89d30b3a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cac396816d088d098e17f89990b3624ec4778d7103de1b743c78a9322ea18ec23e40858fea0ff42fb8045010a0ff41c9826304b61c5c3e084e5261e3814333862915d61dcc576466784b6305a314cbfb173e180c98686d106711396345825b07ee1fec242c767106626bc4dd8bfb10ca20943c784e51c1e12121fec04504c60c563b388330f520c541fe460397f62e7c10a8601a0e21e32131c7f504c50e463c781cb11d5098e1c8868b07220114042839304c6096c92a87fb136226bc5fd930d0b3a5344a1c439184c64c3c04280450fea14341c8825b0ff6381412d86cb0f8226bc5fd8b9f261a42ac838878f0f1a0cd43008b1515ee16747c1460186be26c44d78bfb173e4c343c786010fd6463a300c59d12760c1c84a450d9066184432486710c1214341f0c3e114c9098e02287f5010a098c1cd83928bef2c542ecc6e9162d0e6e345925504b61fec9fb89b0872720cc30886490ce21824a20951e84c701143fa80850366096c3fd89b10722098c58c8b150b3a1a6ca1f426387ee098a1c8ca3b0ac1098e12d89af17f62e7c412878f05fe463a0d9c04510661844324847d0c1237d409c814104c6163c0d98692810b1fd4042825b07261fec1cd804513620cbc12d8e0507224c3c4d78bfb11fa308c413862702ae43cc5728b390b3a19e20abc7671066184440f8157020116ee3b388330c22182ca44439b808a02143b3883304b60e4c3fd89af11f62fec1cd83eb272e47cc707881f23da182c2dd81cb0f1e256c84586028b7716ec1fb93e28b772b8c5dc8ae4873701140428767072620cc41388250c4e1e3c272867521e6072c7058b3887270114042825b0e2e1f043658315261e1fec01fce0504b626bc4dd8bfb173e21949868c23007e2c3c1c98ae0807f381412d803f0c720aac838843307662b7a18ac7a90ece20cc2728e0f103e30048f640858fea0c541cd825b0ff616ec30889af17f601140428591106607e4313946a8b77096c4d78bfb28d618ec31f8a0515ca2ce42ce83f70cf1162e02285911066184423e932503f2192c00d82e918b21f948f68e808953296c59b439b89520214022825b0b2220cc3fd89af07362fec308930d149e1e3c31386db0fba18143be9280873726c44d788fd17f60e6c52744a9810a011418a825b0b2220cc0788ce9003611f4254858b241d12a602280850b2220cc67480f1003611f418a825b0952162e3c787fb135e2fec41283f712b512a6022883319d21f746f4881b1cd20b2223ec611054d021612d87fb135e2fec4d888fd065e021418a946b0b16209425494390b760ecc23e458b9c164e5a042c085062912a6022825b062a1fec4dd8865135e2fec41288270f1e189c25490f30aff2c843808b36895320cc308860902720014242c81f076247b4219858f0c510c5658c8b15161e44c45704085810a0fdc2b0408584b61fec4d78b9f17f62094413878f0c4e1b7436d803703de1264042809d0d2101163fa8044833b067456c4283a10615fa117c7fb040305444d88827045e2f220d5c58b091e0802022c66b008a043e2ef8743096e46fa045c437050610d2022c045011608a408787f7179227543ab84a90ed1043e02287690fa2022c3c787950f2e1e643ac810f13aa2a643b4859b0eae17dc47882350fe222b49ac869f0629043e3e887950eb21e3c54c87d10f321e5c3fb8bd708362294220886d04520f8c1f887950f1e166c3ab88010cd6132c33086010fe21764488883b0f9210dc842810f00a606ac2428a710b323b2a300c7590bef279442145d98fe208d41148b9f176a22ac9ac83158d3a0bd2022c08b008a15b418a92fd0bb2209218ac31517924a52022c08b0cd61e3c0228b15166e54545ae85f713aa31c43fd89c506be279425645f796ba166c5b087990f2e2c0497e8b150f1e132c3308bd708360184452892d138a1f244f28aeb06be0c1c3fd91dd136226bc4dd8f5f18322e7c47d88650b8e42043dc94c5086d070e0e18202808b011437d8b1a808b1d0c04580450df62cf2022c045062b275463886fb0bed011602286cb0f1e1c5c5eb89c50df60c544f28b070c021fec578878d135e0c1c5cf90708117022c3a145458ed2166c333408b81161da42a2867313a6166c3ab87f7008a1a1480586af0d671da431d89d512c623944a3875f211a29cc0708b8901da4164437465f8b361fdc40088950fe2354485e86ff27e203d432f46af8fee0d9c3af46738ce601122a2c08b0ed21d5c3e880450f1e1e543ac86850a8a12a44ea45458eb243cc44a841f93ca2712045c08b0ad90b1e2cd88251ac6447420f408b808a022c1638b3706d21fec4d78bfb0ce50b1e37d82c6840314442a241c183820802045c2c7008a19ac26587950f2e1e6437d8b3716ba166c1b486850ff618ec4d889af02fa247c5fd821500c2119c045469185522b92163c045167a499c1b487fb135e2fec1638673a1161a143a142c7967a1fec4d788fb17f62ff43a18685042a0b1a2fbc3150ff515a6325801a858f1c5c36586850c720fe42fb40458cd60b1c02285690fee1fcc3e8896d0eae266411483f10f1623b433945698ad22c547a38b01179217664ea8c711b5e2ae22b4c5df0e86271437d9333096e2e5ca548315160e17643138103143e2bc2022c2c7008a1fdc4b689990ed208a45e4859b28e501161b480450df6) (ReplayFast.packedGroup 6 0x1d644f1812103ba02c41a041dd8b3a1fd44cc880723c21fcc011804110661da437587770b22077440f91ed056a261c09283f30e5507763b4863b0fea266440391e1000a206c0a481dd129e274c846882b01d20fac1a783a7039e0b0a0eec0410ed218ec2ce87f31002261c110900b024a5364160830508fe21bc126824f09860e9c24d83eb18061512090c759100e47840fc8340806301b4022880723c21fcc01180711066065413180310241065636581690eee1c14416884103ba0a4c485412592ea306449d94790d8100c640d877f0fea04944cc880723c201043fb876904c620b441e8031129e397424c8d830db638443d78cd88063076c4ba832f0d8223a4018414b8c2219240ca881e81af383c40e8267067d01b63fa82510bee01140a5825100da1c5c3e08ccb136226bc4dd832f11fa2fec43280d7042a08bc2138f250936233408083f1046b0c041d98a2f10bd08be9af8b030f1a2094155948481af1d9c419810107e23bec5e486270f1e3f7c117406d8fea17dc1b485bb0fea332c06b8767280a20cc24283eb23e6383c40f91ed0b1e14841d88ccb135e2fec21382151e4a126c498841b136230645f589bb10ca23ec48f8717052a0c6c374823500da2cda11acd850d262ae40cc80e11aa6311206bc7f5199626c41978c190b7616743b3883316ba28a48058677052a08d440f83b11576038406b8859188909460228071029620cc5f18530845f1844304881f02360e720a5c7f5029617dc128822f0296167492a8ccb13623b745ca8b0084a3052c2fb814b00e201141288fd90163177c2f388330b2209bc00d841705ce1a5c0588005103638ba173ce0f103a4eda128c14b045e3f64265859d24aa332c4d889af1832247c49d8bfb11f62fac181830504a21ba459c863b19a23972128cb3724c6422a11ace0f00e616bc13c847f14c108be0a58071008a20cc308822f0c9219c43049441174e015ca2285dd04ea1a4c082801b0b1e1474012823502ba207c9cf87db0be62eb211ac61110660214a44422f829617dc117814b199618444d889af11fa2fec97a86270c12040408d83f1256508be3088045029601c4419808508fa207c8f680170bee0ec411741f98c2220cc042881f23da163c23e81f90c9602c400d422f8b1e08d41b4858f0ff626bc4dd8bfb11f621941174235868607e43ee82e90c961efa117d255045e0fac1fd83f904a2189c9dd88231c7a2ce450a823523b9094630486050a123d3a11ac79f10421e6c475844116720ddc0b7422f904e345421a414b80e20114128814b02d214e40b4824706d21fec4d8832f045e2c0455c83b31a3108be7d483f10469052e0228071045e09440a58b19162a2bdc1b4859d0d360c047aa90a8829708bc1288661068e3a940a582e725f90d1e330821306d2052c1f583f115f618ec5118464829716748e78f4329062bec1d98edd211e22b448989d311fe521421a8bc918464acc155814a845f0944419861107c208bc32486710c1210f4a2285dd04ea041465e422f9066094430883e1067608bc5648703162908be41982510c220f8419d8ea50f8204041f883b3068e08bc5804347868e1a6c9c243478e062b34a3391dc8677184410989e50dc22a4c21e843084a3094458a833b02d2134a19dc2630e062b22131c9e504c610645494251824a20cc12883eb067607741c386bf068e011c6c293af043216243d78b930fc6511440c86928677049412883f907f60fac1b4859d04c60b9c5088b3716be18ec3fd817d08ca26c44d780e9123e2fec24b841d2606119c8458441172605bc08d91dd0e4a17ea173c84f0e061a6c2ce8acd13e2477431d87fb060a26c44d78bfb092e186c1ae4263906627941098d7d15261b841a78a912812504c8118e0f132509461b4825102d21fec4d78bfb104a1e3c12bc9e5048d09468e784a9046b3d644f241dd842627fc522418793ca084c3c7834f01d21ef2092c8330c2211f454989e5010a048640f801723d9021623e8611000a206c09c91f10ad21822038c045010a225409087f50fe20bfc12d87670e2e1fdc4198757062a1d6434c818704520ecc0ee859d293a22b43f794930bca01c421488d511fe275442a81ff10a60e640918d43024a03ec5f688d11119077611487f105fe1d9c1c988f311fe0e640ab824d0367193470d41878eae1a6417f8767106616eca02859d115a1fbc49d89d511ee253c19d80e902461da46c28c850681048e31d8bb910561ddc3c781ca82431fd404287f30fe21fdc022899902461d644f18121045208d40d98769072608844e98186836708a43f8859b1d961d7a090c0850eb2011401187f1112a20cc17f81b30ed20e4c2ce8555024245d20d9c0850fe21d5c376882d05fe22542cd855522ea18ec2c54123810a1d5c4cc87f300821fc444a87f71002011436581b3045208d40ee87690a1a167449d88ab0fde22b447788e1120a262412d83b31e6a4acc091890f0ae204943cf852283bb08d411487f10b3624ec45587ef115e23bc4708905123a077412d83b31aa20aa479a89df25660e648728fd504ae435444e41dd8b3608d411488010c760944097879f0f420b9c1db41b3810a1d5c4cc87f300821fc444a87f71002011412d82ff04c61da40d9859d127622ac4568a2b11de25cc470898912aa35c463586c103de077436e878f1526)) (q (ReplayFast.packedGroup 6 0x20843d0849b01f62b840ba81771fea0c040b4c5cb03ae3d8207dc0fb2945055e0588047002e055c1b487fb137231f431380151571055e0588627003a005c0ab83690ff626bc4dc8bfb18fa2f240bb83690ff626bc5fd882507ee05a20bbc175133a03a4a744175933a1afc0828a9300360cd425f823e82d30da43fd89b918fa03ec86541578162011c313801d002e0da43fd89b918fa055c00a8abc82af20843c786370c6a18c43d0876102ae0cd412b415791ae1a6c3fd89bb10ca26bc5cf89b10f821c0c04581a71556438417f8522824726bc5cf8dfd01f703a44ce40b1808e18c400b8b3b166e3d0c05886e924b502c63188a05166e005c14e86370c6a0da43fd89b1135e3064197898717f604840588bc9104a4d3c1f583f90882106c096831b01af07643a887ed02de11fc09240b1853a0da43fd89b918fa26bc5cf8bfb13620cbc60c8631140a18dc31a878f0f4220841f3888d0e021c0c3fe945b1f2203ec6a889e526b9011e00b8b51008e01b63748b52808f02c400b8b5116aa0da43fd89af17f60da42dc8b1301ae20941f583fb07f20fdc1c78ae90a8e011c380806d070d035e2dc879f0f420e3c0ba817f137231f455b8bc7022902c600b8b55002e2cd4322864316a21a6c5898a0d01620da43b191dd135e2fec41283f9088205bc23f84228163005c59a86450d362c4c3b08821114a0da43b191dd136226ec60c88651b0e420407083170c8d00763fa801d0e85011630a825e803b1fd406b89d5128e01140d980d713aa224c02280170fee0074091815701621ed408e811e82af1fdc0a5c22907e22222091c12301ae276c43289d912d627544b188f111ca274c02287570fa2005c40287f7003a1da480c859b1ea615ec80a815702d222541f8814b045105a67a0816d0b3623f44008169029608a49598edd1f763f5434e84e082973d043d9813f1216052a0b4c8010fe2096c17f93f105020b820abc01d008a1fdc0b483eb07e2055c1144169802e011436581770246035c4ed886513aa1d5c3e888050fee06a41698437034e1d7a091c0d713aa224c02280170fee189c08f89ac81af048c06b882282970ea41d791ed0e76185405640d78246209400b8045100a18ac4d686270fee007444a83f101ae08a2091c0450eae1f4400b87f7003a1e3c3ca879902ee048c0b489d5128e052c1f583f10452055c0d9d0350ebd052e4a38017008a1d643e888050352052c6ca84a0835323c43ac87690b3630dc80a84990cbe1b9437f884082ef1d6420f825a82d3005c00e80450fee048c00e8045002e1e3c40287f7104e0fac1f8822902ae16740aed04d0ebd055e8e583a507b6195a0a5c045002e007405888890451048e3e887970f1e20144d6862b104202c411483b302a61f2421940458fea01143a14121a98655ba022c7f5008a15b206bc0b10f6a1ecca37899c8163472c1d2861707b604e430491f10239011602289d518e21fec05889c500e30d448fb4045808a01c406b83690ff626bc5cf8941138a2e145f38aeb0a7a348206bc6fb008901c600b8071008a1bec926882280e31e3c20f807081773bdc111835c80e301143c780b1135e01c45cf86fb15d60aa40f78f8f12c102c65c084ac80e3011403886fb15d6324c59b4045808a27546388daf157d011600b80b101764e6402289608177496441140b196c21e3c05883351af502c63c7801724b2107c8e9882680e31fd400b921280db2e14592401d8fea1d0c3fa86cb002e00743f9896d00821f4440289990eae1bf43bb806d13aa274c4ec89db12c6261c4b588650e561cb437f882d00e22e143fb875f034e05cc44a84370f9619ba038c80510021da44d6859b0352170449d80c5038a3702036c01d002e20143e887f31af21da44b680310eae1bf43bb8045970a2712018c895104900763fa87430fea007400b89c506d21fec4d78bfb00622d842be870704263dc2018c56d0df626e463e89b1065e30641128b57143a1c043fe8abe803b1fd400e401986d21fea00bc045106601c403687f700321d9c3fa8757062a1d6434c801704520c041d98031016216743f788551a2e1d7a058c611029619c4324881f0bbe2e9c304928d0bb900c611483b306020fc43ac86990ece20cc3b488f30b3623fc4ea8edd0732253c12681230366055a00bc04500da00643b38071280a02c40188833103e47b42c78d85002e1a4c90483a3281206141a482390fcd02c602280190ece035a018c7670b760c543ac87f50eae1fdc419881f076215540e5878f281e05b42ce86990ebe4ac43af80e106ce1da431d8801060a0c0c359882b07f218746d2401980da1fcc02280230fee20cc018822900321d644f180b10176189c31d87692882104a05dc7f30d42010440080ba81631fcc3ac86a113c6008c0208301076602c433884f30e561d7c519898881630c043ac86a107e21da4479859b11fe26248ba92b30e56189c08d84f30c0d0066036803104521fcc03888070032167405891e102d21ddc3fb83b30602120c34340b180da167403888070ed218ec8f083010fee0fc434d80b1205245d41f7882c803301b411480450fe6008c038883307c21fd43ab812102d219243bb86090e0a0574a22882d103e00644f2412180da01143fa8757133201c43b4833b0b3605dc41640b18d3605da018c06d008a01c440391e10062) (ReplayFast.packedGroup 6 0x4e5c1fb86e915d5018e3b38825104e1e3c313845f016e073430b83aa807f005c1b487fb137621944d78b9f17f626c447e801d000e1d9c38b87c10d961ea439f824d00724c3c527803f00c6189c570812315ed018e7028369261a018c6b7878d1cca0aaca428ade80c7301c57f4039800e00743b387a90e7a144422f839f007202dc1d591ed0752319c30b81cc80972d745768b0302ae0d7c1838a1f135e18dc5fd8b9f0c01011e1d686170c2a5142018c96b0c5900663158c05085e0854088801312ce26c4334842b0ff5004e2ce8c19008d00463fd89bb10ca26bc5cf8bfb13620cbc60c83f721c220943d082ff217a265c14085230ab606e483040078fea001c0088017100a1674315815d0fed0046003801313c61d643ab87f3002e20143fb80110b3e166c2d0801906561d7c40081a706ce038402580311c7a21444ea894711262394376811909b21ff2018c6350c6e00c2025c3f90dda440c4ea86eb100500c6070836707ce016444686e301fa018a00cc017100a00743e0889500621bb44ea89db11e221943f887ed0fee20043af8173034e358410e808b03fa172c46c4011800e004c4f187590eae26643f98017002220143fb80190b720234195875f100202ec0258e3d13aa274c4a3889311ca0494376808e8177038449d88ab1122250c47086ed0b66023e24187fc809718dc31a862706ce069c181808f07f2440c221891913aa13cc1e3894700961812047c303060a110402c888b08fe03f40928891212502363f88ec70061012e30b86150b5e16c403f827901b1006640288010ed226b42ae900d2ab63e8406289d513a6251c4b189871d763dfca6c872b094607140254013800e007400b87f70026166c3b48019010702ec55a88048033225400c882713b225ac047875e80331fc444a859b0ed21fdc313811f133a223c0748b9f1aa1004e04180070eae26643f9801d002e004440287f70026006404689d31df602ee0908228811b1d5c60c832f1276402c092956f060a21bc3af88e906ce4162009c6cb0eae005c402801d0f821da400c8013129e274c41188270f1e0fac07d40138ed21fdc40290d927e2200460c832f130e24ec80581251d760c1423f84830cb221bc0b780130a1e127c26189331306230438984c9107a0b54127887b040e0384856817b04661fe44d988c28107001c00b89ad0c4e1d5c4cc87f3100a1fdc00e801902ea052a00cc7f7112a1fc412d82ff127622ac48989d3128623841408ebb0c5d001e0038018808f247c2d880831ded001e0238007003a1f0400b89b1135e26e460c891f17f625ac15b808d16262c6458a812f1b2a02c633280ff110902360238007135e2fec41189b1123e306410a8efb011a2d7c2ce879f017616c2046c9af17f6011c10a8007003a1f04046859d0dd21cda046c017135e2fec15b88231362247c00e87c11c7a238c3cf893d025e02c40468b52816326e44b589b118323654a32408d802e26bc5fd882318c21e3c0588ae8808f011c2fb8ccb008e001c4d78bfb011a005c4d78bfb000e011c038810d01a104b66b7893b110a031433681a7109104364d78bfb1c7a04b455d407196aa38f45a94047808e2c540b4810d0e061fec0388ac8821b05a41958047162a2c6434d8017162627f4003801d0f8226c44d789b913762fec63e896b10ca209c411878f0f3e043458781770112084c3808f8f1d4504365fd82b711f630642cd8d631ea63dfc49d8ebb09360814187830d0e0221242308885021a19b20b4c047162a001c00c8ae116321a6c00b8b1313fa26c44d7832f17f6208c15b8e630f3e126c1b482ff02d224ea023c019000e011c0bf89af13722fec63e8efb035205de003801d002e209c1f581770d6e04720d4c007135e2fec413882307d61e3c4d788fb01f604b455940fb9ea603ec7bf417f96fe26bc5fd8c61155604b64dc896b1b7d04860bf8174808f001c00b8b51008e048441189d518e204b2090c017000e011c3c780b1816204820bfc6bf0239048600b8b51166a0484096c7030ec601c45684121935e2fec47d88271e623dfc1f580fb81d212641a48dd3070d011e574861906be27546388762800f005c023862b16a201b4023862b002e18ec59a8b551626189c00e800701f62ba409089af13722fec63e8bc902ed04866d78ab681f70fdc0bf40078c562d4431d8b351626190431f878f0f420184220892d0162001c57440b196a21c0c31e8ad104263e3a003c6cb141a0d7c3fd859d0d3626c44dc893b000e11fc27f88870e0212aa023c0b1008e17da06bc7390661011e05880470c6e18d41b487fb135e26e45fd8c7d01ae2d74213844110da174437b80531572160486140d7803a1f0402380b106d218d431b925501f603443fd89af17f6209437483f908820fac3fd89b1130e0cbc60c8a1526be048409680d71bd503ee1b48637104203443cd87a10ec203ea0bfcd1d1049055e3748b8115d903ee46b87fb137621943819395011502c605880470c6e18d43188627003a005c0ab89fd16322c5434d83690ff626c44d789b9130e2fec5cf8c7d01f620940bf8ae102ea05dc7fa85950b3e172c498944282ff261c197869b080e0bfc1f38061093624ec44689390b3e172c65981d70dc606fc83080bd067903ee1b487fb137231f44d78b9f13620cbc58a8b190d3627f431b86350c4e))) (q (q (ReplayFast.packedGroup 6 0x96c3fd89b912d626bc5cf8bfb13620cbc60c8a392426035431b8635011a016c4e7408d865e096c5b08af116de2afc34d82ff01c224ec15286e30119016e047825b0ff626c460c832f135e2fec5cf89b912d603441c4921301aa189c04f84cb016231f44c3874304b612dc4ce80e91546183427983b5009a016c62788311571016e55e805b022d035651c825b01aa2d845788b6f157e0bfc19080e1211e366c6de8e2b10460a1c3cf859681ab28e412d8d8d15de2af417f8321211e36f4715828710fd02c612d87fb137225ac4d78bfb1362247c0a592130c56363415b812f01610346047825b0ff626bc47d8bfb013e132c0689213021e3bbc0928ff701aa398483f8795088224ac4e7825b0ff626bc47d8bfb136230640918aab15ca460c5c48fed0ab1043e04780d1013e043c08f86270e8605a6a548e8309ee2a8c8ce85190c19047e068825b0ff626bc5fd811f013d043e12d87fb135e2fec909862b021e047e9ab88230f1e0cd2068c717011e001c1c483d70296007608f80d11c86057408e8e71282e00748e583a482bb0af433e4157827e006a0a5c25b0ff626bc5fd89b1242618ac07f80b70026208c08883e2824b4d3c95b412391f62fec52592b68097287c3138122803b001c1eb8079027208b402585170039034608f800710221dd499a80d1045a145c00d411f800e185c30a877500fe099c228410f8ff626bc47d8bfb0b8a15bc4109351095a287c2e7410d8bce19ea043c007106e103c8f993051c1e021a085c1fb0ff5023e3fa808e81f70c0431d8c19065e23f448f8edd0b4a0a5478f812f0d523c0419b876d09fa1ca42ca83a0811f037c047408781a2021a07cc1c70386309206fc10f12c103663808b2a818b291c00d408f811e1d0a05dcaeb223a2cda047c0bb011d02f619584250c76358c87982b707d6081471388b28177001c90d810a811f023c3088e0f095a096c05d80bd166e18ec8e78a1f07d647cc58040bd8df62cf46cb8abe8177096c05d8b6116be2cdc31d91408177167412d86fb16de0bfc05e4045808a001a047c0bb011e2584265825b0d961fec4d78bfb173e23ec37d8aeb166e14f407b80c50d0a397424b911d1a4e29647af40c595d62c049948401132102ee0478007106e096c00387fb135e2fec37d8f4716be2cdc941908b07ae02ec40f408f92c2096c003883716c22bc493382ff017a2dbc06289c509ee023c068c00707ae104440f83a902621dd2062c007138a13dc022c64d008a182453481330ee902f634d90a901c22afa05dcd8d1fd6189c1f5860528461e22047caf1160e2cf455f840112e101b665c8d98809314cc28d4039a3861cb2018c5a908de24ea00ece710cb9005e9dc8fed1025001e00b801d000e00e4047806d0fee201c8f0859d100a200438b87c1017a00c411480891afe0c045f189d305a224ea018c62b071201244e989d9006202ea024c3890b3a18ac10a82b7104e02ec48989671eae19a433285f9085a221403486771286012421580f8817730647c880ba817b16743158d9512862fec10a86eb0e6d02ee60c859d0b5e11fc80584e1002501b60038017003a00e404787f506d21fec38b87c1016e0da43fd89af17f626c41978c19141a2c4c5a882150b3a402c14a8f510b6216bc43787ff08fe076442f84c12902227400986270c762cd40ba806c816f18ac2ce89b1135e26e407f8c19123e2fec39b896b04ba16bc2fa82b71e4a118c528408f8fea00e400e80070ece005c04787f7100a1d5c3f890a70c5616744e993f1123e20e461a85f4811f096c38b87c1011e1fec4d78bfb277a18642ce86e901fe1cda047c25b0e2e1f043158b1316a22ba42ce82ff0ff60fdc4d889af12761a6430140398fea00e2045ceaf1afa2a9a01fcb811376219431a86370e72022a01cc007003a005c01f87f7100a00e40318ab5045100e601f87570fee007400387670e2e22543f8825b05fe00e404782290766209c4e889d513a6276c12688e511fa2194267886718d60a0471290e11e91023e00e80070ece02dc003801d0ece0e7c05e80df24ea319a01cc03f0fe20bfc12d88950eae005c40287f71002001c00e87c10c4e26b431a8637017600e43ac8699017a08a40c183b3011e23fc48a89d5073210cc5e482b104f622fc25840bd8ece0e7c8f681eb009500e600e80070ece005c3d480391e3a1cfc39e822911f202246be8de90fc20bbc13840bb8c4e0112047c8f1115a1ce43ec403f800e007400b803f00c6023c58a8af701761762047c01d000e00fc047806307e20402047c01d000e00fc0318717017a031466589b1135e0cbc47e8bfb17864df404783dc818b0074003803f00c6005c1b487fb136226bc19788fd17f6031458183b306e63bea062c0630176040205ec03f002e2d4400b801d000e018c57f806d01772f8c04440638ece0e7c03180b78c2a182a031d0dd23da0ea41d6841904ce006c03f85170c2e08b2025c0450c12185c03f403f800e1c5c00e87c1002e0da451c87fb135e2fec5cf803f00c64c3c702804b16262c545708af7162e1a6419c921d1cc216fc39c404b86d2448c3fd89af17f626c447e832f261a35bc611804b0f4a126c5e1808f919a08d2031c03f00c617da046c5cb0935022e31a863707ce024c44688df0116069c05e8c3280c7001c00e803f06d21fec4d78bfb00c6) (ReplayFast.packedGroup 6 0x30641978bfb173e2e7483880d5018502be057801d0d964954036807304b61fec4d8859d12761ba429e40af803a1b2c92a806d000601cc01c825b0ff626c44d78bfb015e001c1eb82f3106a09540028819045a04e466981d0815f096c70281011276460c04794f517390076039806d000e00e408b825b015e2bb40e180030072045c38b87c116a6496c50f87fb160602dc00e40af800e00e408b806d0386001c01c81170ece01cc03682f3106a02bc05983551fb23164744861f02ca06ca059c25b0dd205ea057c06d000601cc12d801d020202bc0479240815f0074080807300da000c52089b10a0e306420094e4811f4cfc8c180878c62287a039c06d0072048c00381c30072048c003837900da0bcc41a8003010e01cc5ae8b531672496c3808b2918b230bc66683eb180a17a44d34087800e486c057407380da00e4059808f0072021c03680030d9601ca059c6cb015f3f64003837905e620d462c8c2f199a11746558e351d16334c306408f8072001c1bc82f3106a023ca07841514ba116a047c76703e2001a043c00706f20f5c2068ccc80e7490492a80730dd2498a039c63b0b461ba47798b0080db001c01c80030ed200844cc859b00da1fc4039803b12aa0bfc4578c2d17121d7a039c7f100061da44d690410ebd01b601c8007004226643ab837900da47dc3ac406d800e0de400187690b3600e401087f305e620d4365879b0dd606e43bb89ad18b230bc66683eb081a02bc8ba4045880201b201cc7f50e86048c02d8757007201143f9899900b6000c4d68769000e166c27d8804808b00e402d896109961fc400189ad100a1b2c3ab87691002166c0228f530b8203d412d82ff00e600741148cbb080215d44ea89d30d3e1a742cc88f111fa130445d8c25113a03e4156803c80e7016c40087d1000e01cc456857512ba275411483d7214901ce6cf85990bea44641ec40458006016c4d688050ed21f444a7896313aa32ec114808f003900e6003921b00b61fc412d87570006258402280410fe626644b687690ebe03cc17f80e10b3624ec3f7912d0072253c42a83ff08023ec4371832304fe114a022c75f0fe20bfc12d80030ed203842cd84f70146021c1149367080223bc0368c190c7601cc022407d8c7610fa001c7f501be01f40df80cf038a069c002877f000e0bcc41a8c59185e02cc20281d703b2040400181c716ba2bac9318ca71481071e12d87fb13621ba457681c71575000e92a875700061d7a0ecc379148e117408e8e350c11000e18089e30eb22014400825b0fe24f142cf81c70005075e0038139266a0c9a0e3c2ff01c2306419783250d7a16da001c40111de274c19c80030589069e00382f3106a316461791211d5a207ca3482cd1d3102ce06f80cf038a001c179883518b230bc0d3807d24aa06fc06f800705e620d42ce839b06f202cc22e8ccd03320fac0e3862b1bc230120e3cb5129022adc5e3836f2151069e03e80df019e071492a81bf0ebe069ca5b80b3015d071600382f3106a316461787672242443ca078cd51e5e335a067c07d1fb2033a0e1c03b1fb106fe03e80df000e00ec7ec81b98aa2001a06cc1af082a116a03ec07d01be001c179883501b212dc62c8c2f03722a4c3f28c9b0b0d06e666a8f2f1339069e4cc87f10ebe0bfca5b40d980fa06e406c80de82f72d445758af91601036600382f302f6045c2f680d9022e069a06cc25b01b2452c55c41b981be01f408b8999000e037c08b82f302f61fc417f85ed0ebe52dc0d3cd7d2706047425e899d1546133203ec07d000e037c179803b02f6096c08b88351afa33146c2801b035e04cc2ce80d914222bac5af8ab90a7a2c9c07081b30202100409285b300e611ec2ff86b50dba07bc9fc86a9034d06ce00383d70353103c22c41a781c21674003803b080204942d9829500e6120426b85ff068a1ad407586dd093e07bc18d8c250776094c60541259286252c5cf8855184a41840f781248267001c0d786110c1217fc099800481b3096c2ce80d90e02025457182ff2151036634d80d880fb001c06f82f3007605ec08b899900f905ee1bc80571a0901f612d807d0fe104960e9837080fb001c06f81170fe6008c17988351afa33146c2801b035e1a4c2ff858f0d6a206c5f794f70dba2ebc114927b03de0fac03e93f8822f001c41a87a90ece448206fc7f501be045a086c5df0219045e3fa805b0fa21d5c37e8777022e2e143a1411780b61f443ab81250fe61bf43bb899904b61d0c02d87f105fe1d5c3e884b70ebe0384a5b817b096e26740748aa30c1a13cc1da8c4f009a26244498116824b1fd44e287f5000e04940d387f50e85069e3fa805b0fe220143e8875f030605fc4b041838c56113481a87771286333c19a417f82d212dc0bdc655222d016e3fa805a82ef1aa41ac40679eae1994334888500ce157a0b9c4810b6d05761b788308297113c28b8622824b12543a1405b938a1d0c02d8123a436001a08fc007081a4c12087c36f157902ce003837907ae10344de8e35260a216ca6b80b304e503561808f3501c2423c1dd859681a3142c41340b1a49a287a00ec00707ae007204fc11d02b9023e73183d90222004a02dc05b1389023678c8c251bfa0c1c200852680b7023c12d8a390ff626c44d78bfb173e034402d8a5317e64a0c31b86350df6023202dc0d1011e)) (q (ReplayFast.packedGroup 6 0x23e439e411f937225ac4d78bfb1362311c404874706ad045e47d8bfb0b4618ec84589b31ac60adc31c40df97aa006a06ac3eb1ca1033e0d8801281931ea42c88d4e81870bac00d40bf90ea065a018c59d006102f612d80bba4363c1a059c003100a1e044d685a70ed102be2a0921e815726b4820876881230c4c1888c8d2969023e0018b0b13422bd2043c2f3235620fc1bc80d90486083c7968d852071021609c8e6d073d02061d8804680fb19242ef859128821a3c304883f2889018e3fd89af11f62fec6b1837c80b7013c15c8b0e809f23ec5cf8bfb0b3632bc24b8d63066e0ae424d82a515c101163fd8a390077003c4d840398c92175a011c0030d6100863248b9680270f540d44009907e0bcc1bc80d91405001e09f8005854e408c1ca40038fea00e40038013106e00140038021000614c45d64005800600244168757133200145738013011e06e454980450452000c416803b0b3607243b44005800620b457387f30b3a000c4168007002620dc0dc8023007608a41eb83550d6a00140d893cf009e1c1436d86dd0eee12d4207912a809f001c1eb8837000a06c49e786b5081a26f408f81950a5e063c0848e688077076c180921d11c236f43af4009800e004c41b80030012023c5d68247152616443b54009800600ec195825b00122b4c56b869b05fe167455480e12151002601d870300122c04009800707ae0cac12d883700060e1455c929901c22eb4023858901e21ebc5938515009e189c3278b3701e6415a023c40f003606bc22b400988021bdc5ae80130006015455c82470b223f8c0048b368077004c00180071e0e00ec5698ad7158a2aa434d859d01c242a4a3389bd023e1ba456a82470192188407880050262006a01dc047144e004c01d80031e0e01543818a11160216740708301175a091c51d8b370c7603ec4a78e5d1d4e126407689f308f216cc04889431296246c90e8855025e1a9c43b8324808f1c0c5af403b80761c0c575403b8006001c41b840d137a047c01d8591175a33a40648a3b1cd200cc20e403b8006091a014c0290fe5004e3fa803b0006001c00980211389004e01d875700261fc417f8003105a096c4cc86ed0eb2271402382290802016c3b489ad0b36371c724917480b7076c3828777096e1d7c370906103de3032023c03b00261fc43ab8003105a1fcc3768759133201040ed82ff1002096c023805b0ed226b42cd8dc7115a1fbc24c898910aa1c148e286db14be06dc3c78dc10e55016e03e8006808f000c41681db09b900ee3fa805b000600ec031806d0ece001c1eb839f008e0d52031c01304b6018c00185670ff626bc47d8b9f17f626c451c8081166e2d7c575834d249a166c798863301760a942358da901ea125c4cf408180061c0c56b8ac522622b32031c0030076016c00380890202018c03ec07d198a103a03ec00707ae06941d481390009018e0018bac807700ec00980030112096c3fd805b0f8202dc12d8a39000e109431587fb135e2fec411879f056e30144d8891f0b3a002c1328ef70bea03fc6d480bf09fe267a01dcb510006147a009c7f5002500a63ac89e30d420a32009c007007620d40018029002601f403183d7081a26f408f8e35136a4f3c22c82f104e6392c912927f198a2eb203ec0130076000c003876700c60f5c20689bd023e0d5471d80ab04da057c8288135281e087c9124063800601b2009c007007620d4009806307ae10344de811f006638d41a793cf08b2073c178827280c700a400180891d61004e01480070076000c3b3806300260f5c20689bd023e0d5471d80ab02be414409a940f09aa062a009c00326c2000c003842501122bec783801280c700ec001806300db02240804029800e00ec01087571332001c402806d0c5601f411489bd02361d7c014903480fb0c04a5b875e80e7176c4ae406d8076001c0108003105a01cc114806d00fa1edc07884b705fa068c6c1865510ea133203ec6ed0eb101ce003883507ae10344de8139027e00140da835508b20bc4202406d800e00ec3b4859b135a000c41681db00421fcc03b8301243a40a44b984990e0a1b043bb847900aa17a4276403b8fea00e602d8757000620b437f87d0803b274c05e40038fea00e4001800700da020401d801d0bd63f6400382f3106a35f406480b310322f02022c00707ae02141c5401d80720204003803b000601b42bf80af0c76168c00e8039000e020401d800300e601b417988351c0a030c0228dc700fa12640f786df042e1e3c35a81af22ea443c1f5858f185e1162022ce0504b6011494f8b00808b021c34d8aeb008a2ae2043caef008a2af203ece0504b6168c03e893b010e299a061d2552a021aaa057c0390102001c01d806d05e620d400186110bd63f646be8bc10036023e3268132810f23bc6128560802718ec3fd91cf01fe30744d889af056e004c132811106b5020601c8073015e0074036800705e620d40018087266a023c59c80b30f5e03c404040b3800e0f5c0d9840f1ce6006a047c06d00e60074057808f0b36096c0588b5116aa1a6c0398ae905fe2d4412d8bc7215102c6318817d0ff612646ae408fa4aa4474576408784b63814080808f0162021c7a19090810f381412d90910d362bbc0438b54816302c4575408f84b64cfc8c1808f0802281459b87fb143e26c44d786370c6a) (ReplayFast.packedGroup 6 0xbcc40288010d5a02943b489ad0b3601c44ea89d90612251c4b1896b06060c146c9825d002d01c61958389084a037c1ab81ed12c900fe0dc822906020efc4748b8a807b1f0438b89210a5614b433285af0c4e16741494011807a00440d380199a822c4a008c7c1007a01c41c482250ff626c44db89af137230644c3897d17f623ec4b580b7039206a40db85bf0032109c6b7849b0126018449888c1125a027c2dc803f038e07c435080111c7a033463986f5257e11a42d7403f8f821fec4d889af17f623ec4dc896b036e109c04f83890032070c1128023010a282c01f409f8b7e30640ca81f9044602a46498f7f2772208c12e86d3025900fe3fd89af17f606dc2138389003207245cf85b9013e08bc0df882705fe0ce401f8d50813f437404f801b039e10641d440b78ff6008c35690771362311c406828b135e2fec4dc896b1eae03fc60c8c53130e0e2468d91351b9e2c5c03a93e925561a843cd8e3f04e501d64d88c190f821c5c490852d1eaa16da038c075044a02dc3fd89b1135e311c5fd85b500e102de11287170ff626c462380b700e34dbc032403d80461f04212803d071201c43fd89b1136e26bc60c8c4712fa2fec47d8cad01ae2d4c0d38b35267e399c6578497001e057c57481991c662d543508c6913460b1c1a9906302dd06663b280de82bf1fec4d788fb17f6358c4d88c471cce0cbc04c911d18720df206fc40d010a02bc1d7878f0e76057c41140d780e21fec4d78bfb007a0e24179842500461ab43e080d701be09fc08f828681bf1fec4d88c19195a26e44b589af11f62fec62387c10e2e1d9405b80df035206540fc80a9037e017c15b8333053d037e40683570762189c14940d7807a01c43fd89b1183232b44dc896b135e2fec623842500461f0420680d704fe41dc18f880d05162ce459d83b1079e007c9e5806b0dea06642b240d7881a26bc5fd87c10e2e1d9405b80af010a1e3ca1488230a22057a038cc1d007a035c06f8b551c6628340d38b53084a01c441281810ff626c44db89b9188e25f463e8e67003e31a41f2831b115206b414e8ae905fe02644d185fd054317240fe8c72853b4fb455b8bc728a5037e06b81a716a6008c3e087650ff626bc5fd8b9f014a2ba404c867f008a16e4042890707d602bc3d6811d013e0a8414940af810a4e4439f873d0756117c136851707aa037a052c76505da103413080af290e4fcc05291ee81af16e417980230d5a1fec4d889b7135e25f45fd8b9f053a07240d485bf0556071c3508e3d1c7e440c31b83eb055a06fc17f907101ae24ec0308c730b3e24b437a84a6855b0984057948723de144c25c848d08ed0aae4dc896b135e2fec3e087170eca02dc04283570c4e0a4c30482a18c1a14d48f7429d937225ac4d78bfb1362311c1c482f3084a1f0408f88090e8e20341ab83b10c4e0a4c05782879362311c404880d051626bc5fd89b912d63d5c07f8c1918a6261c89a8dcf050e0a54350879b220609ce4d1826304e608142cf892f055e32ca14acc5312422bbc2968d91013216dc070855e815f10340574293810a0746306851703a100f62128075007a1fec07e87fb135e23ec5fd83011f3206a40ca81f92ac63dfa07ec17b063e2bea03ac1a71f322bfa01ec0230d5a00f403a8f990352071c3fd89b1135e26e41978bfb18fa16fc730937d2206024c1f3844103d61bd445b888d10da03f40d2407582f627e45818b050ff603fc35089b1136e26bc1188c19188e25f45fd863504e6203488189270836373c37a82b30a4a24ea01ec0230eca1c5c17986ad0f8204041808f9903521fec4d889af137202dc19788fd17f62e7c63e85bf1cc24df404983e7088222dc44f888d10da00f41bc80fd06ea1eaca078cab00e903f611284cb00a603f201ec1bf03d637f45ce8de7007903f618085b9044a0cac0da908f02ba36f41dd80fd001a077a139ce67003e09ca131c9b1135e311c5fd8e6704c50a3615c8b18850f399c5b38aed04c731a400f826306350a064d78bfb0c560a84602427f835207e471e81c684f71d941ba427398d20c6a138cc61104629343f841238f52048a0adc40d243e0e9c71a815b08b109963b08e7f0835098e73182f71046209431a854a84c34fb4523946e84bf246c52a873684af487c22286e517ea488c905840f17a9000e00189a884ab000c2f7425380060c2a128c00314dd093e0018726848f000cab042398006098211ac0030f2108ce0019340845f000c703422d80062652113c0031309088e00192d482c7000c0b1421f80064b9210ec00314c5085e0018db8842b000c70442078006225a0fdc00322a107e6001925c83e3000c94b41eb80064bfa0eec0031b69076e001932083b3000c97c41d780064aea054c0030151073e0018e8e8393000c51241c780062dca0e2c0030f8d070e0018784837f000c57a41b980061e020dbc003163d06d60018ac28367000c5bb41a980062db20d3c00316b506960018b30832b000c5a0418b800618920c4c00307d105f60018adc82f7000c585411f8c56047a0afc6270c19054e08e860c82a3128c0b740c3907e503c3ee87df0b12030a09acafb13422b92091c1230fb901a601b822c80cb000c58f8a2516164be418083b302a22f2477d8c2302a652142b98435055622fc46b82dd00ca01a41408fd3031104ce1fb82268247)))) (q (q (q (ReplayFast.packedGroup 6 0xbcc03687470f0e06c400a87fa80db0bcc005883f22423ab416580570ff6092412289b106f2074c1978f951c0a36f4556404b907e1924a20804b0c261e1a031c02300161d94025805b804e01467cc8100809720fc324944106860bc41ca403d8dee1bd456540278352006637a81a480270bcc0aa883f23de05343c381b104ea004a00ad07b28723492008c7650185002e008800b0372201400c862b002a1fdc43881c31a3602cc11389c1198a1e3c5fd833504e2295a00ac01900161674402862b037200440118015011208a402487f300ee009c40493c31a263e4c181830513821e7c3d089d309fe016448d882702f23bda00ac00b0032201440081b900460044179801513421fc417f80270eca035a013c59d0c5606e43f98077102e4f0a00ac59d0c5606e436587c10452212c1df8fdd20862704113825f0e32005200cc00b0372004436580230d5a00643fb88711a36271c4e688e510ca04cc3f880830165006600581b9100a008c00887c1084a00640448229009201b403b8769135a20242cd8d2b138e27044e5894712c62fec4b58d931a8e358c15b8efd00cd00660dc88051002008c356803d00ee20244e389cb128e25ac00a89a100e61fc43b482ff09a100560dc88e90b99002e00581a7004e0062005c02700221f0400a862b009606dc3fd800b136226bc4dc80ff01c6036c48f8bfb12d63bdc6bf8f57024e04441ae404b8d963504028401580221fec4d78bfb002a009c02580b1011205ec0e18cc5024206441178a75104a1e3c815404b80221fec4d88015004e2fa40258d41063e2c3a025c1c30242064451c89b1188e31c4404874702460a341318d4115c100560138011009602c4008802700961f0411280650ff626bc5fd81b71ade26e463e8b9f0b7235f408e8175045e06fc611882505fe3d4400a852280971fec4d880230d5a2fa402587fb13622fa4638805b00c628e4066828c80c71fec4d88c4713ca2e0c5498e13101a04fc63a405b8ff626c46238e6718e226bc5f18a3927fe016a025ccc51afa047400d8175027e18243068535031605244d88c47101220341458a3918e2350403a8ae104c60a32013c027009628340d387c1007700ec3fd404b804e28340d3802300221fec4d889af188e3e545fd8b9f11f6399c57f804b009201b45aa8b35267e31a46b1837d05460a9415b8ae90c4e10340128a930212006c36d808b1725009609f8439004a1332025c1a70ff626c47ca8aff188e399c4d78b9f17f6283401e89a116aa01cc5748c69166a4cfc1528062804f009c025808f801603840da404b804e0724212802300221fec4d889af17f623ec025808902f6012403681c7032a07e411180a9092e017c15b8d630882081417f8da901ea1694260404b8ff626bc47d8b9f17f626c40e4803d038e012c047817b054a0bfc0398195044602a42d2835b016f36a453f40739afa0474039404b809602c605881948097012c90d81be804f109400886cb0f82009c028c0010ff5009e011801100a2009c024806d084a1fec06f80b71472033607f80cc81bf0c7c59d40cd84c64d6c11840b78ff626c4623840d101a0ec490f83a7027e1884549810900361b6c045c4bb028101b666281a3081e124c050865500e501263d48eaf0eca108439e89bf05c61b245c38048804f01440364001937225ac63e89af17f618ac0138823056e03fc7ab8001046218e2028c01100461fec4dc896b135e2fec1798425023e00f40288389134228e483b831f0e8e35f41ab862700e62cec131813480e73314207801b027e18343048a6b0a6a062a028c7fb13620cbc1cb921b00a100f617987a90eca0bec01e842101161b2426d86da80a326c47ca8adf04c62c1201ec7a904f500460118011011202dc01e824f0fed00f640281b9105a1d64212803d0fe601dc4f186a1101232a44e389c91382251c4bd898b17f63e44a6c85bf2ab638f41578637040a07dc17f8f38807b20140dc822910021ab402889d513a627644a38c47226a25ac404880d07620f3401e405184521d94212880503721d6435685bf03321fc417f8e6305be014404f87690806037c6ba40518b3a18ac41182b70f1e1cf427980510bea01cc2af409f810a027c1ea91ef075614443d68152813f033404f41998b7e109419581990b3a18ac0f68827056e259460d8204819b0a4c175811c816f00440fd8011019a02240e780b7048d033600880cd03f72d4c37b8ad0819b004406681cf835205be37b817c819b004404487fb004641dc06689b1188e20341d8828b1832314c4dc896b065e1ab43e08e67007a05bc5b38ad5141e2aec07085851a6905be4d88c19188e20346e78e67051626bc5fd89b912d63d5c07f84250d5a05bc1438221052905be4d88c47101a0ec460c943d137e0c742db812d81c203be37b8aa8819b022456386f72a59004600881b9037620140dc87590046109401f8389019a1fcc03b89e30d42202465493c3138e27244e0898b17f61cb439585bf1c7a0abc27986270c6e081424d860d0c0a0bfc498813903f63ce403f85210a010336179880503721d6440086ad0eca005c3f882ff01ae03343b489ad08060c2441180df87d61e3c05740d78f820b3c315882306ae1e3c04b8966819b1d9404f83b123de090430581d301dd027e0428293274a194c08e8a85081e1eb439a40178eca) (ReplayFast.packedGroup 6 0x1de0dc8229077e0c04400801500ee1fcc40789c71382251c79c88ad182220bc0bb406b872a06e47ca88ef010a1d7c34186812a461f9c17887f6807b002c01b864d009a08a40dc80130ebe01ac32681b904523e5447783bf0602008c070952306461fdc470883f002a00f40d78c110d261fc4712858f0802046c23a92810c0d02162f3803914921fc2041c1b904520efc18080210ed225243af406baa461fdc41f81af132500de02681b904523e544e98913077e0c0401180130016198403580370c261e1c6c787f7045a0b7c1f885731f7a3beca918073a45222fc89e403780262a4c02681b91f2a23bc00580730fe245e400d8cc5006d01ce6588c2480d72a4c0dc82291f2a23bc19a876924021fc49b3875e809b008c009800b009a0144034864d027e01ac3fd82a70c1a26c4309900108e630646238215101a1e1c36483b1010901ae09f864d0146008c0038591054e183c30983950f0e183403580550192160c28e406b85de079417d8dff0d9101a6549806b00d2184c1ca878700e6020c00d406980d62a4c0348051006f192c01b406b9526001c2c8806b072a1dec17282ef275e03c4196406b8b22022c02a858300d5022e6d191d70c9609f410681cc810b3c34094408385ca05ac3ef40699526006c028803700d21e1c4bb826880e7001c02885890c9600dc30983950f0e1dec0cf829702b100de01b860480d703c4035400780e610440034073907e2a4c03981b1010501ce41f8a9300e6020e3c387dd0fbe163c6404073907e184c1ea8275017101463248cc500a2068c035813f054e133430987a90eca0eaa035c32d092501466628649004235f400d813f054e1834309839508e61e1c96d404d8016004c0268051036a06dc0bd83b325a50136011804d00a205ec03581a5036a1c340be8ef1037e049410a406b907e16440788ce9003606bc32686930c260e543c38fc6809b008c00a80210c9201440bd81a5007a06fc02688e1173e37f4612870d01d207bc0be85dd0dba05541b884bd25022a4c0f281e310ea0e54303404d807a06fc01081a5107e3314324870d02fa0bcc6be801b035e06d440a83b108b232d40c684bd0999012e386817c807b33143248009148a32ac0d181af020a107405f4015907e137c75740138016008c00a8389007a06e43ac80130fee012c3b4859b0a0a1fc400287f30082278c3508b99138e27244e088f313162fec18194d917ae029c4128453049a0fac13c83a7075e04e40c440058eca021414d94051216001400d404b807a06e400988710fee1d6400a800b0cc2008c2dc806b0fe601044f186a11732344c4e4891313a6262c2b9882510461cac1fc8072802700f43ac80150016008c04589e3002620b41e1882d00961da42cd808b0fe61a842c8875f00aa2174477894f12f201343f880a909d6126404140a9891e122c8f79429287a04e49c98140810710342e386d701d243a2026c2ff0a6d012e02583c2807b00541c4803d0106013405480af039206dc0ca8223038e1fec7d086a1136e26bc88e91dd12fa2fec1818305084e2f5c30e80930dee31cc46081c0815f34fc4fe8b0f1632166c65787fb0d421e6c7d089b1136e26bc8ee8c4712fa2fec47d8303060a399c63482c7063604f4639404d807a013404f40a9962e1fec69e81a8809b020c01e80a9038e00640058023009a01f669d81b4809b177c0db89af13722fec63e8c5b037e1bdc01c81b500fa04340be80e902ba0e5410782e9009a2862054c03d0152350450340a98ff6002c00a803d010616e41c48661136226bc6238bfb01520cac9f48d1b101a043400f91031c7a27f41518181081502a64d88c471cce26ec43289af17f626dc4be8987065e31c4a3580a907922e6421385730652241c1c7828d1042154c2ab86a118d2283c27c8732815326bc5fd946b1362311c7338b9f136e25f44fe8ae116324aac17f82a5003e31a44d185fd05420c6a04fc1a91a822c5a041c00b0046005401e806b01061fec4d88c190429020e3fd89b11832311c68d8b0f1a8e2aba035c7650536021432486090c1a184c1ca85190756099ca07924305b100f600a800b00461ab40458013007a28540d48b6715aa027c59c859b195e1fec4d889af1832311c4c38bfb11f6125c7338c691ac60c6c035837d0ec2249441282af0106132c55d8b8917be121c3538732813f012c041c70d165100f6011800b002a022c009803d002a008c005808b002605bc011800b002a022c009808309960e2421286ad186230644c3812d0dee1fec4d78bfb195a03049d68acd29fa2b5c3228643104a057c2d986a1040a2f7c157873281171d9414d840f015e503c153860f02960e52041c0150016008c0258083007a004e0aa801323de184c3c380dc810719243b28085013e50a43078608802b005401f4075907e0bcc06c801080e7154c1c740659f2a274c4778301080250ac8558e65120d018e0dc8f9513a6244c1df83010fee0b7ca9183f1179215cc21a8c230f4a2e8a00ac05b002a002c3e0806300ca06dc0bd81d90ff60ecc10040659f32091a031c02300a206a4111817b00c6071c350921d12860852031c83f0b221d940088343035e193417883950d2500563e0801500a201941128206802b008c005804b004e008c005804b00c600543fd806d93623e5458186f7158d0056005883f0046)) (q (ReplayFast.packedGroup 6 0x9542a1858f0a7e1a5432d8193083900ee0d7883f1f3e264c0c794288067005400580070012001408080251f32012a00ac0230016001c001883f006a105400480550b22160c00a8049028a10744f48033243e2fe4a1440158016008c00380090006001400a803b0292040401e80550b3a1f0400981c9032a071c0be81b50c7603ec4a78f311cba03b424c81a10b3a07240bd8195038e05f40da81db060240c44a188ab0776246c354837f1e0100ee00280230016000c41f87c10f0e0d0c178807f091e1b2408081d30076004c15f403b832a06d41808862806b2a4c90091790db617ac00d84bb0ad647fc34686950fba05943c3401991ca0c92008c1eb043d000e00380050022000c00c8035070e01a401d80230016001c0028011000600d400c83870ca233d40348b9701421f043fd89b1135e26e45fd8b9f18fa4ae4023878f0dba07bc55280410e8e0b241d889c3036e06fc17f8d70808f2094007822e80832a944b786c901ce085c16440358032008c00380050022000c020803500771fc40dc87f7108a1d7a01ac0230016001c0028011000619445cb8057003201041c1831901421fec4d78bfb00761d943c387791cd2011c3c787d3006a092c362823a808f04c4a7b919d28b2059c02e403b80ae01041c18319014200ec3c787a9006a12f465a858c806b467409d9459006a058469c8196808310648da403b998a53dc6f4813b233a516401a816700f6146c07386c90e7a04a200cc0230016001c0028011000619445cb8025048e1fec00c89b1135e33d41c3832f17f6010401d874704d606dc0da8301264d010636e878f261a04141a5403b8ff626bc5cf8019070e07bc3ec803b1c0a0d8201dc10504320d24964803500f601e407381e70d91009601e822880331fec4d78bfb173e00643c7930d0af2209200cc6dd13ca07bc9878e0506720d82001c023198a2a4c00d8a4505fa29ec262833529ee35f44bb8621000600643c3809b075d00663f08a170cb5000e70280030e8e040401e907b00a1000e70280230fc2285c364810103a600f4001936d0d9900460118007198a0014005883f002202840d7865100321d7c0dc8e8501c208a4844840f0336251c67a8049138e00ec02083850102203a00cc00b000a001c01180110ca200940d780a1107e331400c840f033633d401d8385008e0ec46a5804b8096069201dc105083a16b200cc011004a1f0400981a50b3a05ec0da80e10e1a05f477881bf024a16c2009cf9900b5004641f8cc51526006c5228a7b0dba33a41758d7d286a163c1c28162800f001400c80070fee08dc0dc400780321d6400980050016008c00387690c7600443bb88e9052100463b4863b107e1d7c0708d47004e250c3b2801112360d8c0d78ef7023610443b2939110fa1b24247848b07d9001e00580190eb2004c0028023000e1ddc3af80e1004e00440cd8208804f06e4844894317a616743ac88010fe601044f186a11ae622ac39583cd079e0c0c33140198032009c002859d007607240d481b7032a18ec8e78fa104a62f641fc83fb09461b4c344844080771f0469f803793fa00ea00cc027013e0064013809f000a023c0058037004e0014031804c80d3041450040638bbe179c2ce8db10a0a2aaa026c59d1b622aba01bc027013e00dc00cc005009a006201bc00b0046009c002809f006e16746d880ee806f023c01b82250bbe16746d88aaf157a0f2468d879b0a0a271c4e08dfb11ca25ec5fd83f907f63c9471e84410c4e22f42ea849928ea31ca014ca05001d009e0148027000a01363e0859d0ff630cc4d8802d001d00a60058013000a008c01481a900d2008c00381950c7606a40b7883f02aa0d8c17991ef0f0e06c422e845906f20fac0ee4007804a001a014c00b0046004c002802900161044011819b035e20fc3fd89b1188e203440483b10e8e11640e582f128d238ec5ea81e709161b22014c7c10052285401d4029800e0044265883f00521fec4d889af188e2fec40487470722422c37b8acc805320fc0aa836305e646ac8f787470f0e1e3c06a8ca8800f00a402a80070bbe164441f84ef1aaa12cc12a801b05d6033a014c0070bbe20fc0aa82f3235609540d88563019d004e0098229007a0012009c0630052004c0db83b30099018e7cc80298026091a012c1af107e16440144013804a002c002802300c63e640d480191f3206a40d7883f0b2200a400980698eca0d8c0b7404d86020132031c7c102f6016e4fc803a805319442ef8694804b002c33080250eb208a40318023001600140dc83bf060200a43ac403d857e06e2014c0110fe601044f180290d4217c2012c05b0016008c002802502f60c0401e8051836e0ecc026d08f036900f62ce8301035200440e389a3136201f2012c00b1f32009201bc5910eca503c0e587e104de051c00d4025848e0f144d8806d188e3052009c59d00260c047cc81c9035206540da81f1038e18ec07086a123f229b44569175094a0ef41dd895d025e15da009cafb2872170a003c5df0b2220fc884868d036236143c382eb068500160058023002601340dc803700a2001c03487690fee1d7c3268d8b0fe200140124037809a06e401180130016198411483011f2a0efc48989d3006e05b40418777007a184c3c3806b0ed225247ba859b01b6038c03b87f7045a0fc47de80731df5) (ReplayFast.packedGroup 6 0x3ecc733907f002100be5f3833503de1e3c19e882301d21522013c0031362311c7ca800b0a9e10945748281004e1c1c57140278a9e05fc8cb40018016008c2a789b1065e00b44dc896b1f2a311c35680030d9610945ab8af1160e098c733800105fe2dbc01e880900662482008c49b1f960cda007c5df00221752005c003001601241e0800f006e012459c863b17b2012401b800f167218ec3c7800325e21fec04b89b0801f009c0078049006a2bb417f82df006e2ce40258003005e2f643228643007232bc6f5875d079a270a01ccc1d1a4d00be17f8b39157634ec4d78b9f177a0fac0174035801e00d4001802700960124206802f006e2ce40078bd90c8a32bc08589b1188e3ecc7338225142a198421283e5115206b4383802b129a2aea017c78f25e241e464c804704ce0e52016c02d005e320a01bc00f006a00dc0248aed05fe285400780270cc210941128abb285a03841e78d3b136226bc4dc8c4717f631f4026886b114e286c08c870700a500de025800f004e012455d914b1576285433084251a7603844d889af137230646238bfb18fa00dc733804d15aa229c50d8ff9022a2ca407485df007101367d98fcb1cce0cda025c00f0dde3e6458140498dde003a023c2a7050a006a007c00316d2232400180d3044a000c50e8b69004e198421287fb136230647ca8b07157e03840078047006e351c59e4047800628743fd89b1188e2afc01186ad15e20bfc01e86f50ff626c41979061135e2fec5cf867f01320bfc6238e6701c226e463e89b712fa010462e87a30aae36c43f485a10b3e1b5c0fe88b103bd01061f38441115221b40b88d28806f0de4206814304c2144c25c914908ed00a63228f02804f007c01b8003146a00a499580270ff626c44d78c4717f6399c0208fb320fe1bbc5768d271cc63f2c6f54041800600a499587fb1362311c73389b912d626bc5fd8a3900462da457880990b7e0bfc1318e6316de126c01e8337101214ac5478032807b0f3440582890d9900ce29091ef10121d1c29582ed0cca01fc313813903a100a601480331e0e000c0e2822b299a056c1d88d4a8053000c0f98003007a010451a87fb084a1bbc0144041807a44dc01e80230656109437784c71f320a0401d8b02807b008c1958003084a2d5c55f8d3b1f320a04583803b063e2cf201dc40d04c2521c32985130972001411f4037806600d611592048067000c0ce4029863e2ce2013c0030016000c12d8f990da9007e001800b83521bbc0d9400786da2b9a001c003000e0da435740078016000c003825b002f486c00acae71411002e00180bd000f000c12d8351000e002c3af836b06ce20b43fb82f3107e008c03a815507be20fc3c38163036232ac70f845c8017001c001836f1576000c1b78f0706d220fc179825b06a2008c03a8155021e002c12889d30dea440c55883eb02c60d8a005c40d12a1001e003800304b6002c0dc8759100a1da43af836b06ce20b43fb802301c2361c4a2894304522fec00b955b0fe5002e003800306d20dbc0118ab3156e2aec00a863100060dbc4f681b50016043caad89d513a6258c6238e6718d2007c1a9859b17fe05442e0400b899618c4001836f13da06d478386ad05e6109412d87c10eca166c0488309056e01c40058a20804b0e9c5c991ef027e12240a0400993623e5407e8afe800f000c00380250d5e000c12d8351107e1d7c1b5882d05e60364011807502aa002402b933b1c2a03846c2801b00fe009c2c48395263d0096001800706d2096c783836f1576008c00480158dea2ac2004c5910bbe0d8c00880870d8a139a003c00304b6001c011875f06d60d9c41687f70012005405280e1004d00560038023001206e43af8cf910950026001835104b61d7c1b5882d06ce1fdc17980250372005451081e103a6090c125820f00ae047400885dd020a040c00d85130009001e003800306d210943e0836f156e06d455d89ed0c56003c37a896713a619a415b8008800f000c1a8825b00463c1c1b482f3004a001c02b85ed267604742ea85d7020a4a92003c00304b60da4783835105e600940088007020a040c00285130189009610588f4800f001c08e85dc802b103415640138f361a8479c8cb304b21302008c4af096632aca43400b9f2a274c4b384f500134174033400786d2096c6ad8f06800b12bc73a4003800e00240018005001606e43fb8769112a42ea005c0070012000c0028011032a08bc8e74007884a002c1c480090006001c36580050f82004c3af87691b2e1fc2009c59d002a1fec51c863b136226bc48f8bfb11f626cc08b8d6321e60adc8468e5d08ce081405b849a80231f04022400b8012000c00386cb000a1f040128e050b3a1fec00a89b1135e18ec08b8c47173e164c40480108013000c00380050012002c00a801313ca2e0c7098186802b16743b48db11565004e00981b90fee21c43b48d1b19f60d944e340138d961f0474689b1135e2fec47d8013032a422c7248e5c80272fec1978c47006e0f240148b991cce0ca431d811705ae283a005c009000600143e080130066002a009c0150026053a019c0030012001c0028b83093204040198f99057d00ce0ec809d032900560ec90f30329002e4ea89d318e2311c9b78e8d037100260018023000e0014005883f001200d40d78415002a17ac019803b14d6))) (q (q (ReplayFast.packedGroup 6 0x8143c182af0f9a08d4a6c83cf079a26244a38282807b000400187d1005600e4114875910c20024115801180220e5401e91ef00fe00fe09c91f1008d00f63b781aa80731da43ac880103720c047ca83bf13a600a47fb8c3f0bc6271c47288f306461a8c35280db00b100ae00080030fa21d64015822a806b208c11389d30762247c90f811b1ded00c601880350896188a01ac03107a639aa015c0270002000c3e8875910c200240dc875f00722a1c3f989f50d42038411285b90f2a198440081b9084a00cc01587f105fe344c01a8a2d11de25e44cd89d3079a366c411838f0a9a155c16d8c7311ae07f42e4915880731d7c008803113ea00ae2ce80e1044a1e5433088010372109426580330fe20bfc16f802b0c7e190401a83e70882126c454886d009a06b402989c71382224c3a280eb022500d60ff84071ac100ce130840d1052122ca4340318c9227ea015c1b90b3a0b7c3ca88011046089c6e689d513a60f343ad88e5115a0d4c2d58a5f0061009e000803e80231dc4176400980461ab4000880500121da44d68019002235d200cc76900061f4448684cb0169004600081b900061f443af8d4718aa1f12004c00300020044421882d100a06e400480230fa2200401387f105fe07d416f802b0ebe03844fb83b1079a00cc54388091b9a271c31b8635128e00647c881d50ab500ce416802d066a138c7a084111c7500b638587768057000c00087d10f1e25b419a8777089a11c481e83d502724e9412b826d018d009e00180010022210c0e281b90ebe27dc1d8815a8023000440281b90012008c35680030fa2200421280110ed226b400587f105fe02ac20182df0612101c20483b9079634441e68528802300240118001100a06e400187d10a9e1fc417f8011285608a43af80e117160ec401387770bda11349c184bf081e0e9c1d4862102ad009e0dc8003100a1f4419a94a917ce08440138a870f764f749e180a305c626743e793630c19009e3af87f109ee060c32a81688023201400187d10f1e0cd46f489090db653dc3bb920b089a467432a899c801706e44d089e504521e3c2e94009800600044f5800100061f443ac879500461ab440280090ed226b4378890d1ae9002611280010eb2008c40281b9084a1d7c070800b045200243f8803b206a16740f689428013000400187d10eb21bc40dc88050006038417f8b8b079a0b7c3e887590f2a008c356880100121d6c7e58dcd1952271c31b8635080e251c4bd801900c234d47c882f9125a11a439c86d680130cdc1a98009124627544a384550b6e167c243400b86023422004ce631a4e16fc24d4001801602f40048003036600b40058009000606cc3658225243606fc17f8001032a1fec8ee80f7136226bc1978bfb173e125c6938093118208cc10e81bd04050006004800b0002000c0d98a2b002100260048033004e000c3fd89b1007226e463e89af17f6000433080351516311c7d992b9084a132c89a87091552013465788a70056286c861403980062afc9338db0806b000c02140278066002c01a921b0072002c000921b006a08943308425099628e43fd89b1135e26e46238bfb18fa3ecc0268fcb1cce229c0158a1b21862aac0138ab2806b002c0018a1d167a2afc3fd8f99136226bc5838c47065e2fec5cf88fb13422bc417f80f30cfe01bc1528e5f007a35640f780e51046190c1bd40338066096c783800b0a9e008a019c033006a002c0008a2b0e0e452c5584033801600040108033006a000c54580398ff626c46238fb3137231f44d78bfb065e28e40008661084a08943838ae31562025417f8e5f009a3f2c453802b1436046201bc9b1135e311c5fd8b9f009a2024693867f0f863ca424d4035800600cc578804500060bfc0058001084a00845968abf1c8a1fec07082df079a26c44d789b918322fec63e8173143a19841f288a91436046426b85b68067002c0118033006a452c2a78709155100d600580010046153c0018021151500ce00580230006000455f914b0a9e2b640108ff28003002c019825b000206fc00181b3034e00d40ca81f90ff626bc4dc8bfb22ae25ac83f8d27088224ac01b8dbb034900de0ca86cb0996094c7af911c806b000c0008033001606cc008802f847226bc5cf8bfb04b606fc17f802e8067000c00081a7036a34ec4d788fb17f6002c19581b3084a41fc019819503f2017c15b80d1011208141118d628067000c00081b30016008c2a7802d8e1205f2008c7070349002612d80bb0015000600580bd0002000c3fd89b918fa26bc5cf8bfb1362311c21292b9001200cc3fd89b918fa4ae44d788fb173e2fec4d88c470006004477740098016000c00087fb13623e54016838d0016000c00080230ff626c47ca802d00aa0cac21282811516109400485e901523b142788a9721f614ec30291fb015900ce5ab8ae9166a349c33f8c3f009a126a008c011063e2b92016c32b1342279409a8aff0f1e39ea013cd2706b500060008f070ff6000400189af17f6009c54540119a4e19fc00840278016008c0008003038a0cd425b878f0dc2209441182cb07d6189c013838509c617844ce8185020d009e25b8d8305321772000c003001600041a8825b170a12444b040018ff6002c011854f136226bc623832f17f62e7c0168001004e0bfc693867f005e00443838b248023) (ReplayFast.packedGroup 5 0x646ba40058002000c3e88795001a00144fa400d900a18ac2ce875f1766208a002c001100a06e400187d10f2a002412d835110020034114884310960c047ca83bf138e27244b389d31bf61d7c4a3898b17ca3fdc2df83eb0b2a3e4422081431262001400985190fe50036004825b0002001c01d882c8013000c00087d1100206e401586cb00461ab400d8027071200243b4863b05761fcc00e87f105fe003416f8028803b000400181b90fa20aec3f9863b0b4600d43c78797012e253c00e400980020094416802b0012000c3e88a2b005900a638b859d0d963734411875b0eba27544e9838107ca22b448f8097113e3bdc2fa8f4108da05b422488a0801b0bfc16f859d0f2e1e643c9878f012e23bc4e990ab07c6024c088804d138e2704456891b1dee17d4093846d001a2282012c0010056009c00d80030fa226843f882ff044a06e43af859d05be038484490491286252c3ad88ab10aa16ac192401b8002006c3bb80030fa200f401c401b800200f4416801b0ed200ac0118003005225b401883890fe61f440dc80410c8a190c01287f105fe07d416f803e804b103402a802504361884a0a40258152103488280251cd2196a020c001000600a43f987d11ca606e201ec00100361da4004802b0046000c014896d00620e243f981b9150e1f444d087f105fe166c16f803d0eee12747298645007e101c654403f8b360bfc40081b909360444026812b138e273479c88ad0d520bd4065403d83720bfc16f82250ed21ab43658661084a132c3af80e101e6394c3228643007a275444988f1026e010201ec26512fe1c4200dc0090056008c0008003005225b401887d100421ddc00d80398e1620b200dc6491342006c05190e305c637d40a0860c803713a425e84cd027e050400d81e3147d00c600180010372210c114942b24361fc2014c02300560024014804523de00c414d828e806301148f78771207a0e5401f4029800200c43b4802b0d96000c3e881b9108608a411283011f2a23bc4e980291fee30fc04983e71182227c90d87f103d237f407c808d0b7a4a2a018c023005600243308003000206e42dc8031108608a42a780650fe100ae00180010fa220040dc87590f2a00ac3b4859b007208a401e93d9057618ec4e987f31b9a089c48f87470eb61d741e785f5006a0c6c27987f1125e4dfc17f85470b52140a01ec00100061f443ac803d13e90116307876f0a220a6c21d403d8002000c3e8802b007200240dc803d150e1fcc02187590d421da42cd81b905fe4562021c0010fe6000c0dc8a8709961da42cd87d10eb21e543308801084a1d7c42e8fa1129e266c4e98545104a)) (q (ReplayFast.packedGroup 4 0x461fa80050d9630fc11e82a921ae1102007c9e504262e0c7098499153d00360068003001206cc0028707034a28ac017400d8012000c0d980050e121c1c0be8b850349002e00081b7000a000c0bd81d7149a2f22004cd4100020da40018b1b13fa002c5708009006e1fea004c00b00060004004836916360b7c4fe800d161e1fec4d889af18e2311c7d9804e801b00040058ae1000a000c58d8707161a1c2456489fd004205fc5578b131632098c69d400b80020da4002800316361c1c5868709159200244f28b83170a12645878aaf0b360f4484780e926da384c6a640098006000458d800506d21fb418082ff15ee2b84384870715922c344f2821317062e14709834f09322c3c07483d0800b0014003c1b9000206ea002c00106d2007c3fd8c71000a0ae43778b16800b0004001827680030014004825b0002005a002c0010eb2000c3e889f500021d7c0028009000e20b400687690eb2000c3e887950016096c195800f0452010c008863b0069003e3b48945037100360008009000e20b43ac80030fa21e5400589f50012096c0008005037200cc11483bf044e189c007400b8002000c43040058012096c0028001100a00343b4800b002900360008023000a002412d854f002900160008759100a000c3e888610f2a1b9c0028769135a) (ReplayFast.packedGroup 1 0xe002400181b30e1205f40008369001a06543fd89af11f62e7c5fd8223036e00140df801122390016002800f0015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314630 : (runProg 6 (evenMask 217) (s2314630,get4 s2314630 0) p2314630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h42 h44 h46 h52 h58 h59 h61 h63 h64 h76 h122 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314630 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u122 Z3094 122),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z919,Z3915,Z919,Z919⟩,(R u63 Z1547 63),Z2311⟩,⟨⟨(R u7 Z285 7),Z3386,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1069 6),Z3991,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u42 Z1704 42),Z2472⟩,⟨⟨Z513,Z3594,Z513,Z513⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4083,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,(R Z1874 u5 5),(R u52 Z2661 52)⟩,⟨⟨(R u7 Z706 7),Z3795,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1422 u76 76) u90 90),Z2034,Z2796⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3231 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z949,Z3933,Z949,Z949⟩,(R Z1585 u127 127),(R Z2378 u106 106)⟩,⟨⟨(R u71 Z311 71),Z3452,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z4009,Z1105,Z1105⟩,Z1757,(R u57 Z2499 57)⟩,⟨⟨Z590,Z3632,Z590,Z590⟩,⟨(R (R u26 Z1291 26) u58 58),Z4103,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,Z1905,Z2707⟩,⟨⟨Z751,Z3833,Z751,Z751⟩,(R Z1454 u61 61),(R u57 (R u42 Z2074 42) 57),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3311 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z994,Z3953,Z994,Z994⟩,Z1619,(R u63 Z2398 63)⟩,⟨⟨(R u1 Z376 1),Z3505,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1146 71),(R Z4029 u76 76),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1794,(R Z2566 u58 58)⟩,⟨⟨Z625,Z3696,Z625,Z625⟩,⟨(R Z1348 u59 59),Z4130,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1950 70),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3873,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1490,(R (R Z2191 u44 44) u59 59),Z2859⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3335,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1034,Z3971,Z1034,Z1034⟩,(R u1 Z1644 1),Z2435⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3563,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨Z1189,Z4064,Z1189,Z1189⟩,Z1830,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3756,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1383,Z4149,Z1383,Z1383⟩,(R u71 Z1993 71),Z2771⟩,⟨⟨Z872,Z3897,Z872,Z872⟩,(R Z1528 u90 90),Z2255,(R Z2908 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,Z3921,Z925,Z925⟩,(R u63 Z1553 63),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 Z293 7),Z3424,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1076 6),Z3997,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1720,Z2476⟩,⟨⟨(R Z522 u76 76),Z3606,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R u57 Z1231 57),Z4087,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1880,(R u52 Z2665 52)⟩,⟨⟨(R u71 Z721 71),Z3805,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,Z2045,Z2802⟩⟩,⟨⟨⟨Z35,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z35,Z35⟩,⟨Z954,Z3939,Z954,Z954⟩,Z1590,Z2383⟩,⟨⟨Z315,Z3472,Z315,Z315⟩,⟨(R u7 Z1118 7),(R Z4015 u76 76),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1769,(R u57 Z2506 57)⟩,⟨⟨(R Z602 u5 5),Z3644,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R u26 Z1295 26) u58 58),Z4107,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,(R u6 Z1918 6),Z2719⟩,⟨⟨Z760,Z3840,Z760,Z760⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2081 57),Z2833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3318,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1002 u116 116),Z3959,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1624,Z2409⟩,⟨⟨(R u1 Z385 1),Z3512,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1153 71),Z4035,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1798,(R (R Z2590 u113 113) u116 116)⟩,⟨⟨Z633,Z3713,Z633,Z633⟩,⟨(R (R Z1371 u89 89) u123 123),Z4135,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1962 7),Z2754⟩,⟨⟨Z814,Z3877,Z814,Z814⟩,(R u26 Z1494 26),(R (R Z2195 u44 44) u59 59),(R u52 Z2866 52)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3351,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1041,Z3975,Z1041,Z1041⟩,(R u1 Z1655 1),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z474,Z3569,Z474,Z474⟩,⟨Z1196,Z4069,Z1196,Z1196⟩,Z1847,(R u52 Z2649 52)⟩,⟨⟨(R u70 Z677 70),Z3760,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u26 Z1388 26),Z4154,(R u26 Z1388 26),(R u26 Z1388 26)⟩,(R u71 Z2000 71),Z2782⟩,⟨⟨(R Z895 u90 90),Z3901,(R Z895 u90 90),(R Z895 u90 90)⟩,(R Z1533 u90 90),(R (R Z2272 u76 76) u106 106),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u122 Z3195 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z931,Z3925,Z931,Z931⟩,Z1563,Z2358⟩,⟨⟨(R u7 Z297 7),Z3433,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1091 70),Z4001,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1741 u106 106),Z2484⟩,⟨⟨Z533,Z3614,Z533,Z533⟩,⟨(R u26 Z1270 26),Z4093,(R u26 Z1270 26),(R u26 Z1270 26)⟩,Z1886,(R u52 Z2671 52)⟩,⟨⟨(R u71 Z729 71),Z3811,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1436,Z2054,Z2807⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3303,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u52 Z966 52),(R Z3943 u76 76),(R u52 Z966 52),(R u52 Z966 52)⟩,Z1608,(R u63 Z2388 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3488,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),(R Z4020 u76 76),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1775,(R u52 Z2545 52)⟩,⟨⟨Z609,Z3663,Z609,Z609⟩,⟨Z1333,Z4111,Z1333,Z1333⟩,(R u70 Z1935 70),(R Z2725 u61 61)⟩,⟨⟨Z781,Z3859,Z781,Z781⟩,Z1481,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z2839⟩⟩,⟨⟨⟨Z163,Z3322,Z163,Z163⟩,⟨Z1009,Z3963,Z1009,Z1009⟩,Z1630,Z2415⟩,⟨⟨(R u65 Z405 65),Z3522,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1163,Z4040,Z1163,Z1163⟩,Z1803,(R u52 Z2601 52)⟩,⟨⟨(R u6 Z644 6),Z3719,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1375,Z4140,Z1375,Z1375⟩,(R u7 Z1971 7),Z2760⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3881,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1505,Z2205,Z2888⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3373,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),Z3981,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),Z2463⟩,⟨⟨Z481,Z3575,Z481,Z481⟩,⟨Z1204,Z4073,Z1204,Z1204⟩,(R Z1851 u116 116),(R u52 Z2653 52)⟩,⟨⟨(R u7 Z691 7),Z3773,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1392,Z4159,Z1392,Z1392⟩,Z2005,Z2786⟩,⟨⟨Z900,Z3905,Z900,Z900⟩,(R u63 Z1538 63),Z2287,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 Z3201 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z939,Z3929,Z939,Z939⟩,Z1572,Z2369⟩,⟨⟨(R u71 Z303 71),Z3441,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1099 70),Z4005,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,(R u57 Z2490 57)⟩,⟨⟨(R Z553 u44 44),Z3619,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u26 Z1277 26),Z4097,(R u26 Z1277 26),(R u26 Z1277 26)⟩,Z1895,Z2701⟩,⟨⟨Z739,Z3825,Z739,Z739⟩,(R Z1450 u61 61),Z2062,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3307,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z982,Z3949,Z982,Z982⟩,(R Z1613 u64 64),Z2393⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3498,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1132,(R Z4025 u76 76),Z1132,Z1132⟩,Z1783,(R u52 Z2553 52)⟩,⟨⟨Z616,Z3670,Z616,Z616⟩,⟨(R Z1344 u59 59),Z4126,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1944 70),Z2736⟩,⟨⟨(R u1 Z795 1),Z3863,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1485,Z2170,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3327,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1022,Z3967,Z1022,Z1022⟩,Z1637,(R Z2431 u127 127)⟩,⟨⟨(R u42 Z425 42),Z3546,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1181,Z4044,Z1181,Z1181⟩,(R u52 Z1818 52),Z2639⟩,⟨⟨(R u70 Z661 70),Z3733,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u26 Z1379 26),Z4144,(R u26 Z1379 26),(R u26 Z1379 26)⟩,(R u7 Z1977 7),Z2765⟩,⟨⟨(R u26 Z856 26),Z3885,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1516,(R (R Z2220 u105 105) u123 123),Z2900⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3380,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1057,Z3987,Z1057,Z1057⟩,Z1693,Z2468⟩,⟨⟨Z495,Z3581,Z495,Z495⟩,⟨Z1213,Z4078,Z1213,Z1213⟩,Z1860,(R u52 Z2657 52)⟩,⟨⟨(R u7 Z700 7),Z3786,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1406,Z4165,Z1406,Z1406⟩,Z2022,Z2791⟩,⟨⟨Z907,Z3911,Z907,Z907⟩,(R u63 Z1543 63),(R (R Z2301 u46 46) u61 61),Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3097,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z921,Z3916,Z921,Z921⟩,(R u63 Z1549 63),Z2317⟩,⟨⟨(R u7 Z286 7),Z3388,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1071 6),Z3992,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u42 Z1707 42),Z2473⟩,⟨⟨Z516,Z3595,Z516,Z516⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4084,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R Z1875 u5 5),(R u52 Z2662 52)⟩,⟨⟨(R u71 Z714 71),Z3800,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1424 u76 76) u90 90),Z2038,Z2797⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,Z3934,Z950,Z950⟩,(R Z1586 u127 127),(R Z2380 u106 106)⟩,⟨⟨(R u71 Z312 71),Z3454,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4010,Z1110,Z1110⟩,Z1760,(R u57 Z2502 57)⟩,⟨⟨Z596,Z3635,Z596,Z596⟩,⟨(R (R u26 Z1292 26) u58 58),Z4104,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,(R u6 Z1909 6),Z2710⟩,⟨⟨Z752,Z3835,Z752,Z752⟩,Z1462,(R u57 Z2076 57),(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3313 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z999 u116 116),Z3954,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1620,(R u63 Z2399 63)⟩,⟨⟨(R u1 Z379 1),Z3508,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1148 71),(R Z4030 u76 76),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1795,(R u122 Z2585 122)⟩,⟨⟨(R Z627 u69 69),Z3707,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1353,Z4132,Z1353,Z1353⟩,(R u70 Z1951 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z808 1),Z3874,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1491,(R Z2192 u44 44),(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3337,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1035,Z3972,Z1035,Z1035⟩,(R u1 Z1647 1),Z2444⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3564,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨Z1191,Z4065,Z1191,Z1191⟩,Z1832,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3757,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1385,Z4150,Z1385,Z1385⟩,(R u71 Z1994 71),Z2776⟩,⟨⟨Z875,Z3898,Z875,Z875⟩,(R Z1529 u90 90),Z2257,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z926,Z3922,Z926,Z926⟩,Z1555,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 Z294 7),Z3425,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1077 6),Z3998,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1722,Z2479⟩,⟨⟨(R Z525 u76 76),Z3608,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R u57 Z1232 57),Z4088,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1881,(R u52 Z2666 52)⟩,⟨⟨(R u71 Z723 71),Z3806,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1430,Z2048,Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u52 Z958 52),Z3940,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1593,(R u63 Z2385 63)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3477,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1120 7),(R Z4017 u76 76),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1771,Z2511⟩,⟨⟨(R Z604 u5 5),Z3645,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1322,Z4108,Z1322,Z1322⟩,(R u6 Z1921 6),(R Z2721 u61 61)⟩,⟨⟨Z761,Z3841,Z761,Z761⟩,(R Z1478 u125 125),(R u57 Z2083 57),Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3319,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1003 u116 116),Z3960,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1625,Z2410⟩,⟨⟨Z391,Z3517,Z391,Z391⟩,⟨(R u71 Z1155 71),Z4036,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1799,Z2594⟩,⟨⟨(R u6 Z635 6),Z3715,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4136,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2755⟩,⟨⟨(R u65 Z821 65),Z3878,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,(R Z2196 u59 59),(R u52 Z2878 52)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3352,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,Z3976,Z1043,Z1043⟩,(R u1 Z1656 1),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z477,Z3570,Z477,Z477⟩,⟨Z1198,Z4070,Z1198,Z1198⟩,(R Z1848 u116 116),(R u52 Z2650 52)⟩,⟨⟨(R u70 Z679 70),Z3762,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u26 Z1389 26),Z4155,(R u26 Z1389 26),(R u26 Z1389 26)⟩,(R u71 Z2002 71),Z2783⟩,⟨⟨(R Z896 u90 90),Z3902,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1534,(R (R Z2273 u76 76) u106 106),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 Z3196 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z3926,Z933,Z933⟩,Z1565,Z2359⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3434,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1093 70),Z4002,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1743 u106 106),Z2485⟩,⟨⟨Z548,Z3615,Z548,Z548⟩,⟨(R u26 Z1272 26),Z4094,(R u26 Z1272 26),(R u26 Z1272 26)⟩,Z1889,(R u52 Z2672 52)⟩,⟨⟨(R u71 Z730 71),Z3817,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1440,Z2059,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3304,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z972,(R Z3944 u76 76),Z972,Z972⟩,(R Z1609 u64 64),Z2389⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3489,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),(R Z4022 u76 76),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1777,Z2547⟩,⟨⟨Z610,Z3665,Z610,Z610⟩,⟨Z1334,Z4123,Z1334,Z1334⟩,(R u70 Z1938 70),(R Z2726 u61 61)⟩,⟨⟨(R Z786 u76 76),Z3860,(R Z786 u76 76),(R Z786 u76 76)⟩,(R u26 Z1482 26),(R (R (R u42 Z2141 42) u44 44) u58 58),Z2844⟩⟩,⟨⟨⟨Z164,Z3323,Z164,Z164⟩,⟨Z1013,Z3964,Z1013,Z1013⟩,Z1634,Z2419⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3524,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1172,Z4041,Z1172,Z1172⟩,(R u52 Z1805 52),Z2606⟩,⟨⟨(R u6 Z647 6),Z3721,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u26 Z1376 26),Z4141,(R u26 Z1376 26),(R u26 Z1376 26)⟩,(R u7 Z1973 7),Z2761⟩,⟨⟨Z845,Z3882,Z845,Z845⟩,Z1509,Z2214,Z2889⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3375,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1053 u69 69),Z3982,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),Z2464⟩,⟨⟨Z484,Z3577,Z484,Z484⟩,⟨Z1207,Z4074,Z1207,Z1207⟩,Z1852,(R u52 Z2654 52)⟩,⟨⟨(R u7 Z694 7),Z3775,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1394,Z4160,Z1394,Z1394⟩,Z2011,Z2787⟩,⟨⟨Z902,Z3906,Z902,Z902⟩,Z1539,Z2289,(R u122 (R u121 Z2974 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 Z3202 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z3930,Z942,Z942⟩,(R Z1582 u127 127),Z2371⟩,⟨⟨(R u71 Z308 71),Z3443,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z4006,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1748,(R u57 Z2493 57)⟩,⟨⟨Z580,Z3620,Z580,Z580⟩,⟨(R u26 Z1281 26),Z4098,(R u26 Z1281 26),(R u26 Z1281 26)⟩,(R Z1900 u69 69),Z2703⟩,⟨⟨Z745,Z3827,Z745,Z745⟩,(R Z1451 u61 61),(R u57 (R u42 Z2067 42) 57),(R u63 Z2817 63)⟩⟩,⟨⟨⟨Z88,Z3308,Z88,Z88⟩,⟨Z983,Z3950,Z983,Z983⟩,Z1615,(R u63 Z2394 63)⟩,⟨⟨Z368,Z3500,Z368,Z368⟩,⟨(R u71 Z1139 71),(R Z4026 u76 76),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,(R u52 Z2554 52)⟩,⟨⟨Z618,Z3672,Z618,Z618⟩,⟨(R Z1345 u59 59),Z4127,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1946 70),Z2742⟩,⟨⟨(R u1 Z798 1),Z3864,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u26 Z1486 26),Z2181,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3328,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1025 u5 5),Z3968,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1638,(R Z2432 u127 127)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3547,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨Z1184,Z4045,Z1184,Z1184⟩,Z1826,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3735,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1380,Z4145,Z1380,Z1380⟩,(R u7 Z1978 7),Z2767⟩,⟨⟨(R u26 Z860 26),Z3886,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1517,(R Z2221 u123 123),Z2901⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3382,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1060 6),Z3988,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u42 Z1695 42),Z2469⟩,⟨⟨Z496,Z3589,Z496,Z496⟩,⟨Z1214,Z4080,Z1214,Z1214⟩,Z1864,(R u52 Z2658 52)⟩,⟨⟨(R u7 Z701 7),Z3787,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1408,Z2025,Z2792⟩,⟨⟨Z909,Z3912,Z909,Z909⟩,(R u63 Z1544 63),(R Z2302 u61 61),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3103 u116 116) u123 123),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,Z3919,Z922,Z922⟩,(R u63 Z1550 63),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 Z287 7),Z3390,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1073 6),Z3995,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u42 Z1710 42),Z2474⟩,⟨⟨Z519,Z3596,Z519,Z519⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4085,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R Z1876 u5 5),(R u52 Z2663 52)⟩,⟨⟨(R u71 Z717 71),Z3801,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1425 u76 76) u90 90),Z2042,Z2800⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z3935,Z951,Z951⟩,Z1587,(R Z2381 u106 106)⟩,⟨⟨(R u71 Z313 71),Z3469,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),Z4011,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1763,(R u57 Z2503 57)⟩,⟨⟨Z599,Z3641,Z599,Z599⟩,⟨(R (R u26 Z1293 26) u58 58),Z4105,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,(R u6 Z1912 6),Z2712⟩,⟨⟨Z755,Z3837,Z755,Z755⟩,Z1468,(R u57 Z2078 57),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3314 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1000 u116 116),Z3955,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1621,(R u63 Z2401 63)⟩,⟨⟨(R u1 Z382 1),Z3509,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1150 71),Z4033,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1796,Z2586⟩,⟨⟨(R Z628 u69 69),Z3708,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1365,Z4133,Z1365,Z1365⟩,Z1952,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z809 1),Z3875,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u26 Z1492 26),(R (R Z2193 u44 44) u59 59),Z2862⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3339,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1037,Z3973,Z1037,Z1037⟩,(R u1 Z1650 1),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3566,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨Z1193,Z4067,Z1193,Z1193⟩,Z1834,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3758,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u26 Z1386 26),Z4151,(R u26 Z1386 26),(R u26 Z1386 26)⟩,(R u71 Z1997 71),Z2780⟩,⟨⟨Z884,Z3899,Z884,Z884⟩,(R Z1530 u90 90),Z2266,(R Z2910 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z928,Z3923,Z928,Z928⟩,Z1561,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 Z295 7),Z3427,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1086 70),Z3999,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1725,Z2482⟩,⟨⟨Z528,Z3610,Z528,Z528⟩,⟨(R u57 Z1234 57),Z4090,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1883,(R u52 Z2667 52)⟩,⟨⟨(R u71 Z726 71),Z3808,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,Z2049,Z2805⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3301,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u52 Z960 52),Z3941,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1595,Z2386⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3483,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),(R Z4018 u76 76),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1773,Z2541⟩,⟨⟨(R Z606 u5 5),Z3651,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1328,Z4109,Z1328,Z1328⟩,(R u6 Z1924 6),(R Z2722 u61 61)⟩,⟨⟨Z763,Z3854,Z763,Z763⟩,(R (R Z1479 u89 89) u125 125),(R u42 Z2126 42),Z2836⟩⟩,⟨⟨⟨Z141,Z3320,Z141,Z141⟩,⟨Z1004,Z3961,Z1004,Z1004⟩,Z1627,Z2412⟩,⟨⟨(R u65 Z396 65),Z3519,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1156 71),Z4038,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1800,(R u52 Z2598 52)⟩,⟨⟨(R u6 Z638 6),Z3716,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1373 u123 123),Z4137,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1967 7),Z2758⟩,⟨⟨(R u65 Z824 65),Z3879,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u26 Z1499 26),Z2201,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3353,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1045,(R Z3979 u76 76),Z1045,Z1045⟩,(R u1 Z1659 1),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z478,Z3572,Z478,Z478⟩,⟨Z1200,Z4071,Z1200,Z1200⟩,(R Z1849 u116 116),(R u52 Z2651 52)⟩,⟨⟨Z686,Z3763,Z686,Z686⟩,⟨(R u26 Z1390 26),Z4156,(R u26 Z1390 26),(R u26 Z1390 26)⟩,(R u71 Z2003 71),Z2784⟩,⟨⟨(R Z897 u90 90),(R Z3903 u76 76),(R Z897 u90 90),(R Z897 u90 90)⟩,Z1535,(R (R Z2275 u76 76) u106 106),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u122 Z3197 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z3927,Z935,Z935⟩,Z1566,Z2363⟩,⟨⟨(R u71 Z301 71),Z3437,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),Z4003,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1744 u106 106),Z2486⟩,⟨⟨(R Z550 u44 44),Z3616,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u26 Z1274 26),Z4095,(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z1890,(R u52 Z2673 52)⟩,⟨⟨(R u71 Z732 71),Z3823,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1442,Z2060,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3305,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z978,Z3945,Z978,Z978⟩,(R Z1610 u64 64),(R u63 Z2390 63)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3491,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),(R Z4023 u76 76),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1778,Z2548⟩,⟨⟨Z612,Z3666,Z612,Z612⟩,⟨Z1336,Z4124,Z1336,Z1336⟩,(R u70 Z1940 70),Z2729⟩,⟨⟨(R Z787 u76 76),Z3861,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1483,(R (R (R u42 Z2142 42) u46 46) u58 58),Z2845⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3324,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1017,Z3965,Z1017,Z1017⟩,Z1635,Z2421⟩,⟨⟨Z421,Z3536,Z421,Z421⟩,⟨Z1174,Z4042,Z1174,Z1174⟩,Z1812,Z2607⟩,⟨⟨(R u6 Z650 6),Z3722,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u26 Z1377 26),Z4142,(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R u7 Z1974 7),Z2762⟩,⟨⟨(R u26 Z847 26),Z3883,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1510,(R (R Z2217 u105 105) u123 123),Z2894⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3376,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1054 u69 69),Z3985,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1679 65),Z2465⟩,⟨⟨Z490,Z3578,Z490,Z490⟩,⟨Z1210,Z4075,Z1210,Z1210⟩,Z1853,(R u52 Z2655 52)⟩,⟨⟨(R u7 Z695 7),Z3776,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1395,Z4162,Z1395,Z1395⟩,Z2016,Z2788⟩,⟨⟨Z903,Z3909,Z903,Z903⟩,Z1540,(R (R Z2297 u46 46) u61 61),(R u122 (R u121 Z2977 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 Z3203 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z3931,Z945,Z945⟩,(R Z1583 u127 127),(R Z2376 u106 106)⟩,⟨⟨(R u71 Z309 71),Z3445,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1102 70),Z4007,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1751,(R u57 Z2496 57)⟩,⟨⟨Z583,Z3623,Z583,Z583⟩,⟨(R u26 Z1286 26),Z4099,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R Z1901 u69 69),Z2704⟩,⟨⟨Z746,Z3829,Z746,Z746⟩,(R Z1452 u61 61),(R u57 (R u42 Z2070 42) 57),Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3309,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z988,Z3951,Z988,Z988⟩,Z1616,Z2395⟩,⟨⟨(R u1 Z370 1),Z3501,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1142 71),(R Z4027 u76 76),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1786,(R u52 Z2557 52)⟩,⟨⟨Z619,Z3689,Z619,Z619⟩,⟨(R Z1346 u59 59),Z4128,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1947 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3866,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u26 Z1487 26),Z2183,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3331,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),Z3969,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1639,(R Z2433 u127 127)⟩,⟨⟨(R u26 Z433 26),Z3548,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨Z1186,Z4046,Z1186,Z1186⟩,Z1827,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3737,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1381,Z4147,Z1381,Z1381⟩,(R u71 Z1988 71),Z2768⟩,⟨⟨(R u26 Z863 26),Z3895,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1522,(R (R Z2222 u105 105) u123 123),(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3384,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1063 6),Z3989,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u42 Z1698 42),Z2470⟩,⟨⟨Z500,Z3591,Z500,Z500⟩,⟨Z1215,Z4081,Z1215,Z1215⟩,Z1866,(R u52 Z2659 52)⟩,⟨⟨(R u7 Z703 7),Z3789,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1410,Z2028,Z2793⟩,⟨⟨Z913,Z3913,Z913,Z913⟩,Z1545,Z2304,(R u122 Z3090 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3158,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,Z3920,Z924,Z924⟩,(R u63 Z1552 63),(R Z2324 u105 105)⟩,⟨⟨(R u7 Z292 7),Z3410,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1074 6),Z3996,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1716,Z2475⟩,⟨⟨(R Z521 u76 76),Z3598,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R u57 Z1229 57),Z4086,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1879,(R u52 Z2664 52)⟩,⟨⟨(R u71 Z720 71),Z3803,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1427 u76 76) u90 90),Z2043,Z2801⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z3936,Z952,Z952⟩,Z1588,Z2382⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3470,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1116 7),Z4012,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1768,(R u57 Z2505 57)⟩,⟨⟨(R Z601 u5 5),Z3642,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R u26 Z1294 26) u58 58),Z4106,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,(R u6 Z1915 6),Z2713⟩,⟨⟨Z758,Z3839,Z758,Z758⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2080 57),Z2829⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3317,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1001 u116 116),Z3956,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1622,Z2404⟩,⟨⟨(R u1 Z383 1),Z3510,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1152 71),Z4034,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1797,(R u122 Z2587 122)⟩,⟨⟨(R Z631 u69 69),Z3710,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4134,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1958,Z2753⟩,⟨⟨(R u1 Z811 1),Z3876,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u26 Z1493 26),(R (R Z2194 u44 44) u59 59),(R u52 Z2865 52)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3341,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1039,Z3974,Z1039,Z1039⟩,(R u1 Z1653 1),(R (R Z2457 u44 44) u46 46)⟩,⟨⟨(R (R (R Z473 u76 76) u90 90) u106 106),Z3568,(R (R (R Z473 u76 76) u90 90) u106 106),(R (R (R Z473 u76 76) u90 90) u106 106)⟩,⟨Z1194,Z4068,Z1194,Z1194⟩,(R Z1846 u116 116),(R u52 Z2648 52)⟩,⟨⟨(R u70 Z676 70),Z3759,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u26 Z1387 26),Z4153,(R u26 Z1387 26),(R u26 Z1387 26)⟩,(R u71 Z1999 71),Z2781⟩,⟨⟨(R Z892 u90 90),Z3900,(R Z892 u90 90),(R Z892 u90 90)⟩,(R Z1532 u90 90),(R (R Z2271 u76 76) u106 106),(R Z2911 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z929,Z3924,Z929,Z929⟩,Z1562,Z2357⟩,⟨⟨(R u7 Z296 7),Z3432,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1089 70),Z4000,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1731,Z2483⟩,⟨⟨Z530,Z3613,Z530,Z530⟩,⟨(R u57 Z1235 57),Z4092,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1884,(R u52 Z2668 52)⟩,⟨⟨(R u71 Z727 71),Z3809,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1434,Z2051,Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3302,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u52 Z964 52),Z3942,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1601,Z2387⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3486,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1124 7),(R Z4019 u76 76),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1774,(R u52 Z2544 52)⟩,⟨⟨Z607,Z3661,Z607,Z607⟩,⟨Z1330,Z4110,Z1330,Z1330⟩,(R Z1926 u46 46),(R Z2724 u61 61)⟩,⟨⟨Z775,Z3858,Z775,Z775⟩,(R (R Z1480 u89 89) u125 125),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z2838⟩⟩,⟨⟨⟨Z161,Z3321,Z161,Z161⟩,⟨Z1008,Z3962,Z1008,Z1008⟩,Z1628,Z2413⟩,⟨⟨(R u65 Z399 65),Z3521,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1158,Z4039,Z1158,Z1158⟩,(R u52 Z1802 52),(R u52 Z2600 52)⟩,⟨⟨(R u6 Z641 6),Z3718,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4138,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2759⟩,⟨⟨(R u65 Z830 65),Z3880,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u26 Z1500 26),Z2203,Z2887⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3372,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1048,(R Z3980 u76 76),Z1048,Z1048⟩,Z1661,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z480,Z3574,Z480,Z480⟩,⟨Z1202,Z4072,Z1202,Z1202⟩,(R Z1850 u116 116),(R u52 Z2652 52)⟩,⟨⟨(R u7 Z688 7),Z3767,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u26 Z1391 26),Z4158,(R u26 Z1391 26),(R u26 Z1391 26)⟩,(R u71 Z2004 71),Z2785⟩,⟨⟨Z898,(R Z3904 u76 76),Z898,Z898⟩,Z1537,Z2276,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3198,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z3928,Z937,Z937⟩,Z1571,Z2365⟩,⟨⟨(R u71 Z302 71),Z3439,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1097 70),Z4004,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1745 u106 106),Z2487⟩,⟨⟨(R Z551 u44 44),Z3617,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u26 Z1275 26),Z4096,(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z1892,Z2700⟩,⟨⟨Z735,Z3824,Z735,Z735⟩,Z1445,Z2061,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3306,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z3946,Z979,Z979⟩,(R Z1612 u64 64),(R u63 Z2392 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3495,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1130 7),(R Z4024 u76 76),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1780,Z2551⟩,⟨⟨Z613,Z3668,Z613,Z613⟩,⟨Z1339,Z4125,Z1339,Z1339⟩,(R u70 Z1941 70),Z2730⟩,⟨⟨Z792,Z3862,Z792,Z792⟩,Z1484,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3325,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1019,Z3966,Z1019,Z1019⟩,Z1636,(R Z2429 u127 127)⟩,⟨⟨(R u26 Z424 26),Z3545,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨Z1178,Z4043,Z1178,Z1178⟩,(R u52 Z1815 52),(R Z2620 u59 59)⟩,⟨⟨(R Z656 u46 46),Z3724,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R u26 Z1378 26),Z4143,(R u26 Z1378 26),(R u26 Z1378 26)⟩,(R u7 Z1976 7),Z2764⟩,⟨⟨(R u26 Z854 26),Z3884,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1511,(R (R Z2219 u105 105) u123 123),Z2895⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3378,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1056 u69 69),Z3986,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2467⟩,⟨⟨Z493,Z3579,Z493,Z493⟩,⟨Z1212,Z4077,Z1212,Z1212⟩,Z1857,(R u52 Z2656 52)⟩,⟨⟨(R u7 Z697 7),Z3778,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1400,Z4163,Z1400,Z1400⟩,Z2019,Z2790⟩,⟨⟨Z905,Z3910,Z905,Z905⟩,(R u63 Z1541 63),(R (R Z2299 u46 46) u61 61),(R u122 (R (R Z2998 u90 90) u106 106) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3208 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,Z3932,Z947,Z947⟩,(R Z1584 u127 127),(R Z2377 u106 106)⟩,⟨⟨(R u71 Z310 71),Z3446,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1103 70),Z4008,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1754,(R u57 Z2497 57)⟩,⟨⟨Z586,Z3629,Z586,Z586⟩,⟨(R u26 Z1290 26),Z4100,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R Z1902 u69 69),Z2706⟩,⟨⟨Z749,Z3830,Z749,Z749⟩,(R Z1453 u61 61),(R u57 (R u42 Z2072 42) 57),(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3310,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z991,Z3952,Z991,Z991⟩,Z1618,(R u63 Z2396 63)⟩,⟨⟨(R u1 Z373 1),Z3503,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1144 71),(R Z4028 u76 76),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1789,Z2560⟩,⟨⟨Z622,Z3690,Z622,Z622⟩,⟨(R Z1347 u59 59),Z4129,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1949 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3868,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1488 26),Z2185,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3333,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1032,Z3970,Z1032,Z1032⟩,Z1640,(R Z2434 u127 127)⟩,⟨⟨(R u42 Z434 42),Z3550,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1187,Z4063,Z1187,Z1187⟩,Z1829,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u70 Z668 70),Z3739,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1382,Z4148,Z1382,Z1382⟩,(R u71 Z1991 71),Z2770⟩,⟨⟨Z868,Z3896,Z868,Z868⟩,Z1523,Z2254,(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3385,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1065 6),Z3990,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u42 Z1701 42),Z2471⟩,⟨⟨Z512,Z3593,Z512,Z512⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4082,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,Z1869,(R u52 Z2660 52)⟩,⟨⟨(R u7 Z704 7),Z3793,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1419,Z2033,Z2794⟩,⟨⟨Z916,Z3914,Z916,Z916⟩,Z1546,Z2306,(R u122 Z3091 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314630 ok2314630)
