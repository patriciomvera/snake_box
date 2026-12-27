import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 141303956054201) (lf 548869) (lf 548869)) (node (lf 129205167038635) (lf 139269) (lf 129205167038635) (lf 129205167038635)) (lf 47834058006599) (lf 123710025195679)) (node (node (lf 83418980732527781374738436) (lf 17249067201) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387141674337476644) (lf 16912621692) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 7315529805) (lf 1603338648727093284)) (node (node (lf 6241361941) (lf 3309861) (lf 6241361941) (lf 6241361941)) (node (lf 105015911276715) (lf 128655746220096) (lf 105015911276715) (lf 105015911276715)) (lf 117112149942421) (lf 15638241449)) (node (node (lf 1859751) (lf 3490133) (lf 1859751) (lf 1859751)) (lf 140200686117051) (lf 122610245066955) (lf 16040911023))) (node (node (node (lf 110512261243017) (lf 876603) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234469) (lf 16912449541) (lf 11611234469) (lf 11611234469)) (lf 126458200129735) (lf 9371954918371161129118)) (node (node (lf 5838659603) (lf 3219847) (lf 5838659603) (lf 5838659603)) (node (lf 170428463513622) (lf 138548666662936) (lf 170428463513622) (lf 170428463513622)) (lf 5436465227) (lf 1892455)) (node (node (lf 4228128799) (lf 3391797) (lf 4228128799) (lf 4228128799)) (node (lf 35738221977645) (lf 123159530176596) (lf 35738221977645) (lf 35738221977645)) (lf 188022327394326) (lf 130307900137643)) (node (node (lf 99517413531813) (lf 3408225) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779568176) (lf 68725987057749) (lf 16040927441))) (node (node (node (lf 253969) (lf 139104060407996) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 16643981319) (lf 4228243495) (lf 4228243495)) (lf 110514274869385) (lf 141302345490653)) (node (node (lf 101715631349911) (lf 3244301) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737953542169) (lf 102266661453876) (lf 35737953542169) (lf 35737953542169)) (lf 16040714443) (lf 131407143526599)) (node (node (lf 8191210140627843104918) (lf 3375425) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021045) (lf 125358956118106) (lf 139100906021045) (lf 139100906021045)) (lf 136903762043093) (lf 13429788191944845393964)) (node (node (lf 1384489) (lf 3391851) (lf 1384489) (lf 1384489)) (lf 7121298999747529801888) (lf 139103053766813) (lf 1153052362330144944))) (node (node (node (lf 1187977) (lf 140204310257855) (lf 1187977) (lf 1187977)) (node (lf 35737416605737) (lf 14228267092) (lf 35737416605737) (lf 35737416605737)) (lf 8560262138234951729288) (lf 9445746397716005191840)) (node (node (lf 1269787) (lf 3375385) (lf 1269787) (lf 1269787)) (node (lf 136902151184553) (lf 117660227125306) (lf 136902151184553) (lf 136902151184553)) (lf 15101206733) (lf 66527500738633)) (node (node (lf 123708011454623) (lf 3342663) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564735) (lf 139653278580836) (lf 1564735) (lf 1564735)) (lf 136904298930329) (lf 139104127590573)) (node (node (lf 128105521160357) (lf 3506553) (lf 128105521160357) (lf 128105521160357)) (lf 55531042054213) (lf 53332690034767) (lf 17114783959)))) (node (node (node (node (lf 172037) (lf 1153058410315055288) (lf 172037) (lf 172037)) (node (lf 15772115115) (lf 12080021509) (lf 15772115115) (lf 15772115115)) (lf 56630151012419) (lf 140202833862863)) (node (node (lf 117110136348821) (lf 141304224751809) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447603) (lf 98966247473176) (lf 103916265447603) (lf 103916265447603)) (lf 14027432139) (lf 128108474425541)) (node (node (lf 10537361557) (lf 3408169) (lf 10537361557) (lf 10537361557)) (node (lf 855787295844221082) (lf 116561655005256) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510330671253) (lf 16712016073)) (node (node (lf 1351717) (lf 3424599) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 999920078253867210) (lf 131407411994831))) (node (node (node (lf 237585) (lf 8389501021) (lf 237585) (lf 237585)) (node (lf 12685025453) (lf 11274616839) (lf 12685025453) (lf 12685025453)) (lf 40136939708425) (lf 53332690051153)) (node (node (lf 10604445847) (lf 3350935) (lf 10604445847) (lf 10604445847)) (node (lf 1515577) (lf 105564391079976) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 1612349146718330950)) (node (node (lf 6375596055) (lf 3522869) (lf 6375596055) (lf 6375596055)) (node (lf 68723839311901) (lf 136353669906516) (lf 68723839311901) (lf 68723839311901)) (lf 122610110881991) (lf 1071986469458690250)) (node (node (lf 1026919682631073957) (lf 3375461) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115691421881) (lf 68725718556749) (lf 16040730801))) (node (node (node (lf 1302673) (lf 8523735103) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 10201735192) (lf 11879702695) (lf 11879702695)) (lf 128107668906183) (lf 141302345490641)) (node (node (lf 101715094446217) (lf 3162383) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279119897) (lf 117659824472116) (lf 66524279119897) (lf 66524279119897)) (lf 8781650092566125297862) (lf 9076870068535266394278)) (node (node (lf 53330676293663) (lf 3506497) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138589) (lf 138553095848026) (lf 106115557138589) (lf 106115557138589)) (lf 123709622509721) (lf 15906726061)) (node (node (lf 26940786663433) (lf 3162479) (lf 26940786663433) (lf 26940786663433)) (lf 9445602264933327044768) (lf 139103322218701) (lf 1153051262549885104))) (node (node (node (lf 1543675923) (lf 1153061708849987774) (lf 1543675923) (lf 1543675923)) (node (lf 11879702697) (lf 14630920282) (lf 11879702697) (lf 11879702697)) (lf 12175256455500821782594) (lf 15504023779)) (node (node (lf 120407194837147) (lf 3490073) (lf 120407194837147) (lf 120407194837147)) (node (lf 1116998273120764072) (lf 126456320278586) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 14698586323) (lf 15638257893)) (node (node (lf 123708011454617) (lf 3490121) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823350956091) (lf 139653412798566) (lf 69823350956091) (lf 69823350956091)) (lf 9150593986187843240088) (lf 61030076833871)) (node (node (lf 6789194545579406164104) (lf 3309947) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 117111747322053) (lf 69825498701911) (lf 25233924200)))) (node (node (node (node (lf 188423) (lf 1040509) (lf 188423) (lf 188423)) (node (lf 4094009387) (lf 14227767301) (lf 4094009387) (lf 4094009387)) (lf 98531217785703672605851654) (lf 122610245099679)) (node (node (lf 116560313417877) (lf 17249018081) (lf 116560313417877) (lf 116560313417877)) (node (lf 103915996881045) (lf 116558433779736) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 130307766132901)) (node (node (lf 12684894365) (lf 3162411) (lf 12684894365) (lf 12684894365)) (node (lf 1548349) (lf 125357748158536) (lf 1548349) (lf 1548349)) (lf 972894631594852500) (lf 9150634525732254580904)) (node (node (lf 55528894341157) (lf 3391835) (lf 55528894341157) (lf 55528894341157)) (lf 1144019871287591070) (lf 999919527894007962) (lf 140203773452495))) (node (node (node (lf 9887797121271134814212) (lf 1711436585126035516) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906349229) (lf 13422362631) (lf 15906349229) (lf 15906349229)) (lf 12101424440460528091144) (lf 1585320401457348688)) (node (node (lf 18143619768341) (lf 3514795) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120639541) (lf 119858042454056) (lf 8120639541) (lf 8120639541)) (lf 7449731143) (lf 13208364209916567142438)) (node (node (lf 12819112095) (lf 3473719) (lf 12819112095) (lf 12819112095)) (node (lf 95509714830349899919622172) (lf 123159664394326) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 9076798002144061571270) (lf 1071985919098699946)) (node (node (lf 6912548903) (lf 3506533) (lf 6912548903) (lf 6912548903)) (lf 141300197744825) (lf 123709890978005) (lf 17248919761))) (node (node (node (lf 1695903) (lf 141304358953199) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 12080783412) (lf 12819226795) (lf 12819226795)) (lf 114912455598217) (lf 141302345474257)) (node (node (lf 119307817394313) (lf 3293455) (lf 119307817394313) (lf 119307817394313)) (node (lf 66524279021593) (lf 126455917625396) (lf 66524279021593) (lf 66524279021593)) (lf 12396576851988690042896) (lf 9076870067985174806694)) (node (node (lf 53330676293657) (lf 3457347) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905971885) (lf 128657893703776) (lf 139100905971885) (lf 139100905971885)) (lf 123709622493385) (lf 139104127639757)) (node (node (lf 89464347790445215167578120) (lf 3342703) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5033746499) (lf 9298167940976811344076) (lf 1859795))) (node (node (node (lf 46730922074131) (lf 141304359002361) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953460909) (lf 15302008932) (lf 12953460909) (lf 12953460909)) (lf 129207314784459) (lf 1892579)) (node (node (lf 119857371906203) (lf 3277083) (lf 119857371906203) (lf 119857371906203)) (node (lf 1531963) (lf 139650460008506) (lf 1531963) (lf 1531963)) (lf 51132995510293) (lf 16712016103)) (node (node (lf 8265006124671624741008) (lf 3342667) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 69823350956079) (lf 138555109113976) (lf 69823350956079) (lf 69823350956079)) (lf 1794139) (lf 13503516619794991923246)) (node (node (lf 8560118009301034123400) (lf 3441021) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 116561924391109) (lf 69825364451415) (lf 206716307046456)))) (node (node (node (node (lf 40134926082057) (lf 1040491) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094009381) (lf 15301640197) (lf 4094009381) (lf 4094009381)) (lf 127008023060679) (lf 140202699579551)) (node (node (lf 2080579607) (lf 9482770506747171569856) (lf 2080579607) (lf 2080579607)) (node (lf 846776247694688404) (lf 125354526933016) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906480325) (lf 1062977070778040484)) (node (node (lf 14832607389) (lf 3244337) (lf 14832607389) (lf 14832607389)) (node (lf 68723839311931) (lf 138551887888456) (lf 68723839311931) (lf 68723839311931)) (lf 52232641372183) (lf 131407546245347)) (node (node (lf 15369314469) (lf 3277151) (lf 15369314469) (lf 15369314469)) (lf 35738356260897) (lf 68725987057755) (lf 17248936173))) (node (node (node (lf 1417373) (lf 139104127525053) (lf 1417373) (lf 1417373)) (node (lf 3288719399) (lf 15033171975) (lf 3288719399) (lf 3288719399)) (lf 12101532530700077006856) (lf 1585320401457250336)) (node (node (lf 10330428900450345598984) (lf 3211529) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825541145) (lf 128654135607336) (lf 3825541145) (lf 3825541145)) (lf 14966989007) (lf 135805726957799)) (node (node (lf 14966579355) (lf 3178813) (lf 14966579355) (lf 14966579355)) (node (lf 106115557187741) (lf 136353804124246) (lf 106115557187741) (lf 106115557187741)) (lf 9076798002144061472918) (lf 59930565189677)) (node (node (lf 15503532199) (lf 3424615) (lf 15503532199) (lf 15503532199)) (lf 106115557171361) (lf 121510733455565) (lf 17248886961))) (node (node (node (lf 139273) (lf 141304358887615) (lf 139273) (lf 139273)) (node (lf 16040583343) (lf 12886089792) (lf 16040583343) (lf 16040583343)) (lf 119311039013001) (lf 123709622460577)) (node (node (lf 7969822190145161576596) (lf 3227925) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973658265) (lf 139650057355316) (lf 101716973658265) (lf 101716973658265)) (lf 14027448521) (lf 57731273498665)) (node (node (lf 106113677910173) (lf 3227973) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401697948) (lf 126459138850916) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 119311307448473) (lf 15906676909)) (node (node (lf 101716705222823) (lf 3408249) (lf 101716705222823) (lf 101716705222823)) (lf 46734412128323) (lf 9298154428528259072156) (lf 17114800375))) (node (node (node (lf 46731190542357) (lf 17249067257) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482931) (lf 15704662122) (lf 1482931) (lf 1482931)) (lf 1679437) (lf 57731139018789)) (node (node (lf 2214830101) (lf 3244321) (lf 2214830101) (lf 2214830101)) (node (lf 105016045559963) (lf 119859653066816) (lf 105016045559963) (lf 105016045559963)) (lf 1531274456545656852) (lf 136904835915945)) (node (node (lf 1466533) (lf 3375445) (lf 1466533) (lf 1466533)) (lf 8523341871) (lf 122610379350171) (lf 16040943823)) (node (node (lf 102816082665643) (lf 3359103) (lf 102816082665643) (lf 102816082665643)) (lf 1026937276964864197) (lf 105785658223678075989245982) (lf 136905775456473))))) (node (node (node (node (node (lf 548883) (lf 136904835801273) (lf 548883) (lf 548883)) (node (lf 12550791339) (lf 1187845) (lf 12550791339) (lf 12550791339)) (lf 56630151028807) (lf 123710025162959)) (node (node (lf 99516339658901) (lf 141304358772929) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387141674337476628) (lf 17046683665) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6241755205) (lf 1603340847750348836)) (node (node (lf 6241624093) (lf 3211559) (lf 6241624093) (lf 6241624093)) (node (lf 105015911276699) (lf 136352327729216) (lf 105015911276699) (lf 105015911276699)) (lf 121510599237829) (lf 136904835899593)) (node (node (lf 1466539) (lf 3539285) (lf 1466539) (lf 1466539)) (lf 140200686117039) (lf 122610245066907) (lf 17114718415))) (node (node (node (lf 92369178460297) (lf 745531) (lf 92369178460297) (lf 92369178460297)) (node (lf 12684992683) (lf 17046683653) (lf 12684992683) (lf 12684992683)) (lf 126458200178887) (lf 9371954918370892693662)) (node (node (lf 5838725143) (lf 3227907) (lf 5838725143) (lf 5838725143)) (node (lf 170428060712982) (lf 139648178307096) (lf 170428060712982) (lf 170428060712982)) (lf 5436465223) (lf 61029942616103)) (node (node (lf 6375612447) (lf 3424565) (lf 6375612447) (lf 6375612447)) (node (lf 35738221977629) (lf 125358553464916) (lf 35738221977629) (lf 35738221977629)) (lf 1540282755446259734) (lf 131407411962059)) (node (node (lf 125905692598437) (lf 3440993) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779568160) (lf 53332555767837) (lf 16040927409))) (node (node (node (lf 385041) (lf 1153060608667254972) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 16912449543) (lf 7449468967) (lf 7449468967)) (lf 119311039013063) (lf 123710025212065)) (node (node (lf 119307280507017) (lf 3260685) (lf 119307280507017) (lf 119307280507017)) (node (lf 66524816023605) (lf 105565196386356) (lf 66524816023605) (lf 66524816023605)) (lf 14966972615) (lf 135805726941383)) (node (node (lf 1318945) (lf 3408193) (lf 1318945) (lf 1318945)) (node (lf 139100906021037) (lf 126458467762266) (lf 139100906021037) (lf 139100906021037)) (lf 119311441764505) (lf 15906726117)) (node (node (lf 26940786663461) (lf 3195245) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595545776) (lf 123709890928845) (lf 1071986469257216176))) (node (node (node (lf 1319057) (lf 140203773386943) (lf 1319057) (lf 1319057)) (node (lf 11215841098488869093392) (lf 14362001425) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8560262142083443769480) (lf 9445746397716005126304)) (node (node (lf 10404224882845128286226) (lf 3408153) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 136902151184537) (lf 119859250413626) (lf 136902151184537) (lf 136902151184537)) (lf 15101206729) (lf 66527500738601)) (node (node (lf 106113677893785) (lf 3375433) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592315) (lf 128658296356966) (lf 4362592315) (lf 4362592315)) (lf 136903761928345) (lf 9298226494919463764140)) (node (node (lf 101716705222793) (lf 3539321) (lf 101716705222793) (lf 101716705222793)) (lf 55531042086981) (lf 69825498701915) (lf 16577781975)))) (node (node (node (node (lf 303109) (lf 1121531562716496056) (lf 303109) (lf 303109)) (node (lf 1053944579064430763) (lf 12482723845) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687883331) (lf 140202833862815)) (node (node (lf 98966516727957) (lf 17249050849) (lf 98966516727957) (lf 98966516727957)) (node (lf 103915996995733) (lf 102264782405656) (lf 103915996995733) (lf 103915996995733)) (lf 13758980293) (lf 130307497681093)) (node (node (lf 12684861595) (lf 3424553) (lf 12684861595) (lf 12684861595)) (node (lf 855787295844155546) (lf 117661166649416) (lf 855787295844155546) (lf 855787295844155546)) (lf 990910679573217476) (lf 16712016041)) (node (node (lf 29140078370853) (lf 3473751) (lf 29140078370853) (lf 29140078370853)) (lf 864796144299262110) (lf 999920078253867162) (lf 131407411994799))) (node (node (node (lf 368657) (lf 8389500989) (lf 368657) (lf 368657)) (node (lf 15906250925) (lf 12080021511) (lf 15906250925) (lf 15906250925)) (lf 44535120453641) (lf 53332690051105)) (node (node (lf 14362542231) (lf 3416479) (lf 14362542231) (lf 14362542231)) (node (lf 4362543157) (lf 109962437656616) (lf 4362543157) (lf 4362543157)) (lf 6375989323) (lf 1612349146718330918)) (node (node (lf 6375858207) (lf 3359031) (lf 6375858207) (lf 6375858207)) (node (lf 68723570810925) (lf 138552693194836) (lf 68723570810925) (lf 68723570810925)) (lf 135804653084887) (lf 1071986469458690218)) (node (node (lf 1368103) (lf 3391845) (lf 1368103) (lf 1368103)) (lf 106115691421873) (lf 68725718556701) (lf 17248919785))) (node (node (node (lf 1433745) (lf 8523604031) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 11274616849) (lf 12819243183) (lf 12819243183)) (lf 119310502125705) (lf 123710025113761)) (node (node (lf 119307280490633) (lf 3211535) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953443865) (lf 119858847760436) (lf 35737953443865) (lf 35737953443865)) (lf 1712209) (lf 8781695141208057757862)) (node (node (lf 35736342732825) (lf 3522881) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472885) (lf 139652607492186) (lf 139101174472885) (lf 139101174472885)) (lf 136903762043081) (lf 139104127639781)) (node (node (lf 26940786647049) (lf 3211631) (lf 26940786647049) (lf 26940786647049)) (lf 9445602263833815416992) (lf 139103322218653) (lf 2023651))) (node (node (node (lf 1812127763) (lf 1153061708313116862) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 15033171985) (lf 12953460911) (lf 12953460911)) (lf 12175328519692063703115) (lf 15772459235)) (node (node (lf 120409073885339) (lf 3522841) (lf 120409073885339) (lf 120409073885339)) (node (lf 1116998273120764056) (lf 128655343566906) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 14698602707) (lf 136904835916005)) (node (node (lf 7084274890716363292816) (lf 3539273) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 4362592303) (lf 136355146301546) (lf 4362592303) (lf 4362592303)) (lf 9150562459341049888920) (lf 61030076833839)) (node (node (lf 8560118009301034123428) (lf 3375485) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840344261) (lf 53332690001951) (lf 206716307046456)))) (node (node (node (node (lf 319495) (lf 1024107) (lf 319495) (lf 319495)) (node (lf 3288703013) (lf 14362001413) (lf 3288703013) (lf 3288703013)) (lf 98531217821735768159698950) (lf 140202699612367)) (node (node (lf 1237015) (lf 17249018049) (lf 1237015) (lf 1237015)) (node (lf 846777897163571364) (lf 117657945423896) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832771277) (lf 128108474179749)) (node (node (lf 14832378013) (lf 3195179) (lf 14832378013) (lf 14832378013)) (node (lf 35738222026805) (lf 126457259802696) (lf 35738222026805) (lf 35738222026805)) (lf 990909030104334484) (lf 1925227)) (node (node (lf 10773132750418941878276) (lf 3277149) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 1144019321196232862) (lf 1810525) (lf 140203773452463))) (node (node (node (lf 1286289) (lf 141304224653533) (lf 1286289) (lf 1286289)) (node (lf 8707709976289488486564) (lf 14227767303) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 99135754491495030974873608) (lf 12986944728738600452128)) (node (node (lf 84626873552489231146975240) (lf 3547567) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362543145) (lf 123156577386536) (lf 4362543145) (lf 4362543145)) (lf 7449862223) (lf 1612349146650951718)) (node (node (lf 14966595743) (lf 3506487) (lf 14966595743) (lf 14966595743)) (node (lf 95509714816837451367415836) (lf 125358687682646) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 8191327264458147414166) (lf 1941613)) (node (node (lf 6912598055) (lf 3539301) (lf 6912598055) (lf 6912598055)) (lf 106115691323553) (lf 123709890977997) (lf 17248919729))) (node (node (node (lf 1695919) (lf 141304358953183) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 12482723857) (lf 16040452267) (lf 16040452267)) (lf 128107668906181) (lf 123709890896033)) (node (node (lf 119309428072601) (lf 3326223) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115288703145) (lf 128654940913716) (lf 106115288703145) (lf 106115288703145)) (lf 12396644407632502292496) (lf 1908841)) (node (node (lf 87045020344130017658339344) (lf 3490115) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 139100905971869) (lf 136354475212896) (lf 139100905971869) (lf 139100905971869)) (lf 136904298930389) (lf 139104127639725)) (node (node (lf 89464347826474012186542088) (lf 3482023) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1450199766641705027) (lf 8265136760400524181660) (lf 1859763))) (node (node (node (lf 46731190509587) (lf 17249067261) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953460905) (lf 15435874321) (lf 12953460905) (lf 12953460905)) (lf 129207314800843) (lf 1925347)) (node (node (lf 119859250954395) (lf 3490077) (lf 119859250954395) (lf 119859250954395)) (node (lf 11584834534455803985946) (lf 109964048269376) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 186923151433796) (lf 15638257865)) (node (node (lf 8265006124671490523280) (lf 3178833) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 69823350956063) (lf 139654620758136) (lf 69823350956063) (lf 69823350956063)) (lf 12765570287955624935450) (lf 13503584176538449985582)) (node (node (lf 8560118009301034107016) (lf 3473789) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125358017413317) (lf 69825364418639) (lf 141303956300009)))) (node (node (node (node (lf 79790579942186610048679940) (lf 1040475) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315234853) (lf 15435874309) (lf 7315234853) (lf 7315234853)) (lf 127008023109831) (lf 9371954918371161194702)) (node (node (lf 5838675991) (lf 3162371) (lf 5838675991) (lf 5838675991)) (node (lf 846777897163456660) (lf 126454038577176) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 1044961022799544484)) (node (node (lf 8117414157133615939732) (lf 3260721) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064504365) (lf 139651399532616) (lf 33539064504365) (lf 33539064504365)) (lf 188022797295686) (lf 131407546245323)) (node (node (lf 12148121765) (lf 3318163) (lf 12148121765) (lf 12148121765)) (lf 35738356162593) (lf 53332555816989) (lf 16040960209))) (node (node (node (lf 1679517) (lf 140754468831452) (lf 1679517) (lf 1679517)) (node (lf 4228259887) (lf 15301640199) (lf 4228259887) (lf 4228259887)) (lf 114912455614661) (lf 1585320401323032608)) (node (node (lf 10330428900450345582600) (lf 3227913) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8120639529) (lf 136350717116456) (lf 8120639529) (lf 8120639529)) (lf 16040730831) (lf 131407277777095)) (node (node (lf 12819095703) (lf 3277117) (lf 12819095703) (lf 12819095703)) (node (lf 139101174472891) (lf 138552827412566) (lf 139101174472891) (lf 139101174472891)) (lf 9076798001593970114710) (lf 68726792429645)) (node (node (lf 127005338443943) (lf 3457383) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728441) (lf 139103053766869) (lf 15638077617))) (node (node (node (lf 270353) (lf 141304358756543) (lf 270353) (lf 270353)) (node (lf 8781505959783715651750) (lf 13422362641) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443769540) (lf 141302345441441)) (node (node (lf 7969822186296669536392) (lf 3277077) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136901614280873) (lf 105565599039546) (lf 136901614280873) (lf 136901614280873)) (lf 15101206735) (lf 66527500755017)) (node (node (lf 123705863954589) (lf 3342661) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401632412) (lf 128658162139236) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 136903762026649) (lf 16980484301)) (node (node (lf 128105521160359) (lf 3424633) (lf 128105521160359) (lf 128105521160359)) (lf 55531042021443) (lf 9298167940976408625308) (lf 16712130791))) (node (node (node (lf 46732801155093) (lf 141304358969569) (lf 46732801155093) (lf 46732801155093)) (node (lf 1532083) (lf 16643981329) (lf 1532083) (lf 1532083)) (lf 5167996997) (lf 59930162274341)) (node (node (lf 4093911069) (lf 3277089) (lf 4093911069) (lf 4093911069)) (node (lf 103916399648939) (lf 123158187999296) (lf 103916399648939) (lf 103916399648939)) (lf 119311307530437) (lf 128108608430249)) (node (node (lf 1859749) (lf 3391829) (lf 1859749) (lf 1859749)) (lf 96114251527134608856825886) (lf 121510733439179) (lf 16040943791)) (node (node (lf 129204361732267) (lf 3383707) (lf 129204361732267) (lf 129204361732267)) (lf 1630279) (lf 123710025195735) (lf 136905775456441))))) (node (node (node (node (node (lf 1161964988953313284) (lf 1153058410315186392) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 15772016811) (lf 10200743941) (lf 15772016811) (lf 15772016811)) (lf 56630687899719) (lf 140202833862871)) (node (node (lf 117108525703317) (lf 17249050873) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387139475112755220) (lf 17046839422) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 7315497029) (lf 13134568226422339960868)) (node (node (lf 85837127663781805736280084) (lf 3309863) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015911211163) (lf 138551351017536) (lf 105015911211163) (lf 105015911211163)) (lf 121510599237781) (lf 136904835899561)) (node (node (lf 1859755) (lf 3359063) (lf 1859755) (lf 1859755)) (lf 140200686117023) (lf 122610245001371) (lf 17114718383))) (node (node (node (lf 109961364504713) (lf 13946306041454304903226) (lf 109961364504713) (lf 109961364504713)) (node (lf 15906218155) (lf 1187847) (lf 15906218155) (lf 15906218155)) (lf 1646665) (lf 9371950412022486253726)) (node (node (lf 84023517438318590189256710) (lf 3252619) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1396149973103722518) (lf 98967321215016) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6376005711) (lf 57731273252903)) (node (node (lf 2080595991) (lf 3473717) (lf 2080595991) (lf 2080595991)) (node (lf 68723839311925) (lf 126458065109076) (lf 68723839311925) (lf 68723839311925)) (lf 1540282755446259734) (lf 131407411765419)) (node (node (lf 125906229469349) (lf 3490145) (lf 125906229469349) (lf 125906229469349)) (lf 11806208975238511067168) (lf 68725987057741) (lf 17248936145))) (node (node (node (lf 647185) (lf 2089087) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 17046683655) (lf 7449600047) (lf 7449600047)) (lf 128107132035271) (lf 123710025179345)) (node (node (lf 119309428007063) (lf 3293453) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339638497305) (lf 109963242962996) (lf 31339638497305) (lf 31339638497305)) (lf 16040714439) (lf 131407143297191)) (node (node (lf 35736342749209) (lf 3440961) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021021) (lf 128657491050586) (lf 139100906021021) (lf 139100906021021)) (lf 123709622509769) (lf 16980484331)) (node (node (lf 22542605918217) (lf 3309933) (lf 22542605918217) (lf 22542605918217)) (lf 9445602264933595545760) (lf 139103322218709) (lf 1153052362329948336))) (node (node (node (lf 1450129) (lf 1153061708850118878) (lf 1450129) (lf 1450129)) (node (lf 11879702701) (lf 14362484822) (lf 11879702701) (lf 11879702701)) (lf 8560262142083443753096) (lf 9445746397715736690848)) (node (node (lf 10404368998033204142098) (lf 3424537) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 136901614182553) (lf 123157785346106) (lf 136901614182553) (lf 136901614182553)) (lf 8265082710607389065360) (lf 57731139051561)) (node (node (lf 123705863938201) (lf 3408201) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738356244527) (lf 136354877866086) (lf 35738356244527) (lf 35738356244527)) (lf 9150593986187843240136) (lf 1957999)) (node (node (lf 128105521225897) (lf 3187075) (lf 128105521225897) (lf 128105521225897)) (lf 97926090784102505085681668) (lf 53332690034719) (lf 1144050661371723990)))) (node (node (node (node (lf 565253) (lf 9445854497302006923448) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 12885426181) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 122610245099727)) (node (node (lf 116558702772373) (lf 17249050817) (lf 116558702772373) (lf 116558702772373)) (node (lf 103916265447589) (lf 105563317338136) (lf 103916265447589) (lf 103916265447589)) (lf 14832738507) (lf 125909316706469)) (node (node (lf 14832345243) (lf 3457321) (lf 14832345243) (lf 14832345243)) (node (lf 846779546229620890) (lf 119860189937736) (lf 846779546229620890) (lf 846779546229620890)) (lf 8117540287063797563540) (lf 15638012073)) (node (node (lf 55528357437477) (lf 3490135) (lf 55528357437477) (lf 55528357437477)) (lf 1144019871287689390) (lf 999920078253801626) (lf 140203773485263))) (node (node (node (lf 630801) (lf 8389369917) (lf 630801) (lf 630801)) (node (lf 12684992677) (lf 12482723847) (lf 12684992677) (lf 12684992677)) (lf 44535120437257) (lf 53332689952801)) (node (node (lf 14362591383) (lf 3449251) (lf 14362591383) (lf 14362591383)) (node (lf 3825639465) (lf 116559507521576) (lf 3825639465) (lf 3825639465)) (lf 7449731147) (lf 13208364209916567142438)) (node (node (lf 10805829787) (lf 3408183) (lf 10805829787) (lf 10805829787)) (node (lf 68723570810909) (lf 139652204838996) (lf 68723570810909) (lf 68723570810909)) (lf 122609976533143) (lf 1071986469458493610)) (node (node (lf 3154452519) (lf 3424613) (lf 3154452519) (lf 3154452519)) (lf 106115691389105) (lf 105181121531399715726917660) (lf 15906709713))) (node (node (node (lf 1695889) (lf 69826438225983) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 11275477032) (lf 16040468655) (lf 16040468655)) (lf 119311039013061) (lf 123709890961617)) (node (node (lf 119309428007061) (lf 3244303) (lf 119309428007061) (lf 119309428007061)) (node (lf 66524816023593) (lf 123157382692916) (lf 66524816023593) (lf 66524816023593)) (lf 53331750412361) (lf 9076843046387410583718)) (node (node (lf 53328528777241) (lf 3547567) (lf 53328528777241) (lf 53328528777241)) (node (lf 139101174472877) (lf 125359358771296) (lf 139101174472877) (lf 139101174472877)) (lf 119311441666201) (lf 130307900350669)) (node (node (lf 89462576903014139050622984) (lf 3285391) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4765294659) (lf 139103053717709) (lf 2023635))) (node (node (node (lf 1220629) (lf 9445881518900173848766) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 15033573472) (lf 106114751766697) (lf 106114751766697)) (lf 120410416455883) (lf 1876195)) (node (node (lf 120409073901723) (lf 3162395) (lf 120409073901723) (lf 120409073901723)) (node (lf 1116994424494424216) (lf 136351925076026) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 119861130461395) (lf 128108608659657)) (node (node (lf 8264866511433774596240) (lf 3162443) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4362592287) (lf 138554169589866) (lf 4362592287) (lf 4362592287)) (lf 9150593986187843141784) (lf 69826438291535)) (node (node (lf 8560081976655523119240) (lf 3391869) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377215173) (lf 69825498701903) (lf 25233924152)))) (node (node (node (node (lf 581639) (lf 1024091) (lf 581639) (lf 581639)) (node (lf 4094042157) (lf 14630469637) (lf 4094042157) (lf 4094042157)) (lf 118211393167559) (lf 140202699612319)) (node (node (lf 1677910035) (lf 141303956119745) (lf 1677910035) (lf 1677910035)) (node (lf 846777897163571348) (lf 119856968712216) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906513101) (lf 130307497435301)) (node (node (lf 12684861589) (lf 3178801) (lf 12684861589) (lf 12684861589)) (node (lf 35738222026797) (lf 128656283091016) (lf 35738222026797) (lf 35738222026797)) (lf 990910679573102740) (lf 7449976939)) (node (node (lf 11611218085) (lf 3342685) (lf 11611218085) (lf 11611218085)) (lf 1581121) (lf 53332555817045) (lf 9372022478413690945710))) (node (node (node (lf 1417361) (lf 141304224653501) (lf 1417361) (lf 1417361)) (node (lf 1433647) (lf 14362001415) (lf 1433647) (lf 1433647)) (lf 12101532526851584983048) (lf 1585320401457348640)) (node (node (lf 10330428900450345598996) (lf 3383707) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543129) (lf 125355600674856) (lf 4362543129) (lf 4362543129)) (lf 14027448523) (lf 131407277777123)) (node (node (lf 10671579287) (lf 3522871) (lf 10671579287) (lf 10671579287)) (node (lf 106115557187765) (lf 126458199326806) (lf 106115557187765) (lf 106115557187765)) (lf 9076798002144061571222) (lf 68726792478821)) (node (node (lf 10847144907794660253702) (lf 3359079) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 141300197744817) (lf 139103322218715) (lf 15906513073))) (node (node (node (lf 113261375897744) (lf 141304358953151) (lf 113261375897744) (lf 113261375897744)) (node (lf 12819226791) (lf 12483436602) (lf 12819226791) (lf 12819226791)) (lf 128106595131529) (lf 141302345474209)) (node (node (lf 6789122479188201341064) (lf 3178773) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288703129) (lf 136351522422836) (lf 106115288703129) (lf 106115288703129)) (lf 14027448525) (lf 66527500755045)) (node (node (lf 87046200935750735069642768) (lf 3178821) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7084401006900703232156) (lf 138553498501216) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 123709622493337) (lf 16980484325)) (node (node (lf 89464347826477860678582280) (lf 3252619) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1613893) (lf 9298167940976811344028) (lf 1728691))) (node (node (node (lf 46732801122323) (lf 141304359002337) (lf 46732801122323) (lf 46732801122323)) (node (lf 7084346957107568115856) (lf 15436226662) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119860593524939) (lf 1876069)) (node (node (lf 119859250970779) (lf 3178785) (lf 119859250970779) (lf 119859250970779)) (node (lf 105016045559987) (lf 116561118134336) (lf 105016045559987) (lf 105016045559987)) (lf 186923151433748) (lf 15638257833)) (node (node (lf 1368229) (lf 3211601) (lf 1368229) (lf 1368229)) (node (lf 4228341807) (lf 139654889193596) (lf 4228341807) (lf 4228341807)) (lf 122610379350227) (lf 16040943847)) (node (node (lf 1342104577880981547) (lf 3506557) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 125358554284229) (lf 69825364418591) (lf 141303956299993)))) (node (node (node (node (lf 79791760533807327459983364) (lf 1040443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315365933) (lf 15704342533) (lf 7315365933) (lf 7315365933)) (lf 117661570236615) (lf 8265145767599913156766)) (node (node (lf 2080563219) (lf 3187075) (lf 2080563219) (lf 2080563219)) (node (lf 4228177943) (lf 128653061865496) (lf 4228177943) (lf 4228177943)) (lf 8707854109071898132676) (lf 1062975421309026468)) (node (node (lf 1302559) (lf 3309873) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 117661971955796) (lf 33539064504349) (lf 33539064504349)) (lf 1540282755446259734) (lf 131407546245291)) (node (node (lf 15369347237) (lf 3342687) (lf 15369347237) (lf 15369347237)) (lf 35738221944865) (lf 68725718605909) (lf 16040960177))) (node (node (node (lf 1679533) (lf 140754468831420) (lf 1679533) (lf 1679533)) (node (lf 7449485359) (lf 15435874311) (lf 7449485359) (lf 7449485359)) (lf 119310502125765) (lf 123710025212121)) (node (node (lf 101715094462613) (lf 3178765) (lf 101715094462613) (lf 101715094462613)) (node (lf 8120639513) (lf 138549740404776) (lf 8120639513) (lf 8120639513)) (lf 13893198023) (lf 135805324288167)) (node (node (lf 14966579351) (lf 3277119) (lf 14966579351) (lf 14966579351)) (node (lf 103916399665325) (lf 139652339056726) (lf 103916399665325) (lf 103916399665325)) (lf 123709622509781) (lf 68726792429613)) (node (node (lf 15503581351) (lf 3506535) (lf 15503581351) (lf 15503581351)) (lf 106115557105825) (lf 121510733455517) (lf 17248690353))) (node (node (node (lf 401425) (lf 140204310388959) (lf 401425) (lf 401425)) (node (lf 1450033) (lf 13422960712) (lf 1450033) (lf 1450033)) (lf 7969930299079227113608) (lf 9445746397716005191888)) (node (node (lf 7969822190145161576584) (lf 3211543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 136901614280857) (lf 109963645616186) (lf 136901614280857) (lf 136901614280857)) (lf 123709085556937) (lf 66527500754985)) (node (node (lf 106113677910169) (lf 3211591) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298010295745849426076) (lf 136354743648356) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136904298930377) (lf 16980484269)) (node (node (lf 101716705222821) (lf 3449251) (lf 101716705222821) (lf 101716705222821)) (lf 46734412161093) (lf 1826911) (lf 16712130775))) (node (node (node (lf 46732801187861) (lf 141304358969537) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 16644186232) (lf 1482805) (lf 1482805)) (lf 5436448837) (lf 1603340847951945796)) (node (node (lf 6241394717) (lf 3178789) (lf 6241394717) (lf 6241394717)) (node (lf 103916399648923) (lf 125357211287616) (lf 103916399648923) (lf 103916399648923)) (lf 119311307530389) (lf 16712016101)) (node (node (lf 1400999) (lf 3424597) (lf 1400999) (lf 1400999)) (lf 106115691405487) (lf 121510733439131) (lf 17114718439)) (node (node (lf 12550774955) (lf 3441023) (lf 12550774955) (lf 12550774955)) (lf 47833655337027) (lf 123710025195727) (lf 136905775325369))))) (node (node (node (node (node (lf 73733) (lf 1153058410315186360) (lf 73733) (lf 73733)) (node (lf 129205167055019) (lf 11274616837) (lf 129205167055019) (lf 129205167055019)) (lf 47834057990211) (lf 123710025162911)) (node (node (lf 117110136316053) (lf 141304224751841) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363464596172608667668) (lf 92369177608216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315628109) (lf 130307766132963)) (node (node (lf 10805813403) (lf 3375401) (lf 10805813403) (lf 10805813403)) (node (lf 855787295844221098) (lf 139650862661696) (lf 855787295844221098) (lf 855787295844221098)) (lf 119311307415701) (lf 128108474212521)) (node (node (lf 1017911383730471076) (lf 3408215) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 140200551866543) (lf 120410684874907) (lf 140203773485287))) (node (node (node (lf 109962438246537) (lf 2072701) (lf 109962438246537) (lf 109962438246537)) (node (lf 11879686309) (lf 10200743943) (lf 11879686309) (lf 11879686309)) (lf 44535120453701) (lf 1843297)) (node (node (lf 118208171548823) (lf 3326211) (lf 118208171548823) (lf 118208171548823)) (node (lf 170428463366166) (lf 102265856147496) (lf 170428463366166) (lf 170428463366166)) (lf 7449747535) (lf 61029808136231)) (node (node (lf 4228112407) (lf 3506485) (lf 4228112407) (lf 4228112407)) (node (lf 68723839311917) (lf 128657088397396) (lf 68723839311917) (lf 68723839311917)) (lf 122610110882003) (lf 129207851638955)) (node (node (lf 125906229502117) (lf 3514795) (lf 125906229502117) (lf 125906229502117)) (lf 11806208974138999439392) (lf 68725987057693) (lf 17248936113))) (node (node (node (lf 9961593105864873607174) (lf 8523735135) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879702699) (lf 10200743953) (lf 11879702699) (lf 11879702699)) (lf 114912455614601) (lf 123710025179297)) (node (node (lf 101715631349909) (lf 3326221) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279119913) (lf 116560312827956) (lf 66524279119913) (lf 66524279119913)) (lf 16040845519) (lf 9076870068535266394310)) (node (node (lf 53328528793625) (lf 3473729) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557138605) (lf 136354072559706) (lf 106115557138605) (lf 106115557138605)) (lf 136904298930391) (lf 15906726093)) (node (node (lf 57727112241189) (lf 3342701) (lf 57727112241189) (lf 57727112241189)) (lf 9445602264933595480224) (lf 123709890928797) (lf 1153052362061512880))) (node (node (node (lf 1712273) (lf 1153061708850118846) (lf 1712273) (lf 1712273)) (node (lf 106114751783081) (lf 14630469649) (lf 106114751783081) (lf 106114751783081)) (lf 1663051) (lf 9445746396616225063072)) (node (node (lf 102815008792731) (lf 3473689) (lf 102815008792731) (lf 102815008792731)) (node (lf 864792845361676440) (lf 125356808634426) (lf 864792845361676440) (lf 864792845361676440)) (lf 14430150867) (lf 66527500509225)) (node (node (lf 123708011454621) (lf 3457353) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356244511) (lf 138553901154406) (lf 35738356244511) (lf 35738356244511)) (lf 8265118743802991411352) (lf 69826438324327)) (node (node (lf 128105521160329) (lf 3219847) (lf 128105521160329) (lf 128105521160329)) (lf 97926681079912863791333380) (lf 53332690001999) (lf 2039929)))) (node (node (node (node (lf 73735) (lf 1153058409375531192) (lf 73735) (lf 73735)) (node (lf 3288703019) (lf 13422362629) (lf 3288703019) (lf 3288703019)) (lf 98530627489893313900199942) (lf 140202699612375)) (node (node (lf 116560313385109) (lf 141304224555201) (lf 116560313385109) (lf 116560313385109)) (node (lf 103916265447573) (lf 109961363914776) (lf 103916265447573) (lf 103916265447573)) (lf 15906480331) (lf 130307766132933)) (node (node (lf 10805813397) (lf 3522857) (lf 10805813397) (lf 10805813397)) (node (lf 855786745484361882) (lf 123158724870216) (lf 855786745484361882) (lf 855786745484361882)) (lf 990910679573217428) (lf 136904835670185)) (node (node (lf 55528894308389) (lf 3539287) (lf 55528894308389) (lf 55528894308389)) (lf 1144019871287689374) (lf 990912328639266970) (lf 140203773485231))) (node (node (node (lf 630829) (lf 68726792364093) (lf 630829) (lf 630829)) (node (lf 15906218149) (lf 12885426183) (lf 15906218149) (lf 15906218149)) (lf 12101532530700077023300) (lf 53332555735073)) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 117659019165736) (lf 3825639449) (lf 3825639449)) (lf 6375989319) (lf 1612345848116068390)) (node (node (lf 10805829783) (lf 3424567) (lf 10805829783) (lf 10805829783)) (node (lf 95507501207548606221221916) (lf 119861129461846) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 135804653068439) (lf 1062978719843958954)) (node (node (lf 56628003282983) (lf 3457381) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389089) (lf 105181121517887267174711324) (lf 15906709681))) (node (node (node (lf 1433759) (lf 1720444884026638398) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 12080021521) (lf 11745452199) (lf 11745452199)) (lf 128107132035269) (lf 123709890961569)) (node (node (lf 101715631349897) (lf 3260687) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524816023577) (lf 125356405981236) (lf 66524816023577) (lf 66524816023577)) (lf 53331750395977) (lf 9076870068535266164902)) (node (node (lf 53330676293661) (lf 3391811) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472861) (lf 126458870415456) (lf 139101174472861) (lf 139101174472861)) (lf 136903762043033) (lf 130307900350637)) (node (node (lf 89464347826477860678582308) (lf 3309935) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5033730115) (lf 139103053717661) (lf 2023603))) (node (node (node (lf 29138736029715) (lf 1148553160883421374) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686313) (lf 15301640209) (lf 11879686313) (lf 11879686313)) (lf 129206509478091) (lf 15772475619)) (node (node (lf 102265185861787) (lf 3195163) (lf 102265185861787) (lf 102265185861787)) (node (lf 1116998273120665752) (lf 138550948364346) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 1744981) (lf 128108608659625)) (node (node (lf 8265006124671624773776) (lf 3195211) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8523358271) (lf 139653681234026) (lf 8523358271) (lf 8523358271)) (lf 9150593986187708924056) (lf 69826438291503)) (node (node (lf 8560118005452542083208) (lf 3416479) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377247941) (lf 69825498701855) (lf 206716307046456)))) (node (node (node (node (lf 1122313) (lf 1024059) (lf 1122313) (lf 1122313)) (node (lf 7315267629) (lf 15033171973) (lf 7315267629) (lf 7315267629)) (lf 127007486189767) (lf 140202699579599)) (node (node (lf 47830433718291) (lf 17248821441) (lf 47830433718291) (lf 47830433718291)) (node (lf 828761849185206420) (lf 123155503644696) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832738501) (lf 1062977070778040516)) (node (node (lf 14832345237) (lf 3211569) (lf 14832345237) (lf 14832345237)) (node (lf 35738222026781) (lf 136352864600136) (lf 35738222026781) (lf 35738222026781)) (lf 1761367) (lf 13355938164705535279146)) (node (node (lf 12148088997) (lf 3211615) (lf 12148088997) (lf 12148088997)) (lf 35738356260913) (lf 53332555817037) (lf 16040960233))) (node (node (node (lf 1679505) (lf 141304224522429) (lf 1679505) (lf 1679505)) (node (lf 3288719403) (lf 14630469639) (lf 3288719403) (lf 3288719403)) (lf 12101532530700077023240) (lf 12986944728738600452128)) (node (node (lf 10330428896601853558792) (lf 3178761) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120705081) (lf 126455112319016) (lf 8120705081) (lf 8120705081)) (lf 14027448519) (lf 128108608643271)) (node (node (lf 12819095707) (lf 3391803) (lf 12819095707) (lf 12819095707)) (node (lf 106115557187757) (lf 128657222615126) (lf 106115557187757) (lf 106115557187757)) (lf 9076770979996205891734) (lf 59930565189709)) (node (node (lf 11745435815) (lf 3408231) (lf 11745435815) (lf 11745435815)) (lf 106115557171377) (lf 123709890977949) (lf 17248886993))) (node (node (node (lf 1187857) (lf 141304358887647) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 12885426193) (lf 16040452263) (lf 16040452263)) (lf 128107668971721) (lf 141302345441489)) (node (node (lf 7969714099905612644488) (lf 3195157) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 136902151184565) (lf 138550545711156) (lf 136902151184565) (lf 136902151184565)) (lf 123709085573321) (lf 57731273498697)) (node (node (lf 88521357631641) (lf 3195205) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401697964) (lf 139653010145376) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 136903762026697) (lf 15906676941)) (node (node (lf 89464347826477860678565896) (lf 3375481) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55530236715075) (lf 9298167940976811278492) (lf 135255098540210))) (node (node (node (lf 29139004497941) (lf 141304359002305) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550840499) (lf 15704342545) (lf 12550840499) (lf 12550840499)) (lf 128656686547147) (lf 59930430971941)) (node (node (lf 1286173) (lf 3211553) (lf 1286173) (lf 1286173)) (node (lf 105016045559979) (lf 117660629778496) (lf 105016045559979) (lf 105016045559979)) (lf 186922681532436) (lf 136904835915977)) (node (node (lf 1400997) (lf 3342673) (lf 1400997) (lf 1400997)) (lf 8523341883) (lf 122610379350219) (lf 17114718443)) (node (node (lf 11745468587) (lf 3539325) (lf 11745468587) (lf 11745468587)) (lf 125358554316997) (lf 105785658228184424664121374) (lf 141303956299961)))) (node (node (node (node (lf 79791760605864921497911300) (lf 876635) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879686315) (lf 16643981317) (lf 11879686315) (lf 11879686315)) (lf 126457663258823) (lf 9371954918371161194654)) (node (node (lf 47830836371475) (lf 3195139) (lf 47830836371475) (lf 47830836371475)) (node (lf 170428463513638) (lf 136349643374616) (lf 170428463513638) (lf 170428463513638)) (lf 1695823) (lf 1062977070777794724)) (node (node (lf 2214846487) (lf 3375413) (lf 2214846487) (lf 2214846487)) (node (lf 68723570860085) (lf 119860995244116) (lf 68723570860085) (lf 68723570860085)) (lf 188022797295638) (lf 130307900334251)) (node (node (lf 15369412773) (lf 3375457) (lf 15369412773) (lf 15369412773)) (lf 96716463925156082222497824) (lf 53332555767885) (lf 17248936169))) (node (node (node (lf 112161730035856) (lf 140754468700348) (lf 112161730035856) (lf 112161730035856)) (node (lf 3154468903) (lf 15704342535) (lf 3154468903) (lf 3154468903)) (lf 128106595147973) (lf 123710025212113)) (node (node (lf 119307280507029) (lf 3195149) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953542185) (lf 139649252048936) (lf 35737953542185) (lf 35737953542185)) (lf 14966972619) (lf 128108608413863)) (node (node (lf 14966841503) (lf 3350935) (lf 14966841503) (lf 14966841503)) (node (lf 103916399665309) (lf 123159932829786) (lf 103916399665309) (lf 103916399665309)) (lf 119311441764553) (lf 13429720636300764741676)) (node (node (lf 126455515512999) (lf 3539303) (lf 126455515512999) (lf 126455515512999)) (lf 141300197728433) (lf 139103053766861) (lf 1153052362330144976))) (node (node (node (lf 663569) (lf 140204310388927) (lf 663569) (lf 663569)) (node (lf 35737416622121) (lf 14227767313) (lf 35737416622121) (lf 35737416622121)) (lf 8560226109437932765320) (lf 8302034753247350751392)) (node (node (lf 7969822190145161560200) (lf 3277079) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115288604825) (lf 116560715481146) (lf 106115288604825) (lf 106115288604825)) (lf 14027432137) (lf 57731273269289)) (node (node (lf 123705863954585) (lf 3227975) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808193998979228) (lf 138553766936676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 123709622395033) (lf 139104127590605)) (node (node (lf 128104984289445) (lf 3473785) (lf 128104984289445) (lf 128104984289445)) (lf 55530505183301) (lf 53332690034775) (lf 17114783975))) (node (node (node (lf 83417800140907063963435012) (lf 17249067233) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 16912449553) (lf 33538661720085) (lf 33538661720085)) (lf 6241787981) (lf 1603340847951945764)) (node (node (lf 4093878293) (lf 3227941) (lf 4093878293) (lf 4093878293)) (node (lf 103916399583387) (lf 126456722931776) (lf 103916399583387) (lf 103916399583387)) (lf 121510330785941) (lf 15638241481)) (node (node (lf 1466535) (lf 3473749) (lf 1466535) (lf 1466535)) (lf 106115691405471) (lf 121510733373595) (lf 16040911055)) (node (node (lf 15772000427) (lf 57349) (lf 15772000427) (lf 15772000427)) (lf 56629748359235) (lf 140202833862875) (lf 141303956185305))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2427b4c9d85ae201a64dc54b100932660058009050a0a7c64bcb99123d32561c08b8c9927139c29e86050a69324636e8c8f8016001c646ca0103a5313e627890c98b31b5462c4c8b853e3116622892a991309cc1e546c594061b14643c61710db186402a46c5940614ec20d86c500aa0e144364c8589d216c42c54c83916624a2640c547184131fe30c878500a931f61428c7b924222ac4ec87ec98f30d3401f4c778fde31d64ec89ef12420a12639c8b1130131c627b8c6f935e274c4bf4c4b90fa22246254c6d930231ae4d3892698d327bc4bd4c6785b6202a632cbd51249318e273853d0a6a18142fd8a2310362852630c5c50a15317e4fd89f898bb1aa462dcc1713ad3166006800b0d02315e5f687ee98ab183c29d4c5388061aa2628c967189f274c4ef4c4d90f6221c625ca23189320445104c4793f2311645a8c4393ae1fb2620c8a5100d30fe43b883a985b002c0048284985710646164a01985624324ffc3ed08c9229616b82851411104e3758804800328040068007000227fc02388cd114a257c3f8841313c210d461ec8b112d130ee3a5883c987328444bd84f6986f103428d84b30d5130d616b8893100d30ce20c86cc98632334617c9d512bd30b6273853f0a6d30ae45789df0fdd30a645a89d70fdd309e3be87c6984b1fbc5f5cbeb1241307e0068007183d308e1a583ca984322444024c1f886a128c21c4c1d8fc6106437b854b0d9a1f4429b4c1b863e0a0260cc2ad03620a14357891f182f27ec4da4c15892e00fa609c3e10d0130463ec887b0ac22022602c48d1809303e27385410a6908de11b81f4981b1a6c34c84990eb200fa605c69b0d3212641f84ba5898a2e92604c2090e61301e3bf805497ff1dd43984bf38fb61f5a5d2c25900a92e5e3ec887910c921665d28b51102620645aa8b5717e62e4c5cb885917e62e945a8881916ae204c5aa881f167e29b41a28343007e2ffc2c5858d0f9a11b45fd886e97ff2e945a8881316aa2e5c42c881916ae0be45fcc87310d52e5e5d28b51103e2cfc5ff80eb14da2fcc4098b55172e0d0c01f8bf90eb620ea601c203061d2ffe5d28b5110262d5440c8b5714da207c59f8bf310b22f241c388731796219c41d834506861f3401f848f0b1d21665d28b5110322d5c42c8a6d103e2cfc3c28bc890b32fcc5d28b5110322d5c4098b55103e2cfc5368bff10b22fec260858d05f220fa5ffcbf3174a2d4440c8b5710262d5440f8b3f14da2ffc5cb8345007e300c3e688510b123016247883a85fb1f5417e858a98072e945a8881916ae204c5aa8c0190e621a25ffcba516a2204c5aa8343172f2fcc5d28b5110262e5c5aa4bfd83f20c2a5fdc389070e01525fccba516a2204c5aa881910e62d5a5f9c27b174a2d444098b55103e2cfc2df8a6d0b8200fc1a1881916ae2fcc183822517712fce5d28b5110262d5440f8b3f0b7e29b42e0803f068620645ab8389070e01545e48bf310aa1d7441e4bf78cda1f5a5fac87310c92fce4098b5510322d5c5f8c87317df1e0c4324bed93562fae4f789d897d3028c0508be097cf0a7c3558be592622f8e4e989ba97c306cc5c4cb8900092f7e03684f497bb1f841c4861910dd2f6e036828497b30c2409f858a97af0dfc1844ba584122e925eac8af135d2f4e04d82a097a30f842794bcf83620a7a5d4cba913092f3624d87288e3f1c7c3eb471d8e3a215c41e4bcb86121f3c4334bc98c2a184c02a4bc7915624841414bc58fbe19bc3eb4bb790ce1f2c3944bad89e62ea645a8978973f00140c88b9e974b29b45d28bb70fa21f4c1868bad17522d5c408881b16aa2cfc1a283430b1e2f062df803e97532eb45d28bb70fa60c3418787d114da0e241c38ba900aa1cb45e18b55102a2cfc3098590975b2e945db87d3061a0c3c5368bad16ae0e241c3805508de11cc5e04bb7974a2ef45368bb716ae2f1c5d487310e562e945e18b55102a2cfc2398055070e2f125e3cbb716ae2e941c48bc584f60c3a5e1c34517212f0659f881516aa0d141a1803e976f2e94536881110362d5459f8bb7175a2ef613d830c975b20445aa834517592ede3978b91068a170418687d50b1d2e965368bb702162e94076867317622ea45ab8811175a2d545c88baa97631cac3988231091e00fa5d2cbb7021629b459f8bb1102a2e925dcc87310792ede5368673177a03b4075827b060e2edc3958731172211cc5aa805510222ee25decbbd01e2043459f881516aa2efe3a28840977b2cfc40a8b5510362d5c3398a6d01ce2e445da4bbb84aa061a5dcc38716ad2ede09b8a6d04b201543c684c116ae2eac408881b16aa2cfc0758b9097632cfc40a8b55175629b40858343007e12345d84bb58eee1caa5d9c1ab0312061a5d8cb3f102a2d5440d8b57175f21cc41d4bad94da204440d8b55167e0d0c238803e975719cc3974ba98f1e1e3402a48cb91962e9e01888a1914222fa5d2cb9116a92e8e44d8004974300145cfc0311136279445e4b9d853e2e6e4eb8b9993f624aa5cacb9511912e5e40c8b9316ad2e564f28972972721cc41f4b918ea61d4401f4b8f88e6184c2c44b8d84ee0cd41844b8b883214c25c4c047113e279c4654b879196011a5c2c8ad13e12e0e0dc86cc9703021c2884b7f856e1fb25bec087052d2dee154829316f30ac415b8ac296ef04240778049007d) (ReplayFast.packedGroup 6 0x35c6659883b107a172c63c4d6f980a11d2697c41b1a5d35b624d803f0b961d8a6b5c49707e135a66b48b0f0a8e2c2a6b4c54b0aba2cc26b3c49707ed35963c087c69ac71df453a4d61806a00dc03387630f91357e58d86e516c135666aa875f0ec235626aec6690d35356e6aa875d0eb635665e0803f1aaf0d3c41f4d55907620f41a68bc09aa70b1400c80ba9aa32cf42a08b2c9a9f353c58986e5156d353e36b86d91555353629a84430a75352e097813b078d2f062e08bc09a931e0c26c87c69a8f157c3324d45882e1b1a603c781180d350e37986c89a8309e414b4ce58226126c6724d3f85861fb269ecbed0fd134ee3e48d39849a1efa69bc9d90fd134d633481a5181534ce4fe8cd50fd134c64e989669a5f1dfc3634d1183561b42680cc99193d331e2ef8634997b06ac14f4cb598d2276264cc9810fd622c44f04c49845a00fa506c001140a280c50f8c990552312465a87cf0fb2288c40e8811103620645058a21142a28746638a090556283419d883f107a17045c84cb5900e34444044c99943e0004502800b0012312465e87cf0fb61f6450d8a23103a204440c8a0b144228746638a09050a249449388af116226bc4c08d01193232d44074c9985c60b945068c99140d331e50182dd068220fc41e8295022e2e4265ec00b001232f46888d2d14120a1449088ab101224241728cc7140d34b616e8808997b003400580091a5628241428927116220144c08cbc9a570b744034cbd8ab632f2624ca1f10f23122694cc6909f134462ad8d111421349e45a89850a35349645a89b50d5d32660d8836f193134062ad8d009a471ddc5cb4cc78016001c3698cc69a4327ec4d44d1f93ba262268ecba90a35346e4fd89849a23327c4bf88af135e32d2663ccc703a533a61168296998b305c4d44cb58da61bf465a40018136000265acd0d143124f646789cd1279323e3e58c7d834a1c0434c4c4d8eba0d4441e4c3986a60d446624a17880a1aa2452c66b0fad00064528a1f057a229450f87ed1426024c4528a1f142e283461c8009000e278445888e90176047c0004c39801a00243f187e11436288c62c881d1022206c40c8a191416288450a8a1d0fda1d2c19d89d9108222ac2dd8c3880031fb45098a17141a02bc006800b0012001c4ec89df13c222ac45788b1124225ec474828509ee02ec5048a1109ce31f45118c4d11020002626cc4d18b2281c50c82d3034a32445058817196a288263ec81d1032282c50e827718c719cc3eb4a17801a002c0048a170fc61f8450d8a2318b22074408881b103228645058a21142a28743f6874b13b222ac490897b050a13dc5048a110682307e2dd8840942f1fb40068009000e27644f088ab116225ec47484f7017628440a88c63142d1b16005800918f9000650984e70286280c50d8c2b141e00040128a0705a609cc37a83c903e20e0c362400192ce1b9c60f8c8f035a0002667c2d3191133163ad803e992309dc19a8292989b06c46484c4b85a609cc1e048d3933a22a602388a911a5229604d88a4988326d44fd8962983b241c0e948a58126284c68887dd1896229450b8547183a288c40d8a15121b13ac67448a5989600340048007114a150450884f712f622ac47180bb02a2310450648a598961f740048007189a02ec0a88a0d114a249449388af116224344c08d00989b003400488e311ce22ac457897b121a32f2625cc4b141a33146268a16998b1f74006800b0012001c0a880bb11c622ac490897b13560a1427b8a091422139c2a08c0f0a6e130c13c87d70ce219b450d841f1432343466686d9140d33064bd89ef1341310664f897b130222ac45889270fba3104484800b000e1b4c6678cc4983b1f7450186050a7220144348865174a1aec0988444921b1f7440286d309ce14dc1fd800d000e24344b38435141e30746604d198682210268bc757007d34561a5883e921f22cc4874d138e861f0a485c9dd121534463ee800d0016002415482b9055e0ad45038a09141a312c67788070a82152c36987051422283c50c8d0f98e2304a624ca23110a3122686c00d00161a02685c3ed0d2d34263ad87c89a0f1d5c3e44d058eb633925c2cb851245340e20286ae9a03327c5084cff99ce242267ec61719f71e444324cf988321b1a63fc86718fe21a267bc25500a933d645689a299e71bc44024cf199da250a49cc9390661330600580070da61c3c6604cef85ae2022676c9ef124132d61a58cb49883002c0048c4099d71b6c3f74ce98bf614d2452c00b001222944044c1d8fba152c60e4ce793de26aa672c75d007d338e5cc890699c3269c4744cdf8fba303a66ec7091009336e3b386b299b30fa42854cd7925633464fd8940983b20140d58c1d19a1335645689da91db27944764cd393b627744a24ccf8de21c2c6678a1a99a3286c3878ccf8362281a666c70f18cd332e3028868999309dc18448ef93ce23ba663c1b10de2286a662c1d30e16281a661c273079133060e98a06997f1e0c26d87c4997b13dc5084cbb924a074c65cc8af121932de30684730b2132d65018877107e20f42e685cf19671d8401f4c938fc2324a658c6f9195f0b844034cad9166260a655c77d10cd32a62e6883a994f27bc4f64ca5912a2012651c541101532862a08808888b1f742a3887b0c0a199429c84b7100a111420f4c9f801a)) (q (ReplayFast.packedGroup 6 0xa826f8c06300c2012404380ad01a937be6df8a789bcf37b45cd8679149a063c528897b031229e40198a611bce37c45368def1bf60a5c1f08a5d0abe02326f7ca790cf229340c78a511bce06240198813150237d46f78e0f811a0a626f7ca790cf229340c78a51102637bc5404e0b8e66381e445883a9be329846f385170312189c2b48df109ea01b414b8df51b7d37c66f385a1150237c46fac0cd1be92e6e33c8a4d1bda29f40c78a51135625ec53c8a651736150c7038a610e661cd433d8a8109e6164c6f78840973729e46df8189135619e4526818f031a37b45328b9b1c1600cc0468e0e9c37222c4214e178b4613d2707ca650cf229340c78a511bda2e6c0c48e0e9c1729245328a4d14fa294417786e30a7a29b429f8a5d0032139c53c8e111c2e141c28288131502382c33e8e198e6622344214e0b87be0f5c7054e1794f238566f382989c271ccc4204e11869636fa707c27905320d2c1774e0d83621aba705c2a9144a280c02b851300da1fc44f088b111d202ec705814d1741382e1548095016d2e6e53c8b9b1b7d38262d08a6c9c0f15342a18a5d1bfb36745304b9b8cf229346f68a7d0dc6063c528897b031237f4524854d0a86297453083e1173601b427b4b9b80c6018406a829b01260d2c1a08a5914aa0aec1b187ef17360a826fec679149a37b453e86e3031e29444bd818905a237f429e8a6d1c0e0c441a5834114b229540a887f113b622b41b189450745381e53c8de7052537f6057818f14a206245308dfd06220d2c52c8e0700da350239bc73707c619f2703c6e31c0e29b42a28a5d07c213da703c2d102a21fc44ed89e1115a22c44a288e9074e072c05d4dfd806637e6046829a9bdb19e4526818f14a226ac4bd81891bda37e46fe4e058b2613ca6feca791bf629842ab8a5d0dca37f2701c6f1110a201a700c0b91bff24ac4fd88e09bfb29e433e87330e6a2a046f585051bce0a5a6fdcde709ee01b414b4df99002200c6c7867d0dca29742ab8df914c1363e03380651b1d37e653c867500ca13dc6f3806d0532208452a8df7868235826f6c679149a063c528818d12f6062453c80331bda29742ab855d0ac629845368a4907c60f6c6f984f50b422a040468de71beb37bc14c4df3944a280c02b807100f22e826f6cde314ca19e4526818f14a2062433a806507c229842a9855b14da292400c8ded0552200440182d71ac2296404d81510172238445a892b05460a840d8836f14ea309c5424ded8cea29e401b80351bda379c3b18df1852637be1a08de49bdb29e46f382970a0a36fc6f5c885107537a60a88a589bcf09dc6f2c82114a9378e2a5854114ba0f845304de180ce019439987350f9222345404ddf85520a8a6eec14b00ee02d244fc9e7113d37660a788cb9196011a33cc67914ea1bd46ec4ddb813614826ecca790cea375e6e88dd580ce019401b80350efa309c3b187c29ba7086410983a69b9b026c151467994f2373433c4dd190322a126e6c8191b99373e0a4836d0749373654288731b7f204c5404b7d85b607ca33cc97b14f219e45be87330e6a19ec5408dbf1075372e15b8a589b7f25ec6df85bb1b87207c5344dc180ee0a0a6dfc59309e6298233cc18900ca018436986d50dae19e40f98a7d14ba0b6c2ab856314a229845248db580f613da5bec9ab03120194030867d07aa36fc52e83e114c2370453e8db5055207a415482b1057a05fc5288b7d149136d653c818907aa36fc52e83e114c2370453e806500c21fbc4eb88b5125626d46da81e903561aac35787650ece10146e58a849b6b29e40c483d51b7e29741f08a611b8229f43f789e1116223a44eb88b5136a261449583d70cea019c0328037006a370c3b287670f8a2a143b18db50d5e10146e5ca650fc237264338dc786c20a7a6e2c313074536d63b481891b6a0d846e382df149237141504db58d4e1d9c54287690eca289450180571b6a21ac3f085dd14ca2fa42914dc7809601241b0838b1b8e29441a08277107e141414c4dc7944a280c02b827d05d60a842a18be914c9370e35486ab080a10a42018a650a7a150c5368a491b8a02e46e1815114a20b4c52c4dc5944a280c02b809501322f826e1ca251406015c15080b9016e04840378be09b83019c03280610a82156c3858a6514921f1c0f681f3080a1d940d582a90d5b1ab44dd809b115e24c41514dbf8d42019c0328061009a1c343e381ed08be07cc3b281ab07f60aa435689b5116a275c3f78a7d0a96108a6dec7651b7706ac3554db985860c4c1404db783121ccc33f4db58eca36ce4398866984f019c0328873184d36c645e80309b5f0aa43f74dad85621fb26d5c06700ca1ccc3e4877d0da61aa453a4da9911a0f1a6cbc5dd0bc6365a6d3c2c90fd936961c083c69b47158c6d0ca491b3f01ec27a4d9d8dc20f8433e4d9b9a7a19f26ccc87f1509365e2c48a68974722745d14d95880a146a6c9c2bd0fdd36466c689e09b1f1ccc3e44d8d98e613d26c5c9f11b1322b44ed87ec9b0f01ec1414d8587c2360e33e8c6f09e532de2758cb69b031f5c6b7857b107535fe632867e92db27944b6435989160fda1abc35900720d5a6bec4e90b1532a64468d7b18f21d6c6544d7b907e20f42e78d049a0f13846834c79869e31e26bcc49509221a5a6bbc7811aeb06f43644d719ae235ce2e4875f1075) (ReplayFast.packedGroup 6 0x22d445788b112f226ec4998e7f100a1f6c3ec8a75150a06c41b782a49cff39fc52e86fd17a229c273fc6d300ce018437b8a75036213cc35783d507f6117273ec2a91cf629942ee8593009a012401b803314da188c2ed87d910e2201473f8a5105ba0b6c16b8a49149a296404d81510a3e261445a88e10172006473e4e7f94c2018c030803304fa39cc524809101ad39ce03d8e729cfb1c2452e4e7b809202b2734c04d009215d473486249cf3346c4eb4e778dce1fba73ace59131a026c1b188b112660a82739ce6d09e939c62318a5c9cdf00cc0484e6d9cb625e2735c8b5130a147a731ce63050539a62ba80370066174c30284ec9b0301343ec8865107639a40c181851b021ca2734c04d006e1cb42bb84749ccf019c03287770e8a1f12732ca79038e36ac729867f135222d44da8e3b0cea019c0328061006e21e46ea87c714ea1d9435483fb080a29742ab8e5d87ee117a6e1c311050136ae0e38a791b562a143848e5d14ba19fc6628dc29baf17fc3314dab838e375c3848a5d182636ac5304dd7935222d438486f114ba397c53a4d8f82f61f5a64bcdd70e1238ec64b88711bdd325e71d8c971bae155c53081c70cea019c03280611b1e19fc4d489af116a22bc4da897f09ee0f5422f83fb1baa1f1c53a87650d51325e6eb85631492071c33a86d31c761f6473285dd10f23754403886914ea0aa41b086d9149a0b6c528809b050a325c1504e658da638ec3ec8dd70ac629240e3867510f237544038a7505521b6452682db14a2026c142851f1cc7346c48f4dd79bae297272ac5930c61375e53c81c71caa29846eb8dab8aa629b42ad8a49038e36ac54285e91cba19fc730c9a91cb722d472d4e5d94f2019c032804d00961ccc72987ff0de21e543e24dab8aa629b472e81c714f2019c03287d910f2201c3788a75080a397c45a89a90cfe1ccc39a87c515021d945d78dab0b7626ec53488af0bbe262c28d4e5f880a21e43ec8985136a146c35485dd0eca219272ec675038e29e403380651002200c6c787c70cfe1d944d488b5136a20645428dd51c8d375e53c86750da61b5c6eb4e5b930a396604d851e9ca71cd47294e5587c213dc4bf88af135e1a0c60987350da6394e72c8a809297071c53c806d129629244098a811caa2984729856314ba0f8427b897f115e26bc3418c130da639664428d8e9caf1b8469e8c129ca729f453c81c71296292472a806d10262a0433a8e530da61b546ebcdd714e9394e53087e913b222ac4bd89ab09ea19fc2c98e529cab204c540855b010e15642828a7d14a229743708e4b13b222ac4d5867f1ca71ccc728cbaf1ba1393e1438e4d86222102725c2b10fdd252e4a58dee9c930b6c4034e47942e29d2722c9d90fdd390e4098a789c8334f433f494b9c7621cc4a54e3f97da19fa4a5c0af129600cc41f85050119370e36986f11b8629d271ec5b5107d38ee5428e39903229e271bc2bd0fd938d623b859098ab1f8462a4e2f98f60a1a713c06500c21b4c37181f31499252e0578e271bdd22ce459894a9c4f29e4019882114aa0d040454df78f2a1f1a6e1c4050cf31d9c35441c794f206246fa8a7d038e389c526818f14a2379413b8293068236fa0e3ce2f14b237d453e8679115625944a1892d11c6062453c82a910061ff46e18a5105b60b745268a491bee29541b182a1053e026c0d581c7038607140d88a6514ea151c2a58de314da297421a815107f60e7c05d86cd062201b43e982989bef37d453e8a790cf222ac4968e2f14b2370c52882dd14920b6c526880310020aa4471818904ee38d4532809b1c6e01b46fb82989c6f02dc05a801902a229742ae8a6c9bef19d40328df69c6b29e433c88ab125a37d453e8e2f14b2370c528827705ba292416d8a4d1006200415488e3031219d403285470a9629b452e8151003202ec0368df70531370e3fe880310020aa40c4806500c2063c52682e503da29240d582a3053e026c1b0836f14ca2a14434860f1b8538be6fa8a7d1c5e0b8416b8a4d031e2942717cdf514fa06247138a4d031e29446488e2f0da638d2717c1891bea29f47138a4d031e29446488e2f1c6b224c719c06500c6012c024880707921f641c94e2f831237d453e8e27149a063c528867500ca018c01b80350ffe0f2c1a587630de238ba718c09b149138be6fa8a7d0ffe293433c88ab136e019c0328a751c5b1f14715c7651c5306c43554e2780ca018438581f29beb19e445589d91be9389636a87e89c470adc3f74e1f86c20ddc1e3833b14a9385636987e89c231d9c3554df5831201940308ded149a1fa436981f31be30aa43f64ded8dc62e6e15d87ee8cf329e433c8a4d031e29445cd8ded1c2229626f6ca790cf229346f68df1173637d41ca82ee9beb063c5288dbf051206246fa4de7853e070c1d04b9b8cf229346f3818f14a2062453c8b9b1492021c70a4b9b8cf229340c78a51031229e470a8ded14fa2e6c33c8a4d0dc637c415487ef13c222c447489d7116a24ac036809b1c3d38861ef867c9c3f0aa47104df19bce37b453e8b9b0a2e19e452686e3031e29440c48df114920b443f789d713c222d4458892b11d2387c14d806d0136388615181c5016d387e6f38b9b1bda29f433c8a4d14f236fc371818f14a2145c6f88a4905a21fbc4eb88b512560d2c1a08a5914aa387604d8dfb86c6))) (q (q (ReplayFast.packedGroup 6 0x293452e81b10566101443386af06c222ba761c70d149922d654088b5070227ae40b8a54916b2a04032806307920f1c15483111d8e27ac76188b514fa24ac3ec82e105c6219c5268a490efa026c53a81b105453b1e03380651062204c3998ec594f21ddc3e24ec38552362a760c7771c853afe36987ee9d7b39d431e804d009216ec2e2861c99431f746504e759cea3abe7578ebb95023ae64088a849d6f0d8418883c09d6b018c03082a905620af45288a490a863ace04380de9d63329c4d04eaf8c7a013402485bb0b8a1882756ccf50fd13aae1b088669d3f01b474f4ea9925626d414f86ab06c21d944334ea79216268a752c08714913a86174808705dd3a7e1ea85109d33063c33f48af937622bc498829e9a4334844954e758c1e29a401980370c0a175c43989f99cce207c53c46b593ae22d44da8e288c7b00dc019863d0d6a181430785d28d6b1ad431e8a610bba00dc0198a851cea29b42e985771c763a54369874500ce019474c87c50eca3a7c52c8ea113f222d44d489d70fd229f4384870b0dfa20f452e8a4d14e20d2c1f08a511d47063c3404ea180ca018c70f884e9d3f019403387450f8a1d9474a85931d3e22d44fc8e929d3f1b4c4cf89a913ae1fa453e87dd0e121c2c37e8a5d149a29c41f086350d0205440c78a4914a23a762a78d2c9d37275c3f44e999d2a1d143cf8e978ce61ca274ac74500ce01940308e910eca1dd43e48a75110a223453e8a591d2627e445a89d70fd21fb471286dd05520b0c5388a4d14a206940f94e9386de213a748c06700ca1f1c41987c29d1f019c03288851d171bc43e34e898e6619f2618cc31008d3a16033806108321bdc2a584629cff152c4054e7b80f60a1273aca850c7a17ec734c81b14d137c63858a4c925f27744974de593fa26e64ee89b89b47063c1408c65182523d63a28794915b19bc394489d80ca018c15482b71846296244dc2cf0fd91ad631e80370066176c2fd85d88c7b01340248e7f006e00cc31e85db0bfe176231eca6114ca17742c9863d14da3a1435a87d910a6218453e85650ad223d444d806500c637c41e48b7f14b1226e13e80af144a280c4eb89d913b622d445588ad130a25ec4d1851f0a3613cc27a8069079a001444d889d11aa01fc07c863491eb02bc53e85dd0b26018c0308a5105621fb44eb89d9116a22ac4c2897b0a3e13d4049806d11ea035235ac63d1d0a177435a8da30c7a3a142b480af14c229f42b2804914ca29b42ee859300c6018401982790122294405682b101aa1fb447aca51084a2894501806700c2015c4eb89d913b622d445588ad130a25ec4d1851f0a3613cc27a806901460fec1e683d500fa001422f889b113a23d44b98de5072a054c319847d094613426f2c70d05d1368e5308a650b26018c03080490066379413c809114a202b406a8a491b46159a6f2c8031bca158c0bc8e689cdb0fec6934e6994ba1f4c5328a61009a05fc20e8c0b0d9a29c472e8a749bcb0aa45308a651492159c6d18a5104ee0b5c52a8e7514b1368e7368da29b032634458c9a712651ad673487d70c7a3a142ee859311621ad43368a7510ee2984532863d1d0a17742c9806500c629c472e8a5d1bea379453e8dab10060f241e58863107236026f2c5930bba2984532863d14ea29c472e8a5d1bea1b4c43b8e850fce15a47338a7114ea21dc031806114f2252c0e38e7b01aa0aa416f8e89149a275c4ec81b1116a22ac4da89ab0d561c5433f46b590ee1f5c5e2866914f2375435a886707023792458c7d7116229f43388e8a9b571b4c6d54e8b8cda29d45308a6514e2397452e8e718e1237d272ec40507c2146c5d484f29beb019c030804d006e108c72e48bd90e21b4c36c8807149a399c17282db192e292403d8a50916329645308a6514da1f9c2b28b7f14b2019c03089d713b2276c45a88ab115a26144bd89ab1346147c28d84f509e618c431a806907f60f541e6847d029e117c33986d314f2289450180570cda0014538889b1bea227433f88bd0e7200c231eca6114ca17742c9806300c218f473d88b11ce229f452c8e8b0fda275c4ec88b5115626144bd84f500da035c746ce5914913a2e031806105520b3c06e8a489d0f1f1c3e4877d0eaa29d436a8a709ce3298453288b114fa39ec2ee85931ce2292472d8e369d0b3a1c5308a65116229f473d85dd0b2601340248037006629b431185db1d0a29647388a49057a3a2472dce5b13ad3a26033806500c61fbc36987c70f92218c41c83c69ce3019c031806101ba035c16f82a900da293427a897912f622d4455898513b2146c3f783fb0da61b9c7384e8580c601847424e8794c222c453e8e7b0bba164c0318061009a012401b80330c8229b431185db10ee2964742ce811492037406b8e83855201b46c8cd910fd93a0616781510fda18d467accf513b522c60268049006e00cc45886410c4621c42ed48b19162202402680490fb239fe54286230c4a39f62da8d1d90222a02656c335072522c673d8a6514c217742c9806300c20aa473e86411162294473f8a4901ae0b94171806d149a296468e88050fb61f6453a8a8503620dbc14f8935195a13d268eca6114ca3474538818f1b1b0a146c689269a3b1c0c3758a5d14ea101468e84f49cff22c47398a5091630aa416e82db05ae29245268a590136147c4c2898b131a) (ReplayFast.packedGroup 6 0x1adc35d86f10a2e013421287751e5925f64ee897c9e5b19bc3ed841d0d8d3cae3c388648d771bc435d8a790fb636fc78fc88510091aee53c86bb1b7d26b64ee89ac8d771adc35d8f051b57375471d46bb8dd636ac53846b794ca18f47958a7d13f21adc35d84eb0fba14ec2a78f2c92d309ec79846b794ca3d1c7958a7d0fba1aec2a5804d0d6e107a35dcf471e5629f44b4887113f229943ee863d09d6013477c8531100a1aec384841e91cb27744724969950a3cac53e8f47110a18f44fc8a6509d63cac53e87dd1e8e14d42988f4d14b20dbc40488050d6e3c7a458c8b112d13c7e36982a907f6024c0248a7501520b9452681b1054224c44e989bb1e3e1ac27a6c0491112202417180a89e8f2a047a38f4b84f627aa7a4c87d10113d1e4fc8f2b14fa2a0453287dd09d63b3c3eb4f43912633ca799c89319dd3cae5328f331e553d0603380650e661f143e487750dd23d0453c4f2b9e563aea7a0c73514e127b61b089ec9e6b1d9c7144f3394ca3cac542804b00923ccc3e787e31e820e4440c8a791e6a20dc7a14f45903a29527a1c81d1d92295279aca851e8229641b789f90b6a29b42dd8a6118461fb44ed89dd13fa277c4e989bb13b227bc4bd8a75144a015c50185931e693d0654289f90b6a29b42dd8a6118461fb44ed89dd13fa277c4e989bb13b227bc4bd8a75144a015c5018593111a387c79ac8f51e423d04369884f0bde17b435486ab09ea13cc1e6806917c1308e032806318453cce4fc8a651e562a14275863d00ca018c79a85310a76024c7998c4518470aa415b82b114b229444468c229e8323d436987e913ae27ec495889d054124d64a689349e6b3cac35b8f3498bb31747124f3594ea0fec4fc85bb14c2012c02685931e6a1d943ca87451e8223d44468a59056e1fb44ec89df13de274c4bd89bb0d5213cc36a83d514e219ac34b4f4194ea0fec3698ee89e6b3a4436987e913be274c4dd86d314ea0fec02686af083e3b0e0d88ec28d6f27e4275863d009a00dc35b87d704f63cc42c884770e8a1dd4360c1830e551ade35b86c11d213cae4fc84eb0c7a1f8479a88731d0e3c9c4348ef914ea0d843b28f2b14b21fa44ef89d713a627ec4dd892b0d520fec29d80931e770adc1504f2b9df21d943f0889d0fde277c4eb89d313f626ec49586a91e560fec049853a9e6b3cd43f089f909d618f40338063009221fc3328ef90a8a15243b2877d14ba292453a86db1b26277c4e989bb0d520fec054853a9e6b1f844fc84eb0c7a012401980370bb63cd43f489df13a626ec79d87650efa29d435483fb1e7f3c0429d8f3d8a8602a279dc63d15023be479cc8171156295279acf371e6a29d279bc6d50db629c452e853f1e213cd63f0863d009601243be886f1df22204455838a8e4f1c9c1874f3386c20194031837706de295452c833b078203147964f31809200cc0774f2f84f21f5a796c04901513cae43b8869113a0d841504f2982a218ea793c8731dbf1df476f4f25880a3c8e28d86a91ddf2f8c4c54e6980ce01840268c298846118a4dacc29136927e67778a691cd2206c4fc8a849cd33bbc4398e6915093c8603380650eca1d9c3e2874514f123d603380650096013474888f50f9133ce3ed8cf29e3f019c03287650f8a3a3c3a28a750ece29e270fc06500c6387a78ec0d714913c6e03380650e661cd43e1877514f13bbe7778a689e3329340d8801903a53c4636986db1e21259e4ef801913a6259c21a4f179122199278ac6eb0d913c4e38189fe9e2329744ffc06700c227fa787c0df14913c363f48f0b996a13ca784c7e10a613c1e37f8d0a9e0b1d540338065110a3c0e37e87c89e03139c2984eff8cd20694377869a9dfb2604635cc6b05053bee1ea84f29df31f844324c99993213ca77bc09b056a39641b78d8105413bd6032806305ae308a779cb9912f13bc61508be9053d233646680469ddf20545404ee58da63b92723c7650efa391a776c09b1dd710142904ee998ba1fa24c4c9dd13123962773c6e90d2d2276158889d14a13b963e386db1ac53b8e15e8a489dc329742af8e8c9dbf1f7c4324edd8eaa2ee2743c06700ca1b4c7434edb8bbe396276cc7650f893b5e36986db184e29d2768c70b100d311662282a0934b269c4d248ab806e00cc455887f0bad22ae43f88ab10aa00dc01985db09d23b4476ac27b0fad3b4e3f68a7c9da32a04767c6731c853b2e22e8a5c915722ac31e88731502390c3bb886f0f9e3b26104830693db024c15048ab906e00d401988ab11020d7a455c879106e0cd452c8a81062229f415b863d0b263b0443787cb0fda276445589ed1062204c3998ec794f23af6104872a9d5f018c03082dd0ab63aca73ac1511cb222d676586348e3f0aa41718e310541190639986988c7b3af45408eaf1cea18f42c9804d00921c7c320885310b6215c43c88810c3a29f452c84e90aee15e415b87ed13b222ac4f688b5102e295413b830f030a1f5a45aca8114b200d40198a5106be0c944188813102e1ccc53c8a550e521f4c184471f8b2618f473a8a651d5e3af445a8a591502019c0328ec914fa3b343e387c51c2a276445589ed1d8e0c441928319102620545288a5514f229a413b84e90af20c2418688610e3d3b367608a809d932a047608ec89d97346c4cf4ec98fb2019c03287c70da61bc4385870914ea)) (q (ReplayFast.packedGroup 6 0x9a43c287c6935f3dbc2a08879125221b45dc87550e8a1ccc41f859313561f744d7877d1e4e1bc42948c878ce21b1a4d7cd4f1e32321c4348bf100aa353c1c289ae9e331e1478c88669edf21e4494886d17721d543a28733107e164c4d587dd100a1b4c38587971df2219c30786170c3235ec02a8f1987063dbc4d7cf6b1e32063c33f89af13a625fc7be831315ea2f445794f7d95be2f4456e4f6f95ce2bf41898f6e92531f742a58cdc90db378c3c287830eee26ac43c87dd125221b430784eb0b7e21a402a8f77826e38d2436c929023221e44d58de30f061e143be886d007a1f7402a861910d204c409d8445181e174a436c9290232378c3c2878304fa26ac1aa886d1eed3dee0c783e11e613de637e869e9eef1f7443c89ab0f061e14434838500a924a63ee88791356378c28b8baf0eaa1e5c40388050552153c2a389290c1e13ac434858b026e38b608580ee9ad313ac2c549298fce209c716877712523db43be831107c235a45a18b4f1536165403d8f759dfa13ca7b8c22906a93d863cd8f609bc726ac43c87dd1df2219c30286170c32378c7b888050a960e2c1258f738f821f1c3ad84e49ee321e44d587dd10ce3be430b86191bc6181430786d30dfa1c243858f6506220e2c12587c50e661d147b7cf191edb2d6c40f8b409e333c647b5cab1103e2ae27b4c4e70a82143a7b2c7ad1ec313947aec4931075378e1c18054935721e43ee851700ca019c35b8f051cce2ebc41f8a710e660c447ae89ab10ce1f1c369870b149a378c5288f19855a3d9a6f1c04b00923bd41c549ab8e6621e43ee877d0f2e29d440388050552153c2a58de3038e292452e86d70d0626ac4d789ef13a62424492828114a20b6c78c4f5d90f2145c35b883f06222ebc3998f0514e2399c3ee833b068229645288f5d0f2e201c40282a90a82153c6f181c714c22924341807b1366320c1414f5d9e0a29c4033806510f21f1c369870b149a0aac7b34e5f80aa2fec30c88689ad321cc5d78797100e0aa4402879d0e660c4449486d707c2368c33e89a9135e27ec4e9892505060a0403d8189150e00940f681ab1d5124a65d7875b06221e143c187771ad22a3c682807b02160a0c7ae8929161a25342ca898309e938b63be87830f0a38b472f8f61175e3a447b287971ec620142a08d05068a2b843bb8821166d3d9e0c78f531d313d967b18b3900aa139c287853f0c32107c434813b0a753d8e3ec87e116713d863bb8f609eab107c29d4e5f8eee397c7aa8f61964e2ebc68283451ebf208456f4f5d97923d6623b858c9eab1ddc3c18f55175e1d6c27484771a0a042c2c74f558eca1df43bb8baf1d223d5428a8f5916c634141a28f5b90422ba267fccff03a53d667ad85530aae34141a28f59168a20845714f599eae101436b8f230bbe207c5a84f558eca1df43bb8baf1d221d6c3cb87331c5a0f547aa8cc51eb2143c3e688051eb72dac40f8b46919327944644f599e723d5c2ab881f16d53d5e40f8b149eab2d943ec88050aae0fca7a9cc650501331620286d719893ce65a38557161933163548cc50cf93a4608a8d049cbf1ddc5ad8baf1a0a0d144108ae69c5b21cc43c8b7093932ebc41f89c91c5a3414273811506a6143c2a08ad49c5b30e456449c998722b1a4bdca7512be2a143ef88bf150218f43be8f3910c9257e45f8d1c92bb27944e448bf94e218f47168a75117e1b4c7938e91150a23e63ba8e38917f1aec53e89f90b6a29d435b85bb14c2145c03380610b263c3445f83d507c215a452e86f308c922fe53a86b713f216ec53086bb0b6a29b453e85930fd23c344ec89db13ae0f541f183e107b627bc4ee89fb12f624844d1898509ea22fc2f48e5f150922fe0368a5d015e29d4512806700c6018402b8a030a36147c318863507f6024c03484a3023e03e422f80d508221bec154895d12be29344f389d5117e235c47c803100fe054c7a8c18b1e3f0c841404e5f8c7a3c9a716c6b713f216ec53086bb14fa29c451280571406164c36a8e2d1c4a3c344ef89d707b6274c4fd8e5e9c5b1aec53e8a710daa38b474dc98513f63a6a716c6b707f627e42dd86bb0a2e16d42c98a7d14da3c7c2b28a710daa2984033806500c2389478689d913be0f541f189ef13a6117c4d5897b137613d47a88a8510e6399c38681c7149a19fc3998e2c9ea329f45388e2513b627744d1840b081a17a428f863100d210945128057140613445d1897293db27b406a4f4f90ee2272798c4f318de1a0278fca7114c21b5451280571406389478689df13ae0f541ed89d313f63b2c72fc9bb130a30dc3578be90a412eb6777851a91eb21c43ec88648d7727e479885bb14c21aec53a86b71e0a221453888f50fb2399c5d688bd1cc923d64fc8f310b7629847828a71110a1adc2da8a6d0d7629d42c98a8511ea17a43848e5d14b92eb64fc8f310b7629847828a710d6e1aec53a85930fb23c7c369870914ba0f845d68e5e9e9b1f6443c88049e6318f47988a809e8f1c247344f3190222a147608b969d97019c03083fb080a3b2a78bc7431c853a562bd87d68d771aec3ed863d1e623a544388f2a9d2b1aec7988f1714da1adc3788a850bd23a52798cf170d7619bc4fc87db006600dc54085db09d23cb67a587d69a27019c03287751a253c4e2ab8f129e2f18f403380631e5a29742ae8f169e5b) (ReplayFast.packedGroup 6 0x3e827ebc167078d3f561788a5f142228cc4228fd31faa026c3f789df13ae27844e989fb134e26ec495898511d20a8c15082411fae1f7c59286a9081a102c7ed812106f53f6e05c80b5003e01bc7ecc8b9113f227c0024e5f9cbe0f1a7ebc8690bba39627eaca61163a3e7e3f08f9e9fa71d94433886b0fc21f7c2ee8b1d164a026c3f789d713f624ac4c282a30d4e148a450c0311142245a7e8cfa11659256601883e5118227544ac4fcf847608e414f4fc983321a6a7dfc3111f3701b414142679f6e099c7e48a9101363efc59482bd0fde27644eb89e113de27ec4d38921125623a41398f9a92af279c4ab4f9b87860f24188833502863e6c5634fbf9f923efc3e78fb714c21c3c407855d04e60f247ca830f02ee05f40f54fc984e63f227e6c33b10793f267db8fcb165200841e18311066a3f245634fcb8e1e158c4074fbf84e6099c7e58a9101363edc1e183c906220cd40a18ac7055e3f3459487ef13b2275c4f089ef13f6269c490892b11d23e6e14082a31f7e06247cd4fcd8e1e201a7e5c27300423edc1e18311066a2b1c7e58b291f930ac43f489d913de248414081891f913f2e3878fbc9f931c340f94fc7821202427e2c02101a93f0e0bf817d060d3f0604d8a909f7f005c0108a9101360af405c4fbd8ac6202a7ddc221060d2e0e3f187d1170524f613983c286f7011c49e837a84cf2c745308fa71f6e099c59682731f730f0c19d8fa09cbf3e5418442678fc2219c43484c70c32181472f826707860f2419c816c901b1f74387854b10193ede4408fa29f6b13445cacb95008d3ece40d8b1e8a671f342994fb182ea07ca7d7c277060d3eb60c482809cff1f7473f4fab8fba202a7d4c1a519213e9e01082730e1a3e960f9817503e13e8e596888d1f4320445954f9f90ce21a430b87851cbd3e76307886e9f3706ac0f44f9989d61f5a7cbc8e101713e2627181671f113e56096810702d93e4e0b08f9181da05027c7c705100d3e364e9876513761ac27c5c89709c61f1a7c4cd170f913e1e73589d69f0b0fac34b4f83861e0c1c0858bb09ee714641514d178eb2345a7b6c4e90b7620fc6be8c0f8b1208c40858c05007d0e3e09d813f181d0e361c7804f0719334615a81511cb20e8c66889849ed71b6c20287e91cf2148a7b2c7ed17d60a027b0c5cf0b9a00fa6f1c5c90b9600fa6c1c5e70c72128c28d4c7f807600f41aa4c6b8daa1fac61ccc5b0d5d307614b8293022a02325fdc49509c9272615989ab86c60a7a436c70b1c9111163ee8c6b135621e463f87dd18d621e449489ab088a1e141258ef90c0a3dcc385844504961e1443c89ab1df218143ee8c6b12523dcc7b287c50e661b4c5fd8d8310da378c60e89c915a22c4c6828353107e35ec2c98d851649272643c89ab12521f746358d8317f611143c2824b1df218147b98c1d1eca1f143a28c3915d627245534c3990f226ac49487dd18d6360c5fd84450f0a092c77c86051ee630747b287c50e8a30e44e48ea990462d1261cc7451ed52726222838310f21f744e482a905660ae4404854f151927260d8844504961e1443c89ab1df218143ee8c6b12523dcc7b287c50e661b4c2ee804f06c2360c43687e70a2e0a7c754893113f6274c4d4899f13761abc61c89c90e66341408c83fb0da624a43ee883f1af6164c08b8ac716122c847aa868503120a6c14c880305ba1f5405485369eab109c3184c39903e19f41f08b0c983b1bf45a0882315cd11164d587dd18d62fec1b0886d1bc621e449480550c320e14098813b10ca11143b28f611eaa107c29c854f18723e0c60e86d30dfa2bf45ac8a991eda2ad260ecde310f221b47c181bf0faa1f443ee8c6b1356015430c8d231252201c15482e71f0a1d543ae8b5916222a6455a820b0362006436f81871d5206244fd8c1c9f071f443ee870b100e0b6c56787551edf066434c4c398fba31ac4d580550c3221e46918bfb10da30e4385880705b62b4c4108ac098731f7463589ab00aa18646f1813b10f224a47aa841f0a72153c4328765181e04c4222838517f60d846a78c3915ea2c945488aad1edb0b2c0d88be698731f744d588791252378c6c18c6b00aa18644328d2318723db46a781bf0faa1f447b08f830f2e2ee408c85d3007a082c7b781869f07353c43c880705ce3e0c7c2cbb90f920d4413a4f8390721d6c2e9811705323dbe0c48f3107c22c544108adc987321e461c4f6d90f2164c61ccbaf107e1e5c4038c3905cd3d5643c87dd0c3204ec6358de312523d527abc6df036222bc3544d838fba31ac4d588790c1e13ac43488651a461e1402a81370b1626062c885bf08ed21b66f187dd18d621e449489ab10da183c275886910ca1e1402a813b1ea921b63ee8c6b135621e463f8de31b0626043ee8c6b10f224a44d58bfb10da2ee43aa8f6c9bc71f7463589ab10f21df47938cf30de2219c30c852919ee1b3a6c1c7dd18d626ac43c87450eee2ee44338bfb1bc526063ee8c6b10f226ac4c085411b063dba4c0c7dd18d621e449489ab13021ccc5dc8d8310d926063ee8c6b10f226ac4c08d839cbe26be3c2838710cd26063ee887912523dbc43689af0a9e20fc3858593100e0aa4170898098d7185c5f849819f02360c7ab83e10dae13cc5748a9b15fe260403d831318d53e0656f8f7f90462c7a6c1cd8307c23d5e7ab8b0c9e33)))) (q (q (q (ReplayFast.packedGroup 6 0x108a81bc815206b204c5a2502fa05e40ce5b7873516c140c609c80eea05f19f45b0502d929629c2815c7350cf940a655f8e0d16d1187e3398f2e8c37187c028861aa04f1e7c3d58728a04b205c4088af0a047147c810cd810545407e09e80aca03b09e414a402780c2009a80dc2b3056a2a1a80cc4e90a1e142c044900301de163a80bc09b152940560c184750e61404e28881170a15404602680490c3927be31e85b913dd403e40a900d902e2b8a7b3c21f0e5535c60bb869c93df15dc2de899b007d27a627484710aee279e1f9850a93cb155c4eac6f71015274e15f89cd831e0a024e1c557134f1c0c405499b8e520894398499182a20b2c1d3498d86c60acc0d8829f19ae0e824b7c18d0cfd22f63ec88bc92a71b647b34951911e35c249fc6bb1bd5007602c801c8037016400d401f80b2007a00ec00f0039006e007801a803f003c00f4031927e00c2002c93f0009011e4cd80469187273446148a7939a229a48dc9cd1235228e4ea88a291ff275447f48d993aa236245dc9d51175253e4f389c2929b279c4b7491393ce244a46bc9e711ad24464f28910919f27bc467493793de2642479c9ef126d23ae4a688ea918f269c4634105934e0412468c9a713190f4e4e983d2904b27a441243d392a20f4a467c94f07a5231e4a983d2820b23cc082404791a2011a461c8cf008d00c646380309183230401848a7918600c2002c8a70009228e4518004981319cc6044c45857a31126d1c6e51b45361636b8d8497d300445f44be180262f82495c0631255356e4468d5a9e8f155c7a34ddd858237726b0c0651ac13f2e1728fca99571f7c6554caf8e0a32ba805c6d91d3140264398e869aef19c46bb46c585621b12052c01101492ffe3378bfe84c70174131415380b6054a0aac05b02a9020600480808327002c0c941b5802606d2207c015081d104600a841087cf00341f343e5801a0f9200ec0070039006e003801a89a7017c26944d180be134200fc007003d01fe004807e871f1f741c7500791123f32802c2d719213ea61698fa89deb222477a4bfb80ce2fea689c6e91a25399e4398e6698571f8c61544e580ce139213ac06504e905ae031816a82e3018c0b8417380c605ca11bc20f046d05b6031816c82df018c0b74f9580c63e52801c48b08ed311604d8c44a003054416083a29fff04642ed8ffd807a0d7a7fbc88d1fed3fee239872e9f73106c36849dd8cc619740b4856a82b327740ac8381165a29847dc8b2b1036356c58f4ff98e8a20f27fbc33b12560f2a7f9c4730e513ee60ac83811fcd3ede0b183ca9f47131c25c87c699631f0425d87c8980f11cc33787890e5127ee33786d093bb05641c08fa2927b0084231492188e61322133c2af17a50566139893d16123fcc59289fb02b21f7c7db4159927a2c247f98b2513f6099c3698a611fee32c459486e116461dfc603866913ba3ee41698ac70fda27644f7892102b20c4419c83370502345c01f81890f92124434f415994c20f1c0ac81611a2e1f246bc84e49f7327ec49e8b091fe62c943be8b2d1fee3ee2658cff7127a2c247f98cb116493fde49e8b091fe62c944fd877d1f453fce13386d314c21b6c36b8b29164609cc17088931f1e0f0c3e58339066e00fc68b8d790f9124f649e89fb0efa3ede3ba8f89965a397e40c8b26976f008406f493d84ce29847db893d06760ce419b8b2b007e1b4c13984df0f921d1c5db493d9f6e2c9413386d314c224f459486d504e62c8c1e38f8907860b7c13d8e5e927b0b8449e49fb84ce1b4c7db89fb16123fcc5928f9f165a3fd459486e1164609cc3e087551f4134be3f18d2e9feb1f6c6584ff384ce1b4c53086db0dae2ca459182730f820b8468b8339078527ee13989fb066e298419c803f1f6e099c3698fe499f31f8c67c49fb84e63edc13386d314c20f0c16f827b13f53f8e390858e93bb0aa41588fe2924727744914fd58fc61f5a4e0c9ef13813f4e08383c49f3f1f7c4334ce596562ede4098b2693f73e2c72f49db87d61a7a4ddc13906112616270866284cf09cc7db8a6104ce2cac19d83c7125720f4672883e84cf204413348e98e8e1d2401f48c984020c1a1bdc8c9008d099e5968fb71faa2ca41338b09176e0b7c1698a91158e369c4eb89fb130a0dec5908ccb163a376c72c84050bba2c943ef886886f73f54594826716122cb45db82df15220b4c5638da713c2269c47489d713f6261449589db13ba268c4ef89d3137627644f7892105523edc7e98a61004a0e541788a5f1466189c1398f9f163a026c15082a3048206ac1bd8ff506220a040c481ed0dea3fca7face5f078e1f3c0a1886901721774215852299971f846654bb79f6e24f419d8bb716553fce50b8b24976f3edc530827307860ce419b803f102620545938b1f0eee1d1c2388bb69fe31d942ee886a9fdf1a9c14f4245848a090c14f4fed80ee0cb4141437b9fda17ac2f3837a9fdb18e4291814708020dea7f5cfad0d3d2316018899b11893fa63ea83089fc3166458f4fd594c20b844498fd516563f847f3c81116593f963e084950f8d3f8e7d48ac69fc31c2c44982e11fbf1f644034fdd82660f227edc09b055e0a8c6c085229fab0cec41e883f07860f14115849b022600fa133c1c104ce0aa41708b2905be0b4c5638fb7084a0e545488fd5165a206c58f8a611ab6) (ReplayFast.packedGroup 6 0x3ac61b4913e824b1bb4092431ba24e0c6a6f3ceb10c750c6e40e831b16ea221440e8abf16e60b1c5ba831b111a2c1c18987ed13b233b46dc83631bcd462617480dea30f0ff428d5185829e040431a518380da144a8c0c4e70a7e142a8bfc06901492f6e0c48bdaa2fb150c287517b89d216ec28749a78ac6269a8bcc6990d3a1c0c1f85177858a361a5c2cb85050545d627384e920b945ce1f68510a2e3346c4b150ff858243fa7d5c54f1f5527562b189d49717152c5c549e58fb627928b7c311050545b62ab9128a2bb45742c4516b8e861a5a8b4c8d90101459e34e916582ee1cba8b1c6e90cd21d5434c516186264002709c3111c25457e00c8434a2bb04e42c748fb82a6230c47d515b8c7211fc31a51598212022a8a9d1530fd9455e29f8534a2ab1bb467c515393c2269483a51518e9621028a7c3fb086d37063a5869c863b0c746e0514d899a100421b514b8e7a25ba8a4c2d10fd9451e36e81b1228b2e743f55143891213928a0c319227f05441d1513d94a201527f0c5a11fc104963348d0a81cb139c288406b824a01ac072513b8256179c5c351398db21a0263dcc7b050544de3f68a40a26b01a428f513380da143a898c4cd0c7100060048007000202da897c47109c944b61f6869ea257249c67080b6a2530fb42854f9b9f36143a18dc31b224f0bc4812512580ea13d2891c4b10a350f661bd83d9170d0c6e18d9121903a2b6288fc7db0da1447603c80ba9cab20ec2658e54a23720fc41e8761178144661bd8b872176364427983e307b636c4039889ea22f0f8421a51158de633e2889c3e11e1901c61bd8b872176364403c807107b336c41ec889ea22317a428f510f8cd219ac5a7876716a10c6e18d910d903a2dd2885d0bb1b3d44264938ce118e62494698807b00320f845e88d530c5e10e2882c66b0d31440e3348c0aa0f30dec5c388cd114636c485d83d8863741e4835881d10422afc5b7831b15460b1403d9103124e31cc6cf859320e5440e14182850622063c61d8b60863720744108b6f157e2a1418d8b7321b22c1c15f8a8521b22c1c1898a83148a288c17891030ac641dc5b4910516c2063c4e986d912a62494493873317aa31cc41d86810b262f041f183db041a13d4883c07d00ea2e82882cc3b0e9619ac381883b0d3208b45e05103950a43642778b1b1b462d8461d874b0cd631fc41d8bc1045a0fc434e50d9a1ce2e446aa431b903a20845b78abf058e1fb44ec8ced06362c1c4e98db916c206243a5866b0d3220ec34e86d30b260f54786431b903a2afc16387ed13b233b418d90d919ce2a145418a23104235645b0904d031e19fc34083e3216144064e38740a1ff0c4c87050e98ac643a287ecefd09e943ee0e286aea1f32a146ad50f78a9a106429b50f580b201740eb423d847a090c0e750f38fda276463490f289f30dec5c38db121760f8c27c50f386f623345c38db121760f6445190f180ea36421ecc3d909e5379e4eb89e3173222cc6f350ef9e0a29c2876c54b20ed43ae1f084f8a1d31c0c40250e78b82355a64dc7dd1935439654c8b33216f0b8c3ee90b6a1c7158c83b50e180f64004678ccf10505437e33981ff0e55437618990db82920e8a86cc31d21af01f41415079a0d60bc440e8821150a2afc5ba8b2d16de16ec7b6883f107641e45b983110e960afc8648b60a1ab04cc1e350d382ea1a6a865c6690e86432a868c66b0e9e1a72867c0190871433633490cb8dd21a62864c18f0dc630966128280a18f063c3424c0f907e20ec607858aa1832e4441e4f6d8b7620fc41d823109d23db4860874b0ebe00fc08581150b1e144c862c4bf200543062dd883f107608c42748f6d2182045401f8c05218740c42c750c189d216ec28785130aae42fe24c83f2a17b1dd436350bb8b46167c5d350b9858e0c6a85bc54f101142d663684f8a143167c85050b38b2a2f42858c7410062271a857c5410fba2012856ca73147a232a855c18f1d3d42a63738b109d3f339c67686811d3e0a12853c1af171142961bd8954a147150c28550a1899e18c284fc7550f7d42766bc84e486370c6c0c582809cdb39b43f6509b9a4e275a736ce6d13ad42661bb829ea12f04642e9509582ea302a849c07b0b2a13d2848c66b0e961a6441d883d045a3d82847c4cd1195423637e8698a1170b8c4075089855a2f3a843c37705414216262841ca1070b1c3f6508193a62fac69f507f8de2201a83bc7db20ed41f672c8aa2a0f71b4c33f506f8ab641ba83cca8516de41c45834771939e1dc283bc6f7100941d602f805b0c7141ce3a2883aa0e341a42e785cd172231e441e4a6994d20152837c2e3101141b63ec8868a0d720744118b4aa0d320ec41f834f17212586399883a8953054c45388fa800b00542548411000a2582833c59f07c613ca832cacb0bbe2b226c6c07b1b19418e83182cd05862a92831caa9058e2b0a830c2bb05622a924e9c31313a5417e40e881b15c5417682e905f167e17c4598505f8bc617a4597505d96ae2cf42ef8b4aa0b707ec39650598972130c231505786c60c641d0505584123e0a829c44d08a61f0a828c09b0a45413e15e82bb150d41365b086e3157d412e099816ca093345c01f904787de1a72822c25304ae061a821c1bd0da1410610488e90e5540fe4748728a07b1bcc363503b902e204c57550398986)) (q (ReplayFast.packedGroup 6 0x26dc4de8c69116230f44688b2d09e610bc28d85930b42132c779c5dd0cba2d5a4d6c325080a2a8c04d84ad165a22c44c3852091630c946538ced23fe3e6a2d4c7dd167a1f6c5b48405047e0f5415482e305c22a8c55f809b03621b7c00c82a3116210d21e9c0b316c208fc1ea87db16d21f7459e82a907da2cb41e98b0705c60b845518abf013601ec0d882a31de613da1e9c7dd167a08fc0598b6107da2cb41f58b7507aa1f6c5b487fb0fee1ff43e787cb05522a1419284ad15460b9455f81b107a601b403e89ad031205dc1408925123e16a465c8b99041a0984151829f007e0734049836106c6005c57880d7020e0c3a4d6c6990e8624664098b6e8b532a0c5228a23123e249c5cc8d1b18e60a8c14f80a306d613cc2c985a90b422e9c5ab8b8709c6103432e85dd0a350f4e15483d2895b01ec1e9cefd09ed02ce5ba823f07aa1f6c5b487dd167a1fec3fe87cd05522a0c522919905c20b945838aa3064a026c05983d30506249448f8bd51732346c15189190cfa1b5c3528b1b095a26b400b88b723ea127c901842316ae250e271846292332dd415487db0fba2cf411f83d523320b8458382e51546026c19287cd0ffa2da405983d30506247c5cc91df19da250c68d819103822a0c511873b123226b4895ceed163526b615487db0fba2cf411f83d523320704212801f095b0aa43ed87dd167a08fc1ea919905c22c1c1728aa301360c9489582828957138c33343d38322026c1928a83148a288c036807b00ee01bc596850f095627d449989bd23fe477c150873b0cee0db44608ba711462e1c20586a9095a12cc1e9898b0a4912ae04d8a83148a288c25591ff13e226b4497867d05461a949005211902a2d2a901c5e720a148064688ddaa3ff164c41844ab91a21cd439d8031118225c4451840b0a4a231c255881508d502ce59e809b16ea2c1c19281c116d20f541548a83148a288c1408925123e249c6768bd51732346c67089430d061a0415191df05421cf439d86d70d4a0db448c801f01662e9c6d88b8723fe01bc5d183d3095614928ffc2a9016d02ce03b814b0165246619288b911762e9c48c814b04c60e9a8cccb691506291455f81b1031e1b6489c89a91366305c5cc890f20521aac15181d3080a103412280a30136466211fc27d0fb62da43fd87f70f9e1f2c154823f16ea480c17282e3157e2c1c0d89201064a0a04492891f19722f8c5cc829f06c20d8c57891ff16c2254c36c8733039e1aac12e87650f8147fe34d819d02ee0c1c18791fd82160d7a11fc7db16d21f7459e87fb0fee1ff43e582a9047e2afc0d891fd15e247fc399875516c2254c805831313522c1c5cc82e30546483e04d8aa2a3ff2afc9008b69036220f434b831116c20a0436c892519722f8c0e991ff205147f63e587fb047e2afc90087db16d206c43fb82a9150a2a0c5228a2323fa20f441d90070d2e0c441a183450b262c1c5b082811ec200fc36c8925124e2cb423c8cb918e613cc0e784f507b6098488351fd847e2afc3ed8b6905522a1439991fd06220d144a98cb316c147f611f87cb0ffa1fec3ed87f70f9e0aa4542883f23fa35ec596423f8fb62da43ee8b3d0ff61fdc3fe87cf0f9a0aa417082e5047e2c1a8fec5930e662da45428abf036248049078b610db2402c4d489b11366305c639890f20522f440e983fb23f9483e34d8cb3241b05dc904c10d061948060c4818f241108fe551809b047e4834578920f11c624b41509201016a0e64141520f954608fc13e8a8518d233b41418311107a20fc2c9920f1b3e2cb2907c5111ec24564112830ca41b0d8c189920b85422f1e5e3892ca4131a6c5b052038f9a1ff4551823f0fba2cf404d87db16d21fec1548b752402480a903cb0706c62bc2902c7cf06120c3c111835ea4071fec3e582a9050a0a0c0c483250d362c1c5b082e1031e2afa900c91f124e346c6708521016e47fe1fd840523fb005c2308b1aa3f70c24111830e847f01b403d8511165907d611f81f4a3f3069434c51f78652052c1d351f58542477c1b6837a93d313a48d785b122b2162c4f4858ea3e704cc0b551f190b2208c57251ef902e47b642c8ae4a3d729b402a50bd8cde42f28f4c015174e478a648c2d51921479e2d08d90a3cb04d405451e3895e47860958b86a3bf0a8412082a2a3bb01bc14151db8dc61faa8ecc3e92301432616390c8a3af1dd436451d58a6e130c20f51d387aa142a8e8c3ef1dcd473e02f80590872296a8e6c7551075460e1ea9182a397138433351c984e20f1a8e3c2710f8944ce0c79132a38b222c41f5133a2660a128e1c07b1b4e47065f58282a37f147c8dece790fd919060c48640a37701ec05b51b980ea228a506c009000e2834616912b140946de05c91b591d6263a8d9c1690cc1361e1608d86a36310fc1f951af89d216c428744138fb6104a8d6c4bd083946ae2e5883ea35322542ae863d12a2172c6ab519fa0d2172c8cf51a7801e004c51d91a5831e074a8d1c06300ce1adc3314cb38ebe32ca8ced0f5031e29ba1eec3dd085d18f68ce806300ce18f433351a18b8a139c287519fa0d243041a68de2a33b018c0338664a33700540088520a3330dec45b801ca32f00c44bb51558cd245528cac2c7057e2c0a8c9c7db0de2202a8c8c5931c99463e16581510749463618d9120a317142c893c48b07e5) (ReplayFast.packedGroup 6 0x4cbe99585cb1bc63414996c34310794cae41f883b068a3412994cb9106a620fa993c5130d2a0a62992c4e30aa21972991c6f5264306ec3644e218e76388298fc38510d14c7643b879326370e0c433531990fa3fd298bc13d01514c5644682730f914c4e58289ab15dd4ace6768ca718d20b0c19292e9224a204c7b292b321ae1cfe10d8b9f090a00c44e3873e9a230a7c3b28d10a35313a48d48d7c998301f49868cc109e94c465248054a61f0aac14f530d829e168c31a45a988ca16a4230530ba6120a7c15081b101362a6a984cbcf16694c1e2298d6aa5a30644968530587aa144c0a887ed13c2338403692daa6070f3428d52cd8096012402684e90a36177c534510b80f6054496680bb221622e400f5301a0121fba6ebc06700c6375a97fc3f30a254bf62ac808aa5f7156406b52f9891611d244dc2cf11354bde6c48944a5eb043c1e352f3822605b2978c2b11849478625291e0a5df19bc3ef86d0a5db17a431852eb90ea20ea974c32510612e7e1f183db173d4b9e0b58662a5cb19bc3ba86caa5c330dc205846b118d429e96f92e1047a429a971c521095e147a970c96f1741429e8538b87039e085c5d3423d835e08f4355519f911e467a96fc18d17414b760c78284a5b7026c05a52d98e124b3a65accb509ed31c603d8c70a5af1c2c40752d58cde1e2c91952d38f0e219a968c32b1ec9498e3cd866298e30f846389262a59f157440252cd8642064414352cb880a4b262ef851aa58f184429a52c584c206340e752c38db210141f0915ea58327646738c12a57f0c4c4a952bd8eee219a95dc88f1c794ae6265845ea56f16d441d52b582a202d2959c8291e194ac65d1801b07fe10d24b0c59312c14abe2ef851ea55b0f84955c5a109e54aa64448806a54f16242638728a54b1e34309886e848321bc3cf88688473090411c83a09b8319ac6e044d38946134a951cc6917a14a860a88e81253f18ec25284d0a53b0d84655529b86820a6294cc88519e54a5e2ce84f4a52b22446795293909e0a7c353851aa5230e1c183528f86420a04946c21307414a2e191814f24fd03962a180e4a5131bd4364528791663712942c25907214a0e1038387061d4a06155836d01460a820c5c18b1741435e19190d6a4ff1fb493eccd3074510062f984010a3549ee3f78e799cf236526e2c2ab06c6371293cc37b122a098a93bc0db01be04bc0565275864a01ec2d090fca4e7179c89852718e160b9a77ec07b1dfa367a4b0c9610cf9442603d9108a4df02dc936cdff054549ae2028fdaa4d31f2c40252679732267a932c8930e12203a931c18f0dca304a930c88d107911fe1ef847f085d497e3f6925d9cf2148292dc5931b2149662748512a4af0cc492ac8a71275494e1fe8b88a33317c48cc52518f9a2022234c29707520a621e7c3cf08d1493e49a82a2882330bc208524d8f9a2192925c0a30a3d49264eb8b990545491e30a8588a48b182c434524386960a62920c5dd10dd43761b390dc81f70e9407d83a0a47f11f423f84f2a47b48ec1d180fd01f213d291dc103247303fc27a52378a9a14d291acba702522e1a78fc1911e3d48ce103872aa4631b240d5922f86de0a7a916c4f1050948ae3719226a4531dd488a5227858e38fa912c6e31c7f063c71f87eaa44704fc09c830aa44318245f8489b82a20e8c4a28cd511353b660d8829f125a24c46738cb91a622f8c33e81d508721aac399825d09963b6290fc0a702dd44260c79109050948762a7921b85ca202290cc1b1039d485e028841e939b0c944e64e6380f6398c72c52158e8a1ca2909c1511b3e330431a52018dee1072636cc6d09e547fe03e91fd87c60f6c5d051a9897e163a8ccc93311a23962895c17302d6191c0988868826704cc0b743278e7a0c9c418474f832219fa3a6c74f0e9a00fa848c08705293e6e01d80390ec53bce18882989ddf1484624ceef0d5d31066208436982b06c404d84050dbe00646ed898b131e32e4475893503aa02e41cd82a48fef1c2423245a9896e108a256c40b081a2e221ccc35106a600fa11fc83d10760d441a98c1481671f6c5b487dd167a1fec3fb87fd0f960aa4542823f07aa02cc1cc8aa305ca2afc0d884ad23322d842d48b1b07d61d544d6c83d10761a6408c8c488b532cb41ea84050dbe1abc4db89bd18d230f446884f3085e146c2c984cb0c523bca256c3d5150a16a45a5919916c242441e9c81f16dd0e66059823f0fba2cf43fb82a907a62c1c04d83d5135a2cb403d84ad09ee25e44c18b9911d60a841cc80b4935b2a142d4906b15e235ec458c343068a3d8401f8499107516a67b685bb107e20ec1a18345093200fa1e9c7dd167a026c059823f07aa1f6c5b487f705522a1417085a9157e2c6c0d882a3125a31a48cc8b611ab246a41f68b4b16ae424c59640b3847e0f543ed8b690fba2cf43fd87cb05522dd40598b6107a61ccc34c88b11546026c4d682e10b522afc58d81b107da0a8c596892d00f631a427b49ad954606241ea82a9160e0c942568281165a247c1f68d1b225522c63e580b316c21fec1e987330d3206245ba827d0fb62da43e782a905ca0b8c55f8177160e06c41928281123e2e6414f836106c62bc41878307045a47f21e9cb75047e0f543ed8b690fba2cf43fb87fd0f9a0aa41e98b1b080a16a458389ad05ca2afc0d886df0d5e))) (q (q (ReplayFast.packedGroup 6 0x143c01b8dab07e61c6453e87cb0da610fc298870d149a40645ea89df0fd60b1c1688ea514a140669ae8dab07aa1a1c5388ecf150222fc024804d0cfa1a04399818f107621045d78a51111618841a090189b374d746d583d50e3229f43438a711d9e2a0445f8501150a40245d787331b354d763438dab07aa1c6453e8a711d9e2a049ae8a79038e4d9440c900915094d963f4936397da1a029aec71914fa00dc3438dab07e614fc2a8845307aa29c47678a81117e1f44033806500960124026866f14ea389436a89d919ce19f43999363150a188c40d8a6926ba1f0a9b1cecf1cce2a029b0d18108453bb67768a64a6b31d147034dab9d9e2a0434388bf0fa236aa728c5bb13f11a1e334866b1d9e2a04343806700ca012c02687550f861f2443987948d0f1c6453e866914ea19ac53c8ecf1502019c03286d30d0e1fa44ef8be30dfe297472886b7080a1aa433c8765150a21cc3e24e518cd629e47678e5115014b0e39a867ea32f0f8452e4e79863e0a0a196c32d1ec939c673c87e89ca70c941414dab8a1636ac2894e39902a29a2704c0f91bef465c2684df592ea13426e8c04b009201342d0859d14da17fc5344dbf80960124026860f0c0a29a42cc8a6c8e331c64538866b14f23c146df47199c721aec01b86750e324d646d5c67320591c666d586751c72298438c8a5d0a9639c238ccdab14ea37d471c871914f23994532854714da374449f8a810e6a474a6e8ca790cea00d401b8763088a374238cc7190e16293471c87ff07c236ac53a8df500ce01946fb87c50e661d1433e8a811362474c61e8a6d0a8e158453292c3149137de38c8e390ffe1aec3bb8797150a20ec68e47199b5629d46fa8e3900ce01946fb8a651cca101470487650eee1c647918a850f9217a44488a6c9c13019c03287c30f8e1ccc3a288911b0a38245404df79b5629d471c806700ca151c5368df71ca61f0c399874523a62a02729c06700ca1ddc38c8a8526aa1f226fbce390a8e29b46d58a7500ce0194025804d14f2394c8e98a81110a11146fb4dab8cea19bc3788daa9beb38e46fa855714ba1b5c9afc67114e937d636986751c7219c453a86d714ba152c6fa535d8e4616229adc311050d4d663e8855725fd4d564428d1c9c7338e444288791d75365e0338063009a00dc2ee865f14da365c33984769b2f1f446cb4e39a6aa2a1468e9355150a1aec41d87451c714d5631e8a6d0f96201436986bb0fa200dc67986fd0e1229d45388a5d07e6142c53083e126aa2a0441d84450e661e5c532867d10ca26a42ee895ea6ab3b148e9c5a11b093b1603380650e661cd476251a38eee29e273ec06d0175369603280631b4922f673e8a75088a29947828a71117a39927c3cce7130d39f63be8e8e9c9f2fb46ce4e3194ca18148d14b7787920e041ae49ff80ca01840d581b1149a0b8438581f093cf018c03080491d9514062808a7516ee1ba45bb86d31cfa27fc52e850114e225ec3f489d918d2279a5bbc50114ea2ddc3378e3896ef27fc52e85011cfa024c5bb87ed13b231a47278a7112f6279e7188a61009601240268037103629a427489e69c63024c031806107c238c2727ce4f1a393c761ea86969c9f1d5473e809316ee1fb44ec8ced18d2012c024804d0d2e1a641ea81891dc644f478e8a611f0e01b42848e4e9f0f012c024804d22f64d6a78ec06300c213dc036807b1e393b8e0cf86989c6313dc03680d71c612dde031806116ed39f628b806300c20124771804b009201347c385f10bd2474c5348e7d14d93b8e77187ec8d9f1f2c3674f0f9a2638e24ffc50114ea1bcc28089ff12f6474c28b806700c2118c1fd8f0f2137426c3f651d380ce018c2ee85e90cbe29b2787c06300c20124771c2a9057a2924765c0ad01b927fe2808a7500ce018c03086ed13fe118c2328a6107f60f54765898711a231a44f084f70fda01b415482bd1e1d3b2e033806300c2146c29085dd0bd2024c536865f0b2613cc63489d90fda2dde15480dd1dc51406033806116ee3b2c4eb8d1b0a02257c52e851b07f61bfc231495f9a363652280c95f0a013b2e28b87e90d42019c030804d0da61b6c6148a5c96ef17a45368049009601342f88a6900c617740338e7d0cbd14069aa8a6d0bd229c49aa8a6d1c4a275c68d89d919ce1b545bb8a4926c2474c0318061259a365428f8ecb14ba024c28092faa3a7474c34093590d42145c0c78a4d1a4e101452e870d1cd14d569aa863c96ef29c471289d71a36211428b8049009a188c9b0935d26be474c0578e2513b2339c36a804b0092013433e8733103629a468e8035006e21046be8b77068245629b0c0370a360fdc765535f8a1e4d760258049009a13a49adc81b14d14d665289357810e143a9aac88b1a394d4e13987c09aff1b940c78d7f13a53ebe1a08faea5a71f7c969535193ae2e6415180a1053e049c4ef8be30d560914256534f909617da39fc813194e31a42d084f3224a01f439f8830a69b2bc479a8aeaa69708243975343852e0a4c08a9342a69309dc1499347867a0cfc01f534584f219b414b82930d321a6c08a8499268708c401f5341915227425ddc6730e3608bc5dd8f82a67f1be4633533d8f9e0c241878119044600fa99dcc170d514ce616d82dd00454cd62739334a66f19b434e53358a82142a999c49b023200fa998c2772121) (ReplayFast.packedGroup 6 0x2a02426ca4d0fd2069436981f28d0f38c475c468584ee0a6223fc88b08fd19e60c4867e88ff11fc033806300c218f433185dd0cf21ccc3438a7d109a0aa415e8a490a92157c2aa8a6514ba29843aa874514e2071c81683e10dc2035434280931cd626a2426c68714fa19e4399863d12da29c44268a650a7a15145308a5d07c21b843f789d919ce308a426c47f109a20fc542889d14a2365e1a08f44913b1a1c53e8a710cf21ccc31e8c43113a29842a88a5d0dc21fbc4ec8ce71bc122763438a7d00ce018c23f86630bba18f468d889d0fde1b84770489d8d0e29f4033806308fe198c2ee863d1a36147c41f83110cf21ccc4ec8ce7113a0f843708c238d0a1d140e3489d93c233844ec8ced18d2289402b8a0314ba157c524809700f6367c27b828707b62e7c0c7889f01fa22e400f80ba909b38c423f806700c6198c3438a7d0cf21ccc31e884d12da227453890090bba1fbc4ec89d719ce2e6468d851b07f6308c969878725de06ac6e3496d8eaa19e2426c679109a1d54538484d8d0e29f453a8e871c6211fc03380630cc6177431e884d0aaa15445248a5d057a49ea426ca751c6211fc3438a7d0cf21ccc03380630cc6177431e8a61109a157c52e8d951f0e3672426c68714fa3a1c718847f00ce018c33185dd14921c6615e8e5b0fdd1a1e31e855314c2151c53285611492157452e867900ce018c23f86630bba3c143a28a7107c21ccc0e38e610d0519e641d847f8b6a27e21ddcb9917a5048e9af8ecf15021a1c45f8123150a48d43438a710e3229f436a8dcb0775048e3438a710e3229f436a83bb0fd227646738ecf150222fc0918a59111a4402091c68714e21c6453e86d507761fa44ec8ce71b561c6453e83bb08fe3b3c5408687117e29c436a867914c21fa4091884d14da27844d2930d12da29742a68a49059e012c024804d0e662104188881d14aa0d048e1913c92db2134536868714e21c6453e86d50cf229841dd87e913c226944ec8ce702463b3c02b8a031826367485081c704364062426c68714e21c6453e86d50cf229841dd87e913b2339c23f8ecf150222fc2a28a5d1c1636721ddcecf15020eec536888b0c790eee426847f0d0e29c438c8a7d0daa1a8433c8a611d9e2a0445f87d10f96018c030804b009200cc02687e913b2275c6738b991b2e297420f8c131b3a14dc0c48733012620ec4208eb11d8644f404882b101be0a841dd8a5906de25b2761cecf15021c6453e83410696295452c83631e753ac6188871914fa19e4530868714e21b543f489e31166048c23f8ecf15021f4c0258049009a29246cd8a5106820d2c60e8a5514b20aa47588e81150a16543078a689b370b248e14d978e3229f433c868714e21b543f489df17c600dc1fb806700c22fd6232845d07f63b0c357484d8d0e29c438c8a7d0daa1f2c23f87d10a620fec33c80670fd2277c5f186af006e0fdc030804d0d42107c76184648247177423f868714e21c6453e86d50d4219e453087d10f9601343f489d919ce048c52e8c13083e366c29841238d0e29c438c8a7d0daa1fa44ef8be3024621346cd87650d0e17747678a81117e1f2c6cb8bf51509366e3438d9b14e121362ee847f0d0e29c438c8a7d0daa1f443e586a907f6366c29841238d0e29c438c8a7d0daa1fa44f188b313be2f8c2ee847f0fa21f2c72081230d5e1aac1fd884d0a61048e343871914fa29c436a8e410e6619e4530936507b610943f489e31166277c5f185dd08fe145c3e887cb144a015c89f86a907f612bc2078531185e15342a28a4914da048c0d988cc82473b3c5408687117e2104188883b0e3229f409581230bde2a1443b8a59059e0e8a91ac733175d44fe7678a810d0e22fc399884d1b2e25b65d78a84909b3b3c5408687117e1ccc420831110761c6453e854d0a8a29245368baf111a2a1452c884d059e44fa23fc68714e21c6453e86d50cf229845128057140629943f489d913be275c6738c691a622f8c68d8c3712da29746098d9d07c210146ca821b09e613dc35486af0a4211fc0808243246925b602686a108461a1c33c803707ee019c030896d08b9440641d87331bc31d14611c1c70cfd271e4468d1492db25b438c8a7d1d9e308c540496d8d0e29c438c8a7d0daa19e45308a650fd2278c45989d918d23b3c54088bf00ae280c6f0873310820c444b68a5106820d2c52a8a5906c648f41d08217138e13cc9b28487038e406601887132201271e6f08ecf15021a1c45f873310820d2c52c831114e21c6453e86d50cf229843f489e311660d0452a83630742085c4ec8c69247a19e4530868714e20f8c7678a81117e1ccc420834114aa015c5018031138e20843a0496d9d9e2a0434388bf0e6621041888a710e3229f436a896d25e13a9610b83a092db1a1c538871914fa1b5433c8a610fd2275c68d89df17c6276463489e1144a015c50181c70cf6086c38984f309ee121c03d807d00ea29244608db10abe228c4b68a6d0b2a4b826f0c68714e21c6453e86d51b971fa44ec8ce71b5719fc6cdc673038d19e63398a791b362994752868714e21c6453e80371b560fcc9ae806700c2118c20c8a750daa0fec1ea8679136e2f8c67389df0cfa1fac6f08dca8cf31a1c538871914fa1b547678a8100ce019433c86a9150a1d9443987c69d4b366c53287d11d9e2a0434388bf26ba)) (q (ReplayFast.packedGroup 6 0x29344f68a49059223e452c833b192e48921e0c81d14aa3474026804b0092271c89e871f14fa27b452482c919c627844d289d71732276467688f914b219d4032806306760f046d48675117e23e452c83b1107d0f06026804b009244f419d88bf00ca018c0308033006e0f041b08bd305420a7c53281ab03d206240bb82851cf609ec186806d016229840788c4722f614fc97f49ed91f229646eb8a4d05be27b26ebc04d009601244e3913d0e3e29f440e88f910220ac46eb8a6119c6276467680571406063c9128281050a4d9410e807d090a495a4f6c71f14fa01340258049138e44f415888f914b2338c4eb8b9913b233b4032806300c227b40c4818f149a07a40d5829f05460d8404983c11f7e03526ebc04d009601244e3913d0e3e29f41588dd719c6275c5cc89d919da01340258049138e44f438f8a7d11f22964032806300c227b40c4818f149a07a40d5829f05460d8404983c101aa0c4445049ed80ca018c03092f1050a0c4403689ed0781375e23f8a6d1bae150c53285e90e3e29f467189d71a36156452e918709de02bc4ec8ced009a012c02489c7227a23e452c8a2514060b7c526818f25e20a1407f913501022e8c46a4dd799c6275c5cc89d919da01340258049138e44f438f8a7d11f229642808a650d6e139c75a8dd705be44cc5264dd780ca018c03080dd01be024c4508eb70541338e026804b0092271c89e871f14fa369c52487e9195b1c7c53e88f914b21b4c3718a4d05be375a4e3cd1d11f2296433a88bf138d325e33a88bf1c312f9e1f9851493ff0a8c67181d28e3f23e452c88930e3e211471d806700ca1bc43ba87c68e3f27fc38f8a6111f2296433a8be71bc229d464b8a6508fe29b42f48a5d080a156c5248e0b195a3a143ea8e5a995b211403280630096012416b83c9195a0f2a742c55b0d7600cc01b808b25fd382e03280630096012402687f90ffa0f241e58e3320a20d8419a898f227a24d41334de193fe19d447c8a590e3e29845f386bb006600dc1f985150a161f348378cef0115325e35d803707e64cd25f3c8f9112629624ffc71f14c223e452c89ff112624a47a349ff8e3e29842ab88f914b2224c83b471f9a3a27fc53a87db11f229640258049009a222477a8e1f1fea44f452686f11d1e4a64403877505c61c7c52486e500f6297464b8e0a8e3f063c23f8a6d05520b8c52491091cf6297448f8e8517321c7c53249ff8096012447c8a5910222a044448e1f1bc22114032806313fe0f241e5833b072527fe15482e1149a27fc36c8be69bc323e452c847f14da019c03287651bc22a0444987c50f8e1ccc38491d314b93ac62ad91929d1b0f8c7864e8b890e120431d4e87842a098a1cdc39b039d39ae2f691309cc30b0493a4e5b8246012c024804d10361f5c6ddc4e914d1311e23f8a6d0096012402684eb09ce29a453085e30b2a18d24fcc2cd23b523e64fc8a4d0566311c7188a7511f229f48ed89d718be36ea718c2b30db206c43558e13937e24d491748f99a3a23e47474e0b9d0a29926f0c8851e41311e6238a751a3a1d947478a7d13f2293415986e31a3a19d445f804b009201346f0913d031e489470992f09bc3207440c8a5514f20d045df4c479a3a27e452682b306de06c47908885191629f24fcc06700ca27e43b28c4714fa1c2c9aa87c69baf01940308fa4988f27e43b2847f14da0e5442287e7056e1fb44eb8b991a36311c2f488190a3648bc53c86a71bae1bd453a4c4793f21d9415b87ed13ae2e645328c4714ea1d9c53c8d1d02461d14395881d041229526ebc47f00ce01943e387c30e8a2262623c1230fc61bd491849f993f229f415b8c471b770adc1b7804b108a01241ca839108fe29b433a8123009a20444278819103a206c54085dd0bd229e452a8a69117e1d1453284eb0b1625a41048faf0e560c1c89e8775062229d436a87eb25e2277c0c48be31b76061a4fcc6bb103229e44088a81110a41ca4aec5430a6903f607e83a2914301b4141808714a12276450826288ff227423f471992ba36c2343c7e114c918f6026803709d211d4604447f93f211fc540806700c6198c31e85ff1d7118f63438a610c7a14f45328049009a019c03189f90cc618942a98a7d0aa229742aa8a490bba374438c49f98d0e29842d889f89ba3019c0328ee48d0f11fc54086871d71372e94788ca93cf1f744f34b9b80c60184019809101bd1a1e43f8686933b0adc15246879ba21a1c31e856114fa157c52e899d0da6372c53a86e90dea29c452683e109e631a44ec8b9a9b973744343863d0abe297423f8a811b96375a6e8c47f1502019c03185931ba2198a6ebc06500ce1f143998d851e2e29c26e5c6870c7a157c52e8e31080a2674369856114fa019c03180610eca3c8c35485dd136e26f45f1866318d223444ef85930a421fbc27a8093055201b406a499d88fe2a0403380651d821f1a469c06700ca1df4745468794921a1c4698e3714f9234e4ce8a85113a11fc540804b0092013435d8dd71c711a1e44e806700c6372c2ee86630d7627e43438a4913ae346c2b88b990c4e29f415e88d29b97275c68d8e8d0d0d267623f8d1c8bef22a44ce85f69b5712cc8914d99811a308e0cf829891a7289402b809b1cb2477c5e992e30256234c9a74687913a1a1a4b6c59d09e5227623f8a8110223662343c47f0d0e) (ReplayFast.packedGroup 6 0xc6c542893f150219dc0a68a751ac2220443c8a7d0daa11fc5368e410e6a29e40918d8914a229646f49365059e09dc45587d7260a1a1a6c4ca5915020c949784d6195020c6c5428ec520f6347233bc93f15020c6c5428a2500ae012c0248a03009a19dc52c88811d8a3474369867d1ac244f40c78191149a1c2c3868a7d14ba1fa41648e2107ae27646768fed102e36c452a8ba31b4a0c448ee4d61927e2a0418d8a850cee29644e3c88112d327ac48ac3351b4919de0c4814d14ea02bc18d8a8508fe29b45128057072a05444b487cf0fc21f645328a7d056a026c36a87e913ae27844f18d1b19c222cc05a8dd300da19dc528829705320bbc18881c124fe0e9c6ef823b06da24541bd840d240519de4b4847f14da24fc540831b150a1f843ec814d14ea29f436a87e913b2329c15a8a65065e35846f4867725d219f42c9930492d30c6c542814d065e24fc5408d611bd211fc53681510246015c0258049140601346eb87d71bc244f40c7819105820c946f88def0b2616942d38ba7122e377c4a28923138e25a42c58dbf0bba347c5328d8914fa461c7a38a5c9bdf0c9423f8a6d0eee37bc9744df1809601240268e389bdf27d44fb89a511660e8c1b092410c6937a623f8a6d0096012402684e709d229948088a690bbe348c2cc8e8114f9378613b89ea9baf0c6c5428d610eee0cbc091804d006e1ccc394867714a211d409184e91e5d19de18d8a85127e2a04762887914fa11fc53686770fd2278c45989d919da0b3c39d873d02a2015c501818f064a3fb46eb4ddf87460e9c11d82629baf0e8c1d38ba70476245c1314dd58eee22046d4c38110cd35866f7893f865e053453a831b150a19d423f8a6d0096012402688bf1cce21cc41d8733127e297436b867d07aa18f427384e914ca29a430e85df249a1d94792493f86362a144398675117e20ec3998e6714ea24fc0e3855714fa1b5433f493f927e0c6c54288730cea22fc41d873314ea019c0308f4d08ca39a453e83d51e6e19f249fc675117e0c6c5428e6710e620ec399806700c20134369867f0cfa071c1ea936108b90cbe33a832f117e11fc5368a6106362a14197814d14ea24fc53e82bd0daa1fbc4f08ce113be2f8c7338a790e6e019c0308d6114ba36a433f867d038e0f541ed846508ba1c341fd8a4d0d5e402c4b781c514a237cc05d862d1bd136a618d923515093586530831b150a0cbc49f8a7d246a367249fc31b150a399c49f88bd0e6635847a6432f94c20c6c5428a81065e21e47628d1d1ac31b4c38491970cf9347618d8a850cea019c03287c70eee3582197ca6108fe29b42d0814d14ea0c6c5428057140629f471289d913c231a44d2832f0e7a1cec762888114b234745d3897517a24a8268ec2cf00f23642197c47f14da053453a8e2513c226944ec8ca718d21b542d080571406474c33f867d10620f8c10c881709ea367c03c8ba7114e25d449d92a1065d271e512805714060b0419291dd1fda2e8247cc7d91da11c7e43887d90552201c38f8a59059637c238fc04b009201341a582af227918b643b8d14829b18b452e86f3138e05343168a5d06362a1405786750efa11fc091806700c200dc67c856907ee11920a6c9c714fa18b452e814d06362a1438f88f924920c6c542871f0fd9271e18d88d3150918f6285902d0a2518b64e3847f14da0c6c54287df015e19d4091806500c21df44698a7d0c5a22044398a5915020b3c3f889d913ae339c6348d1b0c7a293437a8dd50d8e3c6c1fd867f031207cc17582791a3a350e9568a609a3b32b45e24ce39ba619fa31ec9c70c5a0c6c54288d314fa220452c82cf0fe2277c65c89d918d221cc540877d029a00640e9818f14a2338c53088171026295453c82770c7a2f12671c47f255a29b2316c31b150a234c53e877d138e10940a687df0cea048c0338065006e1f1c3e286f50e66293416880190c5a1b4462b817f0fde0fcc4ef8cb903a637f44bdc31b150a11fc024804d12f6139c2748c978c3a49324bdc6750d4225ec18d8a85192e142a316c3fb00320b444e3847f14da053433a86a112f60c6c54287ef13be275c4f08cb91a62346c67081d3086e10d40c7862d07aa0f845288a6514c2139c2858279192f2f140e349c786362a143708a7d11a721e4469414d86362a143ef812303560534369877d0d91053618d8a850e3e11fc53689c714ba06ac3ef812300ce019464b86d10d920fec37a86f1149a29f40d680190fde277c4f08d3119c210dc21a84cd099e0f5c67180b902a2053452c873311021f12671ca2500ae280c04c80951711053623f8a6d0fde27646738a2500ae280c0a3814d170e25bc5d3462d8136414431680b8995b11fc53684e7259a299264bc31b0efa2a12623c83b1501271e091831b150a06ac1e0471f856a0ae415e8a59149a4c6453e43c18fbe1df46a1431b80ca01840258049009a1c7c53e89c7227a338c4ec89d719da2e6418d86d30dc61b543708cad149a29d452e8a49057a0f041408e7b0622298447c82a105460d841bb81ab14aa07b4615c17713db09ec18348f98126026c6158a6487830c6c6568a490e3e29f43708a5d0daa29d43718a4d0da6338c4eb8b990246019c03280610312389c0f681ab1bbe026c5328cf908321dd40e384628637347438f8a7d009a012c02489c7227a21141e0831b14aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252c33b8a7511a63ae233bc03514e23c4c52e854114ca1014350871f1492019c03286fd0fea19dc52c8893100e1f1c154876503621ab235dd24f137d19de01a8a710dfa3c4c52e84050e3e292400c86bb08fe29b4033806502a20b2c33b8a8510f21f1c3b286a9137a338445e467788fe29b41658151080a00642f48d27133e23844b18635017610d433b91828feb00d453886fd00ce0194025804d0fb21fd449f49698dd61f6c405494b806a0cbc538493f8f921f1c3a18794917b1aec05d80b900da026c7b48a648e3f00d4538855b065f1bf47a68eb88637279c40541c79126422a0a6c7d910fa41ba01ac31b150a071c43c832f038e0534524831b150a11fc536804b0092013401a8a810e3e44f44698d1d0e161c2453a8a4d14ba402c4d88c73117a156c6a148bd86362a140e388d314ea00d468e870914ba2a04197847f14da22f48e98a60917b0cbc026804b00921c7c89e80351a3a071c3858a4d06362a144698a75201626cc641818f0e121f6435d8675006e2f9c404806d05520a1238fc03515020cbc18d8a85038e1f640a68a4908fe29b47578d2d14c2158c2d08a5d1b0a1c7a01ac31b150a071c3ec814d1492399c01a8eaf1a5a22f45304035838e0c6c542844514ca234c53a8e67029a29240318061009200d449f8a4d0db2399405680d6806b071c18d8a85088a399c35d883b006a1f6409187d708fe0124026894b1cde20142748797192d24fe18d8a85038e1f640a68a4911f30b94768432f838e1aec399832f1b12311a01ac279006920b62a780ac806b0c6c54281c70fb21aec0a68a4900960124026913d105a21c441d883f0e660c4401a8a5920de0b8c5308b9b100e158c3698a5d07c224fc47c8a4c927f0ab40c78f53218d00d641681c70d760c6c5428871107e00d4019839504f60d52416cf4b15011c7e4698a74865f071c18d88791509071e18d8a85038e21cc1974679a4aa0cca286c5590a1d0cbe54081c7102e2954197879f0f56048c4098ec6865f0cbc18d8a8500ce0194399873523461f0a197ca7d065e0c6c54281c7110229643f489d919da329c673814d149211fc53682b70a1a20c42c985a10cee19f453083d51142144a286c31b150a071c4408a5914fa0adc19787e913b2205c52a89d71732048c188832514a21434526893f14ea1f7c3be86c90356371c7e1450d99ce0cbc0a68a4900ca018416c867903e50cbe53e831b150a048c36a86e10dc629d452e8a4d03720f020e3ca7d06362a140e386d3201234720e3ca7d06362a140e38a81065e25a452c850d149a0b343f8831b150a275c68d8b990a1a2934166804b0092013449f8a751026205453c8a690e3e20b249fc1b1127e31aa4bdc087053124fe1fd81b113ae2e6418d8a85144a015c02580491406013440a9351054629a45328093117f13ac62a482d82461f7c3c386d110ca0fec2ee860f0a36299238fc1ab037e0a7c1b092d28a1b0adc3f889d913ae339c5cc814d14920b6423f8a6d1b12019403180610cfe06240f481ab0546024c06a806d010e479c530432f88fe29b45408d89029a2924512805700960124501804d227a0ac41978a59064a1fa44ec89d719ce329c6768b991a3619fc97481910b2616842d285a70cee36c4453867d0506298446d83d500da020428680690a86299497191f4865f0c6c542804d0096012489e82b115020534524863d05be29341978e448c7b0194031803500662ddc1e5432f99ce362474c41c794fa0cbc53a831b150a309c3798a5d00ca019c3be87c50e661bd45268e670cea22fc31e89d919ce19f46ce867f07aa29840e3850b0faa25ea31ec63d0c5a296416687f08c7b012c024804d1c9644f2197c31b150a399c33a88bf00ce01843f489d913be339c5f1832f14ba20ec399867d0cfe0f540e38bf4865f0c6c5428e670fd2275c68d89d919ce19d445f883b0e6619f46ce83d514c218f465684e7080a29920a6c93f0e3e05343698d1c829b27cc188893f0e3e2a0418d8a8508fe29b40a68a75065e2f544ef8e2514fa26c44d28813102e20b453c8a551b4a29640a886350bba348a4f9c93f0e3e2a046c4831b150a053453a832f17aa277c7128a7d0fb227cc091804b009201344188677102e29543eb8277227a0abc6b04d8986363b145424d61809a012c024913d1ac20c6c542847f14da053453a832f17aa277c38f8a811c4a29f43ec86bb127e26cc4598c831352289402b8a031b4a29640a8832524ea40041d391dd050629841b0823b06da01b47b4886714ca1d94256933a9ac30c6c542814d14ea0cbc5ea89df0e3e2a047128a7d0fb224fc01a803306be0d744098381257a29e238fc32f17aa277c0a68a750e3e29f436a8d928e3f0c6c5428675117e24fc19789b31906053453a804b0092013441d883f0e660c4438f8e671ac244f41408953038e29343858f4c9ac30c6c5428d6114b2111449f8675117e20fc38f87d9065e26a45cc814d015e0d044368a55149a0d8c9854d6186362a1449f8675117e20ec41f871f06221ccc0a68a7500960124026834b227a254c52682e111f124fe1978bd513be053453a831b150a389443c8a7c8cef11fc536804b009201342d085991b762982197c14d14ea0c6c542847f14da24fc54086771ac221e44408a7d14b21b543f482cf13c622cc1978a550d0f0d8c8a0432f865e) (ReplayFast.packedGroup 6 0x140435b8d9710811ade53e847f0d6e394428b8a028a0300d45388f0514fa28943f489d71732245452c804b0092013489e85010e021ba45268a7506de06c49874a5589ce0fc2280c03514e23c1453e8a25065e048c34c818914aa245452c803514e23c1453e82c3144a1fa44ec8ced08fe0cbc02b84250a2e14042b2850314d339341404a558d6e2946420831125e1289601a8a711e0a29f436d8f0f14e9280e2b2850093ef05246ec4915865e2454449891513eb00d4538806700ca3c0a4f9c32f0d3127ae27387d6922b27ac52889f3150200cc39989f500ce019444087c5122a1ddc81d49f393ea27cc53e49f5865e27ac5288ebb069649824f5ca7d04fa27ac54089f3065e2a0401a8a7100ce0194025804d111a1f143e487010dd246343ca8a55067630ea4f9c05707aa3d3c4f9832f187d27ce2c98e5126023c2c53049eb94fa00d4538806700ca00cc3998eb91102374415887c50f923d043f8870114ea277c5268be31c55271e16183251ec9234e0bb830680af015c426c03514e2048c197869680af00d453880570dfa29f202bc03514e21ba402b8a6514ea1014369803514e21c0452682bb0fe206c461c4057806a29c437e870114fa293415d832f006a29c4091805714a219de0cf869c80af00d453886fd14fa1b4c3f789d919da0cbc28b86b70246015c53084e70d3a2f6c2894057806a29c437e8a7d0dd229d436987ef13ae2e643808a4d03620a7c1b089df17c6145c35b805714b2213475d87e1110219dc433484d865e30fc4468e1f15090cbe01a8a710e661d541974057806a29c437e8a7d0da61ba453a87ef13ae2e643808a4d03620a7c1b089df17c627649178a850fc219dc43387ab00ad19de3b286aa80af1f8423f8a6d09de2894033806500ae280c3e2886f10e6183c5408fe1256518f649a8dc889f7006465d8e7a865f2a04019c033065e20444e38a8480c31bf461a403380c218f44f88cd51da600d4538832f09f611fc5368a610b423d2c030863d13e225f44fa89a513ee22cc0cf8677149a2964530847f14da289402b8a0300660c44426829705ba29240a8899109ea13cc31d86350746097c130807908fa2e9c8f0484d97be2982019c033105b0a4c14c82dd011918f6030847f14da0cbc7a584fb14c21684019803514e220c4188863d105a29f416e8d98905b0c4423f8a6d0b4200d45388d9100da308a31ec03514e2067c149406188fe29b452c832f1e9613ec53085a1006a29c4154806110620c4414981a50c7901861548a59006a29c4032806113e233544168a7d059a2132416ca590cee18f61598a4c865f012c024804d227a0cbc31e82ab14b118f631e804d0096012489e8827055a29344168eb88c7b01340258049227a0ac453e432f91a629f440b8a55065e01340258049227a13ec530847f14da1684413898312fa320c4f892e910222964542882d10fa29346d2863d06220b8c8bb8a48865f234c53e804d0096012489e84fb14c211fc53685a1104e0cbc4f892e914b22044542887d0c7a0b8c6d0432f91a629f4026804b009244f427d8a6108fe29b42d08923065e367c27a84f3149201b41ea804d0096012489e87f5006a29c4091806300c201241718a59015a0c9406b82811006062434d494b89da1f5a197c04d0096012489e84fb14c211fc53685a11b3e234c53e803514e229242a7832e91a727ac026804b009244f423f8a6d1e9613ec53085a11022204c3f68a8514f2276465392e91062296418883811d9122ae03d82af05051fd6019809100c6018402487f491430abc73d482d8cee21f4170863c8feb2e6c41680d489f700d4538804b0092013427d8a7d1022204c40a8817150a29e45348a550fb21fd233bc03514e21c14032806113e513ee27d8677114200cc04548a188fe19dc01a8a7112960134025804909f644f45248b77102a29a4274851307da1f9c287856d083e02a462a8eb88cef19dc01a8a7103320134025804909f644f44a58a750cee00d4538806500c222ac5f3803514e20aa406682df1e2229643f5832513b233b445048ab8cee2fd415482df14b2234c6c5804d0096012427d913d08fe29b44a58a75006a29c445592e90a26143c1ea83ed0a8629743f68a650db6277c4eb84051a62346c613c42f0c5236525fac677006a29c4032806117cf1c040f944fb8cee00d453881a504f213ec5bec08713cf0b6414b44fb806a29c433b81a5129629d40918a4909f63c4446987e913ae346c5be869b0e0e279a5bec03514e213ec4a58a751e22234c52487e913ae346c1f689e794ba048c4088f2f150a1f8477644fb88fe00d453887e702462df41f684fb0ada20444f38f2e96fb00d45388677034a048c380869a96ef22ac5bb89f09157164c413881125d2205c4188a8514b2295418888ab1b492dde66a8da693e706945be48bd8fbe1f5a33bca4d0cee22f453a894b806a29c46898e42927f0dbc98748bd806a29c436e86df14fa3c4c52e4677949a19dc53e88bd14ea0aec3f589df17c624fc4a58e0c93cf1f84542494b85761fac4eb8b990362252c53287e11d71252e1fd803514e2019c030840514ba0fb422e85591b9a292249fc8d302463cb2469c04b009201342748e38917b00d4538804b009201344088a850fbe204c40a881714f229a452a87f589d21c7e13d88a48d5b05fc3eb4677949a)) (q (ReplayFast.packedGroup 6 0x1b540c8867f043a0a02778cb4910362dd2776c77d0fbe0f043638417006d3b9636a867c9dc31d143964ed7806616f42dc803e9da7021c088811321221f542874ecf845e0a625e4c03317913b364fa8ba69d8f00cc0d291f90d3612649a14ec5982e37ba761c1b1169d3b063e587cd1be53aee019860519963be41c48ba5015214e275cc89112513ade01993469d6b08c4117829a82a713d431a913501f202c40a9807f11ae23da6fbc631230a37da757c03317221caa74cc5310a7615340544e8f80660d141a182f9007e2f04238858c9d0b1e649314e6f821a3742734c0a90a6a139c04649bb827e26ea733c36f06ee2c148028aee99ff33fc89c49398806133421b41cf855a06c436c818f0d0226a44d98c171732243c64186ab0d5e0a7c151823d039e0a0414284b1024e08541cb80ff06f624e22e1c0330b86171c01f4e658bd23bda731ce5b24222dd272dc81110362d22728c2090619390e3a28e429c8f02ac0a04e438066391c41e83411c32387c82f8e4315e1391e0198e191c3e41ac7fc8e43873204642468e269c771f2c42f87289c730d8c719c2b71de1389e01987770ce640fa70fc0330b7e17041cc90c09c3300cc994883a9c1700cc44490d89bfb00cc3aa8f85135937ce01983ed22521a5c34d9013093608bc01f4df18fb23d226f7c1b10dbe1aba6f4c2e111264b5a6f0c4bd08e937660198471007e16dc074858a98671bec6194dd78f2621ba6e8c13501dd372637486c89b7f1b841f0842e9b771bb43644da581d60c326d0c4150a6129d63868a74865306c40c940fd93c622cc4ec8ca7065203f44184d9982d219926cbc60917dd364e38687c89b1709c41e54d8980661f043df827109c2378c63c88429ac730a401981e300452ede1728bb69ac312d48a14d4581362a22153c377054d350e8c68ac09a5b087c13a4d278066192c0b388e90f8934760dc81ee9a27151c2984cfd845a0c1a5ddc03308e203ac5dd803e99ef1d9c7184cc58066138c2ae92650cba0b8c17080231ace1fda65dc3e1198932b62468476992f177c3184c6d855637ea62acae7031e2a9a623c13b0715308e2c88589021a03ba60ac0390bb52fd65618a8915821a1e15a868694db2c945688a6d169d2f9e7f08b210b3a2cfa5edc203060d2f1e03d82c125692e7e08a835e9737185c5bbc78d10c92a163c7886695030aac04d807b02a22f4c6ff80b494fb2f1c5e94a79804207ca53ac02103e129c612b804894db2a6c7308afe8e7f09fc39f4a55858a29b23a7c6eb14a91b3e39c874e8d9700cc084803e8bab1b3c36545d18ba200ec2ea473f80121cfa536c6e5221129a600592de94cb002c5cf4a6185663052256c0150959297636d8f2494b30abc73148fb80b623ea52ad155220529363e990149493286c8564a25857e4afa4fac2bf1ea127ce3ab91d087a31b644b7400587a200124eac6d9229524563f08cfc909b1e0499147f5802a478a35bc7e321ed1a2e3ed89d488ff19c4821432f8ce64d2a091c78725dd02ce29e91a080c71f640594055897a107a026c68b217d012e6a280498066015201bc03319ed00d62d08c98806700dc52e803514e21bfc0198a8100c601340258049144a44f401a8a7102460aac23f8a7d0fda27646348ced065e298442683d509e6164c4f9804d00960124512913d006a29c40c4869514d111fe01989f4863723ac4c1403380c601340258049144a44f401a8a7108fe29b40918033064a1ccc53a86990d2e2984033c18907aa1684636805680c701340258049144a44f40318067055e2922033c063055200d4538803714ba019c53e87030ac60c6a031c04d00960124512913d006a29c401b8a5d00ce29f47898a610e06296423f8a6d0246018c1718a4900f6299454080330b421ccc34c869703120f5485a8e7a80cb0cec41f4063806a29c401b8a5d00ce29f43818a5900ca018c35b8a81111238cc19d83ca8d6f01340258049144a44f401a8a71006e29747898a610e06048c01986b70e66260c34c8c83031239ec3fa8a48865f0cbc53a4067806a29c401b8a5d122a29343838a5900ce2954540406780661ccc01a8a71006e2974383806700ca1f244408eb8922b24545328a8108fe29b4019873314ea29842d0803514e2048c34b83d51e1601340258049144a420c89e4a75806e297401a8a710246342a532c91514b229560338065065e22343e44a25806a29c401b8a5d0dfe00d45388123033e27ca501c06d052927d64fa8a808d6f00cc399803714ba00d453881230d2e1adc1f68a6093eb00d48774915806a29c401b86ff14b91ade01a8a7108fe29b409180330b421ccc78e84f28a030c9402bc2ab050100de01b8a7d065e27d443c8a24806f1404197891508fe019c03287e7006e1b4c35b88990f9100de2808a811406299448a8a590fd228944eb8b99006e109402b8a55065e00d4538806700ca012c024804d14f21f0c38086e9149a29d420f82cd03620a8c0498c551c7129e651285011d9928962808eba940714045408eb9065e00d4538806700ca1adc3f489df17c6391c3e186e914ea101435786b70fd2277c5f1803514e2019419780671c8e1f0c3808a4d0dd206c453a46b7865e019c03286d30db6358c3e14501865e015c1ea803514e23c1453e8501150a2ebc76b85931ca23c345304501806a29c4782832f084a) (ReplayFast.packedGroup 6 0x2dcc5ba8b2d26fe2d5a9c3d3730dfe0fc424586e90e021a4c336827b00a64e1c2c6537d8fd22d9235fc6ff0c261e0c9be86bea6e709ec02983d507ee0d641fa803b007a124419786f30e1a4e743e8936b26e617f42638583272a06a40bb8d19061a0cd49cc539584f60bc402993ad10824e549cd53ad84f60bdc9c253ab90322daa9d2c9e31166206442c8b0115a6400454e53a1a7422b629b9c35926d61b4c1ea83f700760fd4379870d273a1f4419793730b1a0c149d5818927064e929d5c27b2753014c9c253a790222d9a9cbd39716e94dae309878326d54e76197858f0b120be4306861327394e965b8936516bd4e8e40c8b5aa73f2d9455b939f16b14e865b98abf16c24e7e0c79364a73b09ec178884127361f946c79394a7374e0c9c8539984ea22643e2539796e62afc5b0903324562b629cac05300a20a640468c9107214e4e3829384a7232d7c5218a7f16ce2af40e78ad6a71f2dd459d85e916a94de69bc8b32a71b2d3c2f48b34a71719c45f953898ece3c8a9c3c305270b06fc0c35383902224629c0cb5725562cb29bfc5a11e194df6349866d04f6014c27587d70b12162c3f1846d060a0fc40c38707037d4dee59c85e916a51af635e8186a6f317a45a653778b422d329bac29305320b640465373a6e211b482053718b1a0be4420536f90262daa9b6c2c3228d1afe349866d04f60fc424584910b1a132418284210d7e061a67dc7df19f54dae2c484e907ee0fd4248843f09914da61a2803ea6cf11cc1975361889a4d7e24883f0a6bb1f8c29b535581d60454186535197c20a7a9a7c03f08e23c4a9a5c2770e561d1c4748da59d6e36929a4c13b026a0c3a9a3c25507214d1609a80aca687063c15f81d2a67b225c6cc49b58daa26d435551ab834a0b4c14d4951911e46ac4a84ceb859233aa0a3c1470c6a04a405c5339835e4cce3b586aaa397225c8e5532f84e61bd40f8529b84ee4a6a618c1b113be2f8c35584b113ae2e649a882a3053e0914207812718614cae27491a92006163a63dc51300da31ea994c7c50f7e091c10f870104e94c8e3e591271e254c6601f9197234134760cb8d1c9a8f138c6a3530b8f0e21ba982c7d3052d4c06337878719f14bfe0cc8c0aa5df0f5477f52e1a012150c9ab40e5810e03928f9c41923e54b5e30c92d6a5bf21cc88152d78c2e0122821c66920854b3633486ed1be54afe0768048987f30fc41f834f196536ce3c28db29b4314fc6d052b5923a377a956c5112026022a944c77d25114a8619283a2a51b3a7c4ec527598f2210a931c24b0f89471641d90d923894986263813f223b096402442619fda09840eb414b829644723c0c77f0f02012292ec7c70f7e08ac13a48ff91fe230292ac77d110221aa922c11102d5490645b801e89a710d42698438a46b1e344375231807e0fbc28552039632204c58a4c8d85a2006464651f38df617528f3c4b70839478e2aa85c30a1d4786013856501b5196e01380db01aa196c2b24dd98c0237628eec77b04d21f0a8e9ce73013639ec52c85a10b46167c5e3819124ad392e36a8e4aa3a3126c44491d1078e0f0c08982e3007e08941858f95025a16d407851d1893608ac01f91c3821a09ec18443dda47e0f7252ec76714b9468e92e87e8a343020c14a45398682346414a80831a0914ce2998538a33f1ee43d58232a32f0d241a3803ea30716546c8514ba296162a8aac4e91afa452e2c480eb08e200fa89fc893125144ce3ee85411e0123261a188c8a26321d46655129857a0adc5465123953a0b3c580511b8cce47cc32e51099042207c57151039af6436487b51018aae1c247a650f7907a20ec2e68398a1df20fc41d90d98eb60e62842c6c9210a1b32863c783009142b644087cd215a1e143c18049070a4912860c02308b942d61028048a15b1f349268867027e182483dc3830091402627384e9165e40244118ae0a0e31f346d950698faa066c1a88298a0ab1e4c4335019a0aa0d441a99018a0ab1f5414c904909fe32cc4205051826e03c2824c7d501120a62823c339066e00fa821c6ed00954106420903f868a0d0c01f502d907e20ec1a28cb2a0331f4401f8cb3208d40262739009167a13a440d8b2ea013139c8048b3b202b21cc7fb8d7b20230d0c7874bb397660a7a804c4e709d220545974ff790e63d2a7a7c88b1e9d3a9610e8ea49fdb08649464fe181e200fc09b83431f7f07f41834faf85520a5c8304f879f0e2ad436e8b589f0f1b543718ab69f072d7c3718abc806700cc9994f6d80664ce27b0c03326793d4e01993429ea300cc9a44f4f80664cba7a5c03326553d2601993449e8f00cc8cf423f806608fa458c03311610e660198398996700cc659474d80661d327a2c03321813d060199070935b00cc4d64c0f8066303a79dc03322353cde0198f6c9e5b00cc86c4d5580663552790c03320913c7601990689e3700cc8204f1780664152789c033207d3c460198ff69e1f00cc7b04d178066345a6f1c0331bc53c160198f8291d300cc4744e9180663a426bdc0331af535b60198d6c9a0b00cc6824ca9806632a26acc0331ab12546019895098f300cc63c4d5b8066356a5e0c033178130360198c0c804700cc0114025806600925d2c033174900fe019803e976300cc5d84b9180662e425e1c03317853c0e14082850d0203fc24288c09deb))) (q (q (ReplayFast.packedGroup 6 0x5134a0e86890416366437e885e9b3315dc431872890bf5134a0e86930d12082c24b859307aa1b4c42f85b70b6216d401f8d6b260e115422786ed0e0e36642bd8df983fe1cba6ccc03f27960d846cc8df9027604c41c282e901ba50dca198f752897205c1d84df9a7963fea6ccd44b071636648cb83af1bf1512e098861f10aa199242fc20b289a507434493cb28960fb428485030b763b5c42f9463287e0e147fd543f86c20e2c623943f0262035c0f380d8a8c75134a0e868927960d8401387770e521cac239821f27de1f14440943f05d2311c06d485f84165134a258ed709d2187c42f90dea8c30e14024545f821a16442398048a8bb0aec8a34d5991123562a2dcb57165a2b645839213154551662db803ea8af1834024545587621fa44ec8c69102e13cc595545390322cb27bacaed15aa0c7c7ba545196563c345b84f7596522aec54f8ad500f60b147ba544f822e046414c541b80a2506aa26c20b284e512ea0e820b28931bfc6b55447a80646341d8cf0d15bd0ebe1d783b10cc9511640e8b2ca88721dc6ac4d9991063662a0ec20b1ace5074a20c5bb28193fee0ff80490ce63fea9e7d18d279e2b845458aed13ae0af41dd543fa87e2bbc5aa8b0516e22b5c5508313113550fe40b8ae515b62a2c5768ac1064a226aa1ec31f06322b0aa0ec20b283a50ee24b877707ee50e686f8ed6a86f418c80d8b02a86b451c553543396ce2dc48a38abca863205c576542f902e2b9aa16c49707e550ae8cb8294a4c7096493154299126471aa0ec20b283a509e2dd93baa84b035c173542391021e0c8e3542180a204dca0fd0030b2150766b3820aa837014c1c95419911242da9f3c27127cd505e5918f0d16b926c64d88bd518e6277c3f484f316515056086813701dd45468a88343068a0bdc01f848b0e5d504e75b8298a8231ca439687d1060a163aa07c4e90b12162c89386bf277950369e6940b95e2205c5ba496796e62c6c55f8ad916d22cf4551840512ce33aa8afcb1515722d8c59b915f1539502640b8ae8a69b2ba49a68aa6a80f122c1f85405a21a2bbaa01caed280320745b95309a6122aba9ffd1970531457e202915e940b000450253fda31a2bc29fdc81916014fe662a8ac0a7ef0ac456c53f5887e10729f9cb6d0ece2d9a9f8c2d905294fbe227849109c94fb668d881927d72c549dad3b516c54fa65bc82ab16051fce3f987d6875722349f383ab10854f9e44687c4a7934f2440e881915d54f26578882116dd4eee81d8aef10422db29b8c44f09220fe2703c43f07e9082e1058e0727c601249dd9370a6ef2bf41928acea6e34dc41058e0727c601241c3932b05f221049ea53718416381c9f1804904a2096427493710cda1a4c1f683ef0e56400c995858926ee042c420804904a219b412c872b27ce4f22294c52908394f9e125825910b617fc9f2c4e50f894f8e09f81371af94dc69b893bb8ce64f2a9b8c04f1c0e13a499580ef0d7e00ec9de83f29c0f082c70393710cda1a4c9f1804901da04fc2c6900308e24eea9f1c27b04aa4f861018186a7bf0e1c9edc38900914dc6703820b07ee0d641fa803d26e204fc0248387040600dc13d93d91a324f6c0c3870d03514f7689487eaa7b71f4442082f90b1d4f6619793d4a7af34649ea5371865e4dc42c680ed00920e1c9ead383278d4f4e55f89f9160d381e70387d10d120fdc1ac803b277f430c2c44e0784164efc37f8e06a7a34f349bf53cfa31a4ebc57653cda04a207457753cb84b2094439553c1957e2dcc56c82c7157e2da48a38b729c0f082c9df844f07ee0d649d9803b009203bc12c858d0e524f042c784eb0c46381c9e4d025278f4e1c5ba53c5912e1f129e1d3ab16e54f06077858d0092092c12c885b0f894efe1fa83f10cda1a4c01d848b26ef4ddc9d9c13f026e16329bbc049006e03bc128858f0faa061a35fc10901dd082e02886bf00a6082c1c951a9967a2da46818b1a84174ddc27486bf00a601443098b8f0b1246a423684c101de00e4084820b27664ef6229850ea7670fcc34993b28d5b1f7c35686d0a76719b438086e9270a1f3c432888107154dde9bb93b308da4eee37f83f0a77332d43f453b781b6037408780909d873b0c5594f0989d63c229d9c6bf00a601449d98392a76b365459b53b3a6ee1a4c33686bf00a601443098ea10b1203bc3ea803b00720fc421f844f0dda1c1c264878d04164e129bbc6bf00a601441fb8359007603bc75083929d8b4ddc5914ea18c26163235fc05304f61afc8d483051d4219b434987010dd24e12750c6bf23520be442084e907aa1b4c75087090e161bc41f9848b065e4dac2c4860d270e2c6c55f8b6f16ea2d8459e8b69080a40ac76289a8a763014c0288390a73b1a048158ad3272b063c55c4ea18d7e46a417c884107aa1b4c750939d097e0cbc9ca53afa0c21faa9c3c811270d4eb616a9090a73b1afc8d482f91d4213a4369858908e60f544209395a05e4e0c9c3c81916d940be5b98b750fd22fb48174ea1a35203ac27480510c264dac23684bd096a0fcc22984550e1a3c24750937390fe1972750c03f070205bc2878ea11d9645640cd8f508d7f1afc38486fd07e91afe029805107aa1b4c9b986ff0dd20fc4245832f0d7e4e1c2ee860d0bfa4e546ad8390a737418c3f85395a6fe4e9c9c18b7116322cec52e8b6ca6ff) (ReplayFast.packedGroup 6 0xc4434986890da6356c3cf888b204e1cac245940704460e642748f21021604542c5917b28064e6c4eb89e31a3622cc8c68add15ca2ba45788ac115b654342a18a8b06de4002a86c5dd1b2a2b829a6d18d269a4ebaa63d4c70fdd542e0938b8694bb17a452e55098f760f22a83c55526ad5416077858caa071d9c792550196da2d449558b26a69b316c9a654ff8f9a4572a7ecaef15ca168456f4135827a04d2a7dd37b16e504d609a858ca9f3207456f54f7903a204457754f58c0216340968662a9e7021428754f1810a478a953c473254d537e85a94dea9df42d40c354ed95ca17a457054eb95b20b0c58354e984520d72a73cadf29cb205c59554e390a25032a70c4730bfa1622a6fc72b14e2061aa6ecaf5160a4aac57d4851975e2142a6dc58b0b1e184c80154d9804a0bac0f454d7966a396454d54d596422b346da8a9690a3491c42854d396ce2ceca68ca171631533e39281ff0b1a03a401f54cd902e2b82a65c81715ba2ba450b8ae0a48f1854028820b04821f34923858b0916400c3bb943aa9931ddc4354ecd9d9a2e1a7e9c10b1fa5531e4ef8be31bdd530617480d4a97f09e417454bb880a37baa4ec10701dd214610588510f9a4eec952949c90af2c9458e8d95161121469dd8b8f10ae214442e948aa5eb045497a4851971e52ec428948a90af4eec5c794bf10ae5302a62c07b2771530e83a8a6aa9832e3c10594b910dd52fe5c7820b2972219aa5ecb310b422c72a5dcb8f041621aca5cc78f009123fe47f8192a96f4ee40808f0ca96b11fc02454b3836652c605084aca38347043f5485790ae522a6a2cd45159152be1b18af4a95b2bdc72c8a8ca957208454e54a98f2611faa53c5a1169d529639482530e5d528e40e8ae6a9432074574549f959e0ac4141549d80921e3ca45549b832a061aa4cd2fb01b60b7c0b754798f1e07ec395530b8fbe4c2aa3bc86f218616229e8c1a10525430e26090028d8351e43609477292e4f445da870d0076122c861947ea92f1f44274907306b2409a9e8d47918c6114c360947720e6356c420879f27a20fa48bd8399022a437c1aa53cfa31a4f3ca41c36f15b54f461ac8e968d8351e41ea86d30d821f442748d6707ea0d64394872f204e1ddc3bc90b527a21804a4146c18d825032a45c673216a1caa6fcc6731bf150ee07490df007d34b62c494890b1d318e89387110eea22b2360d479287651e43bb820b171e522c22786c1110221ac3e2861504d60122360d48b0e1a113c22994790eee1b043e587290e5611c41ac850f18c6214c3e282471a59318e2c590df0d951b06a3c877718c61f4c3604c6398c651e2a4ac6bf0531522e105947929161b4ca3f85dd0c1e5244a325493902e2dc2a48c7e913ae346ca468817291f2b745708d9515d1523659d8b671b2a2c62a45c6f30cde4b4c8939026a8f351e49e4548982721afaa43c81d15d952165b7881316e9520e229844f0cb9520657393f90d0151fe89383f3092e1622a3ecaef06d22c12a3dc18f15ad51e69dd8baf28ef16ec6b3547584d61f12a39c615009151c62d88d66a8df2bbc5b88abd160a0aec1b19432830b061402481810f0a219c3dc825aa8db2d745918ec51e1951ae1b18afc97eb2fd456642f58bfa1322105c2f50416125ca34c6fd0e120fcaa33c7e30a6150861588acea83f0804397521799ee2c0a17ac20b092e0bd45dac7010e1a0fca1c6cb370bd22d42180c7e31da90bd610583010b762ed476b838d28421a4c17a833704e208cc10093d485eb082c18085bb071a508434986e907da1a242d88bb51dae13a4983889928ce485c1c887e500a203b409f82f5283d504e9e187e913be34c440c915ea42f504c90b8390a8cf014c9f79262a843082c18085bb176a3b5c284838d092e0f5436983f30de650841be837f1f120bc49c88ffb27864e5c9d793a313b2339c9ce54218416125c1f986f3089e46c45da83010b7616c42749307071a226493194130fca0e4409f9421289b19cc76a42f584021f5c39587a305e9504e1c8813b027e14ca7c4c19b1b312ed67c4870104160c041c68f890d123b5c5da838d04164c1c18083891f120fb401385b1070216f40b78509092e1a4c6cc82e901be504c2dd926b0dd20d841ea86d3275e277c4eb8d311732457c409941d96762b5c1338aa0a82713a43f0860f015214d27c4c20b060216c41c683810b7a0e240b783871dae16ec2849307092e0d841ea91b107e611547849413045a08843868f8904ee0a5418682ef268a4beaa09c38907020e1c1b08d991f112486309878d12413e2617886d30de61c349c882e901be3fec7c4526b96d6204c5b84bb584022ed27c4d43726de1fa44ec8ce7273a2d648a38ab49e13183c7844d9984ee504a42fcf0d1f1111a65e083431e750c0610594491acd0bd618082f504650e4e42a87d6871b082c24b941d0d121a4ca2693cb10be4c1c6cc86eb0e0a1c0c8bc802709d216c4284838d072604ec098838f08d2035c8c68ae5154e2bc45608add15d22b8454581b10bd249aa6ccd41d0416366427494489b33217ca26941d0d124f2c6cc9441827e0e4a983c503260d366642f944d283a1a249e5820b28823662a32d43116e1518e40b910ca88f46347bad02515dd11a630f87cf08d136662c983d50da635ac983843f0dda1c1c1c9813b0a66511c3f2861e90bf)) (q (ReplayFast.packedGroup 6 0x188c174950f01be4e649d593af13be4e945f189671c222b4c5938d9b15394e669cc8b72a73f11fc34486930e02491c9ea539995b22cb46cd8aa2a48f1b0409a827b0fae491c9cc86130bfe214c9f7951ca73309ec2c49395200607f49d453958b12162c245937d81d600fa603c36f160111fe360820b08fe301c96a937184f60824994c0491f7703b41874c638de61bd463146bd8686210223fc1350d82141c37486f30dea0fd41f9932b007a06a413d867108fe21043eb82ff0d7911fe09a86e90de651fc23f93d49c1f4d9433e87351b1d381e5b58b5b15a6324455c447f8de6449c3ef936b0efa183c9fa847f179134063388ed49363130c26386d08ff709ec33893e1037a01221acc1fd030d04d61ac84e9299604d22c1ca83148a2d8455f81cf15b10d6637e813589d613a4360850707aa1b4c3fd83f707ea4dc41ac8e07007600f423c845308aa0244680858310762104188833b175e525c3868f4f0f3e06a49d08e0f20c61fa44ec89d713c2339c68d8ce1134a26c407681350b1a177409994c301ae28149d293a32a42259ca9193650cfa52dc9dc919b0a36147c10d806908162e824d8c4e91c1e02440b789b09c1f4eac9d049b1a74226c440c8ad2936313a427587e913be2f8c4ec8c6913ae4e7c70784c91362024c06b93a32a424bc46da818f150d383e3ea87d127c206ac9d192f11c224e522c1c4e90ff60d64360832f04161b042c193d49b1f51ec55e45838faa1f34120858318062f22680c4e90ff61bcc1fa4c91831e4bc252ecd0114211fee36087fb08a613a4a0384eb0aca3d3c105832f14b9277644b89dc94bb13ac27485652a524f524b3c36f15fd1fee37484e90ff61bfca0386c1065e4f5427486ff07e21244a0386930faa1f343e886c10416491c99482411102184ca8e47fb8d823d3c27584e90d82210419d883b0a0e1bfc1f8803b01221244a03869307aa1b4c1978baf0e021e7c01387fb0bba04cc4b380d7012626c44eb939b26fa2c5c59c8b732a062daa4d8c5dd1a36147c59b88191679259ea0989668ff7009c27584e90622024421087d50fa2163426480ed27c205bc0d580ad01ae50dc27584e912ce4f0c9cd8e0f13b2277c6348d3117c653548af8a5d1c22054454d47f984120c3a283c6c1041609dc4d88507092e142476b8eb71f763662283c9b109d21b0413b8c910ff6141c40187f91b1e0a5a3fdcc910d8226c468c84e90ff6082c287952f28fe449c9ec84e922ba09dc3ec86130fae1f640c247fb84ee1a2434983ef0fae1fec7a84c918d8234644d884e91922114c2839469224e0fcca3f803d09224f5ca9684e922ba346413b86712a1e1f5c45e856d0d72188c02993ad2732279e0cb89e6a75b09dc19a93acaa5b09dc388832f032e1c444f3856d0c1e4f529ebc20b13621b0464884530a0e51a489393d6a8d31a4c1f78d98992326c4274850f0112082c3608d1919221ba4a34912704ee19c419788bd27a9324636089b109d2082c68c93570a1e0224a988c9109160fa4012871122ba54b4197936b27a9324613b8c90aa6309dc344869307de3c8475b8fbeaa5f0224a34c27728d154b613b81970092080c0db8269060e0a3c0f4546987d2324675b8fbf007d26c6360820b1362359ca348d6a936326c42298c9107e9543e275950f0b114f5e197952927ad54ae02981beaa5317fc12087cd0b1126c664883f50e1226c2a92c5a1164d529e4088b5e93631b0468c820b294e0cbc4d893d4aa3b01249f0904504921f124d8cc9104161b04a5386d307aa3464a92937104ee4dac923951d0b1226c40c495290f9606124d8d46d0d024d944d88b2916e216845a9552980921e1413b93e104921f14a93c8530fad51b6a368b5eaa4b32443608d1926e2082ca53937327b1548e59a8aaf15ee33dc59b5521964a2ab457a8cf7164d547e07686010b194f869f0804899231a4c360820b294e346413b86ff07e200ec648932927b1383e40c8b6b16020dbc93f4c9184ee0cd46488e0ea653491c37f83f109221a4c34486c1041654743eb858910ba184c42987c5265201241248186aa3b1f3412086130b06300c02453738bfe4dcaa71c777269d51a6349827707d63adca3454a784ee122c1ac8eb70d2651a61838cc91b3207f436553bf945a294c5738aa7039e2ba2360c6c129c613a4a53870928d2449c01d8497277d546e2748d2d0a1d54662748d2d2656400ca8bc0510d7d544e48f950d97322722a71c6c1294e532e38483f4a97b063c79854a78dfa1b0287dd4bd16752146a538b668d831b0442890fb0b765122a2ac9c915594c1e13c8298a1f75434a0690fb28c927260d889c8a1f7082c42893070d82538ca2a83ed2a223b5c28485bd092e1a4c34483d50da61c043f490fb13be2f8ca8b87652a26532ca69551384e222041e383c32a2654540ae82ecaa2f22048e3886b09724fbaa8ac785218d544e9ff82d50f9e412c12050fba8de1fa44ef8be31a62532ca89881715ba2a9c5748ac115b62b8420289c721f610d2a89c299297e0a6aa88c7e11e123e74262841ea997088ca6587650e5640eaa2ac3d50da651942c99454a9c7214436085b12891214642894e32791297657b8aff14ba2bca613cb2d0fd2275c68d89df1a622cf47868405184d543e29587d6a9c7538ca86c6e90d81538e360885129c61c0441d88410dfe) (ReplayFast.packedGroup 6 0x5164113822d26920e1c1c48cbf00914d2618387cf048114be09a93490a5e19ac34e8e1308d14e96238832e9c2719ac3cf8a5182ee1caa234c469107514be3369349026a1b4c34e81892a5214bc56c8b73033a2f04528452fa69204d434e95291ab61c04369852f16ca2dac55d8b0315aa46545fbc1b11c263cd2297c701026a4d2434e952902ee3d3c6ad86ff004e1b4c13d819d02ea2f0441d88410f6e1e7c3dc8311068a00fc24e846d2a560d8417c952d027e16043118bf70a5614bc174850b276e4e949ee552d8b1613ac9cd93ed93ae0e369f68819071954ae13d830f04b64afaa94cd19034e2f02a93ccd51c29549676b8512aa4713a476b851325fa142aa88d4592783198c22b866094db29b45b35349826a1c049ea93490cd619dc33595032466012407687f906c24f029a4d34927aa04d4a88531985aa4c62a88c66b2466540c6b8872f0b0a012409f87f8a6934f5433586ff0e0204d436995110cee19aca81923300921a74076866b031205dc397819d08e200fca91827b0ff24d548aa934906fe04c48e484faaa4705dc0ce803f2a4309ec08c830caa234f5433581350cee54449ea54d38e561d94a69551d8faa0c3aa69c9df17c62044a6952338ef648caa2cc5b328b154469d386d30fd2275c5cc8701026a19aca81869d20c206240bb88110e562af456b877b03624bc4024829f062203b41b0830aaa1f015429d550388e61de439454d58b62142aa60c2d115414db62858513010e15b2646d1fb1dad30561168ed68d8300f460a44fb96ca2ca455d8b1715aa2a7c15681b109f515d655c81b119190fe65b38abd16e22c149b68ad6841708b41af4135889e082c09a84970dd65352105c20b089e15d41fc930b0fbe21bc86187911bae04d4a6086c11ace13a4631d2bf0b210fe609a8c630b76113c24b94c10de60fe2631c44f2982318c9ea54df90222dc2a60c6e9089d2ed65208a7b16ca2aec0e78b5c889f04d424b844f176a0fdaa25cb03064a2b52a24c7dd0a75508e1bb9206a75f2bac40c8af0a393009ca60515fa39200fa751d44b28a1373675b82771059344e3ee8d129a07194c1e34bb5889e512409a469383622ab2344d2b313b1141e5b58f0d164d0bd626d82f4889f15d4105844f2a061f6412044559b3209dc1108ea2889f540c105857504821f3c3e581350a06125c34491b11e1216ec2d88ed70a1216f41ea86d30d82141c1f98bb51ec21154227857f01da4d14a0f869302de035ca1b81fd060e0c44116926b1c0e061c0d58dcc8d27491ca1180488d1304d42dd850707da16c410595030a06544436086930d123b5c28485bd0aea125c1ea86d304821c043e78f61004e4d142bf80ed283e537c0b780d703fa061c0d58d03275e49aa681c9df1a622f8c8af881316762c646818b66a9bf07f4a6f5503826a16ec10586c127aa3b5c10086732a0554368238966aa073b5c397857f28e9537e13890470465536e4098b00a9ab1bdc1f94d5591123552a65c81715c9485e5ae92171575525ea8689d6a92b0d0c5fe504581ae0bba2bac13504161b0424b85791ec215d4a3d83f704f64112a3dc5791dae51d613d91faa8d72244a7a546984ee1f5aa09d52516a14fd6183824707854f6658a8ab915a62c9c6388a9ca7871f3c18353b59c5a5252646cb151572323454e519f8466467c3dd8662a0ab1f7c82a539fa8d62b9a9c9cac7031e2ab29b5cad3164e2c045a88bc7153937363f489d913ae339c5cc8e0f1666373454c52bd93ae346ca464ea39d6e0c1a74dc36f160537ae58a8e9b276933f64098ad297b70adc15d8aa888ff12e426387c4826b11fc09a86c1041633f45ed8deb0b12162c9ca82fd20060bfc9c58343045a014c751947f0e1e4e143e5947727a93a8e34493929bd711fc6f586c1026a33f4862915d08fe3a8c3098fbf0091411634487d69f7f1f6443c89ae9d932cdc52c8a9c9d4733f49ea4bdb99fa04d4360820b10822f6c9ca827b1f7d2f6e862915d27aa184c13d8bdb009133f609a86c119fa3a8c2c4858b22960bf4076822d08e619cca6f4ea38d82082c4f64cfd8d82082c4b348b190f24af223fc47f0d82082c45889ed865e16143fc47278fa61614393496784f63b223fcc27b0ff122c623f86c1026a452c100858b01da1624239820b13da0bf411686731e2e4114024447f88fe33f44b381350d82141c10586d326d61774862858f22ba4e7c751870d07ea210465488b105fe3d3c3cf87b927de012430693d927861fa49f689d6a7b32dcca7593d8a7df06dc12d53d98fd6275c68d89df17c62c6c5b48a23150617743118b3d2352127c9ebcf6b2753461c5f44ea3a73e1b0467e89670a0e1b4c42083d506764e849d5939b13b2339c40c8b5b15a63a8c55c539f99fa4f529b5c47f0d8209ec4b3813505e2141c10583d50da651fc9ca870d03fa0c1c18883432722204c7034cfd92ce04d4360820b29b603b467e870d224e4dac02487852733080c0db826904b533f6360813512ce11fc283820b0e22113c67e8baf29b603ac13d8bc90f0a080c183924706be099412d87c50302549a923c785110251d267ec6c104f604d41059477272a1f2c0fe8cfd248d259e23f81350d82141c36986890d2609ec38086ff004e491c9cf8d5b1e9e21041888343068a3c849ca8133280e02442c7915d05fe061c0d5952b04f6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c44ab7840f0da61fac4ef8be309c6556c408957716093c0e75b82771d170c24726c30701d655aa207cfa10da61fac1ca89df17c655a44ec8ce71a1a138caad8217902246e456b90b9228d063618f885f0e221774ab2821726b206349c684eb2ac652820c6c5dd26b2063455985e9155e13acab1881d154d063636982bb0fd606342078c2f9ab62bd2207c36f228d0da64f089a513b2339c0a88e8b0c7611f4772418d93c622cc4f089a526b21d140c6805f00b601745358d5b0c76295c2c98e4d074d063636989df17c655d4ab489d919ce4d643a284251e06063489c83db06d255e42f485ed0bde2334617840f108e1aa21b4c9d919ce0f444ef8be32ad234344f188b3197231a48dc8ea52abe0da45664f03a6b23c0aabccd5b15f53c0e3698f0323db20748f6436986c20da457282771a3223245e04217842e4e9aaadc747026a559a10bc2170be7204455e42178da61fa42f995650576085a99ec4d10c75085e36989df13b2339c65c881114fe2cac5aa8f0307a2063410b92189e07277c5f195752ad227646738d0d18d217b4aad45f38da61fa418f871109c655942ee885f0da627644ef8ce719722f8c2278f032ace4cf440895752aee2c1485c82cd0be555de3698e2b238d55d60d7876f0d5542e61b0947d1d6e259a2f9c9df17c655a44ec8ce71a1a278c4598c690bba558485c8b3b0be62cac59d95730bea48f4465556193c622cc4ec8ce72ac155ce59583e328a255c6243867ca67b138cab782cd05a2295c99e8a46aadf017402c86d32adb06c40ea51c789c6225cab68749238d55b601f81672a2155ae100803eaacf1d1c23885b309393c0e36989df17c655a44ec8ce71a1a32e4ab3881115ae3c0c5955569802a004c3575567949e0b1c8ce55658bba0c7c42f86d316b22ad43f489d71732529c9ac937909d6558c5738d5b13922bf2ab1c7452aba08041a1867304f6259ca819233061a04dc024555d9782452a9acc5b526b14cf62af933ca23311c424e50b98a8a557242fc31f0da642e440c911910be4f542dd91030f56207468c8aeaa9ab13a42a894d4889f1b4c1ea8e89089d217e55c8b6316b6287451f8a7704fa2c9c3f489d913ae27844f18ce718be269445993d5104e47146ad8b5116020b3440e930d180e213c3b6876f10be558486d485f87c6167c42f50db974e19e486d8b86a233206455c8b63063e2d6c50e8a3f14ee42e438884250da61fa44ef89e113c632e45f193d517aa31cc45991c51ab62d4458085e90bda17bc1668b372ac62c9caaf88470d5606bc88c55638b76440c8c087ab089d446688c95619d4a0f42aafc2cd0bde17b41b8955b119a0f440c68217043a22ec0eb8991003955764eb8b9913be2f8c0d886af054a0fec0498532aab717bc88c535b87c61cec33e51c58b6a222c8e250b9863e1b4c9ea8827103229dc51f8a1d16b62b4c55c922b031e0b1c39987eb026a27646738ced0d024d6c2428b2723722c044469557041a42e45e08aeb2ab30cec4215557858e1d044e288c500fa0a12781c18f058e1fac4ec8ce70d020f6c676922b1dea3c0a8dcc18f058e1fac4ec8ce70d020f6c676922b13ea3c0e78191b905094d6e2dd9259108201b49ad428780fa0c8c1435555825a554e083816aaaa300c4981895b07c94c962d89324aa9f063c96148af812602e2297cae90ece2baa18fc8af063e43e4297549797d636e2297c8af16e60c7c3aa852f16d21c0455f8b0715e20b3436994970fe14d3625686a89c2701443008f58915f0c7caa38755115e384c33586769c270c7c3aa852f279122be18f87550a5e1c04aa386d3115e1d54335869d1c2620ec79d822d178122be9a688aeaa9b15645c0554b81060a6a5c0c4e91701552629d84490a6955160868590aa6b0ac4562431faa6a551caa2866b0e86552433b8b7515e21c043a1866b2a8e2b6418f869d16e62afc56c82c70da60624612552589d20224a925549aa6a4f32aa3c68f089d5516a9a93ba915f2d945b58abb15aa2bb41568f3503620ddc457553fa08e54fc3908bbcaa8720449c7554186de2c12a9fc58f0faa3942a9ed14b0b1a1f54a9dc721061954e66ca8b3caa6f0cdc1128306aa6b14bca98c74327a90bb61e183c702c60bb2a94c08305dd3a6e74d8b729d4316845ab4a6d9dae35f232dc7cb04821bfc38086d30c1e177432d44d589aa2c6232dd26b0afb37aca9887e88aeb03ac1af44fb8fd237ac536857d102654ba26acb090b422c3a1c9c1350d3a067c09a869d03120e4c37f87010a5e1b4c0bb819d04f613547508881041603ac9aa830f06c2215442d838907f21f5c6be82e909d602b432d84fb102615d2750c1772a520e1c1c082f927be09d47508783096a1f12a94c17504f60c3c07580ed0416161c02486132a51161e3c2826b04b5135613d813509aa0c1c18687b710aa03ac3eb803f0b0e1272a99c92f261d4d263098bee872714bc09a869d2692067c1c95531902615f45b3952f9632101459d45758aea2d8a2bec9df17c6204c5b38abd1bde2c621c9c88110fe05dc0ce8ed704f63ffc18683070afa0e4aa96c7830f8954a63c1886aa69304d434e819f0e0214bc0bb9349033a3b5c13d84d502323ffc01f838109260c3c923857927bb03b49dbd0c710d5135613d830d060e03ac1c3838127be00fc13a878309aa1f129a4c1770bfe) (ReplayFast.packedGroup 6 0x5940838d690ad5550e33995032a41078608b944f03c20a52a9fc3e115e95486024877b2915543644b8cce83bf077c9e654fb832a07fc11954d3803610e2a60c2df02d20f2aa4dc89702c2333a9e7c81715b9077e2ee831f031a1c3436981df0e661d2420787e913b2339c408921796be464658c8d9d1655394607594592a7a36f6088866283bf0c7ca53818d03be4e9c2ee840f19ee080401e8e5083bf1b4c0c6870d0bba077c3f489d918d2277c5f18dbd2322452c2759542a32308242ee92172322176a90bc0eb2a4146560758590a32311c4396872f0ef21dec95f87d10b21369613b8da5007d36f66de8b13164a21445e84dbd840219cc13d90df1b7a526a0efd3a7026a17740c6870d0da6077c8c8945922961f4427587e90412534a8c8c1e5040239461378e510ce6065413d90df030e1d940d58b7913693d463399233009139468238e509e2f1f442bd941e9ca3065411941df826a077c0f2c4e12acd077e72881df03ca3d4267bc33d04de33da728c2771d6e33dc01f80eb1ca133de10081a104652ed61cc883e831b3c5c5da8745031a0c7c55d8b5d19ee356c5814cf799ee2d928aad30d1d3718c45d384a312ea085a5dacf171ab60c7c0c68b65176a485c5b54bb59e2e04d40c6831f0e223ab45da85bb1082496408a881d007e0d0c5764bb59e2e356c0c69487031a3c5c18f8711026a3ab48c88ad505e24554413842526b22d4c55d919516ba063c5818b2916ca29ec50f8e9b176a06c4718930f07c61db4496893319da269414289f5244f13c46fb5191873217cc41e8bc10f3e437a8aacd5b0bba4d64a7d84eb290e55741a1820112ce09ec86f830d01da4a1267bccf716d53c5e0c694de9a4f012407691fb14d9217e339827b1e2d18de197896708e2411a242c37d06fe012210bcb8709a2052431b418d863e217c10b818d0e8a529a0c6c217063e1c4442f818d140e12142dd85f31c9a2842242c31f042e529a207ced722a9085e18f871110be063450384e90da6085c2dd8ca90e8a04d442085f30a16460492c8559022a00fc1a193ce842f0c7c388885f031a281c3698217090a1ccc3a487ab0f5a23a476b8d272172103c55b922715a1103e18f87112172463476b87330da646e48c8840f27364ef65f6844ea3732b049158aa6a32303aca9f50b99dae13a4a9280892779349e2a88667021e46ba242d3a710be06348c88135042e0c7c3888a070da6103c1ca93cd103a20445108a7f157a349c56b8d8f058e48ac3f589d919ce33b489c8ef5050a0a0424280ff24ad349eaa694c11a4d103e389881123da288453f8abd160a27e44ef8be32aea103c56b8d8f2ac9103e55e8b0513f2278c45989e1134a0b3453f8a43144209f485c954d15423a040a8915b0746040c2075191826a0c7ca6a8710842f0c7c388885f031a281c10b93a6940f1d1c23884df07d216e424e421790be06342ee86d3042e1d2476b8a6d0d9634f42279258842f217c0c693cd1022211c55e8e31160a085c3bc877b00920dfca8642178bba281c823827b042d3e8602d805d074930be92c943b0d7d281e86f9154842f3b5c1008fa10e59063642f8713063e1c44369818d14e6286c55b8b59164a4e9c4138745026a3ab49ac8b4f0fd227646348ced103a419c57491b915a2063c163922b1eca0874aab418d831a0c7c42f8711084a1b4c10b8745026a3ab45038a1914de2c8c9ac8b4d103a2b9c6178e4da07e2efa617c7e913c226944ef8be313b231a42c98f0d0c6211f4ab09274942346345734a078e8a04d475686d326b228445568ab30fd22764634881d20ce2a9c8dc8aa5140e356c5544a078fd227844d289d919da339c5258a29140e1d144138713261a0b0c77a88c5138a1d04772867f14ca01d48789191050528469ac8745026a3ab44138713084a1b4c40e8e4d14be284456f91b9158e4e4c6179565a4560b344fc89d919ce33b414089f522720c8c24290b0a3731d141cc85f304ee390c5e0879f04023e847704e4da3da1d1438987e913b2277c4f08ce718d233b45f189a51a1a419ca6191b91c9a164c93a86312ac31db49b4c4a30d51393641385f31c9a34348318ac31dea063caab922aa4eb164c5e084f50c6a18c41068e08a3731fa44ef8be32aea55a44ec8c6920ce339c68689e1134a209c16691b9261a0dbc2074fa18afe0c32756c74508e2137c2df849c9c9b223493a48c988e2137c24e48499d1623249b445f38732210210bc31f294e17cc0c686d3042e212475694c290933e844248217063e217c38886d3279a20448f687e9160a27646738c69089e419c15d89df17c627646768ce71486288438984251c9a349c3a3847109be12742c98f0d1f6b0f6c6188e0c9c9b288456b8d8f20163bd4aab4d279c9a0d848a34849842e063418f885f0e221b4c4fc89d913c2339c4d2844f29863e844fc89df17c655d4ab489d919ce34344f089a518d20b341ca8425102247b48dc8ad7261a419c2078373109242e4354874708e2137c24e85930c62128c7da440f93ae317c40e89e31166213cab0876d21b5085e15d885f063e1c44271955b0da6103c30085fd2abe085c6934e4da32e09dc7268b8c9a4f4f344088b050092225c823877b04d60df469383c6aabf204453f42179f420e543f589df17c655a44ec8ce71a1a085a207c31f0da61fac4ef8cb910be)) (q (ReplayFast.packedGroup 6 0x4ce4abe8217029e04141d1806d06c2115210bcdb1174e436c1bd89750256085aabec7690d5212bc8aa523994462a0c91c86789d43063418f8b6116d22dd4a8689f12afa40945ba831110262dbc5b98ea1081e1d241168229067a2b64a7595851a7a35f2ac2cb730da61fac4ec8ced16ea204c5b7840f0e9200f427485b111320a040c78abf0e1a560c2c8847309ca1f143b28723136a06ac1acc27b06b1560e2bf8df89d432dd4188881316de2c1c5b98b2d2b06561439987ab0f5a08c447488311ca23a82ac2cb750622204c5b782090ce60bf45968b730da6550c197872b01da11c43cf87a1061e3adc0988ad90cc62d5c978937f0b4219ec974558396ea0c444098b6f0b26046447495811d6e123419755818da62b64a7587eb13b231a46768bd105022c6c0c7870d157d55f60c68b75204a06345ba93832ac7082413d8967061a04dcaadc0eb2a4f23a4aa1550d831a549c5b954a38b6a20ec6dec7ad1b7a3412a4dc5b51e9531963408c6500ad435609f90d4a90f121418453ed84a20c229dec46d093a1e5c2644c6f98de402a9d5c93505494e360fc830683bf09cc8c8955b2a1a526c01b816703be00fa9bdc5bb1af63a46839883b1a0a3a44085932b24b14de68ac9258a183191c0b490c0a0b71b4c1e383c30c8e05a415480230fde4ef422e4e4d89c64f0432e812d0abe05aa694c8e90ef6416a48bcceb00f60bee69489d883bf0b4c0d081e8831b0bec9d5831f05f6077c0c68e4d27464f2438686d3122e13a42dd8ca91e961eac09a8d1910820c4440c8b0115a63a3e1618c7a922f1fa42ee89d7122e27844d28d1b13b2339c41388191a1a29dc59393eb1cae36742fd821b1d1d393617d831f27460bec72693c89e2f531400d4e8f96a242843a092a3138a168c4624e4d83be1b4c18f818d0e1a0bec7478e4d09d235f42c48c0f1e9e03ac89387ab0a16496468c808b0fd2150c9f64e4d8e1a1b4c48b8f4f0fd220644ec8ce71a1a209c53b8b51164e395c6ce821b1c9a168c2cf90b09d1f164c2dd87e9274639364ec8c69122e20645e88b26922f206458a448787b652da17dc1df05f6245c243948693db1d1409a85f31c321edc88c44878e8a04d4243957d0e8a121c8204917831a0bec0ef94870e8a4e345e08f172ab90bee9bc81df031a0c7c74782fb29461d1424393a51c99121e5e085770af2507a17dc70d0da64dec17d8b132942286c5398745026a1c4c41386d31a32558c5688b4f0fd227644f08ce718d226942438b251952210457f925906220b0c03691c0890f4284abc42fb8da61c349bd8745026a0bec2748ca9108220ec92c83110f6e045488c85f3007e0d0c699881d18f60b0c56d42fb8e26209c38681c10da60bec40e8a0b14a62b7456f87e907c2395c4ec94b71e1a339c2438d9c85f71b4c9bd87452ac61fa44ec89df13ae27844f18ce718d233b45f18c5f1a362694459956929860bec42b88498c22550a17dd56323da1b4c68687450e26209c833957905f6213c1b089ec85f71d943b6876f05f60eae2388c0885f71d1417d8d191092504423984e50756245aabccbd11b3a304c2d19578922f2b14a9a8af31dea435c5d38917170e098c6e7557d88e212743db883a85f71f4c39582fb1081558e3a2888b232253ee81f8842a6f71d142c98bc10b7615dc2bc87e913b231a49bd941f86860804a0f87d306193a3e9bc81df031a1c3418f86d31d1e2d6458887e913ae346c6ca956316653c5e3e8883b04121e7c3954e8f8da61c34a538f170e26209c9ac87e913b2278467389a51a1a530c40e91ed1d1e2b7456f83e11b3a395c850957c9d1f1d1441d88410f3e3a3c42f4f178fd2276463485931e2e4dee40e8f7ca6f3077c9bc94fb26b24deaa7dd37903be17743a2818d09d653ec2c5858908e241cc3cf957fa876550aa7dcbc1290e4e361378745068653ea9bcc31f03be06349c6957f26b24de2abfc5dd2ac713acab194a2aaf70c4c16183a0a71b17749c694a78e8a04d427485bb1afa1624420883b24b211c43cf86cb28760d0c35f538d8da61c343a281352af6529c9ac938ca94f1b4c3f489df17c634c44ec8c6919ce1c4c413870d1a1a4d64a539567108e47b450b8b1d07c2395c6ce90672afb52dcabc54a7961617a45874f1797821d1478b94a6aaf717743a284eb2af616ec6be85890a16496423885430be64562abdc5dd0fd227646348ce709d61c4c4138d0d294e207456e8adf14a60f8472b8bd11b3a52dc243c4872af3086c85854df80be016c31d54a78e8a55741a193e184de53ea0efd3d529be0c7ca5381df279934ce40e8ac083bf1b4c69981df10be1fe43cb8d3d81da550a0efc81103be1b4c3f489d71a3606343868d3d13b2339ca468361109e1d943398209181209ec78d872b08e600e4399840f0cfe18440c4803727c155de76b95758e92437aab7c7472749559e02f805914c6101421b5561a08e3a2a69ecd3d29bd233e1ff88ceaab7464413982d3112e465c1e1519189c2556a69ec713063e063438686d31022288453f8b5f16322cac69e83e11cae1fa410d89d918d22f44a5b84872161077e0ef94de99ef1d2467b41df83be4f526b4c33d034209dc1494d3d9a7a4642417c03904ee0cf42d5c1a126e9134e39a873b105e29dc50e8b15164e0f842d58d9b174e22e44ba801b09a515aea2c865d0cc6) (ReplayFast.packedGroup 6 0x54c5b980e109d216ec233831103961eac09a810515b253ac63d410582a603842dd846703961eac09a925911161ee427481c90e1a0414148936d010e0a3c3068611004a07a40db8048839716ec74840e1831a2c1c0e4870d163607040a981050bba0c7c5b08b6916e629145118a830da62cb41f081cb16ae395c3f489d913be27846738d31134a367498690a1043636c446088bb01c22b649dc807500f64ac2070c31f031a2d845b481c90e1a2c6c5b98b2d0da604140a981cb16ae1fa44ec8ce71b3a209c2ee89e1134a428472b821b14462a0c583930d118a27143a0871301c24f220e5c5dd238a17eca75927b167907260a98d5b031a0c7c5b9810502a61c442168b57084a2afc2ee8b6116d2291454186d3160e0b343f589d913be275c4f089e319ce2f8c68d8ce1134a22cc22782ff09de13a42dd851308ce4604285806d06222cf42ac8aa302a2226c4c8915b0c7202ec05a81270476072c0e486810d564c0c25390a507c90bfe0c6815305fe4ff44f68bdf02a50bfe0c68b07063e2dcc3888abf059a1b4c3f58b2d084a038417f8ad881c3054c0828341042e2f042bb857901c21d74a0f442d957e2d8436991c515b20b1c3f789d9085a356c583442da38a2b644458ced13a6526c5784153820a06343698b7502a61c34216902516e62da458d87e913ae346c2ee953916ea1834308804906fa4e0c3bd885e885b06345ba90250da6063418f8b61020a17740a9870d163616ac5b987e913b22dd45b48ce7160e212444c844f13ae346c2168ad929d654e4192881316de13a43068611009209a43bd82070a5623a42de8c7a8a571f148a1872c885b1b4c5b0870d16362c1c42484e9085a4db476b8cf7290910b65b085dd16362dcc5ab87e913c2269442484e919c2039455182cf1d0205442c986390a164964295806d017610b430f902e90932cb41f0937e8b57054c0c681050e1a2c6c5b485fb167a2dcc2ee86d31ce1054e0c68b75204a0c7c3888425031a2afc5ba81050bba2d845b98a2315061b4c2d589cd16ae054c27788cf15b24e5c0c782c724561fac399873b0e7a27644eb8ce71a361a044248b3d260625661968958919f2d845b48277066a26ec71288cf13b2339c22791810c4612fc2638c092705054e08285dd063e06345b48b730da62cb42d087e913c22694409863516de054c56c82c7184d054e3f489e1134a275c68d8b9913b231a413b83351376556c13b8335137609f41ca85dd19920d841be82bb03620124152860d023e054c59e49cd8b56063418f871116ea04145b985fd0c02225c271804904d636bc55f8b6116d21b4c4e68c5715b136be135873320661dec9e249cd8bfa1804024837d16c21b4c13b833527ea416c6d783fb13be2f8c81445ab863e1c44212818d157e2dd408285dd16c22da45b98a2315061b4c583950d27a60b344d189d913be339c6768be3089e27542d58b5724723a84551954d139a2b62750ce8102a216942d38ea10c7148e62ee8a2315062cb49ad85a1261a18c4750cba712ea134425393688b572dcc5b093d313b22c1c5ba94d50bfa180402486d3165a4e0c8c885ab1d6e3a822d5cb6119da2afc5b982cd148a288c5418ad9274216ac9594ea184ee4644103830d1b4a16140758d28820b04146ad8ea085ff2d8455f818f16d22764673868107b6277c5f18a4514462a0c17f4ea1831a2dd47509024a19315649ab491787c2245a62bd00b058e315a750c18d16ea04149c195632ade411a613cb610da62dcc3f489d915b24a8c58d870d157e48ac0c7882b1ec9233e2de8ed710262dbc47482012b060c3217fcc31205104160c6831f16c23a84467810505fe0c445b986d324722b64a7590c90fd6470455f89d900da339c22792590da653ac3f589d90e1a2c6c6348ce7104e288c5418b2d27921c4c9ac8b57184e167cabc5239919e3a840c6831f16c2041417f89ed93da4f2217fcb730b2616ec2df8399184d04164678ea1031a0c7c5b481051d42233c1a28343178240fc3ad813506820c7c2748d7d2a46162460782ff05f203b4388846d0f3e1ee49f78048820b40fc3ad834317824e945b9834129d62c1c0828f4f16ad233e75088cf17be119e233883e97bf063418f85bb17bd48b66d88ba706f625d40a4933c984f2cb45788b0715b20c4cac04bdf8da62dcc596859315e22c1c5b08b6917be444c58d4bdf8da61fa44eb8b990e1a272455f48cf9d420a1c0c68b57160e2dcc5b4831f2ac6038410b94eb020a35ec233c7ab1081041656c86d316c22dbc5b987eb13b2339c3678ced148a288c5418b2d0e6e04142d18db117be1c3458d83e1184e4ee427580750b122e8c23388ce97bf2b645b08abf274216ae0c7922c820b2dcc5b786d30fd627646738b610e6e2b643678ced18d229145118a83254644940824287911638f210bcd190f563d2a070c18d16de2c1c18f8b6116e629145118a830da6164c2dd85bf178217042da8b2d041a2d5c3f489d919ce33b439b80e115b253ac87892a3020b2c6c3868abf2742063c1ed828717410386369818d165a2dcc3f489d918d2209c13b80e1061a08845ef8d9881c306345b4831f16c20bc4596820d16e61b4c3f489d918d2339c39b827d247209dc07081050b561c42082c27d0da61fa44f188b313c226944ef8be3041a0bc45228a23150610943868abf059a))) (q (q (ReplayFast.packedGroup 6 0x3843bb89e710c23a542d59349175e34b65e085bf04de4f922d5c5ab1a593a562da907290c303843bb89e71e122184393870d00e21b4c3f489d71a363ab446791471d6a177474a4eb58eee3c24386856510ca21ac3e58e3b0e564f2c2388e911fc6045ca1f4ead81c21ddc4f388610bfe4934432886b0f9638ec9e5838b21be3762741cc6909ea3ad24f3c8610e4e1c3407086d310e621fc3f489d71a36451c4f38e830bba183c4678e959d2a3a8e6ca8b669d2b3654a044e838eee09043e587cd0fc21ca446784711d0655fc2c54e8388e215fc2ed81131d06024c0a095429d073a0c7758b669d073baca0449e78da601c4393870d01c221fc3f489d919da31a4430887306ae1edc09a877710aa279c88c95430ce6437ca1d813129c6046c5bc806d1d8a2cac5638adf287a0a0a4f3c77713cd2186070877710c2217a393c0e10e4e1ddc464472781c249ec3938d2d97822eba393c0710e4e3436a37881727f22b044e38ada909351bc741884893cf19cc395872903063a52424d39b13b233b4831946f1a1a3a8ca17867b1056205c1408ac08e4f49ec388813501c21c9c4398ead178253ea393c07124f6038439392b101d6550c1c487f88e4f03843bb94591ffe1c9c424934912434f7c4334849a74a03843938849048221861c495429093216c2bb8e8b0fa6409a393c7770f961f3ca81872927be123474545ab80721ddc3e58eaf04462ee22c0c7cb0e4e0902038c0710b0223a43a487470b0e42e41f9458180e204d42c08587807254922c0c13509d203842c0803d08e216e49588dae8b0348e401f41e1a0f60f1a0efd0b9007d01c607080710f561ebc474874703be0d240f082d3199e043c850445d8f9e0a520f0c1e10eee055c2d5845d0b0205d40bd81770e6211cc02483830b0d16060ab858110ce4d2483d45818f9a1f3c9ff810925ea21842c5445d8692044c1e583c705520d84a198817286a2ba20f0c3811e05077e36980e10b56077c3bb80710f563c243f489d9194e339c3a3874911d21eb43d7873308ba1c3442481e1242e47141888279032e19cc21089210b02219c4328615006e53ba2c0c19704f21f3414c8f531a5a04240ed872120b515a63e7808327e1078647487ab0eee42940f08865269218542bb90b50e61078608c87cf03c1117636980e10b56077c3bb80710f563c243f489d9194e1d1c47487ad0f5e1ccc388842513ce3ebc1fb946f238a0c442c080230ad2117481c8423249a2e3a2c0c2790106160414c51c590623a0e40b94fc8b0319cc13c817502ee1cc42398e830216416c43285810fad416e3e6858b0c2a218412d8048a05f18d4a654faf8b56045c08c8e839d064072784c60f1df13a0e1548d0d8fd6277c5f189d919ce51bca04942f1a1a3b9440b956914a62b7c7da8aa693cf1d1c3a488e904ee0cfc6d281771ea654a414c407181c21ddc03888c99102550c0abc3850c2a21aa038d02f03be03842d587770da62324741803b0ce6540c0ab870d083e1fa44f188b313ce15bc7848279032e550c30a943b0b161f3460e824105520d840388b2b16422bd456f9141152101c63f489d9119e278c45989df17c631a46738ec500da0a64188905b09aa2144278840528da3b94a6e86af1d4a08e40384ec589ea13dc26a83e119ef3b145af49e7810609e44f348cfa99a2cea0abc0e10eee19cc395817702ae09e41778c1c82af1c442128e8301c21ddc339872b02ee232401d902f03be16ac369808304f2550c30a81572876046c2c583110f9a13ac7d782410fd60d844eb8b99238a51bc67b946f0fd6276465394cd13c622cc4f089a513ae346c4ef8be3197231a46738ea3285e20c433d873d119d47165928af528aa2b7a741c0e124f63a0a038c7e913c233848948a0513ae346c4ef8be31a622764634905b10a2135487d95672ad23bac50b8d9519ee04a42598aa100e22d5282dd14717a24712748c7cd10c23a442c54cf78b4247ba467d19b193e5024a1794cb20b630dc9ad8fa1102e48f4916823d154d2326467902f01c24ac467b88c8a56304d43bb94e3007e1f2c238911928221edc43348c9a05e04d438888c9007e49ee07092398eee437a817c0e10b561ddc81788810ce61ca42bb886b070a550a8e3c38110d615e45c645ab90e616aa817c1df01c240bc3888fe3023209e40f051c5a85e2d7a8a3d3cf1631429608c87d303c142860cb829a9c4f11c4713502f8e1a077c81780e0a0b7451c554502f8eee3f8c08b8119203a19cc3958177297e0a627f1c6c11d0719cca7141e7a0ea31644ea8c371bed077e07087770bfe21fc8c8924d10ca1f2c3e7856b2a061cac7419197238e05dc388829303ce077a2b5c7ad11d21d242db856b2a22041c2c54e8390fe1ddc2ff88650f9e1f2c926886b238a4f2c3958e910b165164741820129cd3ad640b8ade9d2350ec182838a9d07164ca2c822304420a4c74182988a1b02142864e1f80ea29920aac11f02a936be696925898af2f0c41f4c278cfe299433e4bdf8b7e40fc41e49ed8ab2142a286c4e90a19273657f82c315a126460758fe31b49233e01d8039109308246d245ad88da108a2d5ce1f1c3113760d0803e885b497c2058be105450c7e4cd840e85ff3ad476b41cb806226542d641c985620a820c6c209030d054e5458817154104162d984dd0cb903860a98d5b031a) (ReplayFast.packedGroup 6 0x21fc43984e91c2a55344f082ef209e338481c8eeb20b7496414b819b1dad40e65ee87e10152552267bc0e100e221cc0ed870d0da61ee25d0c81307f127de20a8e988f731ee4417d39b13be2f8c710881316ce2b5c55e8e290e2a48aa3dccb6d15a607a658083251c0d076e07083b10f3e21cc3d581350f7221fc03886d30e2227dc0f481db1c2a20bc4ec89df13ae339c6348be31a362e8467b8e211d233ebc393d0fb10261c9c5aa4cf79e7a3a425d0c4eb17ba1f847ce858b0b120e1c182804908da36920edc0e109d2076c9b641e993ee1c4407083b10f3e21cc3dc887f00e21b4c5bc87eb13b22e847be8f3d03b63a0c67b41db89d62f743f08f9d0b161624181805503b61f5c29880a9018a030c0bd818103d13cf6a098b6c9743038443986d307622de44fb807109d235f42c480ed00aa3cf45d08e211d073a0c3f54ba190e61b4c5ad8b6d15a62c0416187e925a22e8279ec7e103b63cf429849f781c221cc03886d30b2627dc70a89d918d23a447108faf90262cac58c83e128a13df67d78f7d1fc72db45698a77147e287458092b3164d3ebe50c8a6f14762d7c5918afd25662b3a7bec81316564a8c58c49f78e221eac09a87b90f3e038443f8873076201c476b85b9041a27dc70a89e119c22e840d08d691b320aa416c8eeb80da3ad675a88131d8b2c145aa8b3b08a62a8275ac56b166d2e864f188b313ae346c5cc89df17c62764673887f10e61b4c5bc8ba11c423a0e4098a2114fe2d9c58c8b3b17d3277c5f184050d5e285c3b489d71a36276467387151dd619f41eb8be897432d8c59b8b1517421014357829d1dd538864098b5e97432d8c59b8c37119127de2dc8ed70b7a1c440708bdd0fc23e741b0838713ee03940d08d990a0a39a24fbc049093e083438886d316f21fac4ec89d713c6339c5cc88b31192204c07087e109d22c1456b82a1261e024c0d585350a860654a6c48c996b62d8c5b68ad314ee28fc50e8b0116a22c549508e21261e06cc4fb43b181c2232472683b10bfe279e2da8e94876303844648e4d00e23a0c212870d1d6a177430786d30fd22764676937b07623b145d090630fd227844d294c313ae346c4ef8be313b233b46738ae7141628b45748aeb15b62b945708adf13ce2a9c5609481261a1cdc61b873926724b74278922c87631fa44ec8ced26f6164c5e0820d189a0ec45d0cba110422d6a5d0c82115a62c0455c818f1b710ec63f489e1134a530c4ec8c6915ce282c5168adb15ca0ec456f8ac1261a0f8c1ed912517413ad6741870d01c2232472686d30fd2277c5f180711d2a2f043ae8c4d17720c44703882115d2279c55387151c513a0e07088c90da61fa44eb8d1b00e2343474185dd1d6a4faa781cb591b2a2cca762cbaf21b2119a75ac821291d34b65e0875d1a593ab63c280489d0703844648e4d26f61b4c3f489d918d201c474a85931d053a8602880530f060e2c4354e3581de38d274ace950f9a303a74ac8650f2e2eba741ce8310423a465ad8b2717a22c52741cf7d15cd34362758d0c9c9b01c49dd4e3b89c617fc9e093730abe38ec3e6858b020e393271dd349225600ec0838f589c4f13a4686c60f0fc23c249a482410f0a0124307813b026e076c2c848c980e2038443993ba90932d8c50e8b0116a22ae454e89d51d411c9e5b38b2b186e2d7c39b8a7f1486288458c9217291a101450b83e10e7217ac3578243296e232a2b5cb0116a22a74229c15125b50bb61898e8e83b71f84aa4950e80e303843bb80710e4e1eac3d787ad0e8a23a43a3856b05da076c1c08dd5208e1f3c74542ed8bfe16dc0f0c1670cc5076e070815701ee3c2439986d31092177430981e100920e0c43381630f9a1fa44ec89d713c2339c6538d1b134a530c0ed8311238a290c5af8b2b15ae2cec28f80a1184d076e1e183c705da041c0ed858f0e42096a0b1c4e901c23c2497a92590a1e114c2b6871102c60b7c1e441e1822604640f0484982ae4934435838328be2e3c024456b8e4e1d2447487ad0f5603842b588490bfe3942424c0e10e4e1eac2b588e901d632fc3bb87490e8a01c44248bc9119132fe94187cf135d23269268865229616443e78fff2a75212639388e90ad603843bb874909d216f42078b8f0c2a0124415c38710bd15ae39387ab01c21ddc424882b0bfe49342b5482b90921c9c3a2873300e21b4c3f489d919ce20aca7e881728de1c3490b484990921c9c47480e10eee1eac78487450e6601c436988c90bba52443868c2f93ce205ca3749e7a3722b9a464c4e90b1603a4a07886090931c9c3a488e90e8a1ccc03885930b7a5164415c6d310561094386884890571fa44ec8ca718d2339c90b91471d0650bc418882b17a209fc563472781c21ddc464872688af491c22b850a90c313a43dbc58b0d7e144a393c86101c2279c07087b71c4e1ddc3938071294e219443587cb27961cac74885b11dae087c3e28d0d197d1ede07089e710c21edc39384e9026a03843bb8e3b0b1644646174e3b81c21c9c3bb94389057339ca17867f102e20ac9788ac09a1b1c3468649e78c2a550a430c72709d2038493d8ed722962e3c30a95208e4f03843bb87270e1a218444082730f8a389c4f38cbf997e184c2724e278076389a65fc77710ca21ac3e58e3b2a0644ba4f3c7771102055c2ff8cbf20f621aa430c7270e1a)) (q (ReplayFast.packedGroup 6 0x61407c8217035e343436987e913b2277c4eb89e119ce2f8c68d89a503ce1c3418281db1c421774409856a842f31345e082168ad7530c2698a2114862d9c5828b2b16aa2af4ab9851f261a4ce41e88c370146232a0edc30503ce1c340d780e1030a03e413e83b103b6388407086d31a1a0bc440987e913c622cc4eb8d1b13be2f8c4ec8c6919ce134c5108a4314fe2d9c5828b2b16aa2af4ab982cd26720f447148c370eca21ac1b0923d21b5134e4098b3a860b079c3868425035e1b4c07081850fd203e41d8807103b640e20f3c1af0da603840c287e913ae346c4ef8d3101f234341d880710e4e079c0ed8e2083cf1b4c03880e1030a34340d787e913be34c44eb8d1b0e4e2f8c4ec8ce701f20ec474881db9fee31345e041af81f206141d880e109d206bc2ff85b1190a4c94a83858901da03ac388816b0cc61eb43d0848910d63adc01f83050342467a0d7c1af01c206149bd83b101f209dc68681e70e1a388436987e913b227846738ce1089e5534177904f20b6204c0ed41e78da61c443f489d913c2339c6708e2109d2113c9b68ed70b72204c0d08d691b320aa416c81db80da3b120d7c0e1030a4dec07c8d0d076201c43698b5b16c629dc51f8a1d16022d4459b8b6d0fd227644ef89e119ce2f8c67089a5089e076c212870d2a9a2ae44249123153a27542f585e702a2079c2c985a50b4e49645d3806d170e02d40d785190d5d079e0a889d919ce27544f188b313c226941b4863b09a225cc4ba837b174e097c8fb41db966e13a4388936d1dae16e40d08d691b320aa416c806d0ad503e607081851a1a0ec403886d303ce076c2ee85ff0fd227644ef89d713c233b45f18d1b134a530c26984250e1a20bc4ac80f916b22ad457e8b4d16662b3c99c851f186e284c591930d14762864a0b86350c62047c23e8ecc81f317fc2ee882f12b2185430980f91427164c7fb40f9a0c61fa44f089a52986275c68d89df17c627646738a1314ba03e451e8ad1164a2bfc5a780490d9e1cdc11a91550a3503e68318a5d0fd227844d294c313ae346c4ef8be3197227646348ce72ad233dc39b851f09ea3c3461b913507b6216431a863101f2047c26890a712ea2a943678ba699ef2bd45908ac727262ab431a86310d9e44e40a7847d2aa1284e59a8b1d1662284c51a8af7155e1cdc986933907a255f4916482f8fd227844d294c313b22d6c5b18ad3143a2c0455c8ea3031e209cab244d38da603840c281e703b617fc30a86130bba34341d880710e2238fc7568d2d1fed076e0f380e1030a0ec403886d303b61c349cd89d919ee134c71d8593105e3f8a269c3b103b61c3467b81e701c201c436984d312b3204c4ac8b5e99ef1ee40704959a73627646768ce720c6204c7078a21148629fc5958ad7157a55cc1ed86cf220e4b72269c6d3273627646768c6916b62b4c53b8a1d16a22c9c55c8ea3031e48ac4138ff720ce2f04106955683b7079c07081851a1a0ec403886d30ae21c440e081db0c4e134c67b89591c4133de2da8ff692b325644098b1892b31fa44ec8faf19ce204c5108a7f1656232690b957307c21ce4a5b81ca89a72d6c5b18ad314ee28745938b15166e1fa472b83e1080a27644ef81910a0e52dc6738c691a6236741ee84d30395076e07083b103b61ee67fb8bc10eba0d0c5dc472796b62d8c5a88b27162a2cdc9f5840507c236fc314850683b71b4c0f387e913ae346c4ef8be313b2339c07081851a1a01c40ed87271ef9079e36981e70e1a06149bd80710f71079e07081851c4e4dec27480710da623242ff85b10b12449c0f38b6d15a62c041928e8e919303840c28e2726f601c436987e91192177467b8dea91931b4c070818526f6389c03881db03cf204c5af8b0515ae0b0c74141db8fd2278c45989d71732277c5f189d919ce2d6c5b18b6d15a62c045a88b15166e285c161876525a221ac1b089f70bce23220c2c3b105e201c407086d310e621fc0ed85dd0c1e256413e81850fd227644ef89d713c2278c6738be31a36269445994c320f6109438681e7102628845218b6716be2c145958b55167655cc55e930d0a3e0b3499c8c3707a22e9ca8590da87a31ce41e841e78fd227844d289d71a36277c5f189d918d2339c5ad8b6316da2c045a88b2715722cdc79e935b059a079c27a507b8da61fa44eb8d1b13be2f8c4ec8ce71bd63a44781cf031621061613b80e110a6216c30a861309d206143eb4c8d8af232324acc0e103b6183c2ee887310fe01c436989590fd227644ef89d713c2339c6768be31a362694a618e3f084a1c348318ea3102628845b38b5f160a2cac5aa8ad7167655cc55e8e0f25ba1b3c61b92269d472db45698a3f143a2c045938f3d256538fe3f489d71a3627646f58f7d09aa43ec4098ea292b303840ed860f0bba21cc03886d309de38544ec89d71a363bac212870d105e418c6738b5b16c62db45698a77143a2ae459b939d13aa38fc0c793030e762562775c9f719ef204c95e49f793ae346c9f541db81c221cc3cf887f076201c436981db084a1c3467b8eeb1c2a27dc81c80e113be2f8c386842510e61b4c4098a21148629fc5b38b0516762af415b81b10d5e102c618503993be2f8c5ad8b6314ee28fc50e8b01164e2ae479e85071f6b0adc7da49f789d62f743f08f9d070e27dc0244eeb84ee1c343cf87ab026a) (q (ReplayFast.packedGroup 6 0x297638d92ea942716d443a924d181d15ee5e0857b0ea637e24fbc8771e592776241957093ab16c41e649cb91064c7a4adc78d1fe52326a2c8dd90b112126074858c86b72ec4111835a8cb70b4ca15456b88e22f32234c38328c10e4e3f08da0863f038443741598076126ca8240e180a601441c5407181c201c41c9856b08d22dc418f815917910c7e07080710ad611a432d831f12b6212218fc071072603842b5865b08d22dc43c1831e8cb7038423487ab0f3e23243358ebc8ad70e4c57680710dfe2c5c3808abb16ca03842b588732886343432d471990e64dea348c785070621aa32dcb03167213ee202844f93922f946f7439380e21c0437f802701c21b4c38c84690d22177430986150c1e17fc22785651396196c33683930eae345c3cb80eb00920e1c5e58eb7208e044408a918909f5272e3a18f50889f03842ff860f08d21bfcaa384e9089e19b41c987591a2e3b5c4bad01324b202142b6465b81c211a43d5885b0cb60e4a234c75508d11a46038871901c2256c34888c9109319b41c9879727be21aa348c6d301c201c438087191092256c3c188c9269221ac92687cb0f9e0d841c083930fd21a4468b89d901d6162c2c9944f17423f8a464c7ab1191256e335877712b31d0c75e484981c22144424846990e611a2424c0e110a22124464c66d072521463ac8d1701d629b2424c66b0eee1d0c3958201081d1eb633595028e3301c437f80e10e32184c30a85ff0f5a1d544398baf17722f042df822909ca20be75687c48f5b038438c80710dfe183c2ee86d329211c9e3bb874329151c66038954701c215ac3aa8873030a510c5d78bb91d422f042df85c1045a1a743e587d104823ddc71a47118b16198c2d5c12d293916060d38ed726d915ae038954701c2113c9dd4507825217da22bc46d007d113e3bb874302c50f366be9259026e1afa0b1c66b1ae21caa038c0e102c61ee403843b197821d74996415987624dba038c07101c2058c0ac8bc924d60ec61d887ab11d203ac65f43b1840e1e141c392330b021cb2196cbc903b71e14415415980e203840b18b7103b605643cf885f26dd076e03880e102c62dc41c3838900921e0c0ed831fa69249343e5936f047b11cc07c9545171d079e239831e83b703840388163070e0e240248b710f564d9c9b7416380e203840b18aed03b6079c5e48db3035e085e3a285aa83cf06140d741db80e203840b1887315da076c5e48863035e077e1288ee10aee41ca0edc0e1030a2bb40d7c82116d5061643987770e8a16ac432416380e251920acc86b0eee4dba07cc8e92a05031e3f08f9c80e301c407c80c716b6356c71040c7818e038407c88811a1a01c436981590bfe356c726838102c6061438687e913be2f8c0ed4163910221ac3b286d316c62cdc3f489df17c6058c50b8ab90e1a2c520c2c5ff11021b4c7d7859313ba1e8427084db249a11dc2c4415981f2356c07c80e1030a0e0406386d311021fa44f089a513ae346c4ef8be31a1a01c40d784d302b21c4421281db0bba530c4098a2114862d9c55e851b08160aec61841db91021b4c4098b6702c62af20acc4d307022204369870d02b23ebc42884d51b2a3fc450b41af8da61fa44f089a513ae346c4ef8be31a6227646348ce711022d8c53b8a1d164e2cdc5b68b511e7a5404393935b09ea0f843868c37157227540b185dd0c6a3824318418581f2356c72640c781c203e4440937b030a38840c280e101f2220427480c70bfe16c464293250b12449c0d7838101da545443541af81c222049bd8d0d0da638544ef881317c62d9c58c8b3b03b6285a063c6d31a6e03e407081af0702077c388818511024dec27486d319ce113c4098b67157a1fa44ef8be302c6184c30a8049135e1f3c6468457018e1ccc19a922b15ad058e715886a818f03844408785070609ac0b183c3078e412c063925883bf061407080f911024dec68686d30e1a1fa44ef89d71a622f8c68d8305035e0e044098a2116ce2c6459d8a17080a1d943b486af10d617749eb41af80e203840d780f883b71d940ab8860830b038407c888109d2343403886d316c62cdc0c285ff0b624c942c48b15224e1fa44ef8be3142e1d940ab886b070221820c2c07101c203e4440937b16da343459b8b5b09de211436987e913b2339c22781850e2210940d7838103b60cd49d68b8d1f2a0f1c3d787a30f7609c443591c703be161424e41db96c61fa44ec8ce7157227544eb8d1b13be2f8c65c8a1d14ee2b4c9ce82c7031e48ac196823d0e762e9c01889cb12b60f941e68c370ee61aa20d7c88126f64eea0c2c0e101f222049bd80710da6343459b87e913be2f8c5b1870d162a285c3b293bb070221ac2ee89f681f30ec40c280f9042e079c71081e701c20ec40ed818501f2085c0d780710da6141c38884251c76164c3f489df17c6204c5108a4314fe2d9c5828b2b157a3ed4a28450783ce03840ed86270762061407c8217035e343436985710e1a1fa44ec8faf13be34c467383051026288459588c916310c16539956714b5079e07083b103b6061407c8217035e343403888450da62d6c5b18a77147e28745808b27166e1fa45b689d913be275c15b8ce717c6346c9ad8c3703ce2c543868e3b1572164c0d885070d5e0f6c61841e7880a285c1f08d9d0d5e090c3b994b70e7a1c620edc0e10762) (ReplayFast.packedGroup 6 0x325a6c4c8971b113bb63798eeca5170b0c945450d8b7a1432694c0391a51272e30589caa72f1d749f352898fbe4a226d0c4e71b4136ee3348dbaa6ff1b543f752e18a2e4b826ebc7df1bad30ce3f18c329e3719cc78d531d85e2508a8e3c395238d1a4644086909a5b19b46964a138bfe284a294c27d27d111ee2618528879f11ec1e7527f8fbe4c724f9c66913e500ce118803294f30b7c53c436786ce052493f4e1780fa385a9b7c05b00ba0e9a882c74b2209441e03e85a321f9231e2f581490c6911ae46888c70a36179c235409fa20e3bd404f90f28edf0dc43b7884ea6b31b548338ef5186e36c41bd876b8ed606cc35541af930206ba95cc73f138d1eb63a187aca2cb2de43f651078daa419c77a90b1184d412e335874b22c93b8e18980569d1f19ac3a58ee29c130fec95c49db906a276c1cc41598b6a056471e883b0462382463f8e8f06a926064c0910701224d64742c745110a20f48398bc1044616d49b582290f821dec1168e851f96158c0df88050f961f3c0c34e85910a41cc3a2883d178242e42da936b125208a411683110b26356c742918d0f924dbc1549121103a412a9b7c80f08b207ca9b0c8851e761d5441d8bc1045a08a47bc93610f914dae2df85c11782341441e822926d31f2465884e4a6b326049e44e8595ca2b8456d8af11cca2a2a71dcb21163a2bd45638a911a8b458466b82669303441c47a887120da09646ad838b130204c42da8e85175d26068838d5b2172061422280910fb221c44028807055223d4836825906c2209c1c5813713021f449b38d4505520b942b18e3b26b2294c5748a2d15ce2b0455381cf07c22b729b3ce1f0eaa26b29acce3b21fe2e34189882116b62c546d18ab89c7738ec5924d459a8a2b7c5728ae115b62b045408a8a9a8b351487fc821160135166a282a112663384410936a9a8b3f046a294ab062643fc53e8b309f833f0458e4981a69206144c08c0ea5d71b7c55e5141960e2d5c5519207157e3ed48a0505b8fba3be483693490f0a416a96ec4eb0cd61d0c3eb81790d312ace4e48ab2a57b29c40f852b19b0e2a5a951c48f0d2d3e765928b1d165a2a447378b09155a1a4c2028f9c9e93067c7a44a7d80f60abc53e5283a69211a25dbc563176d49ee5308abca4ef158490b524f8ac20b7440752398cc6554c2c652278cd61d0c8b2c69722ca1a6290bc2e5101d482e3e687cb0b161644a2c940723ef1d6434b51c7a2320ad454451c5912215742718805101e199432e87cb1ac60594a2c8c0d1a2e089c3e451b9833e302a8b2d40722c9467e17289a6995b162c6568590a31345048aaccd71c39351e448855d101e351c6b1508b912a15848454e1d856a38726a3c89109c6351c32e80cf28e21fda6b1c89109c6199432e811328b205ac028804f1ac644be3e487c70e921e52895c09b03623bba891c2731f49446615582af15193f7e43e8fdea20f503469193baa0b713ac2a58049026e04ec82d8590a1cf20445ab408d8212023286cc2e51015413e40b8ad69e6f1b648274e3b95be38ec58e4efd96ae3b3640c8b509d2b35f474a85da9afb126c6be4e958232044c1e54d7d89261f22623c42308bd279e5b3881116d1200e36f8ab48fff47bc5aa4287a71e5232048c0711d9a02442748f370b761ffc2878d7d0a16042409a8b912a3102460388ecd050e21c44f380710e16024206acefd152d024686c8ecd00e20a1c47a887120da09643ec8709088a356c0138e950b820e2c623813101220354401942481ab202406a85669d1f042c0888f590b1a12d4331428780e21bf41434d439e76387c1cc428780e23b346a18887050d382671e85b521ce31e4602849529ea54126a1c0710e1601c438480711d1e1f7486c8e090a9e28466a18a109d1f01c438580710e123a3c7f850fb903a2da26a1d18d1a862b7c5538add15ca29545454e8f9d9a01c44428e8f050f528c1434e8f80e23b3444290d90da628449fe8e8f231a164c5708add15ca41cc20285e90a5e3c8a7bdcad916363dec55f4e8fa7fa46345708adf15ba3a3c5724159910e16d471e883b0732123c24a94f502b143660388ecd217322146268bc121dd429e86c883ea14b27c497450a1a04a41ee5778b2b16ea2d545508b0515ae418ea3e90fea0b70154a24504f831e01ec60c504b965a3bf4551503989d216c42a9850a98833104354501387c22c6a7f9c22704520a627f8d4a116d13f8e4df82b90136493a766c0712776348c766940a9f6b335c4e44faf810e0b742ad92769d3f3a7c4db4f9d9bb6026c15c93ab131d3df65578af715920afc6d14f7791221c24385802705c605a42b080dd0cca3b2c09d95089e5b05a42b080dd1d9604ec1e24d0f87c20a54149806d0312343a704c4eb1c1214d2766c0712776348c9e64ea395d23a4640b8b669d1f17a472e4e8395d62ae42278b009cdf0ddc56f4e098a6201547044e4d96c6204c5b34e3f95de2c6455e84fb160938ee57a8b0909f62ab2713c4e90b76303a70fc75f0b7e20ea70acbf1009127564ea886a9c1f0ab456a4e098b1239bc2c84deb813636fe15c82a29ae30d8c87f4d6980fa387a69bc0a100ea482a696c761033a1a7267bcbc11066069c34e4cbf90422ae25e6cb3717a62a725e5cb5102a22a725d0c2b71601114e5728adb15c2114c5454b8d90422b4a58bc10b007d))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1574271880f1eda30a2748ce91130217fc85385b5110e38649e450a7a4d22602748c9810bfe44824afc88103be4d245e4846912bd077e440928310d106be0ef8aed2802077c0d78ad51d2231345b84dff82a20ad470e8dff25b531364398c4d1782413e8538bae9d23077ca184bfb8cd645aa0efc1af17f6077a742cabf154641f40d882b9013640825fdcbfb1d0a42e47ba8e852172205ca024e859d0a26025fdc98115822fec8c6870b1d912fee3098615141a44f20efc1af03be2b4457490b91d21077e0d781df15822b8456f8ae515b626042ee90b915de53f473a8a8b204a17743ec86130c2a21e402489610f0a092c9f28bfb15ba397457341df835e077a7f8ca99171b39646c08e1c83bf077ca3190b92241077e4c087d90c26185443c8ff1217244f44b0878503be2e327f8c87913021f642ee904f10da3fc293ac7330f813fc67f888171c7f38fc59d4ff190f21f649f28709100e0aa440b8b3b157a2a840d8809b20453dde5cc8d1b250212b428d41af81aa2bb40d79401102e2dc45e4878510e620845b582171c17077c6d94d3b82d20b8c69d4d5585c21c3c4074d3b8ac23b2a65dc55d0e063f7224ccd3b009103560d780d50bfe12647f8452f8e16485a24cc1af01aa17fc93a8ae115be2bc49df889529ee16d46ac8e0b1aaa4aec573852f0e6631e465d8499092a3ddc56e53bf95e209f4a7b85b5110e20ec41f823106aa04449df8add0e662b7c71d874515ce14bc65d53bf910e12aa93ac1af01aa17fc9df92749eef17f42ae86670772203c38784231eed3f767ee8804a7830b9c40753bf910e16d441d93618e8a4f22255c55d095549d60d780d524d317fca31512381362a3a886c55d09c637a487fc023185143ee17091229fbb018c4074d3b91221c242718d3a9efb09a49e04ec991260b841398fa30c4604fc7ee4bfb8dfa43a4540c7c717f61f0206ac1af01aa2ba487d86130c2a01245068ae921f62cd430a861300922ba457f8313169e205c5b387d9164a25841b08a8105562a6c71d88f927ca2d6455b8da3162503560d78ec901a92a161c18a849d93356c7648aef1d0a4092764cd5b1d0a518a744c2e30ac64992742c6130c2a3a0e50680489aff367c5514a0d8fb20e0c4b0c87912bf1e144334939aa26274a0e2c2e51f1d03560d793cd0bba03545708aef15be2b9456d88851c762b9c49c81c5291e2b744c383e10dae3974673896092732b9c57787d90c2618540248db306c22a0454593e511f22b741f093be838b1c240e2482f8cd61d0c9e540d5835e4f3413e80d5231a1c2c88681c59d0a4f2206ac1af1afe4f343ec86130c2a21e406a86fd1c763d344038b3b24d2158c1728e3e81ab06bc9e688790c2a184c3ec8d7f0bba09f406a93e512be23e40e28af716660f7658583131ef907162ee93cd1afe1f64309861510f2257c0e2804915e61e146d9840503be208474141c5862620bc51d8b4d1e062c4450c8a6f156a33044c3898b131e101436f82bf18d233b46988be311660a044fa83dd0d5e43746d88239038a24e41bd482f90f24f9c2df85c1178213946828bb9045220ba4afcb3b00922d7c58c878507c21b5c6ca8867130e092c12893bb19ce3a2429540d590f2185430987d90bba49a406a80490f0a36cc0ef90fe81ab21e43ec831324ea3b242b38f4d10121c2c1548a0d01aa3c0c54c898719da361a06ad36101aa257c48f5275966201245498db306c23f82764c7d910f21c2440382a9141a109476480d5169a2a649098593104241cc5ad40d586264d8448f89271a3631cc4d2851b298610349f3859301aa419c93a53e7907641cc3998a25197d4d861898d8713a62a1a764c87906263b2483987450eee2f0413787c09d932084764526996aa2c14550804906263f843c28eaa9aff4f345958d7f288938ee44286fd26c249a49b34d7f9afe1bf49b08f4c9aff185430987d9110a2bd45918e3b27ca2c2447c8aad1afe1ccc41d8bb91d5a15dc5e0822310423b8459348f9910a23e29f2c7090ac63d3271dc27d295e38ea9ebd125184d4f36413881715c22b7c56d94fd204a2b942ee921315160c9441387d90c26185443c80490f0a219c12593bb05564f343938ae6a79b397456e87091f961f04553873312a54f0638587c0927b157c271893c82c71d0c43f87770f7e1ca40b184e3280d342626f8d08835f2604576881713022dc44c08aed280206140d74c318db230c26fbc0091bed4eae36d8a16a1c3008487053a5857e48928a8c74b22a136f63d58dbc907320e48034dfd8dfe37f29b5c6d7142d2e6e3f08b9aa6a31e1c784866f25a624543f088650c32012412887312796123c01b8de10da135ce4458c4d1bc643ba4a8c88f12a235cc63c511f8f0e1f6443d88650bfe19bc3048867027e00dc88f804904a21cc49e5848f1bc1474e15080a301424d42885c2c12215436e7d090daa3a30abc8e94df7a0ea37da76cc6d71db11cf639e8ce28e4f1eb43934991932200fa2c0c4e90b0143862ac94989fc30b048704e5180723942079cfe101e533fe36c8cfea18316d49b54f778c96430275dcf77211536f60198dbc97ef0afc5fb46ad8ce21ab229cc2770a7120e641c91d097771c845dd4cc5912633126a1c7e11d7533062d18cc0847b184c11e4cf799ee350a750c8731d41115601e8454a7431424a8c4c978b2a) (ReplayFast.packedGroup 6 0x6bc0008641058126e69a087728c831f643b28fbf10f22e5c9a4947285833f9c3b78e3b0582204456c86fd0c8227c44be92ab07aa2a1c9ea46418b424ba43998db527050b063b780011c761d945ba86fd27e6071633580d38e86294434c40018ede1f9c0d780011c76025e582881122422c1a033c0490c2a21a2000c0010fce21640d740018fce06bc04b913d0fce06bc3b780971c3e00044dc89451fce019c21280d30da65044913940081a70aac06983250b424dbc87e8eef0c82285a069c4051c3e1f6455e8a6103622a8435889bd137e1bf47a68fbf10f2234449a9349100e365414f8049018a034c2ee83611f21019e3f381af0ede025c70f8001137227c47f381c50da60b04a0885a125d2204c39980670cd64c449f2934c838b0aac4f88945038a0c942d092e910264dbc87e87331dde27f47148641936e33b432049fd95562ae43818db4838b1f6458c870310f24f941738806812f26e44fe81c50ede00047f389b913e2398471d809716ea168497488130e662dbc33586fd00cd025e40892eb012d39867f389b913fa27c43b78bc709aa4aec2d092e91636204c399870316de36d63358066978f38ec3b7400180021f9c0d7913d000226e44fe81c5a5762b62000c76f137227f44f88fe70fce06bc0008bc70fb20b040e2931080cf0c9434c80670d2d2f1e3828e3b09aa0c942d092e90e664e0c3358a8700ce1a62160c151058201ec04d92db277e23845cc8d1b0a421a947b940018ede3f9c4dc89fd0fce06bc0008bc71b6a387c50b89bd19c239826dac097280a36d25e3cbc70fb207125e3c097150629141558a17136e33b471d84d5064a168487e86418e7e015a04bc5e91e4900067f3876f0e0a26e44fe89f10fce06bc0008097178e260c64192bb1636467c3e58e3b09aa0c942d092e90c82015a5e3c7e7035e1dbc7f389b913e227f4000809725762c6c5e38db59c762dd25e3d2ab07aa502a26acb75271e3a4a04bc7050fb2387c8cf8b1909aa4ba44098733162a19ac7b74001838244849f4807b058205446da89791306305c68d88eb2482466c0008bc70176025c7ec801e9b6b50149f48db507aa38ec54393c6a7d32a8c95dc5e91d2539869f48e6126214ac69fa804893731dbc4be89b91c762c14a6e83d5150e536a920c40b0d51439e92080b89d870f5421a49b98ede26e4a0989b91fce1dbc761897d193e4aea761cec321cd26e64dc8fe70ede1f9c0d787d91c3e44f49589411281e3efc43c934927ea47aaa08c7d90da62af443c86df100e2c649f282e6a81f25f489e8e6125560f549888a8727ca5006409934d962a1b7c55c53118fb23efc43c934927ea4c4289ec7d9227926e63b789b9282626e43b794111fce26e44be876f193e3b0c95dce3b1a3e24bc95d4ec392fa4aac1ea9383150f1bf45fd49b98fce06bc3ec913d0fce06bc3b78e1f280226e47f38a87281e4d3476186aaa81f4f94a68534d92fa4aac1ea87d90dfa21e49a4866d0d361a5c0bb8d1727be09ec075830e950f1f9c0d7876f1c3e5004491897d1fce327c5438a9716aa361e1928d86950f387c47293e90fb226e44be85a11cc24aac8928a47150e0f5437e8fbf10f22fec9a48a9d26224ce408e934ca8031dbca00940f28272b6471d881115ad503ea00876f1fce503ca08cb571c7620445aa540f9c7625f464f8d1f125e503c95dca7f16ea4e3c95d540f8e0a25f495583d517f64f52a05c705233e158c7e580210f9611943d88696a80b39844088aa2a8033f9c3b787e7035e1f6470f92b1227b3efc43c9349227a4fd630a93e7871221a2958c7d92562071643c81c4a563248c47293e9064a4f9c95853e9954201ec1608ec4a7cf1c144be8e6125560f545fd881315393f9e3b787e71fce06ba79dcaad057e1a4c9174de79bce4ba270fc8711e76387c81f4fe79c762cac8908fe6a79b052431c53bf978e46d428f52bb8a36103420591d386de0aac8e94eef802a00440098eee97bf2f7c41d52698092441e1c48cc0a1b31c3c86c4dcb976e34de9ef8cc103b60122660c0ed0ff12ede239878d18111dbe3f381af0ede0ec644283b11e951dbe9348cc10ede49a43f381af220e2dd49c384730ef230223b7d26919821f9c0d792690ede188c09c813f176e2dd43fc93868edf49a43b78cc195ae204456c476fa4d21f9c0d7910716762dd45aa8b6716562c145af938f270e330453f8a4314420dbc15592bb0b26167c3398209277e25144fe876f109e1d943b68f1b0e5600e4075953d062234dc1d18f770292247c6e553bf855624bc68f9281261e0a84a59851aa5770aac1b78e5d2576268c4fe8631118e1dbc427876d06f625cc268923f12f22e647bb800323a54aee4be892f1a3e4494940930f0a3606cc2565107a4d22ede4088b69160e2edc5b04fbd8e123ef25dbcb2d16ae398455183250b422a0c5228a23167a0aac87e91072506268c4f888c710620c9c5db873b1b62179c1bd81b306d64c3c4968ced0e7e0a025dbc06d1cba2c6c31886350902050c6fb8bb7094e128c55f86d91e454a0e5968b570b4243f45418a4512fa248c9c08d699ad20a02934c7e7035e44863ec8fbf10f24d24a399120a32b4f6c836516b88e6465407c4fff81da162c2c8848d1ffe0c341048476a24321e49ef906c9eeb1574381880e9d233a4456089810bfe42e47ba50a79122)) (q (ReplayFast.packedGroup 6 0xd84076805111221c2c93b8f4f03b21f343e7858b119209bc100912f061a1934188880f0c7e018e0318ad883b30004448870b24ee035c7a78805100e079413781dd03b223243e887d50319079600083f503ca0d8407688910f821f24326858b299e1f541868647862218fc5968b3d278e2b6231fc81116762cac56b8a7d1541056e076805111221c2c93b8f4f198202ac3ca814102b64814402864f0cb251ac709848f0f7d035e00088910dfa035c2fe86010c8e18fc024865317be4a1412582511a0e1f043ac8da497bf2f7c075808d1a2e115401f84e11a72341a5efc27719920c3c75b82471a0d194e30086fd11220b9c9e088070c8a194c9428a8784961f1a31fc00101ae18042fe86fd112215849278805244e1f340248653250a092c3e38d070f8218fc68b88d381d64e9a329c7cf0f963d3c32980eb181a082c46946538f9e300a323c00101ae18042fe86fd112249dc012913d009209a46838e910b6e03ac329831126221f3c402808f0c8e046a329c0011e9e035c2ee88910dfa49dc89e86010bfa0124329938714b32cb459e8ad914b22a8a329c7430cd648ca06bc6fd000222445ef865300a6136c1c88a8701ae20b42d985b728b2345c6e68cb105ce087c11493c3100d2a1e26d86fd112249dc41685b728b2345c1378cb0905b198caaa816b0b1604447f4465380022f7c54380d70ca6012441685b30b6e3734a2c482d91223f1c0cf882c9f8f3adc19f84e125cd194e06b86fd1e9e224417380492782201c3e587cd0f9e482c0758d17181a1a5c1058177280e0c1c2c4864d24c5035e01386fd1e9e22442b0924f100a1f2c3e687cf241603ac9a28fc71a2e303406b8697041605dca0383070b124a141c8824b0ca61f1a543c001150e1bf44489277004a01241348d071d2216dc0758f589d2309a437e8d17007e3df40d18a7103d92a1e4488a87280e35ac1f884e10cba158491c4bdf8dfa00044488051009e03b490588051d222f7c3ca85b70c9a345c3df4e91950e3304a038d6b2765035606a8e90a7d3043c1e54f2d912a0b8c79653c794fa2a8a9dfc02503e54d368fb869724f7123c01f512b880a44aa6e6c1a71b994746a2c914aa283025c9ea505b864a2b6232fc0ed0cbe547a71ecb3b16ce2c6493d8aa097bf03b4a8f858b1c26501c3e892a28cbf197c2448e12812f221c2da8e3d17be01941a2903f092a3014331865d2a3e15840b5400180021f7404b860f10f2343482d880494230e0443440979422025c9e44a11800224a489f89290002025c3ee84eb2282224c76890b70c3e28428a0c6fd244d430650e8a3f14ee232a50cca19147629bc46550a189d64d02768c2e111263b4241cc889107140be8a08af095672b945598afa9c7716840a98151205d24a649490b9012e5032494c001012e260430690a11c7622149a68929277e16fc2e08bc121821394682870b107a08a43e2876527fa46348e88ae8a77f13ac41f883b18fe341408593a788ee163a850d0a1288e467e385919ea69b000404b89810c2218344429073178215dc6948048905b09dc41680eb26214d063368ed4a6234fb418640978762025c9ea52eb8f921efc1268274a5771704682527596562d7c58c83e1272149be4bb84d0a43b01ec05d51eb835606240f6510f89d614c429a8415221d3b2627585310a6a015476451d195b62a9c7188ae69f570b747d5519f85ca3eaa89ec70505b63d22887d1e519592a9615582b315493f6615582a09fa300647ccc07b24dd3c962e08bc11966068c34c4ec9a3ca164274ac22d03513a1611781a89ab313ac29880550b1134f62a58d0f8e1e20124f3c23106bd0a1e3ee921c812f00043ee827b0ce63e62000c7e7035e44841438b3d0002356c04b428780021f9c0d7828704ee401419a89e70702234a4f3c0011ab6279c0008d5b1fa20a1c00082d70fce06bc13b8335052a40146ac8d5b02ee0c340468e891a7a3a546878ec89a7b2d7c58c8d0f8dae343a143c7e7035e44840008d5b27aa00046ad89e70002356c7e887e7035e21646ac80011ab61f9c0d782f1050e168469e8e951d0a17a456c8abf031e1b641568f7b1b1a3a245514e858b42397469e8ec91d1220447424ec990222c6a74ac81116c134f66ad889304e61c2c1708ec9100e3a543e6914b0b161d2469e428791262b5c5af8a21271e3f647448b19050e0f8436b898727223c9467382730e161d9493a867c9fb329fc7ec8aa09fcf0e0443e8839907201927ecce59130e263c67688eb23a135663f381af224200046ac87e7035e18dc9ea4f9196a2204c5aa4f7385c6159a31bc66b0f5a1d0c919804906fe18da4d3c2e3134d3a4e2c880eb0bb5387e40c8b3680031f9c0d79121000242e470f93d49cc31f6443c886c9c3f1f9c0d780011b6b09dc33982091b6a4d2c3bc804901da0c34ab78eb689ab204426a4db58ef6081c9a544d589aa2c125e3c4df0f9129863ab8f8493fb168473a49598072069c606476f8e0a0b6c76342c18d3a04d434c40018fce06bc8908001167a2f1c04bc811167500063b787e7035e000404b87d91c3e2d9c160864190262d8a160c1db05820e245db80488583076c9529370812f2da471d93a680031dbc3f381af00021d9404b82c116ae1f647df8879172e4d2430a91ea85831d943b3910f12b22d4204bc7e7035e1dbc71d80970fce) (ReplayFast.packedGroup 6 0x38fc5b34d0f8aae343a6a7c38320a934e669c887d0fb24d247414d47880a37bc0d88fe29a7321f430a838520d91e2e3c5932097171f6c5c54887910e20120acc88702b1344e3c58730998b03043ed8097198a21e49fa4cc5812e03043ed88791f7e4d240244c2b80921074a54468b85ba1a2a60ec3871bad025e0608671012d304601987c287733dcc40343b19aee012204bc09701821f6c37883b1028235dc02480ed027e1fe49ea41418986131c3634097818205041dc80970cde4f52601cacf04cf2ccc1338a988ff72cf456c826715450ee60a0809701821fec1dc4ba59afe2cb21dcc0c10282450444886f10fb61dd485e8a8723a213ac1dc4a8784021d2439543b9900a157420e4141818219c41d8814127a905ce01d8ffc828309ec1d880c10de205041b087db1b6a1dd485e82091e360ee436483fb0e5603ac0ad81ab03721ccc3a1830d06fe05cc18884eb150e2cb45ab8b0715b22dd45b08aa50b424a0c8524a8790222cec9c78ad7160a146c6c0930e8ff74f541dcc4730f1230220dec1fd061905ce13d80c117e605cc02487fb1d0a4b520b9c0c117e63ffa0adc803006e2e94364414181822a1c1d880c10ce205043bf815a8283030437887db0282224c13d8d77009203b4184880705c60ee472341418762030437887db04f635dc0de80490eea03b48fd8309061e05dc0be86cd083a050401d81191eb105061af8c0305ba02ae05581730281300e7de8c1c97fb05d434c4bf384ee2fca5efc88900c92a1e275882d8ce220b24c0cb2d16362b6455f8aa318e22d820dec6c9037a05f4994482d8fb63b52401c6cd14e21b1a32fc4c1097a1b1a32cc6c9098a1b3231fc1750d9915d62c68f5909164a8a060c001018217fc890898089330b7460841e391221c2c93b4105897a116a060c001011e1f742fd84eb0a8e14d468988911d72202476480c10cca136c20f40d584f654ac183830f045215d2047c0010fce0354000808f0aba078c9328e890e12138c88685fd198a0ebc08243f1912a15746aa908b21fd04162ae88950e0620143e787cb020a411c0f2830701d605dc01f953722f1078e000808f0aba224438484e3101e0fc40f190a7249e17f46b143f18cbe1804129c1310cc9078e1f88001011e15743848891100a1f3c4078f4f09c612646a385fd0c0230a432c870903c601243e387c904a63e6c4f3830689331c2444891c50bfa180424c87591a2e516407584ab02220c221f8c001011e1c2444884e30c7e0fc46a386010cbf4a14543839087e31c248e2860107e118fe000808f0aba1c244488805101e138c66083f11a8e17f4614863f0cb34f0406784ab0b6615e47b0463f8e12078c024877b0f8d0fc63d687430931035e300914a811f00043f380d50002035c0478277200a0cd416b829507e202340bb830c87eb1c2c87d43f1a1163cb43858026811f035c0008f4f1122023c1bf837d00920fd426d93d50ef218fc1f881d989b617f43e3827107665164331408f80023d3c047865903b1191e6a78647162107660008f4f02b5023e0008f4f011e0764024877927a910865998b1116b252ec55a42f5a7b22d6a047c0011e9e035c04782f527a90fc626d8891285204d4a2c86630842059c9de803e85eb4644ab087d30faa0fd48b59370811f00040478f4f1122422c1fa83f101563e4c02484db0f8e1efc138876308da0bd21f8c3f51982012426d863f0f7d023e00088910dfa422c04784e1208e197c61583f08cbf138482387591a2e1ed4a2c816701d64bd408d43f187e23de2047c7c70f7e09c43ab8d1728b2411c0b380eb011e046a06bc00101ae3d3c6da93d48c8f200c5ac46458f9e1f2c1038f0482b7217c9ea40d780023d3c06b815b05e249d44088b2d16362c1c5b08ad9157e0c945528da285eb108417a463f9ca223a21fac5fd0c02012217ec275043e08a418341d980a233043ca415b800222443859277004a056c2fe8601009209a40ec82db101e07c432282570f8d07660008f4f11221c2c93b815b0bba17f4300804904d2009406b81d906c24a149a382511efa1f1c7f281ed0c8a08bc402803f0f9e03ac18683110c7e29620ecc2690e163d3c44882fd100a19143e3827b03b10bf6134870b0f9e07647be8fe507ea1f3c902830f040e3e6a0adc00111221c2c93b802502b609a417e82db036e07c217ec15b04d2013c00088910e1649dc01280d71e9e0bf41b09285268e3df47f281ed031208bca2c803f0ec603aca9e83110c7e2da45968b1b160e2d8456c83e10dae319217ec15b000222443859277004a3d3c323880505fa03ac32f88e927a9197e00088911efa19663bd93d485fb0bf4329945900662ff2329c2032a3a162a17ec2690e1622447be87c904a6076432682fd0615191e134870b0f9e07647be8fe503ca0fd6075803f13ce4e320f2c7cd1ec2162a0ecc04f00a6094c538830f060e07b4075820a82b70004448870b24ee056c13b82db032e30720adc00111221c2c93b80251e9e056c1c8804909b620b42db945904de32c4112822f13ce07b40bf830682b71c2c000889100a203b40ad813103b21e540f283f50cc61efc3e3822b28b10fd6270864d1c250796076870b1e9e224432f88050b6e51643e7826f0f8208944f3830c83b300040ad836101da224438592771e9e07643a494590c8e54f20ecc00102b6))) (q (q (ReplayFast.packedGroup 6 0x3cfc3208813166e2c545ad8ba1080a437c74a8c6a9e7f2d9c59d8b19160a2d7c20282b71bde31ac55e8e95835609bc9e881a103da0b640124be981de019c03888450c8e19b48fb464796f21fb44ef8d310c8e2fa43208ead060a536c5bc87ed13be2f8cab489d71a362e644098b3715a64a0461b8245137133f64e8877297d32d9c5108a7f16762c645b68b5f1d5a2fa2323c9df17c615f43208813166e2c549b58b5a8afb2d9c59d8b191d5a285a0b9c04d01de13a42c4858b00aa15f40b9431f91021c64274858b0b56218492c850b01d24564066831e82e71c649dd80ef00ce01c40b984e9009a162c2c480eb01da33f4323888107024eda67ec4e9224e4e5468b88d38cda067434c464789d201342c4858b01d603bc033807111a6019c38c84e926da01342c481730b1603b407580ef00e2431c74a83610606012424f846d096a00fc106864704de06543e3885519f93ab636a86db162133f627492590a161f5c8ac8181019607b2323c64719f93a5603384e9009a16242c580ed01d603bc038886f0f961f3c92c850b22b20334065804908da12d401f81fd22f20c1c74a9384982332cc01f8841045a1a620b9c04d0d2203bc274804d0b1201542c581730afb1f846ac853b0a8647920b9c0ef00ce01c438c84e9009a16240299003009e162c9b688610f0a014c1c380eb040621bc3e7830713ce0d7c0b982651f79013638c806724d603bc03380710bfe184c30a804d0afa0122026c0ef00ce01c42ff8613009a16e42728ed7041a16f42c987190c1e17745e482350f0a099460887c30066345c11790fb0fd21fb41549141228e3436043829a982317fc3098785070e3042026c719009a4eea469c66d269921767128bed1dc9013638c8067009a49aa2bec785110209ac540404d81de019c038804d0afa217442987cb0bfe184c274909d0f7e1d5c4698d168afb184c2ff80ef00ce01c4026885310ba2a0438c860f0c2a1774686857c809b1854309804d110226bc024404d89d23ab49a080ef00ce01c438c860f0bba13a479f82770fae2f241f9804d0f0a12443e182690afb191c2be4f3f8e321854309916b07e53ab627493411d59234e30988d29d5b17fc307806709d24db407780710e32185430985dd24b2142c2b68085019a032c79f916b09ca00fc7568f8704de4af48bc4eada2d6139475681e922f309bc0f9822f0f8545ae0b98f6aa1bf2d8c59b8b1529762ae27b5c27b0092080c9ef83069e7f2d9c5108a7f16762c645b68b5f160a2b5c36a8e25080a3dac16189d7267631ac68d876927513b1e16c8ec69a03314421c431f878a53a41e441e790262d6a077c7df1a0203bc0f386e925b9079e68080ef09d2183c0f3878728fe55dc18f4f0991d2437a723cb5515de2c148b08ad6863f0f3498541e78f0e19bc3078c1d03ce2f7402440ef9a02183c3ef84e901de19a43be86e9018e34bc723815a81df340430784e90efa391c6808f3f0efa45ac784888101de183c3ef831e81df16f430784e901de32b28b5cf3f1a021df4063860f09d2162489383cc9e7f34043be860f0fbe13a460e8bdd0092106c79f515596be2b5c9158abc9ee749243f64d019a021e1c33787df09d23dcc9858865047a107409186c7006e1eac09b872b03fe29b28a5c7870cde10740918037049e4b4c3d5872aa28f44a43f64e478fbe01447235141a2821fb2680cf731a023c9c9dd5141aa6a1b84a10512196763874582468f8d1e04d2886c719277543fe81d8b70a1f727844d291472076530c5108a4316aa2cec58286350c62231c0a7908f899e423a852c8811a9d415640b8adb15ce2a9c9d28ac099fb1fa44eb8b9913b2339c82a81e983d233f282aca2114fe290c5aa8b3b16322d7c5828ad7157a4c3c6c7868125164a040d683df11953ffe703881316be3ff656b8d8f25e13dce3ef8f729a031f7c2748d0083d3204c0f44fe38fbe3f8a7f4c4e926813f8e338865e9f8f03b46564fbd89ca1f0a796cb6b16ba1cd45b84eb996be4ddca4f4d398dc21b8c5554c119dae16e42bc81f904ca1394608830a80cf44040338d390fb23cb443c86f10efa3d3443288670c2a0e2c12a8eb89f27053c1d1433d84ee366419e8221061905fe0bf90849c8f391c437431f8f220c7a7bec7d910f241fa7b9c613185718546154f5995b6205c5824f2d80ce20b6274882c9d7311ec2ea4e9f8efa2e5a748c38901da02aa5c2c325170938fe71f8eca9d0b13a49564b85970a4ba2741c06d0b26143a71fc16f021e044c2874b819bde063c74f406790f2019a17fc55b09d24d5c04382dd05fe156c16e8b81026a202a666c557199935fe8aa86869a8b2bbc5828b5515422b5c6a28b3a8a57205c56d406780ce1f649a491010eee348c30a85ff0a561c2c5408d0d84d20122393c1510136335a295d12100ce348c2ff861522021c9c3ec877710ce34349a4937b1a7213a471f8251049614ac3a48ed71ca2142c289806d0ab635fc6b18da3102e2b845538add1a8e2a2a728d127009a1cc2033c7d92692019a6e6c55b2435343668690ae80cf37343ec92b100cd335e1508cd72541019e6e68d390fb213a471f806710c70e2c4318e47826e32b271fc7d9172e219c30a838a9b9b1f649bd89af277536965a68a9915ce37fc5994da395362d3c59a8dff15d135fe57f8a8d15ee2bcc6a38aa89ac7) (ReplayFast.packedGroup 6 0x2d4c56a8b711e5a2c0c54f81511bcd2e167c38ffe8cf71564288806d0cf6289656a8b711e5a2c0c2948b848cf72de43f6867b13b2008467684611d720fec86849d581aa3f224aec2250f85071601081ec82db1bcc038413595aa2bb45ae8b0316ca289455d4133a0aa455206acbc9009a05b41f480d50c2a184c30785dd0e32019c3c28279132e4e840e285930b7a3b5c132819b1d9e4ffc09a87c30266407c22892fb12b907163098615009a0fa44cb93a104f243141f6871900ce13a499590c9206238b4a8d93b51f360a542268197248e0bba0b6c6150c2605b402441738efa1bcc2ea416d81aa161c30a804d2a9a05b403385dd0e3205cc2c98ed704ca07144ae888107060d1c1e3495da1fe054c81d89d516a907161c3895c82e703542c38615009a55340b6925902e62204135838307920a3c1e3417381aa4964026954d0c1e019c38c806d24d607148a340d597921c6406a8ed70af205cc9dd435f84ca1c340db819503d505ce1c3947481ab1e140b990c5009a0fa41f6871900ce0354852888104d60e0c03887c710ce1f0422687cf0ec654dca8d40d582e61c6406a93bb265645643c2804d0c2a184c38c84e91ed603ac4f3835f04ca080e829850e81ab05cc995804d218a1564a8d804d0ab21e1430a86130c1e1c6403383871ed603ac10189e706be04cc06a813504ca06dc3e182e908a23b2a0b9c6150c26012438c81732775271e87082e901b105ce4e381729c4338845ad50d198d639327fec78504d207c4703845910b63c62703c1eb02ee096a33dcf87273627646768e071d72204c7fe42ed949e467452541738c26013427481730cf6496408493a683b3076417686d51b493ad6935914713c2338475a50c7832e0bba84ec8530c3d099e1338ace9b47368c57f443f8c2a184c3ef8787296a2f2421f8710a08b44845774ecf80663b3a611c05108e6308a7f4c2eb03d53f26323804c9f7b14a45bc8ad49e7f2f243c7867313dd39e63838fc888a72de479f84531cf23b12176c2ed1eab2d4c5768b03167237fc54f42ed8fd2278467089d71a362de42298f3f05da52b279fcacd15122b245368ac29b4b369457e4e95834607aa738c6ed0cd247da713c4bd1959191e27489ed0c8d372e0cf93369aeb0e1c9c64d2784064a42642c7cb10d131de34e86d3031231da5f4c38901da47ea536c151056a4b6a4eace811609271e1c3947a917b19a445e49979d6e3daa4aec27719191c463ef86711ae9120e3388f2e88fb120c23e863084cf4e7c133467b80760fa40b941c593c233848948eb482e713a428592fd24b103be1c1878f10d5034e5db9268809b05cc02680ef00ce13a40e285b10eee21fc03880e910ca1f2c18f80d30e210c7e543840e838b01343bb80ef00ce01c40e2817309d219ec028895d10de1f2c07485bd1dae16e447484e5063e1caa074c5890b1611c407488e928752576026877701de019c03881c50cf605cc09b957514d919ee33d804d02e61ddcabb871189d251fc43046bd834e434233dcdcb0099191e27493790b150e5e2dd87530d790cf643b8f4082e7019c0268173065a1c64a32417382e601342ee860f0e320e5c19e832d279d05ce30785dd009a1c641cb833d065a05ca1cbc71901de2d9c026832d281105ce0b994cc867b2c640b98b3a863f087c3e141d995fe2b441768ae882e71b6c738404d82e60cf444184e9009a16c42c48c8501de019c038839703b2430c2d5871110c213843d480e9070a00fc1e38347063d076644184e90b6216244ea886b03b2400a22ac55523650e5e348888307024f7219ec04d02e613a42d88589067a138426d8476867b21fc64285b126e6198c2aa955483bf257c3e788810d220e0443587831a4d06861c5947682e705cc033926b009a21cc713417382e616ec9dd81730b723b5c02680ef00ce115419e81df04ee05cc2dc8eb70fc23b5c02680ef00ce3fa41f980e51d9214146cc829503420bba0efc33d0fc201340ef81730b764eec0b9833d0fc23b5c2c983971fd22de43f689d71732277c5f18d3113b2329c077806700e21f8402684e90c823ab44098b1516b62b4c58081e925d2271c13787330cf625740c4864692bb1d9406387c306c2132c98786a7085d191e35486ab07f606ac3234397809a05cc76b80ef0b760cf4033859316ce2d5458c8b6d160a2b5c36d82c30fde27644ef89d719da32e45f18b9912ba265c0c48b5f00ae068c1fc8abd072e48624cbcb0515ae0b0c58c80ef16ce1b6c3f789e1134a275c5cc89df17c627646768ce7148629fc5108517041a21142b8895d0312015c3408e4106460f7c5d38db1132e1c5435484031eaa47d409485f892bb03bc5b38b190db62b5c582806700e21f842748be906c20fe498781c904de06ac049895d29b12fa60778b670fc2019c27480c710d21d943d386a90d5638a41fd81ab157a191e29d853129b203140f5458184de06840f9433d82e616ec9dd806701de01340b98ed70b720cf422ac38100e22204138886b10d21e0c3e784e52a6e1f2219ec1730b723b5c2de80670b02140c284864704ee3adc22a833d1b320a541c49345034205bc01390448c8f05cc2dd8ed701de019c038804d108a191c42888d28b03019c0b985bb0b723b5c02680ef00e22fa475b8e9510a2160434f4e9584ee3a543f6914705524cc274ac9df17c6)) (q (ReplayFast.packedGroup 6 0x76602581db0e32019ca324135809a04d40338719020a012c0b681a10d22076c1f683d5009e077c8a389d913ae339c5cc82672a861ccc7728ea28343013c02987df261619bc0ad41358096076c02784e90f6e0416033804d02da012c0828bc911020134503877709d209ac1c181a10f8e16f497a9259089a143a082cbc9009604d402581db020a019c026816d140e1ddc38c84e9219207640d080890b0e143c1ea83ed089a10f43df87c71e321ccc12e824904960bbc0918867203a51bc3e783111ea606240fb8aed16062d944c68aba83ef451c4ec881719ce1a0c57341d989d2041484e804a833723a401f826520a504160258bc9020a04d676b81338aee34a2082c04d00ce05b40258a070eee04140d0850d00960134033816d020a1c640cd81d907da1854175843f2a861ccc0998f1904d206dc22881f0826704cc09a41a191d200fc13287c082e31ecc123872a820b216c0cd804d03b20fb430a861300961ddc03381a1020a10fcaa190b527de1ccc09a41058c2a013402581d903be05c438c819b0342216c1f6860f00ce05b43bb81f7087e19cc08241f78c1e0134025861503b2077c38c819b06ae0fb41ea8a070eee13a4474803f20a607eca3c850f046619bc03681891b4a368c36a936483bf1434a9341d980963cfc5e482030336183c2ee8067009a05b4025877709d2077c0ec825504961f1c3e087330e860bac2ee85130a1601b47fe8443024607da0ecd2d317f60762101c20317910766289806d03b23d52101c6150096068442d8202820b0bac1ab810513b227846768ce108a601b408d85850e62529412787331c0e30ba101c04b03be066c30a86130c1e1774033804d02da1ddc2748bfb0a2601b4aa190b50e224fbc39981f783b204d20efc04d09d227b20d0c7b32a85066e196804a81ab02e4523404b8e32013403384e902da0354025819b110206841f683e903be465c0fb85890b223b5c13885ab282a0f1a0d0c19b1102012c02687192a9a068476b827127760d1c13b838117d207f697983c6834303540cd8881009a012caa689c70b0e019c0b684e90b12162c7ca81a1066e0f343be81fd232e457a0fec4df091e16b43e4845f04e6008a0d0c04d2a9a22041c083351896495443583c700461e0c3d48c468337012c0cd8ed70b7206842848f89284d0686033871903420134025954d01aa271c22c90fe83430134025954d033616e476b80d500ce05b438c827717d2271c4cb878304ee3adc4cb84d90342366476782270f8506860368505044a11920cdc04b01aa013427485890b1643240fe900300a2014c0cd81a12742400c02880670f9e080c1778e2d08b9080e8018051032e4ed20cdc06709d2012c02690c901aa16240fe900307261c641f48277272a3adc0cd8299052601b410141fd89d203542c5871903fa1e143c192bf277507f638c93bb01aa012c13b925900da13a402691810b0e43242c4806702da1c640fe84d908da12f422f803f1d6e089601193d104070aa475a41fd89d2162c07681fd070e01220fec4e90b1603b413b804d230243242c4886f0fbe012469393991d6e008c26f85ad08bd012e06a87190096077c9dd41f79102430c80184d91a921efc138876281b3008497d404ba21a036406a84e90096430c3c2878318c5012e02680d907d20fb41ea80670e3203540b682030b7a142451285290cf6271c0fb8361070e012c3d2926a809701343ef8671009507de03382eb009a0fa45128ed707da05b438c947510de15fc3e787df03ee012426c84c903fa11048bc822483ef0bac1af81f7044914a602684e908b60e1c02483930159116e06380ac84070354178804d01b20fb41ea80670e3205b427485890b16400c25e8fe301da03ac26c8393268a116c8ac820306c21e945a98ad516e22ce45818a9f0a521c9a3d2cb79228e27644eb8ce71732300ca0e86410daa40ac5e6420389d24e540fe827b009a0c1c11882290405116e2ac867b08c601b4010939124d62de47c387eb13b2339c676939d1d710cde440804d09d2055c43085bd1dae16e41388d491c6904163f689cd020a3894567425b9c4e164206cc71901b24eea082ce251b4e2a6206cc0d5009a041406c8881070221ac43487830f9e191c76b833717d23daa082c067009a05b442886470d3e067476b40d984b6035406c89d50b7a271c08287831d220122082c067009a03544ea80d90b72096c38c8a2505d63b5c2de816d09d2012426c845b020a4ab222dc02308be105c13d81fd044b0894a1b8ad516ba2dc4796944b16ca254c55d42259f0e2e1418881e9060e0d841fc410589b209bc8bc87c30896279c11284c90afe2ef206cc25b01aa019c026816d09d2156408285b901b203b41c48a250b223d844348e270f4a116a06cc0d5009a019c0b6825b0ab204142de85930e3213a406c4a2581da0e247b0886e81b315640b7804909b2119422d802107f6105c512839305d201b405680d8944b28945bc87ed13b233b475c8f8703d22b5c5b38d8f18322af2082c4e90b12162c076804909b2041212dc71904b64eea4e3c04d0fc214fc887467b82de15644e34459a28e275c5cc81532076411212dc9d51dae09942de859301aa1a443c28067009a05b438c84e9183a0e1c0fc886f04b61f2c3e781ab23ee35d4188803304161f0c265867b05d63a1422c81f3170a) (ReplayFast.packedGroup 6 0xcde19b842c85e729fc5108a4316aa2bbc5af8b050bce17ac36a89b905e511b64e7877288b338943f682b715f911461ee804b068e539a1eec35d00960d1c029806703b60e1c1ee878500e221bc3e587cd08a2116423586972006125c749446b9a2e1d5c07581e488b3014c329858901d6400c9a6445183b6114472686d51c4111460ed80670d2208d402587e913b2277c4eb89e118d2329c5f18d1b134a3934ab48c3708a229dc5a895011e7a2db45ad8b0107c20f8c4638327115243044bb814f26791146033869108a2114e4098b0488a3076c72688130fd2275c68d89df17c630dcab489d918d2327c67383870f0a013c22d81db046a29fc5aa8b5f06be22a45c3837b12ee10fc56b844121760f449cc8abc88831fa44ec8ce716be1cdc53f8c69193e27844d28f0d09ea0f84036920309a218ec0a1814f02a236c455083d1157a0b647e2443f8e6e1b3c70b8ba684331fa44ec8c69193e48ec6d8821d043239021eec34703b60f360258ce4872730340d1803e86bf17ac925435d868e145c0338c1d2776375c12a804f00a619bc0d083c122950cde2f5851901421abc19b8be0868f019c0fb820f8f0a01c4107433787b611aa196c7e913ae346c8cd89d918d2327c5cc89df17c62d3c5358ae5066e146c8d18c370a0d0c5670b9358841f21cc107924d04961f0495d8c0e85e70adc3f889df13ae2f8c5cc92411c71083e3c28bf883ef019c79341b7862a0e8410782f2805f1fb44ec8c69005e167c1ec40678c2618540248067036e1f640fb8960844b19bc37c878a83ef012c060866f0fb21854309860f04aa056c9008122836f019c0ed860f03ee27dc467834700ce076c307804b065a06bc0fb89f707060e543c782350bba0d74440826b00e23f943e087c7044a132c15487ed13ae278468d89a50a36147c8cd86310b4206da1aec06703ee27dc3ff43478096019c0ed8adf03ee27dca72432da14a07de025860f065a07dc2ee806703b606bc10bd4e7119e3d6411a82171d4605b400a840d08162dfc4ec89d713c231a45cc89a5193e530c71c416d82da2dfa10bcae5145a294c5748aef29fa2dfc4ec89e102da31a44d2840d080a4aac4638631115211f493741f780ce085c0fb4337802a2d3c206840b1c710cb603381db0fbe07dca328067065a0fec3ef81f70cde21340ed860f0bba05b45ed87ec865b19bc3ef878f0c2a184c30790bd207a452a133c04b29cd07de3c788731c15041615b829e80cf012c0338105018221f46a7410580ce0e0c309860f009604140fb81af0f0a2204135807112be3f943e087cf208e54dc9be948683ef183c03381f7166e356c26941f7820a012c0338383046a17746ad8785110209ac0388fe50f821f1c2658ce5044a0aa43f689e103ee26945a88f3d0c6108961e183c9208e465c118811106b907de1ca89d713c2346c4d2851f2336146c40981b796ce2d5420686310c72396405185a311f5041685280678c26012c3c2806701821f644b088790de209541258cf30baa2a042218d6480cf183c025806700e207dc08281af036e233c0258b1d15c22bdc59a8c4d15922de418987ed06c6366c4ec89d728ba2a4c6768b99197e00846dc930f04d247aa0dbc1b7020a4eea0dbc0670c1e012c08281af046a17746268b790fda275c0db8d1b143a29dc5808b6315a6147c0508f76836f012c2ee87850c1e019c0388105035e21cc626822503ee10944ec89d713c22694a618f5b03be0bac0db826685d7208456d42679a36146c205840d233631a464f8b9919ce08d41338e391581099e986882104ce2b9a0efc82115c906de84f87551ca90416082926b020a183c174804b020a07dc212806700e21774175832d03be1fb43f482a91f0e09a48a381b714e9077e672823513b2275c4f08ce718d2329c68d89a5193e146c28f919b2986077c320881316a22c045ad8f3d261a1b549ad83271d35077e11a81df16cd0cb630a86130cda29844cb42eba2ca012c2ee810519ca07dc212823513b2275c4f08c691a36269428d851f2336530c42c82eb0b424aac318863508fa128c268811f17290bae03381050096177467289d918d2327c4eb8d1b0a3627844d294c30a3e2e6411a8ad7160a07645b342678daa1cdc3678031174e25dc5c384d1279907de0fb8c4d04ce49aa174c4d3166d099e0fb8c4d0c1e019c03885dd04ce3bac3f682a91e91099e77587e904cb3ab458982038dc22d620fbc2032776080c03380710f0a184c4398a8104d2092c6d987cb26ce07da112cf5f164d080e082926b22ca04142ee860f00ce275c68d93eb0c1e1774409948c820b0e1c0828ff682db275c68d851b119d019e3ef806702da35da033c7df00cd07de02581f704060ba4112882105e9093e1ee8ac8844b009c307804b0aca1854765816f021e407c8f0420395da2b9c56e93f91cad07de5948af515be2c8c56390811559077e05194b083b34a04a58419ba47e18c2082cbc10af25252033c6130c1e30aa026cb4f161e3654598404b809a012c2ff887f2649012e0338ed700961ddc2de8f0880cf13a40258b8f00ce04143bb813581d20122033c04b009e019c2de952680cf041402587770d22076c027804d140e019c274858b0d7e04d486488610a1e066c085861f04f211748638298826b012c0ed804f09d204142c586bf009a076409a853f0a1d)))) (q (q (q (ReplayFast.packedGroup 6 0x327c4eb8b9913be2f8c9598ad3035e07661b58212835f0adc33a8b87119a22a44ab89d10ee6490445180a127560a8c1f381b108f22ae40d28d9880070adc3f689d717320bc4033857116da2d9c0f381d90dba2af40d783610cda09ec00181b3261e0a9456b809b08a1000e15b87ed13ae346c1ae8a7f16aa086436e8abd06be09544ec8c69193e278c45989e119c22e644e08b870006244c4a690bb1d8a13dc1e78ea504223b1c38b8ad70d464c3a10cc2b70fda275c5cc8d910006084e0d9829e80070adc3f689d918d2278c459923d13ae346c1af8255193e2e646768b8711ae38cc5e9800300fe4a3c83c41af8f0621bc33681ae83b30adc3f689d71a362d541af825514fe0d744ec8c69193e278c45989e119c2277c5f189c105e2019c2b8876b170e244c4a6821306c2086476284f5277242ec1e78ea50cda09ec108871703b22b5ca2e8ec71579084611b82110741086615b87ed13b231a44f188b3247a275c68d825506be277c5f1876b170e235c64f8b991c662f4c001924103b201fa109c78310de19b43e6846b0d2e0f547868593217608349ca41e7805e019c02480ed071209ec336830f061215d40bb8119181901ce03980aba9b62c12039ce4d0ae20adc3f689d71a360d7405580730daa079a039c2b70fda27646348c9f13c622cc4f089a513ae346c5cc89df17c6329c61b88590b424aac6c8881314ee2d6c9599067064e0f846fb807303ef48f40fb4073856e1fb44ec8c69194e1684193906714ee36444eb8d1b06be2e644ef8be313c20dac89d90c1129a01cc19b40ab856e1fb44eb8d1b06ba27646348c9f13c622cc4ef8be319ce3934178806714fe2d545b68b5f04aa0d7c36a87370ed62e1c1bd843f04322b5c055878305e60d8491e83a121b6084c39c8e4085e701444b98b5f0daa2db453f886f08b61f3422085932176162c2c4820d05d703ac22b40ab84ee2d7c36a802f00ce0124076838906120c3c656833f02ee05f43e680ab10de21a43b287a71c5215f40e28abc835f11ac7b7416d813e4eec04f82e90fbe019c3be886f07120d8404f802f079a06bc369816d2086083c17581ab046b2de4645416d805e1df43ef806710de0e24369804906c205b44098b5116022d6c5bf8c450dc61b844ec8a9d15722c546348021082e136422f83d5255505b636987df02da3e0a0d7c04b013e0f343ef80670efa21bc1c48361005e1fa411a89d913ae278c6348b991166327c0d78a7716a23cf45b68b01174213d4959923d15a607dc5ad86e920860baa0fbcca718d2419c19388a711b60a845e980a100fd06be229804b0fd2275c5cc83cd0fbe019c3be886f07120d8401781af0dd2410c107881303ed0bae334804b237107de0d58669261e46e456b41af8fbe019c3be886f07120bc4017885910261fa44ec8c69193e278c45989d71a362e64673836114fe2d7c02482b706be1cdc24f923d035e3c349b2867d2772086c85d88a7170e24ec7e783a104fe0cca0d7c3e1163219c4776409f9ab607dc025809f0f7206ba0efd3f51c29027e0fb8827009600bc03381df164e287451f8a7716a22cdc5808ba116c6313403887ed15a627644eb8ce718d233b45cc8d1b1c2e09543dc8aeb08b226ac6368b5b0366027a0efc1df0f72208457041df83ee1ee40338091089600bc0ef8f5b05e61fb44ec89df13ae339c6348ced17c6346c64f835d06be31344108a531582116417590d726b22b9a22ccea110e64d9c3e587d11802218c43242f3989a2de20ecc7ed13ae346c12a835f13b231a464f89e311662e644ef8be319da385c17981d9053a4a3c87941d998d2327c0ec86ae8897012c3dc8f5e84ab103412a43dd90d233eca30435d802a00442908a34868f0dec5d180a125c509562f3851a846b005400891a31469085e7f68e4083430f843708e5727720624036929a82db19c40dc865881fb0f849dc402f80ce012c01780c10f262e5a017c0fd068e2dc4033802f1ec605b41c3943082db1e1443740fd842e1e3c017816d068e019c34888cf018e20bc77c81a11d461164033816d068e085c3c7802f119e031c77c81a11d4603f440b89d717322764673878f018e3be40d08091049609541b087e109d61a440298b5f160a51bc36a82b70542024c45f8535083e112c22181ed1b6e477207ec9d7173227646538ce700ce1e3c34880c706c2099c77c81a100963a8c5058a2d14a62bbca7e8adb15ce0adc36a935b064e4acc11a873301fa3904462890106520a7a11ac04f2a85068633781a10f564f2a10bc16d068e4eea107c6691b91076e793820e836f2b941b18afa82db00bc0ed838702da1e1406382e882db019c60e820e805f012c28b834706ba00bc0d781db24d500be1ae804b068e019c2b883dd0122085ca7386911d4600bc8f788170d222b6c5bf89d918d24aac1ea881317f62baa017c517046a29fc5108a4316aa2bbc58282b706c61fb44ec89d713c631a44798b991a3622cc150835f247a0284256816d0bce0dec461802f11e236c4035c06b036d11467638aa085e7468c35382a2842f0d7403383dd0a2e012c1a38235108a15c4228869127761c4c10b8ea305e610b621686d5285d10b68f7942f0a561fa44ec8c6925560f8c1f085a109ea275c68d919b0bd6179c64f89e1134a2e644ef8be3194e205c1938a53245a22a415b807312e2) (ReplayFast.packedGroup 6 0x4eea01bc0030bfe031401b878d176e06dc43f8864806f00dc03580c701860244a3240c780d6000c2ff80c50eee2192048cd37018900de06280030bfe01ac01b878d176e06dc4324037818a01ac00185ff006e03bc3bb8157009100de062806b018e000c2ff81811a6e024407d804b0eee2194926886b0f961f3c0b1817b119200dc1c5825104964f2c3e3873309c63a8c0c38ead0fd206244ec8ce70cfe50ba0bdc7491ece1f02063c0030bfe03140358181009603ec69b8091018e189c422857114fe290c5b38aef16762c14a378777056e21943f687cb13be275c0b1842317c62e6468d8b5f1c3a37ec98986d51542028c0d98c37127a17dca46413b834e1a62063c0030bfe13ac3f08ccb018e012409d8137121a22fc2c8854500a903ee00185ff018603ec434817b009106063ef8f2a82f7000c2da8a1314ba4eca0a9c5b728b204160d18c0c818b01ac08293bb018a01ac0a980030bfe01c40bd804909b64d243c187c70f7e1f3411594590b120bac2c5417b800617fc1c480ed27ea07943e685b30b15054e00185ff1dbd041608280c3018a000c9108048820b000c2ff80c310d216d409b93b3180a384a07dc0030bfe284c061825910d1031e66582591df1031606280c72775034e3ef879310c9031e00185ff03b5031603580030bfe0e1c3c2886a81871f3400185ff0b6a303a05fc6a918b6388a035c87f0005019e1588e4b13b2275c6738c6919da346c77a8e1720ce09541af88ca8007012c00180671d3e0302017c6f91c91000e03580bf15da524c03381850006019c01787e117e100be03380030fc200bc0248105180102fe01780d300d649ac00187e1005e019c43981de813f1d643e1406b80ce01ac001809f09d6308c04f81532775027e0018211013d02ae33486e90d8d027e0358bb700d6000c04f83810f06031a04fc06b0f06000c03384eb0fc2027c29888bf00d6014411a80a9017e03140618e9902a6031c1b0807104f61f5c0bd818103de0a5c7268ead03d20fe204fc2350096054c035849f00061f84275802f00ce21141fd8415098a12f425b80c70b1216441b0838100e21b04075830305f2176c23c849b0f86097413a87d702f62dec9ba87ed13b2277c4f18e4d19ce33b45f188b301563ab404f95690d5e0e947d080fb048621640a48047170e273c3b9881314422d7c56b8ef5174d08d600184eb00d6106c3c886ac84231f84850415380d6000c3f0806717e101ae033802f009201ac196806b047a19ac11a8067005e000c27587e10092084488382e906c204ec09b88bf0b16107c797859304b6099c8a389d913c631a445981531c8e367c5fa423d80d6019c0178049047a0cb61c281f6847b012c108800309d6019c01787e1009201ac17481370b16164423885db01ee441c11a813b117e107c12d912904ce451c75184250b260fec1998ae7065a1b5411e433380061f8403384eb005e0124035821105d204ec8838235117e107c12d914702a6278c459836109d6187c40b8e46865b27846708a0513b2329c0a989a515ca28b45298adb15ce2bbc71d836918d60c9c2598243245908d60358067005e000c27587e100920844025930b0f0e19bc1b08385027604c409b91150a6a16442c5856f08e2176c08b861f04690bce0dc9288846b08d48e481ab2511096e0539236847b2b9c62e8ae8846f2acc5a7421180ce0614035409f9d5a3ba2035c06b00ce000c0178049020a027c9dd410589d604ec09b825b117d027e00180670fc23002035c00300ce00bc27582108007000c04f806700d62bb40c2949280e731a46768d6909e501ae001809f00d6019c082878d00e606de3e68c22820b038495287cb0f9a08f2035c00300d6019c23481f680d7000c0db804b046e027c0338571119e539c08280911d460bcc5aa8b0500d62bba179c81715ca2b6c5bf89d918d24aac1ea8bfa85d31ddc43741b7809608dc04f80030e2600bc4228571020a06dc2348105009608dc03380030ae221140178713013e06dc0fbc881299106de4678ea329ce06dc7ac94e703ee01ae15b87ed13b2275c4f18c6911e62e6468d88b3193e0d7412a835f06c626ac7d0923d054206cc5c380a111de01ac83c41b7969a1b540db41f795ca282c5168a5315de53f40248ae7056e2dfc08e86d51b2227644eb89e11e1a329c68d89a507c60c9c12a92b903ee0dac5c38ba7085a4c32082c237013e000c01780670fbe4c2c3c3866f009221941b0838505d21b247ac81ab16fe275c5cc810483ef2b945058a5315de53f45738b7f056e27644eb89e31b2231a45cc88b303ed0ba633787870de61eac20e872b02fa048a11bc00300ce061210cc1891dc5084ea4b87ec836f1fa44eb8b99169e2bec0db832d056e084a04fc003176e027c00182370f961f343e782190f1a256c5c780330ad63a2a10cc219000508de0018cc1005e4a940244219805e4dc204fc02f27b5000e001809f2775000e0018381005e019c440886910d61f343c182119f8e01220f3c7650d6906be4608db111460d1c05091de82db1f7c3be807391022192001c09f24d6027c9dd809f05d2027c0b68071079a02ac0398845056e1fb44ec89d713c231a468d89a506ba000c42c85a125560d7c6c883d500da537c4098b6304aa06bc36e8ab925722b4c0d2869f0eae36620d7c2b71b2201b43f689d918d2)) (q (ReplayFast.packedGroup 6 0x14ae2a991ae828f14148f78811104e056416e82db0a0a1bc43ed8c350aea177474f85650a5645d428b8147060515de272803d04e914ae408882702b20b6c29545759022209c0ac82db0aea15dc295c565167a139c40b881315e214ac5b745778aea000c43c8815165e4d4481a45758aea056416e88111546000c40a8a948aeb204437887db186a15d45838003102a2be22bac11f1ce915ae4c489a28a5719bc5f944fd96ea178c5a4428d97962c020acc159051a3df427e8b75103a0eec57744fd82b20a347be84519022141c1ddccc51cc50a3675889e5004a1bc468e828c85170a2c550428da326150475886f10fb605647be8505186a1f9c1dd828d16ae2c1c5ba8b3d02ae2a8a146d1ed10360a32145c28b16090c0e2698b57160e2dd459e8aa315e2406c8c441478ce22fca08fc505023e0b6c0ac87db0de2319c0a3854104ce3314a7e8e6128c5051e3ed811f05b605643788c671cc214140a3855b04ce331429541858fa206e484241478de2141408f82db02b206140a38cc504cd051e3ed82db028d0a2e7328b74830b141408f82db02b21ffc3ed86f105b605647308c35051653dc5ba8b3d030a2a8a145cb070513207456d4147999a009468e411f8b26141422586f10fb630d40a3856b023e000c7be88791e9a1df488082a905ba42bc144828b15f62a5c5988303131e24d470e8ae51f7e32ac5cb925d071212e410843039cb2177474f428b80061f9c2d385a50b323ce451b8a151682299c54a8af915622cbc372801902a2026c05c88e311ce23844728ce71a622e644a2914d0e7a47d46d8428995422af45aa8b0516922c6459d81511db6006404d91b6823f164c0a3856b0de21f6c61a811f23260b74144830315422c141458b751cca2cea181c593028e0a242cc8303077713a413c938a860720445a5428b84f2139c9c542898a0a15ac3ff411f8de21f6c61a85050b26051c2b5855b0a82155c144828b077647bc2ab855b09de20445838abf1aa22a8c58d83032036054400c80b911c22e6470e8af1023e1a121ddcaa1157a2d545828b7516762c647338151056a006404d83bb1f2d0a2e0a385410aae1bc43ed828a8513051c2ab85410de21f6c144828b8ce205d484242898ce21f6c0a382891002350414584fd0fad0a365a58a9515f2114c15a857485130c440a385570a0a112c37887db186a201c1478289051a114485f8577007a3fcc9b444518de21f6c40382a9028e155c2a08c350a0a164c2b5851324b245d422890bd1f2215042ad87e70af216645a584530ae915e65508b0516ea2cec7338cd08aef4bac24883f28aeb3ce45978a9515f22ac480b8019077605447cb41478b2614140a385650ad7221487741478b26000c43c904f04cd048609085652532152c0ac82a90896116c85c86f11f5614143ed8c350ad6051c294456ba0be2c1a0a3c1471546206c54a4147828e09867d98b2c828f051c0efcb4b02972074571414789a6206c5118a4515062afc5788d5f1636012c00c84f312fe260c6348cb91a6223ac45989a1219e052c0ef8261028e423a2b2ce63024213ac9ea87db0c3d14aea3194fc8a5347b45ab41218242331428cce6308b709dc4428f4b068208d641e8d05241a513a090c5050de21f6c61a82350d16503485c905d08b604845988afb171a2b92090c45b20ba41ac5708adf15b60484571445ba0be2a8a11ac23505ba0564a0642358a0a112c37887db0ace4a6422d83fb0469116e812845a8a0f205c578445b96322a8455e8b2b16762d7c22d80191bb61b948b884348a0b1f6c37888911c9230d464088050aba1144643877d217a35cc9ea44d7861a0c1c09b928488a310748f3805308a1134e903931d290513268198b7489772d045a48735168911ae80b8b2e88b72c641f08b5e88b32c1c59e8aa308af2e34578445386de2be2225c7db089602ac3be819f219a1d54a98444b889619a4378819f0d3609e43b787db1aee30d4402843d181642bc8f3841d08a31dfc92e444b833e43343a1875510f24f52220d31d053d107e3858c66868f181432e40a9868e107c02880a8887f53dc216d44d27a90fe68fd8b9f061105be2fe84d70cb904b6088812d02dd022e2a084e70116143ca16851081171504273808b25590f9e5838ad91ca62dd2045c3f30076022a1e7c31319e237121e6c81910362d120dec27b03790cde19b83478a82139c3ee91d519bd0cde0548051027a107c899433389ce4ab2196c83f0ea6378a181c4ef0ab6483c6a842f987fe100c5c442eb91263372133cbe716922d542ca8b2a84bf20f441d83431bc5096e01990f684a31f6c37c8806848713dc596423d807e32cc7c24235a17a4f52115c02105be06e499742118c3a000c31141ef8936174a0f4c881199d079616f8fa683bf097c1b2918e83b727644eb89e118d2346c4d284f3259218c41ea8e08836f12ec2638664830f1c0c2ab8ec0830b35fc578416381120b742ad8ed301bd05663ed8e0282af189c28b8b4b20ba166473a41218b2a39d208fc06d023e02d48da92ae823f2d2c416809681f706d44818905113e011c2f384070a3503be56c87fb154624bc4a29000818f060c3e98a4d0e56123c39840c58cd61d3433b40c38cd23f52048c35f167901ae090811f0541012e596901316c100de1888c7a8007012c00185ff006e0304662911f02b2) (ReplayFast.packedGroup 6 0x2b6469f89e31166088481f8841021a3d841c8805103b5111e01d87cf073217cca27811703ba11720edc03b0f9e1f3458387451a7e27644f18c691166088481f89bb03b655745b092f917f508865838af109a655ea0edc03b207e21042c985cf0bf907160b287450eea1bd406b866f0e5206ec6b087c304de1f8c01f846f083a06e435341bb81ae1f8c59e8b7302ca223458382b70e8a19bc3ba872b16ae1bd4350803903762a8c01081db04de188c11084d3038a06ac64541db967a1d143948b73007e4d3c245848920ba39b422f41bb96e60adc3a2872b03762104111934f169646f476d41bb82a21d143948593091a00fc13786230f862bc42658e1d24ce18ea01ccb3d160e0adc5ab803903762a8c04d81db10822f0482e91be83b700ec583831106a640fc26980ee837700e401d8b3d160e0adc5ab81c115062914511802103762b6469f89d713c62e6468d88b32502076c4208311207e2bc42208dfb04721afa0edcb3d16ae164c7878bc1165a2d2c82e81da837700ec1cc856882cb035c5ab8b7316ea22640dd87330e8623a43a486490f9a1f3c3f184b702ca27643f6843d857a079455141658dea09cc0b28b7518d2329c40a8b4b087a2cb42bb84f5106201b481283110cb603ac1868ad902ee29e45d2443d967a1bd413981651dae143455182bd01361fb44eb8b99088e1944287843d054606ac3534651811204543fd881706c2259c57844478b0e1fec40b8361088d12de5b08b731636218437089d919ce31a440a8b4b096e3b5c33e83d512e9192637a80e88bfb2f4459644b780964e020ddc6f504e6059406b87750cde2dcc3e181bb0d8e0fec25b84e5045644545518b3d057a026c92f41bb81ae06ec0d582730eea1bd43e1866f16e61f8c3948b3d096a450c1158aa3057a026c7b94447aac22bc20ddc2730eea1bd43e181650cde1a9c25b84e50e56111c0bb81ec82cb1dd433787470f86122439440d78dea1dd40b285fd01ae1d1c27087c281af1bd406b80e98372233206bcb7302ca225c58382b711162dd437a87750cde1f3406b86510c92195c3d884db09c61ca43f689d918d206ec074948a83772d2c97c8bfb0a162cb4025896c81af1f340b2888b0bfa2dd437a87750f861d24482881715e206ec06b8e62837705944458b7516e617f43ba86f50f86225c58382b70f9a1f8c3a487ed13b2205c578890519da19bc3d9804903761a9c1038d131bc2264420e8ad9118e0c947d647b38e921f3448294e11cc517f644587b304d32dd43ba866f1d7a40920b2c6f50eea2dcc47d825d04e609bc1348b07056e240401f88f100920e4426d87bf0e8a2dd440b8af1120a1fb44f188b302ca198c2fe8e6282cb2c1c0a18165248a55541d38cc920b523c647d826f0eea1bd4480866f03721a9c36487cd11e21ca43a28b75102e2bc44798905a8b2398a480c74709c21efa47dc6f50eea1f1c271866f03721a9c36487e323cd23cea8f8e6291e337646f048ef85c6153c40748e78e16156c0128fa491cb158494a48db967a2e945d4907c91af32dc239860d09d61624086866f01f1233e20b903c919b19bc8eb48c9903a208c59e8003165d231e0e28fe88edf0b5c3b748bf8efa4452451cc7f07e5227e3aa8c7c90df3b5c8644863903a208c583800315f1218637087e890b73b5c6d748518022004c151484d85be330a383c7071a1520be3ec89cb10f62a14024860916ed1ffe12f8cb30b960d1441f47b98be24e223dbc2d7112a203a3d4c66b0e961e9641d8697092e26b23c9c83f0b963d123c8caf91562274c5a0478ba0be018a3bfc72d0f8a136c23a476f96662bf47f88ae68ec7038443384c710d113fe78784ff20d11d3e40d8b428e6b2a6c5b48b351cca2d3a393c0891721025e00185bb012d116616b82db15520aa422d94ad131e24d45468af701362b6c8438bd3054611641b081b10fb221c4433877d15fd087656e8b0b171a2a3a07fc285050203fc10e92568e331d2c388c66b22cd1b360d889df17c61b7435546c18dde19a436646bf814203ea196c32d04bd1ade2ca8d8c8d6b33ac03d8cb48d6309cc3868f8a8d4f1bd4972432d97860cb2351cbad0d611a6e2ef8e748d0b155c175465d8aba1972341c5c520e519ee0c389c28cbb1c244a1465986c24c3a329c5c50a1d19063aa8bae8c4700e41008eae8c3b22347fc456585b6056221fcb5505161f7421f8ef10182025c83d933f087e3bc404b907b0aca030230ac70b1015105626184151d9110fe5aa828b0fba139c21f8b748c27156c01090d91f960b943e68e3f00a230a43de8fb114e9183e73193d51dae17fe3378775150d0a2e1458b3a8bb304642ec45f78922125c3314577965a16845ba452d950215dc92e413d8fc614b409e88028af301e427a4121823e04820b1c7dd1d39037e2a082dd02c6021c2bc80db01be222490f45eb8d6e445405387808bb71f3c3e68089264d175e24b8299289e14242e945b38fba3aea22bcaa308ae2c1a0b5cc2900a2416432e8665022605aa2d6c7dd0fb6157438184e31122429c7ba805305ae3db492e84c508c516ae804850e8b2322542ae8d548b0b224c2ad82e3216e3a24758880f1bd22cf458d8b690da61bf455f840517022d822bfca6700062a0a2bec68f2071037609e80dc8af3139c3ee855b02c60bfc0729357092e175a2bac1750e9d))) (q (q (ReplayFast.packedGroup 6 0x17242df85cd0926193422d872108b6221441d85bf20bd193644287dd0fb241743ed83110b260774326900704e623c682f878b957e2d845968b6914b21b647448f7a8c9b0464975801f06a9113612b87d9110a20ec41e8119007e0e6463c903f04521f2422685b50c9a1e2a3d2cb350be22d0a226c8850fb24da422685d30aae1e2e3c5880e889b1f6c3ec888526f624a212bc885107620f408c880504ae00fc63c903f04521f2432693690aae110c4788003125242f41dbc0032791095e4428807023200f46be85c90b9a124c1db92eb003e21b41aa41dd910a1bf43aa8257089a1f2c403883b107a046411483b7007e125c2498f7903ba4baa226c7550dfa22143d242578eaa1bf444287c904ae1d5437e88850f921f2c402883b107a19346be811926d200fc226822d1ef1095e6bc89ac8493095c12487c0827b152c37b84191716131c09e49538fb221f46d4494d82d2225c1e549438dfe2982135c26b07060f221dfc7c3077e1efa2b4c49b006615a2333cde3069a362a2afc1690abe199a49ec5c51c3524de34f8d6b1081244e16c954a920b223c42141ef907e07bc41e4901959241942f4800315b123ee09f821091f31c1472448f3869634143d793e9203923c641d9097107923b63348ee6847f175c42040c58e96386461d823f02320312305c761027510ee21d935e8c13182430548d7898e0842463c7d910f6201245bc895193922ae16e91a0914319ac3a1908c8e33301424b87188c17182c024489da5962c8244cc671210922262a988911fb920c6346851290072bc4401827d2319200e33588018e863dba3fdcb6104fa018ca2684e90e861ece104866b0d2e18cc97c832e8f631c2440547798ef21dec02447479bb24572390d06b15e10ee637583b908251c763ed907e8e372d845b48abf055a196235fc70d118d19668058d21179d194613b830c8c671f442e8c72b09821cba2e3c7891f71023604687dd04ee014c103830704b251342b9c7d109d610563958731091e11d2046c277082a0a4c14a8177060e0c3409b808d0091105620a827704121f74183830d01c604dc8f280490c2e1e345cd88010a6a14cc3e88109897a1cc2046c7dd0212023407885410c1a39a220ac7dd04ee401419a82d702ee0a54183822b061a0df40248109011a479407884e70a8214dc46b8414851f1f4475b828f0a1e125c28844a1a07e22142e68f4a81b7156c16e808701b5098659682518ab6071a00fccc50ba2221400f40e3861a0c1c09b8390803f171c66285d108b6164c328870b04c2007c0718b3f166219641728fcb04a22c3c5a78e5d169a207c3d48b5081c7007c66285930ba2116c2e3865104c21c2c0718593198a174422d84a10ae62b249098a928ae733142e8845b0c662a245658e6515b23d342b385730caf207c5694633998a17442c98e73152a206c46d8fdd0ace15cc40f8a9c8ae71d143bb883d0f7e137c81f44a195ee2b0c7398a8c81c7007c66285930ba2116c2e3865104c21c2c1728fcb11f209443ec80e316962c6c59e8b691cba2d8440f87a916dd038e40d8b0d165e2d0c72e881916821ea45a2401f998a164c2e8845b0b8e1944130870b03820bc45638af5163e007c47c87d90d7d007e58e82ab1642297c5198a911f8239640a88ef7130e263c68f8fdd126e23ac49a89a30ace29b405c8ddd2502477c319842500de007c45b88ed06f6038c250857284c3111432b82608d7f206c5964657888a0a1c32b46a799ce31a49eb465b8e3a488a32ccacd166239cc54b4657a8b6206c5658af9167e484c54a4651998a17443288b21163e178c2ef8b2d088a2c72328c5dd198a174432887d910ca21a412c83891c29194666285d108b641743288b4b16ae2b641438aa32126260c64185fd0b262a8c01288a111560624188883d0e6617f458d87dd0e161d545b08d8516d219c40dc81ed0f3a1b22328ccc50ba2171c22d881b20ba2b2c59f8af90fba114c47c8a951fc20c4441e87450c9320645a245fd8fba34f22e3ccc50ba20b8419d90071112126c2e98113191115de5628d95159115be2de80c08ad30c24a9b810d007d14365b48b07157e272457844b784122ef20f0c89703c1122e43f87cd1b2d11be0d5865888bf1f44223c3ed1cf104f69ae813d28cd10f62e19230861702242e3850e84db050440140e98cde123c6f080e884d32c3c2f18b1a84570dfc1834221807e174c13694c083d714ec29a84190add076e16981b9032e071637a827303d503a638d86c681af145428984e70ad900e601c874516ea409401c874316c203a406b8b7303b6088443081c5087a2c6a110c6f50eea09cc3e38747208e1d145ba88e90cde275c5cc8815169603ac60487211ac208ac9a5830b222a0d843fd41db8072035c3ba81c1160e076c604874516ea1ccc5ab87430cde1dd45b08b73056e07144ec8ca7102a2d2c4eb8b9911d203dc5418a230e424d2c56c92e925a23f3c2d2889c83b700e43ba8b73160e0adc604866f0eea1d140e289e311662dd4390921126962b6419283a106c2217a0e2c7ed16e500e601c8268837719bc3ba8ebc80731dd437a80e90f8209bc3df935301ae19bc3508b730e561ca42448d61007e445401c816582fa2332074c6f501d219bc0b287450eea1ca44468b0701ae1bd45b981bb163635843e191dd04ba09bc0e2803b088e) (ReplayFast.packedGroup 6 0x32a422c824f0ffa110c02684019e8e0bd2026c24f08b2110c3fe8885009a164c78e82f4809b22140ee801f0de21c243fe842108b2093c22184010f161c2c369804c8803100482f8b1b0d472cf44ad8b68880339bc596404d809a2ab48448b24809b013463484f320be012a026c965130e0c1402686a306ba0ab45e79309053e0a8450d8b1316d20d7c200851b035a028492944438ffa007c384870b03ba401c3a287af1e220b8c221478b8842093c00f87090de21c2c496893319ce31a4468878b17be401c42b85930e661a8c279900b07c22c4a3c5c01f126623443788459049e1ff4384870b03ba221417a8f1d0c3a164c188948f103a1e2a351caab155e365455b44598ffa093c7f38a0d0fb211641c2863d80921e0c5f884bf05ea1d1474b44598ffa3f9c3ec888508b2219a210c24f003e1c24378870b0da607744428acf156a2c445ac81b1055a10845b087d9088a2ccc2028d950d46263c3b2863c8843077400f86f116b21c2c55a82ad0362108414f836106ee20e4573442183ba007c36986f116b21c2c55a81b1055a10845a687fd16821c245888885125a24c44998c6917c6234479a92cb16b643947a09093164510867a78f4715ce2d6c1bb829f17ca3842127c7fd03ba093c22284210eff2d043a7c81b16c1143611182290efd108600f86f1049e11142108b69003e1bc43fe874e884322140ee801f0e161bc4384824f088a1084413894b12be14345178a57155206c4156844115b6073c226953e8a1b093c222894b12be007c38582ab0de2093c222870903ba209c4b68abf0a1a2724226804b0b0525b63fe801f0e160dbc5e7881b1561257e3fe895e9297093c22287fd1296257e56c881b1595252e44281dd003e1b4c38586f10e12093c2228421129619664988be3197224b46738aa9036237bc0c782ad0cb2074a4a5c4450ffa007c38586d3124e2ac449cc81b157d249e4988be3197224b467381b11bde063c9a18659885244e2210cb11158a2aac5798b131636063c15681b106de48bc32c892d0e6633b46e1883c849f1ff400f8709049e1134210879192da2b72210c24f089a007c378870b03ba108455a8ae716662bf427d8b588843093c226801f0de21c2c2108ae115922bdc557893916691086127844d003e1bc43fe842112be2ba2210c01f0e161ff4127844d084210146f787159562208c553457795961e445714421937a23446ca424f803e1bc4384870b0da6093c58e8b09155a2c9442b81b1080a3122127c24f003e1c247a782f10de21c2c36981dd104e10845188a0f16222b145558a5b15e62c4c58782ad0362073c1f18577124a249c5ea8cb917c631cc80592c50d561c5470b90b08aef063c4fa90d7050a01d48fe4421803e1c24378870b03ba15dc781898b17c610822bbc885049e3d2c2c9801f0e120bc4378870b0da6209c1f084f312f225fc68d8d3106ba0c144a58d950aee073c557494b803e0f84378870b0da62b44a5e8ab6849f1ff400f86f10e121c2c0ee88851296093c56f8ae115ba256c574424f9efe093c4b6c8231619093e4a5895f12b6093c57b495f90462d0a4adce5d0b2641cc17a4957a0be1c824a5cab515ce2bf47818b591b022722455d05f0ffb007c378888526f60302089c81b02251dbe3b1864d8e6a12860bf84598eee0bd2226c885094235ea12bc0191db1044e5a08b0d15622b2c54a8c71163d0146028804f0f29007e12b8885003e3d2c9b08885003e3d2c12b874500060bd200fc2570eba1d140ee88851ada3c3c089879d089a1f64222886710ca05fc40383ad0496084413a801f0ec5113612b87450eba2f0410ec3cd07a62d2a089c2570eba3c3c5e081dd0e8a35b4089801f05e905fe433813f10c9044e10e844d110a201c0ee82570e8a1d746b6817f088a193422c93e502261cd602482110f0a2e5a089cd05022600cc173871b870a0f1a22cc885043a05fc32682570eba07743a28d6d00663414540878500922f04442845920da0e2417a4459827e1162326cfa317e111668e182f482ff095c3a281dd02fe0874226875d1e1e2f042c9864d0e8a077444288050eba3c3c5e085930e66158c1e68ad9157e2d845b48c6f1749110e1e6898082ff08742268885100e201412b8d0502261d747878bc103ba1d146b6803302fe0b9c1e384430a96116454086711a5d110e2b384590f8e110c338903c88b31e041bf82f482ff20142a790e302fe1162326c3cd157e2d845968d5f1ef51166338894a82ff1f4c0bf444d84ae1d745e0874508b60bd68848ea915d5087612b8d05022e1d747878bc103ba1d146b680330b261d6c39987cf0fb21f6c3ee905d05ea113445582950c9a087401187fd07ee1fda226c2570eba3c3c5e081dd0e8a35b43ec8d05021a00cc39989570e350bd612b875d1e1e2f043ee81dd0e8a35b43ec905d0fb61f3c68281170226043401985930eb61ccc4428d6712b6139410e89570fb20bd41e5844c85eb1f6417a82e3089b4ec422642f58fb2018c40c82f4843b116c45582950c9a3e743b784590e6a361410e495b84ae1d747878bc10fba07743a28d6d0fb21f6c3e78d05022e0434019873309b2255c38d88ab052a008c3fe842308c11c6e3ec87db0f9e4f241848361079a1c6c56c4957803e4f22326c2db052911367b093c884af095c3ec8885107620f4226803d1afa)) (q (ReplayFast.packedGroup 6 0x14323c9c89d0e8a4adc82f450d80061d143bb90731bc617242868792914b2774746489d911653da358c27309c61c3435887c90e8a1d543ae8d051ada22160f08167098e435488e83c690df341c3aa8c79219a210c0d18de290b730341a4891290af1b844308bed0cf920e60cf90188ca71824434443d8ca6021465988d30879109e21384f28c273a2430944d5908a13523bfc5170efd183e37289268af713a442d41579022055a1e7c2ab079d0936307940c830b13ac0c24171849a05c2097c4e9025d03762bd80dc900713a443741218aca04823fec0031251023e001808e8ff71e1c456476196922d542ef8b3a82231fec3b041078222041c25b47b996925074550919916751ebeaa08b748f4b1f643cbd2d70f234f9c024478b90fa1f64542886510d21e34a30477fa9ae147c6ca91228edf21ec3ec906d10ce1e3c30447638b42367a3a3d4590e8d1d864018ad88c671fe49308c088b673c2c3f6437986f20914427412f810a16f428740db8fba0b8c06d40dd8b9a3c3c3a98df903fe18cc23a40db82d234ec06e85b2815b0b742ad80271d66036c09780ad01bf139c06f81628e9f0ab436c90aa8e6b06c415686d923491c8602780e28e2b1b2c1a18bc31e1e20ea365c83f0b9e3d1235bc3810789104e3ed84130dd619a4874855b0d47425484246558ac61bdc40740df85ba153c9ab80df0caa3aca0eec1dd09f5056e09f815a8d2713a476b850b0a1e4cac1f486ca8cb30db493c464f85c237a4139855711cd0bfe16d84e905fe156c04393570f9e4fc460a8296883f1f742a0841e8c9b1e042ea428b85162d5231ec4eb0a9e029c963413d827a33e230cc0c10b071f6c76845778aba4a522b9c7db267d13ee27d8003003e4f522b5cb0110322c1a293cad310322b6227dc01f084112862b58638884340dc2108b6c88b340b47878761265911363028ef8846f08dc2758256888b2d5c5968b4b0d6e2a8a12bc01f1cc508de275823704ae21e43ee844327be11142938498888b201493888088887185c3c18ef88843207c5a4425784ae185c210425784ae108643c906c88032c145508ad716aa2cac6b88aee84af1f7430c89610091093e85a857284831e34a5c4237846e283496b423790fa4934836878308d107763ee91052096139c0bc88a4839f19b497f4113a38e446456140bd90322d2a026c4051892365200fc7fd003e1c24089844d0f220904089801f0e16077405e844d039e013455a8ae715fa13ec599404d8482044c00f870b03ba1c24013804d017a3ebc12785dd0de211340e787fd0da62214210823726d61d9447a87210be2116211bc113003e1c2c0ee8709004e013412080bd1f5e11343fe89b7137e33b449a85770482044c00f870b0e12009c02680bd1f5e093c2ee86f1089a1ff444285f10bbe1c8411b8b970b8a1e5c41d41138482073c02681130ffa007c384870b0da607744428b2316122c7c5568af504ae2c742228163165a2b1c4938f3a84af10146f7844f137a2b7c4688f4f113909060e7804d02261ff400f87090e1650646548b09163e2ab458e84051bde26f446892cb04822c820e7c113003e1bc45928ca90226007c3788b25089a1c24026870b004e02f47d781cf0b062da205ec04d09ce02f20e7c113003e1bc4592804d0ffa1c2438580271f5e1e94127404d809a2214881804d08b6044c3fe8f80809b044c3fe801f0e121bc438586d303ba073c026844d16122c7c5568b2515222b1c9c98693058a00644ff8fc1088a206c4c0404d82261ff400f87090de2095c5688b25066e01343d28b691952160a12bc1130ffa3e0400f87fd0e161c5400f87090ffa1e4400f86f10e120cdc3fe8257152a208c54542579a8e232457041cf8226007c38486f10e16077455a8b1116b22c8c54c83371a8e2cca089c7fd039e044c120cf4f0801044e2218241003e1bc40e784ef0ffa1c2c0ee888502265064171905d04ae401c41e883b0622164c478411383ba007c38587090886090427789810ffa044a221c01f039e221422143cb8c9e199a12bc75b0f5e31e449583ca8483073c7f387fd0fb2283431e81cf1fce1f643fe88850941073e3fe8885039e1f6422282410ec6160c6b9864c848309040e784450fb213bc00f87090e1622147a7845b0ace0b9c4044241839e11143ec801f04ae3d3c22d824f0bba09045f883890e69095e0e782570b071ff412785dd0933348c17a4257839e11143ec87fd110a12643b741cf803e1c243fe81cf161a206c58d41cf8ffa073c22d81df039e116c26986590b060f8400f86f10e1622143518b07157e2da4551901b04ad1a8e0e7845b115519660e7858308b61ff400f87090de21b4c44281631ae641743518659169e2cc42028e5d0f72164c70c8b508cb316545e889791a362074a4745838ffa07743bf41cf83ba007c369870b0de21ff422c81cf0883206c5b441cf803e1c2c36981dd104e160c57e8a2f14ae2aa456183e103620ab432c8441039d160e0ee801f0da61c2c37887fd08b21d3c2c1881b15b1160e00f870b07c21b4c0ee882712722a940d88927139248bc2c1445996822ac45a18b4b15f22b2c0d882b3124e48ba221c2d7069623cc41e40bd8ab6007c0ee88850fba058c404824f0bba337c78080bd0a1e14442e691b088432bdc5998b0b155e2cd457089c9124e440c564404d849e) (ReplayFast.packedGroup 6 0x2afc01380db15460ae40d880a90aae4992054cb3d0136030482e9022804f044456c80a915462c6c0138abf01be112c2bb40df803e2dd40888ad9028e009c55f8d5f01522a8c06f8b1a8223044427d41d390622da2088c1110cd62afc0548aa3004e2c6c3a188a102ee1cac3ba857682232c6c55f8d5f01522a8c0138b6101be2afc0c780a915460b1458d8019004e1f6c37888cd0356074c4838b990efd037e2328b688153009c58d8abf05ce156c0568ad9055a007c5ba80a90dca063c06f8b07064a14044928be31cc6319427483d50a1609345b481b12351037e2ad82e30b0a224c92840a989f60b9c5b086fd04a22c1c0568ad9157e009c00f8b750ab62cf458d81110cd61d0c4508b69031205dc36f81b1080a14043958f8d1249009e1fb802701520ccc59680df27fa0eec1998b2d09ce204c1d78b6e8777009c0548333165a037c56c8abf055a139c2a78b1b16d21b7c1dd8b61031e1d3c2c28909136e2c1c39a9029064a10a463243bb804e02a41998b2d01be4ff427387dd0e3e13ea199c4ef05cf007c2288b748597205c44e40a9803e02a40b5c3bb281904860a882cb017102a619b80a90a8225a42258f4305cd02a627385410fba05ac0908abf1abe2a8c15c8b1b0032036c05493350b9a16e473142f58a8226b419940a987f615045ab8b1b15460f5424b84351ed225ac03680a911d602ec0a88f43160d048609084e70a821f740b5d133262e14da090c3fb157e357c5b084e70a82048456c816b05ce3d0c5b490290e9e26da0b5c5410fba328c8d883328243007c5ba8abf15460ae406d89ad028e2da48178eb7011a246206dcabf083e2c6c00f8121124e2da436f80db015a2a8c17a846481b7107c58d8abf0242249c5b486df003e2dd4448802715b2222437e8b61031e05ac59e84050b5a2a8c06d9029160e26dc67685008b5b249c2bb416b957e2b6409088890dfa2d840c7892716d2154c448841f16361f7440482a902d62a8c199801907aa06c467f416b8242139c3ee892716d2222437e8b61157e063c20f8b1b0dbe154c00f8b75112241bc58383250e9e319448489b70e6a10a4814412191220484679801f02d5048620f8b1b157e151c2b08aa3024215de5b486df08c9048655f841f1636158455180190a8e2cf459687db0de2048456c898100f60b14334908521a60f5404d88f082232b645b086eb022225a206dc5531636036c8378d47154511968958b3c883f1c242bb8b690aba033c3db908b15b22a8c0118abf0e122244444865d19762cb41fd8f3716c10fde00f8b74836f1cac39784c108e9033e2ae80cf003e094c94a816b8182398a067c16b0aba1c24448880f09c64b643e680cf0a2203243fb40cf91224b643e687cb0e1242bc493816b0aba203c271825307d20fdc32e80c9019e14ac8f18665036e014c0278624836f49740db8475225e1e543ce821f0e5d0fde2118053098a49720b5c4e311221c242ae802308ca107c2d683f7124e42bc0b545ad91221c242ae88b50b5a4f024b6c895195d231e3ed88c71b752326029804f04223072463c3ed02ea357245ec66923f121ee17188aa8eff37ac59e45758aea1b22112c2d71fbd04d62a0854717ce000408f877f17ce00042c984fb0df213ac3ee866f044a1dd4697896d026920c63ba872a905f19d43f3904d0daa00e45b4475f8ebe4c442c5858f097e01223afc0ed17b1176e13d88bc88b33c3c1a88f0f034e4c1c78785091a5908fe22c82770bb63c3c2dd8833034e08fc69645db84ee20e468c8cb30ebe02242ed8d9910621f5a3c8c7e11df2219c1c392d68f1f18243c8477fa31a331444e476f903a227224cc3f30a210bd62a387dd04a6398c2fd82f4875f19bc18042f59ab216c40604253875e0bd443d88c7093241b412c87830f42094c0244499875e18243c784fa875f12641d7876e89330bd4463870b105e21ec3ec877f131a000c46486050931232600f900f1ac520be17a8709118d0ebe1c183850092182417a84db075e37c217ac2f50eff447c27d42f5939a22742a388c90ac215744e68003105e0bd469185dd0efd20be4c78935139a22742b0800305ea208c4178a951c3a2be24e6c76f07120e1c024887b0fb218245f749cb855a0ae454449c7952a01ec58f476f8ede13ea4e1c783232926e64488553101d1e9643c8fbf08861e9220fc03b09c2125c88d408b883e467c04549ad8fba150479949a3912e09cc2718d9288ab170c22a49a189b625c249cc7d9141a110c49c49978ab633ca4c8c87f131b26bc4c4c60910c92586001938284db209c136882712c125d626184bd0b11181e12580488c07180c303804884073ab41014971910254b24b6c61128ad14c63e08cb10f2913268c6889c84db204426440a78fc62e0c9ae8531014e19c4136471d91261c72435c60910d52586001842092bf1bcc26c87be92b722043be83811f3d1c6e0b0871a92971d64783468391161a0a426c169112e213249cc46925ae21a2498c4f509e644948ff4929897e23ea1dcc7db11260ee2493c5532529244e2a98ca491eb155c83b48f38bde4f3209ec6f709d604f2478c4f7063602da473c81b15e122d637e8c208d9716642ef88b52595096e365825b1c3122b60d8804c913b007c44e48ab8ab6202a3c9c89d0f260ede1db82f4913b2bbca068003201d1e4e3c98af110ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45a17fcde9003e0bfc097835711d24f8401f43e781de0004274802707ce2a8c172812f0c2a23a43e587cf254e48cc024820901da4f8c18743e7800203bc274850f00da009c6f48b07003e2dd45ab82b5289a1f7459e8a6d11c633b47298db515b103be5ab82e709de156c6a88aa301de0f9c583801f16ea35fc0ab882d15e10f9e21480ef85ce009c32782e70ab60f9c0778ad887cf007c5ba82e70aae156c5ab84ef1aa22c6c5518b0702a22da43658b4b09f635fc6da8af0834f007c0b540ef96d22a8c27785410aae354458d83bb133e250448f88e101de0f9c583850107ed03be55182af16ae09f401381c1148a2a0c0c481a7160e05445368dd324e609fc07783a706d6196220fc91d04c5069e0d3802687cf107c27785571aa20f9c58d441f95460abc060844487cf145c01384250c9e159a1ddc4051a36376a1c7cd170eb253c20cac6df03290b0633582c0868f21fc1c7853d0f360d1a1c7c87f08990b8643f87850c1232143c180490d321a7443f81610bee000c3d187a10e36198c33285030bb109861f6845f0a2505060a0815a849b19bc41841a79bd21c2c17082730ab6155c9df41a38dea4d4a0cac4050ece31020a9cc51060904ce4ef8d31239d037e0018a3681171fa44ec8c69224a3c3470b91fc80030004001801f01bd000676b800109f61dd4aba4001800616c45ab8ed7003e2dd401380010aae37a4583801705520b9416d8aa315b205440458b3d281a000c76b827b02a60d841c7839119ae024c27d813319bd054e76b8c8d23f6479466f408b89d200042ab8003004e3b5c2d8801705ca37a4583801f16ea2d5c55180631afe2bc413d87d70ce6246200bc003003e009c2ab8de9160e2d5c1378b750e16202c73f87cb167a184c551809b056a35fc0a88af1032a0d640f981ab002e00d670082a28003000c0008b6116d2009c76b826f0b7213a400f8b750e162c6c04586d7167a00d43e58063022e2b640a9855b04a22c1c15588130a0e2dbc5438765142e12644db806d19da0f9a0a9cb3d15460094157809b03e206ac35d91a8822f1c2c17f80250b01018e01382db00c500d600185b1004e00040458b3d16ae3b5c274801f16ea3b44583803505ca2a8c6bf842d15e100d6001802704de1c2c4558025032a07ca000c0030346045c01a8b75178200046964117800601c41dd8026806b000c01a866b270504163b48e28806b209c00181a316d2045c0828b7302a62b644ac94591dae2d5c596841f18fa1a5c55f83d50dba00d2082c003004e041406041538006054c40b8af10c6e25820a9c00304fa209c0d181170ae215fc5838325034e2cb40608b7308c62d5c2db800303462da40a98c0d157e062436e92f0834f000c0d18b691dae16f44a58105181a2c6c0138abf03122dcc36f92f08347000c08b85710afe19a4130845b16e6068c5ab86e9034e115c231824d1659118e56c8b75160e29143f689d919da4ae41f341a7978200048fb41a38006098422d8b73160e045c2c98a23148a15c42bf94590b6a16c40d38b75165a2b640d18abf08c62c6c73883d50b65118e73b86e70d11068e2da94590346000c33495310581116e00180270cd21c14792810502d50986334800304c2116c214845688b7000467b445780062dcc0d38669022e2dd437489591dae1fb44ec8c69083e1a5c1ea9380883f000ca9841a78cd251642db81a7083d10a62c1802684c309846ad800327fa18dc14d42618cd21bbc13081059dae16f4082429b80064f52130c61900061bbc3348f2500724f5208bc003022e2b6414d93f7055e0aac5b98aa3160e1c1413084ef0c310eee38280708537009c55f82c716e5045e1548003022e0a6c0d28027157e0aec5b9429ba60a0a6c01982c0822f067c08b82a907760a4c3e9841f9a2e0b021ddc0330cda0b02000c49707aa164c00185b50b762cb41dd87d30cd21a340008b7305f616cc87c94ea85f70e641498299055201b417d87ec87771a3c5e080031e4a182c0138abf15b22dcc16387ed13b231a400185bb165a164c77d43af81da2f5a0f5c7e303d50cce1be94a508e25582184cc691c2d0c1e335819905810c0e8ae82110b110bf62788282854b315c41d428f8ce606da0fdc22d022a00fa0fcc77b0e5607ec9a740df998a503206dc55d0f6d02a6408828a811b1c0c64d4027803e2dd4046802708a21c0c1f68bfb09f50236013808d15b202a4173855701b62c1c00f870916ea0c945b08b69157e1b640c7850118ca24941ea8cb917c61cd4814801707f6118206dc027011a2b6417385570e12224c7ee40a9803e2dd422884fb003e02a42748e6281531f6c337808d1daa4ff2046c08d003e051c5ba408d84f202a45838b69004e036c55f82b301be07e4046902f07ed0236152802701be07e42a587dd0f6213ec27387dd011a0a3ca3442a5818241ac28c889c83f3152c3ee82dd0f61037e01380df04ae044616e80c11006021c674909081bf2cf40548b07157e0acc5b481b1004e036c5ab80231546054404d80df0182155c274801f0606044426584df09b23adc0fc8361054a24cc67089a514da3a0c31d41f99d160c1c184869303f24afa088c709018213a42ab87f71852118c1f48053276225d42628eb705fa038c4ae8ed681bf2a8c59e8b0716ae41740ab845708b62dd2054c027227e009c74482d716d2) (ReplayFast.packedGroup 6 0x16c02f870901b63a2489f822514d6291c5318a830bd2128209dc041008600ac0228029005a027c5248a190db206c409a8a5714b604ec4d680c1102a299a09dca632ace10146928962826b0acc09d8a4f026a4dbc7d0831106320d84529827706de2a0c3ec87a504a621e443488671376235a09ac3950082010c0158045005200b404f8a490382017402c89451292242c4d281650da61b7c36c8a5b14de033c09a8f4d1506091c0c481b10399091e020804300560114014802d114205ee40c90c0826b29ac413805b00be04d42ab863b0006099a0b2c90b0082010c0158045005200b404f8a4900ba0164ab6413b8082010c0158045005200b404f8a49038209f415f832526de2514485813b14321b64176413b902629dc19282bf26de25144918fad1141027e1238a7b013e05e409d8a4f013e0bfc216413b813e04ec13b83b6813f027c1238a7b02f60624015802d0082010c022802914321b8c15d8274813f027c53d817b03120594541801f2abd059600f8a7f0fb619a402e805900b6017c42282530efa3df42bf8a6b1e2a0aa42cc81ab02ca18ea04fc2bb013e296c373817b031209d204fc02b008a00b40218029008204ec860809f0fbe089e40c8a82813f05ec04f86ed0cd218fa0b2cea70399027e20c8a63082e0fec376817b0cd204ec4a1847702ca1f343ed87df0d8629ec54182bb213617742f885e914ce29ac2c484e328b2089c04f41658276059427d8a7a824b1bb447a88c70f3204920b2c1650cd21064531817b05a22a0c0ba83c085a30d5c2a8855914d6291c2f4907505a233d43f64357a59a13a41a9c81b14cd059609d84170cd205ec4a184770832298c1fd86ed14be0d4c53f87550d2e0f5421d819f149e0b1c1ab803f044e08b43e48bb911162a0c0b2909a86af1064531841707f60ec40ba83c11506426c2d985dd0be2164c4248a6686a705ec1a9819f149d0d4e334817b0312017402c82c72106277c65c81cd03560f0411743519f8e0ec20bdc02b008a00b40218029008204ec860817b102629fa0bdc17b149e091c53d82ff858e00ac022802d008600a402091631432063c37190f51972277c8ed4297803e29fa123c13b09f505ee0bd8a7b003e051c53f417b805600b40208043008a00a409d817b047b06a453f417b848e05ec036802b008a00b40218029008204ec860805900b608f450c8ded13c2278c67088b30176291c14b829305aa295c7d0836f103e15fa14bc31106964dbc52b424785520b34149834b14ad08f6334806d00b2016c3f689df13c234c467080bb148e020c659869d0d320f5436986ed239d05ee0bd8a4705a2091c53f92430532295c188835106a64dbc4a28cd523b61fc473b8a6f0da6296c334823c848f04ec0158045005a010c01480410353204c860417b82f6295c16687ed13c622cc779936e82f70b5414b413b82f629fc1ab813a82cb17a4535413b82f629fc17f81650276051c53d866f00ba01643f489df19721dd436481ab0576075209aca6b1506530ca6f85e9026a298a09dc13b035229ea09dc24705fe0594337805900b61b8c3738a6f14b61d0c13c894305ce04ec98c8a63148e0b448a489e119c20f3e04d80b8848f0bfc0bd8a7f0cde295c0d48a7b059a091c537874317f643341ea818904ea1b9c52d8f0714be16cc3f6859d13c615fc459839f86de3e8213ac2750fd5091e02e8a57035229ec16680590dc60bfc4fc89df197207540d588cd048e1f7c5414339902a15fa0d4c17b14fe051c0b2c1a902ca432c53741658672293c0e0867502ca1f6c53d86e3058e0e7c62782ec82cb0bfc0b2439f858e476a19cc775149e05ec53f82ff0cde01140218041005a00a401583cf1432063c22283f706220ce41f381ab119a1f6c53d86e325e10ce6188805d00b632e440b894714a63c145d883610672295c15f839e888b05ec216ca7f04f610a640b8a5287ef0bfc3ba817b14fe19bc40b8a53061a2ffc39588e907ee03ac3ef8e6287ef23a407580e887cf063c02e8059039a074415f82c7058a1b9452b8a7b148e3a2452d43578fbe08be4088a82835319bc0e0817706ae06a41178830879f1d0c126435782ee0bfc5fd8695049909d662790f482f70bfc0bd8a6f0cde1d2c8828177106105ee17f81c1003e29ec371817b10e622345418a57048f0b3402e805b0fd6278c459836f074905ee33787750e8a1cac39487c10f7e05ec123848904ea0cce63c861c85ff0bfc37882bb14f50bfe17f86f114f50bfe17f86d300ba016475f89df197234c40ea81ab0da619bc02c805f0eea1bcc368914f14b50bfe37486d30cde1f343e787db0d721f8c53d8a6305fe1bcc52d42ff857600ac0168041008601140148a190382016402f87ef13be278465c8d3119c20bb487a843903120f541f08a5f05fe0a642898033289e1ca4395848d044600fa17fc05b00da021c96d8a46827719ac09d42e78cde48a20d3d29f0c69045e16a894c81df0dfc7dd406388e63d42013c827204a4e0c731802701de09ec03140ef904e40949c1802711d1018e19784710ce6411c01f8333075e3fea013ce63067203ac25b401781d61d7a000c2e70002154c01388910e162014031880e8003069c00f93d5003e398c01380ef1bd22c1c5ab800109d2143c03683e715e2546c23882ff154605441e78ad9011200fc2b982db002e)) (q (ReplayFast.packedGroup 6 0xfdc529830506c20d8c06a8a56860b073409a8a6b04d62a0c09d8a630c0a027c52d86db00be016408b87f113be34c421b83fb13c622cc4eb8b991f420a8452b809301aa14ec245846884d704d45358811103a09ac3c941f19fde213a0f6c5fb06a507a608b839e81ab027c08b87f113be34c48e783d514b6017c02c843707f62784670813b14c604d453581cd006a292c02d884d04e6225c5238025017607b40f8806d03120b4c52792f100f60c4452f83c70a7a3c04321851480e30104021802b008a00a40168a49013e296c36d81170fe2277c69889e119c204ec531813514d61f9c01a8a4b00e2299c3808a1901aa181440d8a828277027c52d8517039a045c01a8a4b008a010c020802d005200ac09d8a190dc21fb44ef8d31060a1bd444c413b813e296c28b81cd022e00d45258059008a010c020802d0052017c01587ed0276277c69881e9086e1b6c53982278cd223349448227218107a601a8a4b07f610143608a72839f155421e413583aa04d20c2c4590a260fbc1cc9306826b298c04f8a5b039a045c01a8a4b00b2017c3f6824713be27842ee8d3119c20354537813507f610dc36986db14e6106c33488cd25122a0c40e85e314a6299c0c28350826b027c52d82470bba045c3f689df1a62278467080d514de017c02d89a50c76164c0e687e7006a292c0228043008200b4014802b0d82292436d91cf07aa04d452f859514ce01c40e7413594c6045c02c805b1e0240242a185131cfa291a06aca63013e296c0e6811700b2016c02f86e103a210dc52f83fb1e0240242a180d50a75027e01a8a4b013e29cc09a8a6b03aa298c3388c3283ab075412341358056011401680430052010401a8a4b013e29cc37d81cd119a430411384e30df621fc3be8f191311027e0f4834914ae07341ab8a6b05da15fc541811700ba01140218041005a016c014802b13c2278c4d288b3074a0d841b18a53026a297c20b8a190daa29aca61809f0bba300453f413580b6017c09a4417806a292c22f934085db045c1b782ec86af00d4525870d14ae0d5c53f888b082e2a0c1b782d10daa29bc40c87a914ed105e52b835714fe222c0228043008200b4014802b07ee294c286882121810d5e08b92f706ad0fde43f8991135e1e0c3c74357822e017402d83a520ae0d841b78a53150621fc4d7865286930d5c5298117006a292c02c805b00be0d2452383f714fe0cec4468ca90d62297c53587ed13c233844d280bb0c7601ec2c98d15149d0fde08b87ed006a292c1a48a4706ae294c08b805900b6278467089a5115e00d45258349148e073402d805f07ee29ac31c863b04ea17742cc85a114c6299c52f84eb22ad0fde4138897148e09d45318545121a350c731434984e60d221abc357102e29fa1abc88d06ae31e41a7803514961c341398d05178d0d5e01a8a4b103a2a0c43b870d04e624ac6a48469078d07361ab81cd07cf15fc4118a52839b0d5c0e643cf93461ac43ad8c7886af097c1b082ff14ae0e04541881114fe3d3c6ad8a6b14ce178c12342d1822e0b421a4c2df14e90c6e04981c884bf018c12f426b9e9e29fa12fc11704be0bb452b425f84be29ac1358a7f111a0c6619d87cf00ca15a441e426b848e075418c425f822e00d452582ff14ae09ac53f87ed13c2338412f82750633298c3f0822e85ff045c176d2f71f410b467118cd31f41097e4268a4680c7018c4f081e880c726940318a830afe1f8453182d105da097c17ac81514fd097e43a825e85db29ac2ef94c285a3207c40a8a770e8a29fa13ac11700b2016c1e74063934a1f3c3e6805b00be0dbc52b827514d618e4a6f85dd0bc6164c533858b01d61624031953724f5018e3e685890b1603b40228043008200b4014802b1ab6018c11e427586de295caaf826b8f9e223c19d825f0ad220fa123c11722a507a608b87ec83ab177c2f4857e83a3045c02c805f07c21b8468087ee82671b843f74117822e0adc52b4117822e0ac45274117822e29ac01a8a4b026621142bf82bd148e079452d81d114fe027c0ca86e101060d248d58a6e83a322041a5892b03d1027e2cc809f0fd104ce09982bd148d04ce5418133039b20745294195806a292c36986e10db629bc5398d17117904ce01a8a4b03ca296c0228043008200b4014802b1f524eb450c813314bd045e154803514960ac415e82b7149e291c52b816904e6213408b9197069629fc117816589c2225c13583850c120124331849b12e1054e0cb8b7c827700d452586d30dde054c3f441338dc21fa41f08132813f27844d294de806b00d453d8041008600ac0228029005a027c52486dd00ba016415d81b11402075206ac09301a900d601a8296826b165431d4035826a295c4498041008600ac0228029005a027c524805b0276293c01a8a5b0dbe05948e7830507aa42dc17a8a4714be030403d8a671aa60c6c94b41658082010c0158045005200b404f8a49026a295c09d8a4f006a296c36f896b121e0104021802b008a00a4016809f1492017402c82ad2ad900d6020804300560114014802d013e292402c805b1d1244fc52382ad14c6026c0d8803482770104021802b008a00a4016809f149204d452b816514b606c409d8041008600ac0228029005a027c52486df00ba016402f80610fb21f745418a632ace06544b58a77121e22840c481d082cb) (ReplayFast.packedGroup 6 0x28c451d8ead0d5e316c43041d183a228a20f6c01300223dca0e8c6dd03a107a61648013001e004400a8c6b1b4e28ec4ef89e11a622f8c6708cdb016e28fc03d87010cd61d0c5198f0714622fec36d8ec282ff05fc4468a431102076a0eac2d30e023d220bfc17f145604d45208013002a28bc0e78a43056e31ac51d81d50da61b6c36e8a311452227c3aa81a50fa644b434f89db14660f541f588410b260bea0eaca2f026a290415b81d4839f073c0edc8111489075609a8a4103a31fac4ef8be32ad1073e0018815146d073615b8a4082ff04d452082b102fe07164eb81a9973221420bfd137026b21e409a417b976208241ad413b912628ba04fc17b148a05fc43c813b146e004400a817f02de14944c7893502f629143ec809f100e0666154885082ff05fc5204195903e28fa0bfc13b146e05fc40a8a4282ff3bbc36a8a3b0db628c40bd8a45013e145c009801510e61d546fe87cb06ba262c5f186b30eca219484f88670f8205fc25c860682f704ec40d8a3682df17c42ef800104a628e20adc66d1be504ee00880150006291409d8a4102b628e42f4852311a227843f4813b1482056c51c8003148a005400885e90a4623444f08e251476004c4c58be319b628fc3a1866b013e1b7451491f91b5a28aa0adc13b1482000c522809f0a2e004c008801502de28c48d1835d24be1b7436a898b145228ec5f18cdb147e1d0c33589a323f2056a0b7c013002a1b6c61c87e882b728bc1618a2a821f224406085b10a56154c27184ab02de043c1f8911a8277000c09aca450267007c08bc8111485035651d800f0e161cd4514409f8da63bba031c51b165d017e577881515c5016e80788231691016640a86a9168501164808acc80871d14446883d003e0cec5768d5b104600d2020c70d26a500d600f8b46805b1be43c3866f0fb606e436440078052001c00788ca805300a453d829710220ce2015c2ab19ad00a602f8035149600ac01680410086011401480591432016c36a81b914e5016e015802d0082010c022802900b6430440c81170fd6016c1db89e31166018c52b82d106c2017c08b936f06223f0a031ca83005600b40208043008a00a402c8a1900be06ac08b888112b60e0452489b50eca097c433405b822e1fac4eb8b9900be06ac02d8a5321320f9a02dc11700be06ac3f589d71732371c015802d0082010c022802900b2286408b805f0356016c52489b50eca217a02ec33b0c39016e01a8a4b0372017a02cc045008601040168029005601643a187550479016602c8a57013e00d4525870100be06ac08b805d00b6018c54180d506c20e944a2892f13564c3c5298a4f191e0fda031c05914ae00d45258701008a010c020802d005200ac0318a4f23f219ac0bd40d590fe09243048c8517f9016602c8a5f013e00d4525870100be09cc44b8d0701aa04cc541813513424d4c538838502ea0b8209ac09f02662a0c02c8a5f215a017c0d581170eb20e3c2e18a47068e298c13a809b24d904ce04f805914be00d45258701112e09cc683955f01ab1d5463c893c80b3045c02c87ec80c7017c0d581e906de54cc4a24059813e00d4525870100be06ac08b805900b6275c4f08b9919c2018c52b8273112e341c06a909914a63ea48238a4f2982487452340d5813e018c52b857f12a20bd2031c9e31166275c5cc805f0356045c4d58fa103d2294c1b0806307ee2a0a04fca6b013e295c176857f1506045c0ea8a630fc20bfc1b087ed048e27842ee89a51802537c2cc8a7e813f027c440888d2abe2a0a04fc0450086010401680290056027c53f80d50e8606a206aca6b006a292c139809f14fe03540ea8a630e02017c658935304921f249b48a71026a04ec09987cb1edd04ee3e88bfc826b4b5c11741339a9a352c823842881ab00d452587010eae1f2424881990d3d027e01a8a4b0e021d5498a8f5d00e331e441e405f806a292c03886f5027607448048a63026a29ac0ca8a4700e2017c5378669039e29fc40b830114a5017e09989df1a6201c409d8a63026a29ac0ca8a470a9200d452580a707f60744804809f14b6073402c805f0dc210cc1ea86710d9203546308a7e81ab027c52d86e113b2339c01a8a4b01aa065452382df00e201140218041005a00a4015877521824b0c0c481c48267027c52d8117008a010c020802d005200ac0ad81331431056e038813b14c604d45358195148e152401a8a4b014e106c0e880d505be0734334884d04e6225c0ad8e9508a90746038809f14b6073401a8a4b008a010c020802d005200ac52f81d114de1bbc113419580e2027c52d81cd022e00d4525805900b6017c0ca8a5f04d61fb20cac0d500e204ec531813514d6073408b805900b6402429e819513c2338405c809303d9065601a8a4b1b4e076c52740d58276298c09a8a6b013e296c08b8a5701aa291c18290090a7a0d246d387f1149e0c2c0ca4349822e016402d89e113c6338445980b903d2024c6498a82860b027c52d8a5701aa291c03881cd022e00d4525805900b6017c52f914704d707444ef89e114de34c467086c101760fec03d843125de293a06ac13514d6073408b87ed13c622cc06a8fa083db324c29a81ed150503561b080351496213452b836f06c62a0c1fb8a5280e3027c52d8041008600ac0228029005a292436d813514d60734038826b1506))) (q (q (ReplayFast.packedGroup 6 0x3562028bdb298d034e1a0920903dd02de39884bf0829004e44084430025027e33885ea811b06b40d98ab680bf220400182d5192a0e040468fd302ba03c202dc05b00bd023619a86b6804b208c57840158b263462009c6910091003e00781cf1485003e0098a2f1952003a009c02514820adc428893513c600945bf8a40801f0094520800f144e38dc0078a27004a29044eb8b99057a2142008c2730dea21ba007c0d5016e29140128a41002600444eb8b99001e28bc1b7899c801f28cc4ef8d31011a28f40698a2913ae346c1ae80a71462003c51d8b9901b5003e0128a41001e005404f40db81b6214206ac0d31452009452080d514621fb43f486e11476037c15b8a2e81bf023451e86690dea009452082b11456069442d40db81a628a405b8a45004a29040098011054e0ac45168fa9145503560698a29004a29043f680d503ca28ba06ac0250399034e0128a4101aa310c0128a41016e291406986e71462023451e8d1b06ba0b9c11740d5804a0aec52040d3804a290415d802501aa290205bc0251482004c00880d314520aec05b8a31249239da05bc0b7146a023451e80db147619a445f40db804a29040698a290576004c008924923b5034e05b8a3514660094520808d147a004c007801101a628ac06d8a31014e289c1588f9881b7036c0468a3d004a29043708a3b0cd20bca06dc0251482034c51582b101ab07143f740a78df610642a680a681a7000c51b80b7146a023451e80d30df64c040ca40d3946602dc51a80d3011a28f40128a41001e005451880d509e625fc69884350da61b8469a8a3a81a7000c51b808d147a164c2ca859d1472290c3028875226220ec0698915176a012424a81310cc502de0018a3714660094520851706ba261c63480b7057a0adc15882bb144e28bc5158a2903ca28c406a84f30b2616743168a4281ab023451e83d507c23bfc51d40b78a2e009452091bd06b9027e3709116804b009404f8d1b06b9027e0468a3d013e28c437b87db001e004447080b7145e03542c880db1226422c5148a2b1466289c15691ba81ab02dc5178979011a28f404f8a310dee28e406a8003044a21f451b8a2b11ea28cc8498a2705c6195206ac0b7145e023451e809f14621bdc3ed80d51456037c64e40d5804a28d451c8a450bd202dc517808d147a027c51886f70fb6005406a851b131e24d40b581992551037e05b813a81ab009451a8a39148a17a40468a3d013e28c437b87db0026005443d8fdb144d02de470809f1462009451a808d147a004c00880d51472037c513868b14560aac151893311a2004400a8523255e17a405b40df801e00440a882b5017103560468a3d013e28c437b87db04a615744438116813f027c0128a35011a28f40078011002a007c4938a43147204cc522800310f23df451b8997055205bc513851d131e23ac05c8151145e256c40b8a2c813f009451a800f002a28cc04f8a2701aa28ec1f080df1472466c4c58d31086a1b940f18a2881bf28cc06a8a3b07c2009451a8011002a007c52192ab12f2346c28e911102de02da06ac09f144e00940468a3d026a104a05bc0df1489027e04f80b7055e28aa05bc09f055202340ac8a3c813f009451a8a33011a28f406a8a3b013e003c008807b016e238468d919a81ab28cc0468a3d001e00441f088f100f628ac06a85651451035651983e1011a28f400780150dca10d44b28c69023e13ca012c08d147a003c008801501aa28ec09a90ed146204f45138025145e044c51486e502fe28cc1f0843512d623ac0908a390a8e4a520bfc08d147a04d42a08cf28227009409e8a27011a28f409a87db0026003c008802f0df228ac85781131f3228ca012c08d147a04d4876813d004a0fd409e8a27011a28f409a90ed1462035451d8a2902fe151c2a08a391466295451582d702b105fe0468a3d026a1f6c6778a2b01aa023451e813521da28c451d86e5027a289c16291a70352241a09ec08d147a04d48768a3101aa28ec009800f0022153c0b18a2b02fe28a4156813c82ff1be490b413d8dca063c4ff411783b6290a06ac0d5146e045c40d8a44822f023451e86eb0cd21f6c43c877d215e15d206ac08d147a1bac3348003027a29140ee8116813f112c515408d83a205fc04f8a3501aa023451d86d70db228c42fe8a28811b027c51a81d102fe035436990af14661f74009800f00220234403880514620aa42a786df144e28a447c8f99145507a64338ef927964b5a06ac1d102fe027c51a8013001e55a44df890f03d228ec0f68227145203548d39343058a28bc4778a26844f55a40f48a3b137e24d44de8c3d03a205fc04f8a35001e00540cc8ca1101a28cc88b8a3083db55a40f48a3b137a30f404f8a3503a205fc0078015145607b42fe82db1462328488b8a3283db28acab489bf145205fc04f8a3503a2058c5138935002600446df41e9937e24d4009801103d228ac151817f013e28d40e88163144e1f7447c82b9145107a64df8935013e28d40e887dd02fe214415482ad1f1e28a20e8ca4103a229140f4809f146a05fc0ea8a3f0006207c51b41e9948228bc15b81ed148107563f08777173611a443341d183aa289c15e81d1057a089c51d81e9045f206451f41e98e8619ac63e81e91455089e009801518d50756009801503da0ac415b82bb145628bc51481e503aa) (ReplayFast.packedGroup 6 0xabc0f48b4105560d646878b0d0dae055c05780d1003e1c2c7688b49215e2be42d285a7165e11ac0a883bb005626a44cf894111c20dac1b6873d24e6001c05c402f85560d640ab80af005e1be47fa8acb215e2be4597846b02a23994000801f16924a740154157967e22442a982ab0e162012068c2ab01a22c7c1ac8dcd152a007c3858ed1169242bc4028af9165e154c0ab8b3f1afe0d4c2ee8e7484bf0aac17288aa81a30aac1ac80d110da2b2a068c339152a0d641a482e504be00041438af90a5e0fd413980d107920e0402d428786722a541ac828706922d2412f800103d22d0419c8a9506b23f2c58683e1165e13cc4bc897d1a3627c4974881709760d4c01685dd052d0ce619c834916910ce641383391596398473143398fce0ce403d84f50556260c6418ed11b0e2be20f4c1e906b3097c43c800086af19ac382880083d307a4194425f8692097a0f4c1e909f50d4e155889d1f7e270c432404d965e06c436f804c86a33ce458f41e98e8619ac15583510eee07a21a8cd230e86094c33582ab0eee219c494872886931f9c01a43298fce0ca21a3cd47165d0ce601a8b48865300d4731431f8a022b2a029c8271cc610848078389070e01243c6849f102a0e0457c8361142a204c72d87cb05561f7c3f08855168e2d0c597945d1562014c5a087430e021ca425a87be80a70adc36a8e2313be275c5f18b9905420a7c0e280a3036649040898cfc809f014c0278210863313b430f431598f22412185ca950bbe2a5a183c879172e14b425c925c860b06c41558bcf245e0d84458800080470fb433d916d0e0616a428a845f00450c0e273917c85ff20cca798b90826704cc56142fb8136408476d413382662b2217cc19521cd054e3ea815285eb011c20f40c98556154c45a40238192008a176c2ab100a22447a6843e85c334cc56c411b810a046a16dc151059e49f43f842d796d60ac456942d396e62d844da8b68802f13a400b944c85a341847078aba858324ac66742ad90ee0e0418c42ab8fb2005c12b4157967e055c57c42a78e9e24b214bcb4304eb3654586426b86463e4a12fc811169104d609a80968493206c0004247822e025a11ed3f3023d00a60148abc81171a94194868080532cec58c8d471541003e0078029011508be01484a8844f00a40078930843f003c01486a6831700a4007818a8417003c01482f883db003c01491fc81f7003c01480fa81ff00a407f41e3805223fa0d7c00f005206ba039c029001e01ca033c00f0052019a0eec0292161076e01491d283a3003c0148314839700a40e541cf8052003c61341cd8052442a0e2c00f005238ca0dfc00f005230c20d6c0290cf106a600780290e7d0676007802914d10666007802914c90656014800f23e9061e01487f482ff00a4256416f805247a20afc02921750576007802921e50566014800f09f104f6007802907b104de0078029227504d60078ba28243003c0148b86822f00a4007837a8227003c01488a88223003c01488c2808f003c0148046821f00a445340f980522312018c029006103be01488c0815300a45d34097805236c2047c02917c1005e27d80170fba1f6c0479039012e1d0c2be83ef114205dc09040978fba1f6c0478553012e078c38589b9021e0b6c4f440978fba1f6c04785532072025c09780cf02264c8a04bc7dd0fb6023c81c81170f9a538421185530f96008c32e89e9224e0c2ca7f87791e25005e3ee87db011e03bc2ab80170fb203e427d8137012e00043e781110151025e2dd85f30e4e45ea00bc7dd0fb6023c0778557026e13ec3ec8001002e1f6c3ee87d9011e03bc07c80970e1e000430980a88267399454440978fba1f6c04780971dae13ec3ec85bb231a2274100856f01f21f3c3e588e9150e48cc26b81bf04160d6200bc76f0fba1f6c04780170269025e3e687dd0fb6023c07785570a1e03e427d81870fb21f3c00f918d113a025c3bc80ed27c60fe207cc7dd0fb6023c0778557026e1f643e787cd026604f48c6889d208e03e4287875f22b21c2412840f989f61f743ed808f01de155c09b81330fb204f48c6889d208e1f3c1d78e8b06fa01243e5856f01f104f63ee87db0c9e023a09bc7cd0b723362099c0ef0fba1f6c047855705ae4992077c4fb01de1d0c160819f0fba1f6c04780ef0f9a1d0c3e581331dae4a9c1818471060e00fc3ec84c9081e03ac47d87f8826703bc3a1819d058103be27d81330e9237e427d81370ef21d9400f87d900021f743ed87cf0e4a04f4077881116ce2cec5af8b1909aa37949b5413d8fb204ee3b78000826713ec09b87790fba1f6c04787d900021f3c76b94ff08e21c94099803f26aa1dba09bc4fb0fba1f6c04787cb012e04dc09d8729217e15ea09dc7cb09f604dc9a787dd0fb6023c76b87d90002025c44e8377003e449c0998587010a463432788111a8904de3e787cd0f961d244cd872b1ac2087c3e287f30f85025e3ee87db011e1f3c3e687cb063e2a1c4f7934f01d6163c3af81150265005e1a287cf0f9a025c00b4135872e00fa099c7cd24b2143c2ab912682431f343e581b70e561de4469874682271f6c0898778819f078c74480ce823f2af45b38b192a5e3d5a089c56111221f7400f825302be044c3308e63022f16c404741138c02398a07acd3921522ad206fc32f091a0a3a06dc13701e9)) (q (ReplayFast.packedGroup 6 0x1a48b440c1808e2472016c2df1f6d00ae9cb8de2805309cca6040238daa3a9410b4019805a05ac014801900562c6419b8022805700a415585570d0a1c24176402380322d9c0148aa11676008c6a38abc804700a401682ab1da21c2c176855305150066014802316be0aac378802b157a00643728b190aae1a14176402b85563b4401540ad822625da00cc6f1055600ac61a801915ad00ae49386f1005200b41768541051500660118b5f031e00a455082b90de20aac4498685215e2c6459d80190136055c4ff402980560aac014889320dd00a6060802901921c2405640c9960a2af45b381b1005a2dd40118b5f15ae24fc384860f16310306378802880c34ec420a4029855622ac16e8ad70046156c154802d10f61ebc55e8b5f16ea206c5a484e900522d9c1538bce80530aac45582dd005a2dd48c68aef103620b45a44023823e0324014802d0f5e008c08f88e51542141456b8b2b00522c140308b3b019e047c01188e50a0a018401687b916e9008e08f8029160a00b45ba806100460aac3d788b5019215840608e3d227a1ee208fc02900c200b4145802d0dfa047c55e825f02d5047e37e8061004600b45ba82ab023e2d9c334908510362d2435181750ab604bc606411f80522c1415981c1005a2dd41b7806100461a8408f823d0eca19ac3a18a51114100a60308023055600a45b386fd1da2224c143402980c22cec0118b1905561bac3348125157a00a448988b721162cac56b90851396056c5504029824a2af433486eb005a00a419480611676008c1558b55186a0ee4128908513962a840d582fa824b0aac768402980522d9c3348125055605ec37e887b1542018459d8023005a4e3c38e90850552026c0d590228053049415586fd10f601840118ed1005105ee155857d122504960308b3b00462c641558b2b01821bac334812512da225445b908b157a201c56b908515420aa40adc1ab01363f42092c02300c20ee4060406180461bf409286690896056c11b80611e861504605817901850186092844b02b62a8456b82ab0dfa32045aa81bd02f62c140168b7500c22caa0dec02d05561bf46408b0502b62a84092844b15ae2d5427e81bd1656099c90941bd82b61bf40bdc54105d9056e092802d1cc61bf43348d2f055618f41d84125824a2af415586fd1902008c58c802d16ea2d9c36f815b0a9e3eac0e38ad7160a2fdc40d8b6d169219ac3a187ad0ffa04bc31e81f90091056e01686fd02b6224c857816a82b71bf40ad412585561bf48cf8ed1024a056e01682ed0a8203047784125805a0aac37e8c811da2467c22582ed0a8210046628ef08047008c381854b024a139c0ad4125805a05aa011c02d004605aa067ca7d198a0c4c44e4023824a008a030ccc520c62272011c02d16ea0aac0118563134e033c40d8b490ffa04bc68b814680472cec381802d05562a840bd81bd271e07a42ab80c11656008c739806115ad07a615582ea837b0aac44a92ce82f700b4155828b0aba22d2011c59304ce155c011402d805a094c00181e9154205ec2a585570ec22cec13381bd165505ee0bd8f4c83d34f9401641bd82f6094c5aa8003000e1a6c7398b05044a2b5a0bdc709005b094c58c81bd1676000c3b08879055607a4136817b1cc22d7c0168b67291a54bc36b8807131e3c8c17289350eca3aaca0e402d84da00b427d426d83d221e413682af1d3e32ac7be8469075a3e8a157c1bd10f20aac5b38287900e0b8c014426d83d2094c0de80030ec209b45b3948d13162f8c0de8b19157a1b7ca978e0c84db094c3be8e9f009e0c1a0f4c253163206f459d80030ec21b4c38586f1157a22b45b341bd837a1ddc27d41bd90f2000c3c8805a82f7000c0038357103e2db20b1c07500fa04d20abc1ab119a13ea0a6c2d51a1903ce2e68f0f0b7640fc07981bc828f19b478340d18b9a3c3c2dd81ff051d02e6163818f18ea476a029c6d52381013694687ea806b398c210898d00a61914435401f8ce605ea003c4fb000e2ac40268acb006a2be415f81e91682063c00f8b49065221e415587771a46205c44e89af124212e492e85010de2247c5a18b99060900d600f8b4906520aac01a8b451baa0b2a01ac04d1596001c55880b9152a0b140f48b41031e007c5a48329006a553c4d489b3182e320c60d889d12b6254c7158b42817307a45a08e89161a0ca40a68b1f07c2094c00f8267000e2ac40268acb031e00d4798404d803e2d24194887904a607a45a080b9168601341128709161a034454a814d02c62c7c1338b2f1b0a397413685dd0f150346194804d044a1c2458680b91686001c55883470652013443c8938809b2be4026889d028e1c2458680b91686007c5a4832910f2094c59f8007156203442278a95080a058c597404d828e1c2458680b916860ca443c800715620aac17889af06a6177496b804c828f02e45a1801f16920ca443c8253167e001c55882ab0fce34ac4028a9501a222741a987a50bba2cbc02689fd06a103467da86868173007c0a38b48806b001c55881e916821f9c36c803516862d2405c8147159502e60f4800706522ac45a086e5161a1b645a193e5152a3df4154910104a61f9c01a8267163e063c6c6402f963e304c58640078fce00d400380d104ce094c2288b48800f001c54a802b8e16097a003c2ab06b221b4565802f1686) (ReplayFast.packedGroup 6 0x1e1c3398bc50d5a060c08480c682db398c0b68361000e2d1c0088b4b0ce605343f689d718be2e6468d81e103ce2cbc3f18ed50295079e0038b4700222cfc3398b4b02da0d840a687ed13ae317c40e85e915c6213c10487650e8a1caa0f0c7cd201245d428d884f07f634420a6c007168e0adc15e82bb05622be454a8ab115960d2c0cb814c82db2d2c0a5877510bd03860368673000e2d1c5a087df0f0e038498585dd016e05f410289b10da21b2496b83fb083a1b4c59786fb0fd22ac44eb80b91a362b2c129852281c31e1c3ef867301c204fe05b813f02fa26c485a40e183c22b8c3c3806d00222cfc0b68af901c202940638acb010e2f1454a8dff201107863c387df0ce6217c604820927be02dc3958cfb0f56197a0dbc8771955059e4398caa828b051404c80b482570f549dc4127824e04ac28f4165814a2b2a0b0d2df1691033e1f78eb681670d041db40359d6e0fbc33b401180222be401a8b491ae62b2c0528f4f15c500aeab581b680230044015825d0f361e7444b875b1a0a31e42e58884805709740038b47047a2b2c0598b0d13462ac416384e3112e033c421855f06222a546548b1f22ee33b44ec91db0055033e0038b47047a2b2c0598b0d13462ac416384e3112e378c13887c90da61bcc5a187ef03ce0042059c23d1596001c5a3816716821b8401a8b49042e02cc558818f019e171411b8b1e819f08f45658167168202cc558818f000e00d45a48217168e1b8444b884306223092059c167006a2d2410b8b4104422d0c0038b470dc2225c0088765047a2b2c0678843062205844268a9519d627644ef8ced17c60a0c50b806d138e02cc597416182ce00d45a48897168208845a180cf10860cec18a8273002209640b081e107520594a2040cf847a2b2c0038b470b2617140678b1f122e2a520b0c01104b205843bc80490f06087210bc23d042d088600887750efa08720f0c897130a0c520b3c03512a22d22008c25d002200ae4a88b40802300440f08897049600ac110864b0f6a0f1a015c24b112e00440038b47047a2b2c01588430e6634140b383c5078e0aa413992251561092e44b8007168e08f4565831118f213843ad83bf0f8a1b4c1398c911561078644b81e118f21724270875b0cc60ef43e241e1912e07841108d050f6a3f5a110c4e1112e362418a87bb1a05078644b802b108607846824011800e2d1c11e8acb05620042067c88f0b8a172c6f185c9069a0882008c26d1cc609b41258011278a00a63a2821c80230d8400884e118f100466548b1f047a2b2c4478007168e138c58680cf1b12210c36985930fde27644eb8c69173209d45a18bcf156200a400842758dd22f445a0426d84960e041c283830c122b8c024825f1106136c4d087c7005636f4233425f902e2d22125c25f0496136c3dd87b5009236241bf900d1691097e12f824b0c1204fc3018625283600d47a78b4884bf0ecc1d683b50cca198c1e5825d806a2d22129c08708d508f601a823c84a3001c5a386e70dba1b8c5868b4302ea2d0211ecd73169108de96091da844b001c5a3822505762ac2112c007168e0adc57c82170552209c139900f1cc60cd41c088810785085e565800705622d1a0e1c8730eaa2ee47a58497207d03ee04c811681630db409040a585e2255c1788007168e0b0c05285dd01f62cfc3028217165d029618982f1000e2d1c161822506c608dc4ec89d713c607a40358ced173222cc6dc8283135637ec94783a10472070c03480b1014908de0038d3f168d08960038b47058608943f58817169221cc7938b430daa1b6c5a08b0d0cda37f2112d28713c5085e3f681e995c6276440b8b4913c622cc4eb8b9919da0c4c0038b47058607a42ee89571e4e085c5a18b3f06c601ac0ec945d0bce4a3c17a83a0842f2b8c40b8b49111614344108b4483d32b8c40b8b4901f6207459f8b4b111614341db40fb95c603ec0038b470586145c0f487ec83f7029c5a141e9800e2d1c5718313058627644eb89e319da2e644598db9050643741b189ab1bf64a3c1d09161038608e403480a5814a098c48d88de81f7001c5a3831304fa0d8c15b8395142a2cbc69f836713b2275c4f18ced1732346c4598db9050626ac1d08189226a06ac0e1823904ba2ac407d86bf04e9071e7fb8ae2806b00d480741bd81460a8409591be831b13dca5b807e82f309ec0c64175837a1bb433481c71be615641f68d5d1a1627cc68b8743033e05dc0ba8179078207a40fd8513006648220fdd15903f60c320fcc5dd20ba3b5c32341e9a31a4eba0e4c4e920121fb44eb8d1b0a36148404d830a838f1f341f686ed1aba05d46dd84e90cd2342c3aa8775084106f6336844683630f5c33e417b8cde51a20a0c6e9028105ae23f8ea082b7055c576800310462d1a0abd0111fed04961c4838700921e0c3a2812f17e212fc092872c825f1d143e5872b024b0bdc41e411f8fc2110c4d7879681a70d0413b81ef01a605dca2741138152205450a406b93c622cc4eb8b9906da01ac1d14035904e398c81b887f0eee00d2008ca950592271c58f84e3161a138463c80cf062a164c008811313b1004616488970fde33ac3708b4300222d02089cb0d163e31a467690eb1cf62d040c48701126d033e399875516821b8472787ee81930adc4ec8ced0506278c45989d717324a3c0e4900101de)))) (q (q (q (ReplayFast.packedGroup 6 0x7b446c818c8213052409383a2803b2f440d3801d073a075a070c08727e102ae33882f2811b0fbc01bc0371081019633487df1e4e05040b3405f8eee21cc3a28bb9024a219c81f83450f963014789405d800e2d1c12886d501c22ac2017c02f02122d22017c05d168601940468b2f02462d2c017805f103a2b8c19d827b1375017e02e8b4300ca023459781230fc60044310841b098e02aa017c05d168601940468b2f0246001c5a3805f159600445a0888d025e18843c0813115620b1c8ed86e3031e48ac4ec873319ce257c654802e826309cc37a8fa2825f223402e8b4300ca02345978123169604bc13990d50676052a097c05d168601940468b2f0246001c5a3805f15962ac48c6922b15c61ccc7e64123a4fe4b5a046c06500ba2d0c00885170c3621dc94e8007168e017c565801100ba2d0c03285170c360ac43f689d717320a7c0d5808d07020e1410884c302460eda046c01100ba2d0c0328517036e186a032c08d165e01745a18165169604c40038b4700be2b2c158881d0fda2b8c4eb8b99111a01941b0837f21360a7c3c083fb079a06ac09789fa80cb01745a181651696004440e806515c5023602e8b4302ca2d2c40e8ae3011a1922032cca900c904c602e8b430bba0594098821c82cb21dc93f87df07b904c62ee805d16860044098905d10ee0602098c5dd00ba2d0c3f1813110ee3caa098cb4b20be023619d805d1686001c5a3805f15960ac44b387e30cde0d8424287890836171c36381ab0da6451202ec1091692023409883811696206402e8b44826304245a48131011a0044032c88d067607bc8e1806482bf223419d8381055a300443388d721aa1e747e64157867621dc1c082ad1422219c32d88d68237001c5a385dd10960c6c299408d82122d240468ca9163d02360038b4702362d0402f8acb1c96046c5a0808d07c2004459f8007168e1b5402f8acb142a27646738c130322055c45c815f1e19055e36a89d919ce304c0c783e11e2e1b544ec8ce7182606446ce89df1a6231a41f08439086a12041ff814d82c613da046c1091692001c5a3805f15962b8c08d8b4100222cfc0988b1f029a417c5a58877165e44245a28b0d0d4228543a287770562019c725804106ea02345ce414da2122d140848b4912ae21dc0ea411b82122d240ef8877023644245a2874b187631e460284970e2104fe2fc8111133104c60848ca91691046e43b8c3e82134034084802b963e209c01584208213001c0088225104e2d1c02f8acb072a2cfc50a87ed0b4227644eb89e118d233b41848d1b134a042473184210ec613d4009838103ee06a459785dd05020d7c31a832b045d04260038b47044a004459f87ed13c226944ec8c690b42209c731842109e60e040fb85dd08f903865a0866b0e0d017e09881091692001c5a382250fda275c68d80e1168a046c0098381165e07dc02f85dd1cb22a52098c10900b5046e731810981c2031c5a240e181c21c4c21040138fc2220400992d70f0a4c6a009c8810fc24c7c00940e180221c4c07083b681e722341a582c081c322340328ca901a5031e1a5861c817b00ac210802b168a02f406380e081e301b40438a6d152903762e780f2818f031c80492df10e62b2c6bd815703d1031e0038b4725be32a456580359a7e2be2015c0c7006a00ac96f8aca8057031c01580dd006a0cf457c80a5038d00ae01a80c7067a2be4015867301e22b2c0528ae31daa215438a40f19c86215430f40c7806a00ac0638b43000e2d1c5a482250fda036e4eb8b9913b233b45a48225000e2d1c1b0867300b60e0457c945d053e2ac40d581790312065c18f40359cc62d2c0158361018e2d0c008803513ae317c5cc8d1b029a036c80491752525036e4ab80f101b62d02078c007168e031c5a186d512ae19cc76a8209169604c43f2403592ae031c5a18007168e00d40a680db26fe2d0206dc14d005619cc0038b470e96042406888411596454401b4035818e2d0c0038b471c4a1fa45a086d30e961eca015c02b1cc600d402d802b8022036c08d917520ba03c45a58007168e031c5a1802b16821b54098c67300222cfc0038b4719521d1457c845301a21cbc395884109824be4188850b0a860b6c54a411b8236001c5a380c7168600ac7128b40823703c406d8b4b0ce6275c62f8ca90e8a1cac3b28453109d03c606d820912ad036e06d88730e2a096c57180f1159504263a5810881e302940fb8af8806b1ddc42f402b8ce6001c5a380f115c6259c3fc831102161d34015803d07de00d47908bfb1596062436992f081e3205c5a4874301e20426068819f0be60fbc6e040f1902e2d2456580a501c332a457c40db81b6259c3fc8139021603c206dc0db0eee077a06dc85f01b6016c571895710a60cf412d816515f1036e33980b70306004406d89eb0c35036e42f8673016e060c02d90710fad031e339816d0fbe1e1c063930b25a602dc0be820502461b2496b80e1204d031e0b687870fbe19cc09f836102da1e1c06384e7021203846048ae304be19cc0b68787018e139c1b081810212038439882051812036c3fd83fb0022001c5a3833d029a03745c8883507160724098811a81c305b43c387df0ce612f46f08415083a4be4246817d02ea1b2407084490a2904260b687870fbe19cc0038b4702461b1c0d581b90da62ac415d9144818f) (ReplayFast.packedGroup 6 0x2d1459790670192022c58686e107c20ff4367814c819300bc57c8007168e004459f802915960294571802b169221cc08f8b2f202a2c7c02f8b4500c62d0401a89d71a36277c5f189d919da31a467382c3142a148428d81290bba3c9c0e88b42811700bc57c8007168e004459f802915960294571802b169221cc08f8b2f202a2c7c02f8b4500c62d0401a89d71a362e644ef8be313b233b46348ce7058628541fd928103a22d0c0b3846f02e501a68ad8635012e0404191828280c700bc57c802915960294571802b1692017c0158b4900522b2c01a89e31166275c68d89df17c627646768c69005e2be40038b4700222cfc0528ae3058628545a28063168601a455889f50dba4ce480a88731dba190458f811f0622164c70b8b2f224a0954084813c80d301a40158b4900522b2c01a89d919da00bc57c8007168e029457182c301033b740e1870106223faa034c02b0eaa2d22031c02b00ca2d22014c063005200ac5a4801110e6390c87780d3076d018e0318007168e004459f8029163e00ac5a4802f15f228545a58957043a09dc1a0929b052a1d141548d190fda164c4ec89e113c6364463489a51166114c03493f1034a2a545a0815100f23a045e890670c760e8c1d285ed042a036a034c02f1696114c0158b49043a1d144ab8007168e2ac4a2e8b4325aa05dc0714063800e2d1c0148b1f00562d240178af900da01a44ab821d0e8a34642c9806280d301b4034859300562d245c9802b16920d041db806b90e6390a034c007168e00a458f802f15f2018e15b8d90805300ac5a480291e1e17342e7806312ae08741008b91051d018e0158160805300ac5a480291a324b7c4ab402980562d2496f802880b3144c0c283ef0d2a17ca015c007168e00444138225201e398c02c8acb04ee018c5a1802b0f9a1f8459787ed13b2339c034859304ce20a4035851307aa3b945a080cf01a901ae008882700d2099c0038b47044a2cfc0178af91cc600ac3f087ed13c23384597805901e22b2a034c02b0f96018c5a18059159640dc0038b4700d21b7436a80c9156101a64138e6300561f845978011167e001c5a38225005e2be43f689d71a360d7c0318b43173207644ef8be313b2329c67387cb00b22b2c4099037102230dc08b804711fa25544e787730d9a02fc3559241142e2ac40408b41064e01ac0c9808b0cfe049c1f2402b904e398c81b877700d2018c5a1900f00b22b2c13b88271cc640dc1128007168e004459f802f15f200ac08e8bdd07122cbc17487ed0bba26ec4eb89e11d6e2e6468d89a508f2365428d8631081a13440ec80ac80d301645659037104e004413380bd0c3d00ae034802a81b702a46fa406981b601a402440dba01e209c731882b206d01a62778059159640dc034831881932d04040c74318f901ae08b8973024200bc57c8011167e08940038b470fda27844d289d9194e31a45e8832720ce069c0a7811280d308940038b470fda018c5a188271cc640dc30b80db2469018e4138e63206e00bc57c8011000e2d1c3ef878700d22c7c1338b7f13b231a403580630192020412740c980c6001c5a388271cc600bc57c801100d22c7c5bf89d918d2099c81b87870fbe403c4648049010313cc1ea866f119e2c345e88b410dd22fea031c007168e209c731802f15f2004459f8069163e2dfc4f089a513ae346c4ec8c6904ce40dc3c3866f0fbe403c5ee838905d21774318806307f6109c81e8b0c80d7209c73190370fbe403c02c817b159501a681b866f104e398c3ef80591596403c05e946880b3209c7319037201e08940038b4700222cfc0178af9142a0c943f68f6513b2275c0c48ced1a360a0c036813f0b26099c2d085a70b4a02f4034849f028201643ef80c906c20ba42ee818301de23640358bdd165e44d472c808080d719bc0248211040e4b5491485132196394202cc0690022209c09f82670b2600bc57c8325044a001c5a38b3f0fda2764676828300da27844d289d71a36277c5f18b4300d630dc02c8b2f094e12cc31c815106062a52035c007168e1b6c12886d5161a2ac41308b4080b32d0c0348011104e04fc1338593005e2be41928225000e2d1c3f689d919da0a0c03689d71a36277c5f18c3700b22cbc2018b0d0a7e16aa034c007168e08940178af90fda278c4598325029605b403483a7254208ec035811680d328540088b3f027e16942d3814b030603bc46c816d0b4200bc57c8325044a001c5a387ed13b233b414189e31166275c5cc814902a2045c040823900d20a8a0c1c011104e04fc13380bd0b2600bc57c8325044a001c5a38b3f0fda2764676828300da278c45989d71a363d94731900f25a227d46e98b41156205441308a9506062cbc2ed829682db004459f813f0b4a169c2d0882704ce164c0178af9064a08940038b470fda2764676828300da278c45989d71a363d9450a88d5012e374c0a88a9501020c0c89a8b2e8297004459f813f0b4a169c0038b47044a00bc57c87ed13c622cc4eb8b99064a3d9450a862b074e4a846e98fcf06da091a09fc13f0283209c7318777206d04fe81b900f005e2be40038b47044a1fb44ec8ca725d21ccc098c6731d7900d60038b47005e00d206ac0bd005e001c5a3845d0532069455882ef04a20354586855922e504be252813e824f1ccc23c873b16920e645dc412581de)) (q (ReplayFast.packedGroup 6 0x4a20c1c5710ba506062b88474800f163c003417b8b16001a0bcc5c1000d03ae075800681db03b400341738b76001a0b6c5bf000d05ae308800682cf17ec00341658b6a001a0b1c60d000d0586238800682bf13ac003415b89d2001a073c0e703a101ce03990fc829b03a4814414b8e020e4a02cc45900b1051615a814482831b5472040098012058a09fc22b0e41002e005818a827b223c333400d801a07b209dc00b03c504a67a7815e824f223c1e741238b9a476208dc4250405044e41780008073000c01c410997420172083d3f700010406a75800081d34134000405f8d8a017a073cc5900bd03962c48006802f005c0ad40e3802e0b5a06fc0171f79037600b82d081af005c16940d5802e035a069c01703d5032600b94028073005c01c40b7802e1afa055c017239101ae00b936c80c7005c177405f802e287a02ec01716d5016e00b8b708067005c2b64003803e1ddc439874520e62ee4001803318f1000e439907300d61d1402f8777000604641aa8229044605ac6b78ee08067123474b40278dc2444a00fc01f0536108200fc01f1cc61ddc013402b856e2e747114027802e007c003881516e2016c7318c090262217c399848f06c20e0458282b7004e12dc1888eb715ae00cc5af915501562d9c36a8e2325e2275c0c48b99197a00aa019c01f00b61d0c0984027803e016c42f8c09041219cc20a80b702621d0c00b84b5003e398c02d838120a204340838007102a2dc458282b706c21ccc5af8027006621543d580e916ce1b5471189d913ae339c5cc867f053e06240d5802a8067005c24f801f000e20545b88a211cc6110c0c0876116762d9c712885d13ae2e6468d93030389009e43f8662803f000ca06801f01da09ec1048673004e1cc47828131177611cc2428390804f000ca06801f01da1de200fc003281a12dc0198003281a018c013801f000650340318027062209ec3fc836100b9009e0018026814b0adc583406380060294019940d00c6007e19f801e814b00cc001940d0756411a031c3110006503413d87af00bb000ca06867304120172019c003281a09ec019847108e61c8c392830f061a0d8424283111d6e017600b8fbd0006018c5b88ad700ba1fb2031c0171f7a20440008b0715b22dfc02ec9d71eca2e645d940338006503402e858d04122eac01984b680bb000c319940c80232dd46548b071546000415b805d16c2018c56c80bd13b233b4052806d010a02e414282831a0a2afc0c48311183e21047878011043902f63f68000814b09ec5ba8aa301ba0c0a031c05d16c23d3c654800104ee4b84072834101c216ec1ea85d7209a4f4c0c4936280bb3d3c02e8341047d01760008ca9160e0adc56c87ed13b233b4031806d22de0172031c30300c309ec06e405d80da021465988410a1219b463b8696805f048c0b240198006018a00bc017113a006400b813a8033000c4118062802f13ec00b8cc5000e006400b8cc50ce6082402e8bc31722259c25b810d01ce0a945ef8871005e018202ec017198a082400380df107621c41244035893612343964017802e001c01a801910e21c5201ac01704ad006640a8018805f0904942402b8ce605e2014c89d15d900060008b7280230d0c10080d2800f018c10e802f15f200a456580a515c600445a0820900562d24031821d0e9619ac0148acb006a27646768007168e00bc57c82c30e5e1cac26092f91b821a5c0c48281009b0c443cf8c3a8023001c5a3802f15f200a4565802b169200d44ec8ced01e203245868063043a31a40088b3f014a2b8c3a280e308f2419c81f8b1f1082164c787820101aa0134031802f15f2004459f8007168e14fc2ac905d1d022a52026c029159600ac5a48007168e00bc57c82c3017a018c10e8745009a093402e8b4281ab018c10e802f15f200a456580a515c608040158b490e8a06240c780d481e30b0c78f40e38192004459f802f15f2001c5a3802915960b0c015803513b233b44f089a513c622cc0318b4b019e20646708c69142a0774018922b12ee265455880f1152a114c07140f182a207342d781a681c7004459f802f15f2001c5a3802915960b0c01a89d919da27844d289e31166018c5a580cf142a025c58680e301e2036c479811681e3018c5a58029159600d44eb8d1b18be004459f85ed109e36ac3b681fb165d038e0318b4b00522b2c01a89d71732317c0038b47005e2be4161801106f207640fd905c819f0c8c135828310964612064c0631696206410e802b169200a4565803513c622cc4f089a513b231a4673802f15f2001c5a38011167e0b0c50a808b163e02f43a280cf07aa0f7c01b8f0f01c6083406440e380c608740178af9000e2d1c0088b3f00522b2c0528ae300562d2450a803513b2339c6348b4b1032022c58f82c3017a1c543a280cf07aa00dc7878201106e1b84720922b0312035655880d384de08ca067c02f00c60044003802b142a2d1c59f8af900522b2c01a89d919ce31a44ef8d31169620640458b1f0dc2278c45989e1134a275c5cc82c30d0219f40c880c913ba133c79492ed0c6210bc54a8b2f07f6150c08d40c983ba1d04135814f138a0dcc1b88e6b008d022e70b90671b3a395c10d81dc80c700ac5a48029159600d44ec8c6919ce00bc57c8007168e004459f80a515c628540318b41202a21cc02f8b1f023e) (ReplayFast.packedGroup 6 0x40fc042821480ef00ec06f87ed13ae346c5cc8c5f0ad6206459b8c070a364a041bc884f03e212c4034c0470ee100de01b817300d1001e0b98745000e2102034c03b026615641148526806f03448f64007800e40fa019c173007617740bd80eb042a0d0c81f83e903f100a6014815b006604e4012403381a200a427391750fa200ec0198ad900022c1c58d8b3d1a7e275c1088d1b04121d146ca81d2806704e4014c03b01a200a4034803715b20004583810115e22d8458d8313017a1b844ec89e1238233b44d280f110462d5c5118ad909de209c0b9808f00662a8c2ee815100ee012201bc81b006d023e0b9830303d6449c0e2403780d2071c01d806902e6016c1db82e10e8a2104451803680d300a401d80d1104e02ac0658ad9020200440768b6f0e8a2dbc0008b5716362c1c0a88da713c2269403589d7173227646768b61144603c40dd8b6903b20354047806901f60652047cda713b2339c05785e50242253c054874100ee166c066808e81db207c05540d58b2e0da2066c11b0361032e40d80ab805200ec06884ef104e05cc01985dd02d6077c06580ab16de2b640008a23160e04040088b6116ae2c6c6d38e8102a21b844ec89e119ce26943678049230a040c8e040ab81a200a401d8173006605ac0ef80cb01560172065c173040e086c3a28161208102ae01d80d101be00a40b980330bba13bc413856b0a4e216440c8a1d162a2d6c370886113b227844f18ced134a22cc07880cf00920a34181808500da08541888230809318d48ad8106806708940bd80e50a86456489380d4805301240148025103600a602483b702e60124068803b20e61d14420831118fe04541aa8f71044608b41f985130a1601b401980cb019a19cc5d8879f03e646349fc80291582037c717404981a200ec02481731e1e02ac0fd8ad900022c1c5ab8b1b167a34fc4eb8d1b259617fc5b440ab809205cc1e981fb0093034401d80490e8a210481f80070156037640d80008157001c06f87ed13ae346c0558b5716362cf496581bb16d102ae40d800782c2001c027c0dd01da1de2024c19f00922dbc40f804916de00ec56c80d101be1fb44ec8ce716c22c6c37086cf167a2d5c5838a2313c226944eb8d1b19da08cc10a8311207e11e4141806d0a26449c07285dd230e461489a81348093206c01d80d101be1fb44eb8233042a012428785130066449c10e80e5025a03b423d88d7268a02ac1c686f5037101260688233042a40fc1888d051e9600ec0368237224e087407280ed009e012446b84c301be1fb44eb82310da608ec07a4237846e142c06680cb00da037c3f689d704621b4c07a8fa50f7a1e9c24e91ad04770e340dcc1b90ba908de0199159043a142a119c0eb043a144c2858085006508c62b585270586470208ac1150216144c8938006842308445b7422f904600a2115c8230f2508a638a81b705fe4102112c15b231603920e1c161065d04e640d815a81c3456410e40d18d0602ce7a783b68113056c08a810b043a144a043c0a9016100ee96f803a80b3218c56d403b80760e641a08059032e1d442e6815b02c2039400381390ef23a5a035c4cd0bc218e202cc0b3007500f60ad81c30a1d00ee01d803d04b620cc068403d977e00ee96f806b007a0164043855904f203844bd803b031208940b984ff01121442112c05900d609e44bd8189010e00ec0708559007a432428a815b01130f5440d8b6101d24d9202cc08904f2016210ec007218a05ea044c08900c20eda044c089042b341442041ef82a618c20e1c15b038a070c285419790360092035c06b032e3c3c3a980d0832f4b7c03581730177206c1e9408f8fda27846708a05134a178c2f285e104d22c1c5b08aa316d2054479480b501760254215808f18d5054e2ef85e3167901ae5df92df1ae600ec01e88410e6601ac5b08b1b0dc2215c72083d503120872035c03b1082341404481970e6600f4035904902a6062407a8e41274501ae10a803b10823414035912703dd085601d8841042a1d6c1f941ef876e206c0f7422196c221745b4421d842a01ac8248d04842b139c28980891a09065e85f80d480b30a6414a819700c500f696f8001007a1d140fd8d19038d00f602e821480771d5422c85f300b219b4420803b007a0a44790421b8ef23b8210bcb07059a2afa10ad2df0001084640f815a840b470400040b186d602c2087c03f1e1e143c08a8840820f16bc087899281c720ec41f823101ca05ec6028b1681bb03ac78d405b80b60064083405b81ba037c40a805b0086207c071410781be03740838043003d041e1028106841b168c2cf8331021e24ea105c6ab0d5206cc105420384061ca2102c81901c5080e0b0803e83f7206c0b941f79036074206ec0dd0562037c154801f04e6061456c8f111a6500b61398d05111a0d3c01641ef81d6001a00bc0171db907b6380866d1edd07ae27390a283d305e40f440c382be030a0f4c16d007d079e0bb813e83c7057c3f1848283c32234aac41df82d6058c02441d7911a074641e883b02da31e20e4c5a30af1071e40e8028838b0394a44800683874314801951702f506de2ac8cd8835319c418041a5829e052412341938326067e000805d903201720c9c0190323207c02e418d84724cca0c5c76918a5061600c80030cad03f637080fc80b320e402c41298026))) (q (q (ReplayFast.packedGroup 6 0x277c69889d918d21b841f08bd1298a18a4a69404580222c1c15b8007165a00945ab8b6113b231a483383b713c622cc4eb8d1b173233b45118b3d0122179c02f80451c2e03c404b80a9022e02c47e783a50c56089a02fc011160e0adc0038b2d004a2d5c5b089d918d2419c4f188b313c226946708b6f144609f413b83410342017c0748abf00c601dc2d1814f247a069c1b580ac80ef27646738077010e01aa03bc73912dd01ae15b89e31166275c5cc89d918d2339c150807f01420492031c0af14da018c501405f96361bcc0e0805f1546008416c8d1c80bf278467089d71732054404d82f88023206c9fd801100d600940038e5f16fe27644eb89e113c631a462f8b99134a22cc1db885910324c3450e8b5b0212301c5b19067109e008c1bc876d28ba03e404640118ad64e8c044805f00d62dfc008882713b2275c4f08ce718d233b462f8b99134a4c3440c8a1d0212301c42781e30eca2b4c83380f1245e022c0ee81ab162a48ac8f98ab880231a845bf89d718be2e6468d8819166e0424603851b109e12c4008406b80ee178c03540778ad6021403b85ef0bda001c72f884706de4e8c5bf89d913ae278c6348b991166206450e810916c6008c71881d920ce023e023808d834a24740244085a74602140af80770bba0094003882703c6037c04487ed13b2275c6738c69173200ec40c8ad3180e0a840458093162a027c06940338e6e00ca044c0071cbd021603b85e91c3d01fe39c8fed0cfd01de0128efc80d70094766405f804a47b202ec74b0e561ca40bb94071b8100ee02f8a0880671b3c04b4025804a00047a78032804b00ec02e806b1e9e0092035c03b00c3206c02ec88b02ca057c0b380e28077222c05987451ae600ec7a7866b187620ec63f8de302ca088c2e881810e5d00ee0598d7300b6189c00388270fda27644eb89e319ce31a46768b9911663d3c2698033160e2cb45b08b3d15b24a3c7ec8113114a00ea02ac05b1c89014e5788e8f220a086456c4049874a3a1c1d1403d8946129484d403b95e22c1c51184d3247a387405080a901de23dc46c882302aa072c6e2807f09e900de1b58116806720743c940298bea028c8df40179722080a008c1bd048a01a2003c0110052005c0088001038e00cc00880011036056c0034033833e00460198003002100ce1db90150023004402c801100c22c1a008c0290eaa051c0088197002200f4014803b01be1fb44ec803319da2bc49fe8db90e02062488283b6806700ec0688033007a00440b980290eaa2104024803718fe20ec06f89d717325284029816b03be058c40e83b70ef2139433581710f861c0455384d3179d014e63f831102b605ec072810b00aa00fc6e8853b0a6608b43e5854302963034269918d0da60b6c545403781be1fb44ec89df13ae33b45f18b991a3630b401b881d15d22b7457086db142e461c3b681da80930344294401180521d540a38049007a00cc01d80df104e014c02e87ed13be275c4f08be3173233844d2806114462c6c5b480110db60544035807703b201bc042836d01323f62042c04708da082a037c06f012a02d203bc81f0091018640d804880bb1fb44eb8d1b0882206c58d92cb1679014e02480d123e1012601e80290eaa00ec06f817302b62104046903e807b00f401d82e0807b00ec56c881b0076056c0038526806700ec06f802922c6062401e80490066084c473404980521d544f9903f00c2210201ec02900762b6440d80338dd21d548b189f30cd205d40b9815b1082304411680890216043c126877502f611ec0be85d4805300cc001802880670edc80a8029805200cc01e8af116c20124411815a809300ec0808ad915e22c1c18980bd13b233b4141806d009214fc287882302e5012601d810115b22bc4583831301a202f44ec8ced050601b400080f113c622cc4f089a527fa07045ab8b3d104643741898a2309de209c0b9850f0ab22a8c0a89161063a01246ef83650bce030201ec139007a00cc0e3403d903600a402e853f0076037c0198173007a143c036881d0e8a0b9c5608ae710822ba4188805280bb206c01d80d101be1fb44f188b313c226944eb8d1b13b233b4019802909de209c0b983b7006e0b8461691ed103a1d145708adb15ce210428f80cf01e20c4404980491eca0a0c0a1815118aa01b406c8a8a806f2074a76403380760344019815b09ce45d4030803715b200045118b0702022d845ab8b3d1a7e275c4f18d1b11664b2440f8b6f02261d14420813106221d943ba8779040a035c5b4811d226a08e40bf4037827200ce01480d1104e00dc0008b0716ae00cc0918011207e017403b85931e1e3a042ee881f04f62dbc100808f027e1de203bc037000200cc0148123207e460442083d50e6606a4110405d800e0172019c03b01a200dc0808b61017a27844d28ce113ae346c4ec8ced19ce2d5c5838ad9005200cc40f8b6f0226054c59e80012592288c212907d0ab208a40788593198e07bc0a784a301b611f4240867c80672cf400080d116ae2c1c511803b15b213bc4138173006602145518151013603c46ee804880bb14fc01d8173010a01da01bc0371036001a01bc03700b9023e10081230c463b843e58da1030100de40d8029007605cc0038085006e14fc03bd18101c2143a01bc0d10052001c0198077006d02162ac81b70a1e) (ReplayFast.packedGroup 6 0x288c389882705e2005c56c8e171dea209445280f8802b001401c801500564ff2007c0050e2600940038827005200c400d84d329f2016406f87ed13c622cc4eb8d1b1732317c4ec8c6919ce00ec8f6881d15ce2b04574801105422f3c36a802320ce385c0ec804503ba003c4278ee5039e13c43b6809d02b1006e0188007004a00a406f87ed13b233b46348ce700760014389882705e2006c57a8afb15fa2b0c57f86d51dea229470b81dd001e3b9410682fc80370dbc0128859000a013c018802901be1c4c4138021003600143a287ed13c622cc4eb8d1b1732317c3898011179e0a840ec8037008b17b42f78111008e237c48e804902a218ac8bf8d9080371fb44f188b313ae346c5cc8c5f13b233b4634803b16b22b448338011053e0a8470b928f0152077459a88dd120648ac0af801b008a0de40da40458bba17bc0bd917f24b500860128859000a1d140278031000e00a406f87ed13c622cc4eb8b9918be00ec5918b25179e008c0ec8021006f213c3b281308043278c459802108f200ce81f84b68063001c012802901be1fb44eb8d1b1732317c4ec8c6919ce0014413802b29f2134c01d871323da20745738ac10022022c57082e715b900ae0028745037500a600280170512001400b84d3000e009400a94f904fa209c8f6881d15ce282c57482b716fe517436a89d913ae27844f1802b19ce317c4d288b3036622940118021109e4c343b681a500c500862f685ef011d005e3a2804f06823464328817902da55aa00ac0050e8a1dd433792150e5605842f9817903fe005a006c59f033500160cf8005001a206c5b74005876e00340128b6f16a2301c0848b0116fe275c62f8b991a36004459b8005002a2d8c00e945d1571005613d80c2802317a4014884f213636ac12281f100d100360068005004a20645838b5716fe2764634801500222b6470b8b6916fe275c5cc82b703b2277c5f189d919da288c00e8abf0dba51744fa8e2906da1da40ae401d8eaa07b2008cb0716fe276463480050eaa00441ea8dca802b2c1c5bf89d919da31a4002875522c623b40c483d500222b6402b83111c0a2102008c4f3002a0eda006c00728a500263f1820e800b067c0088b0716fe00445b7881f13c226944ec8ce7000e0044596802516ae2d845b78b07144600cc986803101be2b640028b690daa1cdc36780f901522474006801d00362a8c55f89e31166277c5f1876b04c6373c090876903163ba458d83fb08121c342a68021001204ac230401b93c233844ec8ced18d201ec07e81cc801b2cb44ec8ce7144627844d2930d0daa1cdc36789d71a36277c5f18ced18d22cf46ca825501b618e40a480e6800b00440188ad9004a037c0038b2d160e2d5c4f089a500664c3467089d919da31a45b08a23000a057c00686e10dc601da006cb2d16c227646349067144633b407880a9117203e448e89e31166277c698801d157e0034551801b014e2c6c0258bd11cae03f421c827f0c5e377a006c9e119c22764676815100de39ec0cc94c4800b00440188ad9004a037c0038b2d160e2d5c4f089a500664c344eb8d1b13b231a45b08b6f14462cf48338821237e426c578800d0da603a43708b1b012202844ec8ced01e2025c48880a907f6275c41086a101be278c4598d1b1732270463481af044e0014203859304f6048401b8fcf048a4c3c1d081ab03ea0c4432685d50e2e079c39980b70f4e210a006cb2d16c22764634906713c226949868b3d213646fc4eb8d1b01222cf40508a2313b233b407880a9012e278c45989d71a362e646348b2d035e0034203824326ca048401b827f04724c3a018c03313be2f8c4ec8c6919ce001c0088b2d004a2d5c5b08b6f160e288c05283b720ce06840228b690daa00c40a88aa300fe2afc1e893391c521da40d24045800e0044596802516ae2d844ec8c6916de00cc0529067076e09f458389e1134a4c344eb8d1b13be32e451181e3167a46fc84d907d0142024472c807f00be03a455f84071b060674035829d073500c617889d919ce2cb45b086d50e6e09f44f089a5261a278c45989df17c6288c41386390062018c08280da8067278c45989df17c627646348ce7000e0044596802516ae2d845b78b07144601145b486d50e6e0edc03c80df0a4e385c367803301f2007448e876b04c6373c08b8769095e02fa03cc02516ae2c1c0038079042e0b3c03f8aa280f32cb45b081a1104227646738b690daa1cdc4ef8be3144601e4551807f157e0f4499c814d28ba06fc243816e80f309f44ec8ce7165a2d845b486d50e6e278c45989df17c631a4511882702a2072403c8031035a02a459e818d026e226a03fc27706820b649f885390526020c0b684dc80f30bc413e8517165a209c5b08b690daa054401889d919ce1cdc4f188b313be2f8c4f08a230ed601e403180a9038251740c3814c8063278c45989d919ce00c203cc151134a33842d180790c7605140974063835a03e495a40318e72338a00ec9d918d2419c4f089a513be32e470b80b9031e00c4077807b26ca3d944bb88bb003901160038011165a00945ab8b6113b231a483389e1134a277c65c8ced160e288c15b804502be078c2938e1701e200c407789771176018c37180b9031e01ec9b28f65003b13c400e406393c233844ec8ced18d2288c03180779636073404f8aa280c7)) (q (ReplayFast.packedGroup 5 0x14412c81fc802b0014139870d111a3424199400b801e004c00580150001002e00b881b0326397c007826500b61fbc4ec8ce7000a22340e887331032002a00bc005111a1d140fb400d800a005c654800c802f00140b4802d05be152409e91cb062900360028127001e004c03080150019004e0098004801b0034000401595b22c6c596804b15461ad45b4400f800a003c01780bb0023001444681d10eba34140f48d56801f001444687750e8a068a006c019000e0642005cb5b1b3a2c52003cf47000b001400c8017002a001476e86410232164c18887550006006c006818501be006400380210c4e060c3f6847918fe27644eb801118d233b468d800f1c2e43c4011881f0502020459b8ab92592102c0054021800a006400a800310e6207c0108b508047207c5b140218ffe08aa00dc01500ca001200ac0050032005400bc003032100560028003001a005400281850032001c00d80df0fda275c5cc89d918d2003c64f91f1103e005c5808b5b166e0764033401b80220eda00bd1f1103e165450e8b0116b62cdc0138d910b6643c43f685df00fa0f8c1ed819913c2426c7b289a50642325c077803d082100560028019016608ac43a832c802321cc08f400f903e2c9a006c0050006001443983b7001343bc1a082770469001600480dd001e016c00280110cd600240128007001a2c1c5968b5715b21fb42ca89d918d233b427983d51b822fec0c486ff00ae013402e400f801e0022008c009000a009400388270022003e411800e8023037402d87131036288c5838b2d16ae2d8456c80bd2306165408989d900fa01d40398f0d03320c841f181dd1c81003e00480dd0012239c00480050e8a009400383411a3209dc2c9800d160e2cb415b8d9100da4a6c0bb830d09ae043401a8182801b206c004c0170192001c002800f002e0054004800d103a2c1a006c007000a003c00b801500124634380881d00a62fac5bf4009804a037c26980050e26001c5788a0b15b62b7c5728ac116fe27644eb89e113c631a46768c5f1732346c4d288b3251e435c91782a1002206ac570800915d251740ec8aa700361c04427904b0eda1094006815d01b623ca00dcb7f13c622cc02240098eea002200ac66b0e8a031474786ff204e0584a0385f30d7a0052007c00f0002071c00bc0050e8a070c002804f006500560bc803e801f00143898025000e209c0078a23160e2cb45ab8b6102260adc5bf89d913ae278c6738c6919da2e64459801516d2005c2698af100462724010801b0626229403982fd03ba217200dd067003500860a783170745006e09d81dd0281005e5bf89d919da31a467382b70226) (q (ReplayFast.packedGroup 4 0x22000c001000a000c00c8877000e07540ab822e800f00640008190800700040028043033e0006000800b000a22343aa8007076d00060028ca90022001400191f1000a016c0008395104e206c5b08a2315b22afc0748b2d23b6063c2ca89d91932065c6738ced07c60bc407f867e801700144468c3b20e61c6463c40079f9a0012000c0050002254400280010eaa1c0498a888d04e6002c68480708003000400380b2800300340028001001e2cf4001c12900060eda007c00d0022003c002801302520eda009c00d00220f4c007c005000232a4063800300722cb456c8b6116ae2da42ca815311b639740f28b1a801b206c008400b800a22343aa936909264732000c00b003a0002005c0f3000900060028ca9001e004c002800b005a00340f2801b00022cb402582650002001402d87ef13b231a4279859303c20eda006c00b001a003c009800500860054132801700362d5c5b08b1b165a42cc63480548037002c40d8017800a00b40eb400b801a003c0098005072a209c0058015002e1ccc68280f700362dbc5ab800114462b645b08b2d15462da4164807b0daa4dfc4ec8ce719da087c36782831042083200dc013001e00340058015002e1d7400282730e1a22346848c79103607a441f4017800a09cc386888d1a1231e402085311086) (ReplayFast.packedGroup 1 0xf800500023d1c008881b0002001440f8b6f025208aa000c0050002031c1db8005111a))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h44 h56 h58 h59 h61 h64 h81 h91 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3097,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1039,Z3899,Z1039,Z1039⟩,Z1751,Z2412⟩,⟨⟨Z443,(R u120 Z3299 120),Z443,Z443⟩,⟨(R (R Z1291 u25 25) u58 58),Z4012,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u6 Z1921 6),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u6 Z651 6),Z3495,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1465,Z4097,Z1465,Z1465⟩,Z2152,(R u120 Z2686 120)⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z3713,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,Z1564,Z2313,(R u120 Z2839 120)⟩⟩,⟨⟨⟨Z187,(R u61 (R u57 Z3123 57) 61),Z187,Z187⟩,⟨(R u70 Z1089 70),Z3935,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1796 u67 67) u97 97),Z2432⟩,⟨⟨(R u27 Z490 27),Z3320,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z4030,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩,(R u7 Z1962 7),Z2594⟩,⟨⟨(R u7 Z694 7),Z3564,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1492,Z4115,Z1492,Z1492⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2736⟩,⟨⟨Z882,Z3759,Z882,Z882⟩,(R Z1609 u64 64),Z2341,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3209 u122 122) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1127 7),Z3973,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1829,Z2464⟩,⟨⟨Z559,Z3375,Z559,Z559⟩,⟨Z1387,Z4049,Z1387,Z1387⟩,(R u71 Z2000 71),Z2632⟩,⟨⟨Z735,Z3614,Z735,Z735⟩,⟨Z1514,Z4133,Z1514,Z1514⟩,Z2252,(R Z2777 u56 56)⟩,⟨⟨Z951,Z3803,Z951,Z951⟩,Z1634,Z2365,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3256,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1174,Z3994,Z1174,Z1174⟩,Z1849,Z2484⟩,⟨⟨Z580,Z3432,Z580,Z580⟩,⟨Z1419,Z4080,Z1419,Z1419⟩,(R u120 Z2051 120),Z2661⟩,⟨⟨Z775,Z3651,Z775,Z775⟩,⟨Z1534,Z4152,Z1534,Z1534⟩,Z2268,Z2797⟩,⟨⟨Z992,Z3863,Z992,Z992⟩,Z1707,Z2384,(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3101 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u81 Z1048 81),Z3907,(R u81 Z1048 81),(R u81 Z1048 81)⟩,Z1758,Z2416⟩,⟨⟨Z466,Z3303,Z466,Z466⟩,⟨Z1296,Z4016,Z1296,Z1296⟩,(R u70 Z1935 70),Z2570⟩,⟨⟨(R u70 Z664 70),Z3509,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1477 u125 125),Z4102,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2161,(R u120 Z2690 120)⟩,⟨⟨Z845,Z3719,Z845,Z845⟩,Z1576,(R Z2323 u125 125),Z2844⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u61 Z3166 61),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1097 70),Z3945,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1803,Z2437⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),Z3328,(R (R (R Z521 u67 67) u73 73) u91 91),(R (R (R Z521 u67 67) u73 73) u91 91)⟩,⟨Z1375,Z4035,Z1375,Z1375⟩,(R u7 Z1971 7),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u7 Z704 7),Z3570,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1497,Z4120,Z1497,Z1497⟩,Z2201,(R Z2747 u125 125)⟩,⟨⟨(R Z897 u66 66),Z3775,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1614,Z2346,(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u61 Z3226 61),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1142 71),Z3980,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1833,Z2469⟩,⟨⟨Z567,Z3382,Z567,Z567⟩,⟨Z1391,Z4053,Z1391,Z1391⟩,Z2005,Z2642⟩,⟨⟨Z749,Z3618,Z749,Z749⟩,⟨Z1519,Z4138,Z1519,Z1519⟩,Z2256,(R u120 Z2783 120)⟩,⟨⟨Z957,Z3818,Z957,Z957⟩,Z1638,Z2369,(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R Z3260 u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u120 Z1196 120),Z3998,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1874 u5 5),(R u121 Z2516 121)⟩,⟨⟨Z610,Z3437,Z610,Z610⟩,⟨(R Z1423 u91 91),Z4084,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u121 Z2096 121),(R u120 Z2674 120)⟩,⟨⟨Z784,Z3658,Z784,Z784⟩,⟨Z1538,Z4157,Z1538,Z1538⟩,Z2272,Z2818⟩,⟨⟨Z998,Z3871,Z998,Z998⟩,Z1730,Z2388,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u61 (R u57 Z3106 57) 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1065 6),Z3917,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1769,Z2421⟩,⟨⟨(R (R Z472 u66 66) u73 73),(R u120 Z3307 120),(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,⟨Z1312,Z4021,Z1312,Z1312⟩,(R u70 Z1944 70),Z2580⟩,⟨⟨(R u70 Z673 70),Z3517,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1481,Z4106,Z1481,Z1481⟩,(R Z2167 u122 122),Z2697⟩,⟨⟨Z863,Z3735,Z863,Z863⟩,(R Z1585 u91 91),(R Z2328 u125 125),Z2849⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1103 70),Z3955,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1821 u44 44),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z528,Z3337,Z528,Z528⟩,⟨(R u27 Z1379 27),Z4039,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1977 7),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z720 71),Z3577,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1505,Z4124,Z1505,Z1505⟩,Z2217,(R Z2752 u125 125)⟩,⟨⟨(R u27 Z907 27),Z3782,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1620,Z2356,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3242,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1150 71),Z3984,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1838,Z2475⟩,⟨⟨Z571,Z3388,Z571,Z571⟩,⟨Z1395,Z4057,Z1395,Z1395⟩,(R Z2034 u56 56),Z2646⟩,⟨⟨Z758,Z3627,Z758,Z758⟩,⟨Z1525,Z4142,Z1525,Z1525⟩,Z2260,Z2787⟩,⟨⟨Z974,Z3825,Z974,Z974⟩,(R u1 Z1653 1),Z2376,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z425,Z3291,Z425,Z425⟩,⟨(R u120 Z1204 120),Z4002,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1886,(R u121 (R u81 Z2529 81) 121)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3446,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨Z1428,Z4089,Z1428,Z1428⟩,Z2135,(R u120 Z2678 120)⟩,⟨⟨Z790,Z3670,Z790,Z790⟩,⟨Z1543,Z4165,Z1543,Z1543⟩,Z2276,(R Z2829 u56 56)⟩,⟨⟨Z1002,Z3876,Z1002,Z1002⟩,(R (R Z1741 u66 66) u97 97),Z2394,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u61 (R u57 Z3116 57) 61),Z161,Z161⟩,⟨(R u6 Z1074 6),Z3925,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1780,Z2427⟩,⟨⟨(R u27 Z480 27),Z3313,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R Z1320 u122 122),Z4025,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1950 70),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3547,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1485,Z4111,Z1485,Z1485⟩,Z2188,Z2727⟩,⟨⟨(R u81 Z875 81),Z3754,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1590,Z2332,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3204,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1116 7),Z3963,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1825 u44 44),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3352,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u27 Z1383 27),Z4043,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z1993 71),Z2625⟩,⟨⟨(R u71 Z727 71),Z3598,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1510,Z4129,Z1510,Z1510⟩,Z2221,Z2760⟩,⟨⟨(R u81 Z928 81),Z3787,(R u81 Z928 81),(R u81 Z928 81)⟩,Z1625,Z2360,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3246,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1156 71),Z3990,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1843,Z2479⟩,⟨⟨Z576,Z3415,Z576,Z576⟩,⟨Z1415,Z4062,Z1415,Z1415⟩,(R u120 Z2043 120),Z2651⟩,⟨⟨Z768,Z3635,Z768,Z768⟩,⟨Z1530,Z4147,Z1530,Z1530⟩,Z2264,(R u120 Z2792 120)⟩,⟨⟨Z982,Z3859,Z982,Z982⟩,Z1698,Z2380,(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z434,(R u120 Z3295 120),Z434,Z434⟩,⟨(R u121 (R u81 Z1251 81) 121),Z4006,(R u121 (R u81 Z1251 81) 121),(R u121 (R u81 Z1251 81) 121)⟩,Z1905,Z2557⟩,⟨⟨(R u6 Z644 6),Z3471,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1457,Z4093,Z1457,Z1457⟩,(R (R Z2143 u44 44) u58 58),Z2682⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z3707,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,(R u27 Z1552 27),Z2306,(R u120 Z2835 120)⟩,⟨⟨Z1032,Z3880,Z1032,Z1032⟩,(R Z1745 u66 66),Z2408,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3098,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u81 Z1041 81),Z3900,(R u81 Z1041 81),(R u81 Z1041 81)⟩,Z1752,Z2413⟩,⟨⟨Z459,Z3300,Z459,Z459⟩,⟨(R (R Z1292 u25 25) u58 58),Z4013,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u6 Z1923 6),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u6 Z653 6),Z3500,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1466,Z4099,Z1466,Z1466⟩,Z2154,Z2687⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z3715,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,Z1569,Z2315,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u61 (R u57 Z3124 57) 61),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u70 Z1091 70),Z3937,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1798 u67 67) u97 97),Z2433⟩,⟨⟨(R u27 Z493 27),Z3321,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),Z4031,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩,(R u7 Z1965 7),Z2601⟩,⟨⟨(R u7 Z695 7),Z3566,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1493,Z4116,Z1493,Z1493⟩,(R (R Z2195 u44 44) u59 59),Z2738⟩,⟨⟨Z884,Z3760,Z884,Z884⟩,(R Z1610 u64 64),Z2342,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3210 u122 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1129 7),Z3975,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1830,Z2465⟩,⟨⟨Z562,Z3376,Z562,Z562⟩,⟨Z1388,Z4050,Z1388,Z1388⟩,(R u71 Z2002 71),Z2637⟩,⟨⟨Z739,Z3615,Z739,Z739⟩,⟨Z1516,Z4134,Z1516,Z1516⟩,Z2253,(R u120 Z2780 120)⟩,⟨⟨Z952,Z3811,Z952,Z952⟩,Z1635,Z2366,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3257,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1186 u56 56),Z3995,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1850,Z2485⟩,⟨⟨(R Z601 u5 5),Z3433,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1420,Z4081,Z1420,Z1420⟩,(R u120 Z2054 120),Z2662⟩,⟨⟨Z777,Z3652,Z777,Z777⟩,⟨(R u27 Z1535 27),Z4153,(R u27 Z1535 27),(R u27 Z1535 27)⟩,Z2269,Z2804⟩,⟨⟨Z994,Z3864,Z994,Z994⟩,Z1710,Z2385,(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3102 u122 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1054 u69 69),Z3911,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1760,Z2418⟩,⟨⟨(R (R Z468 u66 66) u73 73),(R u120 Z3304 120),(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,⟨Z1301,Z4018,Z1301,Z1301⟩,(R u70 Z1938 70),Z2573⟩,⟨⟨(R u70 Z667 70),Z3510,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1478 u125 125),Z4103,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2164 u122 122),(R u120 Z2691 120)⟩,⟨⟨Z856,Z3721,Z856,Z856⟩,(R Z1581 u91 91),(R Z2325 u125 125),Z2845⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u61 Z3167 61),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1099 70),Z3947,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1806,Z2439⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z3331,(R (R (R Z524 u67 67) u73 73) u91 91),(R (R (R Z524 u67 67) u73 73) u91 91)⟩,⟨(R u27 Z1376 27),Z4036,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u7 Z1973 7),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u7 Z706 7),Z3572,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1499,Z4121,Z1499,Z1499⟩,Z2202,(R Z2748 u125 125)⟩,⟨⟨Z898,Z3776,Z898,Z898⟩,Z1615,Z2348,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u61 Z3227 61),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1144 71),Z3981,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1834,Z2470⟩,⟨⟨Z568,Z3384,Z568,Z568⟩,⟨Z1392,Z4054,Z1392,Z1392⟩,Z2011,Z2643⟩,⟨⟨Z751,Z3619,Z751,Z751⟩,⟨Z1520,Z4139,Z1520,Z1520⟩,Z2257,Z2784⟩,⟨⟨Z963,Z3820,Z963,Z963⟩,Z1639,Z2371,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z3261 u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u120 Z1198 120),Z3999,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R Z1876 u5 5),(R u121 Z2519 121)⟩,⟨⟨Z616,Z3439,Z616,Z616⟩,⟨(R Z1424 u91 91),Z4085,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u121 Z2102 121),Z2675⟩,⟨⟨Z786,Z3660,Z786,Z786⟩,⟨(R u27 Z1539 27),Z4159,(R u27 Z1539 27),(R u27 Z1539 27)⟩,Z2273,Z2819⟩,⟨⟨Z999,Z3873,Z999,Z999⟩,Z1731,Z2389,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u61 (R u57 Z3110 57) 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1069 6),Z3919,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1772,Z2422⟩,⟨⟨Z474,(R u120 Z3308 120),Z474,Z474⟩,⟨(R Z1317 u122 122),Z4022,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1946 70),Z2583⟩,⟨⟨(R u70 Z674 70),Z3519,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1482,Z4107,Z1482,Z1482⟩,(R Z2168 u122 122),Z2700⟩,⟨⟨(R Z866 u17 17),Z3746,(R Z866 u17 17),(R Z866 u17 17)⟩,(R Z1586 u91 91),Z2329,Z2850⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3198,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1105,Z3957,Z1105,Z1105⟩,Z1822,(R Z2457 u44 44)⟩,⟨⟨Z548,Z3339,Z548,Z548⟩,⟨(R u27 Z1380 27),Z4040,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u7 Z1978 7),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3578,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1506,Z4125,Z1506,Z1506⟩,Z2218,Z2753⟩,⟨⟨(R u27 Z916 27),Z3783,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1621,Z2357,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3243,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1152 71),Z3987,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1839,Z2476⟩,⟨⟨Z572,Z3390,Z572,Z572⟩,⟨Z1412,Z4058,Z1412,Z1412⟩,(R Z2035 u56 56),Z2647⟩,⟨⟨Z760,Z3629,Z760,Z760⟩,⟨Z1526,Z4144,Z1526,Z1526⟩,Z2261,Z2788⟩,⟨⟨Z975,Z3830,Z975,Z975⟩,(R (R Z1661 u41 41) u49 49),Z2377,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z428,(R u120 Z3292 120),Z428,Z428⟩,⟨(R u120 Z1207 120),Z4003,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1892,(R u121 (R u81 Z2532 81) 121)⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3456,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,⟨(R Z1449 u25 25),Z4090,(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z2679 120)⟩,⟨⟨Z791,Z3689,Z791,Z791⟩,⟨Z1544,Z4166,Z1544,Z1544⟩,(R Z2298 u41 41),(R Z2830 u56 56)⟩,⟨⟨Z1003,Z3877,Z1003,Z1003⟩,(R (R Z1742 u66 66) u97 97),Z2399,Z3083⟩⟩⟩,⟨⟨⟨⟨Z162,(R u61 (R u57 Z3117 57) 61),Z162,Z162⟩,⟨(R u6 Z1076 6),Z3927,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1789,Z2429⟩,⟨⟨(R u27 Z484 27),Z3317,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R Z1321 u122 122),Z4026,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1951 70),(R Z2591 u122 122)⟩,⟨⟨Z682,Z3548,Z682,Z682⟩,⟨Z1486,Z4112,Z1486,Z1486⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2729⟩,⟨⟨(R u81 Z876 81),Z3756,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1595,Z2333,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3205 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1118 7),Z3965,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1826,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3353,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u27 Z1384 27),Z4045,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u71 Z1994 71),Z2626⟩,⟨⟨(R u71 Z729 71),Z3602,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1511,Z4130,Z1511,Z1511⟩,Z2222,Z2770⟩,⟨⟨Z931,Z3789,Z931,Z931⟩,Z1626,Z2361,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3247,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1158,Z3991,Z1158,Z1158⟩,Z1846,Z2480⟩,⟨⟨Z577,Z3417,Z577,Z577⟩,⟨Z1416,Z4077,Z1416,Z1416⟩,(R u120 Z2045 120),Z2655⟩,⟨⟨Z769,Z3641,Z769,Z769⟩,⟨Z1531,Z4148,Z1531,Z1531⟩,Z2265,(R u120 Z2793 120)⟩,⟨⟨Z986,Z3860,Z986,Z986⟩,Z1701,Z2381,(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z437,Z3296,Z437,Z437⟩,⟨(R u121 (R u81 Z1260 81) 121),Z4009,(R u121 (R u81 Z1260 81) 121),(R u121 (R u81 Z1260 81) 121)⟩,(R u6 Z1912 6),Z2560⟩,⟨⟨(R u6 Z647 6),Z3472,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1459,Z4094,Z1459,Z1459⟩,Z2145,Z2683⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z3708,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,Z1558,Z2307,(R u120 Z2836 120)⟩,⟨⟨Z1034,Z3881,Z1034,Z1034⟩,Z1746,Z2409,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R Z3099 u122 122),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u81 Z1043 81),Z3903,(R u81 Z1043 81),(R u81 Z1043 81)⟩,Z1754,Z2414⟩,⟨⟨Z460,(R u120 Z3301 120),Z460,Z460⟩,⟨(R (R Z1293 u25 25) u58 58),Z4014,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u6 Z1924 6),(R Z2567 u58 58)⟩,⟨⟨Z656,Z3505,Z656,Z656⟩,⟨Z1468,Z4100,Z1468,Z1468⟩,Z2156,Z2688⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z3716,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,Z1570,Z2317,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u61 Z3129 61),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u70 Z1093 70),Z3940,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1799,Z2434⟩,⟨⟨Z496,Z3322,Z496,Z496⟩,⟨(R (R u27 Z1347 27) u59 59),Z4032,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u7 Z1967 7),Z2604⟩,⟨⟨(R u7 Z697 7),Z3568,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1494,Z4117,Z1494,Z1494⟩,(R (R Z2196 u41 41) u59 59),Z2742⟩,⟨⟨Z886,Z3762,Z886,Z886⟩,(R Z1612 u64 64),Z2343,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3211,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1130 7),Z3977,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1831,Z2466⟩,⟨⟨Z563,Z3378,Z563,Z563⟩,⟨Z1389,Z4051,Z1389,Z1389⟩,(R u71 Z2003 71),Z2639⟩,⟨⟨Z745,Z3616,Z745,Z745⟩,⟨Z1517,Z4135,Z1517,Z1517⟩,Z2254,(R u120 Z2781 120)⟩,⟨⟨Z954,Z3816,Z954,Z954⟩,Z1636,Z2367,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3258 u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u120 Z1193 120),Z3996,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1851,Z2486⟩,⟨⟨(R Z602 u5 5),Z3434,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1421,Z4082,Z1421,Z1421⟩,Z2059,Z2663⟩,⟨⟨Z778,Z3653,Z778,Z778⟩,⟨Z1536,Z4155,Z1536,Z1536⟩,Z2270,Z2806⟩,⟨⟨Z995,Z3866,Z995,Z995⟩,Z1715,Z2386,(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3103,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1057,Z3913,Z1057,Z1057⟩,Z1763,Z2419⟩,⟨⟨(R (R Z469 u66 66) u73 73),(R u120 Z3305 120),(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,⟨Z1306,Z4019,Z1306,Z1306⟩,(R u70 Z1940 70),Z2577⟩,⟨⟨(R u70 Z668 70),Z3512,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1479 u125 125),Z4104,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2165,(R u120 Z2692 120)⟩,⟨⟨Z858,Z3722,Z858,Z858⟩,(R Z1582 u91 91),(R Z2326 u125 125),Z2846⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u61 Z3168 61),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1100 70),Z3951,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1812,Z2444⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),Z3333,(R (R (R Z526 u67 67) u73 73) u91 91),(R (R (R Z526 u67 67) u73 73) u91 91)⟩,⟨(R u27 Z1377 27),Z4037,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u7 Z1974 7),(R Z2617 u49 49)⟩,⟨⟨(R u71 Z714 71),Z3574,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1500,Z4122,Z1500,Z1500⟩,Z2214,(R Z2750 u125 125)⟩,⟨⟨(R u27 Z903 27),Z3778,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1618,Z2353,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3231,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1146 71),Z3982,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1836,Z2472⟩,⟨⟨Z569,Z3385,Z569,Z569⟩,⟨Z1393,Z4055,Z1393,Z1393⟩,Z2016,Z2644⟩,⟨⟨Z752,Z3620,Z752,Z752⟩,⟨Z1522,Z4140,Z1522,Z1522⟩,Z2258,Z2785⟩,⟨⟨Z972,Z3823,Z972,Z972⟩,(R u1 Z1644 1),Z2372,(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z421,Z3262,Z421,Z421⟩,⟨Z1200,Z4000,Z1200,Z1200⟩,Z1880,(R u121 (R u81 Z2523 81) 121)⟩,⟨⟨Z622,Z3441,Z622,Z622⟩,⟨(R Z1425 u91 91),Z4087,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R (R Z2112 u73 73) u97 97),Z2676⟩,⟨⟨Z787,Z3661,Z787,Z787⟩,⟨(R u27 Z1540 27),Z4160,(R u27 Z1540 27),(R u27 Z1540 27)⟩,Z2274,Z2823⟩,⟨⟨Z1000,Z3874,Z1000,Z1000⟩,Z1733,Z2390,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u61 (R u57 Z3111 57) 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1071 6),Z3921,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1777,Z2424⟩,⟨⟨(R u27 Z477 27),Z3309,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R Z1318 u122 122),Z4023,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1947 70),Z2586⟩,⟨⟨(R u70 Z676 70),Z3545,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1483,Z4108,Z1483,Z1483⟩,(R Z2169 u122 122),(R u61 Z2702 61)⟩,⟨⟨(R u81 Z872 81),Z3749,(R u81 Z872 81),(R u81 Z872 81)⟩,Z1587,Z2330,Z2858⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3199,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1110,Z3959,Z1110,Z1110⟩,(R Z1823 u44 44),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3341,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u27 Z1381 27),Z4041,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u71 Z1988 71),Z2621⟩,⟨⟨(R u71 Z723 71),Z3579,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1508,Z4126,Z1508,Z1508⟩,Z2219,Z2758⟩,⟨⟨(R Z921 u17 17),Z3784,(R Z921 u17 17),(R Z921 u17 17)⟩,Z1622,Z2358,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3244,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u71 Z1153 71),Z3988,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1841,Z2477⟩,⟨⟨Z574,Z3412,Z574,Z574⟩,⟨Z1413,Z4060,Z1413,Z1413⟩,(R u120 Z2040 120),Z2649⟩,⟨⟨Z761,Z3632,Z761,Z761⟩,⟨Z1528,Z4145,Z1528,Z1528⟩,Z2262,(R u120 Z2790 120)⟩,⟨⟨Z976,Z3854,Z976,Z976⟩,Z1693,Z2378,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z431,Z3293,Z431,Z431⟩,⟨Z1210,Z4004,Z1210,Z1210⟩,(R (R Z1900 u69 69) u97 97),Z2541⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3469,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,⟨Z1455,Z4091,Z1455,Z1455⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u120 Z2680 120)⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z3690,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,⟨(R u27 Z1545 27),Z4167,(R u27 Z1545 27),(R u27 Z1545 27)⟩,Z2303,(R u120 Z2833 120)⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z3878,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,(R (R Z1743 u66 66) u97 97),Z2401,Z3084⟩⟩⟩,⟨⟨⟨⟨Z163,(R u61 (R u57 Z3118 57) 61),Z163,Z163⟩,⟨(R u6 Z1077 6),Z3929,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1794 u67 67) u97 97),Z2430⟩,⟨⟨(R u27 Z486 27),Z3318,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u27 Z1339 27),Z4027,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z1952,(R Z2592 u122 122)⟩,⟨⟨Z686,Z3550,Z686,Z686⟩,⟨Z1487,Z4113,Z1487,Z1487⟩,(R (R Z2192 u41 41) u44 44),Z2730⟩,⟨⟨(R u81 Z878 81),Z3757,(R u81 Z878 81),(R u81 Z878 81)⟩,Z1601,Z2335,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3206 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1120 7),Z3967,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1827,Z2462⟩,⟨⟨Z556,Z3372,Z556,Z556⟩,⟨(R u27 Z1385 27),Z4046,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z1997 71),Z2629⟩,⟨⟨(R u71 Z730 71),Z3610,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1512,Z4131,Z1512,Z1512⟩,Z2250,Z2771⟩,⟨⟨(R u81 Z937 81),Z3791,(R u81 Z937 81),(R u81 Z937 81)⟩,Z1627,Z2362,(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3254,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1163,Z3992,Z1163,Z1163⟩,Z1847,Z2482⟩,⟨⟨Z578,Z3424,Z578,Z578⟩,⟨Z1417,Z4078,Z1417,Z1417⟩,Z2048,Z2656⟩,⟨⟨Z771,Z3644,Z771,Z771⟩,⟨Z1532,Z4150,Z1532,Z1532⟩,Z2266,(R u120 Z2794 120)⟩,⟨⟨Z988,Z3861,Z988,Z988⟩,Z1704,Z2382,(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z440,Z3297,Z440,Z440⟩,⟨Z1269,Z4010,Z1269,Z1269⟩,(R u6 Z1918 6),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u6 Z648 6),Z3488,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1460,Z4095,Z1460,Z1460⟩,Z2147,(R u120 Z2684 120)⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z3710,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1562,Z2309,(R u120 Z2837 120)⟩,⟨⟨(R u81 Z1035 81),Z3883,(R u81 Z1035 81),(R u81 Z1035 81)⟩,Z1748,Z2410,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3100 u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1045,Z3905,Z1045,Z1045⟩,Z1757,Z2415⟩,⟨⟨Z463,Z3302,Z463,Z463⟩,⟨(R Z1295 u58 58),Z4015,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1925 6),Z2568⟩,⟨⟨(R u70 Z661 70),Z3508,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1476 u125 125),Z4101,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2158,Z2689⟩,⟨⟨(R u81 Z840 81),Z3718,(R u81 Z840 81),(R u81 Z840 81)⟩,Z1575,Z2320,Z2843⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3158,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u70 Z1095 70),Z3943,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1800,Z2435⟩,⟨⟨Z507,Z3327,Z507,Z507⟩,⟨(R (R u27 (R Z1348 u25 25) 27) u59 59),Z4034,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R (R u27 (R Z1348 u25 25) 27) u59 59)⟩,(R u7 Z1968 7),Z2613⟩,⟨⟨(R u7 Z703 7),Z3569,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1496,Z4118,Z1496,Z1496⟩,Z2197,Z2745⟩,⟨⟨Z889,Z3763,Z889,Z889⟩,(R Z1613 u64 64),Z2345,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u61 Z3225 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1139 71),Z3979,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1832,Z2468⟩,⟨⟨Z565,Z3380,Z565,Z565⟩,⟨Z1390,Z4052,Z1390,Z1390⟩,(R u71 Z2004 71),Z2641⟩,⟨⟨Z746,Z3617,Z746,Z746⟩,⟨Z1518,Z4137,Z1518,Z1518⟩,Z2255,(R u120 Z2782 120)⟩,⟨⟨Z955,Z3817,Z955,Z955⟩,Z1637,Z2368,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3259 u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1194,Z3997,Z1194,Z1194⟩,Z1852,Z2487⟩,⟨⟨Z609,Z3436,Z609,Z609⟩,⟨(R Z1422 u91 91),Z4083,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u121 Z2093 121),Z2667⟩,⟨⟨Z781,Z3656,Z781,Z781⟩,⟨Z1537,Z4156,Z1537,Z1537⟩,Z2271,Z2817⟩,⟨⟨Z997,Z3868,Z997,Z997⟩,Z1716,Z2387,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3104 u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1060 6),Z3915,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1768,Z2420⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3306,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,⟨Z1307,Z4020,Z1307,Z1307⟩,(R u70 Z1941 70),Z2579⟩,⟨⟨(R u70 Z670 70),Z3515,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1480 u125 125),Z4105,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2166 u122 122),Z2693⟩,⟨⟨Z860,Z3724,Z860,Z860⟩,(R Z1583 u91 91),(R Z2327 u125 125),Z2847⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3178,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1102 70),Z3953,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1820 u44 44),Z2450⟩,⟨⟨Z527,Z3335,Z527,Z527⟩,⟨(R u27 Z1378 27),Z4038,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1976 7),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u71 Z717 71),Z3575,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1502,Z4123,Z1502,Z1502⟩,Z2215,(R Z2751 u125 125)⟩,⟨⟨Z905,Z3780,Z905,Z905⟩,Z1619,Z2354,(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z3236 u59 59) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1148 71),Z3983,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1837,Z2474⟩,⟨⟨Z570,Z3386,Z570,Z570⟩,⟨Z1394,Z4056,Z1394,Z1394⟩,Z2022,Z2645⟩,⟨⟨Z755,Z3623,Z755,Z755⟩,⟨Z1523,Z4141,Z1523,Z1523⟩,Z2259,Z2786⟩,⟨⟨Z973,Z3824,Z973,Z973⟩,(R u1 Z1647 1),Z2374,(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z424,(R Z3263 u125 125),Z424,Z424⟩,⟨(R u120 Z1202 120),Z4001,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1881,(R u121 Z2525 121)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3443,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,⟨(R Z1426 u91 91),Z4088,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2117,Z2677⟩,⟨⟨Z789,Z3663,Z789,Z789⟩,⟨(R u27 Z1541 27),Z4161,(R u27 Z1541 27),(R u27 Z1541 27)⟩,Z2275,Z2824⟩,⟨⟨Z1001,Z3875,Z1001,Z1001⟩,Z1736,Z2392,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u61 (R u57 Z3112 57) 61),Z141,Z141⟩,⟨(R u6 Z1073 6),Z3923,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1778,Z2425⟩,⟨⟨Z478,(R u120 Z3310 120),Z478,Z478⟩,⟨(R Z1319 u122 122),Z4024,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1949 70),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3546,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1484,Z4110,Z1484,Z1484⟩,Z2170,(R Z2723 u49 49)⟩,⟨⟨(R u81 Z873 81),Z3752,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1589,Z2331,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3200,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1113 7),Z3961,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1824 u44 44),(R Z2459 u64 64)⟩,⟨⟨(R Z551 u44 44),Z3351,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u27 Z1382 27),Z4042,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u71 Z1991 71),Z2623⟩,⟨⟨(R u71 Z726 71),Z3591,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1509,Z4127,Z1509,Z1509⟩,Z2220,Z2759⟩,⟨⟨(R u81 Z925 81),Z3786,(R u81 Z925 81),(R u81 Z925 81)⟩,Z1624,Z2359,(R u120 Z2902 120)⟩⟩,⟨⟨⟨Z315,Z3245,Z315,Z315⟩,⟨(R u71 Z1155 71),Z3989,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1842,Z2478⟩,⟨⟨Z575,Z3413,Z575,Z575⟩,⟨Z1414,Z4061,Z1414,Z1414⟩,Z2042,Z2650⟩,⟨⟨Z766,Z3633,Z766,Z766⟩,⟨Z1529,Z4146,Z1529,Z1529⟩,Z2263,(R u120 Z2791 120)⟩,⟨⟨Z977,Z3858,Z977,Z977⟩,Z1696,Z2379,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z433,Z3294,Z433,Z433⟩,⟨(R u121 Z1249 121),Z4005,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R (R Z1901 u69 69) u97 97),Z2554⟩,⟨⟨Z633,Z3470,Z633,Z633⟩,⟨Z1456,Z4092,Z1456,Z1456⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2681⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z3696,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,(R u27 Z1547 27),Z2304,(R u120 Z2834 120)⟩,⟨⟨(R u81 Z1031 81),Z3879,(R u81 Z1031 81),(R u81 Z1031 81)⟩,(R (R Z1744 u66 66) u97 97),Z2406,Z3085⟩⟩⟩,⟨⟨⟨⟨Z164,(R u61 (R u57 Z3122 57) 61),Z164,Z164⟩,⟨(R u70 Z1086 70),Z3933,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1795 u67 67) u97 97),Z2431⟩,⟨⟨Z487,Z3319,Z487,Z487⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z4029,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,Z1958,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3563,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1488,Z4114,Z1488,Z1488⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2733⟩,⟨⟨(R u81 Z880 81),Z3758,(R u81 Z880 81),(R u81 Z880 81)⟩,Z1608,Z2340,(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R (R Z3207 u122 122) u125 125),(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u7 Z1122 7),Z3969,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1828,Z2463⟩,⟨⟨Z557,Z3373,Z557,Z557⟩,⟨Z1386,Z4047,Z1386,Z1386⟩,(R u71 Z1999 71),Z2630⟩,⟨⟨(R u71 Z732 71),Z3613,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1513,Z4132,Z1513,Z1513⟩,Z2251,(R Z2776 u56 56)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3792,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1628,Z2363,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3255,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1168,Z3993,Z1168,Z1168⟩,Z1848,Z2483⟩,⟨⟨Z579,Z3427,Z579,Z579⟩,⟨Z1418,Z4079,Z1418,Z1418⟩,(R u120 Z2049 120),Z2657⟩,⟨⟨Z772,Z3645,Z772,Z772⟩,⟨Z1533,Z4151,Z1533,Z1533⟩,Z2267,Z2796⟩,⟨⟨Z990,Z3862,Z990,Z990⟩,Z1705,Z2383,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z442,(R u120 Z3298 120),Z442,Z442⟩,⟨Z1286,Z4011,Z1286,Z1286⟩,(R u6 Z1920 6),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u6 Z650 6),Z3491,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1462,Z4096,Z1462,Z1462⟩,Z2150,(R u120 Z2685 120)⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z3712,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1563,Z2311,(R u120 Z2838 120)⟩,⟨⟨(R u81 Z1037 81),Z3895,(R u81 Z1037 81),(R u81 Z1037 81)⟩,Z1749,Z2411,Z3095⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
