import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2440986 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3309923) (lf 286739) (lf 286739)) (lf 7315365933) (lf 981897982156300482) (lf 9150666052579048063176)) (node (node (lf 10671546515) (lf 1376296) (lf 10671546515) (lf 10671546515)) (lf 33538661834789) (lf 1802388) (lf 17114718415)) (node (node (lf 6375596055) (lf 139652607492186) (lf 6375596055) (lf 6375596055)) (lf 34638576115739) (lf 15101321435) (lf 2089087)) (node (lf 56628540203047) (lf 6644342851) (lf 1062977070778040484) (lf 3391779))) (node (node (node (lf 147339658756124) (lf 3408241) (lf 147339658756124) (lf 147339658756124)) (lf 4228243499) (lf 14832738501) (lf 130857723052202)) (node (node (lf 828746454143238280) (lf 126455917625396) (lf 828746454143238280) (lf 828746454143238280)) (lf 846776247694688404) (lf 1794139) (lf 141303419363565)) (node (node (lf 88521290514584) (lf 136355548954736) (lf 88521290514584) (lf 88521290514584)) (lf 855787295844155546) (lf 9371954918371161129118) (lf 141304359002337)) (node (lf 1035927981531652258) (lf 15369543875) (lf 127008828350631) (lf 3309867))) (node (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 13893198023) (lf 15906676941)) (node (node (lf 120407194820755) (lf 1523770) (lf 120407194820755) (lf 120407194820755)) (lf 828762948696850582) (lf 1810525) (lf 811091)) (node (lf 12013887651) (lf 139100906021021) (lf 1153045214430625952) (lf 3219847)) (node (lf 101716168335497) (lf 1035941177416278210) (lf 66527500754985) (lf 3522875))) (node (node (node (lf 10268876947) (lf 98966247473176) (lf 10268876947) (lf 10268876947)) (lf 3557187619) (lf 132505178595529) (lf 69826572574799)) (node (node (lf 12684861595) (lf 2031736) (lf 12684861595) (lf 12684861595)) (lf 136901614297269) (lf 139103053766813) (lf 8523833435)) (node (lf 99517413531813) (lf 105015911309487) (lf 1859747) (lf 3162383)) (node (lf 11611234467) (lf 128106595131529) (lf 136905372803303) (lf 3457357)))) (node (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 6241787981) (lf 9150666052579047833768)) (node (node (lf 1253401) (lf 125355600674856) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 14966907031) (lf 9372026984762097385646)) (node (node (lf 12819112095) (lf 136354475212896) (lf 12819112095) (lf 12819112095)) (lf 94905178124557991190806554) (lf 15101321423) (lf 1720444884831944766)) (node (lf 127004935774371) (lf 13624713411) (lf 1892455) (lf 3227943))) (node (node (node (lf 13691617436) (lf 3359091) (lf 13691617436) (lf 13691617436)) (lf 7449600047) (lf 5436465223) (lf 68727060930661)) (node (node (lf 50029859676187) (lf 139650057355316) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579666835947542) (lf 104576584825608357357961242) (lf 141303419347177)) (node (node (lf 6644080675) (lf 139654620758136) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 12986944728738600452128) (lf 141304224751857)) (node (lf 57727649128485) (lf 15369609413) (lf 8781695141208057757862) (lf 3375413))) (node (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (lf 1369155862660497452) (lf 16040714439) (lf 139104396091621)) (node (node (lf 981871590655615122) (lf 125356808634426) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813353) (lf 68725718605853) (lf 1859763)) (node (lf 55528894275619) (lf 1135011022429913260) (lf 6778806307) (lf 3449251)) (node (lf 128104447385737) (lf 5436416071) (lf 62129454227497) (lf 3277119))) (node (node (node (lf 99516339658901) (lf 109961363914776) (lf 99516339658901) (lf 99516339658901)) (lf 3959840787) (lf 132506252353741) (lf 13503521126143398363182)) (node (node (lf 14832378013) (lf 123158724870216) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 139103322218701) (lf 68726792364093)) (node (lf 810742502202319010) (lf 140200551866527) (lf 13134568226422340206660) (lf 3293455)) (node (lf 12550791339) (lf 1044949476249747592) (lf 136904835915945) (lf 3342673)))) (node (node (node (node (lf 40134926082057) (lf 3408231) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 100344827939109294114947140) (lf 16040960171)) (node (node (lf 88520954929301) (lf 138549740404776) (lf 88520954929301) (lf 88520954929301)) (lf 103915996995733) (lf 14899789974) (lf 62129856946225)) (node (node (lf 14966579355) (lf 131956697071716) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 140202833862815) (lf 141304358756543)) (node (lf 100617059360931) (lf 15235375299) (lf 13208364209916567371846) (lf 3408169))) (node (node (node (lf 1433759) (lf 3375481) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 6375989319) (lf 68726792429645)) (node (node (lf 10404224882845128286226) (lf 119858981978166) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107957911) (lf 122610379350219) (lf 141303419314353)) (node (lf 87650737709102135901454371) (lf 68723570860061) (lf 141302345490593) (lf 1157564759124410608)) (node (lf 89464347826477860678582308) (lf 1468216364308684866) (lf 62129454243941) (lf 3522869))) (node (node (node (lf 801725406134829203) (lf 3359103) (lf 801725406134829203) (lf 801725406134829203)) (lf 132503030849705) (lf 53331750412365) (lf 139104396091565)) (node (node (lf 1946378261) (lf 138550948364346) (lf 1946378261) (lf 1946378261)) (lf 66524279136297) (lf 15101305051) (lf 141303956185273)) (node (lf 55528894341157) (lf 1564735) (lf 15504023779) (lf 3227913)) (node (lf 8560118009301034123400) (lf 114912455614661) (lf 66528037642313) (lf 3227973))) (node (node (node (lf 810733705035423890) (lf 126454038577176) (lf 810733705035423890) (lf 810733705035423890)) (lf 12148170899) (lf 1080987069898670284) (lf 16175194319)) (node (node (lf 8117414157133615939732) (lf 136352864600136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 833265998702641304) (lf 9298167940976811278492) (lf 141304224653533)) (node (lf 1026919682631073957) (lf 1144019321196298414) (lf 130307766132963) (lf 3277077)) (node (lf 3020251173) (lf 1486230763086635074) (lf 132506789388457) (lf 3293529)))) (node (node (node (node (lf 13423018121) (lf 3162479) (lf 13423018121) (lf 13423018121)) (lf 3288719399) (lf 15906480331) (lf 16040681643)) (node (node (lf 101715631349909) (lf 1474612) (lf 101715631349909) (lf 101715631349909)) (lf 103915996881045) (lf 8120967193) (lf 13577312605488510992432)) (node (node (lf 1318945) (lf 131956831289446) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 140202699612367) (lf 140754602934462)) (node (lf 819750800968704162) (lf 55530505183301) (lf 128108608643271) (lf 3162411))) (node (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 14027448523) (lf 16980517101)) (node (node (lf 102814874558611) (lf 131953610063926) (lf 102814874558611) (lf 102814874558611)) (lf 100617327796375) (lf 122060556427466) (lf 9445818464107209818288)) (node (lf 15235063971) (lf 103916399665325) (lf 1013431976714698912) (lf 1157563659344281824)) (node (lf 89464347826477860678565896) (lf 15503794375) (lf 66528037642343) (lf 3473719))) (node (node (node (lf 29139004497941) (lf 3473791) (lf 29139004497941) (lf 29139004497941)) (lf 131953275027624) (lf 62128917192781) (lf 1957999)) (node (node (lf 6241361941) (lf 1835104) (lf 6241361941) (lf 6241361941)) (lf 66524279119897) (lf 14832853197) (lf 16712007864)) (node (lf 125905424130211) (lf 69823216672815) (lf 1892579) (lf 3244301)) (node (lf 1342104577880981547) (lf 114912455614601) (lf 132506789404901) (lf 3342663))) (node (node (node (lf 100615985504407) (lf 139648178307096) (lf 100615985504407) (lf 100615985504407)) (lf 12550824099) (lf 1522266157645053970) (lf 140203907735759)) (node (node (lf 2080595991) (lf 125358956118106) (lf 2080595991) (lf 2080595991)) (lf 1116994424494424216) (lf 69825498701903) (lf 140754468831420)) (node (lf 30239724216359) (lf 9371806279240076607646) (lf 130307766132933) (lf 3244315)) (node (lf 4094042157) (lf 120410416439491) (lf 136905372803273) (lf 3318163))))) (node (node (node (node (node (lf 548883) (lf 3342691) (lf 548883) (lf 548883)) (lf 11879686315) (lf 1679437) (lf 9150666052579048063144)) (node (node (lf 12282159251) (lf 109962437656616) (lf 12282159251) (lf 12282159251)) (lf 11363464596172608782372) (lf 1605780) (lf 17114718383)) (node (node (lf 6375858207) (lf 125359358771296) (lf 6375858207) (lf 6375858207)) (lf 94905178124558541550665770) (lf 123710025195727) (lf 69826438225983)) (node (lf 10847144912193109418018) (lf 5033746499) (lf 1044961022799544484) (lf 3227941))) (node (node (node (lf 1417373) (lf 3441009) (lf 1417373) (lf 1417373)) (lf 7449468971) (lf 15906480325) (lf 129757540335786)) (node (node (lf 828750302635278472) (lf 131953475846196) (lf 828750302635278472) (lf 828750302635278472)) (lf 846777897163456660) (lf 52233044189211) (lf 141303419363561)) (node (node (lf 123156108132508) (lf 138554572243056) (lf 123156108132508) (lf 123156108132508)) (lf 846779546229620890) (lf 1843297) (lf 141304358969585)) (node (lf 1384489) (lf 13758963909) (lf 131407143297191) (lf 3178801))) (node (node (node (lf 5570256915) (lf 3375485) (lf 5570256915) (lf 5570256915)) (lf 62125695688745) (lf 14966972619) (lf 15906676909)) (node (node (lf 120409073901723) (lf 109963645616186) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552431766) (lf 53332555817037) (lf 811059)) (node (lf 8338730055520019054755) (lf 139100905971885) (lf 1859683) (lf 3227907)) (node (lf 128105521160359) (lf 1646665) (lf 57731273269289) (lf 3178813))) (node (node (node (lf 99516339626131) (lf 100065759117336) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 132506252353743) (lf 69826572574767)) (node (node (lf 14832345243) (lf 2064508) (lf 14832345243) (lf 14832345243)) (lf 101717107875993) (lf 15101305037) (lf 8523833403)) (node (lf 125905692598437) (lf 105015911309471) (lf 1876069) (lf 3211535)) (node (lf 12550774955) (lf 1044949476249747652) (lf 132506789404873) (lf 3457359)))) (node (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 6241755205) (lf 9150666052578913616040)) (node (node (lf 2214797333) (lf 126455112319016) (lf 2214797333) (lf 2214797333)) (lf 11363464596172608667668) (lf 1818822) (lf 1974385)) (node (node (lf 14966595743) (lf 138553498501216) (lf 14966595743) (lf 14966595743)) (lf 105016045559987) (lf 17114603743) (lf 14093884496544365527102)) (node (lf 100617059377319) (lf 15235326147) (lf 61029942616163) (lf 3309863))) (node (node (node (lf 385055) (lf 3391859) (lf 385055) (lf 385055)) (lf 11879702699) (lf 6376005711) (lf 62129722662989)) (node (node (lf 50031738724379) (lf 102266795671606) (lf 50031738724379) (lf 50031738724379)) (lf 11437233557518980268054) (lf 104576584825608357357895706) (lf 132507057856721)) (node (node (lf 2886000675) (lf 139654889193596) (lf 2886000675) (lf 2886000675)) (lf 33539064504349) (lf 123710025212113) (lf 141304224751841)) (node (lf 57728185999397) (lf 1026932878649893058) (lf 1044962122311188646) (lf 3391797))) (node (node (node (lf 10403111059) (lf 3473789) (lf 10403111059) (lf 10403111059)) (lf 1369155862660481064) (lf 16040845519) (lf 132507057823949)) (node (node (lf 981886983952629915) (lf 126456320278586) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772813337) (lf 68725987057741) (lf 1851570)) (node (lf 29140078370853) (lf 1135011022429913244) (lf 6913024067) (lf 3482023)) (node (lf 6789194545579406164104) (lf 5436416069) (lf 66527500738633) (lf 3350935))) (node (node (node (lf 10537345173) (lf 119856968712216) (lf 10537345173) (lf 10537345173)) (lf 12282405043) (lf 132506252353737) (lf 13503584177088541343790)) (node (node (lf 12684861589) (lf 125357748158536) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 139103322218653) (lf 1711436586065690716)) (node (lf 1026915284316102818) (lf 140200551833775) (lf 13134568226422340206628) (lf 3326223)) (node (lf 12550758563) (lf 1044949476249731208) (lf 128108608430249) (lf 3227987)))) (node (node (node (node (lf 145140366901257) (lf 3424615) (lf 145140366901257) (lf 145140366901257)) (lf 15906218149) (lf 14027432139) (lf 15906463915)) (node (node (lf 84122774184073) (lf 139649252048936) (lf 84122774184073) (lf 84122774184073)) (lf 99517816152213) (lf 14899789974) (lf 62129722695761)) (node (node (lf 12819095703) (lf 136354743648356) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 14967070927) (lf 140203773386943)) (node (lf 127005338427555) (lf 1017924579749298371) (lf 13208364209916567371814) (lf 3424553))) (node (node (node (lf 1695903) (lf 3408249) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 7449731143) (lf 68726792429613)) (node (node (lf 10404368998033204142098) (lf 123157516910646) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091735) (lf 122610379350171) (lf 9445818464107210014928)) (node (lf 11208532131) (lf 68723570810925) (lf 141302345474257) (lf 1157564759124410592)) (node (lf 89464347790445215167578120) (lf 13490512067) (lf 66527500755045) (lf 3359031))) (node (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 62127843434569) (lf 139104127590605)) (node (node (lf 6241361947) (lf 139650460008506) (lf 6241361947) (lf 6241361947)) (lf 66524279136281) (lf 123709890977997) (lf 17181909224)) (node (lf 10773348923201055662114) (lf 69823216705591) (lf 1876195) (lf 3293449)) (node (lf 8560118009301034107016) (lf 128106595147973) (lf 66528037642281) (lf 3162439))) (node (node (node (lf 1237015) (lf 131951596797976) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 1080987069898653896) (lf 16175194287)) (node (node (lf 1302559) (lf 138551887888456) (lf 1302559) (lf 1302559)) (lf 1116994424628740264) (lf 1826911) (lf 141304224653501)) (node (lf 1368103) (lf 1144019321196298398) (lf 128108474425541) (lf 3227927)) (node (lf 4094009387) (lf 13893214411) (lf 136904835899593) (lf 3359067)))) (node (node (node (node (lf 13423149193) (lf 3285391) (lf 13423149193) (lf 13423149193)) (lf 4228259887) (lf 14027432133) (lf 15235375275)) (node (node (lf 101715094446217) (lf 109963242962996) (lf 101715094446217) (lf 101715094446217)) (lf 846777897163571364) (lf 8120770585) (lf 13577312605488510795824)) (node (node (lf 1297054836638056472) (lf 136354877866086) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 102816351084699) (lf 140202699612319) (lf 140203706269886)) (node (lf 1035923583082487970) (lf 1459208065542299714) (lf 131407277777095) (lf 3195179))) (node (node (node (lf 1543675923) (lf 3506553) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 14027448519) (lf 16175177933)) (node (node (lf 120407060603027) (lf 136351656640566) (lf 120407060603027) (lf 120407060603027)) (lf 105015642742935) (lf 122060556427418) (lf 9445818464106941382832)) (node (lf 11476983971) (lf 103916399665309) (lf 1153045214564941984) (lf 3162371)) (node (lf 97318121824421) (lf 13893165251) (lf 62129454243913) (lf 3359035))) (node (node (node (lf 1243008891927830546) (lf 3506559) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 131953275011240) (lf 62128917192777) (lf 69826572574823)) (node (node (lf 6241624093) (lf 1867876) (lf 6241624093) (lf 6241624093)) (lf 66524279021593) (lf 16980353243) (lf 8523849851)) (node (lf 99517413499043) (lf 69823216672799) (lf 15504007363) (lf 3260685)) (node (lf 102816082665643) (lf 128106595147913) (lf 136904835916005) (lf 3162443))) (node (node (node (lf 10671562903) (lf 98967321215016) (lf 10671562903) (lf 10671562903)) (lf 12550824083) (lf 14832672917) (lf 17114718439)) (node (node (lf 4228112411) (lf 126458467762266) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 69825498701855) (lf 140754468700348)) (node (lf 56628003282983) (lf 1597507) (lf 130307766132901) (lf 3277083)) (node (lf 7315267629) (lf 13893198019) (lf 136905372803241) (lf 3490145))))) (node (node (node (node (node (lf 548899) (lf 3375461) (lf 548899) (lf 548899)) (lf 11611234469) (lf 5167996997) (lf 8855486620552901755048)) (node (node (lf 12282224791) (lf 119858042454056) (lf 12282224791) (lf 12282224791)) (lf 11363464596172608782356) (lf 14765555860) (lf 140203773452495)) (node (node (lf 10805829787) (lf 126458870415456) (lf 10805829787) (lf 10805829787)) (lf 94905178124558541550665754) (lf 140202833862875) (lf 1720444884832075870)) (node (lf 96218610196643) (lf 6644359235) (lf 1062975421309026468) (lf 3309861))) (node (node (node (lf 1679517) (lf 3457393) (lf 1679517) (lf 1679517)) (lf 4228243495) (lf 15906611405) (lf 130857051963562)) (node (node (lf 828750302635262088) (lf 136351522422836) (lf 828750302635262088) (lf 828750302635262088)) (lf 1499191) (lf 51133398278171) (lf 132507192074449)) (node (node (lf 123156108132504) (lf 139654083887216) (lf 123156108132504) (lf 123156108132504)) (lf 855786745484361882) (lf 6510338141) (lf 141304358969569)) (node (lf 26940786663461) (lf 125907840344261) (lf 1071984270166999238) (lf 3211569))) (node (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (lf 62125695672361) (lf 16040714443) (lf 16980484301)) (node (node (lf 120409073868947) (lf 119859250413626) (lf 120409073868947) (lf 120409073868947)) (lf 855784546461073558) (lf 68725987057755) (lf 679987)) (node (lf 1351717) (lf 139100905971869) (lf 6913040483) (lf 3285391)) (node (lf 128104447402121) (lf 44535120453701) (lf 66528037642341) (lf 3277117))) (node (node (node (lf 10537312403) (lf 102264782405656) (lf 10537312403) (lf 10537312403)) (lf 3959873587) (lf 123709085556937) (lf 69826438291535)) (node (node (lf 10805813397) (lf 2080894) (lf 10805813397) (lf 10805813397)) (lf 136901614297257) (lf 16980386013) (lf 8255135803)) (node (lf 125906229469349) (lf 140200551866551) (lf 59930430972003) (lf 3244303)) (node (lf 102816082649251) (lf 936859236700815496) (lf 132506789404841) (lf 3178833)))) (node (node (node (node (lf 1597603) (lf 3539301) (lf 1597603) (lf 1597603)) (lf 12685025453) (lf 7315497029) (lf 16040960227)) (node (node (lf 1677893641) (lf 131952670539816) (lf 1677893641) (lf 1677893641)) (lf 101716973740197) (lf 1818774) (lf 62129856946281)) (node (node (lf 10671579287) (lf 139653010145376) (lf 10671579287) (lf 10671579287)) (lf 105016045559979) (lf 15101321375) (lf 141304358887647)) (node (lf 127005338443943) (lf 13624729795) (lf 61029942616103) (lf 3326247))) (node (node (node (lf 647215) (lf 3424627) (lf 647215) (lf 647215)) (lf 11879702695) (lf 7449747535) (lf 68727060930637)) (node (node (lf 50031738740763) (lf 1490998) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579116744491030) (lf 104576584816600607743361050) (lf 141303419347153)) (node (lf 6644097059) (lf 68723570860085) (lf 141302345490653) (lf 141304224686305)) (node (lf 57728186064937) (lf 1630279) (lf 1071983720075411622) (lf 3424565))) (node (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (lf 97318524526761) (lf 8781650092566125297862) (lf 132507057823917)) (node (node (lf 981886983818403986) (lf 131953878499386) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279136309) (lf 68725987057693) (lf 2039929)) (node (lf 55528357437477) (lf 1135011022429847708) (lf 6913024035) (lf 3547567)) (node (lf 8560081976655523119240) (lf 44535120437257) (lf 66527500738601) (lf 3547567))) (node (node (node (lf 12147957909) (lf 123155503644696) (lf 12147957909) (lf 12147957909)) (lf 12550840499) (lf 1008921229322191048) (lf 16175194343)) (node (node (lf 14832345237) (lf 126457259802696) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 16980353229) (lf 1711436586065690684)) (node (lf 1026919682362613922) (lf 140200551833759) (lf 13134550210374361710628) (lf 3195157)) (node (lf 837765199746654370) (lf 50032947060803) (lf 136905372803301) (lf 3277139)))) (node (node (node (node (lf 110512261243017) (lf 3457383) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 13758980293) (lf 16040878283)) (node (node (lf 101715094462613) (lf 100067638165556) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447573) (lf 8120967241) (lf 62129722499121)) (node (node (lf 14966579351) (lf 138553766936676) (lf 14966579351) (lf 14966579351)) (lf 105015911276715) (lf 17114587355) (lf 140754603065566)) (node (lf 127005875298467) (lf 1613893) (lf 13208337187768711561254) (lf 3457321))) (node (node (node (lf 1695919) (lf 3424633) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 7449862223) (lf 13429734148748914294828)) (node (node (lf 87421711769747) (lf 125356540198966) (lf 87421711769747) (lf 87421711769747)) (lf 101717107859607) (lf 121510733373595) (lf 9445818464107210014896)) (node (lf 11476967587) (lf 68723570810909) (lf 141302345474209) (lf 1157564759124345056)) (node (lf 89464347826474012186542088) (lf 127007083520195) (lf 57731273498697) (lf 3408183))) (node (node (node (lf 29138736029715) (lf 3408255) (lf 29138736029715) (lf 29138736029715)) (lf 97318457409704) (lf 62128917192783) (lf 139104127590573)) (node (node (lf 2214830101) (lf 1638472) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 139103322218715) (lf 140754200363192)) (node (lf 95119098552483) (lf 69823216705583) (lf 15369789635) (lf 3178765)) (node (lf 1400875) (lf 110514274869385) (lf 62129453998121) (lf 3211591))) (node (node (node (lf 1252017190694215698) (lf 136349643374616) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12282388643) (lf 6107586627) (lf 132507192058063)) (node (node (lf 4228128799) (lf 139651399532616) (lf 4228128799) (lf 4228128799)) (lf 1116994424628740248) (lf 69825498701915) (lf 141304224522429)) (node (lf 30239321546787) (lf 1144019321196232862) (lf 130307497681093) (lf 3162395)) (node (lf 7315234859) (lf 13758980291) (lf 136904835899561) (lf 3391835)))) (node (node (node (node (lf 630813) (lf 3309935) (lf 630813) (lf 630813)) (lf 7449485359) (lf 14832771277) (lf 130857723248842)) (node (node (lf 720660063086346376) (lf 123157382692916) (lf 720660063086346376) (lf 720660063086346376)) (lf 846777897163571348) (lf 189124053827656) (lf 13577312605488242360368)) (node (node (lf 123705863954585) (lf 138553901154406) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844221098) (lf 17114587343) (lf 141304359002361)) (node (lf 1035927981128999074) (lf 13490495683) (lf 128108608413863) (lf 3244331))) (node (node (node (lf 1812111379) (lf 3539321) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 14966989007) (lf 16175177901)) (node (node (lf 120409073885339) (lf 138550679928886) (lf 120409073885339) (lf 120409073885339)) (lf 855785096552530086) (lf 120960977551514) (lf 9445818463007429755056)) (node (lf 12013854883) (lf 139100906021045) (lf 9445746397716005126304) (lf 3187075)) (node (lf 101716168335525) (lf 15503777987) (lf 62129454243881) (lf 3391803))) (node (node (node (lf 86321931657363) (lf 3539327) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 12396644407632502292552) (lf 62129856897103)) (node (node (lf 10805813403) (lf 1884262) (lf 10805813403) (lf 10805813403)) (lf 101717107974313) (lf 14832853149) (lf 8389615707)) (node (lf 125905692565667) (lf 11732412989545260630046) (lf 15504007331) (lf 3293453)) (node (lf 11745468587) (lf 128107132035269) (lf 128108608659657) (lf 3195211))) (node (node (node (lf 12282175639) (lf 100066832859176) (lf 12282175639) (lf 12282175639)) (lf 6863008549520194945170) (lf 1802436) (lf 16040911055)) (node (node (lf 6375596059) (lf 136354072559706) (lf 6375596059) (lf 6375596059)) (lf 34638710399003) (lf 69825364451407) (lf 139104060407996)) (node (lf 56628540153895) (lf 4765294659) (lf 128108474179749) (lf 3211553)) (node (lf 4094009381) (lf 14698537163) (lf 132506789159081) (lf 3514795))))) (node (node (node (node (node (lf 141841429446674) (lf 3391845) (lf 141841429446674) (lf 141841429446674)) (lf 12684992683) (lf 5436448837) (lf 9150634525732254580904)) (node (node (lf 819742003801809042) (lf 123156577386536) (lf 819742003801809042) (lf 819742003801809042)) (lf 11363446580124630417428) (lf 14765555860) (lf 140203773452463)) (node (node (lf 10805829783) (lf 131956428636256) (lf 10805829783) (lf 10805829783)) (lf 94905178115550791936065562) (lf 123710025195679) (lf 1720444884832075838)) (node (lf 100616656707747) (lf 13356277955) (lf 1062977070777794724) (lf 3211559))) (node (node (node (lf 1679533) (lf 3482023) (lf 1679533) (lf 1679533)) (lf 7449468967) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (lf 11437260579666835947558) (lf 104576584825608357357961290) (lf 141303419363537)) (node (node (lf 2885984291) (lf 138555109113976) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 53332690051153) (lf 141304358904033)) (node (lf 31339370061861) (lf 15369576645) (lf 1071984270166999206) (lf 3309873))) (node (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (lf 1369121227842879528) (lf 14966972615) (lf 16980484269)) (node (node (lf 837756402579759250) (lf 123157785346106) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515577) (lf 68725718605901) (lf 1666398938913718322)) (node (lf 29139809902627) (lf 851282596235411612) (lf 6778806339) (lf 3350935)) (node (lf 97318121808009) (lf 40136939708425) (lf 62129454227529) (lf 3309885))) (node (node (node (lf 12147925139) (lf 1245208) (lf 12147925139) (lf 12147925139)) (lf 3959840803) (lf 132505178579145) (lf 69826438291503)) (node (node (lf 12684894365) (lf 119860189937736) (lf 12684894365) (lf 12684894365)) (lf 136901614297241) (lf 15101304989) (lf 2072701)) (node (lf 125906229502117) (lf 140200551866543) (lf 59930162520101) (lf 3260687)) (node (lf 11745452195) (lf 1044945627757707400) (lf 136904835915977) (lf 3211601)))) (node (node (node (node (lf 13020446866) (lf 3359079) (lf 13020446866) (lf 13020446866)) (lf 15906250925) (lf 7315628109) (lf 16040960203)) (node (node (lf 3825410069) (lf 136350717116456) (lf 3825410069) (lf 3825410069)) (lf 101716973740181) (lf 1622166) (lf 62129856946257)) (node (node (lf 12819095707) (lf 126459138850916) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 140202833862863) (lf 141304358887615)) (node (lf 127005875314855) (lf 15235342531) (lf 61029808365607) (lf 3375401))) (node (node (node (lf 148439304618014) (lf 3252619) (lf 148439304618014) (lf 148439304618014)) (lf 12819243183) (lf 7449731147) (lf 68727060930605)) (node (node (lf 50031738707987) (lf 109963377180726) (lf 50031738707987) (lf 50031738707987)) (lf 101717107957927) (lf 104576584825607806998102042) (lf 141303419314385)) (node (lf 6644129827) (lf 68723570860077) (lf 141302345490641) (lf 141303956250849)) (node (lf 89462576903014139050622984) (lf 56630151028807) (lf 1908841) (lf 3473717))) (node (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (lf 132503030849709) (lf 1712209) (lf 139104396091597)) (node (node (lf 1286173) (lf 136351925076026) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 12839366271999406604316) (lf 206716307046456)) (node (lf 55528894308389) (lf 1135011022027194524) (lf 13060754226330580041762) (lf 3383707)) (node (lf 8560118005452542083208) (lf 7047028745) (lf 57731139051561) (lf 3195205))) (node (node (node (lf 12147990677) (lf 125354526933016) (lf 12147990677) (lf 12147990677)) (lf 12148170915) (lf 1080978823360118984) (lf 17114734831)) (node (node (lf 14832607389) (lf 131954818023496) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 16980353181) (lf 1711436586065559612)) (node (lf 1026919682631049378) (lf 860289795624386718) (lf 13134568226422339960868) (lf 3227925)) (node (lf 1417261) (lf 50033081278531) (lf 132506789388489) (lf 3178841)))) (node (node (node (node (lf 11275534473) (lf 3309933) (lf 11275534473) (lf 11275534473)) (lf 8707709976289488486564) (lf 14832738507) (lf 16040878251)) (node (node (lf 101715631349911) (lf 102266661453876) (lf 101715631349911) (lf 101715631349911)) (lf 101716973625493) (lf 6510157849) (lf 13577312605488510992464)) (node (node (lf 14966841503) (lf 139653278580836) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 14967070879) (lf 140754603065534)) (node (lf 127005875364007) (lf 55530236715075) (lf 13208364209916567142438) (lf 3522857))) (node (node (node (lf 13825851550) (lf 3449251) (lf 13825851550) (lf 13825851550)) (lf 16040452267) (lf 100949364644900102929465414) (lf 16175177957)) (node (node (lf 120407194837147) (lf 126456051843126) (lf 120407194837147) (lf 120407194837147)) (lf 105015642841239) (lf 122610245001371) (lf 8892402629997261095088)) (node (lf 12013838499) (lf 11658900734477227884572) (lf 1153045214564942032) (lf 1157564758855909600)) (node (lf 89464347826477860678582280) (lf 13893181639) (lf 57731273498665) (lf 3424567))) (node (node (node (lf 29139004465171) (lf 3441023) (lf 29139004465171) (lf 29139004465171)) (lf 131953275027628) (lf 62127843418185) (lf 9298240007367613317292)) (node (node (lf 4093878293) (lf 1785946) (lf 4093878293) (lf 4093878293)) (lf 66524279119913) (lf 123709890977949) (lf 17181909176)) (node (lf 99517145063587) (lf 69823216705567) (lf 15369789603) (lf 3195149)) (node (lf 1342097980676988962) (lf 128107132035271) (lf 66527500509225) (lf 3227975))) (node (node (node (lf 10268893331) (lf 138548666662936) (lf 10268893331) (lf 10268893331)) (lf 12282388627) (lf 6107586579) (lf 132507192058031)) (node (node (lf 6375612447) (lf 123159932829786) (lf 6375612447) (lf 6375612447)) (lf 1116994424628641944) (lf 53332690034719) (lf 140754468831452)) (node (lf 56627600613411) (lf 1144019320927797406) (lf 125909316706469) (lf 3195163)) (node (lf 3288703013) (lf 14698520779) (lf 128108474212521) (lf 3277149)))) (node (node (node (node (lf 630829) (lf 3375473) (lf 630829) (lf 630829)) (lf 3154468903) (lf 15906513101) (lf 130857723248810)) (node (node (lf 828750302635278484) (lf 125356405981236) (lf 828750302635278484) (lf 828750302635278484)) (lf 828761849185206420) (lf 1549304248956157976) (lf 13577312604388730732592)) (node (node (lf 123705863938201) (lf 139653412798566) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844221082) (lf 17114587295) (lf 141304359002353)) (node (lf 1035927981531660455) (lf 13758931139) (lf 131407143526567) (lf 3260715))) (node (node (node (lf 5570207763) (lf 3187075) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715651750) (lf 16040730831) (lf 16980484325)) (node (node (lf 102815008776339) (lf 139650191573046) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552530070) (lf 122060489179290) (lf 1007667)) (node (lf 15235080355) (lf 139100906021037) (lf 1153045214564843680) (lf 3195139)) (node (lf 101716705222823) (lf 15503843527) (lf 66527500755017) (lf 3440955))) (node (node (node (lf 99516071190675) (lf 92369177608216) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 12396716465226540220488) (lf 62129856897071)) (node (node (lf 10537361557) (lf 1966192) (lf 10537361557) (lf 10537361557)) (lf 101717107974297) (lf 139103053766861) (lf 8389615675)) (node (lf 125906229436579) (lf 11732696719070832476190) (lf 1859779) (lf 3326221)) (node (lf 102815948431523) (lf 114912455598217) (lf 128108608659625) (lf 3342667))) (node (node (node (lf 100615985488019) (lf 102265856147496) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 14765555860) (lf 16040911023)) (node (node (lf 4228112407) (lf 138553095848026) (lf 4228112407) (lf 4228112407)) (lf 33539064487963) (lf 69825364451359) (lf 1153060608667254972)) (node (lf 56628540137507) (lf 5570601027) (lf 1062977070778040516) (lf 3359011)) (node (lf 7315234853) (lf 14698504387) (lf 136904835670185) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p2440986 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x147428f850b0bf22bd453f8af986d600da53fc36f045e29fa57bc25f04ba22aa57ac6ab08da107437b4af386da147c38c49d3829e274c54c4761907e1d824e9c9d3050529262c88a490ad12bc639c8714903320fc40c4aef84be0a0a576c71d0e292bae36d86ea95d316c42b44809906e2022573cae710b12ab636d862914562ab43754ae7902a1642572c61b06492b8e02780c695c309ac3654adf84e61b2a56ec6590c3d2b6e025831e95b3273c3824ad785522b56039848c951716c45158a8b0e112b4e200861c95a319b435b4acf8312169a4f4c9e90d9d2b361398a449597176c2d34ac9877a122a412c82710492b1e13886ca958b17bc51747658eca00ba561c5d90afd2b0633d8714957f192453947fd951a0aa23fdc7fd0ff52af62a98abb84da1b2a55cc3ff12ba0c6c25f4ab78afe166c1c94ab583d60c92559c6290ad12ac63378738955f1b7c19686ee8e7b24e4314873c955b26cc4214aab90a6207a554c06d01492a9e52786ee954b1bac527870495471cf43674aa180fa0b9c05149a98ac226a24b5c05312d52a7e37c86270add2a7603382a095370bcc03682f69533053c4d846178c2e0c9254bc1a50d312a5631385688faf0ec43eb802e95270ee42f383e8952305f42c94a8f854e2a3642b87b7906e1eda545c857102720dc4094a898ab21872543c6390df12a1603e80a2950715443654a81864e1bba53fc6390d7129f617586d494f726642b54a79832a16b253bc1950b5529d626a86fa94e71c7c37c4a718e3e1bda4a1c943101129be170826b053529b622d869e92c3189c37e473f90821cfa4a2c961005d20d612e82a8903b016414247db8bd616923aac75500411cf64a288348e771cf439d4669805e19a43b487f910390d2e41f87da86930d2c011834894d7013404341d1831e0742534c41f083615fa533c6770326169a532c9a1080129761df8a5c94c700341de85a514c316ac33b81988b9f19dc35d45b58b6a23b42e7888a8b6b16d42db888292f313844bc47b18cda16923a6c7b10e9a1b3a52fc1870581297633a85a494b714c40514a59874e121a52bc2110051295617686d694a715642d24a51858e1b62527c9cd1085293633789a2949715fc378847c949326cc402435d805e0d743e4c76710361f22523c6390ded29162a986ca948705942f885530ed718dc2c0442d885610b23a6c74d10791d1e01787470ed529061968304947f1b2430f4a3d818a12fa51dc387078128e612e8286946f0b8436c4a35867a1bf2519c64b00511e5e3a68796946319943824793906e1e4a517c3a70afd19463278650945b250c3d64a2b8cb628a62a28590944f15142ca4a258a8a196c2d885929447063c2d34a2184e60d9418f4a1f8a3a1a1438a4a1d8772169250dc239006d28662f086d2942f0eb42c84a1585c21b5a216c42d0e09284e3e183368f57211c3d54807908e201a328c65100511e3e3d9878e93a324f432d89d0942317e43694a0f87721242506c3a308f91d263a48834941716343674775907e1dd2504c5ff13a9281e38484350e0d2816136831e8ec700bc05987630eef21043bb4a038c5216c44d84a01867a0c7a4ffc8150b2927f628789fb8d021c524fcc839102a164a4fbc3a900511e5613582e1057d1d2e3a5879493eb1b1c3d48853105127ce28983fd097d27c628084ba93df0e7c23e48518caa00a23a7c74f10a21c124f6c3bd092527ae37789e990662116423884493cf143424649e58e461b4a4f1c7b30f51278627a870893bf142c24649dd8a2e124a4edc4d1097527663a687b093af20cc42387ab050d275617586d893a7202c3d749d18e0e273e41889cd90a621424e5c9b31061272641a88371045271e28a84928e8b1d1405949c5898a1bba4e1c3af0b211e264178788938319b42d349bf86061eee3a787ba937b18fc37c4997877216aa3ebc765105e1f5a3a0c02f0ec61d043cd81d68f3f265c3d547458ef61d143cf81d6937709ac17082c093731cbc36949b78772123a4dac25f065a0a0a4d9c853101d26c62a2856a935f03bc2788417084a188a4d0c417134126b62c185810846193401449ab889226924d4c1eb0c49269e3368624934b08f401b49a38e461c524d0c4190ded267e18884ba933b0da41b38036933719e438f87149333201c4cbc847106520564138814932b05142c2499386d2147c38d499181de0c7a4c7c31f022e12ea4c6c00f1317031425d480b8e96202a4c4c17d054d261e2768028930b0c5436549838a36146401b49818ab21b2a4bfc66f0e2d25f62ff86d292f716142bf85f502d125e626f802892ef0d044a84975868225ce19f802892e309e44b7c27b001d25b630f8625042a1064014496b872a120a4b4c3b3091d259e1fb802892cb1a0c340803692c7105c20a848492c31d8c4afc0210eaf1d043ab473b8e76001a4aec55f07fe188a4adc55f12b315840074957854e255641887b390a61eca4a9c761107e1f924a8c6470c8a00a24a7c3fd0a3212e24a6c3530e0d252e1dc848a9293001c017873f10821d8a4a3c763005d251637589438e9221224a0c38b0712187249fc07d091d24f62dc86ce9277063c2d549398b8a1b3a49bc067090524d61d08482926701b42414931915a0b3444c492f925e244c48d85b1124124be497890f0b722442497c5b30b8a2462496c0df0051) (q (ReplayFast.packedGroup 6 0x261c0f7824897f315645f24bf780fa26da5fac24903712fce0a78be297e3175c4754be3900e1eac2b6896b050d2f5e5eb8be297df01f42464bd797ae2fbc27a8bd511fd2f5e5eb8bef97aa24aa5ebcbd717c72f544854ad995b21b3a5ebcbd70dca2f544538891124e0b5c5f1891d0b821b3c41889cd0e0a196c49185530c6e2b145f64be38dca15445f78bf110ae1d2436785d70ba623cc491894b136e29745f14bf18aa21c1432c8a1d17d92fbe2ee8bed892a23ca5f5c3a7136e0ee4241809307cd2fa65d686ce97cf125446a4be5929626dc50e844b17c704542904be18b0615fc109816897bf29a42364bdd80fa0afa5edc32902960a0a5ebcbd711c52f5631f8bd517b3261c37b40ad88ee11d4056894897af2f5c369847d0af21bda5ebc98717ab19542a986f90422081c2c2861f0c460e842228a648dff120423e80530af20a1419386fe97a72f1c3824bd196f60d4c164817d179f2a345d24bcd86a626225e5c0b300b61dbc3bc4bc986a60aa25e3c8dd178b196c46f4bc38aa2176c2d24bc186ae0d544a24bbf8d920afa5dec6d705ce219a5ddc2e70dad2ee63b78758976f179c36946e58dc61b9448047738ee61d925dacb7b0fc621525d9c5450fc52ec63be811a975f151c2a48948975b220416b889897572eac16882d711292eae43d82cd10f92ea637186e111892e9e3718b7e974b09941534ba383ba18825d0c483070e123a5cfc51d173b147c01b4b9b887a111c1f44b1183d62c425ccc45908aa25125cbcb9710fa0b6c4314b9785a60b4442f4b95910e12544414b93822203225c8c2db002206e25c7ca3300520ea42c24b8d846e08ec0a14b8b832616b25c4c1eb1682187a5c3cb410c392e1601a8443170718943ff81ec96ff2dfc4604b8186a622b25bfcb7b11592df608880c696f70d4c384459b8896148401881150d12166c2474b798ac22dde13786ca96eb1b7c36d88d296e7157c365486996e621a424a849b10d921a6474849910d12dce4848875092e23c25b8c39d07c92dbe2ad85a496db17242e9891296d709bc365813905352da644788cf114a211c4894b67916a20ac44a4b65801a0504200862496c72d6c278847c96c30e840074b5b890603b423e482789b2209a569c083057d298e36e86df118928ae101861e93a70e241cf884090a71b7c55786eb0c52227a423c32d0dbe18a44158a2d0dd9210630e87ff0cad1fd62a987f5107f187c41bc5850ff304d43fc482f8ba61b3a416c5530c3e16040a087f89057053c4da4829884610942434827896213743ff802890370a7c14e821102d5200e1ff83f709620eac23e48018bce1b621edc6d900fa0f6c24780a107aa120a3ffc61d041218923fcc20502d11fd64a0855307522b4a0a6c14d13611fce2db89d28fe3156c53147ed8b6228aa3e5c22b16b500863e580208f1b1f2c3c6402f8ff200ba3f5c7f90fe11d4e3fc87528eb7206c3ad474390361d0a3b3c82f0ecd001e41780068f0720bc3c14773905e1dca3b7c82f0edd1d4641787508a9f21042a747dd90821f723cdc8410f351db6420876c8f3320fc3cc46c7906e1b1a3f1c847105504c642381308fc3211c3fa47bd908e1ef23c0c8530f011d7e429875e8f9b214c3f947c18f9a1f0221bc827086d104641384108d8f20b4363478190521b1a2a7c7ff0a9d1dfe401854e8ed320042a744798fda11e23b3c7eb08f110de3f1843688231f8420841318f0204c23afc77f026100be3b4802e8eb71d9c01740218ebe00823acc75900411d0e3ad8020800f1d0c0034aad8b622ab21afc65b06bd29262a28a48956f156c55b4b458aa62d12583c275160d28061368a00953316dc54c4a678aba299a4d3c559134d2536371894c96bf1b6c3834b5d8be61b62593c205164d2d6e101825696b3009c1a74b5787fa12e25aac3fd0c452d4e28984b896a30efc2d6443f8d6a10fc35e43c5878a1a5a5a7c3fd0ab219f430e4b4d8bd21b62226c3fd08992d2e1c385aa9693184c25e47ad906e1eb25a3c1630b012d16320861d082a15fa5a1c5af0db12d0631d863d00512cfe4a886f8967b078c18e47618ec200ba59dc4cd16730cd43774b378452089c1534b3589f61c2202cc059066a0a12599c0d905091d7601087f90eb92cc63a486ce965f17d436c4b2d8db61bb2529c3b90bd6294a39fc73f000d1d5e12380210eae1e9251fca3f06391f4641787d0965707a418e47cf90821f3a594c67b0e2d2c9e09a816e964b130437e4b238cb215642d34b218dba131437549538cf61c6a3e4c17f0a9a164a1afc65d0cbe00bc3e4835e88bf117c4a9802e963f07ac18e4b1d84da0c7256dc27b15b52c6e1d9848a9557145438d46d58bf61b52407caab101d2c662ff86d8962f0fec1c94b158d321bb4589c84510412c46192831d01c225b2519c64d14651f4e41f87d2961f15ac2b7854707352c360c782bc961709941a98304961325344564b07832a0b124d0c4bb0972085407089a100510dce089811709190dc61b9803106e129de2ae8a76960b1e7c141498789de261a274c4e909d600a2581c025004e0d1a1edc2e700fa2c0c05183db091d2c0e0728b018246042c2464aff822e0dd257ec41f08d929f62fd8a7c905720ac3634afb82b2160257ac723143129fe57a87230cde1c5c4ce8a7e95eb14744cd4a7f8e461b4c39187170e2a) (ReplayFast.packedGroup 6 0x7c41638bad0a4b1b5c44740d597560b6406a885e83e3097c19687690a4a1c2442b88550f5a21143de8aef050a2abc182830303e2049c01e84cb0eba1d0c3d0877b0ef202ca292c76904be0cb427d84f90a4a212442187ad0f762734142830506061c1c01e87628e8b0bec5ba8745058e0b5c36b88e08e8b128412f832d0ed21d143bec25f065a2abc260852518261c223b4c25f065a1da23a2c84910861eb43dd89cd15de2f6c142830506061c1c3848147007a088c27d87448ef300ac0eb45258a4a2aba3b4cb3b1092210c3d687bb18411d9e59d8a2d00b11d6e27c84fb04be0cb43ad884910861eb43dd89cd050a0c14181870700aa1d8a3adc4f909f6097c1968aaf0dda132c3a9895f0eba251c40b875b0e0e215c42a87ad0f7a11e4182475b84be0cb41118663060618d43df87ad10551d4e12f89be8b172ee402d401d803a22022a7c12703e2075a00ec2fb056a2dd400e82c70dae0ad417d8b75003a0b5416b82c706a60d4445d887501aa153c42189cd0e0a162c09688ba8b1f1d6c3b387710002016a2c5c65917de01f415f86c9104d153e1a988bb10ea0d4455784c10259117e604828883f7052c144412d80fa0afc247827504ee11f41c3800e81ab13cc5f7401d803a0d541ab84a104be0cb406a87ad15de2f6c142814700a6313402c808b090213045578843109a1eec4e687fb0ed214a4216876681ab12843df884910ae035455787af0f5214943a5812d092e1c1425080030cc207d646a8a1111bd04b61a987050942000c5188661177a22e450c88b68237051c0eb400386aa0d5c3ad89470ef62abc265832d0dda2cec1ab825f12be052c0fa863303f60c1c05980430002000c3c0854f0b16163c0d840d590921d4a00ec32d04be04b442487ad050a2bbc0a38bdb109a1fec42189cd0f761d241aa835709422384367811b0ba6007426680d501a20c1c24a87790a5210b422f477989f21d022b2c3a70b0d114603e80a082370cb442487ad15de051c12f828517b621343fd8843139a1eec1aa83570236132c2b2411b89320d541ab845112be1df44a3811b09f210b4294445189320d541ab825f065a1da43b384510a521ddc5d8476986aa0d5c12f832d09f21d9e3bb8946825b097c1968aaf09823044096456588f21592096c12d10ae0cb45578b3b06aa0d5c17d80890996130437684990a4a21a438283cf0cb2244c5b486331242257c4a38a311236156462247538f7e2abc2658b3b06aa0d5c12f832d15de2f6c23c81470acb1d746278306879f0e9c23e41af874211f2096c8570f7e2abc265832d0dda2cec1aa83570942097c1e785250e0a04b418381f512be1d744a387a1102e19840eb8635025e27d4415412d8e0a0d541a9835704be0cb423c87af0f521d2c3c08565029618cc0fd812d01660004001876714621da43bf87530f1a060c0d74767805e1d943b487510b1e06ba096c7790ef61d443c4875b146206bc09681828acb257c3ae87430f0e1e944a388170ef628c433080b3049218d4000814f0aca060c0d8447984be2f6c1428743007a1dec05943cf90ae1efc55784cb065a1bb459d835504be14941e7830703ea1d743a187a103ae00040028478879f0d541a98357008602cc3bc877b0ea21e243b3875b0e860014518814b17b607ec0c187af0e9606be0d881af079e004a627c7a103ad26fe5ed81f5137e1ea2626cbbd1701312e0eb83069893228c32d88a0988f1bec37c865512f131162f18a1c988715242a3873e988315240c14c3b8aa630ea5e7c17d179e1c1a61fc13b03d930f63da885505522a7c3844c3b8c7e160261cc27504ee003a61bcc33092630d6289803698670efc01b4c3183aa187a3b9c21d044e06c203ac2a9166e1dcc03a4bc591b62b542f68bc4985f17cc3694c2d8aa61612615cbbd115906a634b81a90d3530a631f86f6984f1a6434b8243173130964a88c238ac2078430f4c21850a034418247778eee1e6c0eb8307007a02ca60dc5510c6e306a60fc5530c86161260ec551183717642c04beb8d9e16bc2e685c10bae126448a891d11e62fac43b4c1985ae23823a6c14f0b9a1d345774c1781d6120260ac14f0add304e42b8c118f5a303e1428c0980a6120215ac2b51812238a606c9230cb624723b1c2230ec5268637d89a10ded2f2e01e8bca98130bec26d86fb18121bda605c4db0901302610a848101d60d1a603c3b90bc61ec2602c63f0b09300e16b8bdb84be2f6a600c65b12992f8e247848d077a0eec290803103352f5e3698bbd15aa2f444564ad591b6176c46e42b5856a236254fc4f315a90ad615a889885fb11dc00342b591ca2f5c3728881056a236c5fd814f05ae097c2e686cf10661eac1418831139a1c2417e8a9f11fe1eac14380530fc212045f184c10d8212a254fc14f05ae1eac14183270b9a2a7a5ffc6f90df613bc4a84a9f8f560a1c029880709060e5454f4bfd829e15145f142b591b62fec15a85af0da623825fdc4f511ad0ad63728bfb11c6238437288dd029e097c3698bb714321b5c46a82b510aa1c245c0849717790ad616387ab17c60a1c2a180530902120c27683ab001a0e1c5d0848b022a166c29085ad006a0ad40cc4bfb91c623842a28589029e097c36986d7058e2f8c3c888550e121c145188bd306ae0d545c0865b0bf22ef446a80110c721d840dc86f70f46))) (q (q (ReplayFast.packedGroup 6 0x13d43848b7f06a20b9c42649dd803a0354394808916fa237c00b8be30cb627746074be397d6215416a825f17f216bc2f385f317c623725fcc8df10b2209442b88131012215416a825f17f62ff43138bf911ba2f8c1d3857f07ce150c50b4bfd8d2e113c1f58395074e2ff24eec72913ba237a5fdc8df0b7a172446e88db074e15441f5857f07ce107c21d847096fb2fec5be8b8097f71b8c5fd870896fb1ca437188d711be13d438289dd8cb2196c46e8c09055f156436885a7055e1b2a0fdc1fb11c5258622d83298a52046454241fb83f60354371825f003a1ca426d89dd0e0e215c42c88090f5a1edc41288df18222df4433848108fa014c19488ad05920a9c1438285034a0c9c4b0869886530e5417386d918b60ca414483270dfa189c2bc8bfd982a236a5bec25f05aa136c2408053050e0a140a78327175e236a4eec4db003a035439486e304be196461389dd16fa215c3d68867115a0b24240805300d631425bec4db0e1213cc25c84bb090211f420a838910d601ac030892d184a003a4eec4db05f6237c4ee865b05ce237424086d910022ff42ed806b00c2200c5be84bc984f007406a87290112237c4ee865b181f0bc446e8c0990022fae24b88d493bb2fac46f41fb81aa0074604885710b21eb44128c0f11c60b54163835706a2097c39484db1702219c46f8c110902014c4ee81fb06520a24193832b0dfa189c6134329858e069c0a7869d11b6116c5ae88d483f7097c19481fa981f007406a8c0910b2209442b87ad11c60d5c12f872909b62e0446f8c0f10ce0b9c240847d0db2014c62dc285050e0c9c0a786fd0af2236a607c4db18222f6c12f8089103a2fac61386270dfa0c9c6074c118baa172446a83cf11b52fae26d8bea98130d4437182fb18223024279870318b31b8c4338bef1611302660488e30e0a1ca45bf88df05ce277632d89dd11b9304637182fb011230242798c5911c5302660484db11c5302638288e316fe1ca446f8beb8cb623742ac86cb04ee09d400783ff18aa12f23fac7f509712ee61d385ef149718dc2bf40d5803a0354373873281ab236406a88e083eb0eb449f40d597d6035442b87491496224416b86cf092a16bc2e685c111e624540fa891c9497220406a88570e92126400e82d70d9e12542d785cd0b822ee446e85c10b9a16bc16b87b704be292c5c082a900e626dc46a4bb9803a0a9446e8a4b977215446048a4a97d7035442b87491822224449382d717d5304606a88e11102215c3a4849909b6097c16b8c110d9e125419385cd0ba6120423e88d50dfa219c03583a70ca2244206ac0d511b1282e245848d0766020c5054c5989b6315e25d8c5590d6120206ac0d511c1314e1f884ae97fb156426d86cb097209dc13a83ff001d035600e80d50e652f360888050916321ac25e40d581aa22023fac1110979035600e80d51162126416b86e30e0a19645bd825f10ce22b45e6807d091e111c39b849511aa2fdc46e85c10d9e20cc31c87f517c72ff446d4bcd8dc62dec45684db092a11f424088d5073a0184505c00f12ab09d447dc5610d95239e0cb85ac91631b8c06a8709093230c2442c191057921ae06f804700e10356470849909e6125406a889110ee23cc16b8bef129622f448e83530b8205f436789551749035624a84f509e6097c435888501aa217c5ca8c5317de252c3d489d910fa222c3d9883d06a6253450582a690d713cc37182d710d61b3c2e085d3186222c4473894b11f522c612f84db18a612ec24087a9014e037c3d987bb060a0c9c37e865117c521ae279825f106620c43d587b318a621ac4738bef129622c45e688fa98a7136c24084bb00a6037c628c285064e30de4a886fc9863219c610cbef17012cce12f8b3297c72f244778ba5129605f448c4bd7915a2fbc433411b82360c1a5e4c86717de22e25d8c5dd14392ebe31f86fc96670cac599481d84be0cac40e49dd80fa0afc1618b0704ee065c0078c37077a27725cccc31060d255e1ab8355128d0536319814c90db09945e4401d803a2262416c5c102fa255c36743019092210c3e684a9094e02bc180842f175e1b1a292c41308d90ad641686ca803b0074472408b87da129a00ec01d05f60ad45ba808b058e21b4443888517620d441a9887d0a4a0b1c16c884d10bd21b6045801d056a0b2416b82d5173221b417d8b7517622f5c47e486d916624245dd886c9733022c16386d717312f5e4588bbb10d52e6604582c705920b5c16a801d06a222ec43a884d80fa0b0c15f827504ee2f8c007408b9102022c46c47798f7a1de2045c01d05f60ad45ba808b1762235a0fac55117c9022e04589d9109e2abc26288d6811730841aa835704be0cb45ed828511ae131427a8aaf109a1fec5eb8767092e022c2948b9903e92f5e4158bd698430d4c12f832d11ae131455788490f5a1d24142882b00a630844704c4f874e120a626c0e9014930863678499092a17045dc8c13890630261d388d4977321bc45a88eb17ee243a5d8c4c509ea2abc527870893eb0b9c5ae40f981f2010405949bf850a014c557878d8982120200ec01d11c91e1e2a285b70ad91dfe07d84788ef300f418387638442075a00ec01d11b11d4e14287ad0f7d1d1612f832d155e1bb4260840f0ea630440f887bf01a60c120f8c4cf0e861fda00ec4a1056a0bec5ba801d0e8a) (ReplayFast.packedGroup 6 0x133a40bc32d0dc6097c16b882f106620c442287ab0f7a273455786ed137e0a0c5fd8b330c5a051c4278303102e1c1a427cb3304be0cb43718755003a1e642518c4a907b248416b832d0dc6097c291883d164a1ea44ec87bb109e0c1455784a30e892c9649082d7065a1d34488825f166120f616b84f31792276441e86cf0bae170459288ee97930b5c12f832d050a014c1a9874d122213cc5e48483074e126c4774b6996d207d2608cb33081e18d63ae863496d31b8c60c88df16d223844178831139a1c24382866117b60cb4371882f1066211455786ed166618b45e04b99898e13245e04b69865a1b8c12f82fb0f5227643dd89cd109e20f43848705155e1bb44df882f0cb21984313862d16d2154c5e080d3173102ae05780ab00b52cc614280530902120c26083a7155e23bc42485d7166107d60fa88808dff1cac27284870a8214ec21e841b0da60f7423741f583ea1da437f88e309e61cac27282b5091a3044048853a98231cac27282b5091a14ec02280e500e1303e240848309c630261e98bf9870e0eaa5f5c4d109011bfe0fa876911c61cac37182fb0dfe236c0a78bf9177a2dfc456885705921eb4577832717d52fe646f86ff11b6053c39586e305f60b5460488570f5a2fe45774c098e561c1432d88dd176e13945ff86f7160625440738c038a76150421e846e8dff1cac2b18c0310ae1eb412f86d30dae0b1c27286fe98071b8c3828bc50da52ff627183aa83eb07d44404ad78a1a142401b41f58ed207d456b88e297f71b8c1aa88518cc61c1a329c65310a10cae0728540856b139424041f586561da44718c1903ea238460c86e311be20bc41889cd0e0a196432d88dd056a236c3a68bf9864e2ffa5f5c4e50df52f8e0dc81b5043209225e8c45d00421fa25d8c55117610cae3b4832b0e622b5e60c8be311be2fac47084f304be20bc41887b317a2219c5f78ad711592fae5be88e097c7306437182fb11be23844178b7d1062219c4e687090e0a2dfc1a886590cb623745f1807d077a30e41628197091a14346194be38ab216b42d28197032a182c31f861f03da081c2728bae96fb126c46a432b8ed20cac3988c1903eb237c5be8bd109e61b8c5f586590cb62f8c41887b310ce23742ac83b90b5a12440b9807d03e92fae38388570e922f8e41788e097a313cc6184b7d96fa237a5e5c4e5079d2df616a84f311c2174c3678839102a13944a5848b11ba0f3c1d687ed11b52c964a58918964713441e74ae789e6252a195c6e306561c2442b874911c20b5c573432b8656215c3a488e1175a2b9e41788de86570d541a9835707861b8c12f87050cb2238c4708bad11be174c32d86610d9e23744ab8765106620e415a87510f12201c3d5874b11b6300c0a7874d06562f04573862b002615ac62081b495cf053c31582870ad601546214a978bc21b62516c9bf13ba1d54265862d0dd5277626683310ddd221613a8884937f0cbc317c62f0dd925ae5128629152e26c24b0c5ef0aa628ba42dc17d174921362a681770b250ad62ac863f0bba0ad23eac47d0eff0e243bec41507551da63b4889888b3136c23e440d88b2103434b4769800623923b3c05309091d6e24a88f48ea7151448f400380062362261c25f0982128c240830500a61d4a1d7c7ad050900763ae87a1065a097c00e411b8aa6120423e86cb00c209d45b040038006220208cca2d155d03565168284803b26d43bf811a8007046419686e701aa1b8c12f801d0e6a000c27984f509f60ebc261874f0ed21df442488430f5a1eec1428bcb06091d3e1648bd689871b8c12f82d50ece13d43ad43af9702235c5f7848b091a219c62b808305aa130426e8aaf00e2212424187ad070e20ac4da800f11b605142ab85ed1359000e19686e304be000c1d7870910ae21543d68845155e13043be8481058e014c144814f0db217b446d43af865a1b8c12f835706aa2e0443382e70db216bc2f685e10bf2236c46e88d5029e15141d787610faa212440487ad0ada25ac14443af8cca0ebc5738a3080071b8c16a80030e122154422877c8007097c16a832d0006235c2628aaf10921eb4142882b00a6236c24b8c1280070b5419686e304be000c3a784c30e091d3e371825f05aa1d9c36c832d04be17845e288dd0fe618cc33286311781000e196825f0da2000c14289b51056014c0a288db09021374157c5531359000e37187a90e9e19642508b810dc61ebc3d489d90e961eec4e6884f000628c415788dc903b09143178698902f198c0eb875d0f4118d640b86348fab0cb45578b3b0dda132c31987548987215c42a87ad108a26fa08cc1191101114617386d886531f541d841fb80e626da0facba5115904660fd811911c5069616a881d17b6257a08cc0d5003a2774426872910ae1eb446f885b0ff6216441287b70dc6097c46b886709ea07d45c088ad05920aa41538bd117b601cc0b988dd136e006c46a845b0baa04640a781a515aa2c8c34e411980e6097c1438aef00a600ec195809d00b604643b8852909861d0a0fac4f510261eb417386d90b5e0ca41ed801b11aa116c34e869708a2189c02981f505120c9c592896083eb16bc0a781a515aa07d42cb43db85ce0f6a194c2e70db2196c5e288dd029e200400d88d508b61144029806b0512254419386fd09820ca2426c0d513ba1b8c17d88d710ce)) (q (ReplayFast.packedGroup 6 0x1d960f4861e8e9b17340a78a7b0d9d1d1e08b811106411d162a385490e751d0617786d68dff29ac363c03307811a562d285ab0cfe0662349c0a50142041c09146918f02210a346c123020a149c25d45c9888612f22c7c6830e2d149e0858122899f190c320802889870bb424fc06d053912761a18345005111e637c86f70b0203bc52b4457884600a2229c0bd097910de18f820706490d7e12e85b10a8a2a640be880513661ecc2c982ab054e03fc1af442d8d2e27243674411820a14e21f6c1650b010f3640487ad079715ac361828287932fac268886b0976200c25e438589ca1bdc37d8215070a00a420f83c58a6e15040858120870b039c07586fe87030d9418e43298ab21ec210cc3330c661bb2081c6db0c5215142d8865b04321c14081859114922ab440888130816201c422882313621bb434b80db03fa008421685270fd20f2c22e41038cb61b6c10c87050b62151431483810862040c4118821101221142b486eb06fa0ca420587cf0735090e17082bc82071b6c32d82190e0a10c41c087070486040c2d885450c521a5c3b087470fca1f641c285691016212c37584090a4e11721c2c43106fa0ec210cc65b0b62151436d862910ae215442c88091026211441289b10ad228944b586eb0dda1a640fe840b0432036c3ab43818cb616c42a286db0c520e04382885710b2202441283c50ad10e0632d85b10c520e041e486968703196c2d885450db618a44118821103e202442289cd136215a437586ed0e0e07f41cc80db04860c064af81f4848b130423e42438cb616c43148225043628944078698843f043404341f58862040c4a341b3831e0b940e741ad8902120c07789f6835700541f341a98d922e0a0d3c4fd146102be057832d011a1a2c3718769183223843a688db035223540d38833108a1eac55786ed17b630420d4c5ef074e0f3c26084e7155e28cc42485870f5a05144da41a78bae1b3a0d2c48f088e28ea057c08d0ed2034447180af09ca0c9c397825f14322e0446e8bbd0da60b542f688db0fe6189c37b412f872a11f2095c3a91585034606888e082530114038411b90661b3a068c08d0ed2034416b874d011a1da4471872d09ca1bdc32488da81a30c9c47180af8e5a2ffa055c72d0df5023600e888081171e7c14240578b8a2222016c50117dd007e0948152803b07d43b487f7003a237c016801f058e0cb4371825f0a46022c42a8bfb0e0e281c02b814f0b9218a43768849108620243d687bb0ad60a241818305025e151c07e803d1291022e19686e304be21143de8aaf0dda26fc3e083050c5a034c0f84057978a1b6200fc32d0dc6097c2918057003e212442187ad0f7627344da8bdb06060c145fd814701fa1d0202bc6e309fa281c5278744805b237c00e802d0e060cb4371825f0116053c2e486290dda2c54424884b1086091440487ad104a27342b58c15051206b4216840712ae257c02b8c4281170b5438184f310ce022c42189cd18b1022e55784c111b6046c5c0402d803a1c0c1aa835711be13cc366832d0dc6097c291802d1092212c42187ad104a27344da8285028e014c5f5808b11ae13f44ab87610fde31640d2862d00aa1cfc1f684750d8e12741c084570821022e5ed89b50e062ccc267862d081206a2016c4f3065a1b8c2918aaf0dda26fc260862d099e033c240848d008a3084038401f865a1b8c55784c30e89007619686e304be237c00e870910ae215442c88450f7a209455786ed137e0c0c18286270c5a18a400f80d30eaa204c371825f0a46022c0f885bd0cb62134057401f8f5a097c1968285136a051c0a280d30f261b8c29187430eba257c3b887a10fce075c015802d0cc6090c10f8479094a02ac3638543003e16bc34e81b70022117200fc58111b5007646f808d0dc6210c4e687050cc2196c00e82d506aa0d4c1ab832d011618a442488090b92053c2b585470d8230543d6825f0512210c3e687bb109620944a3801f0eda1f7418080ab0816314a00fc8090b92053c2b585470a9230543d6825f05121e4c4a387650f9e310c3c480570306163c00f824507361a7c1e681b2811b00741638355065a1b8c12f8aaf0dda26fc3168629011a13245cc875d0eaa19843d087051686022c42b885510261ef442681d7060e02be05784a50e76152c363408d8dc60cb437686290c5a26fc557801d06aa0d5c16386e304be148c0f880d901a62d0c045865b0e0a215c42a87ad10261ef4144884d060e02343a0408b858e022a046c1a7028e06ac16a86cd0dc6097c29186610e0a215442c87bd104a0c1c34e81d708a61e843f5849e81172b5436c401d86aa0d5c19686e304be007442488430f5a1eec3e689cd136a0a145ed8705028e19844a3879b03ae0c1c068803d12be1ddc39f84c7015a022a00ec6e3065a1bb43168aaf137e0d4c1aa825f02562f043a187590eba19843b887890f421c1442b885510b21e4c3d687bd136a0a1400e81470ef2001c02d847507de1b1c1c2854b086e060c3498695011a06da095c35506ae1b8c12f8b3301a61ebc3d4874b0f76273418387050cc21a443468741028e04ac0d847f783ea1da43fb8b688f8313fc27e832d0dc6097c55789bf0946131c264830512be1f044a3885d17f51a6e142805317d506b634b81ad0d35205e31486968fef20f440b88e0899f1d0c5e087f709fa) (ReplayFast.packedGroup 6 0x1ac4354821688af120423e80eb08ad259e25d84b9017a259a695c2e705ca005a59ec33f167934a62ff82e50db133ae16e826b18210b4e43382d31159193e543864f19d527962fc89e49a4f19042ed8bc30b4e337409d86248c9f193c24e41e783ce00da692c5390d5e14ea691c4630a7134864ba86fc9a3f1bec37b83410ca5347638f8d19150e346e19f89869a331c7c5c14a9b85362a6c1504d1783d6050a68ac0c90052043c19f81df0639344e3388d118ce600da4e2c4a114c62712687c0610901343668688890b82243a686c5b30b9a222a685c9150b9a2242524c323063a043c5244d098a8a16cc2b44a8585c62a12683c6390c41341626e84d90051340e0368d0181d2120267fc21102dd33f61718bdc99f7084c1504cf982ca0fb42c18423182133de29d853f083a11ba67ac72f142133ce1088cf181de0d32677c21504260a8a642c9510c3d2c4e16085ab190a169a509cb130d2d272622289b3897e271c25c880581c632aa3cbc48d03f3011404340ff859205f42db8545029e15b4402880d13661ecc3cb89d918da165415382ab139206c41418287086603fc0fc80d70ec2284a676c4e309ce00a2480c4d9097923fe47f892b0dba240247fc6db0dc223fa675c34519d61be20f6c6230c3a08dc0f64ce5868a3394675c343130d33a630e86210ac2339e11a81ec99cb0d142778b3e89bf137c270849d167d0d161a286f699c70e9c1e7857f0b062d6c2128ce1842600a266fc17d0b86165266ec441071a100266dc3f70052135c05b84ba99b317a42d349978bd6265a66bc0830589335613c800e99a71a1c38d4cab821a32aa356c53b0d5a14e2668c091199f03940904ccd847a08d430f4ccb8bb2169a664c0bd0645129e28480fd876e122a058c4ad094e03f405846798cf21c52663c4430c393316040800e9987044c0284cc18872149265fc85512990ab61a9826505592a9636d8aa4997b1da444b4cbb8cfe1a0c33988a1115232e608188a2996f080c12a4cb58312073a334c1970b4d10be4e687cd0e121c142538229085e19a2659c89704ca2252348c6910dd532c646688c910fe232c1af88aa995f23240a7887e96cf2d9c43e4cad897e12e407180c69957012c0634ca98e32321438a4ae98a8a2ba2653c4490c39329621c841308e1328e03d848c9943062c15e40a18246049407280150141327e075834e993b0b94192813b0335163e1b5858e93f714744fd4c85822626aa634c23b006d2e9e042848c81a309fc06840af84fe02ba00ec1a300390236380808c800709fc0014ad384ee2b4a068c70101a102be0d180ae803b1c0400e47898b821e22046c27f0119000e38080028e9b0b5c3a649d38716274a5b2c6c916c92c2617d8ba693bb1b8c584464b8dbe2772095c64b02551d3e16a874e970b112c5c24b918bae2e42625c6df190905362db814c968719dc5a141a78dc2069a5c5c55d17152dee3718b7a96171b8c5854c258ac230921c0c273070130fe1198c3e94af110463445758aea312a09ac13514ad087e025821e99370d4c5d24c9984f21b2a02ac055050d325e135807d05be0b0264ac00900e1324e3fc861e992317b44f247c18dbe0cb43e04c8f85da1b62646c5f51901322e27c8a30991301b4643c2e9053d321619686ec99071204022848c99030bbc36c4c7f826a05aa50bca1707c931f60f5861e98f7061c15e43cb900e1eac1e5435f8c520d7a63cc25d055531de38e86d298eb09ac4c04c738cce2d7c1128c6c98e3201c2b4478f85561e3c0da4c6f801601c2636c5450b25090e135824298d70b8454b4c69871a0f02633c5fb13a9274e1d089d298cb198c1ac8b5e98c7199c5af442b885610d434b4c6187fe12e249dc5df1275317e1c783c083870b140e182be98bb0314191480b8c52202c2b44c5b8a42123262cc0c50979202e405884b0dd5314e1c583aa98a30b243f94c4b87162c02621c06d090131061c6861c986309ac4564b158bbe2c5258ec33d16391df64a0877c984f0b0440f82be984b07ac3114c11853e0a6c0758c10984309b414d8c1986720cec0144c11842a00a2602c3670d061c6a5fdc21b10a12f6e17582ed002d2f262ab8584978b1094077802885fb11d417e4b99867e1be25c1c6fb0dee0d04328434592a20d1437d4b6988d614da5a1c5e5166b06342d34b31929626dc08a8086964b09bc138800e962b179432b45c98b9212ea582c0ef01c60c821afc2c906bd2c0621183aa958710542004aad81c2031a53dc2070c45295e10281ec9493038c0644a2d859a0974512cb050d9d27e614e82a105d605aa4e4c17b0ee6164a4dfc14904c20a1a4b5c085057d1b5617286d492af17ec4dc4119823226d24a4c5590cfe1d9242ec4ff0e11216604282c4909f0e5c2a3856c836717a40d9483d8972208e225861c81ef1a0428c871a81eb03d407b870890431c6c3518718903f08e40cd480f8dbe1bb2401c55318091fde3978a188b5315642d447ef960202723f5c78302a51fa621885908fcb08f41bb47dd83d20d9c19247cf83d20c923e2c5fb05e11f0606a86ec8f6306642d642a9885e12ba080c35b0552040438447af8c62305420586ea816300f4058479f89a21212317c3330c5d1e6e19b87430f891e4e36f8a2c8f1305f416889f9105d1de6371835716691dde33084f90e091db61ac8b370e0d)))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc1d5842109710de60a788a686170de46f5830b06f21df42108e13089a15cc2be85db0bea34147028b84889b1df4210830b1c260de460483ab1a0a0f742f381e3089a2e142b08e0f0c4208f46f2844b147a003a226c36706d2113401b4e0586ce3812709c5ed0bf20eaa185c3791bd60c2a701c235045e085a6f5c38b0712188c6668941063212fc08b8dea986b078c311430b86f21df42108d051c060c2c3638c350ae6177c5c24c358efa380c2108379181230d2708cc5d001d2ace48b8925156624aa61acd05186a08f45d18e0f8962122a363c5f10bfa0eaa185c6c70efa34141bc8e0f0afa0e9c304894904b20c2c5224e0f86f21b1c3018e0b8ab236de4b886ca8d8f1df426d83791c1617641d3857309a2380c3998db715be30d436383769b6f00d46db8d529c1b087c2484e0b8efa10841d583dd1812380c26d84d106f21ccc6a98c349c131b242b08de6986b30d41bb8e078226045c2484c3586c630d42454e038efa136c268837906d2381c70185f10e7214546f189ab0e29380e703857d0ae60de41b3877d1a0a38143be83791c0e15cc7018d049c0f1df42108c091bc5113628c86810899381612c830b0d95380e0f18e018cde187a6f1c515091537561368de2970b33340f1861f0c460ff43444713822600da185c3150616085a1bcc77d1baa15cc6668713170a37fc1b983789bff30e43654b85801a366c5c28b55822e00da389cdd50ae61df45aa84b10e2618726fec2d110592d566ea8573199a1df43658d9b1a0a1234089804d16aa003a6cdc00b07fe366a6fdc76911a537e626b80289bef03b407782a09beb0b746e24df38286003a6f8c2df1b892d560f080370ac22d526f7c113021e003c13b80509bdb0cb444c4de780a2003a42dc7b70e921b3c467888f1236216c45d4dd58efa379c08b84b10a26375401b4de78efa10846f0cc090915354e11e8d529b3712fc071810f018d1df66cd877d1bc215cc66683a11b5637b425d83171489378e60c82a09bc336ac3be8de71bc2366c6f1839d1bdb374c0074de39b561dfc6f18deb889600da6f0cdab0efa366c11e83611bc2378c3bf83d31a1e12046f4c1f9091d379e3be8d9b131b31844c64de58bf2179c3444de38c420c6425e4de1847a2504007477d8efa36ac2b98ccd06ea36ac28a8ddc96af2d5c01b477d9b5637743be8dab1869377e62981ec9bbb370425d477d9b3608f46ea89410efa003c1e98dd0875f0ebc42b4ddb9bae1b3c41988310f56273438486bf0dc6376614288969baf234c48f8925115224f412f808a9b63244c49489271b62246a6eac23d174633a26e9c037088631626e8c481008a123a54ec2711539373e6ce8d9f919e24a46cf888e9b9337244684dcd9196196c4664dcb91a224ac6e4c891003a229a6e3c06300a10dbe01a836e9b8b09ac14f4dc3995e225a6e0cd95090136fe246848b006e020c1dd800e9b7b0f4c1ce848f1b77020c0074db985d20a726dbc3dd083611b23d8c5e90f6136d649888e09b6703846554d95808e36526d8c103124136be0128027069936b640485689b53056c10b4d9b9b3636ac6d480369b57045c08784ba9b5315846664da78e6a1b5a6d2c49910f107960f281429b470b4c3674da196ea1b8c4684d9f803a22926cecbab0d9d366e2b083fd0c3a269425c4d999b2e1da44684d978ed2234c46488cb020623326cac0df018d208e22188229483097c5204d938b5a04f43654d9187a6122a07fc25d01fd0d7e4498917123e22a41af88be9b1f15743654d8d8e6e1bda6c5c40903e1362605e80eb0645361e31386ea999330646644d85822604341924d8384720dda6c0c4dd090135fe0528b2f0035272e2d98c6d13961b3a6bec551091e12342238c5e9af7106c21085409af330a426d8929059a1a2c193847d074e23d439b85d10d371b3c41987ab0d3530a626d8c289aef1ae4359822b040617c412a4d758be233e26b9cb250d9535c6364829e9adf02042494d6d926601b42408421130e12746aec1610545356e245848d077e34ee03d80369a6f0ee469d4cd781c2032a5cecb9f12952be62a885dd19c51a16342851d15f21c443868b9d0a3e147466b81971a6e1b2413a8d5a9a6f065c1628d5d09122e2a66bc277006e065c66b4af98d0a147428f867b15f21c5a342cd370d0a35b269bcd4f1a6e0dac1b68c329a6f353c13b871b0b46335a342c6850e3634dc5838d5f09251a161b5836d0e1e1a14619800f0ab634d415d85ac9adb1c6438a836d1a6e26ac2484d6b83160b126b4c48316b601c26b3cb9f1acb062c1614d638a5a11f26b0cced090235040384d35806e0eec69a4d5f877a003a69bc0851a6d357642c8cd71a6e34fc6adcd59001d21661b688589277154449d4d59877a16b26abc9b7010634fa6aac0851a992dc64a5843d16e1354e11786b89aa304546a649a58896045c4d24d4f8106124a6a6c67f0cfa00da33ac6750cee00da6a5c6bb0d66083c12a47838f061d626a4ca330d6d2d4613582dd16191a160ca855d006e1a145a84d4784d60b746964d458ba6222a650c26b05ba32826a1c029075211f26a0c02501ca11bc29c4d3f8aba156c0074d3d908a2c8269dc5eb0b5134e667684809a6f1a1434380369a6b2e7c2494d3386ca1c6a66dc50719b534c633982510d6d34be09e8137039934b60c782c08d63) (ReplayFast.packedGroup 6 0x38ee185807f074e2e3a6bcc3a50ddd2e3e6f18aab08920f021d2cded1181070e5c7807f0bbe17640e183a50ae61bf41d4849d1af237ce4608db3811a22626bcc8d3124a22a412f8d791bfe22fa5c7c07f03860e9437b86fd1be615cc5c785f10efa0f046d94e2b8dc62f4a5c7c6f70dfa37cc2be85730c121a8c30f8207171e03ac6054df387a617bc6d9cdb30e6d373e15e8095058934462468b4f888e0f02352cccf0a751866466808d11451776025800e874b186403f85730bba0e9230cc07f0ae60e942ec85ef0efa0f046f9810d091d17763be8d11090238ec01b453d8a0e12ec70e81050d461a9429e43a58b5e01fc2be81c31c9639841d285df169e17741d4846f0c3120f60468e2a8c3318646e78dcb10622734731883d09e6391a731c769118118665928a9a874b070c7308e4b00fe15f42b983a50c120ea43be86189c57253444a46199c620f0430c8b251c5601342474e2b84fa00dc0a0813d196608c410b8ab3005236f603584808c3336f401b84811bd2019471d80290c3208c410b4b5380d634e241ec7310a6d1df61fe883c874b0e941fe8b52874b070c03f83a50b5e39842fb877d1c62392c2be85731b2213cc7318dfb0ed237347154e63964a0a6c15082f700d2017c014803703ba2e2a3bec1c30e621df2730c07f0ae637fa729c26b05ba0a6a6d9c5011b65392e03f85731ae60d22723cb7516fe23926d9c4bb1b661242718c0331c9637ce28b84ba8efb14043be4ddb9bae141c72584ba9bb30f4c71b4dd787fa140c25c4dbd9716079c0074b8b8c3e31a46f941c38a2a070a208c30301f602ca0e1c94f03861bf418584bb12a603846558d9108212ace00c82f503951d8e18387630609256e05b80288d7f1b7c71841c38386146c25d830b00fe04344a98033074e10461e089c68387070c28284bb1b2a2faa1d7c0370176390c01441c383860c2c39c85150e31070e337830b1555061601b8b8b001d01fe0c284db00fe070c3fa877f07ba1bdc72387370a0e104425d408b81161b3a0e1c18509b601fc18585af1ca62acc37e8ddd064e13cc2818beb00a6383c07583f70efe00a424e83e1041a08441038dbd0c0637646598c851b861b240e18af70d7e233c49488a5161236d41d746bf92b6343c16986bf1bb6375c5c08dcc9bb3196463481cb058e238435fcdd70d9e2b6441986bf0dc61eac6ec4e5f8ac2370a6dec18509b6394c6ee8beb1c1e0fdc2818dbd006d397628084b89ca7061426d807f0dee377428a87369c7b0bdc40d4e3b9bd20fdc659861f03ba38926f4c61d046e188a6dec5590cfe32cc30f81dd1c4a12026d8c4d11bb9218e16682d910c532ee464894d11692ace2688505089a12ec1ee8539020a37720c2ce530a2e01fc71d8e3d0c02394c72381851b611d4e3a9865b11722dec466475391962dec45b41859c7a144c01b83d3074613cc1f083950b5e06142408d05096212cc0ee8e211746188c0078dbd0cb2150c364805100ee0b4c3678e5b1066201c55941858a2600dc6f48cbb0046061412681dd0c3e08ec3a98049091e38a4038809502aa072a3a9cde91c4613cc0ee861f0cb208ec727800f00c20b4c3678833100e396c48b87531565396e6d08ad8830b019c0b08037001e09bc0ee8185001d32ee6f4802900d601bc0328cba9bd315847144cbb80a600dc0078cbb04ea37a265dce2315ee003c6598b8d028a0b4c6d188330f560a1c4538cbb113d39663418ba2830b06140a14e579172228c16682849cab32cc0074e5380fe38ec71e8d910c013946485849910ed393e0aa81429c9b23444ee892a9c9700c43448e1c9c3f12e41fe84811bba387c724c0310d11391e03f8e3b1c7a385c3004e45919a2abc4514e438d06077430f4e418182003a71fc629189538f62f58b4f0ab21dfc1d5844d0c3a240433f8111006d38ee03f860b0c060f4c2ac8b4f0916145c01b8d4d0c3e16b40ee8c3e9287250c6254e3982c20a6a71bc50109152a2608188de8d8f081c150407f80fe136c54486c71c6b10547078c0a95132a241e9807f09b6291c37e86a30746302c24e80eb068e308c7144e3381020142718c32d060d38a62478dc3808a003a659c56103ce187a03fccb3072a16bc714842108f6341426883ab0d8e0f742f18e3100fe196471986151ae6370a719ce21001e030425f84f3022a38ac13880509c4315840f0862280ff38c43998e1d18461ae400782030416083430f86c91c120a8403f876911c638844674e318e66344c35c8203049e18841fe80369c5338a436384151c5f383c2404e1d816e030470e4e2995120f4c71484810a2e12ec06f8cab092138a66898a890bc638bc18583a30902383c1fe8e290ac2186c70d8037033a00a4127823e9c5f2a241e98e2d9872388a715c769119e23444698bad16ea2b626e1c769119e232443f8dc311962eb436789990f0d38a630f81e71c4a389e0ee80369c4b38640144e1d9c3a00a2711c48f0d96020c4ac4e0f8972383c25e4a898efe181c3368a889c432eac6ce8833100e1eac71088c910fe370c3c388ca9c43236c440882b1131387e25d892d008e3876611800e9c37120470cc065001d32ce6598e1787a6378a659c51508992bde57b8cb29c2b053c43e4e0f82223652702c5130a2e2b4c01b8885001d37ae4618495118d28f6468835311791df61ee8536889b)) (q (ReplayFast.packedGroup 6 0xcb412f8302807700ec468889101a2229a01dc03b1b42154c0fa87690a0200b434d85930cb218741ff8a571a9e124c0428e548d3721ec42f832d04be0b6434d45938e7e1b3c41889cd0e0e02bc2c9889a8e7f0b5c16d88608b2702bc24d886083eb230c6f5802d0936219201dcda11b3a20c44e681f50076232a0fac55303ea1c1c4a6887d015e225201dcaf71756367441987ab10621ecc41c88150aa621fc44b88ab02fa20b41558359007607d632c883e80772b642c9884d0b2e07d42a5873f00762654143457b90fe0b4445545718af212da216c09f0ae215ec32084cf16aa2b7c2164b55817a09b460c8df716920c8a216c09f099e190c5aa8579085a17dc47085af1b3a20c44e684dd18ba2392216c8e10b5e189c6da842d08f9317661684f312cd30b65e98b858db6238a216c4c11bf223943678833108a2bac48e88f31246242c32d845b08592d5631b809e906f341425d46798a3219e2411c5530be21a8c64941c386c60d8401b40ff84f6317204fc553106e070c411809f199a2d5204fc82301fe0ffc25883f7013e39a20e1c07f106e30b42a98e85170a070c74383f707fa07ac0ae861f12ce00a43448ccd16092e1613d80c51ce2262c25f8b85199a0fdc1fe80291cf200da743c07f001e3a161ff83930c3a3a0e22480fe9d0334142424e7f87660e4a73ecdc3090539c60628e71131515ce3fc857302d120de41b85170aa61d9433880369cf3044c73c48378aa601fc41b858502ce39ee68289669cf303b402848378aa617bc2f8807f106e19c44ae83c109151d963398764965733345954df989a637e2338c3fd0ce2187273bc4d108f925660b38dd48ebf1d843d18248828f051c13081770ebd15ce1088320861700dc06184be80ff2564210807f18120c2c245407f8ae60e846db807e9ceb2e044724e6d9baa09b41028e6c9c9719bc4a044b792b20c2c2108de112b234141858573074e0e8403f8e4b18690e2e4468923122223344518873029e0b5408c4237846e08cc2d6430b86160e2c4ac84b11bd239ba185c959061601fc25b896f1ce712cc738c32503c63412737c5130a2e00da4acc95907160e243be49738dfa0e7c4b94e6d98320c72735c18b047d38d64568e1f85a222023fac43d08961ae23bec7f50efa37a401b4de58d1237942ed877e9ba70c6c3114c258fea00da4acc07f0616256425b8c251ba6387a612c30b00fe256425b8c59061601fc4ac8e35096f309425b8ab49ba73164572c6c9096e2b9262ccc59001d2c7e13c8b1e97170314007409f813e12dc55a896f064a078c0f4802901d6003c5c58dd29cd303fc25b8e6592e20c7a71ac4b712de0c7a70fc09f082a12dc55a896f013e12dc19281e3182e00a204fc09f09792ad613c8ab497170454028499f8a3609ec06287dd1ba5256603f830b097212ec4b383fd03c625644b8831c92b3078c061898b133e08444ac8b8a9b8b2eb456c4cb1867e1bf2413c447089616b20f2c2790aba07940c9803686f30de4448468d87523752189cc73128907960f280368387309400740ff8c3a37a4344409f8626188a03fc30b072a01fc04f868d03861b9c26d86f70dfa1b44394872b104e2c0c1d585ff0bce387c70288990ed2232443f88cb01fe22aa413c1c309b61bf471a849c83871a3403f8cb100fe1a3441385f91c261dfc0e148278d1a209c03f85ff013e37143468d99013e1a3473284c111c60e542d788e51b4235cc2a188db1016237a732c48107a62de47144dc580fe1a342688beb1b8a179c7184e61832e0af26e2c07f17d61a342688dc50bf238c26e2cbeb0d1a13446e28e318efe383a6e2ce6500fe17fc1ee8beb0d1a134404f830b11ca3714035806501ca150429c86d10a06141c01b800f110a38c26e2c09f0d1a01fc2ff8e6511ca0e8c1ee8beb09a20c2c6ed8dd7006e37147308db3150137166e28dff110a1b24733cdc3184d39965f58e4780ce385a718caf71cc2391c540468d813e01fc2b185730bea17cc00d8e3109b630a437e83a90d961b44395849d090203ac02480290d1a003c03880a304ea308c03988e50cb223044ee88570f6e22b41568ad51c6f05f44404e3180fe15cc04f8e311ae638da730caf711a224744918891114e22f451e817d0cb625341648a8e9c8f023445188a110f6218444a817d0cb60b3c1a98a8f129938de2f684d10bea22646fd808d118138c61d4807f0be6176c2f68573013e1df41e08dff090238c471b848f0d961cd45358e3b812a1b5a70bcb79001d371636882e70789027e03f809f0bb632c62f38826813f027c70b8826950332c444b48278efe0eac0e1c4211c5d04e613582e11b8a1b2c09c881a813f01fc18585f3171d01fe0e184db11c2209c03f809f038615cc2ec85df098216bc6b98e46904f01fc04f81c30ae60c2c4a9867b104d027e71d81c300fe15f42d78a810bde17c423d88e109a213742608e610ed2027c4688833108a35e2730c4c1164a0a8414f8327058e1b3c419884511c639365ba86ee95032a044704e4b94ae122a540ce3b0386130403f857d0ae616bc1d3860909ba11ec68284d11501321e5f6890a95032a0404f8833108a35e4471409f8d9e21a41638db500fa2fbc293809e950337d44728da1164a0a8464382071b461d2442488570c3e2a0432c8e4c9c8f2eb43678833108a372c6bccb751af1) (ReplayFast.packedGroup 6 0x13cc01d80130bfa341441b84b901be1dfc2424313862601fc279873f9a0a20dc25c83f70f7d13e62b0867109f114f600784f9806e19cc65943138f1e13cc01d80130bfa0c4c475853d10450c4e3c784f3002617f429e8c8700fe11f4279878f0a7a07bc6d080130bfa16bc26088750d3620cc41c8831108a20544e68e4d15d618c43cf84f909f61cfc5578331062622823cfc8c7155e227239fc89710f6232a34dc6cf0f3e1a6c24a873e90eb14f403f85fd10d324cc434453d804e13444ed8c610a7a370241ec15503c2085a3ebc55f07fe1ffa3c7c4f30f1e18f473d478f89e600ec00985fd0fae23ac3c78823892a240a3c7ce7b004e208c268853d1316375c3c747d7802617f443a87d711da125448247d789e639ec3c481e3107a158413c8c230fae393a41ec4f31cf61e2412981e3004e208c00780c504f639c407f84bf04220ff4399846d0d72354c689883d06c601840d08ab290f72cec189487589e6208c26889db1bae262c061878f8f1e003a42fc0710901216e1a88324907b09ec7388cc3006d208e2af83ff0ce21d94185481d84da332401447d78cb205cc0c38db513951e3e2b08765006d1e2619c825303c6058410b477380fe1162294c56104f22c4207ac0f50a511d4613d8e708027238401d801311b51aae0f08da88d47157c1ff8e7e8027004c06ec4db0c7201fc23e40138d160374351863d0d521aac5a08d050ea2237401d86070ece16bc2a2801317d2266418147679a0a1d4e03784808ea315040728bea8d471a8c46e4703893221c2351c2d100fe037401d86070d1616bc00945698932217a009c881170a0f0c2b48be9175a371441988390cce201c422874b11b22264471814f16761ebc10c875d0eb212643d3875100262fd22b4c933084f186446c42d180fe39da06ec03b0c0e053406e88dc829b18ec1fb84670746136421340dd89e6037431e8d05106e24b424040dd970a22042d780dd0d9e0b4416d856881bb16bc41c881502f620cc403884500fe00ec30384f301ba238c46c814d085613e427d894712be2cec44c89330c33126443344b5983209b423e8d0503c612d431040dd89a2276c5b48d251bae318435486a301ba041403f8121196611fc2c9c061001d12d625a83228af7127437e442d863e0c7405e842c84371dcc5af821b044a06c22b4c4f317ad0f5e1eb848a82f705ec3338c6c8a97103c2b4442d83c600a2215c845100e18c4684840b15d510261fb8426860716bc1ca8a95096d0c061028c7e83eb04140eac0dd0241027e04183b3001d018e6758daf1ca500ee4728571007618fc2a9858500c6027c0ea815902c607b44bc8baf0dee1cdc1fb802901c225e44f841d58ae200ec31f85530b0a018c04f863f03aa37cc108863f0aa6057c24e83f703d9075637e8c4709aa1cda04fc03b0c7e027a031c03b0ae2192404f80630aa616140b3815f12f207b45d783f70939018e01d85710c92154c2c288230dee311c108897880772394470803b0b2601462a98ae08077164c2168da1007615c42d78619078617dc2bd80510d9e24cc5cb40519b4220c44e68051123a248c60088bc80a320c44e683010ea61c0c02888b90cb622da028c65900a2133c321830280a3099441887b310661ef43a485531d0a161430f861d03ea059c0af81d507ee0c9c184800f0052029c138806300a20a7403982c710d90c0641889cd107220544128833108a2534383870510fa22e445b8355103a21341808b2d15d61a5c215833108122f02180c8b71172154c313862d1d0a16140b3815f03da003c1fb80390052033c3ac8301000e152c2c8457b91a2232c466887f115615ec32d87890d9e1b0c41c8831102a27343d987d68c33164c01d85710c1205942a98c1f0b0a0c0c2674593885a368401d85af0aa61d9c1e185f71b9620f430c85930ed118662d78da10bee18642b888cb10fe225c32d82d71cb613cc43f889705ae1b3c4198845078620f42a9878e907b186457b8bab1b3a20e44188815139a1ecc3eb808d189220f23ebc8cb10fe22ac32d878902fa319408087050a96165c21887d6907f14043cf47678ece00ec2b885530d9609d413b800f1d0a2d6c267482d81c612fa3c7c6cb04ea09dc0078c611d0a13046c34767807610b42b885af0ece2bdc2a98da10f1e2e0441889cd0e0e31246068833108a1d241968c4b0c4e07d23b3c42d15ee22ac01d85af085a225c16686cf10661eac6d088cb119a196c56c84f30c12154c2b887670b0a307c3208d05106e1efe49684848ecf05140b182871a0a1d9a3cfc48b17de123452b8869097212fc26b8caa8f1f1b3c34d849508fa134439fc89d059a22ca34dc89b059a22ba2c9c50109161b2c1d98c38807710b42b885af0be217bc2a986370076234c44988f50b2616140a2816702be07b41fb83ff00522c9400780bb00c6014457080731252247c45f826502fa0b4403b878f002221e22c9c92b11a617c431b85530ae222a412f832d0b0a24a444988a905ae16bc0a28a24807715c401d86370aa616140b3842d02be07b41fb8029060701bc740403b885a368431b85f10ae216bc01d8927119e1da445288cf04be0cb44478553015e07d43d68303005a21d416a828500a61e7a181c88f11760b2442d41f58f7e215c181870703aa2b7201dc42d0c6e154c33885ef0be215c42d7803a81a3))) (q (q (ReplayFast.packedGroup 6 0xedc43f848d1b22262c5bc86cb100a1cfc0ce8dc30c2a186c1b8823f04b62686105820d0541267e50986ea932b004c2fc88ab915612324c5c2e116f209ac09c86cb184e157c6e1496790922cb2494c00b010d22ae2458a57100921ee26d89a0900b12e440284be90c7318472084ba8027004c470482d8caa05742c2480f82ce16123dfc1651be91df626d84b486df00cc1b7469b86d61c6a1fcc03300160fe406384be809f2ebc25d821101c200a2009c69b00261efc25d84b90c2a183c36586fd009e1df4556473f891a1cfc3ecc081006d1efe26d80128e7f1a8c007454b8816152a34dc01309b612ec6ee8c61097202dc1fb89511c3915c6268853c8027004c2b886830e7e1a6c2a980f70f7e1824407882c8ae3238c009873f0d36154c3df85710b5e1c6c27087d90c4e135c4318c610d9612ec0278e1690c72fa44198845029a2302407c68107fa203c6fc84b8903b37e466d84b88f7f004c39f869b0ae21efc2fb8df918c2375c1e08de28e7f1a6c39f881d00261a0c340882d8ae2154c351848d0d9600dc0868081001e12fc09b860f0b092086351848d0d96120c5ad8b25006e01ec02680708e7f1a6c2b880f70c121efc39f43af99660ebc007481d802603dc578480f87fa1ffa3ecc4cf09c11efe0b18c1e87af0f5c38c469b8d36102400943d7847a0f5c4d589c9006d1e7e46d86eb0c52237a3bec4bb0d63043424646a99a76123234dc0f70c021a6c1eec4d113b636c408283dc8d371ce407bc0130a2a03dc34d80130cde18dc60286710d511abe1b48751001d1aa64c980368ce3154c338469b80261454009882101ee15c400986798cde18dc27040d18dbe034229ec4bb090a043c6ca44b5896a12ea270c553199a187c09a858488530ff4214882d129d11fe1fe8a9488ab09941968c5088532d0433840f781ee2382206c2d7105510266f18515195212321ebc51508a907561b38529001d05366f6880e81ef004c33783d7002619bc1e980130a2a0754357807f002619bc07b8c610976102427040f780261c7c47185af002603dc39381d5029a130434d8833108a235424a879e829b004c38f80f703aa0d2403f85fd0852146428d84f902da10342038037029a003c29e802900ca11fa29ec1dd0d61103628d8519081a3412214c14d03aa01fc009866f0852318425d84e19c3a12d66ca84848853004c4108d0500261c7c07b81d5069217f43378c2302da1ac40ee8d9b001e10a4232c03708ab044c246442980fe0ff425f80470905075600981d51a0a259c4cf8407129e146c29e44078abe0ffc3be41d5802619bc0f1861f0c420ff44ce8ae5104103de07b81d5168103de03f80f70bfa1efa147c28f16e503de303814d01ee1d9c01440f78026181c03f814d0cde12d423e80f70e2a19e421440f7802619bc611807f080e03dc41084298a3610362588e59006d101e00987111b3624dc00743d78d520f4e28a871486fb01dc0074345801e01dc246401380262654486892911560d144a884e11b7a369201dce0f0909004e009803b11b50d163b988aa83ab008c3b3402d92ee1bea009c8e100260d14016870317d621ac28089da802716bc01d80130c020f0c4558345005a07541eb862712a2033c44c842906fa1b3c163886308fa0e741e98d911c0a123c15b8e2286fb196c4198839080e201c41288151362342434b840d0fda054422a802106fa1f641d844298852004c01689ca8853004c01d860111560d1401681d50c4e25440678899078616bc2918465080e1b3c16c8866880f196c4198839100e209440a89b11a121a5c3f68151080e10a2232c5450b5e21cc16c887a885310a45e843d78c8e25e20eac03b00261804455881d005a363403f86a308ca14046ed84bb03aa0f5c29c42d183c603fa016c8e11156207401682d1182e2542168c01305a21cdc40e86f71155180e108820d03950b4645582d113162542181c3f712e900b640e88ab002600b439b86fa805b2074455801311be1bf431388dd0076004c3008603002a0d142d783030d9e00b46da498b80d62faa181c65b0b5e20cc41c8807104a205434b844f0b5e151432d8303142d207626d88aa849b191c3e5824d190a188c222868889bf02f45a4881c88cb11942044345915600ec009860113161cdc26f8344952b1ffc73d48ab91562392512ccef1a091c0e38189049397241c24c88729333040c48343dd8a720f7473b4995802600ec300898b9bb239da41ac2cd106922fe31684cb15d522de2b081429157004c01d889391ba236c54488e290ff2c6c592403f807e016a292c6b90a4a1882009c01311c920fe13c8322904708ac35c4673846a0c7a0edc1db063912de5a0867317450c4e4bc84b10966037619f81e3186a1b24191401381ba004a122c27518f5004e470803b002617f412288eb112e208a122c0130bfa21fc25b831310ae21544048845092a20fc48589050a8a0c0c44982450f3d20fe01d889686270c4c44a887e862712dc6d08313107e004a44bc4d11cba1dfc73b483f8bfa20fc5bf44b790fe12dc44ac49511b112de01d80130bfa134423e84b70efe114c5a0489390120c0c3df487f802617f446a487b8d9e20cc40383031ced0c4e18988e090eb132c3188aea844b31b411287068f1318f43c44869823a36523dfce7710d11e3e319832f16590c4e1898b410c7a) (ReplayFast.packedGroup 6 0x16e42df88ee88cb155c0ae8580885316cc2df88ea861714544a9830b16d615c421485d9139110a62b88559085214544a9830b16d6113451284dd168233342324a258a7a254a2b8c30b0a2a15c451284d1194928964a98559129e12ec29e810f144a34522b8c51512a60c2c5b5844d0ae23362453c915114e1d344484cd992a614f4652c67b0e2a102426d8738971f174447545c78b8e244a58dc9230b8a2452540cbad011528962bc807e90f71c8443d4a0b88da1ada4c1c5cb0b9a220a204c4090b121454246848b077e0ef4654871d0e46260c2ac867b1302254c5928373056e286c68a8cd911c6237c46088ad15aa220458d889893071024185c98118fe031413d8455001e260c1854809831a16a2102c26d1baa0ce41028322900b09d46c7440988121454505851509161024455836515be0e3c5c7472590c2125c44d44098812146666d80c518fe115401b447f9012280a22ac5190d020ff423f84bf0abe2e2a091c12301ca3402204c4090e461c7428a80130e4a289436c82ef1132238c24688ab012a120c1d38a8111be237445688db08aa2202392c51500261024391871d0e4a1234455821f100a12ec2608d9b11c6329436c82c711ba237c46088db0dbe151431485b110160e5424183eb00a62f6c6c84d9b8aa6338a62ac8371a0a31526ccc00b001a09f45b94d9380c2120a512cc4300da0bb451282ed126601fc36c4d9191821f063e088989b1b1dfc31085758efe15d43124b358cfe2cd2586c18f05ca2c4c5864d878cfe18921fcc4bf0972038c1fc4d7f85da2002669c36719a535b65338036954f1b6c55387049acb111c22585a49aa718a446d422d846208b42d34d4f829e220a6a0c1e30c7a187a69dc3d10a712d660128b5883bf077c1914d278e6a1b4a68aca89143626ac2d34cef877e122a675c89f04ba22d266ac6470df92a262d58c690b4911262d384490b5521de21d853e90e321c443b40ff8ce603fc66a45b5951223721ebc5b511d60f5c4874b2d864e1b6c3848a4f165921ce2a981e3099e188a438c87110e6040c4374c05980a23723a8cceb01861d4455a800e99d700c4019830a99b700cc0ea4cb9914222a44538cb9113d332601280230cad2e360b88b8c998701f41738a8f17b932ae2fd8c809933155c64c46738ce60c8a35ec6bd0d6608c412a4c9d801e324e03b848e990f021401b4969801e021c4b44c7f84f223ea63dc3e907ce106c2384b0990da23024ddcb09118117564dd8a1b0f29170e2e18919111617544764c7382c6161a62ec21102e12ae610a834e94bf01f452f4a8f94360b02189c27904f6003c1ff831312a21bc42294313880e0c4c55c4979951e1c1a06ac0d50ddd19161b2824489bf075401b42d1867a137c168800e89bf25e451a864509bd31460118167135931262fa82eb19f11f762c2807f0b011abe1728b2e8a3717b460041d586d2146a062c1d504f603143ee451b81862ad4018851b06161aba623c5ff19010c2e1ff830a83ab1a0c0f481d50abe30a61ff8624983f09cc15f8c9d0589305e384870506a219642944c0d8dbe1b8c4954c059512236a5dac6e304ca2ed20e9c1d3039e08b40d04c018aa6292a5fac2eb165d03c61718d64817702ec07846bb8d762bf657e86b497d3154c31b8ccc97af107c23840cd801203321c2c72b0709037632380dc97ab157c7044bd185d235b222bcaed08ad287e6148bd4883319ec1e985591652287c38a851f143616b401b82350c4a333420c8cdc885f1b8421744df89be00a25e2c55d1a4d033668a80cc815f1c040574bab888a37925cbc55d1b252e260768d40970b2d746bf4b818b6631ca00ec27f003910a628c842882f716dc0bd4b77804e39b25b8c3b716e1278637089e0936714544d947c184be1f022a6c4dd1b7912de01184b683ab1a0c0ea41478a9a051a35fc25f0d7d2dae6cd8c6094831b7c5204457842a115a53cc55d14f12da60cb8c3296bf15845c4482d8aae20b25aac27f1b6904ae2a8812a96931c046d04ac387122b0a576c215178919c631b867094eb00f43b14a138e561b4a04fc48d013e122a21fc6bd087e11b24e4c48d0aa618dc3658581009a04dc00745c39392170c2dd888c939323bc2de888293630594729499984161af221ccde908710426078810902492656246848b0e4a32a2442c53f0a6e03a4410c10702410b2e16588668e9f099445644d59216240c4828999121910e609a862287bb109420e86bc87af170c444401380260f7421c871d07ae2bb221cc0131426004c1ee84390e9e1cac26a8a750dee08541a380e70a751d3e00989c90872398a30ac89f011a245a21cc61508710f760098a1313622654009848d09160f7444288ab15ee17fc6c880fd076611f42418dc311323414029856111c620845408e430c4e1f043a7888087bb004c4d88995115617fc1ee8d98910b004c455848d0106021424583b7076632a401b800f0da20dac4424b1b8592211a588c23903412bae488865b122d2b760198e489567109432b44558c521152556c167183d2a562ab8b76942f09bc5b586cb027e180a30ac9c9002510e64ca8614882714dc21c841308dd26c600989b1142717cc45549b1802627244ca8615002626c44e4c5ff115526c600989950c0a1234245887f076632a436586d10ac21cfe6e1881a8c2b1814009848b0766)) (q (ReplayFast.packedGroup 6 0xe1c51d800f09da108c01a8245146a0dd242fc5ff0bd206942fa8897010623142458c09004a13b442f48c58bea17fc3bf88b10bd2069444b808511561b44395871d107a166c2908035118a120427686f112820eaa462c083003201c401280230756314c12b800d02de072c15c86ca9163302c26d88b0915725f436986d70e8217d42f482eb05ca228640e8897034b0694246489790c621ee01981151476122a431c1f9010e1204005885389da0eaa41ec5fb106f1ca4369481d890635a4022800b091a2d3c24741c1966226dc4a580450102302c2908b9b0896070469b44e98df6191c274412f825e3422404c7111acd1df637c86f7067e13a2261c4c300da1bd424e86c78746121a1c9c6c90725017e02f800e8d630edc28e848a80ab0b6413180548d4701bc1768d0301490bbe1778b4c8d3b09b414e8c2100de338234dcb7f149e35e22e9c50b1329171e4ef8ca90915112623e877f1c5d04f609e86c90892169c33f860f184915c6245848f0a3a147c026800f006e1a0c5b245198d0219ec1e045158aa6133c2c2816702be07b420b80288a0b136c27288c509ea231a27cc55307d9137e31e8a2b0d6911560b38580889f177c1f642db91020b6c433444d8aa235ca214c5510bb21692183c0b3024e0c1a204c71b15621c6209dc13b03310f4e0f18620875f17442e98882818f015c49080c71221015e5b68057111d093e12789211222172c477424f849e171c47843498aa2332a127c5c5171d09064d681630051084e341869a83ab15642f48b34839f24142df88e8835310a447685cb121d03162f58808809f15c447685d11231004e0d48d05002619bc26e8b4118461f5c28a804f0183003c040848c809f10240278013018203140d4866f1a0a13745a0803708c20ff44e441a9929e031428a80130cde282c01b40c58a2a10240278013018219bc01880c509ba34145a087d7049e13e435b848b091a0f4473e40c58a2a12ec06280311b810616018803512a6156468a41559a1a1b3a092c015013903de1e886b68183178c07b40bb86d6064413a82c4812709447354013802614144ed8093008e2faa049c0130a0a13446308e17002614144ed804f164621ec268894f18c2024c05d8395006e003c6d5810512a614e41ef80130a0a21ec268894f03aa013c4ed8105069214e422784091646073c497810d103a12e4240895500a621ac57b893101461b3c17988331072201c42287ab104a0ebc3be86590c1e20f4120869d089a395a05dce770025024e0188683112e003c2b086c68027013c04983a70746004c28a815504e2019c05d8519024a06140d480c11c6506a601b8b570d0206a46824185809e024c1d1801302aa145405d88aa824b049432b40bb8012136c43180ba82ab013c0498013073a385a092c21504262a7205dc06709b615ec24e8d0f024a02ec4a840138a2a004c027840902aa03f4246808107a5055628a801309b612ec0238c0a818f173444640138a2a004c22a89b2802710240278093074e14540c2892f07460e741ca80c70d62075400780130ac2255441b8023039e1a8c038848b15e21b2c24083ad07aa196409e84c102aa137c6ce46a38d62145465141cf9242244c49386290d4505560aa82f5039d20de4ad88368efb158461186271a12227c464877d12291ac6063851508120f4e4508036818f145426d84bb0d62145426d84bb0126013c1d180c70046153462a40c780520f4c0634185809e0e8c1ce83a7194a254c2ac867b129e36ac68a8c0903091a8e49088a5119e244c493891b12862ba2049c093126e1a8a3eccaed19f51a8e049804f0d46385a049c51508fa248c027809301fa1f642464093812635a226fc8331072211440a83af0b22151448888c910a62452049c51508fa248c65284d909be26cc2388092936700cc1fe8cac89bf115426f492389b622ae20488a18d062bc2049c013009e120c1f580930919225e01880c5018d1b1e01280231082195c1ff8e548ce30124007453d82be2f2225ac9d70d9d113649188a3065a23321fcc26d1ce50ebe1d7891c876b0ed41c9430b9146171444f420396061bf2027c2030a2a013c2688c6113b60c2c1fc8013089a2074060864308ca003a226c51507f236c402743f98a2a013c268894f13b603140618036875f246445088cb1c7e243a101c897009f14541858409009e19bc07b84b504060fe42a986370ce230046288b451c960ebc41b42038066282c26e8d0509b22d04611846d0d6e080c106820b12ba2a7400743f9896a013c455830b081203dc3378515089a13746828b410a7a06a6611803507fa0fe400786210352019c09a86c6896b013c455830b081203dc3378515096a2aac5b589b3078214f408989c6936719bc4a783fd09ba34144d98b410876272229ec5150cde2aac29e80369417318425c84bb07ee02dc5a08e1c896b154c31b867117be160430f86b7026a09443fc444d98c2113425a453d96d608bc226853d09ba13645a08a0a915714543378455133a1c6a22ac68107fa26a422a404f8a2a0c2c02788aa8efb312c55786270982187463084bb07ee3872027c04f0efa1a0426f477d8812145473d8af107a7136c3238cb0809f0c2c28a80c500261a0c018840907a61ce426d877d18c211341d4804f187533665ef86b6944b0b140b98a269393188410186b68ae3) (ReplayFast.packedGroup 6 0xcf61b6803685a318844b686b90722118c200404b957a012a104c03506ed012e455879b05a2082438e872b04da0cf40338a9d008a0dcc09c830106ee0c8c01a804b18b50b463cd800b00120b42455c79b001209b419e8a01008e2ddc4fc4897880218823cdc79b146a1d4c4a8486388fa1204211892c8f3709b419e84db14921be60f1898684130cf437d86f909b6082237cc33d0df61e6c1368009167e008c07689f884130cf437c86fb04da2924104898690bf0ee42f3894b107b2e6c63d479b867a26f2218c62916410806143828301ae08043cd4257946219942188596841f083c12b44e989d21df20f9c309161607cc0eb44e992ee13a23b5c5ed0ed51fb639684e5148d1dce3248a708ea317bc600474f8dae1b642fd87348dd70dcc28b87508d4f120c21084808d472c9c3e581ca8cef09ac67c451b8d76146c6a5445980f601dc6b6800e845b1164116867715f91a4e2448115151106f6135826f14d6357c0de453f85da1a8c29bc06d0d2504864db8c4500f619d2074c5370a7e03a409045cf93d61b3a2d5caed01de157c210838914f600a22d1c3a1090a2bb42c245a1958e2a5455d800f074214540d7452788fa12040d281c503f2145c24543cd879a259a28dc46d004e0952040c08115ea23921fcc02309e1020654b82e10e02146c50c86db17b60bb416387f70bc22a4c4a583b9136e2cc423086a70b5204546e88a1b0a420fe4040852711810fb62ac8aba810302042f086eb0c4e0ca42ac866d18820fb2293c8450e9e1c0410186db187a22b228dca9705da1fdc0384429908627345bf408198d617844ea84c1152e0bb42f080810fe2120423e8067001e2cc45338b010756009c20d825515a10fb62ac8d72840739d446040818102057c60d40818bc228dc040851b0aa2178421483ed0405146e1c3851a8a0b39d45d24459845a173a101c55114c210a205ac03504a902062f08551001e29741018081151200dc63483b9045a18dc35b86b50e5e2f7a040c5e10aa229741388c4918a200c4040825508b2279c05a8bb117be3522101c5e10aa2003c2d385ab0cee30cc04089e7016a28cc10140b584e202d46e342038bc2080c54b44598102168c0cc8d6f022e1e521f6ca7d0d420fb2101cb250aa2307452e815f052e003c1018a89006e0ee433b822d19b1080e0408bcd091907160d28a3b006607e2041c2e717de04b403e893f04ea111c1b98a8e80c310dc64f831e80930184279848d00e607146bc84c10902014c04189e3009107160e2884880c31b6c03080530902130434d41c18902120c21083ab00160e1c5d08087037b0454245407190ce235424b88d880c32d245bf88570f5a238c024caf711320a1419688c0808b22ac38e872b00c21b6464089d505ca01140e0820300e213b426d85590d9606f46b28521022a123c1de83ab090601246b441bd891612341de804d075635a2038c20300c23204455871d0db20b943958045038200644ea883d08fa12043bf88b1037a0c4c1c383bf07560094013807119060124290803104ae07342d086ca8627123c245811510c506f60de83130756314c5a54313804a009c038800902dd080e03088ab008a080c2a883a907420c4c2408c3b02c605647124313930e1bc45a3404580c21b641728c81008a080c1d381a506261204216c87b03f10c4e4c381631875080e03088ab08fa261c3788c72808b018436c82e513aa3204455871d107a080c23e848308b235a4276898710d6002400580451c5212341d68cdd09e60374216420380c232044ea86d905ca22ac41e82031142123c1db871d091a1cac1d683130a4204441b983a3073a14144ba8e648a0b1234279848f075a10b2189c4f311420e8c38e8c0b0a2e21ac189842d91ca26ec42b88130a0a1b8c2164505919a23243f688ca885b39d446e88db1516237a189c31312ea10b4126c67306ed080e03086d905ca275464082031816136c62b811503f1080e0308c8113aa1b6417288a1073a0b1c455883d0406122c1ea824d004613bc2408dc303f200c412b8d2f11f50e3e4ee88c0849b22841d182030916337407e821f073a1c74014838f190602040268037049a1bd43398370871f003c03884810de23882126c0fd00e61c746418081009a00dc378843711ca2ea45d1865901061edc42b8bd313ba1412101c0730e3a1cac279811503f2021c2908481006a1bd41bb8adb11ca26ec42b81c58f6e020e58488ac80c322ac395871d0bea17fc36885e901062f44030807d17de24fc0d2844716b61164293852115420dcc0e282c280c309344c3847d090201ac030802908460e7c0078c7f0405093638e872b071e123c245807700f6008c4a88773004625445c9852108860374126438f804e295c6048d9308fa1bc442f8e21186a0e3c00741df84f2077a42fc027181211f43788a57049b3664710800e810717a445586d10bfe1cac38e883d010611f440e8459130e1bd43788e390d920934246848f0b36295c30e424d810611f44c385e90bfe207445586d10dea38e436481611ca6006450b8b5b0e3a20f45358031034209340e540838bd222ac36885ff0bea069444b885f04d6020c4c386f51c71020e455871d0bea17fc36885e9034a020c04288c5091609ac395848100de233c24e8e390051233e211839f00fe28d40078521048a00d457f48c59812))))) (q (q (q (ReplayFast.packedGroup 6 0x163e00b852f976e2a4c2f383b9107a14bc245450f88562e044a240a185c60282138c72104e2163c2878718918f22d42e288b890ab156c2ae8dc2907f166462f47cf890206bc2c947c588de10ec284848a8ecf1c7438b469b96ea1a6a2b8c0130ae11cfe13f8a808d9b004c74240af8d9a02ba37fcb250e7d09d613a8a5e819309cc3e7406784d6233a007c067001d02e605c800e817f02fc007405d80ba003a026c04d001d011e023800e807300e4007400b80160322004c0090191021e00480868c83081c310461384d6233c03e836b173e1232293c4e709020394601427d80d6139c52c41c592e22912032c0650bea062401d84cf0c8218dc2a980831902207435783a1034a09f42d484e7090207140fc850d091509f636586ff0ae1020e2fa8d9a80cb133c03284e7079e18fc4718637099e146403281890c8609bc13e800909ce1204041848b1ac2039421d853884fb14642a98637007609f456f863f0a4e23fc0c4862709e60e942bc8855108a250a2bcc7051c563732032c6370c7e133c13e80648a4f09f4472451984fa239431f827d0c4e18dc01d81890a32238c10188df06a2237446b865b135a236426784e70c86115c58f883e8a3323fc4728bc711ba226444088ad04ba0b244fb44eb973e122a13ec27d06db17cc6cd427d8076133c32085530d962d6c0d283a1009a003c2b8814119ba146431242718b1e0db4275426f89ce20fa0c4ca4504de09c400784cf00de24d209ec86711020b3c45640658e6a1b4c2bc8b5a807700ec3218767099d00ee0c485530a4e190c50c803b1bfe341426785db0d9604f4032827c83132864009892d0c26231c0c487688c27133c2a68013143218dc49681891bf61f1424c8d9e8313190c68285271432190431f8553162a27c409e81590312050c3098e2e93e3190c50c803b1a0a386c267406580ca1202293c4cf0a9a286432184cf1a0a00ec71783cf14ae360429389551c5121866068b7511a11f163e2886080770ffc1d0803a925b27c43218641125a2faa4f8c6431bf227c250cc4cf017a190c68284bd07fe184c4b883231b1206b24f9c9f3006d25a600d896914a9285e0368df094171dfc50549ad898a26b2505c9d31602187228ac4f1082e109430e8e830a2916de12e8545059216dc5f942578b6e05f43c887b5102221540d8810102f6095c3af4a0180a6313a4f5ca8d131127065ff833f12ee2f620e8c5e7136e074403bc0771a7d25a61768c430a7e14d455449379a7e1664649427785ce2fbc49f83bf126e045c13b86c9198524de569896884ef24fc1df8bef022e330c4d5827504ee24da4b4cd5f09122c1a450c1171a2916a60228d26859719d42d4420b859622b20e8ca01143906ce58c8805003206cc0e8820b02dd118e137846290f30b945a64871877a2dba32acd1f130e19545cc43418e560d02432c239033d216638e8418906f21c443c47c5811a2192394c6d30f8a1b5a299c6dd0a65166e42c89648a2b122c24781150b36331c290428d851a176c31f83c7143e291438e872908fa20745ad804b0a291ca62ed855307420694026800f04ea050404386230c3e00c45d5428d8c7e011461d87290db2291414681370ce225c460589ea8e53154c31f8695874215fa327c00d00162c641d982e50916123c08a896885970b2c44c45058312265a231c26b04e2357c34a4385870a0f1e1e3872908c620dc2f085f91776285440e89c10dae06941588a870d962c0c62943c78a0a1ca452a83c68a0b1ca441b85f90bc2118c32788a08627122c2478313022a07e424143c788c6236c41b85e111ba20dc2fd8a7f078e226444088ad02fa0b2428289c111810f1e44c88370b5e17ec2fc88d50f7220543a587b5100e151444088ad02fa337c0a782c9036a0f1c3c349c18e52270454344638bda1ca42314a018bce0ee44a5844b0d2527f623e8d7b181127de0be897892df27ec2c78af3006d19de2a9867680d301a4626483d907a122a0b4c55702d1115632a84548a2329a435e450f8a1e14423b5c5530ed51446288803681ff03fc339814112dd27ae2a9857f0b0210e43fc8ac3088a187a13dc55318fe29145f0827b16c1278e36c86d70bf21cd2104c0330411276e136832293af187c22286229393306414a86a6938f108424147cf86c21f3a4e0c9750e5213b45c149bf806600d41ba410391de23cc475810311d926f6191831d021e0dda4d9c683173d26b627a8aa4907f25f424081af1c310eee1dd8b1687c707ac41f423f873a0f8a0c9c0370326079c33f823e933f156c1de899589161424349c48f0d26122a4becced1a8525b626789678b0215fc0b389f692b701bc2738480837b15445418ac70379253e33f88e6904f00dc0cc88269247359454441bd837a248a4a1ca630dd924de6af85ad1c0e286a491c26f1abe123a211c423084a11f2486c75b121924860c785e511f5246e56b849291f715644e048f18a3a147c1dc80c5006d23a6674871a919f0b7c5ee48cd96f62a7c436432b86560f12462c4831163108407784f09157126c433458b829200044df828301ae162a050c01517de01f4542810b014100ee682803a8f371c1411487088efb17842f4808c8a67116c262899e89d727f401b43418efa194c27583410df511e62f98b5d074e30bc5ed83eb0a660f3a231c5530c7e1bdc2bf842108f1) (q (ReplayFast.packedGroup 6 0x6b21f2c93308fa120c5ad8017001e00a41d983e484cf152413387808c2b120424185ab075500b601686f68be7164c2414535801a158429a4303971612f4181835e885310a43cf43d5910222b446e8bc7179d02761ea809c8bab17cc509447f84e6120c1f5886b08c201840648363006d107623f843087cb10741f2447f88fe21222d2c48108fa01ac4a889728b4701b40d64599812a06920c9c48b091e04540c945978b6e20422c8c593090115d61d081c48a6b187c3118445080102960528df28a63070c18e409b8be60e9c36c809b09051466007829c877f16941df848d0e36044c68a44e9890216442414459943a26dc4a588550a5a120221dc8d7098a238a09cc8050271107e4f8895508e10f9e1398b7315be25544c68b8b019212f42e480371b562b921e6c48b091e143449443718cda187a1afc35f0ce612ec25e8443006d0d7e061898e868321ac03041ad8556059c0d68483053a0e8459242ab853e0aac151421d8d2e1a7c0fb821d0ead016e02d800114e905a61d385f307d60f9c21d816885631b8433084fd15b109d61638c43090206bc49882750b250aae36485a31649083e4c38343041d096e2ab88ce841f13bc4c3865302ce083c15086c9164a08c61d08584841f261c0b384ef0ca611ec2c2882d119d068644d8495113905be38a871706ce2e7a04cc097013206840b7852d09c6139c246848b02522fe4241416f8132025c23e848102de0e1c1d58025192a370c0d289e71866075423e816f070e120404b80990756009464a8dc3034a279c61985d30ce22c043bf88e513ce11f41c3820f05e21b642cc8db71be5083e5b482c5135608d4310416f812e0264240847d0efe0684395848b091e08dc284850d004a008c01b81f90cae0eac629800d02de083c36c82b10d95083e00c86d1041e062c0e586a304621882107c94f0c09068604b81a10916123c286820f032e07e422c420f8342122c2868509006e1b4c36b8099012e0b94302820f09c6139c11b848318a6253a11bcc6f192a38a2107c09708fa120466785411af61f120d0c6d7058e1b4c04c8097181e014c0d082e50b2a181466783bf077a167467b8037187212241628361118227f426084e511c6236c1c586290f8106863698097034211ec604802508360f120d0c6d70da6026404b881d0bd20bc204cc09701321b4c36b8935142a0bac2718605029a065e245848f0a1a064e0fc89290756120a04cc95b012e006404c848b091e1424286852d1ac600dc24081f905c209ac51b81930c0a065c73088550e2616b20c9c18b194208bc0e5816102ae00a41cf8dba81331cac2e980df0132267c59281a1032612020d0c99f164a138c1d584830327363c0074099812e006436880991ac6120c23e8ced032616540d08605029b16640a641a184d638e4301818b030e36fa0c9ce7709c6337467685d30da200643cb8033006220fc0a686050782058400681a103961a2410787cb0c4105361de8d728133025c2e98c09070e009c271841b0902003c04c85090a1a122441f83c10baa17a412d8abb06e2064a04cc95b091a208429c4097812e29541768c8f188624cc03685350a5a138c5c28de0812f025c39580990dad029639584e881331cac15a84e501321504496847c812f025c2e9814d014a17a406fc89311c902962e98a5f0ba6053404b860504ee24dc00d85af11be238c1af82ab0dae0d0403d88ad11b6220444c8629029e0b241e68db71a9a0c9c63f83bd15921ec42d685010a6208dc6c180a50642037c004435f8ba62392155c097029a181449b82771b6e31fc1de848b091e143441380951a9a08dc4a485750905053650988e30ba6025c50986d908a2237c640814d083e0bec155835e883f224c155c99f1c15053616388df11822bdc10188611b960aac0a686290c290aae42488450f5a2d9c61e88e4812f323404b85d304f6297a04bcc8d0036025c39586d1068201cc03e85d311ca16bc2ed88990ac62f1c56a8881115a05f4164825d0556298c3dc84f3102a165c245434194b6123204bc5db191a1b5c04b848d091e35f42848a5714760f040068341083e0264241441f9776176c2e9854119da297c28c8c34868311bc20f802712f5025e36b8097068213cc43b43419132174c64685db177601cc36b8a6106820b1c456825d11ca298e61688570f6e0aac71b88dc94c3174c52fc8c11b66239252cc4c90eb121de245887719ed1c4e11e8712949f156456f4a498ab636ea07ecb9f01fa1aa229bc2e90a6d08fe1d9823e8b2b14345d345918842314a113c595044e164251ac2df093d11a6012846908420f12518c25d029e16dc12b41ab87660e740d54a2f89922ce24ffc9ff0f7128ae5c58de6943f0474051445989c6120203bc48f091601ec03b8922821b0ef41df84588013287c0868008943f1774086800a8fd310841d54665946219943f44a1996260af24fbc2cd04ba04024e1c66513850a062a28807108a1f8c50182810dd927c62ac8dfe92870bbc6bf8968900b09ac40286cb0ab6003a49ac47d12b60f14496c41b0f89165e1d685968ed705143b545878bda26e2238cdbb034905a61d38bd708e228bc2c3802702d123fe4ad85530b41233e2aa800e8b8f142c2e3483d85ca1d3a024c3c71956319c10580488d4b11bc019843d0d491c6661c8a448dc71b8c46045e79412) (ReplayFast.packedGroup 6 0x130e52a81ff098517563a38520813701141e385d502d2026c00b46539a5605a222ac5f7079e103432984548ef701b44c386f50e850fe601383f88ee3154c4b6476b98a613b4240476384d628d23a1c2e91ab91c663788dbd12a1076e70181da8137026c0b443b58ab60ed221fc06d05d2059415540b58d7a10fc05a846c8e2b12345c48128835b01b416f81ac8cef0b7433b433d86d60cf2301c1870c0519d6037825b101e00a2334ca5d0cea19a401b46bf8bde159235ac11514d51a86006816a8b3f2b845df871b058a0b742cf819a8d1315542ab805e8297052c1998a2c8c6b306433945b781b607c22d6c0950905169e6868aa28b0707ac45b457f998a379a2bdc5b70f69153e4c18bf1111111a623e8469075510d62ad855d198907ce2e0891882430024247404182420ee43f8848f0aba0df2017c7bd04ca25345bd835310da1db4080843500ea00bc02087a103e507fe592806d03fd13e62848cee89ef17ac0c789b70772265c53b8a4889bf17ac1dc8076899b118c36544a58e2e1c546668b9e88bf14245f744558aca058c4c344118aae15542f94033806200cc29889bc877f337442041d58bd207542ac867b173e0efa207cb9f1ab510361d38b5a876333b41e743718bee13e21afc25b0b050c1e69c806b12f90c1616e85f70ced0bee0368c8902c234e2157c2751871042e5f78aa10216048a144c133192d09d61ce847c84df18dc1b8422b9876115431f857f087210544c3857a8443187c35a84df0456095210ec98103ee2c920ffc39d090507de2ac83bd0b5a122c6a8848e83032fec1234153801e1202096c84d02ee289c21983b0824f156460341078bee366a07cc02919da2832069c57f0b020ea40ac816304de00a2054c1f7043a091c3d1834b0ec20fc405484f7095503461af83ff12e102ce1c686a1070e2ada015ca330c9a2d4a00fc4e7055d007608388e5003e0bec42286df065a1bbc3d5827f175a000c00e8152803f0bec42286df065a0ab437784c10f7a1eac12f81a3003e034c5998305058e0b645aa8351025a219a00fc84518961b7c19686ef081e007c0ff87bd04be1d0c22f877b0fc602cc1ab80f90056000418340b3908a1b7c19686ef003e1ef40688a41024e1294015404396d2169a015c01f108a312c0ff86df065a1bbc207875d0f421d0c3bd87bd04be1d8c02180b3005603ec13a415396661b7c00f8845065a1bbc625840f03fe148c07c81f0803b007c4228c4b03fe1b7c19686ef081e00743d5840d05ae2ccc31a40f9803e211462581ff0dbe0cb4377840f099a2962047c5dd0925016e6dd8de6803f0cb43d5825f01f20a2200ec7bd0f56211436f832d04be312c377862f081e054c264801d15de0a243a1875d0ee21e84047805a803b054c3de8845065a041c34586df0c5e1bbc625840f09921d743d08221094a1e1412f87e3003e00744724153908a1b7c19681070dde312c207862f0f5609fc208815303460b5c3b48b330a4607c20a9c4110302211462586290dbe0cb4377862f0f7a054a208c845055a312c31386290dbe0cb437784c10f56097c47e87cb1225054e0a980d30d7e088409387eb0f39054e4228c4b0c521b7c19686ef081e18bc3de825f0e861d7422f877b0f0a1e843f181530442010c09384108303211436f832d0dde312c207862f0f7a1eac12f8aef05120b6406c8180899b211436f832d0dde1324625840f0f7a097c266868884eb153c0684107820e237c42286df065a041c37787ab05f609d4599825f1896103c4da81ff0eba1e843a18771050a014c3de862900b6126c38c42218dbe0cb412f83050d7e08842a747199826236a13ac6df065a1bbc2608c4b04fe2eb416c88df10ce18a413a88da8d13117c3f142fb855a2382083c8450dbe0cb437784c105f61c9c28589df0a76041c66884808acf154c70044cd894a0bf409386be85f7004c42286df065a1b9c17d88f708761bba17dc845065a0bec4e288d888bf07fc3c1801e883f359445042d5835e1c62156c0a7108a1b7c19686e711ca1a2437785d3087623620c0c75d0e861e843b8805a81f3014c42286df0f1a1bba053c0a70f56211446f8c4b0c52189c46d855301f20b1c597808c81f309fc4da81450b0217d46d940a7814e03e42c388da81f3029c39787ab12ae220441582d5059230aa053c8d901f2029c3b580f9014e17b419687ab14a22bba053c8db108a0cb417d89c511ae211436f832d0dde13043d5825f08be211462586270dbe0cb437784c1080e08642078b3b05f627143de825f0292159c3ae87430f421dec3b180a7097613cc0c088ad12aa00e4059802b06ae075c068418186a62ed40688043030103e642280f91c7e237a0c0c54f005602ca07cc8450dbe0cb437784c11896189c3d5825f01f2240c00185f50aa616040a2845e81f31df4373870101f2000c2fa8d2681f3211436f832d0e021bbc26682fb138a130462586270f7a23e4487891115d618bc3c9840700061dd43cc80f91a52107c23e40f9865a0bec45a8cbb16160d4c42b80f901a21edc156817f0302075a3bec6e70e021df469343718ab20dc23e5c48100a60a240a285530fb9007e2b3801e8f8313242e747b984d6325c40f8bdc8f6334147398437043e12323cbc39d18de120a3abc16104d60a7c351cb73001d1a5e4a480368d13004c472465788f6))) (q (q (ReplayFast.packedGroup 6 0x81c10681df09de06d400981b906de19bc3208c85072229920dcc33d0fea266a0dacd1b1a3105ee3448d7082c717bc1d3846b07620fac0b1801682170d04240810b090505460b1856481a700dc290848d03f2087c2408483116219ca041c64f12e217fc3698735107a020c63f8151162208241b980371a2609440f4817b0bfe33fc22b81cd0d6e0f641ef8e29090502a6056827f0dce236401d805913ca17e447280d30152311c3278049036a130421d847d0902315c63f8e291c3239bc1e88b411a6102a602c803b015a034c45689e5015106d613f80d3115a097437389e513c60b1c47286db05e2193c024897118fe05441a8820906e630f401b884503d21bbc193817b9c2219cc2ea85dd091905461a0848109061ec4085c42109e2038c4c840d393ca1b9c4f1827f107a0b9c3b486cd1181016601d80591102034c39186d7058e324446d88dd0cde1c5c1a8896f0a2a22b2069c059015a239400188c1003609fc0548c7f115a09cc085856c815302b446e88e50006230436d888100761a2c13f80d311b6095c19980a881a717b413d40a9859228c202cc8d5007602b446c85fb1902125c433403b91ba02b446c86e711be00ec472801311ae10ec36e80d311b6107421885450c5216c440581510292053c424884b10860e5444087ad104a1f3402c88d508b614cc5368399072e197c32e80a880b3235c36e86e711b210ec6948b19188e22b4163886704ba016434882fd16c6100c3ac40d3815a09fc06986af02f6194c5ae417b815a00ec47280d304fe05dc3f5881c81a722b40bd803b11ca02b40bb80d282f70b1c1648b2f110105de1d483a1074e004c03285530d96207c2b840d3915a097400988d70dba1b9c46c843b04fe11f4241855316c60fe4029842512f6035464c83a480771b9c056870111261cd436985f5000623042a9803a815b1b9c2e988e501a602b444986af0e1902b606988dd0b0e1cbc36a8cf511b62ef444088d507ae00440dc872f0dae0b1c0a78545177633d42c385d311ca1b6c13f83c905a2235c46082ad04be20ac3c888110f5206d44e1817b0f761e040bb80ad148106e6234872f0daa33d446a8881177a004436b82c70b0e236c0a785450d16174c472827f0c660b4446082ad06aa0d5c3c888110372270c3af44698e5e1b5467a88810dae0b1c2c388db04fe2a6440689d910560b4446040d38ba6239446e86db115a034c44082c908d21a2c2c388db04ae0ccc5184469915a034c44082c911ba05f412e85d311ca1b6c13f86e711262f1c046897911820d442ba80650aa60f9c0e281af0742139c676858503c615cc30f8add00150f9e0f58b1f16b214d2069c5d311ca1b9c4ab80d311250b461398b7307ce1cbc5dd8adf08d2138c2738ced18a62d040f1848310d60c941918363041a344c16843e789a239dc5f583e71c61034e2fa80650aa6034a386c08d0d4b2b3446045758aea39da11dc1e910b504761c686248147187c65b86b880f3047403c80a2833f1cbc394419d833a067c432823b0a5112a65db83b909161c34478441d91be236c20e88dc86bb13d44e687cd0e121e6c64584a901f60d721c2c9291a690cae195841b0d49029647180a507091c2e2e988e50916123c27980730ffa1c2a1c2c385078e025a052c8e30e56284c2ff881b14aa0f1c2e980a511c9206e1c288e28b07061c2c141798cc605e44bc46cd84e617e451b883d002e1f2c23f8b7307ce255423d8dbb145515b640e8b7308e1021e245848f022a021a1cdc39b0ad9165e5c580c913e515ee2a285971521045e08b8a1a851301b450b82891035145612e857b131102ce2a88b0d144624ec0598c38869319b41a4403b8d9625c41d085db0a2a00ec36648059b8612322feca330bf904ee119813a818b0ee439185d309162e7442f870d018a005a099c13303351df61b28528810f021c49486fe8d03174c0098627100a1a043418037173e1df4245847d103a295c62f83f916f22aec0f648058c4e174c0098805107e2082416c5d30cb2004c40283f9156620b441fc421082e2074241861d16f2157c007482d8ba61964009882196c6314c50547ff80260d9c0f48b050c42105c278445388a613a42af85610b25114e2298a0b0efa2592229c5d300262d8c23e8027082e2acc30e8de90d022e7c3544199882e2d6c27841858aa6176c33d8953030a2f0c5658b4519ba18743ff8625178a339c699819881a3136c61b80bd01a2114a372c6e51752234a40fccdd194e0f023b5c5930ed617ca3f9c94b0772145c491465b96b62d020efc4ef0ca10336276898709b625d406681de8bfb0e9c2088ac4896b13b44c384db03c214d216bc2d7096914de2fe846707d501a632c8a28802b00541748c4300d214da25ac5cd029e12d2141c3510cb5095e0a7825d05920a0c3f987ab0c66095a3e5c27316e6049c7168955076e027c6dd852100620d8c3e5480f8cc2251a402c47d0902069450589d31cbd10b623e842d090106ce2f482e503651fc61ac88508a2b154c2ed81c5035e0e8428a80ed09051fae4fa86af0036042a3eec55115bd1f2e0888c1e883f2b0420f8b2887270e4c4b8479d859e26223ccc07314c613cc442442d885a06923c9c0c1006d1e163978a148f0730e46dd8c268efb21ec0d2476785da168a3a3c6150e85196e32c865b0ece2392320c64119d1) (ReplayFast.packedGroup 6 0x25741c68120812b0024025860d0846184430784570d962aec6db832101de00a44a88b41099e238c04a80ff0726120c1d983bd10d6114c0548cb881ff0e741c38099091612cc1fc409588fa12041ce838710d60264247848b012a26cc6d340ef80462c144314009809600b4294800903c607a407f88d701de1b244b8819b0c4e108c0148b5b073a0e841c3848f0916064c08a806b0902261c56b839511c6282c6558407104e237442488db07ae15146d6419b8c3a25041fa8b5b0051042e23e8b63084a0f62077c04b0a5200240f1802d16e61b2c2ac80ef0b2207e421640ef8096042c18f800903c603bc01484210906002402581e3130e042c5b98e4700c1042e004804b0a522dcc0f180b9008e00a44e3804b0a522dcc023848081ff07a40f186eb1cf6341401b84430b92316418d8b728013012c294800901061b24614897081072dcc5c583248013012c2948083001203765b980470649002600486c912e218941c4847c8013020c0258b0501ba00a407f821512a22d04267831d06421b2400483bf091d03fe2948a3f0c3e30644ba86c90abe011c03040838902020c06ec425082e1882041c04b09022c1401480831b6e32146a089d30905020e025802916ee14a401686c90abe15642a98b3d090213c42e98170809700b402583170632043c5b98c7f1716011c05c80d10902020c085895109da082444b408380960c6463f831716e6011c016810f01a2120405c8b8b010608242e984f107e620a43104083805a012c18c831716e631fc5c580470172043c068808311c61b2c2ac8a45133a034e60288e481072d04310808308022b0c20b84848107082422189a2809731fc041804b005a034c5b9855f062a0dcc068862507120e341fd847d16b6120c245848f046e2674290852d1c75034e4b88db701ba186c19180d3138225d437a841508f9034e4b88db701ba186c19180830096034c5ac8367173e337424540dd9b6e071406e836906ce00dc07f8711100a1ac427440ff81ba03fc0b740dd81fe36dc4b8802d0412034c06e8987033600dc0898bd51c32254461b830d0c41066e11a867312ee1882069c02d041236dc2ac81c512e2020c025817103360dcc069419b92e200b42c985911bce0fe4089816d049905c647180ad1972067c67a859117fa17ca07fc02d06e60342041c26d16e600b463f8abb157a391c6f381130106034407f81e3061a27e207fc9db0c4220a460c40d192ca1f92041c61b13b6258c60c404b805a004c3758377009608d44ed8c1907ee2402025cc7f01a2238c3758013005a0ddc3f28083097a0ffc0e28db70b22156402580ad033e32e2025cc7f01a2004c016804b0859020e0098c7f01a200b42688d050fae36dc07f855915da2e8c258848d09160df452b804b81060bc44f1402d84e600b43758b7312aa165a016c17100960d94139802d05ca0afc32285d316e617746e18a21118a12020b8c10b009500b6025802d02171c744e0402d821600b402583650ba609cc1fc819b01de05b41218795001205c4192419b86ca09cc1c08a2101c600241628171846626040cd410b805a012c1b285d304e60334085416d81de0d3a085cb1f0ac207ac4d7402d80960d94139802d02161df458f8ab503d625940708d850f2a2ae41f3410b809609cc5b9802d06ca174c2c88981148a262c085404b949e012a04fc2ef0365012e04f88e302e22b341ab827300960f1c694816d03560cfc32381e3042e076c12c4171801a05c42ab8dfe82e3027c471804504ee09cc04f88e3019a012c12b8c5d19aa05c212bc56104ad09de139813f0d9509561398b7318fe36ea04fc27304ee293c56686e704aa1cd45dd8b730da638b463f883d142a18141db809f02160d8c2904255949e09cc5b98adf0ac209541e983a308e10f4e20e86e715be15841398b73149e09dc1e985f310390956373827704aa2d8a1e9c9e30bf20b9c695847e84ab1074373844504e62dcc56682770756384c4f18d2908a234ac085836306c2344c01b846107d21adc66e83d304a91116566827316e61b9c13b863b0f962c045b1441d959a09dc37382e113c6107456f441f98321a7220ec27316e6391c274430f861e379a203cb2111b109de5278acd015a09dc44f898b113e1e14694809884ef158c47284070e5e16d443c809904ee163a203ca151132293c056435795be31fc2af8dbb1a2238b2016c71d005906ae4c381f8824b0d5c2404123835625c42c9837d024a379c082812287d72cac311861f137a111429840758c6e154c30f8ac50c3a33046bb402f8ac231f2000ca0704ca00bc000807484b7096c2bb868c844f089c3358a2887bf01b46dc42318aaa08c2131c9c10de21be451f400784c6001a1ecc4170c390f461ac8c62811f15842af861b0886110404789da87930e0469981e9173d033627780cc8733112c56e852084eb10fc0de41f984ea07e20a8c5f702a10e5e2c9800f05f10d7e13a815286af16942c9435584ba1db2181c7af0b6d0b464f7815285771514332850e855b1c9c2e3427b91f2004c48b425784f2345a128c2bb162505660ac85df19690836012852683f311f424083a31c4903464e084db01a225c418141df8d961c6c30f83150c3e1874270814114ae0e840268492839b156420f41b98db22074241829706bd034626d80d10de6101a0dac97f130e)) (q (ReplayFast.packedGroup 6 0xec2de88e30136236c28a82830af5027e0248099008a019447184a90076226204cc06500a200244608769009201442ff85a8810f021c46e80978ab226046ff83bd03ee0ae424740878092237c04c8097010e16242dd83c3013e004c46b8049026e011435788e30d0220b4299409f85ca01f45f788090dad026604b82e5014d025e0328051001223043b48087078616240328098810f021c69488d4810f01940438589012e002447183a511821b7c024813700a2365c00988d7098a2714424881311aa1ac419e809f11b60e2c2a285b110160e545ad84830f2e08dc0948c39075a289204fc05107b5025e024806500a2002446086af0fd6005c0b480990ed1021e022809701030024460805100ca1da2024c0810bc2012439181cc80930024460806500a21da404085e100ca012404f80b30da901264728009078e01244714081878e238c03280a9113101fe00988d680cb0194504808701020024460836d014a22b409e809500fe0f1c06e88e510c2080c0568b7316f2054c7238d05090618f44d080f710ae1edc06288dc81ef17e400488c116fe2774279865901ee122a062c26513122202056c0090406218447288c1115a099409e813711ae13d446e8b7f13d62202052c06506da2824056407f810e019403f8095964a21fc1d9812080ff01945bc835f00a22dcc7238483012a02941fc87d9002601fc0bb40a5801233c44fc4095801223040438065141204f40408ce509b61c7437280c480cb021c0408065078e01141468b790c0a262c0e086d9051e003a032c0a50012230447186df01021b5c50a82c705d6019404a80c591ca080c1ea40a5810201440528735018a029c04a40c581020bac04a40a5810202941708064814b1c8c0408051014a002436c80c50c0a05840ab8139090612043bf84211566377a09cc2930d45031600980090312154c2be8439033211f2052c081001202940628a6f00c903160378013001236bc148834d16e630441038535001d029615580c4810f014400482ed010e14fc36c806d0ece1b5c38e80a500360724062c2a31b5e1852052c06d05da1b64028853f001207fc1f0849f053e33cc2434087810e02943a0877b1885029617680510e9d021e02882ed0102295406280a50e690206040800902e2021a090c6b5091d021e04083c7008a250c2f3821d0ab231d436583130b3a118a040c1930bd2176c09c81930bb617a404081210012230447186df00a2021c472873514aa04f40a681970f3e13042ed80090891065e45680091182212442187b7139a23320a6c8e50012230436f813711ae131427a8428810f04840c985e90036014429f8193010e1b4420c4087832617a42ed814d010d064e4ea8559099905de0288d26824335fc09085e682e3176c2a8822a826f014446c4121878e020604088e281bb279457a8094818b01441e389e3012902b663a898a814f0144022874e814b130c4b44099810622b444c805911c6025e38e896e812b025436b872300a2031204ac09500a20b844568083018902560288009012a227465e80830e4622b436b82e70e4902561e3805911c50146028872f1422255c36b82c70129014600488c1014a1b7c2e988e500a2025c04c86af191a22b41018af7041630f405388988133014404b80091182029436f85d3015a027c5a685e9115a080c57b82c70da602641dc84590cb21c2a04bca0917ea0262028c0dd024201440908767027a025c04a41218132025e04b80a50dce174c47281211002224a090c0dd17b6025c05286e70ba623942978892815b029437385d3015a32e204bc0a508f22be40568898812b025405286e70ba6239400488c10132025c2a980dd12b625f401387c500a225b455688ad0bb60694132842d0f321b4432b40dd8012298204ac0a50fee1cbc0568095115a285444c40958e5e1b5c4dc85af12ae161c67a87f70012230405286df0ba62394152826506a630f404a88450982138c6bc8969032e0eb446e80091182099446d8867110215140be89ff0f39031600488c100e225a43b44083854a01962e980130012020c0328045018a10b41fc80dd03822acc076847b09e2207420b8b791c8e157c0f640dd8bea05dc0dc40c5808a32342294095890211f42cc842c80cb002404a855300ca05dc3658b5b0906161409b85a11b3219c204ac0830c0a31dc36c845303820bc41478e468107174c52687230cde27ec03a8717173e08d41178d8d0cb61492025c37d1af9011e0e880c4805b176c2ac8acb168a04ec66e862480130024025802d18fe02540238083017203fa041cb5b004600942af839d07420e241c381931bd2123c245854d00d634e4275807b08961482023c09518fe0024025808300521a9c02380dd01ff25c430b8db681bb31fc04a808300521a9c02380090cb22dcc2af839f07ea09b423e8393077625ec6f4890118de261c67683ad07660ef401b88d711c601ec36e848d09e626cc47283990e0a32ac42b83d71026236c51488dc808f011c5b9855f07ea374a041c09518fe012c0f1808308fa120406e86c912e20e2461a408380960254077833f03c6009c0168083086e1b244b88c3512ba16ac1c684f1091e122c1e685ad0a5a1b5a041c04b012a03bc19f833903c6009c63f8009005a0c445b98a450106382c05f84f112ca05c2077c1e3063a0c843648971186a) (ReplayFast.packedGroup 6 0x4fa169c93f169e2fba166c55715f50b2e2aa869484cf0e9c23e853d16b6083c1f280270549059e1d48dd50afa059c05a40418bc6010211bc267046e00da164c11101950b162ae855b0b250b0e2ae8db685570bf43ac429585560124313889905860b241b58ca1006200d4135807f0d0632cc365855f1b761e0c1628233163a18841498025082e032c37e82951bcd0b264b782130a1602ea161c8990c4e2e7c135807f12de2dcc4aa8e471b76379c2cf8493021e0cf41b2870f0882032c01188e8857b25540e842b9875e22342eb88ee855731d444c427d8a1613e44c98cd3006d077603f86b103660cf40d5871b0c8e2e7c72c81dd0526157c30f416382c609f42fe416382c60ec432686be838b142c24581c5035e0e341558cec83bf178c13582b905820af40ef85510ab6248437f42b98aba065450c42b7831a0b2a11ccc970472019a078c899031605dc5d682d901e2219a125c23d051d06060c0824a8337157c0cd42b385ba1d5a156c2610b1501065fb804083bf0acc0ef42ab804621ca152c4a109e10a8e250852080171284005429389421002065c4a101950a4625e88d6851f12e446b428d8976235a141cb8b11ad09e626c88d684ef137446b40b7816e235a05ec0bd11ad030e06188d684d3136c46b42678a2e235a12cc50711ad094628188d6849f140446b424d89ae235a121c4d311ad090626888d6847b0ff446b42378a26235a116c3ff11ad08ae1fb88d6844f1b9c02c8b3a843b1b9c02c873c842f0b341aa417986b205e210ac035045902560ff809484171fcc5f2404189be0102102c7c508e5031645380c483ef17c412041df856e09420edc2df0f710756013820483a32b5c6df41cf84f2160a0e6c55f077507262ad8d58838709cc29841c18ab22cd20dcc5591b0d06261718188836b394406241b389da2832066c279019906962ae850481ef231c07b419f809223920ccc551089d02ce18580b2826f073c09b4197963603120c9cd0b018904e65ca8138831301f40c4418b8316061644a88d4822f33f408b81848317226416c8867175a02840bb4189831e34b416186c918720ef46ac89a50925047625f88d681e301f45f7893f15ae062c0788185046a08f4364811d1871061603e82e3058101761be805c801300241cb4177801236d2063c009018d05c60048e3c82d3002412741538012102202bc00900ad05360048a9a827f002417b413d80121cc209cc009111d04de0048908826b0024470412d80121cda090c00905e9042e00482f281ef002445d40dd80121cca062c009124d02ee00487388167002445240ad80121822054c0090c01029e004860a814b0024303409f801224ba04dc00f02a61fa4241401396f2004c16e826b16e636ec7238de7057e0a740878cd681271b3c2d9870280930024049804911c1024e31c8a730e3e06d452340498126004c34580590092029446d88e30876026c13f809f11ba16cc053866f1a660f245cf832700a22eb42e740a7801216cc2a2801311ae1c044568b5504ba173c55186cf066a0ccc3188833107220c43aa87590fc620543d9881905fa05fc3e48a2708662cdc335409b814a0ab404988db009219bc053809b11b9029e44c80a706ca019c30c40a780260164471843b0b66226413680a71546026471a8047808e310a053c8990c4e00bc24a849911aa219c1af87ff01f9029615688d880931a2c04982ad0092237404fc2ad11b2026e24a812711a9012600988d90876230447188db00b2235c2d98049115a027c23b847501361b3c2e78aa310720c9c1d28331065e30c4318874b102a28d45b9875512be219c72387d30e761e9414e82a105ba0514440812d00222f8a04fc5b30a8a230400988d70e02026c36785cf154620cc41c883106620cbc31887e10fc62054133875504d20bfc40c873b095a0e0c1f782268137162446c8be7058e22b446c861900fa24fc5f780a107662e7c05d87828093004c02c88db0b660a9446c843b11c6125424c88d510ce026c2e78327074a2de40ff8c43002a01241fc816a813700241528db5002a387a04cc00905a62382049c2ad0aa619bc31b861d0026129438f809b012600d4561810a812719bc31b80930aa6187404c8013173e1c6c04f8ac30cf1027e337871b0c6e024c2a9861d0132110449f836e8133264c01781e9006e2e7c04c409b8cde154c049809b0e362614337809b0e362fa431b8553012604d42c08c1b0bde077a04dc6370cde154c30e80130a3a2b0c3a8807081330fec220837d0925024e31b8566810f09cc6e7834081070e5463840819366122a02ec05d1bcd019670c8de680b3016446b86dd11c5016600988e30db62392028c1e906c2024a024c00907be2a6a023c93308420f7c6448bd1183233ca022c00911ca237446f88ad11c2238c44986db13a20b4c498843f1c3d00ee56f82730076379c05f803706c20afc1628d6b046614c400489c905f100ee139813f03860b12016c0090e620caa004c04900a200ec46e80090bd207542d440098076237402488df00ca226404388ad0012230444082c90102004c02288e3108e236c56a8559030a19ec28f802d12450116040803b10b2237201dc03b00ca226404388ad00a2002446085890106016447180450ed100ee04c803b008e2eda01dc087115a027c440806511320b2402488df11ba)))) (q (q (q (ReplayFast.packedGroup 6 0x984003404d92aa07744d98ba712c9009609a88db004a01ec04a818b00d601a446c88dd0b661b3c41c881517ce255402681dd07660202034c02500f602540c580ab00d6236446e85b30d9e20e440a8d9917ce013603f81b30d62013414981ab0c8e0c3472c8792809b1ac403f81b30526158436581410ae218941d68068804b01ac342807b015601ac6cc85590d960094338804d136e120c4298480804b26042ac867b00fe05045cb8c850c4a00942208292815701ac05581b30d6225d44ce8c7f0356008c32380ee815701ac4e08c7f019202ac38c80cd01d628ec1c3851d068903ae64e848b13662502066c9c10e3231fc23e85f316b6261c37a81cd133a03ba064cd1d149e260433d8971132621c40e480a7031a0e142078687031a0724161876b1b6d01ae472813500d6032403d80950316033407588db118223643b480fd10ae1d2436784990b6603da07ec8d90dc22dfc0508618802f26dc4a583b917ee355c0428a790fb60a8c6dd801716e103ae27a88d8819b01ac37180eb019201ec04a818b00d6033442b87490d9e236c46088d9093216cc3b480f790ce137c46e40cd846e13cc134847d073a12043848b7f06a238b415780cd12aa12246b5800881d709a4240806b00f60a346ca8ca310d503364c08c39019708b4185406b91ca04d4064807b012a062c07b80cb10ae1d2436784990b5e01ac049c559041501ae03d809503161b3c2d780c902aa01ac049886e80d701ac0668122819703ac07b84f5019206cc4ba86e1012a01ec4f0870506a21964131806b019503de04a88d881d70254075406b941a12044ba806b039503ae13489c1025a18e437e80a912e9032604a8314815702540384035806a0a8a054c22b0522027617c80c31a25025604e82710fda027427282b50b2a11f404a893f08be01f41c380371872164c0c88dcf046a02a45e583071afa05740a140a9813a0254272847d127e0e1c61c859508be00dc15a85930322373c5f7811701ee28ec05382c51a290256272809d05aa0ad404e8595199e01ec04a84e508fa02a405584a7055e0e7401b810509e604d447280f10dc203ac0948dbb004603f404f80c8820b34ec24540fd877206942ae8b8d14f103ae4db848d013e13cc064c6cf139e15e2055c07b013a0ad42ca8ccf01520254272847d065614e42798ad7026a05a403d88e50dc203c43678ad9106219644e68d8d0af208cc4c081c9187102a615a886b09ca11f4054832b0a72032456b40a989ca0ad407580a8813b027439085c6813b139404e80ab01fa1cb42358541023e194437b40fd8156027407bc4e5090211f41ce859300d606cc01480eb12a215840f086230c3e275c149824f12960a3456e8d9481d7270450687191a4102ae3f6809d09ca01ec240847d00d630dc4a880ab16060d1c10380e7035e154c31189d7052611bc127853910d20a32073c77f18a6188a059c7d5051d02ae2728c7f02490276272809d01661cb423583c50a82039c05540b3826a027403d84e5056a0f3c05482030166215c07588e481671edc3a48da3016603dc04f81fb106903ae1c789bb09e6252c5e340cb890202a643580a901d60cfc64a81aa815330dc1f18023035502763f6813509ca027415a847d01522ebc2a9863f035e0ea40758029040e188c4eb8292815311f4029801900f604840bb81691b4620cc3d580cb064e03ac6378c95075633fc5818e0b0152074c44c873f0516097470a8cea819711f437e8b01070e0c4a04ec07b012b139415a824f10d60a3203dc07b093a13b418c407b80f6339404a806d013a01fc190898709da1bc4241839d0d6203f41498e58813b025403d81ff00da0a843b18ce506421394134898709de13b4096815b090608bc1ce837d1bce0b240658491020a027204ac321012a339437884b509de09a401d807a812b0c84107898700f60c5c04a8170862f0c8467286f1096a01ec007855f0583025436541cb8df6072c37e407b8642261c276820f0c8e01ec160833280f70c844c38ce5041e13b427784e5025a0ccc0368317003624cc1d5832f00f61fba117c26d167a078c0ea80330412002c149822e86670c842728070865f157c6898b87190a0fec71341718542056c150816102e10cae20d8204864b01b436343218ea630da01dc26b16e6391c7168dbb076e00ec6f382c909190c6e168802886332de416842c192661dfc1d583871cb213aa122cb731c8e0a820c3c26b02ae061a117cd131a0d072e328812c830f061c12282c10396044c1178374862f0d0c3a14315830a04d2188c6e109ea2b62186c51f173e1ac472c89b3196606aa185c39d07690bfe36485610abe1462088c291051e044457142f9817a0bdc5af828285ef08b42af861c85eb157456741ed803a32fa0dcc2ed045607b4148828f022206e2179c663101d0bb62ac867d05d90bc630e8d41045600a2177cad70d5101de03b810d091906e601b81e70371091e3318246816f02dc14642ed847a1872175c55114b90b9e01480bd05190b9611e8251051d0b8e115828e85c309041e742d980e206bc16942cf97de058c2408595035e122c6678d23078109662ec8999183909362a885d90cd106de121824d0051004600882cf036d057e06182590519002661c80091ccd017649983a1164a24cc6218421054a37dc071815f00b90a7614e82a102ca) (ReplayFast.packedGroup 6 0x140498184800b236c0018059002e15642918041034600d4002868b11321714314821d127220cc41c8831100e211441289cd0c5e1bb409183350b6e362c201840b102e1a7c2b786590cc619840c0814510821e8c116823d0ec21d14079803903ca0e92020c059006a005c002868b1132015c04686cf106620c442289cd0c5e010c03489031192089c3bb80ef00b2240c3678831139a20cc42280cb12e22b9c3cd8709182e0d44141831f064e173c37684cb0c4e2514079804080d301640218899000a00d402b86cf1066211431788070d16023400b8629043a01ac37685b7066a1d643e88069092a04b2034c6cf1066201c422806b0786032c5878e0b195d010e01a8017000a226446d852300ae18a40994035800600d4485804301262fb2021c003006a242c5f68003000a1a2c6e480170196382a01ac017006a0f0c05940358006005c07e88f2802f001444c8043002e00d40348903092a024c4754069843a013626288d8806b016402b86cf056202c44198845145e18bc0268629086200d43aa8077110d013602c86cf10761fec41889cd106602c4481895f098a13d41888d3d05e61a3c07a4035886201a200bc003008600143458915032e242c49c8311106219644e6801714a62fb200bc00300b2156448584f50d16372460b8bed129626dc00b8115006a209a021c8db00b2010c0d180050d1601340b48129016222643678833108a18bc517801d10621ecc4e68839104a18a4376895f064e1e940c086990cb20bcc07989f709fe1c241a888c1115a14a427c81c303d20742021c129000a1a2c02681691132029c0578059000a1a2c02680a702d204a405888990d9e20cc422862f145e20c43d989cd056222242ac875509f21a4c02188b519d605e408087608163016431684c7154502be02c86cf106621143178a2f10621ecc4e68839104a0ac42918629043a01a4263895f0eaa1e942ac807703021a6427c869305e6010c4fb887c80ef01641a586cf1066201c41889cd10721d2c3f0814f0e9a086c42786c10d861d1408f8760808715642ca8d4d008501a62e28076809b01342f58068809b0f0c29180051132015c02688db00ef01643678833108a18bc5178839104a201c1588629043a131c3ae895f0eb21e9c3f387d108ba2c3c40b869f029e091a026c00300b2245400280570d9e20cc403889911220de441889cd0fc21ef43d5868b011a01340628c1507961b0436185490a8e0e5416b805301ae121c2608ced03de0cdc05787c3080a1dd4058404d800618ac100825d009a22f2002c0c7000a237a020c2ed0d2d0016020800500ed028e06086b280ef00f409385e500e201dc0e082368083236c46f8003000a22640a080dd024a010431385590cda187c30e82210bc6330441180a2824b000c00281410ed222640c9889106f223443678833100e1eac0ae80c5182a1b0c1ca8287024a050a0aec00302821da4468862702871564336894905e209dc061414181fa02ce1278241016502460488d24826701643678aa31066201c42282190dda0c0c44041278bca301c4a583b9136e10d415b82368083049c2e6854f110e01042b4412780b21b3c5518833100e211410c86ed024e01ac19a813903e21d640a784950fa22c3a096cd4f161d04960298b4104ee1212035c05910ea1ebc4434005800a01ac488803d1206049c07740c7833e2492035c005018e1b3c2e5806b11aa137c09389ca80d7031c367806b007a0012063c00302520014419884511be179401e80dd080e189c2ac866d0d66049c060ccc10c3900f62f2899f0cda0ca40e082f518662b5c060400591b6239444c81250252031c2c4888100b22a8c26486cf1066201c263884504321d643e8875d0f4e1e2c3aa895f10621ecc4e688390e961f843d5814f0e9a001410d86c10e8a27dc51c8947007a13f41548ad8815f016406b875d0eaa1e843e3873b066e00f405783090e0e088c0eb4125913204a4063858900b218cc31886cf1066211451787590fa21d743d3878b10621ecc4e688390e961eac4038881000a085c09241298006238a092c0590c661b3c4198845145e18c43ae87a704921d643e8878b12be20c43d989cd10721d2c3d58807029e00140d88a2d13ee05d4374894705fa13f421740c7818e049c2a74005829e086c12481b103060014156854917220e6a091c0db0ad6152c0fe81f0823f0b5c1f8803d09fe12ba075c0590575036602c86670449027602c80cf145e0cd45a0824f0b9e0274075408b80b20cd42e780d9011502f605e8b4101390476127846b0a7207d41464105849e123207ec24f12950166001805881ef08e40998c9681df125447540c3846e030a075c4c105190336116811c8187092c14680c3006d0326147828d14ae3832049c5eb012502ae45c88a3123209745d9406b80d605a204ac4f912961c52040c65918da05cc2cd407b849e122a026c04d00f619fc56b407b809a3554507404d8ab20ee4473804c80d716bc04f8069877215644ca404d95ae252a012c65905ed000e09a8025012a01ec0c58003113201ac1d38af900d2237446f893d10060514040804d1159020641987ab140228e2035c095030901a63b98abf0c92261c10886be800701ec04a80251132239403588c1000601a422a88d480d702540128655025a1924034896111a901a604a8894800f)) (q (ReplayFast.packedGroup 6 0x192c3bc80ea8023012407e8011003e00fa015c36312d5007e2ec82eb15f2267c00f80310a1a1654177848d0032048466281590145007e2ec82eb0aa200dc5a180a2802304d4472889911ba00fc00f8595012201d4345802b00f604a408586cf106227340d3807b0d9e20c43d989cd10721d2c00d80f311aa22b4440814b02fa0f443af8c79002201cc50f8866805700fc04880fd0056012a00fc01f007e03f431b8d1300a600bc69c897d03363862029c5531a263502025cb7d10cd00ae2f8802b022a138c27383a10095007e09a803f01fa007c48f80411152234c00e88330d9e16fc0b188f4803f04a444c88c1003e00fc040859511ba0074419805d0d9d007e09a81291132024402984c1007e03f41d280c50b5e02dc08c8145003d02de46585bf118501762df805c80a722640488053123e010446988f5003a16fc08d4053825202441d28075007e03f42408053016e2bdc101828501761ea44e687bb1376128c52088c0816f11f41d481af09020b3c2848a3b052618dc689862103ce38a2048c03f0103058c07e4075807e01d407e85510bb202041278091020a090410f828c812316541264081932a04340824075807e01d407e407b8b8216fc44140758482058c03d8481049e02dc03a828f01020c1c52b84650122124205bc24100f6093c064402b80561f3c2f882cc810328cc07286ac80eb090412787cf019100fe09a88d900ea03f457c875b01fa01d457c803f01fa01d457c812b016e016c2ec855114ba085423680810a3619644d6862704b21af2040c4c509ea016c2ec8551019a2be404040cd874a1a6c5538659144502de066807501fa04ac2a881f704ee176452e8b43046e02dc01b40cd81fa01d4051c26f0ff2306a03ac075026902062f8863718020b2c1d480a280eb239446c81010ed2230407e80750d9e040c2d78499074e0454433407580b620c44e680750cb2020403b84f309ea0d4405e80cd01fd047e13b802882071b3c24a81390b8223b2080c05b01fa048c0d080fd00b6048c080803f0085040607e805b0246040408188c1023e048c1d483a1014725c42f885530c6e028c0fb82cd1a2602e470c857e820303f408086a4824717c41d383cf081a28cc0a88565005214dc0e383dc807f125401f411f8be23002025c5f1146607dc166804a822b10445254103803a20cc3678137092a23d4476805d80ba22ba080c25f065a040403882d900fa0b4c2608ba100a602ea080cc4f079e014c26080ba80f70904127807b17de0a3c08e8a56818327ec0b7899d1366030207ec0050269017600e87b503da163464d405980b21fc2001c00300b903ee00182a481eb000c0da404580060112016c0030059000602c800081df000c66440df80b2169a06ec0591545036e02c89f681b3000c50540d780b215e206ac003106d032e0018892818f000c08140c580b2173a060c00302a502ee02c80d48167000c26a40af80b21e7a031c00300c502ae0018c2c8153016456c409d800628f2049c0590eed023602c8100810f0164317408180b21c1203bc0590e0d01ae001813c80c30164384405b8006037202bc0031179015600180ba80a3000c48e40438006242a020c003125500fe00188f28073000c1a640218006245200bc00311a1001e120828e800b236c0018005002e001c03f8021123a2414262821d00922462010c00311c616cc00280170042001c44c80390086241a01cc059113201fc2d986cf106621145178545100e00e400e88310f6620e440a84c500d610c472286ef0eb21d7419387a1007e010445c86c505fa05240bf87c9054e04c411481d8807f09cc04083c880430124003c003000a037c00288dd002e239444c800311c6001c2d986cf1066211411388d8800f236402c80030b661b3c41988450a8a201c01c842b00421f7c3ae87a10eb21dbc41887b3139a20e440a80eb13ee1d5400e80d90cca1f843d584fb15b21c2446088ad0cb20d4407d81d9182e09cc003803f00aa220405e8051063e10dc0b680c2800f0164001801d118222b413987e300ae001c05e837b00c2016a035c0590c62132c551405580b211d426283f1095500fe36282d700aa00fa034c2790c7602a202bc059098a0d7202ac14f028e1e1c02a837f0e75005e0028523113223742d980170252010c46f404180b202ac3148280802f01240018523000a04a400b809f197201040218c051249010e02c85450d9e20cc4228219100e18a410e828114061bb42a5814901b60aac2db4041980a247a00bc129002e010447280590b661b3c41889cd1066010c1208899003a23040af80bd051a0a442798251045a1c2401b89710475010e02c85b30d9e20c44e68839102a15143328833100e211401c87b3006a22644608a2f0a1e03cc27f89f71a26305c456805103a1010600288dc8073016431986ed03fa15aa01ac0590b661b3c41889cd10722054419803506621f0201ac059108a1e3c2d985450cca10ac2878bc110b9005e472812911320014602800502aa20cc68688310f66273441c88150e9623744408059000610ac06c868b108a086400e8807029e2a643c38627072a230404e80eb12be03cc4fb87a51a2622b4124802f036207440b98361010e120a002c8db000a226403f8017127220cc4228129003a10c446c867b04fa230200bc0050092237a002c8e50082) (ReplayFast.packedGroup 6 0x5404c8011008a2d446a384f7000d011606588e4802b0014036843f008a017c00a8c4309be34e42718746808b017c10180110089017e002826b004900862dc8d44802f031c47a401180420014135801100020b1c00b82db00b32f7411c89bf15fe01f44f6805e802f001400b8b511a8e001e00389bf0e250046008802184060084472404785f601b45928c431a72120c2d587428043000400a8e35013204a400282fb00da310c4998b251a720e1c24582530e8613cc286852d0a5600845964015800a000404c8e35002a0c52008c011007b000400e82da804b011c0024007800a0b740c78d470312072400c81871b7500060948005007a009403a800700e2001402c800100fe001c012808100ce133c321806f00f50166002800700020094313819900cd00b602d85110169000603a8001007a001c012808105721b3c419884501ba130402c802d080d020613a80048003001403a803d004a001c313819905721b3c41887b3139a20cc02c81bd0112168c16f820311ca22b41c789bb09fe0004460407b9a72101a038c8490e921b3c13a82b880b300140128071099e01bc02c4071800a001c012807100f60e8422640678cf6019a03dc005155a19d408f8484807b009401e800680b309dc240403d8bb2014c1378c3f0691009601280070cf600f403a81690d9e20cc42280af0982156406c847c804b01d401e802502d21b3c419884500b202bc260802d800a310c240802d08f900f600280070cda009403a803d0a9e01ec4ad8b4100cd01ee3678833108a001c03a803d0cda101c3138066807b0014024866d0ab2179401e8a5d11f60bd4438805b0d762c9400781bf03760a7a033c0050ab231d430f8d7302760722012c075000e01ec0b486cf10662114057802501de130400285590d9635cc1168110804b01ec03a80070ab200940338004804b01ec03a81690d9e20c44e6800705da0204002807f0ab223946b98025071d0206002855916a2351c6668c8680cf029c266405f800a019c64b81951436017c6f7407b800e00143368559012e35cc0e48871045a179409d89a680eb001400385590582025c00340718ab2009c13c81b880a700142a88c50809f001467683250051005e002818f05ba077a003c129000e005c47f8004802f014c04f86cf009e23744198807002e236a027c05311bd001e02780f511b2013c038807500a6001c03f809f13d2016203ac07b00ea20ca03dc6cf0b5e366a03ac005000e01fc4228b210c4e0dc4133404f8252001c0278005000601fa02ec00500da313a027c00700a6013c0aa8833108a016403f404f800a014c003807f00ae013c3678833108a10fc02cc04d015d015e00a800480a7012400340519aea001201fc6130009001e01f88dd000a01441018007118222b41328dfd14862202028c0070c6e154c5628005000e23540d688aa807f00fc1018044807f001c2a9803e809707cc446404380f623b42eb888a808306b4002403f95c2001201ac1ff05f500be1af80048043189c68986b8800f001c094401f800a05840ab8ced0635005e10e8629098204ba003c8c1000e239446e803511b5001e00280170482310c003809f023a06a2003c005048211f41ca8c43049e1b3c4198807003e247c13d8d090c52001c492811d0efd007e002824108fa310c12780070efe04746024017805e007c0288017008200840218057013a16cc3678833106227343d980770ef21264000401f9182001401788dd11b6239421388ad0b66310c13284c1003e0cc4062401f8d9e20cc422878f10621ecc4e68839102a007c075808d116500be0088427003b001407b8a168023001416e826b16e61b2c4aa8e4705fe36ec1598de701c200e2006c27f000b04d444c812901e20014006801111be00742e88af911a9007607880110d9e20cc00e88c111be0014029802f115a00fc02588e4805f03c43678833003a00bc460405381e2001400680110d9e20cc00e88c111be211441887b3139a01fc3ee88e5115a016406d805300ba2362017ca4f001b04d409488dd0022237c0178177127a20cc0068899003a2304002804b838a004401bc055018100be006802f0a16277c0428213057900be006801100aa25ba006c13511ca00340bb812911320014017801100d6237446f88ad178e16e4054803f09e609041708413000d003647280f1000a00bc008806b0b2a012c006808b009e08344be8027040a00da025c02f0b2a03c4002801100d6041c027820d0d9e25f44188027139a0814040803781d213cc048402f826a04a403a801111ca062c017889911be00dc4198831108a273404380ab11b2089c27d804b18ca22b203ac18b000a041c0c2402f8316001403a802f00e2022e1e78c4f01da31bc64a8008805f062c03a802f000901d6045818b11ca00360028bef09e6024c5f7893f088e01f41698d7d1476003403a4093800a00441d3841119c616bc048cbc70151022e0c5801111ca028402786cf10622734040c01117de24fc279844701ae09cc08b4075802202b45f0405d8482017464c87ce80e7093c0db82e305cd00fe12e86cf011620cc4188845139a1ecc043805901b600fa02ec24f0022090404a848080a7021c113804b8126251c45f895e807f0ac40588944806f20bc49e888a8063057c1728036805f041c0384011826a03c4008401f908a))) (q (q (ReplayFast.packedGroup 5 0xe7430f862100f60a4a001c003001701d400040038076002c000807300660174001801d0902120c71a85c3015a09dc260807d01ba189c02f403b8016015400080c101a5002e024800a800b00ec0024087848a0012042c2ff0009020614e8004801b003414a407f8136001203ec25b000901ee047800480f30b4400240779c8e001203ac3ed000901ce21f800480e30bec002406f8ec60012036c6770009019e3b88004801f003c002406392b6001202fc967000901664ed800480af107c00240538fb20012028c1d50009013e37f8004808f1e24002404596ee0012020cdd5000900fe0a68004807b30640024039940a001201ac06f000900ce036800480630a6c002402d84da0012015c3390009009619d800480370a640024019852e0012008c2dd0009002e000800b00460044486800500220004136800b0032006c0218025000a002c000826d0032004400d80430aa216bc02986370059009600285510bb231440368d3880370004005801b004700140368933060e0ea44ac401b8036002c001c0030009006e002800104da002c00c80411c6a1b3c41889cd0036008c03b86590aa63504039402380020d44002826d017a10dc039401b8016004402d8005000209b400c806d1266310c0b382771465006600282e902ca05ec028401180ba002e002800b00220064000806d188600141368ced06721f644d081e30d5626f41f5809b072212da00ac0050482310a008c00b0032005400d8023000a0b7c03c8c9700fa08e40084023800a0b7c000826d03b62f7403e823900562b5c2488a57135626a2008cb691235002e0028023002200640368005000209b42408ced09ce138c19c81e3063a26f40198323041212dc0058292804700640008005142e1d8c108833b009d00460028019000202f40088243036e30640f189da8023001413680bd002100660128015003200140368001090224cc21080fb1baa0eac01186a0804b0014000801900da009423e877f017a0a42012c00504ee09e401480bd03a9006600a801900020014036848112660e8c60c80fb1baa008c07183e302d50066000800500da310c241827704f20e740148dd502b60a0c0ea4015800a00041368024802700141368789017a06dc008c291006208ac31a4007800a055c0e74001800a0004003809900220b6a003c0010026001c01f8e348027001421f80050026000471a826b058e0a22009c0050026011c18a401380ae00d400240118026001e00082c7000e0b6c71a8011000a09ac02c40118002001c01e8e34800f0014000801501320b1c00381650f7e0c144d88063046201bc00c800f0c0600e2003c0050002) (ReplayFast.packedGroup 4 0x2cc00b806301f20014013802b03c604fc4de831d010a015c6664019801201ac00180d5000212640598241049e120429d815f199d00260008011005a007c0048063168200140ce80210982120423e80190ac2095c0f58765003626f2002c001000600b44aa800516e601fa004c001003e0044004804d00430044001813f05b6000401680df018a189c1938085165626f4180803e8013016c000801f000600b44aa825516e600246f380b9017e2d040028d13014a1acc246843d0545007e0168069017a00f433980590186078c08f401980f200bc01481e301cd00460088001005a1b2c00180070abe026403b878d01b9005606e86cf098220cc041847c8023354c0088001000600b400686cb0abe01dc0098d3913be087c0284013809200da008c8df0022000c00080070131004600988dd0002011c00080070d9e20c44e68839102a20cc001802d11ca219c46d88ad034e18cc008850f019e132406283270932236469c801f006200040168019010d004627f835b00c1001e0168011000e2b7c12a855f010a0afc03b830e8027237c0008003005a004c0238069017a00f4014831f006a09dc084400382520004001802300290076010804a802b000c000802d006601c400a8481090634e4271802b00a60104037830100a20114073810f01a2)) (q (ReplayFast.packedGroup 2 0x11c0038c7f000a16bc000802d03f2002401e802901c62d6c3398039073a0ddc089806480130e8c2338483047e003a002c001005a2914094800b0022001400182db0012236c000802d0d96150c00a40098002000c01686cb002600342af856113be04fc02740058012004400c800301aa000401684990936) (ReplayFast.packedGroup 1 0x1350016001c00285af00060004016855300ce009401a808100da00745dc8042800f001404f8049000a06a4686809f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2440986 : (runProg 6 (evenMask 217) (s2440986,get4 s2440986 0) p2440986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h58 h59 h64 h96 h106 h107 h117 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2440986 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3773,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1077 6),(R Z1900 u69 69),Z2694⟩,⟨⟨(R u107 Z513 107),(R (R Z4035 u32 32) u96 96),(R u107 Z513 107),(R u107 Z513 107)⟩,Z1274,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R u117 Z2846 117)⟩,⟨⟨(R u7 Z704 7),Z4139,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1440,(R u107 Z2409 107),Z3211⟩,⟨Z916,(R u1 Z1650 1),(R Z2589 u122 122),Z3479⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3827,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1124 7),(R u70 Z1949 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R Z577 u108 108),Z4057,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1320 u122 122),Z2276,Z2887⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4162,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R Z1478 u125 125),Z2432,Z3293⟩,⟨(R Z950 u67 67),(R u106 Z1727 106),Z2636,Z3524⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3868,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,(R u71 Z1997 71),(R u117 Z2785 117)⟩,⟨⟨Z619,(R (R Z4077 u32 32) u96 96),Z619,Z619⟩,(R Z1372 u123 123),Z2329,(R u57 Z2926 57)⟩,⟨(R u65 Z835 65),Z1517,(R Z2487 u108 108),Z3320⟩,⟨Z985,(R Z1795 u67 67),Z2656,Z3596⟩⟩,⟨⟨⟨(R u106 Z451 106),Z4016,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u57 Z1225 57),Z2043,Z2814⟩,⟨⟨(R u70 Z667 70),(R (R Z4099 u32 32) u96 96),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1405,Z2365,(R u57 Z3117 57)⟩,⟨Z882,Z1571,(R u121 (R u117 Z2532 117) 121),Z3382⟩,⟨(R u117 Z1037 117),Z1841,Z2678,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1093 70),(R u6 Z1920 6),Z2698⟩,⟨⟨Z527,Z4041,Z527,Z527⟩,(R Z1294 u58 58),(R u107 Z2214 107),Z2857⟩,⟨⟨(R u71 Z720 71),Z4144,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1454,(R u107 Z2413 107),(R (R Z3234 u59 59) u64 64)⟩,⟨Z928,(R u65 Z1673 65),Z2594,Z3501⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3833,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1130 7),(R u7 Z1965 7),Z2764⟩,⟨⟨Z584,Z4062,Z584,Z584⟩,(R Z1345 u59 59),Z2299,Z2896⟩,⟨⟨(R u1 Z802 1),Z4166,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,(R Z2459 u64 64),Z3301⟩,⟨Z964,(R u106 Z1736 106),Z2643,Z3563⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3876,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1187 u8 8) u32 32),(R u71 Z2003 71),Z2790⟩,⟨⟨(R Z628 u69 69),Z4083,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1377,Z2339,(R u121 Z2943 121)⟩,⟨Z854,(R Z1529 u96 96),(R u57 Z2497 57),Z3333⟩,⟨Z993,(R u44 Z1804 44),Z2660,Z3610⟩⟩,⟨⟨⟨Z459,Z4020,Z459,Z459⟩,(R u57 Z1235 57),Z2051,(R Z2829 u53 53)⟩,⟨⟨(R u70 Z674 70),Z4105,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,Z2369,Z3178⟩,⟨(R Z892 u66 66),Z1576,(R Z2562 u58 58),Z3388⟩,⟨(R u117 Z1045 117),(R Z1850 u108 108),Z2682,Z3696⟩⟩⟩,⟨⟨⟨⟨Z161,Z3786,Z161,Z161⟩,(R u70 Z1100 70),Z1926,(R u117 Z2730 117)⟩,⟨⟨Z554,Z4046,Z554,Z554⟩,Z1301,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2863⟩,⟨⟨(R u71 Z727 71),Z4149,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,Z2418,Z3247⟩,⟨Z935,(R u65 Z1685 65),(R Z2615 u59 59),Z3509⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3858,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),(R u7 Z1976 7),Z2770⟩,⟨⟨(R Z601 u5 5),Z4068,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1351,Z2304,Z2903⟩,⟨Z814,Z1491,Z2471,(R Z3312 u96 96)⟩,⟨Z973,(R (R Z1768 u3 3) u43 43),Z2648,Z3570⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3880,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1196,Z2013,Z2794⟩,⟨⟨(R u6 Z638 6),Z4088,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1384,(R u106 Z2356 106),Z3096⟩,⟨Z863,Z1534,(R u121 Z2516 121),Z3353⟩,⟨Z1002,Z1826,Z2664,Z3635⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4026,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1252 121),(R Z2061 u72 72),(R u117 Z2835 117)⟩,⟨⟨Z682,Z4110,Z682,Z682⟩,(R Z1422 u96 96),Z2379,Z3198⟩,⟨(R Z897 u66 66),(R Z1582 u96 96),Z2568,Z3417⟩,⟨(R u6 Z1063 6),(R (R Z1875 u5 5) u53 53),Z2686,Z3730⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3818,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1116 7),(R u70 Z1941 70),(R u117 Z2742 117)⟩,⟨⟨Z565,(R (R Z4050 u32 32) u96 96),Z565,Z565⟩,Z1312,(R u44 Z2242 44),(R Z2881 u64 64)⟩,⟨⟨Z739,Z4154,Z739,Z739⟩,Z1468,Z2422,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z945 u67 67),Z1705,Z2623,Z3517⟩⟩,⟨⟨⟨Z368,Z3862,Z368,Z368⟩,(R u71 Z1153 71),(R u71 Z1988 71),(R u117 Z2781 117)⟩,⟨⟨Z612,Z4073,Z612,Z612⟩,Z1362,(R (R Z2323 u105 105) u125 125),Z2909⟩,⟨(R u65 Z828 65),Z1512,(R Z2483 u108 108),(R Z3316 u96 96)⟩,⟨Z977,(R u107 Z1780 107),Z2652,Z3577⟩⟩,⟨⟨⟨Z433,Z3884,Z433,Z433⟩,(R (R Z1214 u72 72) u96 96),Z2025,Z2806⟩,⟨⟨(R u6 Z651 6),(R (R Z4094 u32 32) u96 96),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1391,(R u106 Z2360 106),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨Z875,Z1552,(R u121 (R u117 Z2525 117) 121),Z3375⟩,⟨(R (R Z1028 u5 5) u53 53),Z1832,Z2674,Z3651⟩⟩,⟨⟨⟨Z506,Z4031,Z506,Z506⟩,(R u121 Z1260 121),(R (R Z2086 u42 42) u43 43),Z2840⟩,⟨⟨(R u7 Z697 7),Z4133,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1427 u96 96),Z2390,(R (R Z3206 u122 122) u125 125)⟩,⟨Z903,Z1586,Z2579,Z3445⟩,⟨(R u6 Z1071 6),Z1889,Z2690,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3774,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1086 70),Z1905,Z2695⟩,⟨⟨(R u107 Z516 107),Z4036,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1291 u58 58),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R u117 Z2847 117)⟩,⟨⟨(R u7 Z706 7),Z4140,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1450,Z2410,Z3231⟩,⟨(R Z924 u3 3),(R u1 Z1653 1),(R Z2591 u122 122),Z3491⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3828,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1126 7),(R u70 Z1950 70),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R Z578 u108 108),Z4059,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1321 u122 122),Z2280,Z2890⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4163,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R Z1479 u125 125),Z2435,Z3295⟩,⟨Z951,(R u106 Z1730 106),Z2639,Z3545⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3873,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1170,(R u71 Z1999 71),(R u117 Z2786 117)⟩,⟨⟨Z622,Z4078,Z622,Z622⟩,(R Z1373 u123 123),Z2331,(R u57 Z2927 57)⟩,⟨Z840,Z1525,Z2488,Z3321⟩,⟨Z986,Z1799,Z2657,Z3598⟩⟩,⟨⟨⟨Z453,Z4017,Z453,Z453⟩,(R u57 Z1226 57),Z2045,Z2815⟩,⟨⟨(R u70 Z668 70),(R (R Z4100 u32 32) u96 96),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1409,(R u106 Z2366 106),(R u57 Z3118 57)⟩,⟨Z884,Z1572,Z2541,Z3384⟩,⟨(R u117 Z1039 117),(R Z1846 u108 108),Z2679,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1095 70),(R u6 Z1923 6),Z2699⟩,⟨⟨(R u44 Z540 44),Z4042,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1295 u58 58),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2859⟩,⟨⟨(R u71 Z721 71),Z4145,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1455,(R u107 Z2414 107),(R Z3237 u59 59)⟩,⟨Z929,(R u65 Z1676 65),Z2595,Z3505⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3835,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1139 71),(R u7 Z1967 7),Z2765⟩,⟨⟨Z590,Z4063,Z590,Z590⟩,(R Z1346 u59 59),Z2300,Z2897⟩,⟨⟨(R u1 Z804 1),Z4167,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1487,Z2463,Z3302⟩,⟨Z966,(R Z1742 u66 66),(R Z2644 u123 123),Z3564⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3877,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1189 u8 8) u32 32),(R u71 Z2004 71),Z2791⟩,⟨⟨(R Z630 u69 69),Z4084,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1378,Z2343,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z856,(R Z1530 u96 96),(R u57 Z2502 57),Z3335⟩,⟨Z998,(R u44 Z1810 44),Z2661,Z3613⟩⟩,⟨⟨⟨(R u106 Z460 106),Z4023,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u121 Z1246 121),Z2054,(R Z2830 u53 53)⟩,⟨⟨(R u70 Z676 70),Z4106,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,Z2371,(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z894 u66 66),Z1578,(R Z2563 u58 58),Z3390⟩,⟨(R u117 Z1048 117),(R Z1851 u108 108),Z2683,Z3701⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3787,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1102 70),(R u70 Z1935 70),(R u117 Z2736 117)⟩,⟨⟨Z555,Z4047,Z555,Z555⟩,Z1303,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2871⟩,⟨⟨(R u71 Z729 71),Z4150,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,(R u107 Z2419 107),Z3257⟩,⟨Z937,(R Z1687 u105 105),(R Z2616 u59 59),Z3510⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3859,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),(R u7 Z1977 7),Z2771⟩,⟨⟨(R Z602 u5 5),Z4069,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1354,Z2306,Z2906⟩,⟨(R u65 Z821 65),Z1499,Z2475,(R Z3313 u96 96)⟩,⟨Z974,(R u107 Z1774 107),Z2649,Z3572⟩⟩,⟨⟨⟨Z421,Z3881,Z421,Z421⟩,Z1202,Z2017,Z2796⟩,⟨⟨(R u6 Z642 6),Z4089,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1385,Z2357,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R Z868 u2 2),Z1547,(R u121 (R u117 Z2519 117) 121),Z3357⟩,⟨Z1003,Z1828,Z2665,Z3642⟩⟩,⟨⟨⟨Z474,Z4028,Z474,Z474⟩,(R u121 Z1255 121),(R Z2063 u72 72),(R u117 Z2836 117)⟩,⟨⟨Z686,Z4111,Z686,Z686⟩,(R Z1423 u96 96),Z2382,Z3199⟩,⟨Z898,(R Z1583 u96 96),Z2570,Z3425⟩,⟨(R u6 Z1065 6),(R u117 Z1881 117),Z2687,Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3823,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1118 7),(R u70 Z1944 70),(R u117 Z2745 117)⟩,⟨⟨Z567,Z4051,Z567,Z567⟩,(R Z1317 u122 122),(R u44 Z2243 44),(R Z2883 u64 64)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4155,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1471,Z2424,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z947 u67 67),(R (R Z1715 u2 2) u42 42),Z2626,Z3519⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3863,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1155 71),(R u71 Z1991 71),(R u117 Z2782 117)⟩,⟨⟨Z613,Z4074,Z613,Z613⟩,Z1365,(R (R Z2325 u105 105) u125 125),Z2910⟩,⟨(R u65 Z830 65),Z1513,(R Z2484 u108 108),Z3317⟩,⟨Z978,(R u107 Z1783 107),Z2653,Z3589⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3885,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R (R Z1215 u72 72) u96 96),Z2028,Z2811⟩,⟨⟨(R u6 Z653 6),(R (R Z4095 u32 32) u96 96),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1395,(R u106 Z2361 106),(R u57 Z3106 57)⟩,⟨Z876,Z1553,(R u121 Z2528 121),Z3376⟩,⟨Z1032,Z1835,Z2675,Z3661⟩⟩,⟨⟨⟨(R u107 Z507 107),Z4032,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1261 121),(R u106 Z2161 106),(R u117 Z2843 117)⟩,⟨⟨(R u7 Z700 7),Z4134,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,Z2392,(R (R Z3207 u122 122) u125 125)⟩,⟨Z905,Z1640,Z2580,Z3446⟩,⟨(R u6 Z1073 6),(R u117 Z1890 117),Z2691,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1089 70),(R u6 Z1912 6),Z2696⟩,⟨⟨(R u107 Z519 107),Z4039,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1292 u58 58),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2849⟩,⟨⟨(R u71 Z714 71),Z4141,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1451,Z2411,(R (R Z3232 u59 59) u64 64)⟩,⟨Z925,(R u1 Z1656 1),(R Z2592 u122 122),Z3495⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3829,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1127 7),(R u70 Z1951 70),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R Z579 u108 108),Z4060,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1322,Z2283,Z2891⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4164,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R Z1480 u125 125),(R u44 Z2436 44),Z3296⟩,⟨Z952,Z1731,(R Z2641 u123 123),Z3546⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3874,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1176,(R u71 Z2000 71),(R u117 Z2787 117)⟩,⟨⟨Z625,Z4081,Z625,Z625⟩,(R Z1374 u123 123),Z2332,(R u57 Z2928 57)⟩,⟨Z845,Z1526,(R u57 Z2490 57),Z3324⟩,⟨Z987,Z1800,Z2658,Z3602⟩⟩,⟨⟨⟨(R u106 Z454 106),Z4018,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u57 Z1229 57),Z2048,Z2823⟩,⟨⟨(R u70 Z670 70),(R (R Z4101 u32 32) u96 96),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1410,(R u106 Z2367 106),(R u57 Z3124 57)⟩,⟨Z886,Z1573,Z2542,Z3385⟩,⟨Z1041,(R Z1847 u108 108),Z2680,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3783,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1097 70),(R u6 Z1924 6),(R u117 Z2727 117)⟩,⟨⟨(R u44 Z542 44),Z4044,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1297,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2860⟩,⟨⟨(R u71 Z723 71),Z4146,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1456,(R u107 Z2415 107),Z3245⟩,⟨Z931,(R u65 Z1679 65),Z2601,Z3506⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3837,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1142 71),(R u7 Z1968 7),Z2767⟩,⟨⟨Z596,(R (R Z4064 u32 32) u96 96),Z596,Z596⟩,(R Z1348 u59 59),Z2301,Z2899⟩,⟨(R u1 Z808 1),Z1488,Z2464,Z3304⟩,⟨Z969,Z1746,(R Z2646 u123 123),Z3566⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3878,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1190,Z2005,Z2792⟩,⟨⟨(R Z631 u69 69),Z4086,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1379,Z2345,Z3052⟩,⟨Z858,(R Z1531 u96 96),(R u57 Z2503 57),Z3339⟩,⟨Z1000,Z1812,Z2662,Z3620⟩⟩,⟨⟨⟨(R u106 Z463 106),Z4024,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u121 Z1249 121),(R Z2059 u72 72),(R u117 Z2833 117)⟩,⟨⟨(R u70 Z677 70),Z4107,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,(R u106 Z2372 106),(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z895 u66 66),Z1579,(R Z2565 u58 58),Z3413⟩,⟨(R Z1051 u69 69),Z1857,Z2684,Z3703⟩⟩⟩,⟨⟨⟨⟨Z187,Z3789,Z187,Z187⟩,(R u70 Z1103 70),(R u70 Z1938 70),(R u117 Z2738 117)⟩,⟨⟨Z556,Z4048,Z556,Z556⟩,Z1307,(R u44 Z2240 44),Z2875⟩,⟨⟨(R u71 Z730 71),Z4151,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1465,(R u107 Z2420 107),(R (R Z3258 u123 123) u125 125)⟩,⟨Z939,Z1693,(R Z2618 u59 59),Z3512⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3860,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),(R u7 Z1978 7),(R Z2776 u53 53)⟩,⟨⟨Z607,Z4070,Z607,Z607⟩,Z1356,Z2311,Z2907⟩,⟨(R u65 Z824 65),Z1500,Z2477,(R Z3314 u96 96)⟩,⟨Z975,Z1775,Z2650,Z3574⟩⟩,⟨⟨⟨Z424,Z3882,Z424,Z424⟩,(R (R Z1210 u72 72) u96 96),Z2019,Z2797⟩,⟨⟨(R u6 Z644 6),(R (R Z4090 u32 32) u96 96),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,Z2358,(R (R Z3100 u122 122) u123 123)⟩,⟨Z872,Z1549,(R u121 Z2522 121),Z3372⟩,⟨Z1004,Z1829,Z2666,Z3644⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z4029,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u121 Z1257 121),(R u57 Z2081 57),Z2838⟩,⟨⟨(R u7 Z694 7),Z4112,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1424 u96 96),Z2385,Z3200⟩,⟨Z900,(R Z1584 u96 96),Z2573,Z3441⟩,⟨(R u6 Z1067 6),(R u117 Z1884 117),Z2688,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3824,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1120 7),(R u70 Z1946 70),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R Z575 u108 108),Z4055,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1318 u122 122),(R u44 (R (R Z2244 u42 42) u43 43) 44),(R Z2884 u64 64)⟩,⟨⟨Z772,Z4156,Z772,Z772⟩,(R Z1476 u125 125),(R u107 Z2425 107),Z3291⟩,⟨(R Z948 u67 67),(R u106 Z1721 106),Z2630,Z3521⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3864,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1156 71),(R u71 Z1993 71),(R u117 Z2783 117)⟩,⟨⟨Z616,Z4075,Z616,Z616⟩,(R Z1370 u123 123),(R (R Z2327 u105 105) u125 125),Z2911⟩,⟨(R u65 Z832 65),Z1514,Z2485,Z3318⟩,⟨Z979,(R u107 Z1786 107),Z2654,Z3591⟩⟩,⟨⟨⟨Z448,Z3886,Z448,Z448⟩,(R u57 Z1220 57),(R Z2033 u8 8),Z2812⟩,⟨⟨(R u70 Z661 70),(R (R Z4096 u32 32) u96 96),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1403,(R u106 Z2362 106),(R u57 Z3111 57)⟩,⟨Z878,(R Z1555 u32 32),(R u121 Z2529 121),Z3378⟩,⟨(R u117 Z1034 117),Z1837,Z2676,Z3663⟩⟩,⟨⟨⟨(R u107 Z510 107),Z4033,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1263,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R u117 Z2844 117)⟩,⟨⟨(R u7 Z701 7),Z4137,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1431,Z2396,(R (R Z3209 u122 122) u125 125)⟩,⟨Z907,(R u1 Z1644 1),Z2583,Z3470⟩,⟨(R u6 Z1074 6),(R u117 Z1892 117),Z2692,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3776,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1091 70),(R u6 Z1918 6),Z2697⟩,⟨⟨(R Z521 u67 67),Z4040,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1293 u58 58),(R (R (R u106 Z2169 106) u108 108) u122 122),Z2850⟩,⟨⟨(R u71 Z717 71),Z4143,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1453,Z2412,(R (R Z3233 u59 59) u64 64)⟩,⟨Z926,(R u65 Z1670 65),(R Z2593 u122 122),Z3500⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3830,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1129 7),Z1952,Z2753⟩,⟨⟨Z580,Z4061,Z580,Z580⟩,(R Z1344 u59 59),Z2297,Z2893⟩,⟨⟨(R u1 Z798 1),Z4165,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,Z2437,Z3298⟩,⟨Z962,(R u106 Z1733 106),(R Z2642 u123 123),Z3550⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3875,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1184 u8 8) u32 32),(R u71 Z2002 71),(R u117 Z2788 117)⟩,⟨⟨(R Z627 u69 69),Z4082,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1375,Z2337,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z847,(R Z1528 u96 96),(R u57 Z2496 57),Z3328⟩,⟨Z989,Z1803,Z2659,Z3603⟩⟩,⟨⟨⟨(R u106 Z457 106),(R (R Z4019 u32 32) u96 96),(R u106 Z457 106),(R u106 Z457 106)⟩,(R u57 Z1234 57),Z2049,Z2824⟩,⟨⟨(R u70 Z673 70),Z4104,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1411,(R u106 Z2368 106),Z3158⟩,⟨Z889,Z1575,Z2548,Z3386⟩,⟨(R u117 Z1043 117),(R Z1849 u108 108),Z2681,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3784,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1099 70),(R u6 Z1925 6),(R u117 Z2729 117)⟩,⟨⟨(R u44 Z543 44),Z4045,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1298,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2862⟩,⟨⟨(R u71 Z726 71),Z4147,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,Z2416,Z3246⟩,⟨Z933,(R u65 Z1682 65),Z2607,Z3508⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3854,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1144 71),(R u7 Z1974 7),Z2768⟩,⟨⟨Z599,Z4065,Z599,Z599⟩,Z1350,Z2302,Z2902⟩,⟨(R u1 Z811 1),Z1490,Z2469,Z3307⟩,⟨Z972,Z1752,Z2647,Z3568⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3879,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1193,Z2011,Z2793⟩,⟨⟨Z633,Z4087,Z633,Z633⟩,Z1383,(R Z2351 u42 42),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨Z860,(R Z1533 u96 96),(R Z2511 u53 53),Z3341⟩,⟨Z1001,(R u44 Z1819 44),Z2663,Z3633⟩⟩,⟨⟨⟨(R u106 Z466 106),Z4025,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u121 Z1251 121),(R Z2060 u72 72),(R u117 Z2834 117)⟩,⟨⟨(R u70 Z679 70),Z4109,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,(R u106 Z2374 106),(R (R Z3181 u58 58) u64 64)⟩,⟨(R Z896 u66 66),(R Z1581 u96 96),(R Z2567 u58 58),Z3415⟩,⟨Z1057,Z1863,Z2685,Z3725⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3816,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1105,(R u70 Z1940 70),(R u117 Z2739 117)⟩,⟨⟨Z559,Z4049,Z559,Z559⟩,Z1309,(R u44 Z2241 44),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z732 71),Z4152,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1466,(R u107 Z2421 107),(R (R Z3259 u123 123) u125 125)⟩,⟨Z942,Z1696,(R Z2619 u59 59),Z3515⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3861,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1152 71),Z1979,(R u117 Z2780 117)⟩,⟨⟨Z610,Z4071,Z610,Z610⟩,Z1360,Z2317,Z2908⟩,⟨(R u65 Z826 65),(R Z1505 u32 32),(R Z2482 u108 108),(R Z3315 u96 96)⟩,⟨Z976,(R u107 Z1777 107),Z2651,Z3575⟩⟩,⟨⟨⟨Z427,Z3883,Z427,Z427⟩,(R (R Z1213 u72 72) u96 96),Z2023,Z2805⟩,⟨⟨(R u6 Z650 6),(R (R Z4093 u32 32) u96 96),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1390,Z2359,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨Z873,Z1550,(R u121 Z2523 121),Z3373⟩,⟨(R (R Z1027 u5 5) u53 53),Z1831,Z2667,Z3645⟩⟩,⟨⟨⟨(R u107 Z504 107),Z4030,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1258 121),(R u57 Z2083 57),Z2839⟩,⟨⟨(R u7 Z695 7),Z4132,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1426 u96 96),Z2386,(R (R Z3205 u122 122) u125 125)⟩,⟨Z902,(R Z1585 u96 96),Z2577,Z3443⟩,⟨(R u6 Z1069 6),(R u117 Z1886 117),Z2689,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3826,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1122 7),(R u70 Z1947 70),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R Z576 u108 108),Z4056,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1319 u122 122),(R u44 (R Z2249 u42 42) 44),(R Z2885 u64 64)⟩,⟨⟨Z778,Z4157,Z778,Z778⟩,(R Z1477 u125 125),(R u107 Z2427 107),Z3292⟩,⟨(R Z949 u67 67),(R u106 Z1724 106),Z2633,Z3522⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3866,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1158,(R u71 Z1994 71),(R u117 Z2784 117)⟩,⟨⟨Z618,Z4076,Z618,Z618⟩,(R Z1371 u123 123),(R (R Z2328 u105 105) u125 125),(R u57 Z2925 57)⟩,⟨(R u65 Z834 65),Z1516,(R Z2486 u108 108),Z3319⟩,⟨Z982,(R u107 Z1789 107),Z2655,Z3593⟩⟩,⟨⟨⟨Z450,Z4015,Z450,Z450⟩,(R u57 Z1223 57),(R Z2034 u8 8),Z2813⟩,⟨⟨(R u70 Z664 70),(R (R Z4098 u32 32) u96 96),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1404,Z2363,(R u57 Z3112 57)⟩,⟨Z880,(R Z1558 u32 32),(R u121 (R u117 Z2531 117) 121),Z3380⟩,⟨Z1035,Z1838,Z2677,Z3670⟩⟩,⟨⟨⟨Z512,Z4034,Z512,Z512⟩,Z1269,(R (R u106 (R Z2165 u105 105) 106) u108 108),(R u117 Z2845 117)⟩,⟨⟨(R u7 Z703 7),Z4138,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1434,Z2398,(R Z3210 u122 122)⟩,⟨Z913,(R u1 Z1649 1),(R Z2588 u122 122),Z3477⟩,⟨(R u6 Z1076 6),(R u117 Z1895 117),Z2693,Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2440986 ok2440986)
