import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2449879 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3260721) (lf 548869) (lf 548869)) (node (lf 128104984289447) (lf 136353669906516) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933327044768) (lf 128108608659625)) (node (node (lf 1712273) (lf 3211631) (lf 1712273) (lf 1712273)) (lf 12819226795) (lf 1486230763086635074) (lf 139104396091597)) (node (node (lf 1269787) (lf 11275395112) (lf 1269787) (lf 1269787)) (lf 8120705081) (lf 5704933395) (lf 9445818464106941382832)) (node (node (lf 8265006124671624741008) (lf 123156577386536) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103916399665309) (lf 140202833862863) (lf 9482770506747171569856))) (node (node (node (lf 172037) (lf 3522875) (lf 172037) (lf 172037)) (node (lf 10994736874783114616866) (lf 16107913328) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042086981) (lf 136904835670185)) (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849709) (lf 6241787981) (lf 61030076833871)) (node (node (lf 6241361947) (lf 16643981319) (lf 6241361947) (lf 6241361947)) (lf 136902151184565) (lf 14295793812) (lf 17249018041)) (node (node (lf 29139809902627) (lf 126455917625396) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 141302345375905) (lf 3547567))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 3020251173) (lf 128658296356966) (lf 3020251173) (lf 3020251173)) (lf 8412670172896167501956) (lf 130857723322538)) (node (node (lf 7822230218758660702340) (lf 1089553) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3557187603) (lf 7449731143) (lf 140203773485263)) (node (node (lf 4228128799) (lf 1785873) (lf 4228128799) (lf 4228128799)) (lf 11584825526706189451290) (lf 8120885321) (lf 140754468831420)) (node (node (lf 125905692598437) (lf 136351925076026) (lf 125905692598437) (lf 125905692598437)) (lf 1144019871287689390) (lf 1876069) (lf 3326223))) (node (node (node (lf 385055) (lf 3391845) (lf 385055) (lf 385055)) (lf 15906349229) (lf 8486466157489772093574) (lf 68727060930605)) (node (node (lf 963857191810515078) (lf 15033475168) (lf 963857191810515078) (lf 963857191810515078)) (lf 103366442524820) (lf 101553310987325458780586000) (lf 132507192074449)) (node (node (lf 35736342749213) (lf 14630977560) (lf 35736342749213) (lf 35736342749213)) (lf 68723570860077) (lf 122060489179290) (lf 141304358969537)) (node (node (lf 88859811084653856798556166) (lf 14631370824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691389089) (lf 129757741613220) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 101716705222793) (lf 123159664394326) (lf 101716705222793) (lf 101716705222793)) (lf 5033730115) (lf 136904835915977)) (node (node (lf 5570207763) (lf 3375473) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 129206375243971) (lf 9298240007368016167116)) (node (node (lf 120407194837147) (lf 13422878792) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 5704933445) (lf 679987)) (node (node (lf 3422855203) (lf 131952670539816) (lf 3422855203) (lf 3422855203)) (lf 106115557138605) (lf 122610245099679) (lf 3162371))) (node (node (node (lf 1220741) (lf 3277119) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 125359358771296) (lf 102815948431523) (lf 102815948431523)) (lf 125907571876035) (lf 9150634525732254580904)) (node (node (lf 86321931657363) (lf 3539321) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 14027432139) (lf 132507192090855)) (node (node (lf 6241361941) (lf 2080775) (lf 6241361941) (lf 6241361941)) (lf 106115288604825) (lf 47834326425623) (lf 68726792364093)) (node (node (lf 55528357437477) (lf 138550545711156) (lf 55528357437477) (lf 55528357437477)) (lf 4362592287) (lf 1153045214564843680) (lf 3227913))) (node (node (node (lf 110512261243017) (lf 3293515) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009381) (lf 17047535718) (lf 4094009381) (lf 4094009381)) (lf 56630687899719) (lf 1941613)) (node (node (lf 2080579607) (lf 11275378728) (lf 2080579607) (lf 2080579607)) (lf 3959840803) (lf 13893198023) (lf 8855513644349823500462)) (node (node (lf 10805829787) (lf 15435874321) (lf 10805829787) (lf 10805829787)) (lf 104466222637226) (lf 8120967253) (lf 141304358887647)) (node (node (lf 8412490009117514285188) (lf 116561118134336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1581121) (lf 1603340847750594628) (lf 3227927))) (node (node (node (lf 1695879) (lf 3359079) (lf 1695879) (lf 1695879)) (lf 4228259887) (lf 5436416071) (lf 132507057873125)) (node (node (lf 88520954929301) (lf 15436128358) (lf 88520954929301) (lf 88520954929301)) (lf 3825623079) (lf 123709085573321) (lf 132507057856689)) (node (node (lf 87046200935750735069642768) (lf 128653061865496) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311925) (lf 68725987057741) (lf 141304224751857)) (node (node (lf 127005338427555) (lf 128656283091016) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171377) (lf 1612349146651181094) (lf 3326247)))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 131955757547606) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 132506789388489)) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (lf 62125695672361) (lf 129207314800843) (lf 9298226494919463764140)) (node (node (lf 102815008776339) (lf 1785991) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 46734814781461) (lf 2040023)) (node (node (lf 6644129827) (lf 102266661453876) (lf 6644129827) (lf 6644129827)) (lf 139101174472861) (lf 8265145767599913156766) (lf 3227907))) (node (node (node (lf 73735) (lf 3440961) (lf 73735) (lf 73735)) (node (lf 129204361715875) (lf 138553498501216) (lf 129204361715875) (lf 129204361715875)) (lf 117111747322053) (lf 59930565173291)) (node (node (lf 117108525670547) (lf 3391869) (lf 117108525670547) (lf 117108525670547)) (lf 7084346957107568115856) (lf 15906513101) (lf 140203907735783)) (node (node (lf 12684861595) (lf 12080021521) (lf 12684861595) (lf 12684861595)) (lf 864792845361676440) (lf 122060220711062) (lf 1711436585126035516)) (node (node (lf 88255274378863047984037892) (lf 116560715481146) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405487) (lf 7181475939) (lf 3260685))) (node (node (node (lf 368645) (lf 3244369) (lf 368645) (lf 368645)) (node (lf 11611234469) (lf 17047568490) (lf 11611234469) (lf 11611234469)) (lf 113812943986883) (lf 68726792478821)) (node (node (lf 5838725143) (lf 12885991488) (lf 5838725143) (lf 5838725143)) (lf 11363464596172608782372) (lf 16040714439) (lf 62129856946257)) (node (node (lf 10671579287) (lf 2080785) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 8120868889) (lf 17114587327)) (node (node (lf 1368103) (lf 126456722931776) (lf 1368103) (lf 1368103)) (lf 11806208975238779568176) (lf 1603340847750348836) (lf 3244315))) (node (node (node (lf 927837191354318982) (lf 3539303) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 128106595131529) (lf 139104127639781)) (node (node (lf 101715094446217) (lf 16643981317) (lf 101715094446217) (lf 101715094446217)) (lf 1396149973103722518) (lf 132505178579145) (lf 141303419314385)) (node (node (lf 123708011454623) (lf 17046896664) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810909) (lf 12839366271999003951132) (lf 141304224686273)) (node (node (lf 1384489) (lf 17047289928) (lf 1384489) (lf 1384489)) (lf 141300197728433) (lf 131407277777063) (lf 3522857)))) (node (node (node (node (lf 1597603) (lf 3522871) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034107016) (lf 15034171488) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530236715075) (lf 128108474212521)) (node (node (lf 1220629) (lf 3473779) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 1053962173398221003) (lf 62129856929871)) (node (node (lf 837756402579759250) (lf 15435874311) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023577) (lf 12544200348022960848916) (lf 139654621610198)) (node (node (lf 11476983971) (lf 117659824472116) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697964) (lf 1843297) (lf 3350935))) (node (node (node (lf 1122439) (lf 3195205) (lf 1122439) (lf 1122439)) (node (lf 1053937981860438178) (lf 131956697071716) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7822338331541218279556) (lf 131407546245323)) (node (node (lf 117110136316053) (lf 3539325) (lf 117110136316053) (lf 117110136316053)) (lf 8855301943827363070096) (lf 5436465227) (lf 140203907735727)) (node (node (lf 846764701413228692) (lf 14227767313) (lf 846764701413228692) (lf 846764701413228692)) (lf 1531963) (lf 5839167513) (lf 140754468831420)) (node (node (lf 99517413499043) (lf 125356808634426) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117023) (lf 6913024067) (lf 3211535))) (node (node (node (lf 1417373) (lf 3342685) (lf 1417373) (lf 1417373)) (node (lf 12685025453) (lf 138555109113976) (lf 12685025453) (lf 12685025453)) (lf 127007486189767) (lf 68727060930661)) (node (node (lf 118208171548823) (lf 14362001413) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608667668) (lf 62127843434573) (lf 1657386792661942320)) (node (node (lf 14966579351) (lf 105563317338136) (lf 14966579351) (lf 14966579351)) (lf 68723839311931) (lf 8120770585) (lf 141304359002353)) (node (node (lf 6912548903) (lf 138551351017536) (lf 6912548903) (lf 6912548903)) (lf 106115691421881) (lf 130307497435301) (lf 3277089))) (node (node (node (lf 663569) (lf 3457387) (lf 663569) (lf 663569)) (lf 11879702695) (lf 1044945627757707400) (lf 139104127639725)) (node (node (lf 828750302635278484) (lf 2080901) (lf 828750302635278484) (lf 828750302635278484)) (lf 3825639449) (lf 8855378520966094717072) (lf 9445818464107210014928)) (node (node (lf 123708011454617) (lf 109962437656616) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187757) (lf 123710025195679) (lf 141303956119745)) (node (node (lf 10920724719606218145800) (lf 125358553464916) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 7121298999747529801888) (lf 15503777959) (lf 3309867))))) (node (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 128105521160359) (lf 138552693194836) (lf 128105521160359) (lf 128105521160359)) (lf 9445602263833815416992) (lf 136905372803303)) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 120410416455883) (lf 139104396091565)) (node (node (lf 32437673631771) (lf 12080701492) (lf 32437673631771) (lf 32437673631771)) (lf 3825541145) (lf 5839151171) (lf 9445818463007429755056)) (node (node (lf 1335331) (lf 125355600674856) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 140202833862815) (lf 9482770506746634698944))) (node (node (node (lf 303109) (lf 3178813) (lf 303109) (lf 303109)) (node (lf 96218878664867) (lf 16644784248) (lf 96218878664867) (lf 96218878664867)) (lf 97926090784102505085681668) (lf 9150666052579048063176)) (node (node (lf 46732801155093) (lf 3424633) (lf 46732801155093) (lf 46732801155093)) (lf 106114751783081) (lf 7315529805) (lf 61030076833839)) (node (node (lf 2214830101) (lf 16644104312) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 14295793812) (lf 16712016057)) (node (node (lf 55528357404707) (lf 128654940913716) (lf 55528357404707) (lf 55528357404707)) (lf 4362592315) (lf 140752589668560) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 3293511) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315234859) (lf 131956831289446) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 1071986469458493610)) (node (node (lf 7822230220957683957892) (lf 1187973) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 483379) (lf 14027448523) (lf 140203773485231)) (node (node (lf 2080595991) (lf 1786001) (lf 2080595991) (lf 2080595991)) (lf 105016045559963) (lf 5839069209) (lf 17249067247)) (node (node (lf 125906229469349) (lf 138550948364346) (lf 125906229469349) (lf 125906229469349)) (lf 1144019871287689374) (lf 59930162520101) (lf 3195157))) (node (node (node (lf 9961593105864873607174) (lf 3424613) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486564) (lf 8486466157489704943750) (lf 68726792429645)) (node (node (lf 1253401) (lf 15301640197) (lf 1253401) (lf 1253401)) (lf 101167217803412) (lf 114912858317001) (lf 132507192074417)) (node (node (lf 53330676293663) (lf 123155503644696) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860061) (lf 14698496154) (lf 141304358904033)) (node (node (lf 96218610196643) (lf 123158724870216) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744825) (lf 1062977070777794724) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 128105521225897) (lf 125358687682646) (lf 128105521225897) (lf 128105521225897)) (lf 5570601027) (lf 136904835915945)) (node (node (lf 1812127763) (lf 3408241) (lf 1812127763) (lf 1812127763)) (lf 8781505959783715651750) (lf 129207314784459) (lf 9298240007368016167084)) (node (node (lf 102814874558611) (lf 14228185172) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 5704933397) (lf 203416228479026)) (node (node (lf 6644080675) (lf 136350717116456) (lf 6644080675) (lf 6644080675)) (lf 106115557138589) (lf 140202699612367) (lf 3187075))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 129204227498147) (lf 126458870415456) (lf 129204227498147) (lf 129204227498147)) (lf 117111747289283) (lf 9150666052579047833768)) (node (node (lf 99516071190675) (lf 3187075) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 13758980293) (lf 140203907735787)) (node (node (lf 6241624093) (lf 2080903) (lf 6241624093) (lf 6241624093)) (lf 136902151184553) (lf 14967038151) (lf 208915598770268)) (node (node (lf 55528894308389) (lf 17047126068) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 1153045214564843680) (lf 3178765))) (node (node (node (lf 6198790635083801870468) (lf 3342667) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315234853) (lf 131957099724906) (lf 7315234853) (lf 7315234853)) (lf 56630687883331) (lf 62129722712165)) (node (node (lf 5838675991) (lf 12080021509) (lf 5838675991) (lf 5838675991)) (lf 3959840787) (lf 14966972619) (lf 9372026984762097385646)) (node (node (lf 10805829783) (lf 16643981329) (lf 10805829783) (lf 10805829783)) (lf 104466222637210) (lf 6510256153) (lf 141304358756543)) (node (node (lf 8412526037914533249156) (lf 117660629778496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356260913) (lf 1603340847750594596) (lf 3277079))) (node (node (node (lf 1433759) (lf 3408231) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 128106595147973) (lf 139104396091627)) (node (node (lf 84122774184073) (lf 15704563818) (lf 84122774184073) (lf 84122774184073)) (lf 1396149973103820838) (lf 132505178595529) (lf 141303419347153)) (node (node (lf 123705863954589) (lf 131951596797976) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311917) (lf 68725987057693) (lf 141304224751841)) (node (node (lf 1035920284480454790) (lf 131954818023496) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115557171361) (lf 1612345298024710182) (lf 3375401)))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 8560081976655523119240) (lf 136353804124246) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 132506789388457)) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 129207314768067) (lf 9298240007367613317292)) (node (node (lf 120407194820755) (lf 15033491552) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 6241820741) (lf 2089191)) (node (node (lf 87650737709102135901454371) (lf 105565196386356) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971885) (lf 9371954918371161129118) (lf 3260675))) (node (node (node (lf 188423) (lf 3522881) (lf 188423) (lf 188423)) (node (lf 129205167055019) (lf 17047486560) (lf 129205167055019) (lf 129205167055019)) (lf 125907840344261) (lf 13355938164705535475786)) (node (node (lf 117110136283283) (lf 3416479) (lf 117110136283283) (lf 117110136283283)) (lf 8855234388183685070992) (lf 15906480325) (lf 132507192058063)) (node (node (lf 10805813397) (lf 12080783412) (lf 10805813397) (lf 10805813397)) (lf 1116998273120764072) (lf 6510272597) (lf 1711436585126035516)) (node (node (lf 95119098552483) (lf 117660227125306) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405471) (lf 6778806339) (lf 3293453))) (node (node (node (lf 368669) (lf 3342673) (lf 368669) (lf 368669)) (node (lf 12684992683) (lf 136355548954736) (lf 12684992683) (lf 12684992683)) (lf 118210990497987) (lf 59930565189677)) (node (node (lf 84023517438318590189256710) (lf 13422862408) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464596172608782356) (lf 16040845519) (lf 62129856946225)) (node (node (lf 12819095707) (lf 2080913) (lf 12819095707) (lf 12819095707)) (lf 35738222026805) (lf 8120967241) (lf 140203773386943)) (node (node (lf 2751782947) (lf 128655746220096) (lf 2751782947) (lf 2751782947)) (lf 11806208975238779568160) (lf 130307766132933) (lf 3277083))) (node (node (node (lf 139273) (lf 3359083) (lf 139273) (lf 139273)) (lf 7449468967) (lf 1044949476249747652) (lf 130307900350669)) (node (node (lf 101715631349897) (lf 16644087928) (lf 101715631349897) (lf 101715631349897)) (lf 1515577) (lf 132506252353741) (lf 141303419314353)) (node (node (lf 106113677893785) (lf 98967321215016) (lf 106113677893785) (lf 106113677893785)) (lf 95507501207548606221221916) (lf 123710025195735) (lf 141304224555201)) (node (node (lf 26940786663461) (lf 117661971955796) (lf 26940786663461) (lf 26940786663461)) (lf 141300197728417) (lf 15638257831) (lf 3162411)))) (node (node (node (node (lf 873787397950718084) (lf 3359035) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1400875) (lf 15302606948) (lf 1400875) (lf 1400875)) (lf 55531042021443) (lf 136905372803273)) (node (node (lf 29138736029715) (lf 3539315) (lf 29138736029715) (lf 29138736029715)) (lf 91882494649641645491191824) (lf 5167996997) (lf 62129856929839)) (node (node (lf 981871590655615122) (lf 15436144742) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 1745092) (lf 2039929)) (node (node (lf 93469629776035) (lf 14631206964) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697948) (lf 141302345490641) (lf 3416479))) (node (node (node (lf 1237127) (lf 3227973) (lf 1237127) (lf 1237127)) (node (lf 1053944578930204834) (lf 136354743648356) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412634141899923931268) (lf 130307900137643)) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (lf 434227) (lf 5436465223) (lf 140203773485287)) (node (node (lf 1302559) (lf 14228267092) (lf 1302559) (lf 1302559)) (lf 94902964506261946789871642) (lf 6510272585) (lf 17181941948)) (node (node (lf 125905692565667) (lf 126456320278586) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866543) (lf 6913024035) (lf 3244303))) (node (node (node (lf 1679517) (lf 3318163) (lf 1679517) (lf 1679517)) (node (lf 15906250925) (lf 17047683192) (lf 15906250925) (lf 15906250925)) (lf 127008023060679) (lf 62129722662989)) (node (node (lf 711652314142883974) (lf 14362386518) (lf 711652314142883974) (lf 711652314142883974)) (lf 103916265447573) (lf 62128917192783) (lf 1657386792527724592)) (node (node (lf 14966841503) (lf 109961363914776) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 122610245001371) (lf 141304359002337)) (node (node (lf 56628003266595) (lf 17047224384) (lf 56628003266595) (lf 56628003266595)) (lf 106115691421857) (lf 129757943210180) (lf 3359011))) (node (node (node (lf 1187977) (lf 3539307) (lf 1187977) (lf 1187977)) (lf 12819243183) (lf 1044949476249747592) (lf 139104396091621)) (node (node (lf 828746454143238280) (lf 1105937) (lf 828746454143238280) (lf 828746454143238280)) (lf 8120639541) (lf 8855446076609906966672) (lf 9445818464107210014896)) (node (node (lf 7084274890716363292816) (lf 116559507521576) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 123710025162959) (lf 141303419248833)) (node (node (lf 10920724719606218129416) (lf 126458065109076) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9445602264933595545776) (lf 132506789404901) (lf 3178801))))) (node (node (node (node (node (lf 548899) (lf 3375413) (lf 548899) (lf 548899)) (node (lf 101716705222821) (lf 17047388244) (lf 101716705222821) (lf 101716705222821)) (lf 1597507) (lf 132506789404873)) (node (node (lf 1812111379) (lf 3309935) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 129206509478091) (lf 139104127590605)) (node (node (lf 1270031589472165906) (lf 12483354682) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 8120639529) (lf 5839151123) (lf 811091)) (node (node (lf 2617548835) (lf 126455112319016) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 122610245099727) (lf 9482770504547611443392))) (node (node (node (lf 565253) (lf 3277117) (lf 565253) (lf 565253)) (node (lf 102816082665643) (lf 16913219708) (lf 102816082665643) (lf 102816082665643)) (lf 112713432342723) (lf 9150666052579048063144)) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (lf 132503030849705) (lf 6241755205) (lf 13503521126143666798638)) (node (node (lf 6241394717) (lf 16912449543) (lf 6241394717) (lf 6241394717)) (lf 136901614280873) (lf 1761367) (lf 140754200363192)) (node (node (lf 55528894275619) (lf 131953475846196) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244511) (lf 123709957996704) (lf 3178761))) (node (node (node (lf 79791760533807327459983364) (lf 3162443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288703013) (lf 136354877866086) (lf 3288703013) (lf 3288703013)) (lf 56629748359235) (lf 129758144315562)) (node (node (lf 1237015) (lf 10201636888) (lf 1237015) (lf 1237015)) (lf 417827) (lf 14966989007) (lf 9372026984762366017742)) (node (node (lf 4228112411) (lf 15033573472) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 8120885273) (lf 17249067231)) (node (node (lf 125906229502117) (lf 17047175226) (lf 125906229502117) (lf 125906229502117)) (lf 1144019871287591070) (lf 55531981545509) (lf 3227925))) (node (node (node (lf 1302663) (lf 3457381) (lf 1302663) (lf 1302663)) (lf 3288719403) (lf 1646665) (lf 68726792429613)) (node (node (lf 18143619768341) (lf 15301910628) (lf 18143619768341) (lf 18143619768341)) (lf 103366241058964) (lf 123709085573325) (lf 141303419347177)) (node (node (lf 35736342732825) (lf 125354526933016) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977645) (lf 122060489179290) (lf 141304358904001)) (node (node (lf 127004935774371) (lf 125357748158536) (lf 127004935774371) (lf 127004935774371)) (lf 106115691323553) (lf 1892455) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 128105521160329) (lf 126458199326806) (lf 128105521160329) (lf 128105521160329)) (lf 5570617411) (lf 128108608430249)) (node (node (lf 5570224147) (lf 3441009) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 120410416439491) (lf 8855504637150434525356)) (node (node (lf 120407060603027) (lf 14362402902) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 51132995625029) (lf 2089209)) (node (node (lf 2886000675) (lf 138549740404776) (lf 2886000675) (lf 2886000675)) (lf 139101174472885) (lf 140202699612319) (lf 3195139))) (node (node (node (lf 1613957) (lf 3375425) (lf 1613957) (lf 1613957)) (node (lf 129205167038635) (lf 128657893703776) (lf 129205167038635) (lf 129205167038635)) (lf 125907840311491) (lf 9150666052578913616040)) (node (node (lf 117108257235091) (lf 3219847) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 15906480331) (lf 132507192090831)) (node (node (lf 10805813403) (lf 10201735192) (lf 10805813403) (lf 10805813403)) (lf 136902151184537) (lf 14967038103) (lf 208915598770236)) (node (node (lf 55528894341157) (lf 105565599039546) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 140752589553824) (lf 3195149))) (node (node (node (lf 7379382255801213173892) (lf 3178833) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315365933) (lf 136355146301546) (lf 7315365933) (lf 7315365933)) (lf 56630687948871) (lf 68727060930667)) (node (node (lf 2080563219) (lf 12080685108) (lf 2080563219) (lf 2080563219)) (lf 1482805) (lf 16040714443) (lf 9372022478413690945710)) (node (node (lf 12819112095) (lf 16644186232) (lf 12819112095) (lf 12819112095)) (lf 103366643761306) (lf 8120868937) (lf 17114718431)) (node (node (lf 8412526040113556504708) (lf 14631305280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738222010417) (lf 1603336999258325028) (lf 3490073))) (node (node (node (lf 1695903) (lf 3424615) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 128107132035269) (lf 132507057873101)) (node (node (lf 88520954912905) (lf 16107044869) (lf 88520954912905) (lf 88520954912905)) (lf 1396149973103820822) (lf 132506252353743) (lf 141303419347121)) (node (node (lf 106113677910169) (lf 136349643374616) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311901) (lf 68725718556749) (lf 141304224751809)) (node (node (lf 1035923583082487942) (lf 136352864600136) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 141300197728441) (lf 1612349146650951718) (lf 3408169)))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 8560118005452542083208) (lf 138552827412566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 111063963566275) (lf 136904835899593)) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 981897982156300482) (lf 1957999)) (node (node (lf 120409073901723) (lf 15301640199) (lf 120409073901723) (lf 120409073901723)) (lf 35737953443865) (lf 6241820693) (lf 2089175)) (node (node (lf 11208532131) (lf 109963242962996) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 9371954918370892693662) (lf 3293443))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 126459138850916) (lf 129205167022243) (lf 129205167022243)) (lf 125908377215173) (lf 13355938164705535475754)) (node (node (lf 99516339658901) (lf 3441021) (lf 99516339658901) (lf 99516339658901)) (lf 8855301943827497320592) (lf 1062963875027697860) (lf 132507192058031)) (node (node (lf 12684894365) (lf 12482723857) (lf 12684894365) (lf 12684894365)) (lf 1116994424494424216) (lf 5839167561) (lf 141304224653501)) (node (node (lf 99517145063587) (lf 14631256122) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117051) (lf 6778806307) (lf 3326221))) (node (node (node (lf 630829) (lf 3424597) (lf 630829) (lf 630829)) (node (lf 15906218155) (lf 138554572243056) (lf 15906218155) (lf 15906218155)) (lf 127007083520195) (lf 68726792478797)) (node (node (lf 87421443301523) (lf 14227767301) (lf 87421443301523) (lf 87421443301523)) (lf 11363446580124630417428) (lf 8781650092566125297862) (lf 1657386792662171728)) (node (node (lf 14966579355) (lf 92369177608216) (lf 14966579355) (lf 14966579355)) (lf 35738222026797) (lf 6510157849) (lf 1153061708313116862)) (node (node (lf 3154452519) (lf 131954281152576) (lf 3154452519) (lf 3154452519)) (lf 11806208975238511067168) (lf 130307766132901) (lf 3178785))) (node (node (node (lf 270353) (lf 3391851) (lf 270353) (lf 270353)) (lf 7449600047) (lf 936859236700815496) (lf 130307900350637)) (node (node (lf 6789122479188201341064) (lf 16912523388) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4362543157) (lf 132506252353737) (lf 132506789224625)) (node (node (lf 123705863938201) (lf 102265856147496) (lf 123705863938201) (lf 123705863938201)) (lf 95509714830349899919622172) (lf 123710025195727) (lf 141303956250849)) (node (node (lf 10920724719606218145828) (lf 14631469140) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115288670369) (lf 128108608413863) (lf 3244331)))) (node (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 58827831861283) (lf 15436824678) (lf 58827831861283) (lf 58827831861283)) (lf 55530505183301) (lf 136905372803241)) (node (node (lf 46731190509587) (lf 3252619) (lf 46731190509587) (lf 46731190509587)) (lf 97318524526761) (lf 6241755211) (lf 62129856897103)) (node (node (lf 1286173) (lf 15704580202) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 1745044) (lf 25233924152)) (node (node (lf 1351717) (lf 123157382692916) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 123710025113761) (lf 3449251))) (node (node (node (lf 1368199) (lf 3162439) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 138553766936676) (lf 1417261) (lf 1417261)) (lf 8412670170696942895236) (lf 131407411765419)) (node (node (lf 6641530511650192507012) (lf 1105925) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959857203) (lf 7449747535) (lf 131407411994831)) (node (node (lf 2214846491) (lf 14362001425) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 8120967255) (lf 140754468831420)) (node (node (lf 125906229436579) (lf 128655343566906) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866527) (lf 7181459523) (lf 3260687))) (node (node (node (lf 1679533) (lf 3514795) (lf 1679533) (lf 1679533)) (node (lf 12684992677) (lf 17047715964) (lf 12684992677) (lf 12684992677)) (lf 8486430125394151096454) (lf 62129722662957)) (node (node (lf 963853893275631750) (lf 1785861) (lf 963853893275631750) (lf 963853893275631750)) (lf 103915996881045) (lf 62128917192781) (lf 132507192107217)) (node (node (lf 8191210140627843104918) (lf 116558433779736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 14899962058) (lf 141304359002305)) (node (node (lf 6912532515) (lf 116561655005256) (lf 6912532515) (lf 6912532515)) (lf 141300197744829) (lf 129757943210148) (lf 3195173))) (node (node (node (lf 1319057) (lf 3309933) (lf 1319057) (lf 1319057)) (lf 16040468655) (lf 1044949476249731208) (lf 132507057823949)) (node (node (lf 828750302635278472) (lf 1187975) (lf 828750302635278472) (lf 828750302635278472)) (lf 4362543145) (lf 5839167571) (lf 8892402629997261095088)) (node (node (lf 8264866511433774596240) (lf 117659019165736) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472891) (lf 140202833862871) (lf 9482770506747171700960)) (node (node (lf 97318121824421) (lf 128657088397396) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545760) (lf 136904835916005) (lf 3211569))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104984289445) (lf 14631485526) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 132506789404841)) (node (node (lf 3422724115) (lf 3342703) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 120410282221763) (lf 139104127590573)) (node (node (lf 102815008792731) (lf 12886007872) (lf 102815008792731) (lf 102815008792731)) (lf 8120639513) (lf 1744981) (lf 811059)) (node (node (lf 2885984291) (lf 128654135607336) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 140202699612375) (lf 9482761497348356702400))) (node (node (node (lf 1122437) (lf 3162431) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 2080986) (lf 129204361732267) (lf 129204361732267)) (lf 117111478853827) (lf 8855486620552901755048)) (node (node (lf 83418980732527781374738436) (lf 3473785) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607919) (lf 7315628109) (lf 13503516619794991923246)) (node (node (lf 4093878293) (lf 16912539772) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 5839052823) (lf 2072701)) (node (node (lf 29140078370853) (lf 136351522422836) (lf 29140078370853) (lf 29140078370853)) (lf 4362592303) (lf 140752589668512) (lf 3211529))) (node (node (node (lf 79791760605864921497911300) (lf 3244363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4094042157) (lf 138553901154406) (lf 4094042157) (lf 4094042157)) (lf 56630151028807) (lf 130857655943338)) (node (node (lf 1677910035) (lf 11274616837) (lf 1677910035) (lf 1677910035)) (lf 417811) (lf 16040730831) (lf 9372026984762366017710)) (node (node (lf 4228112407) (lf 15301640209) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 6510256201) (lf 17249067199)) (node (node (lf 6641602578041397330052) (lf 109964048269376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019321196232862) (lf 59930162274341) (lf 3277077))) (node (node (node (lf 1433735) (lf 3539301) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 44535120453701) (lf 110016382146554406048989228)) (node (node (lf 84626873552489231146975240) (lf 15435874309) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 846777897163456660) (lf 132505178595533) (lf 132507057856721)) (node (node (lf 53330676293657) (lf 126454038577176) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977629) (lf 68725987057749) (lf 141304358772929)) (node (node (lf 127005338443943) (lf 126457259802696) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744801) (lf 1612349146651181126) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 128657222615126) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 136905372803301)) (node (node (lf 5570256915) (lf 3457393) (lf 5570256915) (lf 5570256915)) (lf 62126769446959) (lf 129206509461699) (lf 9298240007368015970476)) (node (node (lf 120409073885339) (lf 1785863) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 51132995624981) (lf 2040039)) (node (node (lf 3422871587) (lf 17047027752) (lf 3422871587) (lf 3422871587)) (lf 139101174472877) (lf 140202699579599) (lf 3219847))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 102816082649251) (lf 136354475212896) (lf 102816082649251) (lf 102816082649251)) (lf 125908377182403) (lf 1925227)) (node (node (lf 99516339626131) (lf 3375485) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607913) (lf 14027432133) (lf 132507192090799)) (node (node (lf 10537361557) (lf 11274616849) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 14430036119) (lf 208915598639164)) (node (node (lf 88253503491431971867082756) (lf 109963645616186) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11732417495893935505438) (lf 6913040483) (lf 3244301))) (node (node (node (lf 7379454313395251101828) (lf 3211601) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686315) (lf 138554169589866) (lf 11879686315) (lf 11879686315)) (lf 98530627489893313900199942) (lf 62129722712109)) (node (node (lf 5838659603) (lf 12483338298) (lf 5838659603) (lf 5838659603)) (lf 33538661834789) (lf 14966972615) (lf 1974385)) (node (node (lf 14966595743) (lf 16912449553) (lf 14966595743) (lf 14966595743)) (lf 104466155389082) (lf 5704851481) (lf 17114718399)) (node (node (lf 8412526040113757855876) (lf 125357211287616) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 96716463925156082222497824) (lf 13134568224772871192612) (lf 3162395))) (node (node (node (lf 1695919) (lf 3457383) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 114912455598217) (lf 132507057873069)) (node (node (lf 101715631349909) (lf 16107217008) (lf 101715631349909) (lf 101715631349909)) (lf 1396146674166186006) (lf 123709085556937) (lf 132507057660081)) (node (node (lf 123705863954585) (lf 138548666662936) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810925) (lf 68725718556701) (lf 141304224686305)) (node (node (lf 1035923583015338118) (lf 138551887888456) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115557105825) (lf 16040927463) (lf 3457321)))) (node (node (node (node (lf 1597587) (lf 3473719) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123400) (lf 17047404630) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 136904835899561)) (node (node (lf 84672462880915) (lf 3424627) (lf 84672462880915) (lf 84672462880915)) (lf 91880723694654925561987088) (lf 1053955576194228418) (lf 62129856929895)) (node (node (lf 120409073868947) (lf 15301927012) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023593) (lf 51132995510293) (lf 1892567)) (node (node (lf 11476967587) (lf 116560312827956) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 9371950412022486253726) (lf 3326211))) (node (node (node (lf 581639) (lf 3178821) (lf 581639) (lf 581639)) (node (lf 837765199746654370) (lf 128658162139236) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377247941) (lf 13355929156955920744490)) (node (node (lf 117108525703317) (lf 3473789) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497287824) (lf 1695823) (lf 140203907735759)) (node (node (lf 12684861589) (lf 12885426193) (lf 12684861589) (lf 12684861589)) (lf 1116998273120665752) (lf 8120885333) (lf 17181941996)) (node (node (lf 125905424130211) (lf 123157785346106) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117039) (lf 7181492323) (lf 3162383))) (node (node (node (lf 9887797121271134814212) (lf 3277149) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686309) (lf 17047617648) (lf 11879686309) (lf 11879686309)) (lf 118211393167559) (lf 68726792478765)) (node (node (lf 118207768879251) (lf 14228168788) (lf 118207768879251) (lf 118207768879251)) (lf 11363464594523139899412) (lf 1712209) (lf 1657386792662171696)) (node (node (lf 12819095703) (lf 102264782405656) (lf 12819095703) (lf 12819095703)) (lf 35738222026781) (lf 8120967193) (lf 141304359002361)) (node (node (lf 56628003282983) (lf 136352327729216) (lf 56628003282983) (lf 56628003282983)) (lf 11806208974138999439392) (lf 128108474179749) (lf 3211553))) (node (node (node (lf 401425) (lf 3441003) (lf 401425) (lf 401425)) (lf 11879702699) (lf 8560226109437932765320) (lf 139104127639757)) (node (node (lf 720660063086346376) (lf 2080773) (lf 720660063086346376) (lf 720660063086346376)) (lf 3825639465) (lf 8265082710607389065360) (lf 141303419117745)) (node (node (lf 123708011454621) (lf 105564391079976) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187765) (lf 140202833862875) (lf 141303956250817)) (node (node (lf 10920724715757726105608) (lf 123159530176596) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197630113) (lf 16040911015) (lf 3260715)))) (node (node (node (node (lf 73733) (lf 3440955) (lf 73733) (lf 73733)) (node (lf 10994520702001000833058) (lf 15705260138) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042054213) (lf 132506789159081)) (node (node (lf 46732801122323) (lf 3375481) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783085) (lf 5436448837) (lf 62129856897071)) (node (node (lf 2214830107) (lf 16107233392) (lf 2214830107) (lf 2214830107)) (lf 106115288703129) (lf 14295793812) (lf 17249018089)) (node (node (lf 24741763391523) (lf 125356405981236) (lf 24741763391523) (lf 24741763391523)) (lf 9298023808193998979228) (lf 141302345490593) (lf 3482023))) (node (node (node (lf 1630343) (lf 3211591) (lf 1630343) (lf 1630343)) (node (lf 3288703019) (lf 17047519332) (lf 3288703019) (lf 3288703019)) (lf 8412670172895966150788) (lf 130857723322570)) (node (node (lf 7822122132367603810436) (lf 1089543) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187619) (lf 7449731147) (lf 131407411994799)) (node (node (lf 2214846487) (lf 14362484822) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 6510272537) (lf 16980476092)) (node (node (lf 99517413531813) (lf 131953878499386) (lf 99517413531813) (lf 99517413531813)) (lf 864796144299262110) (lf 7181459491) (lf 3293455))) (node (node (node (lf 918828892453732484) (lf 3375461) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 8486466154191170060422) (lf 68727060930637)) (node (node (lf 963857191877664902) (lf 1785989) (lf 963857191877664902) (lf 963857191877664902)) (lf 103366442524836) (lf 62128917192777) (lf 141303419363561)) (node (node (lf 1318945) (lf 117657945423896) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 14899962010) (lf 141304358969569)) (node (node (lf 6912598055) (lf 117661166649416) (lf 6912598055) (lf 6912598055)) (lf 106115691389105) (lf 127558718357668) (lf 3227941))) (node (node (node (lf 1450129) (lf 3342701) (lf 1450129) (lf 1450129)) (lf 11745452199) (lf 1663051) (lf 132507057823917)) (node (node (lf 828750302635262088) (lf 10201653272) (lf 828750302635262088) (lf 828750302635262088)) (lf 4362543129) (lf 5704933443) (lf 9445818464107209818288)) (node (node (lf 8265006124671624773776) (lf 14631108648) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399665325) (lf 123710025162911) (lf 9482770506747171700928)) (node (node (lf 128104447402149) (lf 131955623329876) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595480224) (lf 128108608659657) (lf 3244337))))))
set_option maxRecDepth 524288 in
private def p2449879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbba609c1dd0b7617a2608c4ef0b4920a634e869f00c620a41d74c0f89161572606c2350691302e15789fe981310a42ed4c05980a2812603c37707f9301638a89f298070524096817c980328044f98a5f0a8a25745ffc04916892ff62a089dc97f727cc2a2895c97f30d443964bf78cb22fc25cfc6d510d32e7c4344bf586ee0dec0614bf38ef613d43804aef86ee2bba5f8c6d717df1cb43f5888a97db10cc2ed4b1b869e0d240988a988d1719fc58d46898d120174345483d915620f25f5c05b00b21a325f4c73b0787157c2ae826102622adc02f43c1878601ac1e04be7850608e25f2cab105a12f8e02d805d072d2f8626f86970c9a1b525efc71d15c217aa5eec9bd06b2274a564cac9005a177a5edc2fd17b30b0c5ebc3a305d5225644a870a961700f45854bd5854a1ae43804bd3922201c25e5c1ab17962e3a5e8c92300e12f3e386871514252f362d785b114811ede45587b697972b941684bc98822125a596c5e7165a17225e3c029026e21725e2c029005a14825e1c1370a392f0615e82d0977f19443954bbd852a1b6a5ddc5af17552156452885490c722944314bb9916a20541764819906a20625dbc5af0cb22d4a5dac891111d2ece3258b7a955f0bb455782ea8f771eec0314bb18bf6176a5d7c64d0e5524fe49f894495832b0431a4bad8132147a5d5c6590b9124fe38a853d127d2ea61af872e974f0c3438e4ba58e9a18fa451c71d0cb2228a5d1c5af16c92e8645c880f05a12e7e45d8888973b1b2c31f4b9b91461c725ccc72f16072c0c45a4b978d2e16dc2f34b9585760b425c0c44317012d9e04c8b66972702cc1724b91866602e419b4b8f83562b425c6c5fd0d952e2e32485c89713028c16a4b8783b217a2578c1d90e1617a45788894902b229440a486d914a21b2569c1ab05a22b945694b8583562b6a5c1c2950dad2e0634a85e696ff0d4439f4b7d9566172a5bdc5b10b952de624b856496ef1d6439c48338eb21cda3d0c7a110652dd616182ec94df29bc4314b7389be1b525b8c4490bd5107620e85c896df032c5b6c3a305d92dae3b7873696d31dbc3a04b67882e14825b2c1d90bd52d8e328872c96c31da439b4b5f8b622d7632585c88f1b22b43c647b98f72018a5adc249048a0f5a5acc2bb05d92d5e3288a7696ab0d4c1e94a71861a0af41a982d08f571eac02b48a394e2228a5a9c41f0b911e2e2bb89428f131e2c3c44b5186d21cba5a7c0a305a52d2e2e48a7110c52116455884487371044255843e87330e6c02c83988ee31dc45a54aeb87222baa5a6c6850e6d2d260bb85a68d0f1cdc342868716912d2e39b86830d022d2602f83910e752d1e35b84eb0e012d16194817901f92d0e1c682e0968315ec2d14b3f914e1c7259ec70304fa1be259dc1e304291e6e403879b1673228438e4b37886a148a59ac37d0e752cce1c1873a966302e428e4b2f852a07ea596cad510bd20a63de888310512cae2db8b298892179a593c31d15f52bb618e8aec964b0ddc16f47c1863a0abc1fc479980c61e643e04b2386be0cfa590c8e7162e238a58fc3830e7d2c7608b834e963719f402f4b19871a1cea3f8c7a10fe12c5e012802315b52c5621a85da90bb1a0442e4b1394de2022588c5af0bcd2c3e2d785ea961b21843f64b0b850a01c2411cb09105d0dd6411837495d32ba438e4b099166201a430c8b310c12176341805e8f9b21743e64b078862146a582c811117620b23cec79d11451f3e45587ce96071e74451871c9603056c1e24aff86a21cea57ec65915a12bee157840095f3229c43785e88fdf0d64397479f8f3e1fba57bc70b100a22ec4494af58d0e017a579c8a10fd722cc45847a390221e8c3f54af18f3621aa3f5c7eb03ed2bbe0e182de95db0abc201480f8f42203a575c38f00bd2ba645088b3100e0b52573c5cd15cb21944054ae38cb2238a570cad5113d2b7e45188a511192b7622385e695b716bc2e647e7913a1f9a40dc7a310352b66011802105a9210644e884095632ac440347f78fa6220c3fb4ad7857a0d7c1684ad5917621a2569c41f0b992b462d785ca959f02cc28e4acd84ca087a41bc845115620da565c5df0bba12cc33f805e9593177c2ee84b308712b1e11a8646958b16c43258634958716c43288632958322bc439c8bb10e52afe256825500bd2af62568562957713342ae4ab98aba2ade2568736956b1c5452f4ab390c22ac645988a0955f03440678aac902f205c437c89110dd2ab60ee81df14eb29d40034aab833a1782554c34b02b6157a553c1170abd21963cf8864954b032c1764aa38c7e134c2ae4aa18b1a162c0384a9f8f36201c1694a8b800e06b45454a9d87760d3a54dc3870ced2a66320864704c212b402f4a97850a066a54ac19d03352a4e36186c100e11ee63dc87ad80ae1e3e3c787ac95231a5c2f447898f12001a547c4930c892a360038a8b80ae1e2445587aa95130bac543c89f150b22ec4084a8384aa0d22540c42b0a3519de33c867700bd29fe2488a7d8b16157253dc377069529e632c8a7786d21cb253ac0630f1a22b43dc4a738f72018a538c72b14df1e7445a4a6d882218fa535c0b90a3d29a652f851b086a299e5338a090aa6277a533c53d0a82278a532c2fb0602264a531ca0b0a7a28a252fca5f14c227cc29e89f694c3152429b8a0894bf28045098533145d) (ReplayFast.packedGroup 6 0x23ca03dc15901c1013603d804c9213193432c8a36920f28a42ab8964920b032c4b048fd91fa28242a28962920726d4396835f1335240603f825b11ff093c32048fd8a7a155c4af48fb913a14f445948f5882210ac46b48d1802a2342479ca2f142614fc4b648ef933a266429e89a691d70d7c32c88d316261cb2474c05b023123962d788e183b2237e41085eb11b714a417748d78c7e230c34948c1832e2302469c1ab15ad234605988cf85c60b8412e81c8919b0af418481ab05a123261d182fd07a123162498414918718fc12a8646918309440e348bf85860e8c17e81d905d622f658283d0917706a4568401b91de006a459c8db11fd22b646b88fc9157234447d48a591ea22f244ec8e11175226e47988b2913323e4456489791d622aa44ac8d31149224e466889c9107231444d485b91d22262424c8e5112d20ae464889480e7233c449407191be220a027c8c310b500e64608848804f009c01c402f917e00ba00ec01d105500ae0158c24809b009c027404b804e012a023c027009900c60398030808b01cc023403180620112023c031008d004e009807080230044038400f801e01c200dc91f003523fe486801a91fb242c00d48fb920e006a45ec927003522ee489801a9167248c00d48ad9256006a455c91d00352296484801a913b240c00d489b91fe006a44cc91b0035225e48b801a912b240400d4893920a006a441c9110035216e47e801a909323ec00d406780ce006a032c065003500fe01f801a807b00f400d40398072006a017c02f003520ae45e801a80d301a400d403b8076006a02bc82b00ad001e41580068fc720ac3f147e990561fa2031c85b00c51e5642d87949087216c424483590b6210a3d8c8830f611e5e44187968f27220c3c94801910620023c8c89d0f211f7e44e87de8f9322743e447c5913a1f123d4c89d0f511f7645687dc8f8722b43e148279156209a3f9c8ab0fe51efe45287be904322cc44a481d916620723dec8bb0f79064e45d81928fb720d4410470b91361c2a3dfc8970e151ef6449870a8f6b226438541938fb6064a031c7bf00c51ec63de806280af1ed402b47af8f5e015a3cbc7b100ad001e3cb80068f2b1e5400347938f26001a3c8c791000d2cb62d78b2c955b00d45564a698e3629a25efc5af17bd317e34b8b2a98bb0cbc61540d3865e3062019c03301a50a6e03b829a853301dc14c416980ea05a2053c021014d0a5e03b8296835f008c0d741b1804606c20f0c03503c1113e01b844e8847009421144e180f21382022c01f0089011e00f8046984b09446124aef86422c9227dc31d15dd118e01f846288bf00fc22f4461807e118222ec03f08b910f6016843c809f00e402744f7810213da27cc08109f50ace04084f8817b00a405e40c18052030205fc029017d030e01480c280ff01fc15942b180fe0ac215bc07f056d0ae603f82b882f701f40bd418180fa0602025c0390095013601c804c959b08fc566417d80fa05f206dc03b01b5037e01d80de81bb00ec06e41ed807a07b2070c03b01c110e60168438856b01fc15a41cf8056073a0bfc07d02fd07ae01e81ea83df00f40f7443f805a10fa21dc02d087511060168440839b00ac0e641c9805607220e5c02b0395071e01581c6980701f46014c278052309a5e4c4ab17910e6e016839a98b719cc2ee4c5982ce0c2c1e94c5780ba0e7a62ac4910ab9314e38b8a5e98a3138c23a4c4f892216142ae4c4d8eee18743924c4b8a762772624c1790b59311e248863e987730ec4ee4c4189221af431f4c3f8ce21cfa61ac04908f5305624884d48e7b1cf41da8a0491230be45524879912221e2605c04901fd202645288089543228443ac8b310e92a4e09683fc927710cc2f148b191622282447c15506952046336866f00bd201e11683488f6f1edc031476184aa08e239eca05184228043b089dd188230d46108a010ec230fc4cb82fb0e3a2284453889f1166224445d8807111e204462489f70e2a27cc60a828d05460aa460582bb15421b6436b84d70c921cf4324890b1276235c32c864d13f227f4623817100e22a4c2c08754988f0ff41a8837b05a2017c0ce8c471526160c2d44c158576242c49d88d707f610041a8817905a22574026819d019630541074c49984228043b0855313b9311e31f84ab0bc130fe6108a01186a1d844ee837707fa154c4fb8179187d31162b583710e5d310e13a827305d531061948c3f8ab2257261ec12905a530d661a8a048f67015c42d87b2987715044f94c35984228043b089dd0ece30d261cc64d0e5930de4ee8c358aa627da619c32b0e4930c637d84b10e012fbe5f786d4985f10342f34c0582ee0ffa3c6c78d000d1d863b0832b14020ca44ae854518091e3e14b80570f1e1ff2614c05708461ebc41dc89d10753006134826705d52fd604c82d28ec330145fa895d0ec230a241cc8ad10711d863b08c2a97eb1d84602852518562fd2550c90b12761a54550875497eb012446b8a5f17ea300239ec73d140530b60bc8a5e98571884392473d86fa1cf2614c54514012fd60bc80ff17ea0ff2613c093025e030a612c1970399308e02480f498431c345024c1f897a1b6a60ec44308f5306e0cc83489833012407e4aa1954227d23b0c761140922c645988b10e592fd60488bf48ec330142928761182f1d9c52f4c1583a2)) (q (ReplayFast.packedGroup 6 0x36a60a485a484db09b40c6821e9b4f0d2c1a682810ec136960e185dc9b470da418481ab1b3936865c18d9f90c2222a429c72d0e560db41b584a110a5367643188091b37172c6ccc70705a1365e0a7817a9b2b126c2114d539aa617226c9c1c30cea19cc16f82e3026e017a4a2c9450022003c44e4a8b834a2a2a6c8c36f0cca1cb26c7c5b5057e20826c6c4690da9362e43486d69b130c7c5924d8782a2036a6c2c2ed04e20bba6c1ca5114922a462db8a909b0317542eb84b49aff0044009803a9afb153c4f64cb7862232da5a0c4ed168135ee2ac8543142535e62ac89dc9aef105c28d4d75886e2ec26b9c4f30b592dae33d8b6a9adb05dc6b64d718e3a2284658cb09196135be15686fe9adb0ffc37785ac9ad715cc1e14d698ede1cea6b3cab105a509060c38241044135960c581b09ac71de45a74d618b3233d26afc6590da9357629b8a109ab71f6c45c4d598e3a288a5a7c1790b4d0c2e1858b4e9aaf09841cb4bb383562eca6aac53712f5354e43287b49aa306ac0fb4d2380f2348a57ac68515e9353e2a089e09a9b04cc2d64bfd8ab225a23d2c53717f900c63db87a50061352e2db88209a9314dc4ff4cdf8ae6169a429c4e100ae214a1aec2bd06ba337a6a3c537139132861a98ca09a8b321c38e4b85970a26aa6a1c3611a821eac2b4865f0e5535062b58d3f86c61cba1b0c3611a7b19843964d3b84961cb21eac31502ce0f5269cc1d91901347668e86409a5b146c67bc411095610ea5c2c98f170a0bdc67b4cfd8a8e28ca67bc98f19ee296c67e8a3f0356234c405880f10ca22e45d48a330ace281428d841715b634063878a4899fb263c67b8a5b146633f440788b91752159c5028c991a0133f64c78cf714b628cc69c898f19ee296c56b819d19fa33fe4f88cff146533f630a84350bbd33de51983110a9233f25c2ca33170a29746968cf71a73334c5024cf7931e1db44ed876914ae0a541a98cf7161220bc4644cf7931e1db44ed830906a633da696ca3314b634b469bc549140934d62de879099f733ec5194d33886a34c62a989f09a5b34b452d4d2f8b5e2922696c98f06221c744508a33057a154c4f88d2d193228fa696cb09035632bc16a4d2b816e1472675c557146506460c88cea9a5312ac2b14d278bba178430a84389a4b0c3c5a74b1396260b4a148c2910cc21b5a691c0770db120fe41f844e992f0d4c64b4d219746158a68acd150ab9347e3e280a69a3b23042ee4d1b8fe6088268cc35318b1345e2af8d130a3934560aa85629a2704bc04980bc9a23076438e8a871901343e15e835d1879343610d8640970b2e144d54d0b86c21cb4121833c9177199445d4a8983b22a2438e4d09895213da683c35902ce0f4a499c933001e004c00888929a0b14f450b4d038ace27d25c2c98f05ee2e1266ac14301160412656c51d14092e1666a8a33195a28144c78cfd14b60d7c67b880b10ca28145c28d0193e233fe388853b142d2e1628d841719321c3c51f8b85149133f61af8cb7147e281467dc55319f332644f84cf7857a32c267ac5710f2e215a679c1290f371e6c1694cf1802220aa677c011113533b600180a699d718c41104ce98a3a2802488cc991221339e0d08a8c99cb10bc28d4ce38fa6041266accd5146533863d987f90441337e05282d699bb027c0824cdb90de1ed2655c7370e7632ac1e14cad995a28ca66cc7ed03e932b666a8cac99af13f450b4cd58a92296c669c53319a31c4450b427384d609cc0fa4ccf867e04042af4ccd883e17423fbc1050fee0882411c82305a5332e115864082c70d4c0b183d2999313f43df4cc7857a0d74662c0a505a5330e009800f0079330602181f8997f02140824cbd8bb2148265dc6750bc132e62fd85dc89bb196c26e86d4996f06ac3cd8bc0996b2184659c1ab0ba132ae1c88aeb156e12cc2b18cab0a4132c61698caf81321472656ca2714ba0ce44a98bc514090f0e39d83c30e6d2fa62658bc8978b1cec39b8261178a2fa428e813700be2adc2b18cab81262e8a1adc311057a0d6a288c2d50e0a14442e64ca989fe14043c44ca78356218458485cd16ce0b52652cbc50ee1328e2ef85db04be071a650c29507a10d6e1ad8c9f834e0b4264ec2950db1326e33887369897312c4fb853513c5312e2998c4a993310d428d4c97852a0c241e84c95865a1c92649c105014e1f143e84c9186221c72647c5b110412f4e1d189da9287250c5e94c8d852a22fa35dc5af0b62287435d8a1e99171cdc39d83910ced211e3c888469913283c35d8a0c990f321c18b830d12e5321e4bb83111325321638e8c83860a0bec4b948cd86a62332640c2c305d531fe113864298fb1314267847a98f70e8c1ac83d098f308d458d4c7781760e2c1704c75860e0c144aa4c73829e05f2638c68b00be10dc2f04c6f85060a1c0cd4c6d846a20443204c6b902218fa634c06f0996191c461823698cf056406f4c65899e118a495c92b18c729443288a3e98c3294452b8a49184b1a5c3194ba382aa0462495ca51123e28fa493cbcd0ca21722491c8971092247e2d885c8921324245258651147115564b88a330aaa27c248eca3f131e2e8c524491b89a61b2c0358594922f01a4032859492271b7c372863e921b2434488c9110aa615644b1491193c6155c4ad490d945e25b42aa89ec921710c423a48f391fa) (ReplayFast.packedGroup 6 0x16ce1fe83f90de61df220cc4190b6617326f8c4ed0df137be269863e9bdb1fac41748b191621c726f5c1710b4909c61388dea831f063c0c282d09bd7099c1e847ff858e140628088208fcf1f9c3ff4de9822a157a64fc38305c90d961b28c9e9bcf0eec1a44de586ca0b4412283d09bc714f444d4de18ace2ea26efc7df0361339e14483c4953b08cc54e4cc585760bd41d480d105d9069e0d38ce686cf0d9c6624b5585ea0e8c5aa414b82960382399c6590e6537763bb861b0e492c4e589872c9bb7198c65984a50e5534f61b78d3c91f315b43954009801223e26ecc55711050f6617183d905c912fe25f8dcf88121202412c81905dd0dce1ed873a80530f842d3400d8e2a23ea005c797104a0dca004c00d001600240148715116500b62c6855c8053003400580090e1a226c0168029001a002c00485371b9d375e38e87bd113d2be60ec830515f21c726eac37706912bc634b85b715e1058e1d281629ba70a3c62186d69ba31dcc39d4dcf8a3e22b26e6c2330c81372e28688208a2f145c16a450b862206ac2d885cb10be219c3de880f0a160b526e2c1ab16fb2df438e4dc18b6616d43c44dbf852a07646c585e89b730a540fa48c9852a23226dbc65900352a36210841b151936d63de88ae9b63132c2b14d85829e05fa5bdc1ad16f5347633a867300bd316e1938bb981720b82573c05b00b21a4253ac61b08f91ce6225844d14e901161c9839500bd00c63878a490e22285c39082f305761ce420b8045177225c4197898f03b22b9c50284fd006228fc64d8a510b6e1cdc33d8a5719b6360a5e2c86b0bd52ee602287390e22285c3908db515cf254c47c8405144d22fe40c870a880b2f1439d81658e6e0e141c384b300bd011639c8711142e1c8c0228a3f02ca19242ee840512e22b9c4b882cd12a623e419881b7038214e45028437085e017c44c87ed81621472202c045147e1c8c0b286490bba067452e82bb059a1c3c52482f3065e0cb44c788c113b607641b482d1100a2a1417583a1074627141a7834903f309746db4165808a28fc52e82bb0e1e29243888a170e460bcc4a98951125223e447b816514ae2ee43f68813105e21ac4458d1d065e0cb44c789db03b20da414a82ef05d6360c45f81f50dae07e41eb80c5019e03441d083a7138a06740d086950d3a01040af8b1b0bba316c63c8a7301ee09543c6805f080a02a444c4d1d808a28fc39c8711142e25c44068d849773011451f8a5d0e720aec3888a1705e634744b88bb913b62b9e5738d8593e210d46da4bb9977236d268ec7eb14ba0cb453b89da9963043c2b14165808a28fc52e82bb059a1c3c5248711142e1c8c179816513e2112457389db101a0cbc4c781d9196221ac5dc8535140932c62f685eb0d2a16dc52886691a392ee61b48cb095cf1c4450b832d101b150c4b847cd8a7225c20b2c7110e72011451f8435140a10a438787230e4205923d3c7bf03ef22d43964165942e14e44b88533146613d42d685a301e6319423d404594ba1ce420b82bb0e1e29243888a1705e616bc018832b065e276c4b883691b620b4c4058865008a1722050c4f508f5011652e816505e61c3c3888a170e72105c018832b13b60cbc4b880cb05760da43d38db105a620145428d85161220bc0d681f112a223dc33181f7008a150c4f8404585e61c3c3888a170e72105c01881f108ca011405041658cb22ee2073c40f08c50286179870f0e22285c39c841700620cac4ed832f12e2032c15d836905a6201454282ed0752361440687cd0e461c844a8892911ee0284073815f02ce28cc57386490cb2198c52b87ad02ca12dc5394ae78e422ee452b87a989ea16b23d3ca5d13b60da452485af082e0aec1798ae705a1059650b82f301ce059c29c8a33140a13d4213870308c6082423d40a18142059407341f786d21e9c3d487ad0ffe059414c83d6806329242d785c105762544494898f03b206ac56d885f10ce2b5454287f1123a17a417781f70892113462180d1019600c239cc2bb059a1c3c52487230e420bcc39c8a5d1b7e0cbc196898f13b607646e0836905a2202c402879f10de2a1417583a1074627146dc8a3f0b5e2f2c324865903ea17a452b828d0d2a1bea6dcc5df194606ec4608349069e36de098839e8e731c3c5248711142e1c8c39082f31b6e263c6e08dc5138a1ce46dc873a9b93032c4b84db98c92076415d895311f20d441688bcb100a28fc5428af505d60e445e94739931e370452481d905761ce42ed835105a2202c3cf886f03ee36e448e4dc58e42371439b4dc7946614cc5024dc59b6e263c15d870f14920bcc4a988f90c9237141a8838717962bd451f4dc58e421cea6dbc711142e0cbc6db4dc1833a06ac6e04db79b6e25c26e1c2ed153f2a7c4094dc18bbe28fa6dfc9710e2236dc50b4dbd8a3628126ddc34b069e094c1cf4db988861124020847913e136ce1a58253069d2ee63878a490e22285c179895112522ee46d7898f06560cbc4ed89710b5e0aec1b48db30b92105c6dbc51b1b6b14e45024db390ce203c1698db18132028c6564daf857616bc5c78bcb03b2217c1b48ad5150a17a417782eb028e20a25dcc70f14922ee44d58321064a36b64ed898f1b570d646464bb985861c3c5248711142e0bcc1af8bcb131e0cac19789db12e20e8c53c80cb17712b7e36a8adf0e39))) (q (q (ReplayFast.packedGroup 6 0x3c0e180871c9e032b545428b650e0e0bba77fc3011a361c72718c07d1c6133c6130825f05cd223e6f68e568f8702d418f82e083b71f0c3eb409d909a213c42887b70f5a076c04e87908fe3159c5df437580fa19dc320427380fa004c678424782b6223a093c2f703b216bc0d585cd10be219c56a8a850fe2203c73885eb05d60bbc13981f505a20b542608147048e0f2c09387b706e93bf6322863f050608da77dc07d0022003c00980729df31d3c31f4ef787463bd61808aae9de70a0411b4e1b80fa386c39b4ef180fa1db46454c4d86563132247c019091e08e2777c07d0916017c084855e9d6305447584eed8b4e1bac2d24eeb826605ea774c15b1dc13b9e087834c9dcb08b43204e9b8c3e3a6a771c0491c813b860a9855e9dbf01241074edd843a211a76dc1d903ba06ba76cc36b05260f4276bc1790b55346e45487a1113e2a14450881d0fd60d6416187ef1cae0d84640833f067a129c090864d0f5609c40c68d1a9dab187c3814ed3809211d2768c32f181534262618d089d9f03540324ecd82e2169a765c6c313553b2612782b09d8f01f42ce817710221bfa762c1e50429133e2678b0a9d8709741a44ec18f561fcc10f4a9780fa124c245810f022e017c54b80669d7f11245964ebd8586264275dc2f516d93ae627e8eb79b6a1caa75ac9b9035625d2759c9bf0cb226e2758c0950231341e17f83a31a0d35fe03e800f1afd3abe2d785c89d5b340c50c4eab898612a427c4ea98736157266dccdb172d3a9e09b839e953f2a7c5524ea580fa0044009800f11493a8e2318ea188f211ec257843e9d3f0edc7494e9d8092086274dc049042d3a661438cc29d2f152c4af4cc380fa330a74acd030e55249e317892696f7194c5bd46c780fa04bc02f46c58d8a01bc3634a8b80462a2a39cc0370e7137161888dc49c6f16c471b4df5861237d21b2c30906c935d633e8d7498d3134c6344d9588123652018c70d006106461218190882713242094e03832e380a6c3c0951b0d3a4e03e8011001e004c42d48ab80fa0044007801311552c2e03e8b0a9987004466145e3833a105c2f1483f8d3a20fa748c2c305dd3a3e1b48b9585ea2e52746c3511bf93a2e4608348973f137c34b8b9f18bd3a261af8b1291930d644644e8781720c8c1714e8586be1cb2741c1c312a70c7416f407d92a61c3403e4e8185ee06ac6598ae5178139fe0cb81c89cfb08d4320494d90ca2cfa03ec07d129939ee1d18b749b370c8c05c8c0a927f21845848d9a80fb254c03e893e9b5f19646d74e798e1a23ca134c3d307ae09a414c4e779aee172273ac4270a3539ce15d82ee9697159c5a545b58b6a06142e54e2b9c561a9a3d1c7a305dd224615d88909ce316bc2f44e6f839e066a736c6510b622d8c2e58351033a0b7a735c3170e392e8632e87aa8f170bf40d582bb06d22e8453b441388261172040c66b0e6d01f64a9807d01021e2c2d24e69824a0f4a5fac51d05762fd2733c36905760b4a732c12919e923d621788f49cc708dc36586409cc30db472fc56f0e5d397618082f0880b0a3c2024e5b8cc20a4c36b4e598afa1692597c1bd05c90c560218315165d395e1ac872c9cab02fc1724e5389261572728c75b0e75393e32486d30e7e0d441e84e4d822e0d32725c6510b9539262b98942969719645a54e47822e158a722cbe10ace222c3f58bae9c872acc5a94e4181fe03f404880e09c7f06ac2e6870705a938f623d80e708f938ee23184130c7d38e615786fa9c6f192c31948db8e12236a71ac2350c8938b617182df026e38b2719c2df1c630dfc1c0805e9c5f0b8c16f85dd0bbe04dc2598e2d84c2017a715c799110d2a5e31c825f152e2c6a714c2330d861902713c23306920a243204e25869a156c3224e238e561cbc32f83630f55388619283270095387e089855e9c3b1cec39b838710b9386e33b83950e75386629085d905c9385e27a85a2883b198c20e4e1589ea1dec2d64e13804a008c2e84e1180ae21fc3334e0f8b863662706c71d15662d7a705c0b30176046a6d8cdb10abd24b649680110026003c4414d3985760bd417547b9941a34e44d9440585261ee2004c009080905960048164808b00240224d7f801235fa57ac00915e934760048d1c9ad700246b54d938012364a1e1c0090785330e0048cc2995700246554c71801231c2645c009191531b60048c6c98f3002463c40678012019a48bc009122d31ae0048c6a80cb0024032403b801200ea034c00900d100f6004803c807f002401f468b80121a2a58dc00916352046004881090bb002442e468780121a1a575c00915d51dc60048770957f002455f4acb80122b2a02fc00900bd2a660048a988cef002433b4a9b80122a6a6d7c2f71b5d30a63f588210e56311420585690ace30a2704c4b30875125625584949c0f096415a4e0582620462701c251046d38062a488ac9bff04cc1ff4dfd85f60aec5f2cbe50e391d5e45685491139013e004804f0cee0e5439d8dfd0eae22aa1eac29507aa220a6fec75d11311d5e0048757113619c4424804f0cee192444c83010e3a228443083950e761d6c44e871310b62b440ce82e5016a37623abc009009e19dc1ca88990eae1cea6fcc0091bf137ee3ad87369517108420d8a8a84e7075c13985e89bf31dcc6454df78d7e37326fac353057a2f2a6f9c1710801) (ReplayFast.packedGroup 6 0x11c430f87151f5a3ed63b185a29f5b017c1da817f0a3a2e447208d13037238ca2fac0bd003217d430d860f087917d67d580bd1f5a3efc00c8611087212bc7da85f50dbe168c7e1ca5b1f833e0c5024fbf8c22162c35b8fb50be93eee2d18a5e9f3b285429e8a308be317c452e494f85621e0437f45f194b6263c51f8c631b8a26aa05ec06f1f3a36c41a3870f017a175c100c6171f6502f67ce85f10e1e36c41a1873f021e0d1c1008339002a105c4a78585099615d471a8fb908e21884218851d017a017a7dccbe11f713cb61928f2c9f733eec4f74be197c2295a6cfc32505bd2f8651989f114a229244958d9f17c1253e7ce85f10e1e36c41a1873f021e0d1c10083390032005420b855d090610ec02f871108e2188428e80bd817a06e40938925856e295a093ca3d124a253c523898d13520aec0934fb794ae297415bc9511252263c51f8a491b5e26aa05ec06f00da098c15b83df07ca2bbc72080bc8be33e7410080191f6e18542eb84390be2016c2c285751f7120364068a169f73185430b804d1f713eee50a853b1461203640689f09f6f3e741008019087e0e6c21e84af08d618247dd8fb69f7b2f3451b85b714693eee2ba85851b8d3ee600a8e9700de01b41e2807b15de0cb406180fa9f6707b40cd4dc79b8e285a7cec20100da3ecc2eb8f9d1b6210d421b83470686043c0cd805f0be63e2c13182a90c553e767d58f9c92df2854501853912dd3e767d982011f6a17c42368f9d14bd3ede71a86c509a917c67da85d70402006421c85f5095638d42b086c5068e17c40cd4fb58bae01bc00c855d0abe1c5c24183470872066c30c81ec9f6708046d88fb30ab6130c7da8f9d8b4616941f38f9c9f6b08046d8834706863ecc241810f00be3414037806d0e2e18941e281b30552098a7d9c2010aba3ec62c285751a093ebe45088611255298e5318a3a9a0b28cc6828a5a9f5b0e6c7d6437d8e7e1cdc1be87849f5b15747d5c5851f5315d452f4a298ace28a27d3c2df05ca0c8c05f4fa3941628445af8a0e84031c341004e979d2e3e8c4ae853f13ed3e8e299853912c53a5e5048e9713e508067d185d71f4e36c421a8437068e0d0c08787130c56066c02f820104c53e9e7d185d70b1601bc3898fa70c3207b40cd83470abd3e9e00c8439095615727d2c2bb151117d62eb8019087212ac257856109aa0d1c22f85f503353e8e7d183431b613e8e2c587130c4a188c7548db108620d1c087805f0366098c100819a9f3f3e7c4d34fa194aa27645278a3d061a38327cfc9a51346267c5328e0c9f3b157c1a1873f0e3e1dfa7cdc579029a16927ccc06700ca01a467787171f2f15044594f95821e04dc1a64f939c2e13d43bd851d1dd616927c8caad05d53e3e08787110abe15cc2c4800f128a33bc0078549115a147405b855712593e3602f848b18d53b9e7188ee69f170a141e24f8982a202540704f878ef63b5a7c2ce7115c21c727c1c54914653e062a48537146615cc50b4f7f87560eb45394f7d90ea21aa0ebc1d70d4617a26b9c77b02f20c7c6b98403054e169c2bf857b1eb935ce0bc8d731e6d3d760088f5c9ae71dec6b94cdb8b6e336a7bdcdb11792158a7bcc3511ae13dde6d88563179214827bac6ff0df209dc1278613056111de21284771ee712a420a4f3d80be3cdc79e4ec5836a3b127b8c30d1edf2c0c53c4f6d89ea16aa7b5c6131e0d3da616587bc9ecf06fc1734da19766192c6d04f6586be3a146adcd5b067d3d8e1af8c3884d3059c1b48a7904d13d86151820e9ebf15442a6895a9e530acc2d64d698e6e3ca46b44f5d801e004c44c4f5b8e021be412d82b09eb31f7c3d74f57852a2fc27aac13502f53d4e009800f002222ca15ac217042a095c15a4f5180be10dc28d4f4f84ae01fa7a6caf30fdd3d2e17182e1119e360479b4f49838a38b42f04f4788ae14c27a2c04d01f53bbe2bc8eee9e870a9437e4f4182f203e279fc27900fd3cf605a82e09e771a241314f398de61b941314f3787160e2402f4f358abe1574087848b00bd3cce1b4883107a6057c2d34f31870a201a797c307060225626cbc5ad1b2e168a796c1b505bd3cae39d87371e531a040224f27809611d277fc3a31dfd3c9611880109e472bd439f4f218de2169a78fc37b06f2017a78ec73f1e370e1c78cc38500bd3c5e39d8737070e2bd270ec7591c393c5616f8b9105c93c4e3b78e1c9e2308a41a44f0f85e60b8c6414e21815a147203ec07d1c4138b603e8e2c9c6701f47194e1d80fa3872717c07d1c5d37e603e8df8801301f4004416580fa0592022c07d00892bd603e8af49a3b01f468e4d6b80fa35aa6c9c07d1b250f0e03e83c2995701f46554c7180fa31c2645c07d191531b603e8c6c98f301f463c4c6b80fa31aa008c07d0021003e03e800e802701f4009468b80fa1a2a58dc07d1635204603e8810978f01f45e3485d80fa2172652c07d19491a1e03e868695d701f4575477180fa1dc255fc07d157d2b2e03e8aca809701f4025404780fa011a02fc07d00bd2a6603e8a988cef01f433b4a9b80fa2a6a786c54d14c215444ef895f009205e41948e40849b06b4568824d05a13c2e17181b500753c2609a8bb89baf0af41868dd69c9716c472541cd84ba0732677c07d002633ba5e8c07d0b1616345e84f0780fa070c6d285df096638b2782c537142d)) (q (ReplayFast.packedGroup 6 0x3f92831cbc9082201a2830ca1713e2150452d4be197c22972076c0ed0a39411651989f1207b154c52d4eb59d6a2642804c2fb13553fce75f8a4899fb248c7bd44f788da12bc27b4a0981ea3dec0a98923a082147207ad03d073640247f9839b1fde02f420b892320c203d47548a09002615d4387904519f9282620b904708790f7e2a38a0881eb02f481e8ff320c2248c1cd8fef2062105c30d861d0c0610f4220804d002601742b1855d0b0a134c0e4871f0dfe0ac41f28aef07be3e2461380f51e014186491839b1fde15747d58f5ca0bf22b482ec89b20b714dc7a9492387363fbc20b8a7d0026003c752843d115a225c42487150ca23d4c491885f15aa14dc677861b0c12188400d82731d26415e0ec8a909fe740f41cd80bd05120ec41dd828104f6158c2ae81170686043c033873f1fe5402e53282f513ad3fd62a48a5a9fe740c420b8ff3084a017c131819d1fea411c8054ff58c36181430f8ff49fe73fcc82b900b0e1e41665288a57206a285c52489f110be2b5462f50578ae633f27f9c6ff0e3e1e042b98ff314b6415418089c8a0ab14dc2a689de9fe73fcc81a503da07a0e6c7f783c7073629f4474c8e90ac541262a489b691d3004c00788e9087d40f681e83dd2091414e1ed85aca0930e6c2ae903d20920f02828ce050e7d413e50b904d8a6e296a825c1311d612d7e51f8a5116be295a824c74b0e6d40f6035839b0ac640cc2ae8417207a1d447fc90478c1241163108ff0a087296c80d89aaa083024c7f4503f858613f4578503d80d640cc13d828920621bfc3a5861b1ff12d7651e8a4f16ba2952484c9090e5940ee5378e5699fb281467e89f0a073280c2a48a30a06f280c29b8a14a06b24ac52e5033887a110400b88e8a06311b42578440a04f12bc37f50218a6e27f27cdc05b00ba0e7254ac46b081e10f205ec0bd1dd200447cd90211ffe2a52810c5d720252a567cd80bd152a3ba400883bb1ef60d0c39f810f06720ec413d82810512105c810870f204e40ae815861d205a2972817c9cf06d2267a816ca3f1356295c4ed892b14de29e2815c127205328fc4d5898f1492276c63182bb05ee0da45e550278e1e006438f90231e5a189c218805f204b06e413150238c361bfc257843aa0433e6c54a8f7b06861cfc05e8bc90aba043c774801107760ec413d82810512006420b902114b6408c59890251fe2188c218805f0366098a812d0250c3e3f1a812ca5b087612bc37f87810ae64052811ca5d1e5e3fcc49550219f3602f4774801107763dec1a1873f0762105c80586071f5f3ebc52d4f9b817a3ba47cd8010a03f27bc80ec5411429406e51f8a5114ae0bec70650199466405e2ab8970a02b27c4808c541142d3f86484901114793e6e7ff806b152a00547f08f7a952b02f400c8f9b152a175c7379013002204540ad85611792122c11a84390c8217fc30886caa0270a147fec22f033539be1dd83bd00212a567cd80bd0032105c21f839b087a017471a855d02b60044585822f07763ff454a86210c363fc458f8e6ea023293c3258a54952b056c00883bb076208bc5858a94a01f284c29c896ca01b3cbc38e500ba00e296a804c73f0686158a54ace3514b62a5430f9007947e29444ed8a570602383254ace35152a3fd27d7ca5d1f5e3fb27fec6091ff13fc64c78a5d1492294452b892b03b2217c56a8a909fdb263c73589da9f3702f47f8846d08d63ff42eb86151fda2f247ff80111f36056c7ff801102ae14c452f5001938226c42a889569fff0a2414086409fdb3fb4800815b1ffd40164c78a5b13560c444c78a491512296a801c5770b0e297a800c56102123ffe0088b0b0502066a7fec019087e0e6c02d8fec9ff7263c52e8a3f1492271452889db14ae0a5434b835917ed3fe67c08a5a9fef1dec37f4f819f0228127facfbd147e173443288a7131e276c7358a5a9fe72194453871d14b53fc600c843900b612ac7f6cfed1fdf056c0a985609fdb005408c85629fd72e144e24fe9825e04627f3cb85135e26cc29d89b69fcb299c4f68a130a7628ba7e6c1b503352dc650b8a4916e227c205ecfcd017a01b400a8db11fc30464097851c96470af45914e8186be3a027e9c9a11332268c62f89949f9b02f4037806d00323f342eb8fd30906130c2658d27078e1c5452f87470b452fc67f08fe30a6e25f450a8a0d141e2fc44e54fe3948a262c4eb8a4d14b22fc614a86970c9a2fc27f0cd5d14a53f7e07d80fd0266030a7eec5b70bd13f6e4ff84fd14213f6652c8a55149e26345238fd78d2e3f562db8af89fa702f4037806d14fa0f1a7e8caeb0e7d3f3e4d984fd13613f3605e806f00da006400a843f0736016c08c85f5078d28a651489f887bb1cfc1ee87368beb162c2b040bd80de02f46d883470bea175c30985fb1f6517d605e80190bea186c21d84ab14fa3f3262dcc5b1e0327c44c78a5114ba28fc50b8a4912e2112449381d901960c0c780885e9f9b15742c285750c363ec27e5cfbd1f7f173449389a30356261a7d8c9f1142e3eb629d8a328beb17d405e8fad1f623efa1efc3e307be1bfa7e4c31f17713efe05e85f51b620d0c7d680190aba120c26484910876181430f8fbe9f8f3ef42f84fbf8e7e3efc38c4fc5817223ca7dfcfbd00da0054298851d01b602e42f84fad9b62043c03680190b1629f424184c30876) (q (ReplayFast.packedGroup 6 0xc8417050c38aea1352860cfbd116a22dc43188790b9228dc51c8c25146942fe307861b087542f6140827b04c542ee2c28fe4a1730bec4cf503da07a28ca5d5ca3f14ae2eac52e50b78c26187c21d500593560aec80250b59b0e14c2859c43521631c547f24c158b161b0460a4de39ea6378c4a250af9ffe08b4320864509221b2a856c5310e3142ae1828a88a1531db43434d25931e26ac6928970a14f28044f68547145d429638b8fe4a13b019c84e50a19402284c842c53513d92e360368b8c9fa73f4c4d2507d9e6e0b7a833c19b00cd41762a8853712bd403e3ae86869daf1d9c76b4fefa01e28024c9c35f06b2264a712c09700c934464e18a4714b234444c64daf93721fbc4e74d679e6e0b826a6cfc911e52e3603783c696bb2f44536c01310cf004483343dd8e263ef203dcfe100f503d61618d52817b280c50a853714b101ee43087eb0e562d72017c0bd00f603d401785d71ffe0f742178ee9086a10dc4338a6d099601a444a8c690c1e17f415986cb0c8208b402f871f1f1e16546a6851c94db219c7ff8aa71e6a157c034822d0686190413186e30bde1b2a433c75121091d4e255864487bb01ec0178fff01ea02f443383dd02b6132c53684330c2a10a43a98fba94db0f740ad80f500f600bc7ff84cb10ce02f4840863f09a6004c44a8b8d18d10f7603d802f1ffe175c07a80bd1ca62a9c2ae8ee1115a01a401d803f0916349c677853107b9219e3a880f5077a01ec0178fff0bae02f47298aa70aba22b4034848b0e2a349c82e43d59c620b92017c02f1fde3ba407a90a11ace132c03d80bd07aa109c44c4753899601a41e28f8f00be08b41bc8e2487ab33dc2b183470c8900be7f78ee901ea42846b384cb067201ec05e8417076a1d2c3a985870b1615dc4558a6d0c7e33dc3898e930e6e21242d7802f007225141d08ea520fa226c30d8621003620ac32c8daf0b9224cc4338b310f420f52851c54512e1428677480f500f602f47298aa71e6a157c2ae822d068633dc39f846d2142190401f803b0a62019c034909f19de23ec2d285a307ce1b7c3bf50a180f603d4842cf35045a1d3c3204fef81ea01ec05e839b1fde391c2ae90850c7e1d4c2698013087a22b4034909f19de3eec2b985491289427e30d86090d9542161448a6d00cd03d6774807b1ffe03d41e34c69801e362a07ad0851dd201ec07a8fff017a10bc21a905318d2003c44a85870aee22cc29d8944971b183c5c6508580f603d47ff80bd210a056c6348013078218540ad83c7213b003c67785872119421603d80f51ffe02f472983c108d618547709085007614c47dd508598aa003a1e0d081078210e2530ce53115a175c2ae855f0916420408c8d2708da04b444d85a514c103d66b38ee9078e02f403d80f51dd21d44829507d8026419e00788faa0a7248c2af4d679ffe01ea694c77920a523a64e289ab0e3a0af46b340f587363fbc07a88e918d21572474c39b11d10f0602e8efc81eb0a2431f407b878201ec39f8343070a0e1c694805e80f702f407a83c100f610bc7bd909b022e1d4444c4d8b80d2226c2a085531ea615cc4a2407b817a03d42eb83c120fa419c842860f0bfa185c30a804d2102391c6c583c515de2264009909b0ac615d42c2807b184e1c8c07d8e969b17391c1da8a7d1156004c7528e9304e6225c00d9057052a1a5c3268d8aa10b02f407a85d7078241f4833909d2136132c8428fbaa13b426c2b985850026003c3abc7571135426e55390630ab941f6037828104f62f24723856300ce0d0c087842d20f9132e00784cb1c8d421e84388b29f77226c45683dd8a6e22ca1e0c3c107ba3eea7b1c9c1149a29645298f63134d425e52d90090e3942562ba8fe4a11f3cdc5c94fbb9f760f0483380f50bae0e841e3806f1792423c3078563020241041ec90949c8b294452e8a0513e2295c5248e45146542564e28a5d135641cc15e8f64a11f3eec83383c700de2f241e080f50bae0e842ae856320820f6484790972132180438c8573212942666428a5aa12f22843f5907f938a41fc52e5095a12a1864822508f8c2617ec8475095a00a2e1415d8990a12727b4509854312d942462a98a32a11f27141619004a11b297c2ba8013001e422e7a9853711594226459889b210f150444a50859f52004a61dd0551875420e83b8a0480530f8c01450818956104421c507f94a2295c7b189aa9f77419c67e87150e1a1d443a3855d1792130c7dd47b98f7225f262dcf3705c90f0662d83c0a0fb098c02f507ba0aa272283cca03142a14d44f7507793e214d450b507597921572839ca510c9a295a62dc75118b541c64f989dd0a862572837c8ad113a14cc459506d8aee297a835c9b30a8a255a834c9cb138e274462f89d4a0cf01b45e48feea0cb0af41a9833ea057413c5024fb9940a25c42a88a5a98b7157c2ae81531792282603783be81eb02f407a8ee914123dec08b8343021e1cfc831855d18b60ec41da902b20ca419c20b8595122e134c26284270856017c387871f1ade3ee2832d06720c940ae2c28f5c98b703d450480bd1ef6045c831855d06861cfc087834706723ba420b9069078a339c037827b00ce109c215805f04c641ac830870f18b6189c0df902a98b7187462d81caa0d715cc38b84f70e221e0437f8622a0d31d442ae50678aea3d72832c917084e) (ReplayFast.packedGroup 6 0x158c87d8118a1ff233c60a90ad2226188c87f84310e6e414c7e887450f090246048803aa25f0e8c4e45113919e310489790530e2e1c4c2ca48cf982a435488985770aea15cc5e48563220643c438c843f087a016c02e84710c1a046475880150e6e1cfc3b9859f072e03dc19b88cea227305486a90ad082e444c39b873f0f0a0e3482151138e8a1cda883ca050e2e413a872c5792259398e08c8f2509a6158260acc151cc615e486f855f08da36a2731cc151a5e398c2b990e50e31441687e848b223219041139106a1fb18fc1418644a1cb441460a8d2f1cc615d4856912f226618b42188f5d1d531afc88c8641044e441c28e4e638aba414c1cd4d2f8aee437c2ae855f08da0e6c2d2814920a5305688290ad226244cc3118ea9182a43f4697806d00d616243658e63122e439428e4e638862332c02f91430a3934be8569105226244cc7548c151a5e246c62385949a5f42b488291312266188c7548c1514b61df489990fd086200bc20b851d0b0a3d747318059044e1904143914100ce02b4889871d114221845d5ca3f1a5e2eaa765c2272292019a731c05f016e02ec09b80b1026602647318ebd1d95398e0088e629d97019c88c827d18de0ffc0ce8f2f201a228458482d51d9543f621f839b00b6017487e4c15a20a44c489990ad0c4611ac38a8ea908da305420b8a5f229645328a7c01111f545362c689c114762f4452c8a4514a61b0c2d786592232172428e889b10ca02cc45b8e85134d452e8569105226244cc311846b08da305438a8ea90b1a297c218851d2286017c4798e2111f63c940d980112293078c0cd5145a28a267a8a3c9a5228b0bec1694bbb801e2eea8a1c0b711e544d688c806697773a94749801110922eec00d4ea9a15a44148989133226a188c7548431227545060d9819aa27f03dc07d832902fd44f603586cb221d44ee2ae84910a3a414c87b806b0d9544e636182270c8144de32c8e84a26b44142af855d226244cc85686230e2a3aa421884710a3a414c87b86c7012605240a8863d00ca06cc0cd820301fa23ca899c60d188233dc21d90df0c7e158c02d86bf02aa4362898d105215a18b4312912f0e2e10c420b91310e2644cc28e80b3017617bc48b8ccb00bd44ce52e8b8514b626e44ba8eb513223acc2e88311129944c688290ad0c5a189489784310a3a17bc87b512f988210fc1cd805d0c8a34547928efca25b15842d28149023144ae5378e84a20b434c8825129837e0b7a893d00b1f3d444e1798c731e5e0a8c2005105a20a444a892c5730e31441688291218736400c2ae50d3a1e2434a88dc4cd1791444e1cd8ff90ab944362bc8575002144168698f7b0a3a163482050cb873641b42ae50ada226432c88090ad01021dc439f86df221a10c428e8045026e0e5c1298374a1cb02b447950ada15a4394865841722363454245839b19ee42dc30291050dc618f4891910b22421472891c1711c29448605d80b31e6e017c8128064a20b432c88d8d1519ee181424590b70736439420b910f0abe14742bc910b017602cc882510b970a27044dc89751d6a26444dd83112215446e889911aa23f271452e89ab223b0d7c1a0511ba1ca432c88d86af0d5a3d7288dd0cb2202439488684310c82147488184912232441c1138f5ca2333c94320511782b2025a88ac8ff0dfd42b68569113a16e187c255843d2223440c28e50f59a2a122c035910f0abe05642bc809721ea253a887c1090226441687a805ea15b439486591010c0a11ac8828d150736147485685890e3142b62af812f1d6242b2886c39b0c7d442e38e8adb95662b6a882d0cb2202439487f851d22061244218910522131abc7ae51058c8244147929107044e43e4752510780be08dc0588066a20b02ec059805f19962262881c55d21de158a880ccf70c521aa431f50ff887e0e6c02d805d0aba43f62b18ba321f7005477e50f9801e09cc77d8cef126621244c98cb6a1cb432c355802f14fe439423690f90eca1d546b786ff0b1a0a9c3208011046d43e6872861f08da432c355863f0c82122c1cd851d21ee1d1437f82771d9143de2af90530d8e024c87acccb00c943ce59888f2a1db410417250e5a1be43362bb85871fc93af615d8ebca197439486a90ed21e210fc02e839b0ac6016c5d1801504761814865861f005e07ac38c81550b0a436439b86df219943c67bd851d21df055482050eda1aa33dc21d843d0ac6016c5d190e781261472872d0cb082e4354872857321ce181430f8fbd147e271452d8a1714ba40d46318a49131e0b0c42f81d9060a354c56a8a8511b617aa873d0d521ca439c21e50eb92be15044ad50e998ea2cc464150e78aea2f242bc89230ac5439686a90cb208a181430f90e31f7a296c2f88b311f01438e80c8a5a8a9728bc4b6854b140123464d78553136d052e07f88d1029603ea870ca3f14a2297481a8a6f177d434623685a29f272cc42ae90d11f25437e67b855ca1af06ac4d450cba19611b47da871521ad437615386fea1b7162c2c68b5ca1b3003c08c4fb58aee3ed286bd0d50b1a33f452f50d5a1a63aa2688c9c314b226344ec830507463442869c55d20a643460368bc8a19f219c5e850cd8de60a2a865c71319ee10ec314805b095e158c53e802d0aba046400786b9054a43263a286fea18f0e8c4e74daf9b5e1cbc5df8bdca18b))))) (q (q (q (ReplayFast.packedGroup 6 0x335c16181d90b6e2dc43da4d7ba1d635ec2a289dea2c704941eb5087801e421a88fc237003a29844678cfd223e43fa8adc5730ab9456632686d687d30b8c1f482e4a2ab1dfc2b985a292a73cdc4a95153a102157289ec95111ee271452b915b14b9447e2ff91098c324412758c46d08d615cc2d2853102ee3ac42af510594ae296c5288a491fae263a87fca5b21332814847c54d13e141766a389ca97a72f4c4e24b7190de2dc24e1c9c3136e159c4d84237803a08da6c5c1591b1541264e28a5d13b641cc72b4deb93ae193472b4d8b82a2158266bccd7140908de0368bc91a2900766f588cf046e298400e86110bae362a6f5c8cf046e10dc00e85fb0c2618442eb89011bd6443c8244deb920201ac0f68d150c7a37ac824c55f0b123f926f5c113033601926c5c0952212190488c8d8b0abe1474882800f18d222526c5d0fb18e2089c86c49018af2157c88781490dbe232e37085a8846f233c00e861121020f0431f86450d5a3454792401d94c2233c2eb8237003a17fc3008c4122ce10dc824890111961c5c2f785950c8244646f5855e9197166462090490a0e17bc32091190436362c75e909914ba296c4508c830fd62c2440e88cb1d7a25444e289ab223e0d7c5d4812122c537ae87d805f22d643626c5d08f18b602ec08c8067112a362c2af4901919e298411b801d0c02310401785ff22ce10dc8248deb0efa17bc035910f120137ae62082b31bd5412652e904914b52a8e2bc8561029216a200eca61046e233c2eb802f003a18ac7318437012a2a8c82e90ff0efa082c491855f0a3a04cc02f8c7305520ca41fd420b8b66082c1ff50ffa0ba248c892855ea0bb456438c4aa395464174007851d21fa02c4882805f0c7a09f4131505da2be4172627cd2b00bd2a8e8a991591fc9007600e809589222a8a00ec02f119e175c53082370c320074627877d086644f404a85950a5a455400790fd0ab6025c8b5805f21fe02a409983350b6545ae1139169853e098a8aad15f113144f6036806b227a1b2c480c90107fe053c2af4c4f94c244948a68095919e298404a8718803b233c21a915514be313c53088cf086610d430c915514be456411b85d71fd60b7c1728337016a02ac02f801d044e419a04ac43322b211ac2eb855f0a62025401d915f9e4a419a8aaca610efe4552824c95122bd37be2488dee959f26ac18689da91a344f4820423794c2233c56782370bfe1804620904922ce10dc79b8b8511a2296a8b3d0811a2a42b2824cc41209210dc79b916594b6459c28e5049887242b42578dea846f298446785d72092398c21b916522763f94486851d22b21614056823699c73af44e28a5714ba26ac88f8ce3010a1e6a8b3cebd06a20264804879b135545968a6845d88ba412c38c51638e5a1cbc2538cf50cc2092c6fe89a4a2c3343c67a4e63a10210e41e0863f0c8a43f402d80151cc601b43655049959e2984467846b086a41248aeca5b140a3c14825c57320952b3e4678f9b07322b3c2ff915d0871457e47b89c522b6295a8aec5ef0c82094c8abc05f1a3702ec28e4acf9f36298446785d71a3610e41cc8f9b0e3245645679156a2b73bfc4ed51579c0a36c411b505d80ce007268dcf9b14c21dfc1a888cf0bae11ac21a86191a22455c52f9159209641742c28399046e14b400790fd0ab6025c0558d1aa0bb27044c58a4520ba294a68dd00d18ea3e0c68d504b8abe412c298515980da44f42c4855ea2af29848aad12521a1412621a861908663cdc5028b852092296a8a9d14d0af244f42af514d892215d42ae4237a0ce3c941298236a0cf190474c90670d9537ae2bc8dea94c3233c5308dfb0e2a45328a8c55f0ac6162c5e4514da2663f928a5c33d228705140825133886a297a82ecc8d13ad3fbe7f78bfba0ba2fea898c341067e09bc11050758212017a530ca610b1a233c85990750e2601ac03685d7005a157c25581490226443c032863d0e2a1d0c7d98619056616a47f250758b1a01b483a50b38b1a01b4016855f09562f24355910e94c32984859857720a544be007810d2272017a889c6ab0ea942ce46790b314c1007667780111df63a94455801b003a00e477f4ce386c21cb43978341067a129c1d6879719c5232e56c88ca952704c45494fe38892229c4378b6497e326cc4e583a30f71298655a8577119e175c38a87130aba157c840904108e211b430c861121a216943b3812d02f63ac407d82f314c23f6419982e506a23f8c38e8bf11a3724e446a89b113fe27248978d1a9fc73f8c5294dff826e37fa87fc0af18b5298653f90ad0866157c53087432232190487d805f2272436287dc059021a08de0338236a1ef27044c58a4514a636ac4eb4a6194fe1c5401787550d86003c0088a60974b2e942ae50ada1020f0487e8010a13b162c84e4ea99792446c2c58754982b3d640d748cf982a42b4467806d1a2a2f242458cf70e7e2bac23687371d521e142bc8da90abd3aa660a88cf1a2a0e6c28e873700da2f24245858d0e8643da697c0cf0e71233e60a90ad119e43fc69790fb0e7e414c1a885750a3a02648818137091633dc02f804508e2096412e82531d5218941ba8e99041e0bcc4748a5a9d53305487d873f119e43fc829851d2206122c022857506a244cc754800f00223bec4998cef04e632dc42450fb919e10fc1cd805b00ba) (ReplayFast.packedGroup 6 0x226203dc01d005e0e3c7238b1f082e13ec21f843d20622a5402d86cd0c361884304875700f6226438a906e80f738d40cb835106ee3ef47f0807b0b92219443088b7111624244c68a4714aa293c4ec8a618d2e2e0a0cbc349032e244a03dcfbd1fc228d451e8a391306273c51b8a290d2e0a5403d8a608eaf391c58f870d1f1a226471a86c521863d74117834906a20ddc63446cd8d9a314c27d843d0d9a10fc02e805b003a2c7c017838f1c8e1d5c7ab906306ee0d246c48067047136261bb83491c8e065c6c450638c1a105c7d7505f802207a411790018bde0a2a7abd15b21951d5e00e802f071e3e348ad8e47188238d46fb905e8d9b13ec00e8b1f087a00bc1c78e47082e1b347ab861f0eae38d48318a5f0aba34542c28011045e4002537c92714de2d8a856c0111caa31bc13c86fea0c71b3455a4f578d9a13ec00e802f071e391c3128fbb036a448452f855d1a2a16147ab4fbb9136019c03480651beb226438a88668d9b13ec21f805d003a2c7c818843d005e0e3c723841722b637d430f8fb51f761b340e4819720030d247fec3771f5d1b3620b801d005e0e3c58f8e4709f610fc8ad8df5087a187c8188fb51f76016c7fe8e150ef60ddc0bc90d1069202fc2ba82e707ea3fdc14186cc9ffb3ed47d74fbb9c6a3eea6fac01d005e0e3c7c684fb152a40c472386251bea226471a81b50d8a430c7ab4f8d822a15e42b04f579caa078c7ae4f4b93f614dc50644fb803a00bc1c78e470bae13ec30785fd0c2e349c02d891306a22bbc7238b1f0e1a418c634ca5d1492295c4c789db14a241cc551c6971ead13ee2eb801d005e0e3c7238b1f09f617fc21c805b095e36243898c530bae32e43bf85ff003a391c2d18aa30aea17cc72a889500ce31a272acffd0021253e44c8ffd1eb913ee2eb801d005e0e3c7238b1f09f61844309843900b601742578d891caa3e348008a5f0aba16144a786cd18de019a4a7c7811eea253c37f8f4b00cd40067238e35115a22542a3889c9f1b0074017838f09f639548ad87189cab184421c84af0e2a3ed452f4d8986ee362472a4f4b84f2066a5a5c6ab1f1913ee00e8b1f005e0e3c7238b4b0c5610e427d84af1e96400482250639c6a01a47eb5001a2aa420a7ebc63f21fa1b2a7a5c01d0e2a297c017838f1beb15dc2ae4dab8a9a27ba6c5cc39116a21b43ce8a91148a3c0c4e84b4b8bae18642198e3107aa0d241a586c7045a08a444d882b112e216c7eb801a871f12ac1cd8e310bae0d241a583d5022e1b1c116822920c5007600e8f45071e00745a58dab0c12362a5fccbf905bd36ae00e8b4b071e36ac30d8d8a9b572d2c1c78d8b003a18846fa8dab1e963faa7a6c72316e209741704f4b969614747318b4b0862007428e80bb00be02cc6d58df522761c4448b891b199536ae00e8b4b0a3a0e3c6d5861b1e9536ae5a5851d071e36ac7a5ccf7220536ae00e838f1bea105c3108f4b147e271452e8a57131e36ac4d54ba9931e26ac5d489da9e972d2c218801d0a3a00bc05d805f1e960c8479b877907f6095c16f4f4b803a2d2c28e80bb166211b4740c71f1b2d2d2e1c78df5003a10f43108b4b1fd600741c7843d0c12186c1cd8df5082e3d325a5c01d071e10f4304861b1bea3a0420b8a3f14ba292452b8a05146616bc5a54e81803a0e3c21e86090c42186c21f805b073640c46fa802f1d021884190877921a2440c2b18f4b002a2e8a740c39b087e017402d8f9b05723a040e48197032a005432290e5225a1b142ba828b1eb93d3651f89c514ba292452b85af0cb20b0c8ad8cd71aa50e3e1c7801d1e8b1c7c39b4b718e460b8a1c7cb71086e007430a86170c1e37d41c78f4521a61c447a64fe7970e25ca7a6cfe7012a0acc3bc85ad02f220327a2c01d0c2e17f43078df51daf36b452e4e63a2063dec5e48b9d80da41021c7cb71086e00742eb838f064241f21c7cb71003a17f43078df5071e23445ce4cfd93a629046468986973b345467e48d1a1fa02545ce438f803a37d42eb860f0bfa18545b8843711a20e3c5e44dad938a29246d68a5691a3124415987110e3e1c8c28e8b3105be02ec468839d1b2e157c129891b0c812dc600e86150bfa183c6fa8e630c2a185c2fe871116e13a0688182e49beb1c3400e4dab8cb23a026c5ccf72221355651a898513a223344d04c4b93062f6e6d589ce936f2a1422e4533936e26c429989b2975319646fa4a6191161b5a1efcc4b13be0f7c4f9491385ca0b7c19380be919f2ea44d546019e9a0e42235d0eb13610e4638e8317072111760ec8bda87833b5c7f743919aaa25f200eca61003a296a1c7c06d19f9007653088cf003a1cdc39f838f1f8210dc0228aeb0f0a184c7f5438f94c20e3c467801d0e6e1cfc23590d32102456c80a438f88ba310446786010bf6298400e87370e7e11ac1e087851fa20e341c7839107da12ac21b8efd215a2e1400a8d8b01863d1480043c18e7e0f0421b804522c90f06620908108720f04856805b095e0054872445d919e298400e87370e7e11ac48986131cc610dc22e511f935e15044d9445d8e6e1cfc5758785012a1172489c7370e7e11ac2eb862b0dbe244c320908104a62f0c638446b88d610d4219861115d645743c250eb8a6e26ca11bcf051409007600e823719fa233c88f861114c2296c7c0915296e327145288a49131e)) (q (ReplayFast.packedGroup 6 0x2b6a44ec757003a10f42eb889d0c2618642ae84910abe045479a822d0c823a645538ecb2282419c67788950e2a3e5a44ec757003a1574248855f022a3cd411686411d32175c553843d1b12226c63884350c2222b483385490e86434444e4c718c8218ac441c6ab11311d5e6388757003a00bc7618be90ac634547cf88830c3e1cfc0b283451e261b7c3798bf5217600425fac1e30515220e7cf801d1d862fa42b1810f087a220c5fa86290e7e0e1402f84311ff13e7e00e8ec317d234546388757005e3e7c30f9089069208bc7d48010a1132fd4441843d20df105c7e3c3511f4328fc5288a6f14b93e7e4418bf500f610f47e34ec398e210f4441801d0eae2fd47de807b005e437c798861f04520d241c285f098e300bc00e807b087a2fd43ab88830c4631c45f48d150ac6043c761912506f93b0e20b8a5d1d8624241a88349045208bc02f801108623eaa761c8b510c624aa638c4171e6208a41a48351070a0de452d8f9f224e31c2441c75717ea00740179151022a220c761861f19ee29f400886b9045e078c152828a9d87220c00e875717ea10f403d802f0c5211b438a8ec310663ed48a8810f21b61ae411783491eae0e7c15090c89eaf1ae43b290dc9d8700740178f3104523b0c7ab4883803a1d5c5fa843d00f600bc31286230e2a454408a88830b1600440f1810f219610c402f81b31b11362e5268a5914de28ea638cfe111623e82441c4170aba3cc423f8229036636241a481d106a20e141bc8fe11f3e220c7d090c112112fd621e801d00f6175c3ab801517ea184c308804d1eae362c3b88f130e7e0e141c38c711e623614061833301fe3ee26c5c43d0bae1d5c5fa86131eae184400e807b005e362c5f485631a2a41bc114834906f21c648ad858509ee1e04856506f821e31c402f84af1f52395460d8a5b021e01341cf87190a5a161485683f307da03f4831ca0520bf15444b85023941e40062a089e89eaf00748598d8b0b1615dc3a284f72159362e2ae8f31179208a46c1c06f1f652fd600e8757087a01ec0178bf51b060df439f8385224a3cc26c1c5d71b1618646c18f3117d234547ab8fa91ca93d5e0f187190b0a330a798c55d0abe12ac087805e9b0708a46c4834903a20d441bc888314ca1c7452b88a710de360a6c5c5d70c5610cc6c58be90ac6043c02f822906920d441bc8c689b1715742af8bc9021e01bc02f81ed1b112fd600e87570bae10f403d802f22a21c5408a8bf50aba162c2bb8e550022078c899862a97eb454408787150bae12ac5e4805f00de08a46c48fb30692074430c8351070a0de4840888314ca1c7445088a7161221bc5fa8fd2910729345298d8b14b11d5e00e909b17d2391c74088988bdf376402f443d803a00bc21e8c411bee1d5c44185ef046a004408a834e9107181430391008bdf10f400e802f110617bc39f8f310c7e0e1c255805e9c4b00746ec8f34910710f43ab88830c1a33dc2f7863e910710f43898757003a01ec0178417110617bc4a7864109560e6c2ad822d00be147409b834a91072a9c44d8893003620ac42488a50622220c38e4757887a007401787570bde31e23abc43d003a37dc3898c41005e1d5c4a784ab0ab60d2c1a7825300be04dc7ae81591c49253e72388988eaf00742ff8aa70ead10f64a7801d087a181486f8cf71a2a01ec3038e471eae10ec02e81cf196a3ea62c290949f33293451b89a3130e06ac6fe4f57882e226c4498849112e20ac2d881ab062225342e6443d929e0074017843d1ef6045408b871311323d5c30690df214a07942ba8011196a08bc10390009eaf3dec087862d0862017c114834904ba17cc6c44e818aee161c03390da887b253c00e807b087e10f41cd805d0c1a391c68a855d039e1c4c44c8fab196b39540f48010929f00742eb8cb51ef610dc08a8117021e017c38985f31b12253a6ecc3850e7d3626114819a929f01a44a74cb58bfe00742eb90811c8e34542ae87130e2e3ea44a7c5f3129d301e52b898f05762bc2560c64d158230e20ffc1ff0515276686b898c9107196465a88a08d9b05e47f744fb86d230e20cbc235069d01ee0cb870f00f614740598883003a065c366802f09f6437c3868711122e065c20b801d00f62c7c3668883166200bc28e84fb21be33dc3868e3517c202ec639843b00ba34542ca806f09a6187438f87232046301c15844fb816602ec38684fa910701ec0cb851d016602ec017870d1662007436684fb19ee10ec86f8d15095e15d444c8011045e0d241bb8e8089f710c427d46cd8bae10dc3918e32871f0ddc7e44197803a01ec0178b310a3a02ec0598197071e10c4486438f9c62017c1a482291136376444e42db8d2e193456f419780f6147405980bb16620074017838f032e0b6c3028cf70876437c68a915b095e1b346bd889a8d9b15d482f80110de60a9c6cb42db805e007403d81970a3a0e3c05982db19ee18b486f8d150aea1b343abcf9911291b360da81e51ca90b6e0cb851d016602ec59884311c62017c1a482290e2e226c44185451165065e28e838f01662cc40cb86cd19ee18a402390df1a2a456c2ba9089036a004411781e3054a0d2416d820e8d9b14740cb80b3017611b42188fb509f738c402f8349045222620cbc38f016602ec3118431032d0e3e05980bb086e065e718805f069208b4114909b0aee) (q (ReplayFast.packedGroup 6 0x16922f9c39120f5082e1318f390dea16a2061c01d0822005c061820b0ac6345482845b38be630da105c20b0aee00742c38fe5084e297a27bd0c71371082e00e84110ac6030c00b8ba3025a016c1008d15005e13dc2d9820b0eae1dfc31190a50aea3ca2105c017174604b47028417041618943168427220d082e379877d04151bce2ba801305460fe418e90428b6700bc00e80c30822080427b8563002e2e8c0968d151c0a105c2d9889d0c0a1bca44ec01d018610441008563002e2e8c27b805b21a61102379c9c514ba3e841ac89da8b671bcc2d990450c0a187c885831f21c51bce3bd857507fe0a9c00944f7885210bc87f40c3803a10442b1810f018617bc80180c309ee0df4061801d0822158c08785ef0dbf28142b9904e8bdf1cfc2158f1889ef007406184f7084a10ac7898fc1214d13de00e84110ac6043c2f780c3803a030c2c385770dbe13dc86584270e26188a27bc01d0822158c08780c30b0e15dc68a858b002613dc38986f291070da456946f394be1b7c35c8427085618a402f829d21911b7e2148fe48187007420882010ac634540618ff90dbe10ac20b8a5d0de638c478f902c8de7043c215805f084e00bc7d488828dbf10bc7fc464386f208948b444c58e32456c72240c3803a10441008d150ac6030c26286050e2e4182262c10f005e13141a2906f0de61b7c00c84290c263ea400985d783d60a2a262c02f082e13142eb834914b640d443288a70e3a3e04179842b05be094402f45f38a9215344f145d78de61b7c01785d70c3e3ea400981ff00be10ac7fc41ff844a07fc13145d7898a006431481cb084a109c02f8f39044a3eac00944c58bae10a42168fa900be004c1128f388187007420882010ac6043c68a802f082e030c32186070be63ff4262489386020c144bb44c58692131421ec2770879131600c84c5047117ce32186070c0a007420885631a2a0804061810f005e224c7d480130d6a17cc02e84af21ba0e7a2f9c643003a104468a8563021e080406186050c0e00bc4498fa900261ad41a2805f04b217cc14548938032072c449805f095e227435a86ff04ee0d2244ec01904720d22449c4c5054210f413144c5898a004a321c01d0eae190a262c4c5049e0d22321c6432089220e0098807844a0d22262c4c509a61bfa321c01d0822158c68a80c30aea004c3218757884e3fe2321c01d082208042b1810f005e105c31482a5087a14b67e38348887b0894141902700bd030e08780170bae10a421785fb0c2610b4026805f1f52004c11282a104c638c41bc80c3224a16546c2852d01ee3ee2100cd15012a43f4009407b85462fd200ec43d003a190c3ab807b0aba157c84d8f3117920d14387825d00de080486f86211f6501ee21e8f45087a1c3400e843d0eae190c5f48563005e01ec1a888070e1e0d1468a841711063e841a885d70bfa185c30a871f03363ecc388872300de09e42ca8a57135629746348f1f080210dc0bc9071112630e415d88b510123492449ca0f0a7225a2441c643003a01ec21e8757100e2fa42b18345021e3454307861d0c0642fc02e84af073e073c6c187772159201e38688068eaf190c21e801d005e1cfc3ab909b1e223cc23abc70d0ead216e224869516591d5e5f48563021e345420b8757100e0d24114822f00be00442c285750e1e216c5f084311b8d216e02f8615086e0f7a403cbe9129d1d5e5f48d150c36253c1a4822f002216142ba8fb08c8710f400e8643100e2a9c2ae855f1e6a04541a2825d0e1a12ac85f8491003a1d5c65a915e8eaf12ac85f849100ce1d5c3204807887a3d14321801d18de216c017801d00f612ac2ad88070735216e017801d087a01ec30a8c6f210212ac2ad88079e3e2f0c6dd4643803a00bc32188071e691d5e365909f0bfa33da321c43d0e1a00bc00e8c0d1d8510f63ab801d005e227421e8c6f09563e3c765857715b63eea21ec43d0c8600bc00e8757113a3e3c04a885b1c8e3a047eb485b805e0074638889c8c8700bc00e8757113a3e3c48b885b216e12ac7238563068a220c321485b922e00bc00e8757113a3e3c449843d00f618a4236885a9f1f38d42ad819690b7105c63784ab1e363e3c3558adb0c82216c116837b00bd3e3e637855b069e08b4119863d00be0dec09b885b21ea132a48bc757003a00bc606889d0eae00740178ec30d5631c431f4893913a1d5c21e801d005e025444986130c32245c63784ab219a3b2e637855b032e0d3c116823300be04dc44c91170995245e8668e249127175c44e8757003a00bc48b88930c223b2c11a8c1b03353b2e8668ec398e2253a449c757122e02542eb889d087a0074017862b086a224c712cfd718e3156c1a54917913a1d5c00e802f122e184463784ab210231bc2ad834f045a2f0c02f4c6f8ac60d1432249178bae22743ab843d003a00bc315846d086a10cc78d809511263f5c2ad8197012a0d3c116823300be0dec7c78135026e1dfc2d68917222e1652449c58d15b6224c84e4adb8b1a045c54e84ca913b1d5c21e801d00f600bc20b855d0abe3cd471284ab092208b444e8adb216e0d241168115154e0de412e9067022a38a46778a65129a2eea56dc89d00f61d5c00e8f35045a157c08a855d092210f4017841706922a9c1bc825d10b6224e63c8c6f0021216e44d88931092216c4158d450356) (ReplayFast.packedGroup 6 0x1e7c4378a851fba2d9417786a1088a02347bf80630f761e3440187c9043a064c0cf803305363302262c5d30039091e06d82470cea174c52d8f350a363e02136cfc50a41091e123910904da091c06d85d50ba618ac53d868f095a146c2624a7b80ba01647a4837f04aa0f541918e4d0a3602fa136c247221209b237ac37915051bc634785f5895a1572136ca5b01b6174c28d82470c5617d439e8dab048e0ce413645f5848e0ce42fa86f114ba09b613689aa8de3294c52c8a4d18d230e22fac8b50f3a425a123c0db0baa19a430986110cfe19f434586e50dd2043c2fa8f1f08c21bc41ea8a7b1d86091c05d83b10022161461d8a5a8de33c7c08786f102b60ec42b18db10026125a378c3fb07fe05cc19a45f58bea0f5471980b5066d17d63248a5b190e1c744508a5d13b626ac3f58a7688c3043c2af4239821e0e7a0f5c6110c26036c00e85e10bea06f40f583bb076a0ef411c84cb154d08e6246846083d700742f085f5037a071430880db047238c41bb86f50de212d40f587450abd07ae718848306ee06f408b8115068a07aa37ac0db0dea0d3c5f384a90ac51bd608b8115068a12340f5c6110c2607ac23086b900ce0a2c24386f51b0111860098e9319de09cc4558897112a16dc38a8f031fc622ca11ccec30692045c0878239091a017c0338487082a1c5423045f5803a178430980db1182360c0e38e250bea1d94702810f0e8e0d3a2fac1c7002a230474683bb076a0d0c53e82b10bea1adc26186fe9d1b06541a7810f022a38147f880110b163a327f8c6b9054e0a2a712cff11c49360e30988c101b609740dd8e4d091a3a2c53ec3a107760ef46c1448d891a29f26c1ce9319de09cc6c18932a00b004411c4ff18e8e0d22765c6b70dfd3a3635b87549c4b0d341a4810f07760ed4737805f05621adc27386fe9bdf153450240db94b6036c00e85e1033a2c7c4d58e8d0e7d12761a7828b022a004206dc01d01b612747658ff111322a9c6f78e251ffe056c7ae4fc79c620d2a765ce35046a3f1c24584910c8206ec02f86cb021e3ffc0cb4e259bde3f5c249848b1d9638927fec641045a3cd27f8c493082a18fc2688fd69f8f38d411a819b0922190414386ca893b036c52e849d0672296c13689ab003a17840e1862b19323e0224ec33901b6296c52e826d135600747e385e084db29445248a570d2e16dc83988f712a211a43f58875175e30e427d8d3d18c218d4095849d0f661fe4401826d152221bc43688a7111a1c7436b831104ca0a5a234c86b111622842f386d50e3a11a418889f10c32263a7e3c1c30c5606f40e28aa70abe1574087805f090e12a401f802708e93eee516853d141d3ee622984149f633ea43194fab8abe1574087848700bd3ea623f855c9f4b0de460d8d889f433c846e68de91eb93e7e18f8f3c9f1f003c6774f458022004c8434dcd8d5e3732790c4910d5a18fa06dc61113e2036c8308a5b0ae64242220c3b108813c660e283d481b7036c788c01d0a35036e06d8611214e036c30885b2891b12340344f01891a004a5f3cbe71ee93b0e1a5834d050208e2722c7910fe9036e38c8e450c223a042af811522b6104c55380db0a613a060bc862c9c8b18448418aa7003a456c2af810f1c8a17840e281bd00be121c11d4e458abe043c309801d0bc22304702834907424012702c25d073d360e1828fa49a43004c08a856498e306fc7d34c6f8d721d52634c9d706d2269a61bc97d141a283c0ec8fdc8c0302f4235860120b9301e7188fa6978729444d58cd7180d2e8e718891295270044845477d8a6e27ea305cfdd0bda11244f445fd89da430a2ebc259051510f62db85ea8573078c8a0423b807e00ec29841ff9492263c52889db138a415c40b845c818726bc4bc89e708ba271a017c54713d9007600e841101863d142ae80c30e1a07fc21e801d08220804061802f0c1601bc0358bc321a6182c20884170476411c035877c8477182c2088019002e10a4216806f0566185c2fe8a930d8a158c5d1805904760ae42eb4a939526158a5fac32105bd2a4e3bc8ba3025a16b2305cbe121a62fd43058a9297eb16142c4801297c315d42bc801293c741a44e941ff81861c340ff460b8c420f7a0ffc1ff003a104421e82010186278c3054bc38e221652305c4171526188430b860b17c12a4e20b870f1c8a18547f849e383fe0074208843d0402030c20b842f084e1c3c5f0429d86ee0c8448b41ff803a104468a85750026080401780c30e1a15cc2b1810f087a07fc14e862121050a762088d150aea004c3868563021e105c14e870f1fe1256e4ad891f13450a7600c85fd085a1b140f5805f044a0a2c12c834883ff105c21784270856017c4f1860b053a1b147e381fe93c71c3c313495b923e32cc4c34917869209dc1fd4441854e0ffa21ec01d082210f406180170c36183c888844100b63482301ca93174510f60618b61087a030c30d8603113b1c441ef4603803a10442b1810f0856030c38682010c06187430d860f005e105c388889d14ba3c045989028913b017c3bb8f1f055a1c8c1fd443d81861dd439b801d018610f420885790c36183c888877da066158a3abc5350a72256a296c2bb179510f600e85790aea004c06187750822158c087843d005e1c3487e86030c1e105c29640c3803a1044061855c8de73814876462d9e42)))) (q (q (ReplayFast.packedGroup 6 0x144c7d750a5954e394c44c8235181a0d340a9810f1bdf20448134ce3808628fc52485af14b61e747f6861f13e2338c6f7509594b6438484a84171b79427e116834ca13b409c7ae88990466393284aca5d147e318c870872b083e22d44f8879d0c3e3fb2845c5cd15ca2e52844c2810695421e15e87bc9d8f0a9c3578ec6a08f27b451d8a450b5e1574658847f142618cc7be8b2a9fd3204c1754b81855e35248238b811fd22c2c0bb906900bd41fe39d8f7781021cdc42e8bc702623dda793c1791e4d41ee0098944a0e33c7c1d883fe8a2321845848511104141be17381ef002a02fa834c31d037e083a833cd2d0ab941464d982bd133132c6696915a933b124c658899c99c7218c671504f864625b2823cd49055e0c743bd8f3707f535262798d48a0871b9c2d14fc58cde3f1281ac16f208140ce1bf912897fb2ff44f440db8b66036c781902d938e15344e44c71954e01641bf8c709507157c2ae848b150540a66c887aaa04f3c8400886af22312e063bd8aec933b124c20a8b8118d51e8e38e87a30aa62672480c05d0abe394c4808922a04306cc11582629fe30ca40bc84029fd31dec0b88aec9fc7122c71a4fd789263c846e68d209dcf3b9c02f4fc586fe0aac11681bf04c53e4e022873a9f0f44ac5c74f5f9a9621aa7a4c2c30f7d3a364c88dc512e939fe099851c9cdb3c7c6b44e698cda122c27884310969397e2af8e53075a14848878fe89c4b003c1394dd78976179a6d8c48b09e212d26d5c0450e7d34fe2b78d3e9b2738c46b4c34b0692043c6b44d8d82e216a26a4c66d003a35226c1c36b0e59360625385c89af313d43bd8b490cde35ba5a4cb4900bd35a6116805e9a9319b46a1403791521e8445087eb06da39a43974035806e00d42f54d43891612d2697c3711cbd338e28d8b8b882e2e2c00e4ce184a239fa650c1791c292dae21086630b912d5e3b78d68956321843f58e6c95233e4c28d4a8982f23db24aac149025a05ea3e4c2bb10411a1e32888610fd62dec7df8e4b177e2d8c252812b059e30a467a468589ea3e1a327c1ab1c95137e43a8fa91585128e4d089d116ae28d2206c453007d0eae7af8d7912b9036e3bd85a70b4605dc279805e813b0c5c18c89548087010c262809d0d0e1dcc1d5867101b617844678feb038206dc5448efc8757010c04e83ab071a3a0c021809d0ee244121d5c043013a1a1c3b98a3314b60eac7f586191a610eae52d8043013a1dc452b8a4914a21a5c34387731466036c32491052012186456f84df13e1027652d8043098a276c04e867101b617844e2819d119e26ac5d38ab114e1027652d8043098a027430c89f10756070c2f08af50f9237ba1d6c0b30a410eae04e861913e2292452885b716d6295c34b89db14b624a447b895113562b3c5d390151142229c44f88a9161220744378a850f422e5c5488445088e10344e28a711bae0af41a981850f3609c4044878d14e60eb41d5440d94b6010c06d864915ea2b7c08784df0abe15cc519409d96d6295c04e81ff14b6010c26280db15ea1a142ea87c907aa281405a905e813b276c5b58a57131e0a5452d83170c5611945248a510b6e1a5c49488f712a2010c4d58ba7114e22a45da886f0f42327436b8b971522128c25d86490c9e036c39f89c51fd60d446eb82bd1942166464c840d0f360e94270809d14092dae52d8b6b0085233e4678c3e96d718444f88b6b21212a262458fd0919f097433881bd008a122c77e439187224172234d15b145d0eae16190651d76050c0458aac848f224c38e40c78af2157a021c04314ba091c4e28a5b098a44f406383ab1a92296c4d59009212e29f445043ab8c3227c489e8a5d14ae292452890730d2e16dc1d581c3063a233c319847f151222d445b886d176a11a2544cc3906a2440c17348cf8d2e21dc43a886d111611a66c68b96875729442db8a570d2e297483989ab20fe1fac23440c7848e2714161804314b644f452e8a57149224a447b89510c56263c88283050c5e1c7454488a1075a0eac3f58361119e031c34e87b71c4632645028be78ade15b43d540c79492076418289c505861c7444f8a8505de229c43788a10fd62a241d583ad11ee254457c8c130bda16e422180c71a5e285a063c0c514ae271449488f712a22b5c5198d430f12031c4b8831f17cd2b5e2b98530919f295c4e28a5d131e0c1438e88a10fd60d8440e8b0914920b0c54483ab11ee25444d588cf06be3a1456b8d0f0cbe06846708ce29a930c746a44be7898a2f9a6a4c1c31b261782677cd49142109b61368a5e998340845074be797ce17543398e2c97cf17845f381c5037a124477e4be78bc23f5c0e2848b1e792f962dc85e6955726ec4ba8fd5137929f658487eb14f92a0e363852094fb3a1456b8649155529ee38e87a30a9a146c031499d85f626723d1c2fb1329018e17d89968087091c26286130c22018c33489c5131e27c453d85e1033a07140de8efd0916124c02f8899021a02bc04b80c514b6292438c82c303b20c1406b87a3008625c253dca5d138a184c33484c513560af41af85e114b6263c4d58311033a2f923e4c0bb0a410a6e28d8a00833f0d7c15e833c832726542a0899880c7091c30886130d9e27145248a510b6e27c44c78a5b125223dc4a890610a4a0b0c18281d915121c741d683ab07462284453889f1a96) (ReplayFast.packedGroup 6 0x36ac39f84ef096a11fc71b887710da2e5c29b84432096285a126c9db008628fc52485af01b6296c494895105ba188c12686490cee04743fe89ab174e22844308b8b0a36281467682c10a011ff616e804301b6188c52d824d0cee18943fe8d1b20c51e362a88a04849b276c00e851b0f1a28146d589ab159e09344b88d43014627141a988e8849b295c4ed8a49003a1e346d589ab174e22a43d0889f150a22845848861159e146c5028599147e24a447b895101c6350c4e282bd06a6331c12688e9013e33b432d87ad0fae2d5475d8e69827e05a272fc73b0e6e0e0c02284b3095a372e88185209ae70e346e84d43803a1e3478e48439b9e200e421880299db16bc6764a9b95361cea6a0c52106fa3f44245910299db2b4454585c893ef147428d8d131ef5258e18c871c92bb258c4fb895c92c715442a4896293ef155c2a889f691a3122c4684ce3845a393266fc27f033207ba65bc51b14bd30a619480490ee605e42d38cdf0af23902603c25d04b2083a5fccbf9174e41725fcc9970a6e26625d5c6770e7d2a468ad84ad22521a323fece1b0f0a20fc3fe452b871a374418e873f17d614ac16f81bf1522017a295cbeb00920c7416f81bf00be12c425984ad08ea14ac2ae4a91896609b2243c483090e118a3fec677003a1ff439f483f864602d40ba8c0a8ffb386c02287350f1b13bc6a142e9837e017a16ec2dd05d2425c02180db147e295c52e8a490b5e0b74519862305d226ac32c88f712a21194450886117562bf40d685088c7b230c79a45098fd61cb41678c2885d328cc52d85491062281216ec7fd212e036c021862314b61ff4548862505d225c42a28551142e28142b982dc85d3036c021862314b61ff4548871d0c4a2cc45028f810a6e285c31e886b05e6295c51f8a5d0cb229242d7892911ee11945fc88b510c62eac57e850908361efc0c482e9058e17a4587878d107d2fe60bc8bf9037e16942778f3c95233c0c4ed47fd808628fc52485af14b622844308b8b0ffa285c29b8dbc94571fac3968e6110420dac3d781890fbe06ba3fec043147e29242d788a110c2297406d8a5715fa2eac2cc865911ee254431e89ab035a1fac396872b06e20b3c2528dcb19e918f602180db0c4615cc52e8a3f1492295c4308afd0b5e2eac32c892911ee254431282cd0c7a0f2416e8a0516d60b2e3f5872d0e5609242b7800b05961eaa31ec04301b6188c2b98a3f14ba295c3f586590c4a276c3bf8e570ffa18f44e249b7945614f450642dd960e0b72236c5a508da146a4a9c1e31ec10b764a9851b05ba3ac24cec2fb16b1240611a819a8ffb2cc428e851b017611b46cb463d954e0b742af8269021e301a2f8cfa71f2a0b9216ec1bf036a3eac553889884d313bc2d140db84d2187c4f880db14b61ff416e8f770ede4242134c0db0ee209a21d6cbc70e6d036e52d83ad0c3e27c484883ad0c3e27c406d8a5b0ae640421d6c0db0086296c31485f1138a09a41d68a33170a20c47e145f1808618a44c780db147e29242d78a5b04d218f43fe8901135617c41888dc51cd21c743248f1f114e0074437899d1a0a16142c4909c920328cc1c790168ffb3fe406d463d84d2010c31480db14b60eb62b98a171c2a05e485142698086036c51f8a490b5e296c7f688a110c22e2c28d8ff881b7036c3b88a5b0ffa28cc31e87fd14660eb413489c514b62e14418cb31202d1ff606d8a5b0ef6385c4f885591d0225c21d6ca5b140a3e0c50280db0086296c1d6877b1c2e18a2371cca91ed21e22134c0db008628fc52485af14b609a43fe85f10dc6187c50289f1208a32c480847fd954e42947298f1f113219b47f146e394b60eb42f8463d8c3e34c21d6c61f211d09a606d8a5b06ee09a41c78971214a0eb45488cea875b296c2ac89f084d3036c52d8a050a6e154450b89711ae63e0a06dc043147e29242d783ad04d227141a88a5b01b626ac56782bd196e1c743cd898f114202644308b8b0a42187c84c40db81b60eb40228681003a146c06d8b571f850b2e20d850d10420b2c164878884d3036c13480db075a3c6c3408f1084d309a47898a32875b036c16ec73b0dca1cfa134cd3714b5036e4ed8043147e296c5248a5d19c622d406d835116c629441348f9b136e0e6439686491ca6157400e8e5f0a420eb434a863d01720b7444c897103360c640e88f8484d329741a88b6314a209a41308f3484d329741a88b631f42294206dcce3116a20c440f8a5d13b6010c51f8a5b11ee254406d89c506b2395c5b1864918c6198c33289b70a0e157c0808901146635043d587af0f5a1fcc3e287fd0dc626ac5678cb7057a1e6c1348ced22611b8e2ae848b0abe394c00e8e5f0dc618f429083ad0d8e409444c4901803a240454149b7938a292452d8a05136e423a721c0030592061c19e8341074a04124dbc9db0c3e263c7f689b7113d036e0218a3f149216bc67188b510ee29744ed8a5b11ee254419c90a518c6294484a8a770e5a26ac1b5812b01b61b943738ae71c8628142af855d022a11fc2568ac30c6e017c351825f05be0b9417980b90e3a05ec45085a910c228cc725856918e1390e52e8a51147e1fc42d18a3281b7010c67188b514ba318c4ed8a771356292400e851b01b531c60c38ec081b7425451f85af140a3ebc5028a5d18c628fc52d861f18e227c472180da9f5f)) (q (ReplayFast.packedGroup 6 0x1d9438a81cb141e128c2bb8e172001128e0e580430e2a3eea106c31111a5082e021820d04161e8c314420b8086082c38a852a85bb1294124812b001633d42868a2a841b010c55a820b85ba1ba41068043094615dc2af8e171662157408a810f0c5205ec2d486e70dc212a43aa8e3100be0d1c0df820a8947010c16e871514590dd6008801310910b7602183750f460b745f8437586ea0b7602182dd0aee010c472861f1a8a227c54288a710de228423286e90e2a41fc28381cb09461a1c51e44a38396010c472861f0e2a141c6a288a108ca3eec3f588e11a8a128c45042dd91ca187c02186e920fe0b7410648e5808628a42bb906691c3273c4cf8a770c923c4225fcbbf124e2d8c3288e4b004a12941a8812b04920d243d5821b108a18d425f86368dd3010c3a286e88d0f3eec64388e509471fac4308fbd0946392c58b88ef0d0e06ac49746e980861ba4678861f008608343ac82dd8396274c6a2889f150a229c43788a1190e0ce47de871505ba28d44c18a0b133e0aec47042dd85ba351444f8a85114e21bc4508c8711ca157423f8d45114221d43f588611f7a3efc2518b630ca2392c26f8d41004a1294095863704921a8c4988c7085bb351444f8a85114e21bc45087eb190e0b743f58bbf11cb291c4d48a15131a0aec47249d3949e268c4e983691f3135065bd84a3124e2d8c3288ac31c962c5c252837106d218dc35181a5126e3b02678c0430ec628a216ec2dd14792a2e38a804285bb273c5a8899e841b010c10682dd151633b62bb83c29517010c10682dd20fe2ad24e1c06d00de1adc1df87548b8f3c0424b42dd8086171c16e87a389ea3ed216ec04305ba010c2e38577041a157c70b855d19ee148482081530292232c3aa45c780862ad402187151f3a010c38a81cb1452187c2e3871d0f46270c6a245c780861c5428381cb11421fac2e38a2d966223f2514d0b10085270e47e82f3003a12cc05c8cf10d211e8e47e8fe50c3e29ac6a245c79f7a3f94232861f1a8a321c4508a63161221847df87a31702264c32885c71782268a3d1c8611f7e00944c889350d0e26f2106c043041a1ba6372801d0ec62a2a106c0430eb21b9400e87630396083445087eb0a361ba481c478b8a92280a374cdaf138628a45c08651134628b46f089fc841b351430f87a28397010c35581cb0dca1ba437388110cda0834662878b076a39b2662c577174b05dc2d4478b80861ff438a878b0b1629b41db8a5f15b737fc28e478b8e2a2a8452f420d839619bc0218ba5041a15dc79a420d839620445d2810f00861aac38a866f0cd619241068f3514fe158c2c68adb092630a44558ea5126600447f288490c3e1e2c1394c29877631e40334ba583961b940218ba50aee410a5d2cba517e32ad40214ba58396204402187150cd619241068aa10aee3f9430f8d4511421fac5d28b811a212e964dc89bb0b5e3a325c0c9930e592a862af810920a5072e78881ca928b25142af40db8926036a4a2d0410a41180602d805d169514ae30f8c3a8403124c10041cb8396187c1bac04305bb1c5461d41cb808618a40e582dd06ea1d9435587fd204e1c543208ef320da1d521bac6ab0eca1ff48138d6f170213ac5d29139092625140078e0085bb010c35583b5154218fc5a5848b06f635a20e5c043106608340e583750c5200740218db100be14ac2bb876309ea0b742d4452b990e351444f8a850e2a2fc475e8d11114e21bc4508b090a56270c5148d550a6e23944bd452b8e2a18021bac20d0396010c5a5810f0d561c543208dcd0abe08d42c6908c8397010c0e580590d560dd41298b768397010c55081cb0d56332c02e8ba51e42190489c8d110926036c29590f88397010c55083990d56332c0e5805d1e72089c35587451e423444729855f221e43e25c0c6ab0ec613d488a4aa180861aac772420d841a2a8468d88109543007428d820c95171c5413647fd877214ae2c68754841b010c1068ab481b71d4406d424d81ae00ea106c0430d5615dc3b18d490eaa410c7908fff0c8209341da8f371af2380c31482df041a2e0216ec12d0abd09363b186ab0aee1d5477c8fff0c82124c06dc55f221e0d1c1df404381b6010c52d824d14662a2c7fa8a0505ba26ac28d841720350b7616e804301b618941268a330ffa2a2c52d86230a56405a545c24d1466296c16e8a8b0cee15245028d2b202d2a464378bb50d3e39c413386d695171ff412682dd01b600746a0824d1f851ff61268a33008628fc06d8a5714b60b743c287fd14a22a2c5678e0d082e15246de4a8b94b623a672f8d368ffb276c51f8a490b5e386c4d58ba7114221845c587fc907b027c54547fd9f0636f2126c04301b6296c16e86230c4a0934614877312e235ac280c545142d09362cc8043147e292406d8a5714b624a44a882dd0c46119431289db049a294432586970a0220f44d58acf174e383456f88a7113e127c5da886f150a1b5c5cb828f080e1ff241eca5113b6295c51f8a5b107a146c598841712e20c64706483d94ae29245288697147e296c815915b107a11fc71b8aa1201920f6191915b152212b4022450194a21a5c32589db0b3224a44a88465003a146c502850113562b3c5d38e0d15be229c44f842108362ed44378a850dae2e5c14787fd89761384426883d0f6e331422745018a3628145288697163e) (q (ReplayFast.packedGroup 6 0x128a016c02f005a1a24788402d805e188c01680398abe414c0a4846c805b010c01786250c4607ac3c38715007200b2101c2a907f100b638a82030d8629b401682738c723c42101d0531ca6157c68a814902260424245806500be443c11591410552098410183f880731e1c1dc83e307ce00e20f5c043005e188c139871509d207ac62a8689003a1894265855c8b8f04b42d244cb899212fe7698fee88c31fac43a872d17ba18cc34b89bf1cae2752139cbf103d700bc62a8689003a12fa01ccee311f900be02180390c22433402180390cf600e43088043219a07ac4e080390c2227b4309898b148a010c0178273201e1c5452689d7142616dc2e3402f83d617a450089c1007218444f6861313162914262804314b200bc38a8a13089213f430082c303b211844eb86e11f1e1ff434a86ab0c163d7c52644618586291423086e7074616dc4098a4d0d56132a300c9c10d6e1d543008a4d058607642db8d4b17891b9e22e8a44805f07ac01c85e9008628043b18a2f0c2200ba372c75920fd1b8635c83b70ea9171e2248460897f01b44a2446188ba205c5b241eb8072184402185c703d6161c2bb8a6683d7010c01c8611097e1b8423081ea8dc31aac3348e291fae190479082350e2a3d14343caa700c919ee23088330086118433d81ea88c31184345467b8d5619a47fe44bf808612fc2bb80390c22161c53345c78cf620ca25fc0390c22010c25f85c70eaa1b843aa86b70d721c54533855f0b5218f60a4812d21b117ce0a490408b8f010c38a80390c221d8c53344bf808600e426284bf0c0217a434385f307720edc2e341cb8b6e072a2e3c5a30aba13cc27685c68be71c541d086110c2617cc44f8a850186150431e468780861c5401c861114cd19ae241805e8c7b1ee4182897c8c031aac334820a8bd300e4293c4c50a3512fe01c861100861d8c2d98039098a0d1e2af852102a64102105cfff01b7190470185e08073010c06d8e1d0072010c1a38bd10416161c2bb80db0a4e0eec52f84bf0dea1a44295c4b30a3512fe02183470b0e15dc25f420b8072010c06d834717a2149c1dd85870aee082c52f851b003a12cc3488e31100d082e4eb8a591476293432889a714ee22d46d1820a8a4f3734408810f15390d1e01c8a5901b628ec5228043068e1d941da87150a56284a1a3c039008629645228a3b068e1c545e7852b0dca1d8c25fc01d196d123643087eb10ea12fa1a3c03913ae010c06d8a59148a28ec2d783a107760ef47c786b70e2a284c1a38a0109fa29fc52685e90576269c2938567154e157c2ae848d145e043c1a184830f46017c31481b91f4d149e52285af177e14d445a89ed102a21b430f898b05fa07642f5852705e117a652686511aa63adc20f856713da1e8c517434780860eec1de8f8f07b20d1c15d89a7154e157c2ae848d021e0d0c241805f03720b7c78a82031b110d1e02183bb077a3e3c553855f0aba12340878343068e120c02f85e903723ecc6c4820305bd17a652c8a3b149a19444d38c692016362c5b38b1287b3124431e40db8086036c3ac907f2006010c3ac83c284e719ac41940db8072291451d85af0086296406d87650e2a284c2f48a0109fa09cc801852a84e71d944e08a5907720edc7c78bd105861adc3df87bd116a217c30084ed198a09cc52686511c963a140ce89a70abe41041ec460194b21efc45a8a01145e159c3f88eb7149a192462345e98072010c06d87650e2a284c52c8a3b148a17a429585770072270402180db148a28ec52c87650e2a284c2f4852b17a20b0c2d78601149a1944343881310d63f9430f898b03b23e1c2f589a70dce0d446a646e7948a07645268a59147616bc6c58b63082e22d453587bf12da0c0c46d4687807228ec0218bd1148a16bc43087eb17162d8c1a886e88c03010c3b282a715b6204489c8b4a8a5716bc29545e98086036c01c83b9076e2f44829427390223c8206dc03914b227045228a3b0b5e010c4eb82730aee1d8c38a8a1301b6280427e85e90a571d5429586ab10d6239452645e986b20e8416187bf103e333a06dc04304e61d8c2bb803914b228ec2af8e1701b615745268cf70ca2411c34a875502a62512295c7550d2a2ca42f489ed03b2187c4c5427384e600e452c8a3b1382275c1ac8b63116a2024537841700861c54343898b119a09b44d342738072275c52c89c1148a010c52686ab0e2a0e8c161827309970d643f5881d1cae0cf43248d0c84e7204c22e820b8d0e262a06dc6ab0eaa2a8440886410c7e3ffc30080da8073010c10582730aee00e438a8c3b09ea0f02251c2c3104109ce5f880398086082c3b287150072282c53185771c2e15044f241cb913e2a14453886f11420c140ec82c311bd00e6021820b0eca00e42bb8e1720cd00e602187150dce238410580430a561b9c251876520fe1c540e58fbd10c22e2c7ce87eb10c2010c1da83390eca0f243288e4b124e2efc5b18e13094a04ac1a8824911ca162c2c686e90996004c0088273007206ac00548e589be1a543aa452b8dce010c38a852b11c3228447e8b31190914ae021820b0eca41fc38a8f9d0086082c3b281cb1f7a21845c587eb09461c545b1852b06a2162c2c68a6d0dd3010c3b283b7054e2b6c1fd83ff18e603bc29046e780861c54343c61f1fc914ae26f86950ffa2512251c0430416) (ReplayFast.packedGroup 6 0x1ce201ac02d008600bc01a8a53138228ec526864b000e175452285af0aba414c23f8a0104e621dc38a82c3100500d601a8007008617a4147802d000e010c5228a3b005e27045298a8b1426275c4d38353057a1b0c3608f8f02761a542d7894b124223c42af855d074a042424586390306017c00e900b047a146c1d181cb1402237c39c8b2d0bce106c210886b0f222c2466387ae851f00d400382e7051d0e9672984c685cf17a4021428f8c92007401689d7148a28ec2d789c1134e0af4545855f0202146c50088030746207c83241cb851e077c1e88e7115aa20b201ac02d0c5e275c5228a3b0b5e00bc4e08a5314b2196472b8359116a22bc0e5886310362bf441985c8800f00b40178625008600d400382e70d921d746558ab485cf291410eca591476294c526864b0d2e137c44586d7051a157c2ae847f158621dc43c8863116e2bf47b18c39033a0c741a882e720820ee40a483f88207029441e4007808600bc01689c114a618940f8803513ae001c3648103145e28ec526864b148a1a5c4a5892111e2157c2ae810108fe09cc43b887b10ea205443687db11161b5436b84db0e2a284c5cb82c308960cfc1e68aae82070e8c4eb4007947629343258a450d2e16bc4a5892111e2296472b835917ee22d445b8d8b1582072c1498863176a21e410e8afd0daa09cc24f84090972373c42587e300ae1e6400381af074a040c1608f6491bf033c04f8dc28537443c16e8f8e806b0a6c02180350d922ad21c8c3b707723e3a14dc02d147600bc5298a590cb2270452285af0c4a010c2af855d0202122c161884313ae1c54509829b134e237c50088db072228ba46fcf37063a414c8ab83b90292080a46dc5671d710a6e0168a3b005e294c52c8659138229142d78e85116a218c4018b8b0535210e16183591cae0e8c6ad4833924223c416183a3067e0cf43df81870482102c0478e449007332450941cb851e1a7c5fb402d808600b436481cb151629a23fbc843052d1fc650686971421072e0e5804321aa146c55a47b980da28223c3c44d172d1d6661f855f0dd30974366c13100bd072e016804303961b263ad83c28397010c0e5802d0e860f0a2f4c7431c3512fe1e883d304ca04f43fb43e18eba322a1edc4a51b01072e021802d006a2ad206dc1e31f9900d62af90531ca61574084848b0cee443a016c02f01b612fc7ec8043005e12fc3158035005a036c64c81cb0ece1c541cec6cd0b4d0e463b387550ffa157c2d3904107b60f8417041cb99320e7438a83911142072c3f588750aba11fc2f4864d1cae09cc4e845e997ba33f22eac06d00d61b2225fc02d0c32010c25f89ef0e2a407225fc02d0c32036c262802f00861c5488f84bf038617842ae84ad1c5a0c8c6bd44bf94f62284453886f1fa60bec53e40db8086036c3618035005a00bc62a85e9098a1c542e384bf0c16178412881bb151e131a2e3c013001e2a4a06dc043006a00b42e38c55098a036c2ea86e91a2219cc33a87671691036e262806b01b619d430545d5808600d401685c718aa131437486490baa34742af9041025a04c478785a705ca1c743b388a10fd62e044c88a7713591ba631f80db0916124c16e855e8cf71b04623460b9dde1572300c1750b49171e01a802d098a0efc30c802f229a15742af848b0566171c02f45e9898a32641e0862a8ac316dc84344c79c3e019225fcd1d0c7204242b043c195060efe0e08cba8397072c5214035808600d455a439d955626ec4df869713790b7688c912f00cd00d60168c99006909ce2db8c248397284452581cb131100d6021871514cd00b601780430c4600b4139839d08c2010c0178623005a09cc1ce862505ba1c541df80351fde09a402483c102de169a1e0c71d05e63a64720817902ea2fe4265805f0d860a0c13e8c07037e3cea01ac7150d2a0e740f888a1113e21d401a84bf0d863b341e044bf9f7a3f847d88cc0806b166401a860087833bec749801300223d4c00788ad10920b0c27e83c0877f0e7436084c709a21a2400e84be85bb010c0178623005a09cc1ce85990c4a07c438a8755077e182c2f4871d1fde0bcc134804905ba0b2c0ba81791616017c5fc81bf180e0b7a305c6010ffa3a7a2f4c8a10fd6218444f8715006a1ff41db80131df60044007846d177622b442482c30e5614341e0c5af0f790efe021802d0eaa1c54017862304e60e74036806f09d20f041df439d8abe43442d38149128909ce0218ab5005e0e742f482730d9201ac82942738bd209cc2ae45e9808600b43aa8ee120a50e760369052805b0e74021802d08c31c5481b43e385863bda1cec04307c61d9c016802f0c020e747f084610e2a17a2230cfbd0c0222847d484608c0325244738a4313a23bfc4dd439d80861d0c1ce45e99e064172265cf0311550e7602183e30ece1664016802f0c4618940f88715006a1c7480682f314ca20fc1ce82df037e303c02f439d9532094c1ce403583d62284453886f006907ae4718947147226e477f89ce806b1fac43085af162e132c01a81ea85bb3904165c14d02ae03f20f5c2dd03d6196457e8eaf1cae3a1425289370596272216ec7eb099626fc4d68a790b5e1fac43089bf126a3acc57e872d05ba3aba265c72b0e5e3acc32c835913a9128e401829688db003c0088db710910f9e18e8d6687c700b45f841eb9fb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x335c4d5870b0782203c4698988851f0a3c5058799098e1d7c51f44c7818628e451a879900721c9417989cf137216ac16184f7065e0c944b2899f154a2054799428f851e102638689c4851f30842638409051e2832204c4c701861e64315875f0812295a263c0c30f3200e4263882d1486274432c8e5711721e844648985065e1ba4392482d898e1e6406180390c561d7c76b86e98aba157c1cd8f890092034c2d0847c8c57131c06180390e4a0cbc193870d0c55131e06184c71486274450689670cb20d6439688b5102a17ce16182ff16dd131e263870d142d131e2d785f30b5e308406184c7064a1c3476b44c78e1a131a2f9c7991842030c01c87250ebe131c374855e898f13f475e87bf116a2e041dfc65914ad030e3cc87750be60bcc61080c31c2e0c84195832d0e220efc75e882d098e1d5c4d9482d8eae2832263c5af0eae277c4cc84c712f9030e38887990be6308417980c3137626e44d685af105a0c9c197881713223af44ba8883135d20b64d9853912ad030e06188258e1a2922061c0c30a9f1c3451f43bf941614e44b240c38f3217cc61085af0186272c1ac854f064e0cbc40b83bf13bd153e4af88170a9e277a061c5af184213f44128327065e3af44108813102e14d406148258eae205e3ba8e168be71e643ba85f290070d1c4be47998e1a1e623fbc53912b11ba605f82e105c63e6c37447e384ba017a05fc093025e02fa313c30f12e117ce01c8724898f0d7c56940398072001c28e855f0a3604bc00e86771cc5001e003870d000e00e426385f30ed61cec39b8af50262157a2fac73b169a0112263c0070072131c2f9876b0e761cdc13085f5072e04d42d345f58e762ae457545f38f32001a263c039000e17d42f984c68beb1dac39d87370bea0112263c007007203d431384c70f331c446e344c78ed61cec134804483071db458c40f58ed23caa01cc18300722922065c8bd1a7100e60c180070e2200e4262851b000e00e430a9082807303d400384c70c42032c01c870d1fd5131e26380ca8eb33eb44f844c78a36414c67b8d148197001c38680070f32188406543c18eb22712065c0f50196001c38890791d7a131c1e085af0cb228144f88cd7083e354a3ccc0f5019629744e28a570eb328fc4c789ab0e730bdc475462b94ae29744e28ba9147d17ce310889c8bd319647c345d5940a0b9e3e68a1681eb0b9c262851b01e90b9e17380f5000e188483345ab989626e2173c2e701e9137e34b8a5085cf032c31380070a360074218869304be1c8c71640f585ce001c07a861501960f7c30a871f0aba168c25cc4c309520aca07ac0070e2203d2181c25704b20b9207ac00701ea09463868a5c81eb060c51f80f50196001c1288621140a27c420f905884a3032c07a8303000e189c7fd8779064209a45a48f3700b23d3416f825707f6100c5c6817902e202fc820801716f103d6181800701ea27e43868a0b000e0944310853513c909460658a391372001c313898304a22f6a07ac0070e1a03d2204c659140a27c420489da81eb032c4e28007097218842d784c70cb2281466b89f1083e03d2263ca1113fe14d44f544b9800e1c3400383030196189c76b82518ef20c841348b491e6e0b7c0dc825104be095c54786410c8a0fec2018899051212440b8800e86eb003c1ba4409a0762eda181c00705371c346e340cb800e1c3452480070e1a186c30e804d0c1e27c44e2840905361c4450b84491fd6285c4c7814b123a0b0c0ec897110e20c0c06588248813001c386861b079b1c44841414b81720c9c0a543c193ca27e429a8a0a877f25f44e5899906120af45694347861e2b4a01ec19500790b9e38880068537157c31685f30a390a3e29a89e6843b120c2ae41838e1a001a03dc14d0b5500d61a38754805b17543fe4007808600bc0168007006a294c526807b030618644f6871514b2193452286970b6e284c595886b10ea3ec20c1c02d131600bc01a807b000e13140218715149a29144e08a531426060c0ec9057058621ac43887eb10323d8c535896d0397032c18182ee8307294c81f8a0080f7010c364800700f61864514407b805a262c01780070086403c4eb8035138229345298a450dce205c82b4035800e131401689c1005e294c5228043006a19c480785e113ae233c4d3835300f632344c5407b8ce217841df81b71dfa122c3ac4035805a001c26280431ca629fc2af855d091600d43618f8f022604240c14035805e01ec31580430aba122c2af8a7f1ca600d401680070e2a0a6c68e8c990212072c7c7407b80861574245855f14fe394c01a802d000e131403d86c31f1e04241df805e80f7122c14d8d1d0c7604240868f8f11360edc03d41cb876e305c3aa41839136017c0dd8cba806b001c2628183078200b45458034830700b452c802f21ed00d630c90a0800f00b4522802f0086189401a8183043a00b451d802f14a6060c526864b138200d41e480070d2a29142d7862503e2010c3ae8cab0e2a280450982c309fa1ef43df8cdb0f6a354c42f888910ee1134548842115a21b5c13982450fed060e01a804307c200d4021802d000e1b043618f8f02761a545228a3b0b5e00bc31289c114a6252c4788a590cb2394c2af855d02260424245863911361c5402f818314260aa4161902106a21cb445a88b710da1efc54885e70a0a) (ReplayFast.packedGroup 6 0x420c0ff8c5d10e10efe0618577142e030c2bb83bf0b5e28fa1dfc45d09fa030c2bb83bf14ae276c52e8a3f06b2196416187a6877f1174061857709fa1dd44ed887105861584410861d10260efa22ec0c30aee281221cc0c30aee26aa14dc29b14bd09e60e18409040b086410a827903dd053e29485ea800f001c052814f0aee296a0a7ca5f014b001c0a7820501490fae3b58c9a840b15dc10283eb14910cae1958c2a87d716bc3bc8a3f21060f7e30a8518840b15dc102876b0e6e29242d785b7061728fc3388a50840b15dc5248577210615dc2ba8579040a0c2a1a3c10d02710c2e50b8a5d087236b40188c5d0092167c72042058b6e16bc18541c78eea186c39284f5073a1c0c2ee801104ae08140e3430b9eba28fc528866907390296003814f0aee2924003814f0aee2714003814f0aee15d4052876b0e6e1cec130830b21523bc43b88aeb107a12cc2588a0520ee15d42d68d2907d61c94310892f0ac6118c00b860286171dac39b873b04c20d441668be3072e04d409b83471e52335c50282bd0f7a1c2c402881906160f7a198c3310e490f7e4ed83bf88ba263a185c2bd1da20c2a1a3c76b0e760b3439b8261072e04d450287a920ed0296003814f0aee29742bc85750aee0f7c50280a5068e0efc8418615147d0efe3bc828f18660d7c15e82cd19ae2bdc6924347857a335c3de88af077e3a12052c3df140a0d1c0528a170a6a16ec307861b13c916ee3ab853389ea31341fac04b1c790d1e1478179065a0d7429940a586be0af4052861d0c361d5c4af897d068e277a052c35f057a02947a9895f07ea277c626880287eb0e746268ddd0c920fd44be40a5857a13f429a87bd115e3a1432489f10ef213d470a80a51bb914ce30e804d1c810f7e50283df142d1466018872487eb0bcc5e5430b93b60c2c4b843df89fa0af41668a5d06be1ef445788050a6a2e047ae864913e20e7452b89db0cb228fc30a862a873b1dd430d84f51679053e003814f0a650d967018640829f1c3474b82cd029e2e121aec32d1bb9082e00780130415053e1ef80490c4231f42ca8159029e034a149c00f0026004444a420b802222b2003c0c31292001c52d8767073902961fa8702800f252400380c3113a296a003c0c3148a1ed42db8a4d0b5e28ec2dd85b9138229644eb89491426280427e80070a6a3fbc4f6820b14a60a4c3f7811d014a15bc7308d1d116a215440485190bc60d72149c5af14760af411e866105260d8445a88b710122ed41b2898b00921b6c26b85a508fa05d4219805e8fdf29641a982bd124223c44b3856d16a222d44578809102a206c3f7897511bd1fbe3ef87ef0f2125d63e887f519aa44c24b3c353057a24844a588f112ae1e5c3d588050fa61fcc542881b2262335446f420b818629143da85b7149a16bc51d80071292082c52d49578f561ebc3c487df0fdf027c16982d7061206c2105c6690ec61aac3aa86f90c7e082c27a90808f6b030c4e08a5913ae0d4c4a482bd1426280427e8a45129623c400387bd0e161ed445788050fb621bc185896d0e5a1fbc73084a70a2a14d416982d713da0bcc184819d0496262c3cb87af00921f4c3ef82151c8607440d8865914a617ac27a8c1c9293030c52f41ad8cba06b456845098046142249dc3611c451f0e024913e8cf7044c33d4251857609421c5c38b0f85214e3b98dd1169a2baa068c2ed01a2033c7c8407980f2214a49bd0d30a3524d60098bba81970bd4065467b8cf644ba498c5c11f9524be2ce8f26922f0ec448b49278c762a5a47ec7771c2d23ae29b8f0c88db004c23648e58b3e3b1a14ec3b10539075e2db81d691c30af474448df85763aea469c7671989233e3618c2891930aa483448bf821e43ea45ec2bd22391b863b286e0913b15dc3644889859a402a24dc71b1af5123e037848e892b126c6e744118822125203bc3291d3901d603a807707ad220e33885dc90f71a7453946a38d46077c7ee4825810a44c2061c711018620943b5829a8e6b1cd449d804490e3285c4e2897113b6335c16188bf0be520f6256868c906707142ee482d899211ea412c3c301871c44061480f8812070c10c8215054607ba3fbc7790e4910260de8e2e8187030c14d870d142e00e4147870d0871094605182f9153d030e128803901860a6c204870d0fee1d7c76b47f78e1a00e43ba88170ac220323afc1c3064a38ba2b0c3270e4910e63e68a04881310e4386829b018615844e289db1492102450b462b8bba06745ca4409935600e475e8a0509fa264c29c8c0f0c5e00c452b8dad17a625c417a88df081219242ed85dd036e070402f8efd0abe05d48408c271f12308a204c2f513262e047448843116a22bc45c80a50f7e206c3d085bb08120cf22b0c70d138a10e43868a171356292450284fd209229442b088ae88730a6c06180390e1a205c50b8439149116ae1978724887310e42af8c271f1216ac31587f7139116ae3ba8725065e013407b81750d16454c2ed44398cd216ac60785db0bba10e44608a8e8c573af44e28993140a13f44b885f310262c246a5830b134516ae33485db0bba42040e081b71df9153e0de8ac889ef43f47018644898f04e40a6818088133b6425f43c1960a17ca061c2510e22153c20480c310490a3e3bc8c94818716bc3cc828f0ef2030c01c872505e60c841958ebd0e1a)) (q (ReplayFast.packedGroup 6 0xddc190829d1e9e060c20182e119c205e405f834c80571e6403d8779210600ac1d983b11eba031e2ba84e90b4500ae3cc807b0ef2420c1958869018e032c344802b0aea15e47ae80dd038e007439189171e3e12d42d68487125d071e3bc832b051e0fd206ec4ef0b3a3c7c14f897300bd00ae03d87990ef2420c43480c701961a243628aa704d23c7c2af8349022a043c015805f1f4a190c44c84511eb9032e03d87990716032c2ba8f5d04662c74070834f184e26bc2ea40cb8f32420c03d877904d239b2063c79900f61de4841832b0c2a0a3c02580c7019615d42bc8e3d09de167478f83ff069209dc127900481971de430a832b04d23c7c2af85df0692043c21488c100be1bd469340c78d0e39b203dc7992106031c3ba861b09ea01ec06585290aea205a03dc2510af201ea065c0cb0f32420c063861b0eea1c9478984f5038e205c2ba85791c7a037430d82091eba1c0438182831411071e3ba88170aea15e40e3868b021e1ea409a834a81971e6484180c70c361dd427a80cb102e15e4128cce713de0f12065c7992106031c30d87750e4a13d41c588170aea38f406580dd866203cc3d440cb8c3608247ae86af0e01031e3cc80c70196037412887b50ed62cca128c79913a60b9c12882811c621a4c02c8ce30bf90a062458f8d19ce0f14140864685cf1a1c12886751dce08cc31d8f8d0789037606580c70f32037448983831c621ed42458e4705ce19245248a5713b628fc4c785af1b7e1a5463c88991ca628a45f042e78916391c7f182011131037606580c70f3226f406e87b4856b16dc31a40dd8d0e364a065c7992106281406580dd05cd09467ff90af078a15e479a40cb818e1e64841845d0c420c94392876b08ca166406582511fc2292450b88f714ae276c51f8a5109be2ac4435888b172e1b54221844d09ae01e423988b5082e218c48f42518f3228141c5914d0a5a0b9a065c621064a1c943b58a5c818f0ce48418799018e032c12880dd1f6e1dac39d87371e360d0c55e4251818e0e848418799070e09444b740cb818e0e843cc89bd056a29745248a5713b626ac4c78369052a07640654251940a285c4ed89ab12e20da412842b58f32031c84185d501bb012419782cb078a01bc29640c78baa0374035806f018e0ce48418799056a3edc296c621009216ac1978e3d0b42390215ac0c70f32420c3b5873b0e6e31741a886491492276c51f89ab131e236c29640dd8f32420c15a80dd1eba15d427485eb069625542d245eb9eaa1692228c4e908a23c0486140dd870e037215ac0c70672420c3cc85eb1f6e1e6431080490b560cbc15a86e9221a07ba2f5c9910aea15e47ae43878ed61cec1c38f1b09de365a063c0c70ba903762bc811501b90e2e2bc838a818f1e644de90830c2a29a4063868f00de200c2f58017022e259c6d9834f073e016c24b8a4a8bd729ec1178349069e17ac08788cf0bb9200e037823314520a1c4018b1d14f5200e4018c0c94f7328c2148066900717ac72a468f8c2a26f406381ed1eba15d4553868f229a3d72347c80314f6177c21484330bb21a3c03445df9d16177a53dce8b0bb9200e53d85df0bb6200c7024a7b885210cc03485eb0bba1a3e6c4868e8bd723042f58e0494d318543cc80490b560cbc534806b1c82167c55380e11fbd29a615a81ef036e306c7038218949f13b42ba870107cb0f942d4428b84360a2a525c3450ac528b63458a2b82ee16b2489c34b0692043c08b8ce1122528a61198b1a94132b9c50445fd84be2e8a22fc761157e0064008845f0bf928264678348806300c44d540dd954e03740ae816b1b7527be13d870093cf2a9c11782251f56019a061c0c313890a7e14f907093ab0cb40bc8e4093a71dac44a49bd8ed63c5a4c9c9930bb612b402f49af865a3d024d6cf7d0c65268e33a8f349327177c12f85da818f0454063438b87160454553819700c90e2e035806d071526463b5873b0e6e3c6c25885a290ab3f8442a8a389313295c32c8a3e930b016c02c869293070be45c4497583de085a4b9c10f12cf42241a6495f8e061be413e82b089f311ec23c84af09f125263258b8291b70bd417e897291a30bd45ac41cf84ba073a467c261073d225654d873690e30aec46d48698eda2cd242aca35139e260c51e8aa3146d206616387908f6b1ed452443bf8462004473783be839333840e4825d1c99205639082de8cfb19f45f6480380b6016434747ef80b2071456547cd9c62017c0878ec28f6b276c52e8a5714a2263c83984df0eaf415c4348b828d0f19cc468462b9c6238cc17081c5016a017a301c5e1003a17722fac44b17c917ae087834e8bc7391410f4539877a0efa118c231022e2a721dfc115032e01ac2c686870717124c69042318d8608cc46784930c8d060e30a87248187030c2bc85750aee0efc7ae8a49030628141908779142e335c52e8a3f14ae420c2d782c30cb20cac41087bd1aa61c944c7886b10be105c5788539123a2e1c57e8a5112e2110c34a819d118a0e2c5b882df153202ac1188898877f030c2ba83bf0aee420a07ac0c30aee03d44e243bf8c3614a207ac43901ea0efc2ddc76b0be914a63ba84f50e4a01f471e43bf818615dc5028a17077e3b5c22ec3250c2e3c1a1dfc7750c1e15843e640f5818615dc5248439018615dc1df80f50ed6386c7de876b14ae) (ReplayFast.packedGroup 6 0x146c01a843100ea04646958d168233017c3ae811888e314b438680750a36105c01a8435084e1c4c3a488550b1a162c2c384311a56147402f809908e20e2c0138049002212d489c8c851906192445088610fd60e1c757899f1372238451e4471806a146c2188d2b00be1c3403a8417086a109c389874910aa16342c58587003a11c4312864904be096c4338889934e270451d8a59148a44ac757486794c623ec4db801103c63abc107886505e62cfa42ac58b0b0e08c41df88fb17a11d2638685870a3623cc01a8075084e1c4c2c6858b0b0e34ac33b8737003a1d241c59119004d0a0614088f2896b12d45294807937228f41af91448b9f01ac11881188a5b1c342c388f28573222453289a682f7019c11382b881db016c02c88d70d26124c89a4075806a01d42bb855f19321b242ae86890a362f2400e806d09d213242d185a508f61d9c09680ed02f501d628d807521a513761948c1880eb01d4386834596620d0a0e7c3bb100d03464f38de680eb00d464c80750e1a073c5268a53147616c432580d114b21c4c52286970aba11fc561887710c639da068c70d1476269c5268a530c9616c44a588f1006a157c2f5851b0aba2c1c087841717920d1478d84b70e2a0d24509871311120e8452282bb0b921a5c42f8b2d150a112c06843dd8e2a29b21a1c71511e5073e03a855d1d5600d4386851b082e426c7988bc9045201bc38a84c90e261374344801d039e30d447941cf9fc20f742968c851f6622840ce81cf10c2173c1a483b5068513762ae80350a36426c5e4871307ba1c5425b8f310452105c58385eb1e3629941a4873f0e3a0e8432488a1114e227c430886f150a17247d18a371472238c4a38915018628d44e78ef50d2e17d203ac035193201d2173ca55134a0d7c4df407585ce146c5f480350862109c20b870d00ea28ec4d38a4d14a6192c2d88587142628bc49088f11ef621544e082bd0e2629142e48d530d2e2cb442f88610a0a140c2268873111609cc15a84dd1dba120242aca3b0b1a162c723810f1136017c2ef83511e36097452c8cb514dd20de6ca88370929205e71885de8bab098434644878e1a161c136438791b6291a03ac9370b1a162c2c38075070e219a03ac07505cf1c342c390f280eb0eec03a82e71e3e121c08b834a890f00d42c5858d1e3e177c73a806685cf2c1c01a42dd87da0fcc72040758e1a1c4c03a8fe10b0e299438e88a110c23ef428d84170b92298a03ac075006a1cfc5838f1a80eb01d4344411383e23c5203ac58d0b1600d473a8b07092e3c6c72385df00cd00d62438075102e1aac17381130baa1c342af8c0f0ec629fc7298891006a3e3c86f866905b9210e1db86c30ea9205e2ea848700ea303c53f82b30abe36a424380750baa0b9c6078a7f05661c3408986c914b2157c0808e5313823e3c361881705ba192468e884311a6275a40bc70d0226121c2ea86c914b2157c0808a5305ce270451d90df0cb200d4421876713ad121e386811313da28bc38a853b14250b9e08980750e1a08c417383658a723e3a089c5d500ea1c4c386855f14fe394c2ae848b02261aac0178891102e215433482dd06c9044e46280750baa121c729855f0e2623f401c89130c16044c33a868700c9244e2ea905311fb175403a8a7f0abe08c408a87151e89231603a848714fe17542ae848b0566157c6d488c491b7290c4d089bb226e28d2462c5d510aa121c658807514fe08c47a248919ca615742af848b021220448874855a1be25121b2c3650bb9205e07a8f3490073a14324863f1ca6157c245910e8ebb19e46ec4739a2860d02381c9d1148e210c4dd463d86c237b476c4483826e17f203ac715090e175403a89370ece15741da8ea90a3501d62ea84870aba11fc2af86c90e261c3403a89ed149a291452c8a130e06294c3b18fb5090618f2381c5b70d2e19344d68c5e8c7b13b45e480350d7218f42d34075926e1754243848300ea2cc424d44838abe04542ae87631f6a13cc27684971e020eec6374075a0461c0c03a89eb138e26545d38af309f501d62ea84870abe157408a87030d92043c08b85990e26141c241823d14ca1c7445088a711521fac584886f0f42278c7e98a7716a20da427d82bb0caa01d48a388ed1cc9120e7d5839f00be120c2ef8f968e07175424386c9203d1ba637385f3209e262a243c715090d1a3e15581bf04311a1e0dd85dc8bfb2bd402f873f04ba17721a2c345157e1cfa2f5c75d0785177e008822f1cde0d222eac70d219916ae1918f068b432fac6ab453382ca1cea296ca3d135237144c6452994b2270442189d6896b28ec52c898b13821ce44d3449d86e233d2243c70d1fc911ce5268a3b0ca2296221cca3d205e45121fac3690f350f6652c89a711b631a458943c188aa11ca14fc29f1c810e2e07384f8870f162c2c68012868740bc42a42e78b161b041ec429f9cfe05fa147c69717dd0a06056851e84d30f04683425199ee191a004c0090a3508e635f864684131c3c01541c7942e26ac44889708307295c5c1898e81eb08b4337864081bb016c62b40cb84520d32061c2bb133d029622a8429118900ae3868711005501ee24e8349069e096411c402b8f321c6c841802b014a03d421c87790642060c061402b8f32420c03d802b06ba186c299857511f900ae3cc807b0ef2420c195802b15de))) (q (q (ReplayFast.packedGroup 6 0x18c5818e8485070d0c0a48577007a1c4c1dd87550d720a0c1a48351051e29345298a450c9a30e445b8879068b3ea4139428f807a05242bb83bb0eaa1ae438a8343001a33bc0a4857707761d5414183490e2a1c4c006834519820d440a485770c9a0a3c26b85a2868b00347a54343867629640068460867722740a44333801a40da173cced029100f638a803c85430afc0d882d884bb235449c8eff136103462f38ae11e05030e3ce8f02807b1c4c00681490eb61d9c3b1825d140229345098a4514b2294c4eb84fd0b6e193401e89c1058636d472b403d84ba1d0c1dd8713148a29340a4876314a61a5c3ad8a590c9a16dc4a5803d14761234068886b111622dc7ee887903a2030a12ec713001a05243ad87670ec6166412e827f80f6236449e89b31422272c77f8a1484bb05243ad87670ec609745088a0f1396285478188a10fd6034212ec71302921d8c006875b0ece166403dc537054100f61dd81490aee1d6c553876300f609fc1a4803d0c060984378403d829215dc01e825d1f5501ee1dd81490aee1d6c553876700de0b9c12e8fab00ce279c0de807a84bb09740e740d1829215dc61c835101a10b9e1dd81490aee01ac0378e5500ce3eac0e782250bad0a8646a8a0313fa27ec4e489ff0c9a0c0438e85410d2e22844538adf0fd621bc3c3807885170af41a9833a85030d845f3893a84f31d948894195832a07ba11fc2fb133108be087866a83c7070c19182de830320d43f0417f81560cda0bec9ed083e28ea0a4c70d029105ee40e815186b2333a0a4c00d1569049e1a8879a8233012413c40ed86aa0f4411f833a81871b5c31a8035851a0a2a00ec73b0b421cda006c035001a1e8c00e404f8ec6385a00ec01d14fe1c34061804f001a1aac44883dd1f1d030e027855f003a08c40358922809f013c01a851b084e1c342c6858b0b0e433a03ac6ed04ee1902027c00d006a146c213858d0b0e007438688f31c4234ac6f78066805f270437489d6803b1c341a2801d0e1a00d4006802f0dca146c21a8431009e15743b2911b179213ac5a386f9055a1a42027c51b21a6007419c80350a3610d420b870d001a1b94017855d0abe2f242648713022a043c27587151f1223cc061847b013201240938075134e11cc15d804e80eb299438e88a110c22c244988074818705fc061401d8e1a161c4798b31003903760248212805f1814017401d8b16163400e800f01da037487840ed803a161c386828081bb005c00686e5006a045c72383bb0696125c27884ad1eae037200ec58d0b16161c3868b5d01da00742c5858d006a10c42138067102e43c2076c487003b16342c585870e1a2d7400686b90a362fa401a8431086a1b94386801d0e261d9415383b7005e1bec34886f522210076386858711e6146c7bd8035084e019c5f49111006a003435c858d0b16161c372870d0776177c087822f119e0e7c6c2807b003a0a840f186fd066611bc72040c38f860ccc07c4075818610e2027c3d913ad003600685770abe439c03a800d0aee1574245870d006a3264364855f0202394c53f80ed1662146c28e8417009e14e40a487130b4e1d0c3b3910f0c921c0c294900d114221847578346809f013c7c790411b261c4c1da89351566132a076c075001a15dc2af803519321b2453f8e53009e1c3428d841701da01940a487130b4a11bc00685770d9201d453f8539006a157c0a485a70ece0e642d284d70e1a326431281510c16157428e80991a263af453280fd0e3a0ccc45088a710c21fac5848bb5070e0f0c34a863920420a3436c82e7228d03b64998d7f06ea3e3c75280110e2a11b401388b30e263a4c49a85af0a8a21946e2892d114e20ac5d38b451155013e03586c301da173a006c0350a3610d42188119001a01d40bd804f06860604349404f802a0e940be400d8e1a00d428d817b0e260464218842700ea013c00680650a5a08ac0dc87151f663a1c479434783d628f2006c51b023205ec027870d006a01d42138c551f1e0044006404f80ea00d42138431009e315421a806b04621b0c03391190d26097c379855e809f1c342f58dab008a2cc433b804f01760b9417081b5066d05ee08c80350a3610c403a85870b1616340bd80b3001e1b0c7108c67012e156c086805f18fe0606130825f172505f605983e11b5601147108181068e19da0bdc58d0b16161c01a851b084e1c340bd914f17a105ee03a80350a36109c2188119077e16342c584350e1a1b0c03391190d26096c130825f01da1d143a88e2d166205ec172817d07fe2e421dfc7451c350d0e33d855e82330d0c08c90e70abd0d0e2c3870d11e6388408cc07508e23154386834300ea00d428d8427077e019408c853908e21c4c3868715096918965298a3b14b21964444452da0ea157a25ac039086a10c420b8d2b0716017c02484b5190a228443087eb070e0f0c34a8caf190a22845848ebd0a5a201c4cf452d990a229c43788a110c2320c75e85af1fce17343cd8eb506be27621e1cccb0c923abc4cf89b9100628f21dfc715077e39e219ac33507f10efe38a80350a3610c4695805f0e1a10d408c84710e26109c20b8075077e00e41c580270092004425a9139190a192445088610fd60e1c7578a62877f08c41df8de2823300d428d84710862109c03a83c30abe046408486770e86443a08cc4710abe) (ReplayFast.packedGroup 6 0x33bc355808b1696157c09685a6811719bc47f86fa80f300b4031800d05ce05242bb8715007a18bc0458079181e210c0be817f0e9e072482d860b047a057410583471d7a04ec34a862f1142229c3f5881d176a21bc691853711b208fc4cc828118260d7c3cd8d2f0f9e1fcc66e9130841714dc644415d829215dc305817110861c4c0068f3707fe0ff41548257049e096c1f4831f1f662a3c04880bf02b907260168063001a0b9c0a48577007a1c5403c88431d9a082a0bfc1490aee003401e82e70e2a01e442187fd0b8d05f6006803d0e2a11aa045c71505ce0cca031c02d029215dc62a800d02921d8c0168063001a05243b3875b007a1c5403cc62f206e417412e8079058643aa03cc3010e3a22a43d0889f150a228440e807906b20e8c31e8bd716da00dc19e833f031a022c25f4079a1d60972031c9ff0e2a357201ec00d046214e4105871520b500b60a4857700c600b4139871300f2294c35b8755007a00e452787b8807b09cc0a48577005a018c03c8a530d6e1d541d0800d14022f3c27e84ed0e2629140368a4d007a0ed411789d7068a05f40f6898b1eb618a40ec82fd08a2087415d89a702fe06e40e4889a82ff01746c483d51c6605fc44d421d9a963fa20bec06304e601e4529802d0d6e0524276822f068a28ec173847300b229340068a01179e13f438a8713148a16dc036803d05561c0437f861f08be097c130817d077e354c15d89a680f31c5400680631402284c27e8713149a0cec52c864d148a1a5c2db821d13820b0c03c421d80c600b413981490aee08741d289d6843b018c478800d1402293419d8a590e26284c522821d058a0b1c19c8921073e003419d8063149a280452c87130672284c522894b124223c413f42738e2a018c0a4876314a629343898a450d2e1d6c52c864d0ece275c1398757131509ce03188f1001a2804526802d02921d8c529875b14b2284c3898a45043a0aec4d382c313820b1416386970c9a12dc490828f116a22dc431886d10f209cc15a821b068628ec0e183bf06fe08ba1dfc00d1c9a17c21cfc64d0d2e22dc43c82b5176a22d443685f50d46396c2f143439d5e17d44238494851f018c478894b001a280452681490ec6294c3b389d70eb629645098713148a087416182c5058e248413fcc3900f639841b587ab0fe61e2422586970c9a2e5c435886d10ea223415a8acd22b1087634b85b709fa193403cc7bf10ee0efa016c71500c600f47c78079051e2704161800d149a28040a48a1309fa1c4c52280070b6e352c4d3886b005a08744eb839102e21ff45938695170e262a10ec02d00c600f47c78079051e2704161800d1402284c27e8a4d0e2629146a58813029215dc2f9896d02de3db4842402d80c600f47c78079051e270416182e7001a280450984fd149a1c4c52285b70f7e22d452c8a53005a37aa03cc71500c629340a4875b14b21d8c529864d001a1d9c4eb8a01142613f403c89c11cae22d43898a450b6e3d2203cc03d00c60a3c7c740638e2a0f641cf81490aee01e41ee8713007209fc10e806304fe0f743898a0d0b6e00344f9806d0fe22be4475897c80c70e7c0a4857700f20f74389803904fe018c10ec6b7149e1d52031c27f00f20f743898343073e00f420f85370b6e05242bb87130072087400689ff0c9a1a5c2a0806315f2277479b897b09d20c74469805f055206fc7f8906f0421107e006877c84ff0e7c0a4857700f20f743898343001a166439389c304fd0f7638a8079001a00f40a4857707ba1c4c20f89f31ea6272c016854d17f62a244ef441f8e2600f403c83dd001a351c29b81490aee0034105802d17f6150454489dc87bb0d0c1cf8079007a1c4c00681490b3215dc39383c904fe0f744f989b306b20b0c1d1817b060220bc1e9815f0a9a3db44ef417b829215dc0bd43dd801a05242cc85770e4e0f2413f853704162fec2a0816f1eda27721cfc715073d0f660068cc0845f05242bb822e873f00f403c839e8787195432b87ae877f05242bb8fb0874b0ed455d8754873f003414785c7029215dc2ae84c30b4501e638a8078870f004c0078011112d0a0e4bb831b12b101e603c83430292003438987670ec61c9c2cc827e80f3003403c8cc080f7197c47c40798e260a0c25b81490ece1d8c00683430b3201ec46c89f30fe2272c508854d0c9a0c0403c407b82921d9c3b187270b32003403d407995be1c74579807886ab01e45de4283829200f4141800d0b8d0d0e38a8342868b19fc30182570dfd0d0e19d8332845f1574117855e851f0524141c5771bd100f60a48577007a1c4c38a800d06860a0c1478a01149a284c5228007138213f42db89a705861ef43df88af103e0d1452986b90dc21d544eb83a102a10d16161864d15e230e472b898b06a2275c151831d076e0fea147c00d029215dc01e834305061c4c01c828f068a0d543708d5c86ab1c9c2cc827f0d721d5413d870109ea41521a2c9f313fe1ae43aa827b0a821c0427a89dc851f0034660803d029215dc2cc871306861c9c00682830d9e09fc1db8755050e09f434a803900d63d2c147834510d614dc4758c36868b19340a4857710ea0d12147c00d051e16dc34a89f30a822be44ee897b063a085c0248fee851f193475e8063051e22841a3c71d0a6e08fa147c7eb1a9630e427e8fcf06be2662031c9b1132e)) (q (ReplayFast.packedGroup 6 0x229c71280f710c22c244378099016e0f5415d847908ea0b54277819d0356017c1ba85ff19763a4c82b838680e722ac7c78f530a8a24b40088013001e14dc45688fb01f60aec28e8099016e1e6c1fa835106a622940398e510e7e0f1433b876106910f5620b84351c7e212207dc0fb060222aa07dc2f30022004c00780271afe0c14415830705f624b449980fb168a00ec05c85b28527004c008800f004e35fc7a988fb0a8a2d14496423b9f1e08ec38b83d884770f547c783e70026004400782930aa641ec7a28e4904750f9e7c780110026003c01f802708f613d46fa43dd8e2a3d721ecc0110026003c01f80271e8a23ec27a860508f50f561338942878f19d477243bf8a0616f441043a5888614c20cac04918ba0cbc14f806d00d638f437b8e9b032a08621cfcd1b10b90e46502856714b90e364478c7a86cb02ec70c43479c7a31f42d1432b8ef20caa1a2c201129d0d0e4a0800712a10cee2598aea81fb056407e41f79b3a07da199c00713990b9e174800705cd0bfe1a6834902a6339a174cc6314b90b9e50d8a250ca2287a16ec905140d07f60fe89f4850f0aec14342bf83b2111c34e85ec853736cc753834a851f276c4d58e6714b90a1e1a9882316a909ce894805e84bb196c5d04245940a15340ae8a5a841f00ac51342078d0e017a102ca4903b239ca0f7c1ab0cb236720f3c6090c2a292451f81ab15f905b6203844e82af2b4436b85b5048a07cc60a40e1906228ca06cc57b1e8d035e6e085bd0ccd03566c782bf0cce02462df882080e310c4291404382b2024201dc03b09ba012419480fb01562d1405c804300e205b406a829b0a62114c11d4071808600ec7a38071050e0124306845908f6138c02f81bf055201da038c06f007613740b68329009201c43108c5d05ba0fdc796897480e300ec024832901f602e45a28a5e808700ec024832901f602e45a2804318fa18343108267144e163c52f4043807613740b68049065203ec0558b45012203542068049065200ec26e816d01aa2d140488287008601c206ac1b512a60042038c049065200ec07d80ab01721c5c06a862104ce01c206ac80f1d41010e04880190e2e1c5438885930086081423b82e881231644003859480770ca402480d501c21864310826702ae2cc406b828701220e340f3803b08a62d0c16f80e9037e081c02f83f9084a036412e8474812302440f780d982ae036406b80d501c21884133828702360ca4024871504e60a8c142820f119206d402f803b084a12247dc42739afe0f1c22b8377069a08b411a805f0076109462841ef8122038431080d502ae186459880d901ae187c19480490d1207bc01d8273036a40c454a839b12a635fc38a8a0514b61b1426a857b1f0507be143815716620354070862104ce1864024801908a6097423a84251e6e017c0df88c9217a07ba143c329016a05ce0b98c0a84bb40c420a84a909861262048c15701b2035c1948049012209cc22984751ee60ca41438c0b02e60972143c329016a03a41434273807606d44a98d7f08ae11d4271907c8123055c06c80d701aa0ca4024809101d205cc1398d7f04ba109401d81b512a509ce0378f0b003210940f788c900bd02460ab8b3101c2188406c83290092302c05a8287084a02440da89531afe1c545028a5b1f0615ec60841579662038431083290092055c6168e4084cf001c021415781c20ca40b68c0b016a055c14381590c42304452f41fd89fa281a0f3c1b5071a3e9a070c0d506520124070806d01b205b44078d9b03ce006475141e7865203840b68c0b016a366c06c80d5009201b471e8205037e017c277829a81c307f406a8329009202e405580b501d2099c04881e708f2114c0704267803206d42048b3b0022038422b8ea083cf02442128f3700be0aa413940d58652012430681e701aa35fc22c826701561c5c07040d58c1a0ca40248ec501aa055c0b680651816115405a847b08f212bc143cf370406017a0f3c1e70546085a13fcead144909ce4ba806f00d60a8c10b8b0b07f1099e1948049181611ec23c8173095e097679b8f6700bd07f6194804905c207f410b83ef181507f61948c0b06520b8c0fe81b505c20f9c024817902da0fcc07d804904ba079c2fc8cc309c611ea12ec1ef00de0a1c61884f90a5e118c00b80e084af21845bd87eb0b622efc5b183db093908fe2ff85da84631cdc25885ac845f117464c821d009a03fe05d83271e1203fa10ec7111019082e2a18a1683931dac39b417f8c421d7a0bec53f12e105ee1708e330176097c02f415d8412289a0a8c18504ce09140f087e7052d05260038a56827f10cc2fe4063828204fc176403d800e297201cc495043e18da017cb3111dd00b68048307166225c2006ca5b000f1c340a48577005a3154017803d029215dc016817d0e261c540068063000e269c6078391108605747c7402f807a05242bb817d0e261c5400682e700c6001c4d389c10586296401c8a01142613f452289d7074605ec40986e7005e262c7838a3b0b5e1c2c3ed815082fb003401e8a01029215dc3b187670eb6294c4eb8a5900c627041ac87130e2a2f3c522803921ee001c27e89a707460b0c0bd8813005e3c1c51d85af0cb21e9a03cc2ff12d9018e01e802d04620d9201ec02d029215dc62a802d00c601e40a485770e2600f401c8715001a) (q (ReplayFast.packedGroup 6 0x28144e289ab06be238428a8b98814b00540528717000e40aa052c0a51a3a45340f48109047107a633a914d014a3bbc31d801103d2146c2ec819a814b0f0468e80a508e20306249842f1b95029600a80c100ca124c05284148183347400a810d0abe001c36f40158cea030400a845f0411030668e80c10e1e346c0154239801e3c9411c40c19a3a1c3c0158d2b0a3a0f0400380c10a4e081e10389aa878313e41e0820889f3268c68e800709f215cc2bc8575001e08cc7ca8a5b142e14dc65644f9801a0f040038f83000e28121e0cd1d021e158c31d8f950a390cb621483c0864f1c14395850d0b910b8e13d8f4e81fb1c4419680fc82970d445d540fd82f2275407e8d6281ff02e4193804d01fe29ac388814b086e2ee43f182e289e333dc47a8e090c7d138e15d85af05ee329a26ec1d905ee354226ac377164a0a747a7840287bb0f7452b44cb966200aa264c51b0a3a3dec21886c6896b001c0158b310439034e01e861d0eea1c940698208807b082403386891e22082401e80d3865e0c944fb403d84121c3c0698067007a001c38884b50e4a1e0c28d851d08623dec21386c70126344c03282a9009206ce0d98218896b001c0338a1714663f840a4ca510292295a01ec725007a001c033820901a61e0c79682e104e602cc540806481a700f4104851d0a361c947318f7b0126034c8948f2d0f9a10ac03240d384121c4428d8f7b1f12019c3878007142e105c28e8fe11a2612d42ae859f01a6294452b8a49147e27c434b8ebe896b33dc5e484c3009220b201ec351000e1c3c03382090a0e00f43888fe11f7a285c51f872d116a22dc431886d176a21e45288a571492318462f8eaf08c620da01ec06700790a164b88a170a7e28ca033c067041105264f88b9f1491019e49b886900ce001c4ed406780ce001c528406780ce126c0a4406d8a36147405b84b480cf0a1403380071356146c7bd810f096a28fc036898f1b42137c680406d8ed61c4403644b5886e2bd478e4285801208220f6c28503d907be1848a7906d207bc45a44af8d821b0c007449d990226d21d6c73b075a147224dcb610ed21c3439d8bc70a3a05720e3cbd3038d025e04b80648933271415e89aa892f05e43bd8402891b184433e4487800e25fa241c2a7076e100223bc42f0bc111d63b9874088df28fc0038a1a803300642a7442d885a017a1cace51072a2bd46fd40af815e0192185c58106150c3e502800713e901fe1fe840304f601fa185c583001d0b463ba8518840f271415e85c10c5e11bc4c782070c920c2c68e8a5d06be3a1445a88090a3a026405b862705a5081e2ed8437040e297428e8483187d081e16889710a3a02dc056820685a327141af85dd033a11bc4c78519193227c415e82cd061e0b44405879f170a1dd43bc8a57062a276a237c46f08e7176c2ee8437085e07040db805f08e31fb4032446f938a0af42e0862f0c920c2c68e8a5d06be3a1445a88090a3a026405b82d305f225c2236c6ad0d5e003a231c69d1bae1b521e2c6cf0306263c25e8bbc871719042668644853f2bf45868db8840f146c67284371a3a081c44c406d942e1d64034c62100d226ac1e28461140a1c4428c87690eda118c387846d00920a7c036838b0a3511b6310806913561c4450b83c508d305f4519446380d226ac3108711142e0f14519832f02f91186283815c80d3188419287250ed21184502870f149201a4583804488c31dac6698a32878b1dac28c4157835a19740ab4153869a0d240a983c488bf3d4428e8ce5016302c403244579e3e0d2a228c02b1439113e15d8982889708d41a644478ef62e9207dc1b301f6450221cc96b0a8a2842212c49b2125107e4ae854a87570eac4b68d7d1401105620a8a010b661e948ad89f2882b10542d987a50a9a456c4ef441593da14d42a384691425103670988e287670ecc1a444078d7a1afc00743f98766003a1fbc30712e10fd638b8fee854b14ac139c31d18ee3cdc1394227896614820b5c16b0e2e34120b5c6070d5205ac15282270cda13cc37e41098212158a113c16b0d520fd42cd86eb09da190451388911ca644642af88bf001e089c02f43f58e2e285c52d816b054a181c35486fd102214dc2a28a051a5625c2152c6ed05561aa415283f90c7d0a96152800f1882289a0b5c6070d52296c1fb82ab054a0fd402f816b001e1c5c2768a170a8a16b40ba897087eb19b427986f882d70fdc3038a5b0d5205ac1fa86f882d72044377816b0b590fde1fb8a5a87f33bbc51343f78d52181c38083f589ea27c438b901087e71ad4359800e87d31dcc57583fc87cf12845de43dd800e28821ecc0071445028602480a087ab18642d5437586522bea149c3210fed093e36983d684772b9475740698e1a147405d80690166019c73a80651e5a06e416f83210bca1cfc33c81ff83fe295a034c05f0a561cfa033cb330ed61e6458f806715ea02ec65e8c9e80cf019c5998b1f0ed201a4295868c80d3346c33b4067963e2ccc1c1805d0e4205ea032c06900ce019400742139492001c50e40fb849e084a050c4f50c3e11ea039c2af0c3e2fca01fc0071285003e007870d1eb9009e30d80a0803739441308dfa802713bc485400f87ba3e3c07d8011001e004c11d801b007e009c6bf8f531e8a23ec29b8545115a24b4598893300e61c7414981791142) (ReplayFast.packedGroup 6 0x17a403540178e1e292400b8293004e26aa01ec615007a0f7c29a8016807b1c3c3ba80670039009e2f28027067200f402c806b94ba0b3400e892500cf003430a8b15041d00f624d89d30039009e2f2802714ba1dac004c009144d009e2f28727007a009c76b403d868a263c166803d07be28fc2f48a5700b3186c168403d8ef22e1200bc0170e6e1c3c00b803d09d213bc39280270e1a016400e8ed7006238c42948e27001d0166388870f002e00f427484ef0e4a009c386801d1dae00c4718807d1c4e1b2c71d863f082211e200bc0170e4a15843868030801300240154017807a13bc013870d0e1e0cc47c980171932083a00bc6890d26016412f825504c20b9476b834905fe054c1a69013118601ac0498927002d00f62d18725007a01bc025403d98fa1c3c3888e3c804f186c3ba84f501ce009c02e84b312bd009e0738067007a186c3ba872509ea1ea42d180f302de05d463e8027001e103c1ce868b087d039e3ba84f50c361c9401e8a7500df03cc2d64067807a186c3ba872509ea019c28f80f114e9019e3ba861b0e221c3c01e872509ea019c01380f10a39019e073806f09a23d6a01ec4f50eea186c025870f0e220d1a00ec06702ba05fc01e89ab14ba294452b864d003a22d443181c913e2079c4ed836905760bd46578b1283cf0cac3bc898f03ce14620e4c711142e007445a886d14a2295c62f8d00830709144f8417f94a2295c52e864d003a22dc5da852d030605fc4f841838306263c2a18a051466294452b8a5d0c9a00f44d587110782285c2db8870830700f44d58a5114ae007445a886303e22ecc51f8c990e222f0c1e0417f94ae2dcc519414994ae2e0c4ed403d803a22d44368a5114ae1c3c3888a49142e317c82b89f1131e05fc297401d88c2281401e8149003a1a2419d8481030607241494481807a05240698a268307007452e89db14ae05245288c3906d628fc325872b025616c401e859908c2254447b852d0306223443183db19e90cee0a4801d0d121184502803d1356297452b8a5109f6276c3bc851903933c44513401d82921184502803d03921dac19d851b0a6600720e4c03d08c228143b5851b0e7607242598044829300f40a485bb08c2281401e81490ed626ac28c8617137a1c3c19d81fe82931184502803d14a2295c52e8149135613ec4ed8779045f14642938a2682931184502822f0e1e11747a887b5071207145fa403d88c228140a4803d1932155201eca5114ae11840338a5d0c9a28cc502895111ee14b451f8bbf144e15ac2b4803d131e146c20b891f10be2184439888b15862b1414891590daa11fc3d9805709b61fe44258481000a2b3419c91108293295c0338a5d14a2193429c8a330e1e052229cc461140a326429c8461140a294452b806714ba193459889ab1d0a1c3c492453988c2019c52e8a33140a14e42a1cc990a5d14e6528870f14ae19340a4c14919a114d614989aa8a5f00f45134487890e263a0e5c1cb142d019e0338a268a5b1c3c1ee84df000e14b226fc4df149114b650e8697143d14a608a8aa886df0dbc69d8d988a2f15044e34511814e000c41241ef94ba276c51f8a5703de263a286c69f10f5140e0b8800e8147258405189f489fb1dd439244f98ef60abc27a8ed489d73d5c35c84f50c521bea238c4ed08e10b9e39382e6897715ec2bf800e88f713ac23d44718eca3b2a231c5890b0a003a228c77b07e637c41f9800f054e1bea048c2c5012110d61f986fc882b0c2c3aa43c18e1e11421c8c60d04cd0dd615d82fb06e230f45cc42cf8b5e21843f5882115fa0b3c396436582f21dec1ba435d8b8a145a19dc76b0a361cec19d8736868b26d400389c4850f06941438d8e866b187c5ea42e38e3a2284160c8611ced0ad6160809f05a90a1e38287090a2109f634b82b484db1d9c62442478a3a02dc6728af51ea21a1c05641958a3a3394056415780aa055a06bc35d0329000600080d6840f16bc23141ed800e0d12098c5e514dd03860708a5a82370bd4143407584fa01d2059c0070d75019605980648217042c032411182220192054c0a900c902b60568064815702ac0324117822e0192049c09300c9005e00b811a821b1c34513400d8e1a0032060c1bd033500360068a268023100c17183fc801b347400880c1001a346c3cc400d8182001c33880110cea3474339810d0262099c00681ed1a36107c2d58f9f048d07b632488a10fd61cb41a8864906ca22843f5872b03d30e4451941318182004438b8a5f1fca10d4136412d8022001c51980c11a3a19c468d8390821b19c40088a3114b21e2c0608d1b1a39030600383c100223fac096810d078203040db81e5033618ec88840c1878204b406084711a3904b609680070412296a096c10d0e360044629410d800e004468e810d1f8234ac488410d800e34740968d2b021904b60038011078204b428d8c99098a081c486412d800e04360158a5a8023347400a8011021a32646958424821b00440038a05142e001c00a904c802334748ad85730022157c2498109821a0192052c4bb0bd9004600a80a50cea0f040038d1d0ce619c4334864922b615cc8a68eef0c76157c00886c7026204b42d3877f0a3a07a420a81ed037a04220f6c19b18b607b479f8334882b06dc8a441e98a3a169c3bf8f9f0b4a0acc08483291815042652e8a5b1906))))) (q (q (q (ReplayFast.packedGroup 6 0x40245e04103833e2c8c081819082fb09040cf416186be0af419f88bd04de0902086c007004e288c06ac0d5000e0bec38a8a2116120af456c87eb1a7a0d0c1af872f1d0a129c687805710b204342cc80070ae203f629b8a0681ab0434003834316121fac1af82bd0d9e3a143978649094e05f407e862f0cae0b9c0b081bb15b20b4c68783c300ae21fc0c580d5121e0af44fa850f013e072669a882081ab195c25380d50a1e27d20c5c10d0fd63a14324817d01fa18bc1738161031606ee3b182cd05e6320c157861308e21bec35c800f077237ca0c5c7eb1d0a141c32b835f0e5e129c2cc834316120af456c916082ff120c185417d800e009c511833302fa1fac1af872f1d0a129c3678343103a2c2415e830d14e2208456c82d31a1e0dbc707818b0f5e38446a585bd0c620d0404287910e2624620bec007139a1fac1af872f1d0a129c0868599000e009c1a18b09057a288c1868a7115b20b4c687824b0a1e33d20b0c02707b103f60038161143e04343b18007004e2074584835f057a1aac31f80fd0e2609e420a817d0b020a9c179841109d60b4c28d8329014505f6355876304f21054472848282c304343b1802716120d7c166817d033a2f040b082fb149905f6086876302fa0ee41db800f061611c427683e482fb04343b1817d0dc209e43aa86b7070e17743b18171119505f6086858106161ae42f08007082218fc50f41618d56190446086131c71047e2a08a06821b001c0138a2305f6001c3f5835f0e5e2c2415e82d301321c9c28e827e81fb0e84686819e8057092c7ac80fc804f0434387811f000e28fc58487eb06be0af419c802b0a3a146c04c82d31d0a444432c8cf705ea009c52b4149867a0d040a28cbe823f2c243f5835f0e4e0af438680090c2e1464742872f0c9217740ce82d71d1e02644ed851d0ef207a2081c061020903fe04c82d7033a180a07ec5c31ac901be519871100dd035e0038009146618743888a1701ae05f2023c61d1662011c347403180120c9401840f39bee003a078c009131e0c4452d40e78bf6099a063ca5b146634dc52d8a331a62038452b80c701ce22845198d0514ba19644d5846510c2254438b8a4915fa06b42d785091d5d039e52d8a330a92155c50289711662425a063ca5b146634dc51f851b14b628cc69b8a5b1a6628ca020ca57008240f44f88a5d14b628cc2ab854912e2281464c8a3f1662276c4d58acf1edd01060208a2681270b243de404180821e1452d88e91465010602089c513b6296c51989ab159e12641a98ff51ae2281203ec7e1036101063c28041112a2942020c78514b6010478b8a3e8083276c52b8041166626aa020c5b10c962544494830d0e3a38345be88a1082e2c2415d8aff05a602642908103140900f6277843308f9009e03e89da8013002401e8c9902b9002601e800913561c3c04989db004e126c30d8a5d06d228fc52485af131e06ac747908b1016105c3cf886f09ba2474020844308f1009e04989db02ba28fc3878a49131e00244d58a57052a009a049c03d001226ac03e801d01263bc452e4093807a00244d5807d14ae1c3c524898f147e06ac32c8afd10ca22dc74282b680fb186c3bb851880131c3c004406f8a7e285a004c7110012132c5134009942e0024234406b8bba176c2178437144e3dec695811700cf06ec02f40598a3a146c05b804d8cee17ba01ec00919fd009e0ec82f70356138c66c4009801227c40ae802701fe25c4388820a804f00244f8898f004e295c3878a490936297402689ab05a2183c51f81ab0e22285c224820b12e203f448e89db10d62c2474740278d9e00740138a3f07d600f43bc806700b21c3c006806b11823b5c71a8641099a1b2c1448e2703f2065a035c027147e01ac01e406780b200f40138a3f00ce06f4035c71f0bb9019e367801d004e003451f40598d9e00740138a3f001a1b3c00e8059144e082428e8209040202b202cc009043900f600489f1004e28fc0ae8711041625c407f822f1355009e367801d0c5e00244f8898f009a166447b8929004e29743b589d31bf21cec70d834513b60d444d5829503560c24466880b100a2c24432879f150a206c4178419062a07d44b8871117a6285c46f81d303aa0f3c06280cf02be03dc3c48795026e1f543fc83971cd208f408f82210515009e00483cd00121b3c32c87270e22285c28d84170b8200744f8870f09e2216c5244017882e17044f8823304a21a5435f8ff2801300243ba8a57007a28fc3b58a5d0cb21de44ed898f08ca166447b801710ca218445b888b078a0d5200bc70f149200f400487750ed61de40f789ab131e16642328a3f14ba295c32c85af15fa22ec2e4819d002e1cb41a88814802f263c52b89db052a297432c8a4912a223dc49488b711722ed43d081490db60f1434f849f09c2213442787b70f5a05841b682fd07ad00263878a49131e00f451f85af002e186c52b801d001226ac0ec8e1b14ba1964013871100b20d14161820f166225c40e582c1102501661908aef053a0ddc26a8ce1218a0d341d98179017e382c063800e804f005c30d8a57007a28fc00489ab003a386c52e898f0e1e29240ec89db1dae0bf414f819d0e462dc471982df026e13bc1078b311b2d0026387803d002e186c013800903dd009e00b861b003a37e452b803d147e1c3c524898f14ba) (ReplayFast.packedGroup 6 0x4406b803b063e1c6c221845b08a6039c0788267081103c6055824d01f1039e38e88a710de247203fc00700632cc47e04011820600c438d8a5f00760c7c0bc876701e2004479b84ef04d9004603f801101ce0ff485e830b0b4d00c605c80311f91041e503853713e9040e598823681af0c1406b40ff82f20c7c16f81c518223e7a078c76702f205fc54440e78806096c03f40d780762cc44bd85370a9225f44c08179131e1d9c2be85a680371d6c00d8e511662146c6958165072d034e48780071251026e1628818812b2c1c28e85ad00be02dc775408f846a08b408881070912017a044c3f1042e08640f281cc80e3192c56f406f8c3e13d45ea830b00e61adc6c6800e80d70abc1948e9a80d33c6c72840618216017a026c51d016e3d42023c773166900c60388f36805725c4004878d14b5009e2fb819a803b019428e4017863e125a00ac31d16490036154805e80130574004801500d2297400e8a57193228fc32c800d0656276c00b82f5059a1c3c524851d0a36026420b823b051d005e004801500d22974006832b13b618844d583250e1e1c44392845d1492285c3ba8a3f0b5e295c32c815d1a36008481981bf138a3a1c00b8971150a17ca010cb0700bd005600a815c803b003400487750c3a00c43924015802a289a00bc85f115e172c396819d06a2367a00ac00d0012005c51f86170042005400e803109f900860048603036e070422f4017801a146c00485c101a633dc8a691111a2a456c0078a17002e192471a81ec801b1c3c0ae8021003a00240138a3f0c2e003423940278e220574010801d001217040138069144e146c67b855d0ac6444448d810f158e013408b402780421c4450b815d1466002428d851d0a7627c42138431050a34ac62e802700be0aa43c140278c420cbc6958049015a06cc02f402182ba002462689db0936297430e802114a2009c3878a49166226ac1b482f50576289c28d851d082e398c04c8131162628fc324806a804f00840048c4d13b6126c52e8a3312e2009c38783250e22289c50b84b504d2132481989c4804f00844fb8a268043289c0048c4d13b628cc28e809900422714888848b0926009c4b88167023626ac05d805f0e1e0c9406b8046804f313424d8b311a5602b41cc881100be0aac81040218a3a01bc4b88d2b1022080404a8dcd015a003c11a81151dd20d3a001cd2b0d1500061af82bd1612043400180f105a602640008cc719590006584835f057a043400180f105a602640138a5b131e083451f80ff14ae02240ce87eb144e000401087310ada32b2010c65501362942000c10d1612009c52d8003131e03fc1af82bd01e20b4c04c808906b624a41a187eb00421cc465680230f6621f43d581a11952027c4108001034d00860448023161204340138a5b0006263c1ad83430f2e1f4c3d987f90f56083451f80ff14ae289c073802b059a2e142cc835f057a03c416981a11252207467a8ca9013e20840d380210b7229448988a49025a041409d84508057009c166810d14b6000c5c2859916120d7c15e80f105a602244c781a106b60834494802301fe0d0c3f589db1d0a1cbc25381290f2e384442b808f0ae216f44ab4003824207c40448023068620743f5835f057a3a14397824b094e1e5c01587d31042040c0308003030e1ce2090c10d004e296c58487eb06be0b3439790091a1d040e044881d033e061c030408f8112008c3f58e8506be1cbc253824b06861eac08682bd059a20845c28ca91ac1018604487eb1d0a092c1af872f094e0d0c01187b30ff21ebc3ef87970fa6207415e81b116c644c4047810500c205140be409b8cd2180a010c0210ada143c0e487ae81132c2415e835f05ae008407f8343103a1fac742872f094e04a404d85c10112040c3cb8e110fa62084318814882072c2415e835f05ae1fac397851516120af41af82d7103a1fac74282430682021468581450e5e04a45e081030626324a081c10d004e296a044cb09057a0d7c16b87eb0e5e04a474280991782009c1a1881d0a1e022409082431a160d040a281050fa21f1408141218112143c09484a7013200843cb87c70207029c1898ce881372c2415e835f05ae1fac397812900422f0404d850f0112040c17c80a682071fac1af872f1d0a129c08683430f8e1e5c6c88a3e81372c2415e835f05ae1fac39781291d0a129c0108bc1004e0d0c41081030626026c4908a3b1b8240a2081c2bd0fd63a14173862f16120d7c16b8bc1004e0b3408190b91475040e3f5835f0e5e04a474284a700420d0c40e82bd1b22363c3cb87b30fa61f1c3fc8511020644c207fc1610a0e1fac1af810d0e5e3a142538d3d06862c2416680ff0316008c09081f106222e146878d60824303fc0c587eb1d0a19641af872f1a7a30e440e812081ff1fac0138e850c9219641af81610a0e2c2415e8a23147603fc6744161804e05840868a5a82c304340dd8a048243064409088bd02c2061c6ef87f48323008c3f58e850cb20d7c39784a71a7a30e41a1881d057a1e5c3d9802b0fa61f843fc88210362058404781908377062c01187eb1d0a19641af872f094e34f461c8343103a2c2415e8d2f05021ecc3e787f30fc2058408182d3062206c40018191830e452a081c7eb1a5e0d7c3978e85103a0af4287809f104204140a2810283170d7c0868b09059a)) (q (ReplayFast.packedGroup 6 0x19645c18bbd097a008a00fc3c9003d03960788a231e0622843f5886106020f2432c88dd0e0e0aec451872d0b960f6c4cd812b06a20dac0ce811b034e044c74a402381e2288c78188a110ea1fac43088dd02ce03941b4836d06d6266c0118659175e392c48f85b10d36129408187f3108a125431b8187043d008e18088a306023c0c072836b06da0da41a8889f150a229c5da88a110c20f2432c80230e0e0b142e583db003f069c0ce81f11e2a007a011c6591ba61a9c0dd8881110e0ea408587e905d6008c2da81e0823703c4511871d11422184124865911ba1c1c0c482c7114617240db811987b60752072c8a10fd6196439640cf8646186408c40858e2a0b72041c0f114461c5401740818b5e01c664c8a1a80670e8c1a980f114460c340ae88a90f420f4c15e88a116120b4c0918033192e0f446f28a71103a237419e9065030e04f40428265097e04143e887d30fbe046c09081b109b21a64038403394420d4c15e833901e2288c18680cf07460574450889f115202041178b09150a1e8453882d317b239ec6f283d104e207cc04180e5006505760788ba71445033e0788a23061a1c7445487a116a902064da88a1000228940788a23061a0af41a98b0905a629c445487a1113e2a1446e816314321dbc0408a1f077e2f6473d8b550be6061406781231cd205743ec416384ae03c4511830d0a4a1c740788a23136a0d4c18682bd0d9e228444f88a916122a143d08a7105a6058c1d18bd91cf637941e88d1903e609c4041803380660a6440087ca84af03c45118599005d09460788301144509360788a230e3a228432c88610fd60c9c126899b0a6e281c38b82cf143909364e6816981e2288c0b489e1002215444b0424b81e23c0c5114247800e03c451188dd02cd091600380f1144615044f08537193227d2058c51b0a3a10c4058805e829b0abc1fd8aed1c7205341f9409d813a0a0a121c1df074e0baa0fdc1fb01e222c4511422f91521e8444f8a850752018c1e941fb81e2288c00f89f50ade15b446e86490e52198432c810d0fbe1c744508b0903f505063698141039507ee50d897f01e2288c2a6851513c218646d2899b05420b4a0a0c3d102820f5a0b4c0f10a9a288a0afc31703b21c745438e5c803f08bc18b82950e3a22a43d088a7176a090c0fd8b830e520f5c0a080230f3e007c148810b0fae340c0b480e302be32743938a2717f6135c72c827e84870db48b141fb862e1c744538bb500460a543cf801f0752090a011c65f07cd007e00f802303f5090e13a83170e3a22843f58243025a040c3308d8284871a74120ca1d047b1c4c513422f9a0627d418b871d114e2ed445487a1052a0f443948b83177a12f445087eb11ba15341aa42198da212f4396812d06d6040a108c3010576228458482d311521e8444f8a851bca267462c810d0106347a0fcc4f51eae0c2c70b419981060bb20bec17d0b9903ee0cc81f907c237e4778837d01f608644da419983f20f846fc8ef106fa3fac1948c8b1de21cfc28d851d07e22bac2158437095602b432284f70332084438b862281f708bc07d8bab160e2baa117c3e11bf22e1207dc0b701f5086669591111756122c5754137826e0984069412f84321c6c39f812f084a02dc5d5885d0e3a22844308d771f4615044f489e51c1a27aa110ca3f14a2383452b412f825e146a0e3c54512c104be017873b0ee6394421382210cee346c05b80b1025e112c38e889f150a071a110c4270966105c017873b0ede192410c8e51043a1a3459880ad04be095438e88a110c2066c51f85c912b607945e6421d83da10e47068a0f0a8a25a210cc0990e3608641a881371932146c7a8842507260e1412384c51a9e41443cd899884331c6c64c851b084a091c2e9873e82e70c4410e40fb865205ca017c02f0a7a286438d80071a0900be38d88f314be299c01782bb05f6326407d8a0b195e088207dc51b0a3a02641178a0d0432012421384311a56017c28e80ad03ca03ea11dc45908f508be10c8431047608bc627423b85760bec64c8a0b082e284438e879b11420d444308eaf0c92196439f8a1484331c6c10c422f85560bec15d871d0f3622841a88b0905aa067403b89cb06d2285450b868316ed08864be821d83562ba210cc391140d085e3898a1c841f30040d0420d8e2a281a07bc16f1d9e03da105caeb08e908261cf8b688403056c26741f99a5619da0f7cecf012d00560da801483db25942a28a0a83d338c44b341e784920756095816083a70b9c39541cd94b628fc7c28a4881a714ac02f409b81a6026a0e5c0d3068614320abc34302ad07261a1825c83770d0c0698e2a836f034c1a18a8c83670d0c12b41a7868630520d0c3430f1d067e06983430809064606986e280170d0c005418b8686034c1f1417f8686034c7bf417d81a637020b3c3431dfd05960698ca882c30d0c67a415d81a61e4a0a4c0d30f210516069834314e504c606983430f7504b61a180d30f6d048606983430f61046e1a1879682230d0c3d940578686015a086c3430f5d042e1a187ac82070d0c3d540ff81a60d0c41440f986862ab2078c70d001103ae3ae805e81af134c2cb407f88d62702008c0110e2e0c7c008807f02f22cc438d80f10ae6099c6088f3701fe035c56b82e101d611e41cd915a80ff01fc078c01101cf1c5451340d7800e) (q (ReplayFast.packedGroup 6 0x227c54288a1103a0e8c01a401b81e2288c0308a071a9e00344e68a21003628940028a1b193203c45118061020d006e51380610036281a047ce511bf604dc28e401b801a03c451185370a8a27d400d8960810b0164056406f8df6166c37e403585860d645ec8c7b067a074401a40618afa289a00fca2700de2884030857d0e960eec4da801f010a286a00fc00d139a007c1238a24810b03c4511800d139a26d4019899b05860c0450380050e3a2894450889f150a17cc4b08e1b1662287c0fe8c8e80df01841d080f11446289c3a583bb136a0b0c03789e109ea0cd4389897f21562872037c0f11446289c2be811e80c30c2c51340478e9a289a00fc00d139a0e5478b899b006626d200bc0f11446003478189cc801b005c4cd80f114460bec00f8a2101e2288c11e8a1d144e003434a801713360f2446e871d1142229c4378047143602cc7c28b1100c2287c38a84af140e04ec2fa844d057603e4282882080c31c744508861035a229c4378bb510ea2ecc3258e0d0c661b5c1038a9109461252023c163144d007e006877b003e1b742d1800d144e1ae4185401f803e27843bd800d01ce07e470a8e1702e2035a00fc01f143e00340238a1d0d62289a023c08501e2288c38e800d0d2a229c4378b2b01ce281a00fc00d0d56289a006c01f00c201bc0068a21011e011c512877b002e266c4508001136a289c3aa84151eae1674220406180de0034510877b011e01846b6868a80c3011c51285991436028c4f08061030e287a030c0171336011c512806f1436007c4508001136a023c06a8349181a018431f40d5802e266c037800d1442011c51280a313c2007c45087eb011e3644430877b0b32237432488110e5a1cac0bb83ff055e25fc0d58ddb199a0752051c08f001a28840238a25010a1dec03780171336166446e84f500e625fc0d580a31142229c43087eb161200043cf864f136a287c6ed8d9101aa03941ff828d03ea0484324893f0b9632cc395870706ba0752090c6f90c0a076450e40e5801a288427a877b02ee05c4408800f1ade017c2428c6a81ab1dec153844102d23fda051c017133603c46488a22811f011c512800d1442005c4cd808f09e63c7c4da80011142007a047c351001a28843bd808f0c92028c5168a1a81470034510806f01e2288c051897f06ca01cc09089608147011c5128085002e266c0d581f6811f0034510877b0145011e037800d1442011c3bd80d501ca023c2ce86ef07fd039606a800d14421dec0ae874081ab0034510877b15d613cc34080a38dfe0fbc2d640478ef6011c57584f30d0216a41f786fe808f1dec023808f10ba1bbc602408f89e6082a023c77b0e82111c42e400d811e2894023800d011e28943b98189002e266c0788a23062631244b0400d81aa287c0478a2501e2288c00b899b001a25fc38e88a110a621845d98a1a801b03c4511800d06522584513871501c9003600b899b136a0af40478a2500de00343b98017133603c45118a27082a1cdc6e882a309660d443cd84010a3605e405140d5811e37e4512408f944e068c03780f11446005c4cd8767082a007c51488a101aa26d2030c34b046608b4047800f090a123c03041a3943e19340378017144e007c45087eb10ea30e448183510e260d2450e821b04f9062651380f114460624512808509ae01bc00b899b0ece105400f88a101aa26d43898a29143a0b6c50f401f810a007a0c4c6cf00de1dcc51388530eaa37e42ce8dfb1ba208c42ea400d8ee62bac1f483fb02ee0032037c0f11446005c4cd82fb00de289a0aeca2b10b904f61d883f880df0ed41dc83b7136a003c037813d09ca2bac728413d876e0c2c3b383730b5101be0788a23002e266c51280d51142007a00bc15d14421dec09e808501e2288c513806f12fe08f450e81d90e3a2284453889f0fd621bc54281a3034e15f41858a070d720a9c0c48017038d069e3aa82790d2a3f7450f41a387420ed424e41878b6203c451180850e3a22844308a1b083a1fac46e8a1f05ce074c5b181871c9501be0788a2302ba28843bd8a2700de278438a811e83130d4479b872d09e619247fb418796a6079a0b4c17710210576513815d1436058e38a8245140d05760788a23027a02141e485990e3a22844308713143a2bf42d780f11446021438e88a10fd6218432c88dd11461cb41ed8249049a075209ecd731449034e02e80d30ea6146a090c55913c103962a28a06810b021407289f501e2288c183811282372a0400e40e5810a05a412889cc810b03c451182fb1335007e0788d58800b03c4511830111ba196408d8241003e1c744328bb510de16bc00281dd058a228444f8eaf15a2304c58787eb150a068c17583a9039620e4072873303f60f6c042850708ce108a072c36d0796042c24f86da810b19640788a2302362ed45de897f0db6219456881890b6a16bc072899b033a3abc5138121113e2a1418082ef05d60f2c0fd8e87010904860788a2312c6144c4b08e8713e9046e453824a82272cc44b040e58cb20c340d28b7c80470ea40a2401f81e2288c5138f031142218418088a3003e0f6c2d78216803f23740788a231e0622843f5865914ee266c396836b06a20c04451812b114e2ed444f8a8501ca374c430810b0fca007c568802303c20bac1e583a90dae086436d402381e2288c78188a7176a) (ReplayFast.packedGroup 6 0x1b60b8811680b7003461d404f813604c2006c005001a1c9c0048ceb00b501160ab801d007f013c08a846c801b0014053800d007e1dbc27a85ad02ea217439b403f801200340538045026e26ac15d8c99025e147404c80b7024e2eaa006c15d0012029c022800d0a3a02dc0a98bab0cee00fc5f1839704a60e2c15981710b4a40d40c4401f82e2086a006c0a702a600340368045187e3af41a881370a3a02643cd8192801b054c05380e3008a04dc2cc85070e3a227c4548a850f4226ac4ed82bb001a2f4c4e288d106a62d543cd81231cd2076c00f400d801a3de45d5403f97563c6c01f823501a5054e053812f00da068a097cd7702a5029e0048045025e403444f8a85031e011428e8d13003a06240b5817b001e03640538966831f011428d851d1a2602b2053c0a71e3504be28e81711a260622043c517139501160978045010d03664ed80d912e104be11c808681b327142f98a16810f08f404340cb929a1742043c0051662021c28e40ad803a2fa40c44087815a02ec043818e815b02ec056812f0036146c583805f02e2063c06581171b0e03645e44087810e2c7a097c007044604ba056c23d000a02b2104cb3101cd02b60038223015a082428d84170442147405d8f22815b2cc40564045870601140ab81990a3908f668d8baa8477046c02f42398706068a043c73b10ba021a118c9db062e263a111cb3100e1087e1748a7714b9029e28e8d13043e007200fc01f014d008e1d38022843f12ac28d421b9a5a045a10cc7370e76098408b8189156e1b3210bc1570c89073e1bb81591bee04f40e7404f821e0834636804e839b05e43bd81cc841b058c31f420b8ee611d462484ef15d505560ac81571dfa007408b81550471080e0b5813c83f705e4029813d03e60de410141f382f207b40ab8f1f0152017a0f6d0fd001e05ec08b41598d7a07ca07ac63f01ea055c02f413982f204e434440898e2e01240bc8bff1c820b2c0ac860d0b4e169404484ef04061a4a09cc77303f61a3425881ec8153043c22581390152058c00e41fd800a26aa0fdc2a904c23fc20fcc16b022d04de002813683ef017c087818880a705ac02941f582ae045a0f9c16b0c7d07b63b985ac812b0b34188809483d7137c52b40c180ca346c06082231ea1078614d80968323013c0c44093812606420e9c17b02ee003a0e7c00f022a0d2a0e6c1710b4d071e087842d009d06ee17082e50386028a0dbc04f012d06b664c80ac834f11fc08b41a38a3a063e0cc818f0a35066608b90ef0039063e5f48bc9173a06220c6c5b70d422b720bfc17f2155014e0bb811680a3014c028414d8c0e05320c5c121051d00762b1801c8313157c00e4109821200720c3c55b0039043e087801c822b045400e417b8af200720bbc575003905c62b9801c82d7124400e41698b0a00720b1c4930039055e245801c80a301440ab414d863a0532044c3ed011105763b783ac810307ac0404153a00e0022012c025036d05467f68008829f181411d414b8bfe0cb20a1c1ed010104ee33a883281f3001407c408fa0ba023a09bd009001104865678008823f241c04040959906025208bc55d0039044e231801c820f159400e4105831a12fa078c0f1057103f607881cc808303c402040c781e2031a03fc0f100fd03e6078816a81cf03c421240e581e20fd2070c0f10755035e078841e81ab03c407040d181e2298a05ec0f11fdd02ce0788f14816303c483040ad81e22432051c0f1066d027e078877e812b03c44c5408f81e2275a043c0f10f0902160788780810703c438c408181e228ea03cc0f10c5101c60788f2f00f2275a034c31912e1018607880bc80b7297402d8a57194a276c4b8800906022cc44d582bb00c22284584851d013202dc169885d16fd018638e800880b725c452e8009166226ac15d900900b628fc28e8099016e1e6c57a8b7e80b726ac2e086cf12e2297415d80090a3a146c04c80b7082e1e6c0a5822080b307cc0a84007801200160038004809f045c00e40479c6205ea004c00914b500fe042851c806b389c0a940338b962d6c0db401f810e066200eca27000b001404140178e2e00ba002ca270e2a03c451180fd0009004e1d183530576228444f8b09103a2a141b388df17b20b4c0c7833f013e050c08288210fa213fc0a4400581e2288c00289e101ce047a006c05b016e148c02c843a800b27d411e8a1d000a005c510400581e2288c00689cd06021c7444f8a85144e004c38a8a07000a26d401985f30226266a002c6950d2e287c00e83bd077600fc274801d077a00344e68747011e025451283c7000a286a00ecc79163608b400e4013810203c4511800d139a0c0438e88a710de289c0688b87088625fc10685f5089a23740788a23001a2734180871d113e2a14513820d031626d42a289610092004c0348a25000a01c200ece750161005e00b804f144d005e00b8a26803739d400e401780c2281c0788a231a9e00d44cd82bb01e2288c00689cd0602006c3b1830b00c2281c00f804709ea0cd4389897f143a076400b88a7113e21bc5428bd91ce626d45148a1f0b6e053c3de403581e2288c00689cd0602006c185801f008e2d5c51280a3006a1c72051c01b014627d4078800d1446160c1858061140e26d46a7876309ea2c1c04a8e31039d028e0788a2300c203f201ac8a90f42)))) (q (q (ReplayFast.packedGroup 6 0x4f4175899d096e077404686a5185e0522075c6630ad22e6a069c03f08ae0116336804480f305ac083407580b22922039c0050b3201640308507012a01cc4d5871d114221845908a4914ae16bc38e88a10fd636444308659114604643964073812a166402c80610a0e01cc03a85af0e3a228443087eb16122c8404489ab13b629dc5a8866306ea058203ac073012a2ce402c89a113a20da4473859900c2141c3f5800116c6364453b8b5113762904324866302c200cc08e846d01e901ce03a80590ef601e403989f100ee4042044c6650e5a09242e54079812a0b9c02c8fbd0b320184283807917361c7445088610fd62c8456883db03ce1cb203cc09500b2018428388e71342290438e88a10b3206ca03bc171169e385c02d407380e6448c2364075935601d404a80590b320184283871d114221843f58b09164236444c781ab1bb601dc4ed808916a101de38e88a110c229244c781ab15fa295c5c7864900022714069803300f21dec23686f90df613b403b40d38ef600cc70b8e1502ee239400740cd8ef6033203ac09500b21664030850713560b9c7de871d1b8a228446381b3130d0166002800d0bca01844d5807514ba28fc7b8865911461c7445088a7113e21843f58001176a2a1469e872d06e2034c25084a51bb60f6c6af86db0ba21c1c1358059052e1fec1758e73104e051c1d740d3801a297438e88a10fd634f444f8a85114e2ed4430850711ee1b3c063859903663dc432c85e501a60aec075820f0dad03ae08888851886068460f86a681a732cc0758dc480eb005c00688f7147e295c52e89ab00c2141c2cc871d114221843f58001036636444e28a5101a603e4324898f0e5a01d45cd40f382b203ca02ac0550b49022e320808b0df609dc15840e981d218b203acddb03a901ae35486410c0a13d403586fd00ea3b22075c707082e2eb40b940d38d5205641068df71cfa03ac0c840cb82c6191a044c08902c102fe0bd8062811304a409582d880971814650912300960fcc0a78bf300ef0a9c007406b89ea181437c4061800a00241878061000a3e0a030c06113f201ac4ff8137001a280c4cb8f711392196446a859911461c7445088610fd600046c8872d13620dc439e897b1bb60582030c46f00d6018400289ab012a295c7b889da80c3001403089ab026e28fc069809480c3018438b8c3a80c304dc03085370e2e282a030c717001a14dc4d5806b00c202f467788d90cb21c7445180bf1142144c4be88610002032c7d1860d065226cc0ce80770112056415481f280d70014004806b01f700147e0406b800a01ac00440ed89ea1dec0b885a280d701ac18740e386e233cc5cc406b800a01aa01fc10f102200fa035c06b147d029e0b884f51c2e16940c4877b12a901ae84780a71356417c04a806b01a729242d788f70e3a228443087eb050e2dac6c88d2f020605943e44095801a2972035c0f1012a1a14050806b04020d92066c4f51c2e16b447284ba814f00140048005014e281205fc1ab1922228443087eb16120a1c6c88d2f1bb60ad4081802502f9029e38b8f048137045c0b181908027029c06b400d801a1dc40028009000a026c00980d51f81026e0098fc10136004c67d409b802604dc04d82211aee3f0204dc013017e026c7e040bf80264062053c0110b65026e009800d01f600ba04cc11300c707e40c48115001d016e08b8189082642d2009c00d10a600346fc8013140a15444b8854d13e2016c4c7800d002226ac15d8a3f14ae2944325850a80b700341058df90271004e0068773166a37e439b88530e76098441e8aeb0332089a006c0050012004c0068fc080a316c432981a90b95004e004805100261dbc0b8821880a3016c028801280ab25540c4405189ea1dbc39d873710ba04d42d64033822a05ec0c44013801201440938bd30e2e015475e8013149242ac4c7401380aa026401980130ce2186439f888306a206746fe89aa80ab00cc093812300270144093800d0e2e07fc02a813711ee276c5028a51149227144d585b700261c7202ac0990066049c0e183d50c3200340b88189043202fc39a81ba80a300cc053805500a2049c01980990c3205c40368189021e04fc4c940558e2e049a028ca511492263c0f58fd48067002404c8051024e00cc0788071112620fc33b80d28067276c04d89c5147e049c38e889f150a229c4378e7b018a00cc38b8a491622110c0b8853080670264093800d0e3a227c542809b138a2f6473d82c317a628fc50288f711521e844538bb511422074584886114ae11942cc8c430e2e29242d781dd0d3a05c40c481011c9e03b47578ad100aa018c11780cd06ae00ca02ac14500aa1f746638eda8137049c04d805080ab04b4090805501c504860a2812d021607242108eae80a302642328599001a049c292800914a2281452b8a3f0c9616c402881210e3a088445384210e2e2ed443784df14921b542f38207025d01464ed8009024e149404c8465059a1c5c1808a4914ae137c5288a3f0b62192c004871d16fa088407e88a1114e06144308bb510de01444a485e7040e06bc0c0816c825f05b4270884110a1049e004800d046d038e42680e2824719c4069c0d300d903ae0bd800e81c70724270819f0db5034e0ab8daa814f19c4029873f03da055c78d409b82e201b40c48157021e03aa04cc00d0305) (ReplayFast.packedGroup 6 0x4c0728001002601748ab801b045606e4013864080bb01740aa407f80220002035c0050126027c054801300d61c5c324808f08d6029472b406b8026027c0728013010e024c054806b013e13d43028717016201fc060c7ef000102c6000808700261c5c04980a900d6027c27a860500fe12345d88cb90296017c0de8109015901fe1738013011e01fc2d2816f07e61bf4146838d08d501fe0bd83f30dfa0a341c6807e8153027c04380130c0a02a405880e500eb000427a83d506460124347847d096601d2058c0010152027c0438013102220fc07240a9813e021c00980e500fb000427a8605064601240508ec5029e115403e80ab01ed027e00980870126027c02a40a5916a1e740a84055800213d43028d1b006e2cc428d80210372028c02a8431016638b40bd82590869027e0098087012601ba03ec3f31e86003a037c00109ea181459880551a3600dc0bd807d004207941f9819b0556095403740938002004c043801101ca012e000804b054a13e2045c7170025021e00b8013800a004a03dc71d15e6242202cc00101722cda01ecf6b0001004e000803d0026016452489c5140a2f4c16190ab131e15342a889f1019e25c202dc6410c7e022c7ba86111a110166000801300b23264598805b01cd01660008b31035a004a01ec095002600f402c8a051e0a00f44e28a4914ae1c7445087eb002601645028d3f11ee0d8403d810b0586229c4378bb5010e27c4049898f057e05fa049c0c702e2295c47b8a49079207c404981f520e629440f586d70d460682049c0011e6e3a0a043c0010022417a02cc001018e3264598805b016100f6009803d140a04047e0403d80b200f40414059807206b201ec0011a363d4402e8389038a1dec34582ad08ee098c66f8c5b018212ec5658b410a0618b2009c013010500de00d8000802728fc04a801317a601645248a05138a276c2d7835905861c74450889f115200dc43087eb103a1ffc54287a101122d8c19e833f020a3202009ca3f0026166402c8a49140a23dc4e280870cb2295c01e80cd05cd004e00080590025021e2d7871d114221845b5871d114221842d787eb0112227c5cd872d1d5e0d8c0ea841b02060c9c049405980b2025203ec001037e06d411d405980b2000428d8417166205c438e88a110c229242378eaf0cb2045c52b80a719ed016606a800080732cc4000400780022ac45284003859a000600381fd016e00140008039046d0006043800101e21c7445087eb14ee001432480590006029403e90728073001404f800101e200e464c9014814b295c47b81671389021e0008087011e027e38b8058810f0004078803900b2326438b808680b300140048003000203c401c85c1012a26ac5248a5711ee276c5d3836905762284453889f115208bc5cc8dfd01c61fac5da886f150a1e8469e8a770486197c02c810d0216304c3ef8145036207640528c9c80cf16640b04059849e0504092810a8003001400040538ce6055c02981ec805705c40fa81f680030024002813700ce285c015800100b23264033823680fb37dc04c40678e2e000605b813703fa0004069402b8a8227c2000c005149200ac0b88001000a0ce406483c90e3a229c44f886f150a019c4c7820503b20aec85580c5028e03fc1d285ec80cf032438e88a10fd634f444f8a85114e21bc584802b02e2000400280390b8207c447b82bb06ea027c05480dd12e22814227807b01d20444033807c813f001400181eb20e629442db809e81d334f403d8d2f021500060fe80050e3a228400089c481bb326402d40d3800a020a054c32902f207ec68e837b0151032600183dc816f001404a406783ba304c17780c9039500ae00280c7000704dc00280090056034c06e8a170a8a14dc4b88a051aea000c28e8cb9032a02dc03340dd8e2e00ae0158008813f21d407c402b805603a407a8a49140a037478280f5167205c404a89ab13b61fac5a88189007e294458489ab013e0aec2878d4a81bb281406e8f04817f014c05f800e81bb03b401ec1cd01c100ae07480f501a6281404a8009135627140008813114215344f884f50c22041c01589db0a6e39ac50b898f02e20124300803d00be2f640e082ab03a20372083ca05001204062a689f101da3c12074c0f501a6020c64c851d02e2016c0808117020e0134209868701d214c202dc17100b5041e34581331dd904060b8819500b503e60d3863281eb00247e0800919f6034e00280d281d700cc0298407001e04f451440d380720022006c00d1309031e00680c6813f00340c5408d801a3f82042c00d209101e6006809e80ef00340424075801a1a42039c00d0d110186069803f027a05a403c4039800a00e451f4057807e034c101801c80871dec03b4039800a003403980c7001a00e4039805900c2141c38e88a110c21fac5908a5d135628cc4ed8001188a03ac10f89c5007e00740c4816302d6015c089800f0086056c0cb81e080af00344508a5d000227141b48233069e0e84108403980e60164030809500ea26ac519871d11422184590889f150a0aec01c8c4303be03f201cc00d0b5e1c74450882110c21fac0448c4501d6015c4258111110a1fe4086883b0002229c43788750a0e02341748a511256172c2058423034a063401c408d8b5e1c744508821138a227c54288a710de1b3c31780d30742)) (q (ReplayFast.packedGroup 6 0x22843f5872d06a2004c075802e8027003400580a300d6338417f80350c8e055c02340118006003438b800b002e00cc05f840701be08cc05280cb00ca06da000c649015600046fb811500c60074580815700f9003e005800301ca004400980030e2e012402a8003001e00440058013013a1c7445080a30e2e001c068401380060044005801700de1c5c073400f80260044006800f0075004e00580e500050046005800301ca00e400b800300960044173800b18ea1c74450886100262ff200bc01700050046006803d0016181c04382af011e021404b813d0ef600641a54003800a00440068339004a0b9c7de801f147e00ac03d8b9b0e3a04ac45088a710c21fac5da8b2101120f6c001898f1492295c5308a508057002c03f401f803e002c06b80e1014e02f200fc0251f7a0b9c008800b005a027401582e30286029c00f402d801a00947de82e70022002c63a802b00861dec01380e71c2e008401b81d304520ec4049402b80160b8c08f4025801625c4280800b12e21e34015802500f2002c4b8800d0aae28cc0b8851d0b4e00cc775402b801600b405e800d007e0114015804f213d011600580d7005b0034008802d0077011401f805d069a3384035402d805a020a01cc057001900b6030800c80230014005897100221e32012c00d01320ec411980928047002c82f4011800a0044005850112e1004600280110016008c7de802500d20b8c51f4025802a0032011c00d0022002c1fb871d114200543f5872d06a2003404c896704660bfc32380a5030e026a00ac0150115004600280108033300c02c401185ce2624007c00d001601d403b8045007e0174043805f0696014c263400b800a02540058005007208da005c00d003202a4011800f00220094449871d11421fac3968351000a05c4005806d031201e42d384ad021e024402f80ef00760142012c00f001a008c02680110142027c1a8872d205a030c45a400f801a004400c80a900461924005c00500f205c403681890066169c2d1810f0952130c02e809100be003c077803b044a002c1314023801a004400c80a9011a001401180811735008e00c80a9000a00e4502801100f205c4006856f00da00cc2d385a302ea12e425484c300ba017c007822506923e2c13d89db1e062284011802d004a121a016c09b00622402011c023005a3b7a046c0050c920234015822d009e00d2055c64901e60232054c03901f500060e78000814b036c00040a183c6000204fc3d50001025e0a68000802b005400040939baa0002048c62b000101960328000811f0a94000407d9f8e0002023c0470001002e18180008007000c00540779f8a0002035c0b300010176718800080b72c9400040598f820002029c0bb000101461728000809f0dfc000403d86ee000201dc1c5000100c60dc8000805b06fc00040238646000200cc005000200ec0168023001a00e40188a490bf6030400c4031807600440068023007a00b4118871d113e2a14453886f13e2276c4c788f703b2150450b8171006229440eb818d087a110c2228531018a0bc417783a9009d00c60008053007e00c40154019803201445d88075038e02b2026c001017229ac02684371e31014600086690d160e0408780b5165e369a01dc02d007500f60008323007900b6016802300b208dc00084f50c2205c4300848d0fde017a016c02300220034000807707aa0144334802d007e01ac02d80ab03de11b2028c0010c2212343f78e3100be043c05a8b2f1d85008e01180948093017461d40319c62427a012ca3f0fd621841738a5112560c9c2d8805101221ffc0124023807200c40248011112623dc51f898f02a2276c50288a1114e14dc43087eb10de285c730871702e2292448e81d90b5e22ec22180fd16d614c4260810b018a008c0af404980022cc4024909880eb000401f801d017e055c0f44049800200340188b3106460044024861f00ea13d4050847d0886103c1cd806d18ca06440da821503a228fc0408bdf042500ee01c85b2805b000401f802c806300c4000402d846a112c718866d042d00460028001001a0e3c0088a048037006c476401180020044847400d800a0034040800d007600b463a403b800200ec016800d002201f42a6830512f101f6182897a807700b4874800c805b0004016800d07ee281401d908e805b00b400640758002181c41f807d102201d2045c0010236021e1398000810b1acc27386fc81030c044ed406980d2276a03fc98f063625c2035c61118110036002800d0129009e68d80008027146c20b891f004d0036009800d01160176104800080270034009402793ca15644b2401b95c61032009c08b18750036002806b001a1c7402e80010026006c2ff813b1932003438b8bd30e3a227c542807f0c92009a03fc0010026006c2ff823f0bba10cc21481bd00be02bc084809700fe03145ba407f80363264235401b800a006a02ec8a10fd6021200dc06b001a017404086590035017602e808b004d01760008013001a1c5c38e889f150a2cc406c4027801a1c7445087eb011e395c235401b80d6295a006c00500020034009801101c90036000801b00d6004c64c800d00e61c7444f80110e2e2a1401b8021045606e40cd81d120d63a446e48a168037004c00d807f01c9006e00d8013193201fc03587170a36105c10e401b80fe) (q (ReplayFast.packedGroup 2 0x2c00180e50002002c0088c750e3a228400680a3000e28fa006c001001e000c38b8073005e1c5c0068049006e009c01080310c863e9402d81d300510046000800f05ce141c005800d002a01c48068b9b00f6228409588610036276c5af804106d612940334001801a000c38b800f001600040088c750e3a) (ReplayFast.packedGroup 0 0x28009000a008c0008a050006156467c4003801625c2000c0b7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449879 : (runProg 6 (evenMask 217) (s2449879,get4 s2449879 0) p2449879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h61 h63 h64 h110 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u91 := (R u27 Z1322 27)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449879 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3548,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z984,Z4120,Z984,Z984⟩,Z1638,Z2677⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3820,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1150 71),(R (R Z1874 u5 5) u45 45),Z2793⟩,⟨⟨Z580,Z3946,Z580,Z580⟩,(R u27 Z1382 27),(R u57 Z2074 57),Z2910⟩,⟨⟨Z790,Z4040,Z790,Z790⟩,Z1513,Z2416,Z3313⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3596,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1027 u5 5),(R Z4136 u45 45),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1710,Z2693⟩,⟨⟨Z433,Z3859,Z433,Z433⟩,Z1193,(R u6 Z1920 6),Z2818⟩,⟨⟨(R u6 Z642 6),Z3973,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1414,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u123 Z3085 123)⟩,⟨⟨Z847,Z4057,Z847,Z847⟩,Z1534,Z2481,Z3339⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨(R u6 Z1063 6),Z4153,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1745,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z471,Z3901,Z471,Z471⟩,(R u57 Z1226 57),(R u7 Z1977 7),Z2846⟩,⟨⟨(R u7 Z694 7),(R Z3997 u45 45),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u61 61),(R u44 Z2231 44),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z884,Z4087,Z884,Z884⟩,(R Z1582 u91 91),Z2541,Z3390⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3776,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1103 70),Z1797,Z2768⟩,⟨⟨(R Z526 u91 91),Z3924,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1318 u89 89) u122 122),Z2033,Z2891⟩,⟨⟨Z742,(R Z4023 u45 45),Z742,Z742⟩,Z1490,(R (R Z2326 u110 110) u125 125),Z3297⟩,⟨⟨Z921,(R Z4104 u45 45),Z921,Z921⟩,Z1619,(R (R Z2592 u113 113) u122 122),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z994,Z4124,Z994,Z994⟩,(R u1 Z1647 1),Z2681⟩,⟨⟨(R u1 Z377 1),Z3826,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1156 71),Z1884,Z2800⟩,⟨⟨Z610,Z3956,Z610,Z610⟩,Z1386,(R u44 Z2119 44),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z800 1),Z4044,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1518,Z2421,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3610,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1035,Z4140,Z1035,Z1035⟩,Z1722,Z2697⟩,⟨⟨Z448,Z3864,Z448,Z448⟩,Z1200,(R u70 Z1935 70),Z2833⟩,⟨⟨(R u6 Z651 6),(R Z3977 u63 63),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1418,Z2185,Z3178⟩,⟨⟨Z858,Z4061,Z858,Z858⟩,(R u27 Z1540 27),(R Z2485 u110 110),Z3353⟩⟩,⟨⟨⟨Z187,Z3668,Z187,Z187⟩,⟨(R u6 Z1074 6),(R Z4157 u63 63),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1754,Z2753⟩,⟨⟨(R u27 Z480 27),Z3906,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1234 57),(R u71 Z1997 71),Z2855⟩,⟨⟨(R u71 Z714 71),Z4003,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1476 u89 89) u125 125),(R u44 Z2235 44),Z3245⟩,⟨⟨Z894,Z4091,Z894,Z894⟩,Z1587,(R (R Z2562 u52 52) u58 58),Z3425⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3784,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1118 7),(R u44 Z1804 44),Z2780⟩,⟨⟨Z554,Z3928,Z554,Z554⟩,(R u27 Z1324 27),Z2042,Z2898⟩,⟨⟨Z761,Z4027,Z761,Z761⟩,Z1494,Z2343,Z3301⟩,⟨⟨Z937,Z4108,Z937,Z937⟩,Z1624,(R (R Z2616 u52 52) u59 59),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,Z4128,Z999,Z999⟩,(R u65 Z1673 65),Z2685⟩,⟨⟨(R u65 Z396 65),Z3830,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1176,Z1892,Z2804⟩,⟨⟨Z618,(R Z3962 u45 45),Z618,Z618⟩,Z1390,Z2126,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u1 Z811 1),Z4049,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1523,Z2430,Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3616,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1043,Z4145,Z1043,Z1043⟩,Z1730,Z2707⟩,⟨⟨Z454,Z3874,Z454,Z454⟩,Z1210,(R u70 Z1947 70),Z2837⟩,⟨⟨(R u70 Z667 70),Z3983,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1422 u91 91),(R (R Z2218 u105 105) u108 108),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z868,Z4079,Z868,Z868⟩,Z1562,(R u57 Z2493 57),Z3376⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3691,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1089 70),(R Z4161 u63 63),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1773,Z2758⟩,⟨⟨(R u27 Z493 27),Z3914,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1291 u58 58),(R u71 Z2003 71),Z2862⟩,⟨⟨(R u71 Z723 71),(R Z4013 u63 63),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,(R u44 Z2239 44),(R u123 Z3256 123)⟩,⟨⟨Z898,Z4096,Z898,Z898⟩,(R Z1609 u64 64),(R (R Z2567 u52 52) u58 58),Z3445⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3792,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1127 7),Z1841,Z2784⟩,⟨⟨Z567,Z3933,Z567,Z567⟩,(R (R u27 Z1347 27) u59 59),Z2049,Z2902⟩,⟨⟨Z775,(R Z4031 u63 63),Z775,Z775⟩,Z1500,(R Z2351 u45 45),Z3305⟩,⟨⟨Z951,(R Z4112 u63 63),Z951,Z951⟩,Z1628,Z2627,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3579,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1003,(R Z4132 u45 45),Z1003,Z1003⟩,Z1696,Z2689⟩,⟨⟨Z421,Z3839,Z421,Z421⟩,Z1186,(R Z1902 u69 69),Z2809⟩,⟨⟨(R Z627 u69 69),Z3967,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1394,(R Z2142 u58 58),(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨(R u65 Z830 65),Z4053,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1529,Z2435,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3633,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1053 u69 69),Z4149,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1741,Z2729⟩,⟨⟨Z463,Z3879,Z463,Z463⟩,Z1215,(R u7 Z1962 7),Z2841⟩,⟨⟨(R Z682 u110 110),Z3993,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1428,(R u44 Z2227 44),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z876,Z4083,Z876,Z876⟩,Z1570,(R u57 Z2502 57),Z3384⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3749,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1097 70),Z4165,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1778,Z2764⟩,⟨⟨Z507,Z3919,Z507,Z507⟩,(R Z1295 u58 58),Z2014,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4019,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1485,(R u44 Z2243 44),Z3292⟩,⟨⟨(R u27 Z907 27),Z4100,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1614,Z2586,Z3472⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3806,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1142 71),(R Z1849 u108 108),Z2788⟩,⟨⟨(R Z576 u108 108),(R Z3938 u63 63),(R Z576 u108 108),(R Z576 u108 108)⟩,(R u27 Z1378 27),Z2060,Z2906⟩,⟨⟨Z784,Z4036,Z784,Z784⟩,Z1509,Z2412,Z3309⟩,⟨⟨(R Z976 u52 52),Z4116,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1634,(R u123 Z2640 123),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z986,Z4121,Z986,Z986⟩,Z1639,Z2678⟩,⟨⟨(R u1 Z370 1),Z3823,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),Z1880,Z2794⟩,⟨⟨Z583,Z3948,Z583,Z583⟩,(R u27 Z1383 27),(R u57 Z2078 57),Z2911⟩,⟨⟨Z792,Z4041,Z792,Z792⟩,Z1514,Z2418,Z3314⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3598,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1031,(R Z4137 u45 45),Z1031,Z1031⟩,Z1715,Z2694⟩,⟨⟨Z437,Z3860,Z437,Z437⟩,Z1194,(R u6 Z1921 6),Z2819⟩,⟨⟨(R u6 Z644 6),Z3974,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,(R (R (R Z2169 u108 108) u110 110) u122 122),(R u123 Z3087 123)⟩,⟨⟨Z852,Z4058,Z852,Z852⟩,(R u27 Z1535 27),(R (R Z2482 u108 108) u110 110),Z3341⟩⟩,⟨⟨⟨Z161,Z3649,Z161,Z161⟩,⟨(R u6 Z1067 6),Z4154,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,(R Z2750 u125 125)⟩,⟨⟨Z472,Z3902,Z472,Z472⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1988 71),Z2847⟩,⟨⟨(R u7 Z697 7),(R Z3998 u45 45),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1457,(R u44 Z2232 44),(R u123 Z3242 123)⟩,⟨⟨Z886,Z4088,Z886,Z886⟩,(R Z1583 u91 91),Z2548,Z3413⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3778,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1105,Z1798,Z2770⟩,⟨⟨Z527,Z3925,Z527,Z527⟩,(R (R Z1319 u89 89) u122 122),Z2038,Z2892⟩,⟨⟨Z749,Z4024,Z749,Z749⟩,Z1491,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3298⟩,⟨⟨Z925,Z4105,Z925,Z925⟩,Z1620,(R Z2593 u122 122),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,Z4125,Z995,Z995⟩,(R u1 Z1649 1),Z2682⟩,⟨⟨(R u1 Z379 1),Z3827,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1158,Z1886,Z2801⟩,⟨⟨Z612,Z3958,Z612,Z612⟩,Z1387,(R u44 Z2121 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z802 1),Z4045,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1519,Z2422,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3613,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1037,Z4141,Z1037,Z1037⟩,Z1724,Z2698⟩,⟨⟨Z450,Z3866,Z450,Z450⟩,Z1202,(R u70 Z1938 70),Z2834⟩,⟨⟨(R u6 Z653 6),(R Z3978 u63 63),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1419,(R u123 Z2213 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z860,(R Z4062 u63 63),Z860,Z860⟩,(R u27 Z1545 27),(R Z2486 u108 108),Z3372⟩⟩,⟨⟨⟨Z188,Z3670,Z188,Z188⟩,⟨(R u6 Z1076 6),Z4158,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1760,Z2754⟩,⟨⟨(R u27 Z484 27),Z3907,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 Z1235 57),(R u71 Z1999 71),Z2857⟩,⟨⟨(R u71 Z717 71),Z4009,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2236 44),Z3247⟩,⟨⟨Z895,Z4092,Z895,Z895⟩,Z1589,(R (R Z2563 u52 52) u58 58),Z3427⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3786,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),Z1828,Z2781⟩,⟨⟨Z555,Z3930,Z555,Z555⟩,(R (R u27 Z1344 27) u59 59),Z2043,Z2899⟩,⟨⟨Z769,Z4028,Z769,Z769⟩,Z1496,Z2345,Z3302⟩,⟨⟨(R Z948 u91 91),Z4109,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1625,(R (R Z2618 u52 52) u59 59),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,Z4129,Z1000,Z1000⟩,(R u65 Z1679 65),Z2686⟩,⟨⟨(R u65 Z399 65),Z3833,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1178,Z1895,Z2805⟩,⟨⟨Z619,Z3964,Z619,Z619⟩,Z1391,(R u44 Z2128 44),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z814,Z4050,Z814,Z814⟩,Z1525,Z2432,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3619,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1045,(R Z4146 u63 63),Z1045,Z1045⟩,Z1731,(R Z2721 u61 61)⟩,⟨⟨Z457,Z3875,Z457,Z457⟩,Z1212,(R u70 Z1950 70),Z2838⟩,⟨⟨(R u70 Z670 70),Z3984,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1423 u91 91),(R u44 Z2224 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z872,Z4080,Z872,Z872⟩,Z1563,(R u57 Z2496 57),Z3378⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3696,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1091 70),Z4162,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1774,Z2760⟩,⟨⟨Z496,Z3916,Z496,Z496⟩,(R Z1292 u58 58),(R u71 Z2004 71),Z2863⟩,⟨⟨(R u71 Z726 71),(R Z4014 u63 63),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1482,(R u44 Z2240 44),Z3257⟩,⟨⟨(R u27 Z900 27),Z4097,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1610 u64 64),Z2579,Z3446⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3801,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1129 7),(R Z1846 u108 108),Z2785⟩,⟨⟨Z570,Z3934,Z570,Z570⟩,Z1375,Z2051,Z2903⟩,⟨⟨Z777,Z4032,Z777,Z777⟩,Z1502,Z2409,Z3306⟩,⟨⟨Z952,Z4113,Z952,Z952⟩,Z1629,(R u123 Z2629 123),Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3589,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1004,(R Z4133 u45 45),Z1004,Z1004⟩,Z1701,Z2690⟩,⟨⟨Z424,Z3841,Z424,Z424⟩,Z1187,(R u6 Z1912 6),Z2810⟩,⟨⟨(R Z628 u69 69),Z3968,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,(R (R (R (R Z2164 u105 105) u108 108) u110 110) u122 122),Z3052⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4054 u45 45),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1530,Z2469,Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3635,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1055 u69 69),Z4150,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1742,Z2736⟩,⟨⟨Z466,Z3881,Z466,Z466⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1965 7),Z2843⟩,⟨⟨Z686,Z3994,Z686,Z686⟩,Z1449,(R u44 Z2228 44),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z878,Z4084,Z878,Z878⟩,Z1575,(R u57 Z2503 57),Z3385⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3756,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1099 70),(R Z4166 u63 63),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1780,Z2765⟩,⟨⟨(R Z521 u91 91),Z3920,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1307,Z2019,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4020,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,Z2317,Z3293⟩,⟨⟨Z911,(R Z4101 u63 63),Z911,Z911⟩,Z1616,(R (R Z2588 u113 113) u122 122),Z3477⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3809,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1144 71),(R Z1850 u108 108),Z2790⟩,⟨⟨(R Z577 u108 108),Z3941,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u27 Z1379 27),Z2061,Z2907⟩,⟨⟨Z786,Z4037,Z786,Z786⟩,Z1510,Z2413,Z3310⟩,⟨⟨(R Z977 u52 52),Z4117,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1635,Z2674,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3563,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z988,(R Z4122 u63 63),Z988,Z988⟩,Z1640,Z2679⟩,⟨⟨(R u1 Z373 1),Z3824,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),Z1881,Z2796⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3952,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u27 Z1384 27),(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z795 1),Z4042,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,Z2419,Z3315⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3602,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1032,(R Z4138 u45 45),Z1032,Z1032⟩,Z1720,Z2695⟩,⟨⟨Z440,Z3861,Z440,Z440⟩,Z1196,(R u6 Z1923 6),(R Z2830 u63 63)⟩,⟨⟨(R u6 Z648 6),Z3975,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1416,Z2170,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z854,Z4059,Z854,Z854⟩,Z1537,(R (R Z2483 u108 108) u110 110),Z3351⟩⟩,⟨⟨⟨Z163,Z3661,Z163,Z163⟩,⟨(R u6 Z1069 6),Z4155,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1749,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z474,Z3904,Z474,Z474⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1993 71),Z2853⟩,⟨⟨(R u7 Z700 7),Z4000,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,(R u44 Z2233 44),(R u123 Z3243 123)⟩,⟨⟨Z889,(R Z4089 u63 63),Z889,Z889⟩,(R Z1585 u91 91),Z2551,Z3415⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3780,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1113 7),Z1799,Z2771⟩,⟨⟨Z528,Z3926,Z528,Z528⟩,(R (R Z1320 u89 89) u122 122),Z2039,Z2896⟩,⟨⟨Z751,Z4025,Z751,Z751⟩,Z1492,(R (R Z2328 u105 105) u125 125),Z3299⟩,⟨⟨Z928,Z4106,Z928,Z928⟩,Z1621,Z2594,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z997,Z4126,Z997,Z997⟩,(R u1 Z1655 1),Z2683⟩,⟨⟨(R u1 Z383 1),Z3828,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1163,Z1889,Z2802⟩,⟨⟨Z613,Z3960,Z613,Z613⟩,Z1388,Z2122,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u1 Z804 1),Z4046,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1520,Z2424,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3614,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1039,Z4142,Z1039,Z1039⟩,Z1725,Z2699⟩,⟨⟨Z451,Z3868,Z451,Z451⟩,Z1204,(R u70 Z1941 70),Z2835⟩,⟨⟨(R u70 Z661 70),Z3980,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1420,(R u123 Z2215 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z863,Z4077,Z863,Z863⟩,(R u27 Z1546 27),(R (R Z2487 u108 108) u110 110),Z3373⟩⟩,⟨⟨⟨Z189,Z3689,Z189,Z189⟩,⟨(R u6 Z1077 6),Z4159,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1763,Z2755⟩,⟨⟨(R u27 Z486 27),Z3908,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1269,(R u71 Z2000 71),Z2858⟩,⟨⟨(R u71 Z720 71),Z4010,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2237 44),(R u123 Z3254 123)⟩,⟨⟨Z896,(R Z4093 u45 45),Z896,Z896⟩,Z1598,(R (R Z2565 u52 52) u58 58),Z3437⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3787,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),Z1837,Z2782⟩,⟨⟨Z564,Z3931,Z564,Z564⟩,(R (R u27 Z1345 27) u59 59),Z2045,Z2900⟩,⟨⟨Z771,Z4029,Z771,Z771⟩,Z1497,Z2346,Z3303⟩,⟨⟨(R Z949 u91 91),Z4110,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1626,(R (R Z2619 u52 52) u59 59),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,Z4130,Z1001,Z1001⟩,(R (R Z1687 u105 105) u113 113),Z2687⟩,⟨⟨(R u65 Z405 65),Z3835,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1181,(R Z1900 u69 69),Z2806⟩,⟨⟨Z622,Z3965,Z622,Z622⟩,Z1392,(R u44 Z2130 44),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u65 Z821 65),Z4051,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,Z2433,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1048,Z4147,Z1048,Z1048⟩,Z1733,(R Z2722 u61 61)⟩,⟨⟨Z459,Z3876,Z459,Z459⟩,Z1213,(R Z1952 u110 110),Z2839⟩,⟨⟨(R u70 Z673 70),Z3987,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1425 u91 91),(R u44 Z2225 44),Z3199⟩,⟨⟨Z873,(R Z4081 u45 45),Z873,Z873⟩,Z1564,(R u57 Z2497 57),Z3380⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3710,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1093 70),Z4163,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1775,Z2761⟩,⟨⟨Z501,Z3917,Z501,Z501⟩,(R Z1293 u58 58),Z2005,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4015,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1483,(R u44 Z2241 44),(R Z3261 u125 125)⟩,⟨⟨(R u27 Z903 27),Z4098,(R u27 Z903 27),(R u27 Z903 27)⟩,(R Z1612 u64 64),Z2580,Z3469⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3803,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1130 7),(R Z1847 u108 108),Z2786⟩,⟨⟨Z574,Z3936,Z574,Z574⟩,(R u27 Z1376 27),Z2054,Z2904⟩,⟨⟨Z778,Z4034,Z778,Z778⟩,Z1505,Z2410,Z3307⟩,⟨⟨(R Z973 u52 52),(R Z4114 u45 45),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1630,Z2630,Z3521⟩⟩⟩,⟨⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨Z1022,(R Z4134 u45 45),Z1022,Z1022⟩,Z1705,Z2691⟩,⟨⟨Z428,Z3854,Z428,Z428⟩,Z1190,(R u6 Z1914 6),Z2812⟩,⟨⟨Z633,Z3970,Z633,Z633⟩,Z1412,(R (R (R (R Z2166 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z845,Z4055,Z845,Z845⟩,Z1531,Z2470,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3642,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1057,Z4151,Z1057,Z1057⟩,Z1743,Z2742⟩,⟨⟨Z468,Z3896,Z468,Z468⟩,(R u57 Z1223 57),(R u7 Z1968 7),Z2844⟩,⟨⟨(R u7 Z688 7),Z3995,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),(R u44 Z2229 44),(R (R Z3208 u110 110) u125 125)⟩,⟨⟨Z880,Z4085,Z880,Z880⟩,Z1576,(R u57 Z2505 57),Z3386⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3763,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1100 70),(R Z4167 u63 63),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1795,Z2766⟩,⟨⟨(R Z524 u91 91),(R Z3921 u45 45),(R Z524 u91 91),(R Z524 u91 91)⟩,Z1312,Z2025,Z2888⟩,⟨⟨Z735,Z4021,Z735,Z735⟩,Z1487,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3294⟩,⟨⟨(R u27 Z913 27),Z4102,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1617,(R (R Z2589 u113 113) u122 122),Z3489⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3816,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1146 71),(R Z1851 u108 108),Z2791⟩,⟨⟨(R Z578 u108 108),Z3942,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u27 Z1380 27),(R u57 Z2067 57),Z2908⟩,⟨⟨Z787,Z4038,Z787,Z787⟩,Z1511,Z2414,Z3311⟩,⟨⟨Z978,Z4118,Z978,Z978⟩,Z1636,Z2675,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3564,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z990,(R Z4123 u45 45),Z990,Z990⟩,(R u1 Z1644 1),Z2680⟩,⟨⟨(R u1 Z376 1),Z3825,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),Z1883,Z2797⟩,⟨⟨Z609,Z3954,Z609,Z609⟩,(R u27 Z1385 27),Z2117,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z798 1),Z4043,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2420,Z3316⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3606,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1034,(R (R Z4139 u45 45) u63 63),Z1034,Z1034⟩,Z1721,Z2696⟩,⟨⟨Z443,Z3862,Z443,Z443⟩,Z1198,(R u6 Z1925 6),(R Z2832 u63 63)⟩,⟨⟨(R u6 Z650 6),Z3976,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,(R u44 Z2179 44),Z3158⟩,⟨⟨Z856,Z4060,Z856,Z856⟩,(R u27 Z1539 27),(R (R Z2484 u108 108) u110 110),Z3352⟩⟩,⟨⟨⟨Z164,Z3665,Z164,Z164⟩,⟨(R u6 Z1071 6),Z4156,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1752,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u27 Z477 27),Z3905,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1994 71),Z2854⟩,⟨⟨(R u7 Z703 7),Z4001,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,(R u44 Z2234 44),(R u123 Z3244 123)⟩,⟨⟨Z892,Z4090,Z892,Z892⟩,(R Z1586 u91 91),Z2560,Z3417⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3783,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1116 7),Z1800,Z2776⟩,⟨⟨Z548,Z3927,Z548,Z548⟩,(R Z1321 u122 122),Z2040,Z2897⟩,⟨⟨Z758,Z4026,Z758,Z758⟩,Z1493,Z2341,Z3300⟩,⟨⟨Z931,Z4107,Z931,Z931⟩,Z1623,(R (R Z2615 u52 52) u59 59),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,Z4127,Z998,Z998⟩,(R u65 Z1670 65),Z2684⟩,⟨⟨(R u1 Z386 1),Z3829,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1172,Z1890,Z2803⟩,⟨⟨Z616,(R Z3961 u45 45),Z616,Z616⟩,Z1389,Z2124,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u1 Z806 1),(R Z4047 u63 63),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1522,Z2425,Z3320⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨Z1041,Z4144,Z1041,Z1041⟩,Z1727,Z2700⟩,⟨⟨Z453,Z3873,Z453,Z453⟩,Z1207,(R u70 Z1944 70),Z2836⟩,⟨⟨(R u70 Z664 70),Z3981,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,(R u123 Z2216 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z866,Z4078,Z866,Z866⟩,(R Z1558 u63 63),(R u57 Z2490 57),Z3375⟩⟩,⟨⟨⟨Z190,Z3690,Z190,Z190⟩,⟨(R u70 Z1086 70),Z4160,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1768,Z2757⟩,⟨⟨(R u27 Z490 27),Z3912,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1274,(R u71 Z2002 71),Z2859⟩,⟨⟨(R u71 Z721 71),Z4011,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2238 44),(R u123 Z3255 123)⟩,⟨⟨Z897,Z4095,Z897,Z897⟩,Z1608,(R Z2566 u58 58),Z3441⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3789,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),Z1838,Z2783⟩,⟨⟨Z565,Z3932,Z565,Z565⟩,(R (R u27 Z1346 27) u59 59),Z2048,Z2901⟩,⟨⟨Z772,Z4030,Z772,Z772⟩,Z1499,Z2348,Z3304⟩,⟨⟨(R Z950 u91 91),Z4111,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1627,(R u123 Z2625 123),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3577,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,(R Z4131 u63 63),Z1002,Z1002⟩,Z1693,Z2688⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3837,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1184,(R Z1901 u69 69),Z2807⟩,⟨⟨Z625,Z3966,Z625,Z625⟩,Z1393,Z2135,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u65 Z824 65),Z4052,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,Z2434,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3632,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1051 u69 69),Z4148,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1736,(R Z2725 u61 61)⟩,⟨⟨Z460,Z3877,Z460,Z460⟩,Z1214,Z1958,Z2840⟩,⟨⟨(R u70 Z676 70),Z3989,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1426 u91 91),(R u44 Z2226 44),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z875,Z4082,Z875,Z875⟩,Z1569,(R u57 Z2499 57),Z3382⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3746,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1095 70),(R Z4164 u63 63),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1777,Z2762⟩,⟨⟨Z504,Z3918,Z504,Z504⟩,(R Z1294 u58 58),Z2011,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4018,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1484,(R u44 Z2242 44),Z3291⟩,⟨⟨Z905,Z4099,Z905,Z905⟩,(R Z1613 u64 64),Z2583,Z3470⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3805,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1139 71),Z1848,Z2787⟩,⟨⟨(R Z575 u108 108),(R Z3937 u63 63),(R Z575 u108 108),(R Z575 u108 108)⟩,(R u27 Z1377 27),Z2059,Z2905⟩,⟨⟨Z781,Z4035,Z781,Z781⟩,Z1508,Z2411,Z3308⟩,⟨⟨(R Z975 u52 52),Z4115,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1633,(R u123 Z2638 123),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3593,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1025 u5 5),(R Z4135 u45 45),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1707,Z2692⟩,⟨⟨Z431,Z3858,Z431,Z431⟩,Z1191,(R u6 Z1918 6),Z2813⟩,⟨⟨(R u6 Z635 6),Z3972,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1413,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u123 Z3083 123)⟩,⟨⟨Z846,Z4056,Z846,Z846⟩,Z1533,Z2471,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3644,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1060 6),(R Z4152 u63 63),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1744,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z469,Z3897,Z469,Z469⟩,(R u57 Z1225 57),(R u7 Z1974 7),Z2845⟩,⟨⟨(R u7 Z691 7),Z3996,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),(R u44 Z2230 44),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z882,Z4086,Z882,Z882⟩,(R Z1581 u91 91),(R u57 Z2506 57),Z3388⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3775,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),Z1796,Z2767⟩,⟨⟨(R Z525 u91 91),(R Z3922 u45 45),(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R Z1317 u89 89) u122 122),Z2028,Z2890⟩,⟨⟨Z739,Z4022,Z739,Z739⟩,Z1488,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3296⟩,⟨⟨(R u27 Z916 27),Z4103,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1618,(R (R Z2591 u113 113) u122 122),Z3491⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3817,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1148 71),Z1852,Z2792⟩,⟨⟨(R Z579 u108 108),Z3944,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u27 Z1381 27),(R u57 Z2072 57),Z2909⟩,⟨⟨Z789,(R Z4039 u45 45),Z789,Z789⟩,Z1512,Z2415,Z3312⟩,⟨⟨Z981,Z4119,Z981,Z981⟩,Z1637,Z2676,Z3547⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449879 ok2449879)
