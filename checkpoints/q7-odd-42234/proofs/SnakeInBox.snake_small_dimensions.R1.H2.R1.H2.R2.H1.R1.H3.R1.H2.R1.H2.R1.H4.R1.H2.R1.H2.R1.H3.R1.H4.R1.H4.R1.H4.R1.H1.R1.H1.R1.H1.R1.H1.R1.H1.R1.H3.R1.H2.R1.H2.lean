import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2457822 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (lf 92919941079177) (lf 46734412128323) (lf 1044961022799544484)) (node (node (lf 401425) (lf 15301927012) (lf 401425) (lf 401425)) (lf 1450153) (lf 14832738501) (lf 13429788191944442740780)) (node (node (lf 88520954912905) (lf 128654135607336) (lf 88520954912905) (lf 88520954912905)) (lf 31339638497305) (lf 999917878962176198) (lf 1153051262549885104)) (node (node (lf 10805813401) (lf 136354072559706) (lf 10805813401) (lf 10805813401)) (lf 16980091053) (lf 138553297830044) (lf 2089087))) (node (node (node (lf 303109) (lf 11274616837) (lf 303109) (lf 303109)) (lf 129205167038635) (lf 56630151028807) (lf 1071984270166999238)) (node (node (lf 12013756563) (lf 12080783412) (lf 12013756563) (lf 12013756563)) (lf 12282388643) (lf 16040714443) (lf 139104127590573)) (node (node (lf 120407060603027) (lf 102266795671606) (lf 120407060603027) (lf 120407060603027)) (lf 16711622837) (lf 8120901717) (lf 8523817079)) (node (node (lf 29140078370853) (lf 139654620758136) (lf 29140078370853) (lf 29140078370853)) (lf 12819292335) (lf 140202699579599) (lf 17249067261))) (node (node (node (lf 756683911430455428) (lf 15301910628) (lf 756683911430455428) (lf 756683911430455428)) (lf 12685025453) (lf 57729796874311) (lf 15638257893)) (node (node (lf 810733704834072708) (lf 15436226662) (lf 810733704834072708) (lf 810733704834072708)) (lf 103915996881045) (lf 6107619411) (lf 16040911023)) (node (node (lf 12684861595) (lf 126456320278586) (lf 12684861595) (lf 12684861595)) (lf 103916399648923) (lf 4501428942933745877066) (lf 141303956185305)) (node (lf 8412526040113757855876) (lf 17248542909) (lf 6778806307) (lf 3178765))) (node (node (node (lf 385041) (lf 11275395112) (lf 385041) (lf 385041)) (lf 12819226795) (lf 129207314800843) (lf 131407546245291)) (node (node (lf 118209782145171) (lf 119856968712216) (lf 118209782145171) (lf 118209782145171)) (lf 105015642841255) (lf 1761367) (lf 16040927409)) (node (node (lf 10805829783) (lf 15301640276) (lf 10805829783) (lf 10805829783)) (lf 68723570860061) (lf 6241869909) (lf 8255266875)) (node (lf 127005875298467) (lf 1153024871049330848) (lf 1876069) (lf 3277079)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (lf 101716705222821) (lf 55531042054213) (lf 4353927054535982596166)) (node (node (lf 1450129) (lf 15704580202) (lf 1450129) (lf 1450129)) (lf 3557187619) (lf 1695823) (lf 15906726061)) (node (node (lf 7969714099905612644488) (lf 100067638165556) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416639157) (lf 999917328870719638) (lf 974899)) (node (node (lf 11476967587) (lf 128658162139236) (lf 11476967587) (lf 11476967587)) (lf 9298010295745849426076) (lf 8523604055) (lf 572022031244836926))) (node (node (node (lf 1351813) (lf 12214255621) (lf 1351813) (lf 1351813)) (lf 129205167022243) (lf 98530627489893313900199942) (lf 1071983720075411622)) (node (node (lf 29138736029715) (lf 12483436602) (lf 29138736029715) (lf 29138736029715)) (lf 6863008549520194945170) (lf 8781650092566125297862) (lf 61030076833839)) (node (node (lf 120409073901723) (lf 119858981978166) (lf 120409073901723) (lf 120409073901723)) (lf 12416524441) (lf 66526426865689) (lf 8523800679)) (node (lf 99517145063587) (lf 17114325151) (lf 1144036915530088606) (lf 2105599))) (node (node (node (lf 9887797121271134814212) (lf 15704563818) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 3837319128084159971336) (lf 15638257833)) (node (node (lf 47832447000599) (lf 16644186232) (lf 47832447000599) (lf 47832447000599)) (lf 846776247694688404) (lf 14698602707) (lf 131407411994831)) (node (node (lf 14832378013) (lf 139650460008506) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 122610379350171) (lf 140754200363192)) (node (lf 30239724216359) (lf 17248542897) (lf 7181459491) (lf 3293453))) (node (node (node (lf 1433745) (lf 12214919222) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 1053962173263995074) (lf 131407411765419)) (node (node (lf 7896026202252887867526) (lf 136349643374616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 855785096552530086) (lf 4353854988144777773078) (lf 15906709681)) (node (node (lf 12819095707) (lf 16912449620) (lf 12819095707) (lf 12819095707)) (lf 12685107381) (lf 6241820749) (lf 68727664902236)) (node (lf 8486322021408760414342) (lf 13356277955) (lf 468429893160960036) (lf 3162411)))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 112163408068740) (lf 4353927053985891008550)) (node (node (lf 1812127763) (lf 16912539772) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 6375989319) (lf 139104127639757)) (node (node (lf 7969822190145161560200) (lf 117659824472116) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12416639145) (lf 66526426882133) (lf 811091)) (node (node (lf 12013854883) (lf 128658296356966) (lf 12013854883) (lf 12013854883)) (lf 69823216705567) (lf 69825364451415) (lf 141304358756543))) (node (node (node (lf 319495) (lf 1089608) (lf 319495) (lf 319495)) (lf 1053944579064422562) (lf 127008023044291) (lf 57731273498665)) (node (node (lf 46732801155093) (lf 1187924) (lf 46732801155093) (lf 46732801155093)) (lf 270246767524986916) (lf 12396576851988690042896) (lf 69826438291503)) (node (node (lf 981886983952629915) (lf 136351656640566) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 66526426767385) (lf 7986798647)) (node (lf 99517413531813) (lf 140200551866543) (lf 51683221241936) (lf 2105593))) (node (node (node (lf 1286277) (lf 16912523388) (lf 1286277) (lf 1286277)) (lf 4228243495) (lf 113813212455107) (lf 136904835899561)) (node (node (lf 84023517438318590189256710) (lf 17046839422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339772698647) (lf 14698569875) (lf 140203773452495)) (node (node (lf 8117414157133615939732) (lf 15301640264) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 122610245066907) (lf 8523849851)) (node (lf 56628540203047) (lf 17248526521) (lf 15369789635) (lf 3244303))) (node (node (node (lf 1695879) (lf 1105992) (lf 1695879) (lf 1695879)) (lf 11879702701) (lf 7315628109) (lf 1062978719843958954)) (node (node (lf 18143619768341) (lf 100066832859176) (lf 18143619768341) (lf 18143619768341)) (lf 855784546461073558) (lf 119311441748167) (lf 17248886993)) (node (node (lf 14966841503) (lf 126458199326806) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 8389369885) (lf 68726725247036)) (node (lf 57728185999399) (lf 13624729795) (lf 128108474425541) (lf 3277119)))) (node (node (node (node (lf 873787397950718084) (lf 1089553) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082665643) (lf 125358017388676) (lf 131407143526599)) (node (node (lf 14161191059) (lf 10201735192) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 14966989007) (lf 15906676909)) (node (node (lf 10404368998033204142098) (lf 128654940913716) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297257) (lf 5973401625) (lf 1859795)) (node (node (lf 8338730055520019054755) (lf 136355146301546) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819325111) (lf 140202699612375) (lf 140754602934462))) (node (node (node (lf 1368199) (lf 14362386518) (lf 1368199) (lf 1368199)) (lf 11611234469) (lf 1035945575395639430) (lf 66527500738633)) (node (node (lf 99516071190675) (lf 14630920282) (lf 99516071190675) (lf 99516071190675)) (lf 270246767524872212) (lf 5839167571) (lf 16040943823)) (node (node (lf 4093911069) (lf 12482936890) (lf 4093911069) (lf 4093911069)) (lf 105016045559987) (lf 136354006220952) (lf 66528373178424)) (node (lf 6641602578041397330052) (lf 9371806279240076607646) (lf 1859683) (lf 3219847))) (node (node (node (lf 1679517) (lf 1187975) (lf 1679517) (lf 1679517)) (lf 11879702695) (lf 129206375243971) (lf 61030211084387)) (node (node (lf 118208171548823) (lf 102264782405656) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091763) (lf 414379549934632980) (lf 17248936173)) (node (node (lf 6375612447) (lf 16912449608) (lf 6375612447) (lf 6375612447)) (lf 33539064504365) (lf 999920078253801626) (lf 8523833451)) (node (lf 127005338443943) (lf 1153025970829459632) (lf 15504007331) (lf 3277077))) (node (node (node (lf 927837191354318982) (lf 14362402902) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450159) (lf 15906480331) (lf 68726792478797)) (node (node (lf 3246879176145877762056) (lf 117659019165736) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 66524279136309) (lf 119311441649815) (lf 1153052362330144944)) (node (node (lf 2214830105) (lf 139652339056726) (lf 2214830105) (lf 2214830105)) (lf 139100906021021) (lf 139103053766813) (lf 140754468831420)) (node (lf 3837174995301750325256) (lf 15235375299) (lf 128108474179749) (lf 3211591))))) (node (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (lf 101716705222823) (lf 55531042021443) (lf 1062975421309026468)) (node (node (lf 663569) (lf 15435874311) (lf 663569) (lf 663569)) (lf 1466419) (lf 15906480325) (lf 15906726117)) (node (node (lf 119309428007061) (lf 136350717116456) (lf 119309428007061) (lf 119309428007061)) (lf 66524279119913) (lf 999917878962176150) (lf 1007735)) (node (node (lf 725166411895472272) (lf 138553095848026) (lf 725166411895472272) (lf 725166411895472272)) (lf 16980091037) (lf 1826911) (lf 572024230805094494))) (node (node (node (lf 565253) (lf 11275378728) (lf 565253) (lf 565253)) (lf 102816082649251) (lf 56630687899719) (lf 1071984270166999206)) (node (node (lf 14161240211) (lf 12214255633) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 120409073885339) (lf 12214403126) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 5973385241) (lf 8121147495)) (node (node (lf 55528357437477) (lf 139654889193596) (lf 55528357437477) (lf 55528357437477)) (lf 12819292319) (lf 140202699579551) (lf 17249067261))) (node (node (node (lf 237585) (lf 15435874309) (lf 237585) (lf 237585)) (lf 15906250925) (lf 44535120453641) (lf 136904835916005)) (node (node (lf 810733705035423876) (lf 15704342545) (lf 810733705035423876) (lf 810733705035423876)) (lf 846777897163571364) (lf 5839151123) (lf 17114718415)) (node (node (lf 14832345243) (lf 128655343566906) (lf 14832345243) (lf 14832345243)) (lf 103916399583387) (lf 4501428942933745877018) (lf 141303956054201)) (node (lf 1368103) (lf 12819308721) (lf 7181492323) (lf 3195149))) (node (node (node (lf 647185) (lf 12080021511) (lf 647185) (lf 647185)) (lf 16040452267) (lf 129207314768067) (lf 130307900334283)) (node (node (lf 118209782210711) (lf 125354526933016) (lf 118209782210711) (lf 118209782210711)) (lf 105015642841239) (lf 52232641470535) (lf 17248936145)) (node (node (lf 12819112095) (lf 15435874388) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 8389369947) (lf 8255135803)) (node (lf 127005875364007) (lf 1597507) (lf 59930162274341) (lf 3277083)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 55531042086981) (lf 4353927054535982596134)) (node (node (lf 1712273) (lf 16643981319) (lf 1712273) (lf 1712273)) (lf 3557187603) (lf 5436465223) (lf 139104127639781)) (node (node (lf 7969822190145161576596) (lf 102266661453876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974313) (lf 1777753) (lf 1007715)) (node (node (lf 12013838499) (lf 136354743648356) (lf 12013838499) (lf 12013838499)) (lf 1564735) (lf 6376054815) (lf 4686022498755334094910))) (node (node (node (lf 1613957) (lf 12214902838) (lf 1613957) (lf 1613957)) (lf 837765199746654370) (lf 98531217785703672605851654) (lf 1908841)) (node (node (lf 46732801122323) (lf 589841) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 1712209) (lf 69826438324303)) (node (node (lf 120409073868947) (lf 125356540198966) (lf 120409073868947) (lf 120409073868947)) (lf 16711622825) (lf 8120901705) (lf 8523800663)) (node (lf 125905424130211) (lf 105015911309487) (lf 1144036915530023070) (lf 17249050873))) (node (node (node (lf 1286289) (lf 16643981317) (lf 1286289) (lf 1286289)) (lf 8707709976289488486564) (lf 3837319128084159954952) (lf 136904835915945)) (node (node (lf 47832446984211) (lf 16912449553) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163456660) (lf 14430134467) (lf 131407411994799)) (node (node (lf 12684861589) (lf 688200) (lf 12684861589) (lf 12684861589)) (lf 102816351084699) (lf 121510733439131) (lf 140754200232120)) (node (lf 56628003282983) (lf 17248542881) (lf 106993846205060452603936802) (lf 3326221))) (node (node (node (lf 1695889) (lf 12482723847) (lf 1695889) (lf 1695889)) (lf 8781505959783715651750) (lf 1679437) (lf 1071986469458690250)) (node (node (lf 7896026205551489900678) (lf 138548666662936) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 855785096552530070) (lf 4353827965996922093590) (lf 17248919761)) (node (node (lf 14966579355) (lf 17046683732) (lf 14966579355) (lf 14966579355)) (lf 12685107373) (lf 8389369941) (lf 68727664902204)) (node (lf 8486322024707362447494) (lf 13624713411) (lf 486444291670442020) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 1089543) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 1026932878448541828) (lf 128108608643271)) (node (node (lf 5570224147) (lf 17046683655) (lf 5570224147) (lf 5570224147)) (lf 3959840803) (lf 7449731143) (lf 139104127639725)) (node (node (lf 50031738724379) (lf 119858847760436) (lf 50031738724379) (lf 50031738724379)) (lf 12416639129) (lf 48934106603545) (lf 811059)) (node (node (lf 15235080355) (lf 136354877866086) (lf 15235080355) (lf 15235080355)) (lf 69823216672815) (lf 69825364418639) (lf 140203773386943))) (node (node (node (lf 581639) (lf 688133) (lf 581639) (lf 581639)) (lf 1417261) (lf 127008023109831) (lf 66527500755017)) (node (node (lf 46732801187861) (lf 14362001425) (lf 46732801187861) (lf 46732801187861)) (lf 270246767524986900) (lf 14027448525) (lf 13503516619794991923246)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 34638710399003) (lf 136903762043033) (lf 7986667575)) (node (lf 125905692598437) (lf 140200551866527) (lf 51683221241888) (lf 3162371))) (node (node (node (lf 1417349) (lf 17046683653) (lf 1417349) (lf 1417349)) (lf 7449468967) (lf 120410416455883) (lf 16712016041)) (node (node (lf 100615582834835) (lf 92369177608216) (lf 100615582834835) (lf 100615582834835)) (lf 4353710855362368127014) (lf 981902380672499858) (lf 140203773452463)) (node (node (lf 1302559) (lf 15435874376) (lf 1302559) (lf 1302559)) (lf 846779546229620890) (lf 122610245001371) (lf 8389615723)) (node (lf 100616656707747) (lf 17248526513) (lf 15369789603) (lf 3260687))) (node (node (node (lf 1433759) (lf 688135) (lf 1433759) (lf 1433759)) (lf 11879702701) (lf 14027432139) (lf 1071985919098699946)) (node (node (lf 18143619768329) (lf 102265856147496) (lf 18143619768329) (lf 18143619768329)) (lf 1515577) (lf 119311441748119) (lf 17248886961)) (node (node (lf 8191210140627843104918) (lf 128657222615126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665309) (lf 68725718556749) (lf 141304224653533)) (node (lf 3837174995301750325284) (lf 14161600707) (lf 128108474425509) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 1187973) (lf 1089541) (lf 1089541)) (lf 129204361732267) (lf 1630279) (lf 131407143526567)) (node (node (lf 10403111059) (lf 11274616849) (lf 10403111059) (lf 10403111059)) (lf 12148170915) (lf 16040730831) (lf 16980484301)) (node (node (lf 102815008792731) (lf 136351522422836) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297241) (lf 66526426882121) (lf 1859763)) (node (node (lf 1351717) (lf 138554169589866) (lf 1351717) (lf 1351717)) (lf 12819325103) (lf 122610245099679) (lf 1153061708313116862))) (node (node (node (lf 1630343) (lf 14630469637) (lf 1630343) (lf 1630343)) (lf 12684992683) (lf 44535120453701) (lf 66527500738601)) (node (node (lf 99516339626131) (lf 15301640209) (lf 99516339626131) (lf 99516339626131)) (lf 103915996995749) (lf 6107603027) (lf 16040943791)) (node (node (lf 6241394717) (lf 117660227125306) (lf 6241394717) (lf 6241394717)) (lf 105016045559979) (lf 136354006220952) (lf 66528373047352)) (node (lf 8412490009117514285188) (lf 12819341497) (lf 6913040483) (lf 3227907))) (node (node (node (lf 1679533) (lf 10200743943) (lf 1679533) (lf 1679533)) (lf 12819243183) (lf 129207314784459) (lf 59930565173291)) (node (node (lf 118209782161559) (lf 10201137176) (lf 118209782161559) (lf 118209782161559)) (lf 101717107957927) (lf 396363501956268052) (lf 16040960177)) (node (node (lf 4228112407) (lf 17046683720) (lf 4228112407) (lf 4228112407)) (lf 33539064504349) (lf 990912328639266970) (lf 8523833435)) (node (lf 127005875314855) (lf 1153025970829459616) (lf 15772442819) (lf 3162391))) (node (node (node (lf 1187857) (lf 14630469639) (lf 1187857) (lf 1187857)) (lf 11879686313) (lf 14027432133) (lf 68726792478765)) (node (node (lf 119307280507029) (lf 119858042454056) (lf 119307280507029) (lf 119307280507029)) (lf 31339772715033) (lf 122609976631447) (lf 1071986469257216176)) (node (node (lf 10625473221738958618640) (lf 125358956118106) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12685058221) (lf 138553297944780) (lf 140754468700348)) (node (lf 3837174995301750308872) (lf 8338874188302428700867) (lf 130307497435301) (lf 3342663))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309923) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289447) (lf 46734412161093) (lf 1062977070777794724)) (node (node (lf 1187977) (lf 15436144742) (lf 1187977) (lf 1187977)) (lf 3691421747) (lf 15906611405) (lf 16980484331)) (node (node (lf 119307817394313) (lf 138549740404776) (lf 119307817394313) (lf 119307817394313)) (lf 66524279119897) (lf 972895731106496662) (lf 974947)) (node (node (lf 2617548835) (lf 139652607492186) (lf 2617548835) (lf 2617548835)) (lf 139100905971885) (lf 6376087639) (lf 572024230805094462))) (node (node (node (lf 1122437) (lf 12080021509) (lf 1122437) (lf 1122437)) (lf 129204361715875) (lf 56630687883331) (lf 1044962122311188646)) (node (node (lf 7748434236364146507923) (lf 12215001142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824099) (lf 16040714439) (lf 1957999)) (node (node (lf 102815008776339) (lf 12214501430) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280873) (lf 66526426865737) (lf 8121147479)) (node (lf 55528894308389) (lf 17114325175) (lf 1144036915530088654) (lf 17249067257))) (node (node (node (lf 368657) (lf 15436128358) (lf 368657) (lf 368657)) (lf 12684992677) (lf 3837319128084159971396) (lf 128108608659625)) (node (node (lf 1237015) (lf 15704662122) (lf 1237015) (lf 1237015)) (lf 846777897163571348) (lf 6107586627) (lf 17114718383)) (node (node (lf 10805813397) (lf 136351925076026) (lf 10805813397) (lf 10805813397)) (lf 105015911276715) (lf 122610379350227) (lf 136904835801273)) (node (lf 30239321546787) (lf 17248542905) (lf 6913024035) (lf 3244301))) (node (node (node (lf 9961593105864873607174) (lf 12080701492) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 981897982156300482) (lf 130307900334251)) (node (node (lf 6715326495144419672198) (lf 126454038577176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 100617327796375) (lf 4353854988144777773126) (lf 17248919785)) (node (node (lf 14966595743) (lf 15704342612) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 6241869853) (lf 2072701)) (node (lf 6715398561535624495238) (lf 5570617411) (lf 486445941139456068) (lf 3178785)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 97926681079912863791333380) (lf 4353900032388126785574)) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 6376005711) (lf 130307900350669)) (node (node (lf 7969822186296669536392) (lf 12080185396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974297) (lf 5973401685) (lf 1007699)) (node (node (lf 15235063971) (lf 138553766936676) (lf 15235063971) (lf 15235063971)) (lf 69823216705591) (lf 8523604047) (lf 141304358887647))) (node (node (node (lf 73735) (lf 12483338298) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 118211393151171) (lf 66527500755045)) (node (node (lf 29139004497941) (lf 1187912) (lf 29139004497941) (lf 29139004497941)) (lf 33538930286613) (lf 5436465225) (lf 69826438324271)) (node (node (lf 837756402579759250) (lf 126456051843126) (lf 837756402579759250) (lf 837756402579759250)) (lf 16711622809) (lf 5973286937) (lf 8523800631)) (node (lf 125905692565667) (lf 105015911309471) (lf 1144036915261587614) (lf 17249050873))) (node (node (node (lf 1417361) (lf 16644087928) (lf 1417361) (lf 1417361)) (lf 1433647) (lf 1663051) (lf 16712016101)) (node (node (lf 47832447049751) (lf 16912621692) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 14430134419) (lf 140203773485263)) (node (node (lf 14832345237) (lf 14362001480) (lf 14832345237) (lf 14832345237)) (lf 855787295844221098) (lf 121510733373595) (lf 136904768684216)) (node (lf 56628540153895) (lf 12685090993) (lf 15504023779) (lf 3162383))) (node (node (node (lf 1302663) (lf 12483354682) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 5436448837) (lf 1071986469458690218)) (node (node (lf 7896026205551422750854) (lf 139648178307096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 828762948696850582) (lf 4353854988144777674774) (lf 17248919729)) (node (node (lf 12819095703) (lf 119861129461846) (lf 12819095703) (lf 12819095703)) (lf 12685107357) (lf 6241820701) (lf 68727664771132)) (node (lf 8486322024707295297670) (lf 14161584323) (lf 486445941139210276) (lf 3211569)))) (node (node (node (node (lf 1597587) (lf 1106053) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 125357547602052) (lf 131407277777063)) (node (node (lf 10134659219) (lf 17046757502) (lf 10134659219) (lf 10134659219)) (lf 3959840787) (lf 14027448523) (lf 16980484325)) (node (node (lf 50031738707987) (lf 125356405981236) (lf 50031738707987) (lf 50031738707987)) (lf 16711622839) (lf 5973401673) (lf 679987)) (node (node (lf 12013887651) (lf 138553901154406) (lf 12013887651) (lf 12013887651)) (lf 69823216672799) (lf 69825364418591) (lf 140754603065566))) (node (node (node (lf 1122439) (lf 1089620) (lf 1122439) (lf 1122439)) (lf 7315365933) (lf 963883583311200390) (lf 66527500754985)) (node (node (lf 83418980732527781374738436) (lf 14362484822) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 252230719546621972) (lf 114912791199888) (lf 16040943847)) (node (node (lf 2214830107) (lf 139650191573046) (lf 2214830107) (lf 2214830107)) (lf 4501284810151336230954) (lf 16644776150) (lf 2039929)) (node (lf 125906229469349) (lf 140200551833775) (lf 51682952740896) (lf 3187075))) (node (node (node (lf 1679493) (lf 17046741118) (lf 1679493) (lf 1679493)) (lf 7449600047) (lf 129206509478091) (lf 1117020816129425576)) (node (node (lf 118207768879251) (lf 98966247473176) (lf 118207768879251) (lf 118207768879251)) (lf 4353710855362368126998) (lf 51132995510293) (lf 9372022478413690945710)) (node (node (lf 2214846487) (lf 15704342600) (lf 2214846487) (lf 2214846487)) (lf 855786745484361882) (lf 999920078253867210) (lf 8389615707)) (node (lf 127004935774371) (lf 17248526497) (lf 15772475619) (lf 3293455))) (node (node (node (lf 1695903) (lf 1106004) (lf 1695903) (lf 1695903)) (lf 11879702697) (lf 13758980293) (lf 1941613)) (node (node (lf 3246879172297385738248) (lf 11274879016) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 31339772813353) (lf 122610110881991) (lf 15638077617)) (node (node (lf 1318945) (lf 136353804124246) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 68725718556701) (lf 139104127525053)) (node (lf 3837138962656239321096) (lf 15235342531) (lf 130307766132933) (lf 3178821)))) (node (node (node (node (lf 73733) (lf 10200743941) (lf 73733) (lf 73733)) (lf 102815948431523) (lf 47833655337027) (lf 127008828350631)) (node (node (lf 12013723795) (lf 11275477032) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 13893198023) (lf 16980484269)) (node (node (lf 120407194837147) (lf 138550545711156) (lf 120407194837147) (lf 120407194837147)) (lf 12416622761) (lf 48934106505241) (lf 1728691)) (node (node (lf 29139809902627) (lf 139653681234026) (lf 29139809902627) (lf 29139809902627)) (lf 12819325087) (lf 140202699612367) (lf 140203706269886))) (node (node (node (lf 40134926082057) (lf 14630821978) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 57729259987013) (lf 57731139051561)) (node (node (lf 99516339658901) (lf 15302008932) (lf 99516339658901) (lf 99516339658901)) (lf 103915996995733) (lf 5704933443) (lf 17114718439)) (node (node (lf 10805813403) (lf 119859250413626) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 16644776088) (lf 545000433077911608)) (node (lf 8412526037914533249156) (lf 12819341489) (lf 7181475939) (lf 3326211))) (node (node (node (lf 918828892453732484) (lf 10201653272) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040468655) (lf 120410416439491) (lf 131407546245347)) (node (node (lf 100615985488019) (lf 10201235480) (lf 100615985488019) (lf 100615985488019)) (lf 105015777091751) (lf 414377900465750036) (lf 17248936169)) (node (node (lf 6375596055) (lf 14362001492) (lf 6375596055) (lf 6375596055)) (lf 68723570860085) (lf 999919527894007962) (lf 8523833403)) (node (lf 100617059360931) (lf 1153025970829394080) (lf 15772442787) (lf 3211543))) (node (node (node (lf 139273) (lf 14630838362) (lf 139273) (lf 139273)) (lf 11879686313) (lf 14832771277) (lf 68726792429645)) (node (node (lf 119307817394327) (lf 125355600674856) (lf 119307817394327) (lf 119307817394327)) (lf 66524279136297) (lf 118211661586583) (lf 1153052362329948336)) (node (node (lf 10805829789) (lf 126458467762266) (lf 10805829789) (lf 10805829789)) (lf 12685058205) (lf 121510666272924) (lf 139104060407996)) (node (lf 97318121824421) (lf 1613893) (lf 1062977070778040516) (lf 3195211))))) (node (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (lf 128105521160359) (lf 55530505183301) (lf 1892455)) (node (node (lf 1319057) (lf 15704342535) (lf 1319057) (lf 1319057)) (lf 3959857203) (lf 8707854109071898132676) (lf 15906726093)) (node (node (lf 6789122479188201341064) (lf 139649252048936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279021593) (lf 999917878962077846) (lf 974931)) (node (node (lf 11208532131) (lf 126459138850916) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 8523604059) (lf 572024230804963390))) (node (node (node (lf 1220741) (lf 12080685108) (lf 1220741) (lf 1220741)) (lf 129205167055019) (lf 56630687948871) (lf 1071984270166769830)) (node (node (lf 1220629) (lf 12482723857) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 16040845519) (lf 69826438324327)) (node (node (lf 120407194820755) (lf 117659958689846) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 48933972287513) (lf 8121147447)) (node (lf 55528894341157) (lf 17114325167) (lf 1004422578034032798) (lf 17249067257))) (node (node (node (lf 630801) (lf 15704342533) (lf 630801) (lf 630801)) (lf 15906218149) (lf 3837319124235667931144) (lf 16712016103)) (node (node (lf 30238650343447) (lf 16643981329) (lf 30238650343447) (lf 30238650343447)) (lf 828761849185206420) (lf 6107586579) (lf 140203773485287)) (node (node (lf 12684894365) (lf 138550948364346) (lf 12684894365) (lf 12684894365)) (lf 105015911276699) (lf 122610379350219) (lf 140754200363224)) (node (lf 56627600613411) (lf 12819243169) (lf 7181459523) (lf 3260685))) (node (node (node (lf 1302673) (lf 12214255623) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 1053955576194228418) (lf 131407411962059)) (node (node (lf 7895918115861830975622) (lf 128653061865496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642742935) (lf 3468384250458863616022) (lf 15906709713)) (node (node (lf 10671579287) (lf 16643981396) (lf 10671579287) (lf 10671579287)) (lf 11658617006051033448476) (lf 68725718605909) (lf 68726792364093)) (node (lf 8486285992611741450374) (lf 6644359235) (lf 486445941139456036) (lf 3277089)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 125907840311491) (lf 4353927054535982366758)) (node (node (lf 5570207763) (lf 16912449543) (lf 5570207763) (lf 5570207763)) (lf 3691405347) (lf 7449747535) (lf 130307900350637)) (node (node (lf 7969822190145161576584) (lf 12080283700) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297269) (lf 48934106603593) (lf 1007667)) (node (node (lf 11476983971) (lf 139653278580836) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 8523603999) (lf 141304358887615))) (node (node (node (lf 188423) (lf 589829) (lf 188423) (lf 188423)) (lf 1053944578930204834) (lf 127007486173379) (lf 57731273498697)) (node (node (lf 46731190542357) (lf 688145) (lf 46731190542357) (lf 46731190542357)) (lf 31339638464533) (lf 5436448841) (lf 69826438291535)) (node (node (lf 981871590655615122) (lf 128655075131446) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614182553) (lf 8120901657) (lf 7986798679)) (node (lf 125906229436579) (lf 140200551866551) (lf 6376104025) (lf 2105597))) (node (node (node (lf 1679505) (lf 16912449541) (lf 1679505) (lf 1679505)) (lf 7449468971) (lf 12175328513094859710530) (lf 15638241449)) (node (node (lf 84022336846697872777953286) (lf 17046683665) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34638441930775) (lf 14698569923) (lf 140203773485231)) (node (node (lf 14832607389) (lf 14630469704) (lf 14832607389) (lf 14832607389)) (lf 855787295844221082) (lf 122610245066955) (lf 1153058409375531192)) (node (lf 56628540137507) (lf 12685090977) (lf 15772459235) (lf 3211535))) (node (node (node (lf 1433735) (lf 589831) (lf 1433735) (lf 1433735)) (lf 1369121227842879504) (lf 6241755205) (lf 1071986469458493610)) (node (node (lf 1253401) (lf 98967321215016) (lf 1253401) (lf 1253401)) (lf 855785096552431766) (lf 4353854987594686316566) (lf 15906513073)) (node (node (lf 14966579351) (lf 125358687682646) (lf 14966579351) (lf 14966579351)) (lf 16980091067) (lf 8389369933) (lf 563017030879117372)) (node (lf 1384489) (lf 15235326147) (lf 130307766132963) (lf 3277117)))) (node (node (node (node (lf 1597603) (lf 1187845) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 1026932878448541828) (lf 128108608413863)) (node (node (lf 10403094675) (lf 10200743953) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 14027448519) (lf 15906676941)) (node (node (lf 10404224882845128286226) (lf 126455917625396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107875993) (lf 8120901719) (lf 549504032302579762)) (node (node (lf 15235113123) (lf 139653412798566) (lf 15235113123) (lf 15235113123)) (lf 11732412989545260630046) (lf 122610245099727) (lf 140754603065534))) (node (node (node (lf 1237127) (lf 14362001413) (lf 1237127) (lf 1237127)) (lf 11879686315) (lf 1035941177349128326) (lf 57731273269289)) (node (node (lf 86321931657363) (lf 14630469649) (lf 86321931657363) (lf 86321931657363)) (lf 270245118056103956) (lf 1728595) (lf 17114718443)) (node (node (lf 4093878299) (lf 12482838586) (lf 4093878299) (lf 4093878299)) (lf 4501275802401721630746) (lf 14564376728) (lf 66528373178456)) (node (lf 125906229502117) (lf 140200551833759) (lf 50583441113120) (lf 3195139))) (node (node (node (lf 1417373) (lf 1187847) (lf 1417373) (lf 1417373)) (lf 11879702699) (lf 120410282221763) (lf 1925227)) (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (lf 4353683833214512447510) (lf 414379549934633028) (lf 16040960233)) (node (node (lf 4228128799) (lf 16643981384) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 999920078253867162) (lf 8389615675)) (node (lf 100617059377319) (lf 855787295642878112) (lf 15504007363) (lf 3326223))) (node (node (node (lf 1695919) (lf 14362001415) (lf 1695919) (lf 1695919)) (lf 11879702697) (lf 14832738507) (lf 68726792478821)) (node (node (lf 3246879176145877778440) (lf 11274977320) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 31339772813337) (lf 122610110881943) (lf 1153052362330144976)) (node (node (lf 2214846489) (lf 138552827412566) (lf 2214846489) (lf 2214846489)) (lf 139100906021037) (lf 139103053766861) (lf 140754468831452)) (node (lf 3837174991453258285064) (lf 14161633475) (lf 130307766132901) (lf 3162439)))) (node (node (node (node (lf 172037) (lf 10201636888) (lf 172037) (lf 172037)) (lf 129204227498147) (lf 47834058006599) (lf 131407143297191)) (node (node (lf 14161207443) (lf 12080021521) (lf 14161207443) (lf 14161207443)) (lf 12550856883) (lf 14966972619) (lf 139104127590605)) (node (node (lf 102814874558611) (lf 139650057355316) (lf 102814874558611) (lf 102814874558611)) (lf 12416622745) (lf 5973385289) (lf 15168323762)) (node (node (lf 55528894275619) (lf 138555109113976) (lf 55528894275619) (lf 55528894275619)) (lf 17114325179) (lf 140202699612319) (lf 141304359002361))) (node (node (node (lf 684626317392527492) (lf 15301640197) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686309) (lf 48933703852103) (lf 66527500509225)) (node (node (lf 702645114753925252) (lf 15435874321) (lf 702645114753925252) (lf 702645114753925252)) (lf 103916265447573) (lf 5704933395) (lf 16040911055)) (node (node (lf 10537361557) (lf 125356808634426) (lf 10537361557) (lf 10537361557)) (lf 103916399648939) (lf 1794139) (lf 66527433523256)) (node (lf 8412526040113556504708) (lf 12819341473) (lf 6778806339) (lf 3350935))) (node (node (node (lf 253969) (lf 11274616839) (lf 253969) (lf 253969)) (lf 11745452199) (lf 129206509461699) (lf 131407546245323)) (node (node (lf 118208171532435) (lf 117657945423896) (lf 118208171532435) (lf 118208171532435)) (lf 105015777091735) (lf 414379549934518292) (lf 16040927441)) (node (node (lf 10805829787) (lf 14630469716) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 1810525) (lf 8255266907)) (node (lf 127005338427555) (lf 1153025970560958624) (lf 8634112179769926238370) (lf 3227927))) (node (node (node (lf 270353) (lf 15301640199) (lf 270353) (lf 270353)) (lf 1450157) (lf 15906513101) (lf 68726792429613)) (node (node (lf 119309428007063) (lf 126455112319016) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136281) (lf 122609976533143) (lf 1153052362061512880)) (node (node (lf 10805829785) (lf 128657491050586) (lf 10805829785) (lf 10805829785)) (lf 16980091061) (lf 138553297944732) (lf 1153060608667254972)) (node (lf 101716168335525) (lf 46734143692867) (lf 1062977070778040484) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p2457822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c52b4b2b88fe11ec2fe4b298d82077c3114b2786220ba2592c7950f320ea450a4aeb88662baa591c48108212c862658431163e188428486c10d7e038c03c4b1f802e10c431086250d82079258ec6c10dfd2c6e01b803b0a1221e258cc04d009e022c3518700962f256c31e898e961f2c2c34f86a1161d2c5658a862b1622022404588ad0e0218f434a88bc962b18ac014802b106218dc31e884510822c4e2e6860096232c2c34e869b161f279402e8b0d87061dea585c7770ef20e044f24b09860200f407c4b07960e254c31e88fe960f18bc31888f4960b13242ae85550a12026c2bc812c93cb15e44f24b038942125437f4b01874e1b143cd4aff874a1e6257ec37f05892bee393873c95f30d5c38d82c494371b0450d4abf8a362afa57bc75b0f0d27260a4848513912bd614083d895e7074c1764af18e3a0baa577c72315db18cc39b4aeb8d7e1882574c62b0e712b9e352878295cb18cc39c4add8a161cfa568c1e105d92a76393873894ff0e345464a7d848a0172535c50b0e75207631d87388fcb0c9c3a440218baa188200ec84b003a29ac3f2881d00422b42526c5330e990086285853314fa20da00ec84b14d61f9440e801d104a293441b802114fe1d2a54ac6b7142529363f2881d0a6629343a54a7f8a1629f2535c84b153a20cc28f882e949b1f9440e801d104a0086010801f063629ac41448218c9a1d2200ec01d14fa007428a882e8fe30c9c3a5401d906e1f9440e83270a661d340628821105228d40e1862b004200743f88a7e90431fc4410862b0042007454a81f68fe318ac526439780ca0e5c3e988090fe12a5e0da864f0bfd291e34e83850ef1213e2e7871e8fcb213c4258a970fca0c145538021003e291a553c3050e751f96427884b15ba20a4062882514c60e94429829706120bb454b87e5060e20840ed8843154e2b8e390873695c3173c34185fe8fcb213c4258add105203144128a63074a2b8442947db8fb6203c3f24ae1952e123e390873a891b12342474adf863a2a22530c31d14c12b76427884b05fe2a5c5484adb85320da41614ad9863a0a041eb47d785fe2a423dfc0650f7e1f5a526c64b14992b5e1c58a8c95ab1c6c3364ad387161e1a543c12b0ab9213e54b8a87153a0bcc3a4862b109e2094180882114ea29363288a4d1085213e4198023003e137c2af856b158a213a526ca4d107d2b46179874a953b20cc011801f0f562a72543ca970f6220cc011801f09be008400f855f0ad6213c3bd835706fe2a1a567c3e9086d2a7654e884e95831ca45604acd86ea1df2565c12b06a92b2634b805c958f18d439c4ac586fe1dea561c7210f0d2b063578782949b008c0108a4c957f1c9439b4abd8d36272255dc3a514c52ae62dd8608956f108c55ac5bb0c1929f653e8832950b0e645424ab383b6188a558c29f075e0d3a557c4a50dfd2ab62d08aab8da21e52554c6b10f092a9e319882e94b31e5c52c8798954b099403c4aa38c8e1d1a550c30f0e95123e2478782953f0c843a54a9d8ad6137a54dc6a70c212a6614682d2952f14b44174a958c8e194c42181cd10412a4e2c1878695231c9c39d4a8f853e0dbc1a74a8d8b121cac3c34a8b853e0bac1e8834e95130a041ef4a8785722092542c29f05d52a0e392873a950316443c34a7f83ee208253ec023003e12e426d4a7b852e0c3c1754a798b2e11842ae4a778d42017253ac64b14e70cac3a44a718d7a1e5a537c4310a1129b6190874894d70a1415a4a69873e2712533c5870f0d29962c1850294c70a5c18482ea94c30a041f04a5f88c6157252ec32b14b70a041094a598b461b1403c4a578702017252ac7ad0e95294e010801f0569294618e81b50419293e2cc8508949b16ec2f44a4b85460a8400c4a49862a1d22523c7090569291618a874a9487190c3a34a418d161de251fc321147b1ec43a44a3b861228da51cc6bd0dfd28de1bf83e0946b0a5c18782ec94671e8c518c37f0ef128be143835d056128b614282f5056928ae20485e8945316ec2f34a278ebe289625d871688f311dc23c4a238c0217fc241869900b9288630085ff0906104250ac4a51429287e1148672943b0754325862494371afc03c4a198d6a19ca50bc7210f092856134807894271e943ca4a118bb20062507c22306a928360e6860a88f311e43bb4a0b8e3a0d042ab4a098f421e62503c3b3076201e2502c5d90e3d280e2e9871e94031e844ffc6c30f2926ee4dd800493fb029c26c49fb8f421e5a4fcc34f02e2155a4fbc12b0aad27d606482d493e7073416949f1819213a24f7c4850cd527b6342866a8cc319843c6877893d7167c2ce807893d3175438f49e78a1e135a4f2c57700b9278e15282a7003127863368673049211e402e49df8f421de24eec6850cd9276e35b866c93b31e843bb49d78f9e275602487b98f721f0a3d9c7b30009274e2ed84630ce1274633989cf8bb6177400c49cd800a01243d9880f0f81272e3cf879493931a7402e46938d261a4402e49c788c216742aa49c585320da41a749c38e3626b24e0c72d071a1e124dfc72f0c1126f622e83fa937701943db88110f9d26e63e78064936f0a3438b49b587de0fac33549b38996133400c49b183aa18924d7c0db0a0926b60ed86249357145c4b749a7934e26a6290851712b9269e4b3850d12e92696096800700b9) (ReplayFast.packedGroup 6 0x232429c8bd7052e0a740768a830112021c04282f3020e0af43d183e097af232428688a115060bcc3d18b6096cf22c42af8087010a019c42c804b10361e7c5b38bd700260a6c15080c101da2f96083853697af1e7c3a488b50a1a12e45f388bd17ca2fa43638bd711812fa638d8069009a1e5c339834504552f9e45a8643118222b45f0c72f16812d9e38d88b1116a143425c87450a6e1f9419788ad16ce2f7c45e8be10c012f7e25c8bce96cf013440d818b03710afe5ef806700d6169c2a48b3f0b060afc5b34bdd820603fc0524b67918222c445a850d0b062f5a4f4c013002a177a15fc71f116222d428684b913d2173450888bd057e02940628b6717ba2f963158b5497c7073444e4be187fa135a5ebc8ad17a71cbc25c8b4097331e7c31586310e92227419783251732226405888a09423216440d85d714212d2637f87010d7a1a54460862d11792cfe5f088b1116a2f5c46485111692157c03580670b5a2f4c44c8a830112021c17982ff167d2f4e2888087010a2f4a5f0c06b00ce013c02585ad17b71e8c2c04bd780d6019c027804b17ae16b43cf858097af2f5c3a54bd9834a0ad24f8c73313e12f5e5a488b1116a12e42c1855f00d6019c027804b0b5a1604286879f17b222845508bd7064e22944f8889897b322c42868087010a2f545ec4b49916a22c42c1855f00d6019c027804b0b5a16042868bdb11921e7c5f088a11692021c042804b10362f8c069831b018204425f1c087010a019c42c80ed012a0cb40884be1810e0214033885917c22f6c4648aa101d60c9c0884bdb818a2f6c45a4be1818a22d40338859012a03b455088c917b7144425c8bda97bf013c02585450af92f764648bdb8e4a13a25ecc89917a72f4c0844bd78e4a1ccc464830f11492f562898b4697a7029c5dd40998096206c04c80c097a3022c04486b70d0a1bf25e7c40909ad2f3635286fa97970d5c1584bc98cee179a5aacb5511592f1e25c84d696e70224042831916592dc62af8bba96ab2ddc46285bd16aa179c462808b011201ac034867517821d0432386d50df92d565b985e116e22ddc462808b01121e943a486471182108c51486750dfa1a945aa4b7396ee23142de87430e8a2dcc2f34bc5862a22925e1c31905d92f0633b8b730f56233215fc50b014e0afc44c88b117822e4e2998b9311692f0646488c516ee22c42de88ad0c7228aa5dfc56b0ed12ef61928748977712e426c4bb9851a2ede25c8716976b07843144bb383c218925d8c63d11592ebe027804b0af90afe46285bd16ee0afc5b585ea975b158426c4bab8c7222b215fc8c50cee23343d782be974f119c2ae42bf857e19d446286770ef2233215fc8c5057e19dc466837f174e23241ab80a716ee2eaa15fcba711920d5c0538b77057e2eae450830505710afe46285bd05820afc2f38ba981120214315863b042a22725d3c0ef16ee23142de804b10362dac06180bf057a004c00a80990bd61784462808b011219d433b88cd0f561c043238ba58bbe1c7a5d1c4670ab52e863538608973f16243c14b9d89722e6e2b584d89733142c4588b93915a12e45c0c40909b52dde5c088c916ee0cac190889d034a22825bbcb8111922ddc3158a3c96ef2e044648a3d03362e044648b93113a069445085e10112021c027804d0e820f841ef837f0d46191c5c088c90e8222745bb88c50b7a022c044806b00d2230437e86a50daa182c1d281cd11492e4e04480850ca608525bbcb811192066c4628089010e02145c98b771142069444e832b042a1d0432583df11821ca439888d1074a22925bbc5bd06422e6445a853316d62ddc1bf8b3511992e6604480870e661cac45288d1074a1e9c1ef4b97861e0a5c1614b958112021418c821497272e04464819b0bc20224042862b115a18f4317889d118208545b3831911a21cb44524b918e462e425c0c50b17012e463168736971f022404281db04152e361c5838d17170f741b788a8970f1a9c3054b8386120f825c0c19b170622d45c3889d034a18ec5c088a10e421c9c46888a51576036c44c8b89860e1cfa5c3c089010a2e1c3918727118222940ed831104152e1e04480850e6e18ac10a8b8585e61cea5c1c089010a1c945c0889d0e6e18ac5a68214970318ec39b4b7b8ea62dea5bfc4070bc92df62c1855496f719dc3b54b79897a12fc4e64b778096206c16182cb053a02fa5bac6470f561d225b9c08b011219d43804b718e561cbc46888c10c8e2d9a5b7c7ab0eed2db63b089b696d722b420488b08f6f20443db49d793ae01925b4c5830b652d9e0458089009e013435e8a3916cb1a8c37d4b6381920b5a5b0c089010e0be459f4b5f815a0aca5aec7230e7928e604580890f4228e25adc4bb16b3158426b47c18f8201225abc2f915212d562de808b011219d438086bd0c56182446047b58b06161c3da4b538112021c17982f907ae0e644524b5186ae1db25a7c35d0ed92d361798a8296970e7c1ee4b4991322d1e25c8b45816213625a1c63910151ed62aa88b88f671ed43d94b418846139259fc8a5074a0f7a59ec0b1056529e633b880b881217923eac4c914f11ace03286b30faa200c4054b3b8e122ce605881a506020ad259bc5bd166b19dc2f2441787d611d420b4b338b7616f44c986b513312cc63a8876c813b02740724b2f86222cb60ed821294af)) (q (ReplayFast.packedGroup 6 0xaf464c88c1184618ac6348c0511a21a9435a858917f62312611c2bf1192308c04e4c9b8e4a30223f0c065019e1f4c40487e099330afc04e84e11192269c5c888bc992f0a1c1584a3b8f4628ea64ac3af05e12e9e39784e497332e645aa42bf857e22c462b88bd013a12e4286855f174d324e14289f4991f1e943a34c858ea6323a63ec751173d31e63a887689873230431788ac97bf0a7c1784baf89722e9e5e788ac960b1ad431049cf86961c7a30cc51517bd0b7e14f871e813b2ebc15e806710b222d42648c8511920b7c29986190a12273c38f809d05ca2c1446086470c492c165d782bf116a321446482df0a6613244e7871f10b20af430c850900ce027440d8b05118a170c61c88bd16ee2e9a61cc2bf190a315c4644ba7915a2dac31785e8939f22d415e8c8511922ebc26486190a120b7c45685b918f223044e78ba70ba231f24e7c2bd175e22d426482bf190a232430c850918f2230438d85b9018a0b7c4568533113222c440d8859139e173c0708095117a22943178c390e6228ac0cd8c9311420a1417b82d499270afc641c37f05912e9e264850918f223042dc88ad0a66019c42c806b009e2e9c0728c8318fb22f45b5862f16ee17a263cc06b009e28442ea8ba68c3322d415f885900d631e41fa861898f32ebc45a84c9057a1c7c63c855d18fa0d1c1a08c8511920afc04480870f560f7263cc8b5057e216403583f10c33186421b4a4b8eba270216fcc8511920afc5d788b509920af4033885900d6013c2818a4b0f3e1e643ca82df0e95292e5d788b509920af464288c90a02106c281881b10b2234464980e114961c7c2dc89cf118a284463c88c10e8e1ca4353862b0c1131e664288c90f560afa525cc79192a292a649c2bd175e22d464288c9057e13242818c93116132561f8855c888b10242224c93914a019c42c806b009e1eb4627874b11420cb4195889901ca027444e80b1174e1c7c2e788bd145b069451642df85be0cb41dd80e5013a1de45d3865d0e3d32463a988bd191f19dc3b44c8d8f622a8a645c7b1153d2e2e2dd86311715321664282be990f022c04486750dfa1c0435a8641118a19dc45e4a378112021c51b4c859162148464288d10112021c64388a5091e28de17982f911421ebc51b4c899722230230ccbaf09920af4034804d10362164035804f0862186438f89e318fa157423386850d6a19b40ca822a990f2ebc45a84c9057a321c2848c890862292c38f86198c2618646024c89975e132415e885900d610dc1fa83f10e3e31e42ae4c87916a321406d88990f5e22c429088d10e4214e439d4c85857a0afc3d08b4918d222c446087231811320e40d88590032292c5014ba7802a026c5d34c818eb21e1261cc71b175e01a4026881b10b20e2c61c88d1071a22a41b7834f069a04ac0cb89cf045930e61c582bd187131fe0da820a98fb019c0258c7b814204b2525c81b10b2292a63cc06700960a7c151812c960b132428480e1053e0a845828463003131de2e68c4098eb1b1c3ca4c738e461cda638c32907ad31be072809d01360d3a636c52b0e7d31ae295873698d31e84633c6bd0f292f8e21b8015002e0fd4154871e978b18ac3298be2971b0224043838b171a2f141ef4c658116022435286fd18061a1446086a711892e36044808717192bde2c38af698c71da4630c08b011219d433b86fb0d6a231262fc6430c453176298873e97c72f8c3054c5b85321c7a62cc29d0e3d315e34a808b01121eac62ac64d0e01314e2c3878298a317340da86450c01313e0448087064228da626c013002e134a625c5bd0bcd28ee1798b61147622823e8c7d100c931261c5878a988f19042fe453985fe0c1445285391141311634a89de9693022c044862b1691310e26084e898830a5c38f4c3f8d4e1e0a61ec38d0f0d28e631586331472230261dc7a315fd30e65ed8798986f13042c284e8985f30bc4604c35802a04ac5d34bdb809e012c5ed4c338d6e1e72618c5210e7530be2e688bc985b1d4c3b64c2b898227c2614c7550ed9309e3d38089010e0e9418a83de984b1d5c5a74c238e4a1cdc28d88ac98431d5c60fc35d0edd307646286b70df9306e0d281f6983300f40fb4c1785320d3a60ac6750ed1304e1cc88a89823021c04280db181f0c6c0874c0d85421c7a603c5c30c112ffe29588ac97fb18b439c4789834a28a215ec04f00960af43c485990af91e2615f82bd1162160c4688bff180e1a14045808917fa1bf43528788971706942f447898112021c3c4878307161d745c54c0b8a661fc25fecc0717fa18ac3d588c91813148439b4bfd8d0a022c0448bfc97ff23446038bff1189301e04580890e421cb439488c9114a23043d586470e8e1d243808b730a660c3c34a889d1132228459d88bc97ff23443ac87830d4a1a9c4608c0317fe2322602c08b01121bfc3b986fa9807022c04487ab1803191c37f4bff8a421cdc3158bff175622f25ffc08b01121a545fec7af0e012fee3ac878297f319d42f24bf781620ad25fac0b117e7149c5f8c40909bd2fbe142871697db149c26b4beb834a0ac25f4c4090bd92f9e0d285ec97af16ec38b4b678baa19aa59fc5290e7928ee044808705e628da29cc089010e28ea15fc04f0096160215ec06b00ce16b4027804b0b02019c03585a70a8e22c445a850d167e160c42c82bf16ce) (q (ReplayFast.packedGroup 6 0xd943b64d138ed61da41b283630ade0122129c25504a60b4a688c3951007163c3c340ad815a0d9415947c98092200c3e44d0f89821392686ccdb124a1c9c635894a9a17158c4af4cf991ba00fc17b8cf888ff1be423f86fe99e705941ef4cf182ea16d2672c32b19c931be299874a93c7084c67883d703b21c6c38e89e318de10c4310850902ca33ca684c6510e99341e53a89629a0b1d443b547ed8b7625823dbc7b700091ee602487b90fd92b5656a834c9a070dbc3bc4d01812e04fc0604cff831206fa67ec191031e0d3267dc7550ac61da267cc28519de085267bc3570ed533d6114834c99e7129c03c4cf1869e057c1eb4cef83360ac2637c16107aa31ba676c5990f3933ae264871e82bf057c09e818295db146c5764ce9934e1cda673c7b112cd336e1888cdb12ce33963d88ce38ca61d22670c6510e91336e1888a850e6a336c4d380db0a5e237266fc45f07f53376260895e99b70c4414f82e903b6258c6398633129533664878cd7836a2b6a66ac355069a05044f04ac98d322b223fbc80f0fed334e0ed82e899a33344396873312f13346493872b1269333e3928727124d33364cb872b12e1332e0f082f099930e542ca8786976717645d9451d819214742754cc1886a125c25286fa9977098c1164cb987a20f041744cb78a1a2f1a657c2c70586052c05f4ca18746035c1754a598e62170c38b4a219442281e0158600936700a40d589b2901711fc25a43f78b76202a04ec7a5013a32841fb8a0714b200dc01c881510ca28d45b6837f0ef6277c342869d157a053434a8815001e22040dd82c9050632e25f1c5c30c152db63298bbc94b3332404e87a514b20e9c5b64bdf8812253a5b6c09d19920ea403c4b3b88122d6258dc28d0e6227ca503ccc9013a1e94270859909921e643ca8a9516361b1403c816902da155c2ae85090aee2db21fbcca119921e9404e84e105560fdc2cc84c90f321e5458d8a070d8a01e41db816d17c50fde1558ca10f4a2f7c59d8caf001e004440a88810c9a1a543a4877713be053c59183f706ee15f4656847d037208243804caf999202743d28a5919422f7c59d8cc90f4a02745038cc107ee142c299877b13be157c34a897b12c2238c25d8b449943332404e87a50d7a31a455186470f2e168c27a8627154b00e45524bdf8d0a1adc65b89de967733243d2809d167632d46578ca1006e00e41d78bde996b1b141d88796994332d465c8cae967733243d2809d19820fdc59d850b0ef6277c329855f090a1d2425a831919763282664c5a11401328665f8cb9194e0aac03c85a30f3205b45f184b719922f3c6504cc9997e24e44af8963124a1d8c661c7310e2d32864a9894f124612ec3988ca09973329c442887d111221d465c8868997709dc36286fe9677330429987a507ee277c3428675013a2cec35e8c690c8e1e5c27a87490c42189c2ec803904ca0b740f24b3b994e331c6618799140232d459d8b07076e32ea663c6c5198b0e9c3cb4cc38b4616846538cb5167701e443e8861111221d442e8b3b144d33063d283f713be1a543bd855f013a1d1c36b87950f2e16642d085a3074e01e4438887d110232cc43a4cbb994e328c65d4cbd927224dc49e8cb38a3e29ce25d8bce87ef32dc36286c30d6e02743d284e107ee29cc2cc84c90aee1e6458d807902d205b42ae850916db0fc42334a7387ee053c539805b0af929ce1fb87750abe29cc65b86c50d860aac04e8b6d0b4601e4007881510e221f40dc8a57090221d428f84bb195a2f3c4404cad8c9a18125b6c7a5013a1b0c3628cb506ae1e6461d83bb07521d2403c864d10d2218444082f517d50fde3d2809d196e1b0c3628cb50eca1cd44ec82490d2a1a6c36b83f70e921d1c179850b0a662db46608cbd195a22046594cc18b3213243cc855702d205044d24a738f4a194c5394cb585060a1c1428cb4997b1cd43b283f70a161adc35e8b6d198232b44c3897b197a2622656c6bd081232b45ad897c99831cd43b283f70d7a24ac656892c996f02743d287950f2e16842d18cb681f302c407c4cbf850e0a144904cbd8e62170c5134cbb91e2329c47f88fb120223dc65cc731144d32de1d3838107060ef403c8815157a01743bb8b6b88fa1bf204ec7a509c20224045809d18ae2f444ec88bd0cea2dac60186ff118218ac329889d189e1e244504b6b8cea23142de87a50dae1d1c5b58b770bd532d665a8caf006e00e464a8868995f01e45038cae996b21b44908cb380f232c61db8caf8b461e62656c7a113b21b5c3a482f30cea1af435b8ca716da308e317880a96db0d5c59e88da87ef308c4b083f716d932ae4468078995305b42844b6d8d7a1adc65382ab0d8a1b0c4ae896510ea20d44b1807913b2168c55e879906f20edc0b68939124a1cc45b684b717c72f8c28443f78d7a1adc4b08ca70d8a1b0c4b28875106a258c39789d90d362af41bc814112720a1c3b083f712be27ae260871687ef27ac2ab855907ee119a653c5bb0b7a2642652c73316d9328e0d285e68f9b203c3e64ca192aa24dc3af8c9f850e1c5a64ec3eb08cd3266013814b15792e9e2118585174d308e3d087a5133d2f6e5ed8c2298c7144439b4bdb9182318c468808b011218ac35e8bdb0dfd318e60282bf1192230445e809d0e4a157c28b8737119a1d443158c62980b0afc464809d0e4a) (ReplayFast.packedGroup 6 0x173c33685ff032a224258fc1a5145d2bb6495831b11c52a6e16382c5048a06ea547c46307f52256335823d0ce5224611c81b8911b14644f841a3834628a2444c7af1a5122163918aec9103175c590487d8bae2c7a43cc50f17a521d615f8b6e90db1ca454d401990720062434c83510d92196415886890a321444324861909a218242ec85510b921664248858902320c4408480f904e203a406c81f101920264228808900b210440247fd90461ff23f9c82d0fe51fa641e87e890e30e645474079903601e23efc81b0fbd00d60128034902b00a467f4041804a010201fc025007d01e640a80788023004403c400f801e01e2006c00d00f1006643c801890db21d400c486990d20062432c89100312186446801890bb225400c485991120062408c8710031203e4328018901b217400c4809910a0062402c88100311ff643080188fe721b400c47e990fa00623efc859003101be037801880db01b400c403b8076006201cc039003100d601a801880e301c400c4037806e0062024c7f3009100163f9800480cb202403247bd90121ef23ddc80d0f751f4e40687de8f9720443fe47c7901e1fa22e5c8050b9501963e9806480931f2c02447c58f8a01223dec7c7009100163de80048f771eec0024a1f8bba287a6a0c5bd144d2f163988bc487ef18bc1fb4b2180222c8258ac7af16292c7e0088b1e9393021c4e44cc18076330259fc305167d30d62688c34964b00ec5924b118f5e2c42688c72d1a2133263968cc89a43173c690451d8e66147263ec72b18f92c660448b189a7f1d7453f4a8b875e2a2a54dc5c3153534f6390873899970a846654ca1862632823c4c6310f112d263d08b489a771ea45804b298bb22ca25b0c2f316c1034601780d084df02041374a198baa28620bdc07f02f502d600f80b4819f00bc0674429806610a2215c03308551036011840c943b176450e44b1810612c267fc23919fd341e3d68d029a030c8456d4cd7863a335a627c7ad189d202e045880a982314cc6084acf80762b3a5e8c7a117a12c8e0158b2296e7192c5b94435807610d221cc03b087110de01d8436882b00ac20a4041806a010225ac08b096902fe01380be8183009c060403f806a00fa0c1c0870305285601d8a1481cb00dc07240e7806e039a075c03701d503a601b80e883d700e40f541e580720792076c03701d9104601584108187009c06141c1805207020f4c03903d107b601c81ec83cf00e40f344138056104a20cc02b083106fe01481be837700a40dd41bd805206f20dcc0290371057e043815e993b009c6804ae588ea327220bc02b082d286e14f8cd293a30e2c3c247cf8f9e0e64492839f12d61cb443a88b107360e7403c8ae513a20a0450d86490dfe125c4a586210b9a29d44b08d0712cd34d6219862893a31f3c1cc8925073e25ac39689d105e60cac1948d3512cd34be342877893a30a0457288b1106a27444b48d2986de27241f04d2588c219aa4e8c7cf073224941cf896b0e5a0e2c3a889d10f09344e0c083e093a3258c3e78399124a0e7c4b5872d10ea22c41cd839d00f21a943538965071621d441a8a8d0f0e25742c389d09a1b129c24c86fe89371be424d870095cb2b94686896095cb1f3c1cf896b0f5e25a43a88ae50c9221d4458839b073a01e41c585cd1a2534363d88d0d12cd344e5758cd89a1b1f3c1cf896b07322494396894b1a0f18e46354ce788c21754364866a99b32a344ae4ae58f9e0e64492839f12d61cb44b187b112ce339c4b08cd915ca252a4e8c95f08c21f541a4812b13a133e623084a899cf258c3d889670f9e0e64492839f12d6252c316872d18d5336e1c589e38ea2285a4d9c7510f091f3e140894b1a1a336c4928ce712ce1c9c31c896119b21f3c1948d1311b91f3e3e7894b1a76258c6868ce712ce1af44b58cdb124a18e44b088b110ea286c39389e31a4a18ac41a83d907be0dbc0b2816102fe25a4694803f0a7a08544d9850299cf278c4a58d3b1a0d278e4a58d0d19b62494673896113c6259c3938d2e93c7252c6868ce712c234943158cdb124a0cac3d687a719ae25a44b5890f0e5a278c1ab8d290e9a21d445888350a6633e24f1c7ad12d21e9c4b58d0d12960cac66d89250e5a18ac3a68d3b12c6349443a88b1106a34a41958533007e278a673c63919cd34ee68686330c5e259c4b08d3986561ec46704d37829215f269acd2311b91f3e6928d0d0c56336c49288b10f9e252c69a89630f2e25ac3968a7512ce18e44b082810df2173437f869512d234a4575880a9a6b343431588b1106a18cc317896712c20a0437c832b15920db41ec4d338b221e0a698c32b19c134be295873b19b30bcc17c8cd89a5b14bc5534d2b836617fa694cc7d12b934961408d249a4f04f41ed4d259a1a1f3c352862b1a4a0db4458883506d611fc02e4d258f9e336c49283d905e60cac194896711ba1c9c4a58d138a621cea3e7c7a912d61ec44b38cdb124a1cb44a5852b170a349a3e1c7511a2a1aac03287cf10221f0c6928d129a4f34343d88967129618e44b0852b0f5225ac66d89250e5a335c48782f90e75349633d86790091348e297873a9a431a3433584750bf9347e0b5834e93931de44e4877a9a3b1a1c344805c9a3710cc25447cd8f9a019268cc23d0459301e2118c069a1b339468689669a2f05d42db4d158ae2)))) (q (q (ReplayFast.packedGroup 6 0x17ac4be48019ad224ca3fbc31b0e951f6e3c186a70c8e245a2f5c6470e91122e041807f0b6905563428776826b16f438b40f38d26295c3bc400581e60e2c09a8005003b24fc49c893d0ac232f2002c0051b72044c00e89a71b7e10342c289751b4e23e2089c96f0b0a25ea00ecdbf193e0554143838b0972161441d887b116e23ec4c181a50039001600287630ec2257c47d8913130625b44bf850d0226272c13486cd0752045e45c8011001a003c3f44005822e269c002898b11fa369c48a4005934e001447b890f1b4e259a002c005088725d447c8da71221001600288ef1b56246a002c005081b23ec089cda71301001625c8561000a240c2d989ab154e13a42a182f9022500166d3800487cf264c6d388fe822f045c2858c9f0886257208bc11712c224544b7897b09720a1c27287170ac216c443f883f07ce122c26c84d7015610ec236840c822f0e2c08b88f7121e25a414383a5124a0bd416981cd18d2258a08bc11702ab25b425d87f6822f0e2c25c8117107621ec45b88fb1226260c0d28287003b272c2f5815509ae0e94201801d125117ae2dd85bd12fa1b1c4bf4117822e158425c84d589ae1024486401d85ea0b4c0e2801c82ab157c3bb877b0cea0d5c2f584d5056d04d66d18155022a04d43c38dba82ab368c4a48da50f0d04d66d18115026a1e1c4b54135822a368c09a878712f104d608a81350f0e261209ac1350f0e263a09ac50d022e1e1c48f41178e6a0012079cdad0f32368c0798949127624e4286872b127a12ec6d28561114e21ac27284e90b6216cc3c387830916055412a80650fc6150c0aa8091026a045a079c0f3100220f43ed896b0e5625723edc7db193f143428f894c907b2614395896c9003263c395896e8fb71c1c3ed87f78ac2135c3fac40912991f6e383872b0ac2135c2e2c40912b503ce08a8da301e6247c489890f1222143425d8561113e218c27485b30f0e35a40aa838f0fb6242208ac75d0ec62612079cda301e625ac4ae8969022a142c221c5190f7e2372215c7770ef60e0c349411592be130441a88b109ca13a46b4841b018a045449240f39b46110c47e898f12de03cc4bd440d881a1fd43fb87b30b8a10aa3fdc38f0fc103ce28684c10ac222ec43f84e90b661e1c6b480c502ea05541c7892b1b6a0c541ef830101e61d24177826d0c5611ae0e181f88887368c221846b120e23e4286856110be226c25d84e90b661e1c6b48155071e23c43edcdb5062a03bc29b874a8f8b0a840f3446b88d6142c286852311be1efe196874a88d7368c39a800508d5045618a82eb0e361c7415082a31a8e045452b877b1a6e0f6a08ac47907f6120c2408776803b0a1c15a8c97016602ac1ab83590f761dec3e2855f1b81001625d856109ca13a42d8801d0009044e0aa8113022a05ec3ed80ce800b122c25d87bf0b8216fc2dd803309ae2eec20480ab00091efe25d8c9e892705ec3de87e6800b10ac00287fa88d706944bc88b310ee15846b48787124e0e441c783151b6d110e6d1898511f6260c4b6850d0972110c1798749129e1394211864712f9110e25c81a50a1a22e441e88b710f613942748d690f0e1e0c062892907220e3c24983150f7e1d2417788010c56070c0f981f704da0f7c1ec817514ae16d423584430961370e2b48dc18816135a6d6c7991b5936fe4898585122136e64af858512b936b64d38da31b7636946d689671206262c4c089751236251414381a5118e222c6c48db905e60c4c5fb88e89b5b36ec3908da3134e2e146d64dbd90b6225c6da88e09b7726844bc8d91193625aa6d6c9a71b4a36b44b389031116231c4c58981128a25d448d8db98e5615840d2878707220e3c6dbcdb3060236d625d85610b6216cc24680650fce05ec09a85429b6716cc0ba83db1b630d5c64b4dad9b4a123c6d6890511ee23ec6d7c5611046227439087830d4a1cdc31585b10b6612ac0ba86f707b60e0c55e4dad8e420c0c48789151b5718ec6044da99b520bf418189089b5323bc17c88f09b4f0c0c39d4da58eba1d6c49e4da39b46161c2c4896c9b4725e42c289849b43086c3374d9f8b42168c0084d9d9af20fd42824d9b845233524d5c73b0e7226ac31d851711f136666cc88f1060e235a6ccc2ff05fa234a6cbc92f0cee24aa6cac52b11e9364e39b87210e4e24d26c8c98f0c76241a6c7c1650305363613182670331362e0ef86289b1324c44a28d6913412dee4c58b7b1331361e1148d1d0cd9361668e866a9b0701dc24f8d818ce622541154d7f8eae1d4c4a14d7d999e1cda6bdc4a3093e0fea6bcc03b006e1412075c16f01d535de6b488d69aeb1d543a9897e970f170c3948b869adf35bc6b9c99d0cee263a6b8c16b025935be4ce8d6b131d2cd66538b349adb21644028d6b8b7a1792503c029140d35a63968c3c9acf00a401382c69acb17742d4c29b0e3d16962d480750b49358e038806d0b59358636e86e50cd5357e3ab8751129135760b780e69a9b3534295852f11b53536474852d12ad35266a68d489ab705bc0764d598bae18826abc2c505960a6c0dd4041810a01026aac00700120aa26a9c0e105d535463aa87571279353e11b866c9a9b145c29788de9a97145c00c4d4992ea14644744d47855200dc01c82ee9a8b01640964d438052009c1654d29807600e43144cff8c0622460c488909643) (ReplayFast.packedGroup 6 0x25dc2c4864d14922002349cc97120a30c4349899e94cb0b543c380c514c91a4e1ab875d0f7e25dc2c48787065a0e2c1c683d907b624cc1368a45149203f431582ef038607ca157c42b000a0abc3ae8761133a234442a80f2855f0abc3494b15897225e2349c90711a221545878dfd1616263c33a8693034a2c54625899c9ba30a84151885c855f0abc6e84dd78b1236f2157ce05055e0c0c6eb4e0b8992381c0f085090b2e36ba703c1e1086636ba702c2af1862375a6fdc07d010207ea6ebc8c9109a2c42632c51f12ad100625e840109ad2e7e24685b0855f374463282f506022e7c7028589182237e46eb82af1bf62c2a702ce051ba22e7c18082f5055e382c6fd8e069c171de43bb83810abe279441588311bf2292430c8e098c9a2102700c51f179d0abe18082f5034a0abc7038dd70eee14345b84b9f86020bd45cf87830b1230446eb81a51bf530464528899182222d26ebcdd71c0229126fdc6751bfa2c542f685e7081216f4418869312a936c64b987bf11cd2e7e3bc877707020afc4f280070012002c40f87bf173e0062632cdd11bf638246d8858918ca0a1c58888390f7e2fdc40f4db19b6238165c687869b6338146d8877a9c0b382c3c3838b1ad2157c3ba8e050a1a12e46f58e0307b638360ba85b29c0b1e1c1c58d691c09382e6d887789c13066c0d28e070ef21ddc1c082bf13ca00ac65688409c0f37fc6328b109bff1a544204dfb8f0616246ff878514960e2c5c682871bf638161438c97056a0d5c058877b1c060f6412189e5107220ac221881e9c070cb418a88d69bff1e0c2c48dd1050e06943c28a4b07162e346eb831514921d2c6fd8dff0ef60d5c59e8e019bee2c3c41c8533103d37fe3ba86e907b137f62bc8b0c9bf71de43bb835707020afc15989e5016237e641c87bf103d37de47187bf12dd37d61ac81a1192d375e495882b161d087e2ee821f0cd93746411889d162136f625c84e89b6b0a1c1ad80b3056536ce0b283dc9b5f00440068038907b1734341883c8d1f173c347860298df173441ec6410bfd10ae0028969106a22c458840f3885615dc2bc80f285731a4c3bc4115893e2b92002c115000a247c48788ef123a0ae448d87db981218fc48642b9921e20f448789130572245448985871ba21f6c6eb8782907b142c291874b065a235215cc56109761352002c0050572241c4b58985107a31bc4d0483d92d6158425d883c9b5b0fa4284483d9bd61efc47642b9800a04546d782b91b5e0c0c618883c98df0c0c618483d9b5e20ee18187390c7e252a15cc115057225a44c1899f0b0e35a46f9893311d6110e18a8c6e8573045441e85870b1e16344af883b10f622dc4c08db312f636b44dc87cd088623846da8deb01620c042b685690f820d640d082b89b6b161c25e84bf1b69110e29984429b6b21ec41d87b7033a35da6d6c38f0f0a1a943568dad12fd2de60ce81a116f135de1438d769b67161c1438b390f7e23826bbc30117ed20f614381151ad21e0c3528d7712be26044948315107a1d2c4bf85331b5a238459c897a9b1302c45ec4d77822a1e1c1c7839107160cc46bb8967109a222c4638d891be623a406d831305d60bbc38e82a1054600e46d9850b1b6936ce2828503086210b42d5807303cd35de08a8787071e0e446d98df31aee142c2998dbc9be715846f4c4bb1bd536ce3c186a51ad222c441a892514920c543a5850b0a6623741808de912ca10ac2af8db31b5a25826d9c787071606946d94de98d4e37a26f8c4bd097e1eca3dfc5330f7d37be31e8a2a9aef1d2c522832d1aed37a632389629b5f241447b88fb1bd2240c2c38787071614845c28dae9bd323ec47b8561097637a43a5832d1bdb234c6f5c523168937a6285853309b202c44694de79b521ce26f2c8bf1106275a6f1c63f12a1378618187389bbf036c28141c78396071c4dd4ddb8a5618fc39b44af895e16c26ecc6010bfa091c0dc4dd5965612d26e7c31310d7036c17544438c9a1d1a1f3c1cd170d001608a8da3000a0f9c4b4891d12ee24144d1850d1ad224cc2068da7133d10363268a4887cf21ac4d383e71342241c6d3891e87cf21ac4d3844310d6269c6d181151baa373c1f389191ad21e0c48486a50d4e245c34a86f90b9a37621f3c1151b4621ac4d38dd51b9e103408a83e7187e24044cc830315050f9e08a8d690f061a941f38ddb0ac21a5437b8ddd895616c26edc5cd124a1a5437c8dd98c4617fc13f81e10371375e48c86a51b59375631587831baa1a9461f8dad0e6e26626eac62b0c82374e39b89929b5b173c345866b0eee2d063bc84791b9521ae6d1886b12f225ac4c2891f0a1a12e45a0897912d615842868749065a2d1c476486b9b4604546d6864d1b9e21ac4b94dad8c9a36b26e8cd69149224226d6cdc71b9e368c08a8dad107a25fa6d6cdcf1b4604546d68c3f1ad229244974dcf8b9e1a2c3bb87790bfa12046e5c14f0af936b66d181151b5a372a6e6c017030e28826e5cd69149224b26e4c4b909c9371e286851512952d0632189971682256a6e2c64d0bfd36ee17a89f29b6f129421a4dad8982139420d8ae71b57173432186209a6f18fc5714cbd8c562b8a64fc5cd0bf9272e24b84b4800b1694198800493570e441c789d691731c6c175486b9ad21e0c49386a7062a17ac4b8483d9ad21e0c49486a7062a)) (q (ReplayFast.packedGroup 6 0x1c7441a8009000e002c41c85890e56143425c82830e36206c029805100aa20c471f89a51c82155c3f485611c8639146a083f71b022164422843500f21b2c3e44e458016002400388410c862f844044d8180ee0a0c0058009000e35041fb8859108a1b246c04e43800e002c00487e9089a1502720c71d0b4a16b424f855a9c7f009c012817f01ae041a71ec79f1c7a30ec18a83a5148a1e5c25385371c7e035c07e807904ba0f7a71fc027004a0bbc083826702fe01e271ec79f1c771dec71cc009000e0dfc1b782a893eb1ccc4fa4e3780b2015c3514e358e5e13aa719c72f1c65109e211851c884b109421389ba870b0e141c3805c94fb1de43bb85ff029e29f2719c4231c6318dc3064e2f8246156a66cc4b90a2633625e5cbcb0ef138b60a183529c570d3c11d83549c53305c1a982611a31389e0da85fe9c4b0ebc1a64b058baa2c12711c3630cfe1daa710c30f05d1387e1ae82b295b70c7c56d4e1d8f4e1efa70dc16701c938662eb85d910b1385e0ed8319042110363d8840c9c2b17dc2fc84869b031c6c6c04e13801e004401b4e118d6a188a225c08300fa112c4554e0f8b2225ba702c4bb0a85376e05880f49aef18fc69e4c1b805a00c460d887e94ef1a7c53b4d0b9bf6069445d4cd98162136a607c0010f62303a64bc57106c21db23e3c2a10f8d03c66de80f11775303e046891b11de376c4864b5f839a2a6259ec3011679023604687b100012c8606d8533181d2bc62dc8716866735c42ad417b82f61552046c333011a10ac4b342178d0617f2046c333011a0c0c21588f6811b023461882169077180c412c8910ce11f9e32085cd0d2a17fa3f1c9990b7a262a3edc5dd0e3d05ee0b5855a80cb05ec03287e68f93078c31447c783ba0ba232dc0db15e2377a1c7c68b0ef90d6e143835b16bd0cce00083330f5e2412199c00106661ebc4b4433386660e3a2d7c08300fe16da1c7cda70f5e267a199c52118c900161c8838f1371000600080050662357c48f8333121d068e33f81a2866716bc48984bb0b0e15ac3c3876d0666150a2d7c8ef0f9216bc17d89090fb6246c32d87c70f0d16be3ed87e312120e3448d856b0f0a1e1c3b6876906be0d842d747e391aa246c32d8a8d0f0e24442c18dfc8fb71f6c47747c99862246c32d87c90f0d1f66450800d0022003c40747c99862246c2b5876d06c20d7c3b4865b0f0a16be2c48911099216342c78675113e218c41286a50b5e26e44ea867d0cf2245448c864d0b9e2c8438f47c78b1224442c6858f0ad61da433a876d06c20d7c44f8863104a1f1c4ea89b90f0a16be35286b10d5a245c48c85d50c8e16ba32dc38d12120c541c78391071615ac44f8863104a1db43b4835706be0d841ed81750cb6148c3e389d5137216342d947c78cfa103448a465b8ad623543df89110b1214342d945af8cd61bdc57585ae8b97145c4bc44af8ad6342a000c001095e0012261c52b129d12be215895f0927158c61240019aee00044b5424f8b7618c42f440019aee0014000824f11ed0cde00787fc849f0cc46af824e84db003c430424f842e093c18088dd0f7e3362127c873115e20cc68a87870b1a163c612856f1bea275412789b8842f20ec4b340019aee000447b40cf8ade12ba049c4ed09ca024c067408d9b2a1cea000cd77066200146af808d00020c0446e87bf042e257205ac9d5016a26e210bc589071a2494457883310e60e3c1c8835d184a34543b5856f0cea085c4ea89b9115e20cc3c187c30985085e33f840d12c1023e3538992811b00141988d5f1aee0004181896680030e34000808d0a16023c52288a2811f0004046808f0a5a252a046c8af071a0e2c29f808f011a00bc016803110ce03dc18a817507be1d24136862b03f102361ae8287015a37d464b8a53071e0e44612856f011a0cdc52980ad0ade1f043e6858d0f8e06743f18216811f14fc04740b58b1a0abc246856f092616d2047c35d192e067414382b31bea294c1c78391184a34543b5856f011a1f043de87c70fb202d40478717066e196c10b45af88b612d2261c9650d4a122456089630baa191c37b866b066b11cc25a400381b60432000c38f07220a1c1ae8c251a2a15bc19a8a53192e37d41598b1f033a1f243de87d9098616bc4b3852f016a000c0478717000234f431a85cb0fc71f0c3c144c38e76259a19ac8c70e76046629588aa8123130c04884e8811b0a1c6fa82b30f7a02343f18118849f1e14143835d049e0cd26fec4c90a66377a6bbc42b00092e7e2c98ac0954f19fc33e89cc885715ac61242af8b1a2e7a156c7cd055e26e2002c005055a10ac48e48018d4a292a223c77b0ef21a844f2442b9142209c58844018812111a157c7c108021eda156c42b055e24144d182ad11d61fec4cf80b106020a1c15980b10a461d741ab8d77154e20040d2898d0c9a066c3ae87850d4a312c4ca86a715c2266a625c5cd1b5610c45104b81880a137a553c38b071a24cc18a83db02ea2c244ac47fb8a462a9a349c18f04550ab6482869305e60bd4181899f055a24cc077875d1196223c14387bf0e9629244bb850b0b1212e44ac864d131a069415b80ab09ca13a420f8a8d07221fea156c9050d260c0c4cf82f512660bcc15687bf0e9629244bb850b097225643268b811319200654689768d272414618899f0eba1a4c0d2898d0f7e) (q (ReplayFast.packedGroup 6 0x9c0148c829cb7014c17982f91cad396602982f305ea395e6b388269cab0c841634e51873e1e62721c7e9098220e2401c75d0722200a652c33f045509d60ec827504d5149e36980788673075c1d082ee80a7014c0058009000e0ce44308e430a4e1cdc1798ca49a8714844344bfd844e19b2503c00b0012001c16cc56b10d1014e029800b0012001c19c88610e421ea442a405380160024003833910c2014c5fe8a070e421c9c42a886505b21e5a503c05305e6002c00480070672218438d87390c56281c420863910212ff602982f300160024003833910c22ff442a87211a86149a5fec05305e6002c00480070672218438d802b00521af440487231ca2180c5fe88409ca3002c00380090d7a202419c88610e461c6c36b8a07108218b439e8e438016002400383391a8621826aac63b0e79350e29088348a4f002c004800706721cec43040538012002c00388690a4e394442a80531a861e5c3cc86c50d861b6c67980789a870e7c1d28d5480a7394442a8e431a86014a721c00b0012001c19c88610e4e1c8c43288451c730e945384d4380a201544ef87771c72390c1d28c3b0f2e1b142be859f00f1014e72888551a860024003800b0a4e203c19c886100a6014472a830305f2208c4328281053e0e941c483d89cab32940058009000e0ce439e88609ca3002c00480070672218439085271ca2203a729c02500522992652c00b0012001c19c88610e360094014862b140e210431d8ca49ca3002c004800706722184618800b0012001c19c8861004e0094014830305f20c144118865103e0a0410a820b0c560b9439b850b0219391e0b8816b06a1390e02880551c8e28026a1c00b0012001c19c852110c1149e0058009000e149c4344ca59046299614082148a4f002c00480070a4e215414c882d0eba350c1bf885106ae1db40058009000e350c1bf856b10a1149e2938a650b42168c663807894cb149c005871d0f321e5435e86c50d8601e40b68849886e1422293c5270f321e5436286c3075201e2293c8390a4e0a5c4158d43004e00940038d5b1092299440f8107077e1e5c615c6c51c8529960058009000e0ce443087270506032417f82d49093160c41c800b0012001c19c8861004e00942cf81651a961fa40838c2a8a4f0a5c4158299105a002c004800707160e3442a87970f321af436286c30d6e202403c88490b46167c2e188390fd2130465243398672149c4138299052e20b441587b114ca0e2c1c688550f2e1e6436286c30b4601e2532ca650a4e209c14b882b053220b419c800b0012001c3a4874b16da191c29987fd10122034727c2fb1635392e3108e098c4a1b040f24a658a4e0c84413481b8e5a29922f6c81b1081149e0058009000e17b442887ab000e00240058339106a1c6c2938a070e8e1d24420853305e620340588e090656208a704c28317b1149e2938e089c770d5c1594767839a1cc43054527906218ac0038009001617b44288339106a13842048df901621d9c18088230c9620242dd85269797002c00480070c8e194c4048b8b0ff91d9e4188339106a102431580070012002c2f688510ece192c40485bb1796203405885278a4e179433a87770abe137a5e5c533139b0cbc3a54767906220d431580070012002c2f688510ffa0694204828317ce19d45e545ed8016002400388110f620ce441a8e51108210247278e3b0c5613840058009000e1d2c4e68df9065602c429387fd17e206943b385ec939b39444208e4b1c760a0c4e64e518c9a38ea727ce3b067220d40058009000e142c2998831101a02c42b58bf11c1139363cb85a30b420e9c03c4e4b9c960bcc3d8874a8007009c01280029c9738ec19c800b0012001c299880d0602194c4114e3b90620ce441a8e3b0162207c724c533065a1d3271dc71b140e210441a84090ad6147c26f481b97b21ff219cc00b0012001c71d88511c9629547258839000e00240058e3b10a20ce42af850b106a206c3d587491c92210430c88309c9720e419c88350a1a12e440d855f00160024003832d101a392c6f5880e9c970a5c4f8882a9c9320d425c85e11c8a20c2615cc2b1019391e2ce857c85c30b843144e438d8601e240dc00b0012001c2c185890b0a215440d87e89c8312842ae481b8f4a206a71ec39f0f4e1e6271dc33900a201543b28580937f18bc2dd8423137d206e38e800b00aa284c54a87990d8a1b0c233807902d2157219cc00b0012001c41a881b10a215ac19c8297053e203c612882c9b0315ac3b64ba3862a28f24e6c00b0012001c3298beb0ff92696205840313990ce63d88835000e0024005881b10a226941ab8339104e15ac14c882d16631d5c3b64339906a001c004800b103621444d28357105620e415582a906820ce459888550f322e8c2c1832d1a822032598c56b16612e8e415871d106a20e401380250016015400387990f2e160c6ad84a71a82207c083817f00f2169c3678ba2934b20ac41c8027004a002c00480071b02203c15489a510aa0e7c3cc87970b06356c2538d41103e0cb408383d902fe097403c4d818642350a4d2c8390b1220ac004800705560aa46a0881f065a26940768161073a0f6a6a0c50d097227c24d2c5890ad614340138025065a3834083481b90361eb471d481b8f5a291429b87ad0eee19d452483151c7a215414f882d0eba) (ReplayFast.packedGroup 6 0x1c005881f101e1fa4420840917951c4e0d28bd90e2628aa028c051147a2132411c59109d1204e315873e883f15ac65b4205875e1e5a029c75b1501014600187e9108220c4012c6390e7d000e0058009000e21a4179800b0012001c012884d103e203c001880d0602204a001c05110aa009442682f30036002c004800700a60e2c1cc882d0eba2a3400c85330005014e179801b00a60bac06280db105620e2028c2f3004a213400d8053074a1e9c17580c500a238fc06d8839195a36f43978845083e1e5a028c01b05e6014c1d282e905d61e9c00480070016207c4078051101a0c044118d43040a0f7c0b081829a9715ac5e34d4385e6348e3d28748995b160c3cc482b8e56375a40fc0531acd00a63258e16804b0bcc3f48841003600940148b91108a207c41181db0c92084240fc81f0fd2210400d863b0e6e1c84415481f80361fa44208b91108a0bcc029800b0012001c66982eb0ffa18ec1838737103e1c9406d8018990712e42754c2b8aaa2fc6253866a97031b342ce879c82b3055c0ac87868ed70d743b54b718f3a1b743cc4af586262bc606d8a84950714445414aa78e52303a516c26503cd1fa63f4884d081a006a503c26703cd1fa6418800b0012001c50387fd0fd228b46364a6b8eae1daa41ac7a9106928b602982f30606395a503c01b0622193c7294835874a1e5a415c3a510a9209e2b38c288f7712ec2b384d88bdb19243114593844e0d52293c75f0e2d107e368852686b3089c33942b3844e0ec41aa41858b26107c27240798c961d3202ac4030f75009e13183548037061400380090016006c428836f004e21343d6877b1a0e00a4680880f00f2215441583590566203417b828500a60144005800900aa001c41a857d0162206400c84c90e961d1c38f832b0bde17b21acc36f0f5a1dec2af8d070012001c00580291a02203c142805300a201542858359003237e417b88350afa20c405884c90e3e209c3a4832b0ffa36246ff48278bde2fc442043598a160dbc3d68827103e0cb441a83591061209e0058009000e2064434401b8012001c005801b10d100ae28f88108037009c426801b108201e442a87510ad600ac01487690cea32b240cc5891a81006e0048007001600a40c28027109a3404407882b140e207c19688310036204e41388228037102414288191026006c17a81a50c7a28ac5ec8be70b8216fc05980ab154d281e4158009000e002c0148185004e2134680880f09a6208c19588278ca6394a269c0b11459009e0c28053004e00a4269882706d20b223f7c6ab0f991fa601580290c5618d473446198e5a0e5416a815d0f0d134e03c88551056002c00480071a860be4396873a87a31ebc57a4185905601e441683d1030a134c40f800b0012001c430861910a1107620e89ba8c330024003800b1906203c17c8855071a0a343968027004a023419482d5018a29ac08644d380160024003886110a22154396800b0012001c6418d2d101d0616415807910aa001c004800b07a22144641880f0f5a20b43ae828d0e5a20d40c282f705ea37e441184b914ea202438b8d310b7621020c2c0070012002c1e888510f5a20ac03c8855106a320c407882d0eba0e340c280b1151a37e21acc77b0abe1d2425c85890c323912159c027004a001c19687bf022204340bf80ec830b1eb442a81851bf20024003800b1906203c1468e3b0f5a1fbc5b8877a830b1eb43f78009000e002c641880f071a0a3439682b306ae1dec2af8deb051a0acc1ac82b51b6a20c414688191026006c16981851be22e043e043d1905a002c004800707a2203c5038c2487a301e442a882b0e5a014c013800b0012001c0148e55058e2184179831f1a46203203cc82b00a6009c0058009000e00a41e88d4b09a621446ad838b0f220e7c1d383a900f21fa441383bb858e0eec16447e9800e002c004859d0fd2168441c84c10e66128c4168757051a30ac726885915e2360a726c28d0e2e0b4c2dc85c3038618a44224e4385f230c26adc7a907a21e5a269c3d10f461e5c6a5800707a239346ad882b09a6396c42680090016320c40782f7103e398c3d18e59104629d4179802500520e9c0f683c70415134e41583d11a9639340038d5b0f46002c0048e6710c2390c3cb83a7075201e42ce84d29ccf0024003800b1906203c1428e4d10721e8c02880550f2e0e2c1d383a900f216744fa881f1cc615f41df877a9c9b1e8c7264e439056352c1e88009000e002c641880f0e4e0a143d180530e3e1e5c2dc839f074e0ea441680790b42167441c87e90ec627aa6a5c3d1111930ae17982f905ea21346718822911b1ea43ca47ef8a1a148c6fc47bd819a13a21e8c82b1856390c733800b0012001c446886107a2352c3938e5b0e750f4641383a90b460f443cc43678f7a1fbc1b343d180a6009c01482c707a20b22733c00b0012001c61583a91cce00642d18e609ccf002c0048007105630ac721888d10c201cc01280291cce18ac35e880903da18d44118281041d39a658988449ccf00240058007111a21842708d4b1ccb0be457d488d8752002c00480070f4e1e642c185a302de059441c8e63111a2032731c027004a0cb40834e1f8162387a72ac053004e00a472a4e439856390c1d48e618f521e62721c00b0012001c2cf85a31c85397e25b871e9cbb0dbc1a64c8380a6))))) (q (q (q (ReplayFast.packedGroup 6 0xe1446485cd11821c8c30d883198721cda30dc5cd0b9e14ec46683851192022c044806900d62d2434a8e908a7714ec5fc86070b9a2f6a2f3c12b06a514ee61c88b10a76029c2f3871900d2019c035804f0c36173c2e884670aaa1eec08b461b8ad614ec0538385119222f45d584d90e0e1cda29dc38511921c6c458856b0c36226429d82f3060a2284162836906ae2cc4454453b91620e14464853b150622d2351c409115914ee1c288c90bce14ec38c88b10a42140c39d8a910e46229446080e11421186e043853b11620e144648521010a044408482f30c36284441888c08c3714ec1c288c901aa034c5a688b48a77179c38c806900ce01ac027850b0c36173c2e884670aaa045c29d88b1113217442e987df070a23242e688c10e461a8c39d8089010e021403482f3020e034c45281ed05fa0be444e885511411a8e05387ba8a771a8c1c280ef0a751a8e03585e70c3617441c288c90b9a230439185d30fbe142c35188990e7617442e987df0b9a0e14464871900d60bfc45280e11091186e2858385119222f430d85d519111a8e38c80d51091040e08180c28c371d9430d88bd0b7223145bb8bc88c3722f41c288c901160224042804d0c5618b431d88c1113a176435186fb0c36084c107831d037d179e1c288c9115a179c3198639185d179e45685e71806234261cc8ad070a14ac4644c03870a23243908c6a8bcf1d942f386a317f323045e2cbc511591a8e026804f0baa17343514bc5870a23245e0c6330a5631ca2f3c5e7115a2f045e288c10baa173464888c4978b0e14464852b0c5631ca5e0c8ad0bce18ac1c288c917822afc45a4bc180d2019c03585990ac6045a3dac51b17c1179e04580890df61e343804385870a22f42e685cf0c9a179c33a88c518ae23343a98743977e22c2333c6a718f919763f285368bcf022c044806900d61bec38087a50da90e1645888ad070a2f142dc85e716ee28aa2f3c65d178a1d0420483850b72022c04485e717f21bf22f3c65d178a1d042f388c1057e1a9435b86d70cce23443bb8729119a1d443da87828cbb179c460808b01121d0c32e86fb16cb19d41fb465d8116022432e87b10e011d0e2f388c1118a2f041fb45e7870a2f142dc85d50c8e23145bb8bc10bcd0e1661c862b0bc22f1404480850baa17645b2861b176222741c2874304252d960458089009a013c6018b649d2b0fdc4564e938eee2332748c6d50df52f163d88bc48f6b1c643da4e8f8cea3a362b58c789d1704ac2ad4bc58e8e193445e87470c561d2c2dc808b01122a8c32988c1113a22b4458840907ee19d437e86a50bd20694450830f178a229260ec08b011219d433b8c1c9d130fbc2094b4b8112021c5a54b999d12230404e88b518ae2e6445e4e898d7a300a1c2c04d16da06fc1c24e878c661cf2741c3df073e0e22609c285050e304c4524b4d8a2e13845a68e829d0b027c0764e83810e02140338111021e0254076468d8d1a103c33584a507f53a061cc8e7f027e271273fc309058939f614086f89cf7194c18c87489cf30bb451682ea9cef1ca46404e75802a02fa739c2290ce139ae16382c3029639aa738c299058639be1b8837300b939b614d85d3058e0b0c2ff86010296120c735c24900b92b863158ae09cd30a9415388649ccf174c3014e6389a2133c4324e5b890a053c02e4e5986ee1de272bc6491cab07643114b7f8cfa2dfa729c7b11ca60f6c0be805c9ca71ec4726c27f07b1033e06785b10b6612b409c89d69c8b168c71fc3a90f3138ee3d18cc58da6331270bc7a714e9384e452800f001a00444324e0b8f5e0a043804d5d813e3572703c899001e0044006880c97af0a143998bd69bff24345f08910963725c458d893a870b0224042820f0e8a082a001c003070937e60018e1294ef000c53b42b980060ae253ec00314f9111e001844681e7000c0794b0b80062c2a6ebc0031c0d36be0018dae9b6b000c7054d878006361a6cdc0031b3501be001806e9ac7000c6b14d8580063612036c00300d900de00180369a8f000c6a34071800601c201cc003007135e60018d788077000c01d4d29800634a26cec0031b39272600189c89113000c4444ac980062b2266ac00319a934760018d1c995f000c6574abd80062af2587c003161d295e0018a569623000c58849e580062792511c00314450176001805c93c3000c4f042bd8e3a156c15e855c9acf053c0a18350974f13045d34d338eb634ca6adc47508c9329611d8ca49aab05040964d43847208aa656c72705fa1cea63fc37f02921dea540ca810612219419088610e4e0c7c406831d0ffa0bcc3d7837f0a5e1de434a8d5510092f660a481829797050c0974a818fbe1ebc1bf8a81050209fc3bc8003157a1a546ab814d0ef52a0600187af06fe27241f04855863a31fa426c5d50d8e18a2192c2c505920c940dd48418b1216c241cc3110732286a15ac19f05120ad2015c3a500170c44177400981621c4a003c6530e9d000e001800b0012001c01588388fd317543658bfc80a3059c073401b8c922aca001c7e910820144001801b001600240038315062221843fe88458c761cfa389c63d0e2520e60058009000e21a2418c7230e75207e07182f080a3000c0058009000e0144315881f0e7e2182416c3db0de60f5a411c4c11045207e02888310016002400388690012) (ReplayFast.packedGroup 6 0x22c42b5806900ce01ac02682a7053a22a461087d8809b22c42b5804d009f0a6445487570ed10136027889d116201a4033806b0fb2013444c83010162148c141856b10ae01ec40b8deb09be2d0c0568b79080a22b2026c765009603040448087010a01341968107057a0b8c14f838907ad0af602580c1010e021403388c4809f22c42b5804f00961d942c08099117a194445087df057a1da25a1c28301622fdc15b82f706ba229414f88a8918b30045fc8106857b01ac03480670e3a026445e80010ea21d4c3aa875711a2231408b88a908c60a7c15e8555114a0d2c2c185990ce622d43c68d4119c20cbc44c48a1813222f4044808503560644107479f8b1a2b0229cc2fd0e710afe0c881e4813322845b988d10f4a026446688a10f3e0afc29c88990fe30cb4600479f914214e444c850b0a6622c42b58baf116902665b988d1114214e444c8bd101321fc45cc88b0813322845b988d1013a22d45c688c117a21e7c000871f0a722264043808500ce02645a1889d0c622d543fb8e85021102663cf800101321c7a5a1c8a10a7222643f2c32f19c50afe3cf88a1057e14e444c83270fca22c431588ad16860b1c0cd8be89687228429c889917261fc215fc8a1057e19d45b08b431d252d864508b730f4a23423cfc79f16e62344450853911322d843d387f096c32d845c9c0a70a72226445088b10a162e4a5b0c539113222843cf8327053a2d84043808500ce041c0888bf98a6603b23cfcb7311a2228415f8539113201a4033806b0fb22fe43cf87770cea0cb445887490c5622b42048be719c622725fcc8a116e623443d288a10a7222645b988d1065a2ec25b0c8a116e62d2661388d09633145c61b4afb831206ea54ec0a7059522865b988d10f522282535c2290cd922864648b7311a222843158b4916312286464853911322dcc4688089010e2bec4668b43153a228418f8a6a949f13245274a9d96e62344035806900ce1f645b0853911322ec41898a9c97630224043804d00963a0c1f04b5d83a60ba254eca9d11492d2e00980c095f723245a588c116e62344456852b0d7a1e5c2f08c05176201a4033806b0fb20e945b08afb11492d2e5ff8c7296872dcc60e88d091430da45a548758d6e1ea4351c39f0f2d14e6458852316e6234445087a1168623042dd86a3119214e43168b5c8d472dcc4688bd110ea2e6433a86a3191d22864588b43118216ec5b988d1119a22843d28c1d16321a8e31586a30bc92c665b988d10bc2022c04486ff0d6e2c62450c8b10a462d0c45088c094d70f84454835714d52ec63d18ac496872d0c4564ba9850a0b5a5a1cb7311a21ea45b988d1171a232435e852d0116022437f8649113a0c1c044808b16e6234435e86fd0cea2e344648ba917622d0c4584bb196e623445c688c90e0a1cf25d4cb7311a218e44648b8d8f4a2fe25c2c3a5164d2dce035806900ce2dcc3ec8b8d11921c846968899170a30244584b8596e62e3446485e1009a18ac31d889d06522ec45d44b7391622e3446485210e42313c466856b009e012c2c08089010e2dcc1b48b85171a2324390875100d2019c035838b13c62a343c386a5116a160c2c381170992155c1a4800118f2321433a866d11892dce62788cd171a2324290872118c222945b9873698c31d442b587810112021c0348067059a0ee463082f316a20f5a630cb8d119214842474b85970a0f5a627c5e1180a20c25c6cb8d1161304e3a88cf6982329143df80e4971b2e344608c11119a31847464c11971a23043d68a75113a01ac0348067189e1f643c08089010e36241ef83e118260d5c1b788a90772303c166872b17d60c046084d89834a0bcc18a832d114a22645d5c28517ed2e36034806700d63a544668c4f0fb22e34179831506560cb46c44b8d9d2a23343d68b8d17561ca4044808707c20dbc454875d0f093a565d5872900d2019c03587b11d2a0bcc190831506560cb43ec8d89914a227444c82851b113a563a88089010e27441ef4bab8116022435287b10dfa19d474a4b958e5616246e44b738c5617840268ea7175623245b988c10c62227418c8b9517633a7c0df4b73975623245b98bb111393a9e3158089010a3a9c464863b0c5a2274460830b16593a9e456862f0c7a23045b9889c8c1716ec3054e21852e3882752c4c905bd31863238c60905714344154ea3830e06ea750c71f09a2133c3ef4e9f8112021410a818704253a7610a8213030e06fa74dc3f1086d3a66266871e9d2f1eac0aa4e918b222f82648c72118ad32263c3815b09d1315e044808500d2019c03587370e7618ac31986390c7e0bcc46088bd113a2cbc10a88a5036a0be43ec4c398aea1db2617c573080a135a601c7510f0d3006043808500960444087809501811f1617587c505dd2fe604580890d7a30025edc6430e912f163528a16971f031453d4b77831e0d525a6c4cf0e3d2cc61888cd293ef13444fb4a3789a2133c05f87df135b06bc164461b88c6155229dc64513590e161f6871e800322c430d88bd070a23245d585210e7e0e14464853b119a28dc45282f3178a23042ec861b180a0224043804d14761ebc41883df11a206fc1cc8721171e00044544a918c721cda508c2c7012a32ba450cb91119121561fa843690631ebc562420785e2081c175461b870a23242e688c10e46186c31588308c37)) (q (ReplayFast.packedGroup 6 0x3b2e391872712593b263b0875f127902261798ec901121c6c15182a1102e18a421780189d930ed470f4a678ec6299a112c225001d3b1e36987969d8b0db41b5805c9b6f188c6db86249d871c64368879d094618a2760c39905d13afe17987389d7b3af42ed85dd0ff93af6335867104c61ae419b4ebb9d7623f431a89869d7718b431d88fe9d73263431d89049ca715844c040018002394a72dc0011cb539ae0008e6a9ce300047384e6d800239b2001c001000537e60008df894ef000453b42b980020ae253ec00114f9111e000844681e700040794b0b80022c2a6ebc0011bad36d60008db49b0f00046c34d9b8002366a6c2c0011b09003e000800e801b00040064011800200426cfc0011b3d22260008888959300045644cd58002335268ec0011a3932660008c98910300044404abd80022af2587c001161d2c960008b2494af000452b4b1180022c424f2c00113c9288e0008a22807f000401f4a158002285202ec00100b9278600089e0846b08d41b34bcb86a60d340b48bca958f1c8c5634eb780021d0c0068011001e00ec3134eb58d0a19ba5e4c5bd17913ace12281be841700041054eb1862e21aa757c00100061de412382c884db0004008826c995700042ce859f19553ab633b83f69d5700040da8e270c02120c73540eb89fe03aa737c0011cdd3aa605e831f1aad3a9e2eb85d90ff90cde0008011066d2e6600082ed0c4a2e643114ea1894213242ae8a4f0aaa312e0a18c4a9a3f05c468f44ad884212b42244e9f8a2a2f8274dce9b13461d544c24e9b8ea21d6c4c14e958ce219ac131822a81d303a40b94e938002003c00680110fe53a163358e850cdd082e01f820a9d0b1774741c261045539de00087590eba1d441cc8da5128e03cc4a14e7380021eb40794e31839a38c2003c32b0f62001a72fc49d07e2119222fc01708be08b272bc0e105e136360d58d8c9c870a9c152880e9c4b00540734e1f8da61e72625c1671895386e3208622888b149431c84449c33048c1a94de58d4e24626eec2ff1211278e4f1891c9b5f0ea41d387d89b3b037c0364d8b8cea31e26c4cddd0dfd360e24a83349ad3303c4854d5383ae2c9a078c0f10b65350e28f84d69a5b102431e85e499c7078c3114ce1871a1e2a5cac50d172932962518770992f15ac6424ab988461a9c55c4c9390f22432648c56718f1321e18a82e898e71d443c14c6192160a34484446788ee119a62bc93f034a23ca62ac55d0aaa050c0964c4f80ae1602625c09b0259309e000800d1bf1307620b855d0aaa050c602c4810b0130060eb82e897ff12e45eb4bf986320d540c781e697d31d8c5eb4bd1876a2eba5d8c5a10d9a1e525d7c6cf0f2d2e86000800f002200344284b9982da28525c9c5611bd52e36133874380021d0a5bcc0010b46367c007800d1c2600e401b82f08a2707bc289408d855602325b9c7290d1911462ed845096c3190c6254b358cae2cd2552c2f71549234639488d096ab0a8c6a9457f800204fc02e457b8af601642bf40b58ea202d2289c781181d1096019842481e3144c078408d8f020232346c759187d071e01881c688a311443464a918a4a2a425a9c2871c3d2d26181881c80cb01fc0324b47908637925a1c7210f052a963998c9294771c9c72141858e56061251cc757192d28de2538d8291a3170c5d048cd8e3236720d1c631034523263538e76918b1b0472b48c18a222eea029c72b00a5208e3958822917b17646c548b58eba35a2458c5dd1ce50ce61888338915b0a7c712469384be1a4a454c49d1d3522960ca8ca4914306246a1489d8136386a44cc5d51c31215e000800f001a004440440518136014240bc001001a00440078d288fe3240c0ed89928fbf0c6c18b88f90e4a240a3b8c00115491d0e0078dae8e0706e4301440586de1dea04cc5210e7d022e1848089874a0ba2000c0011159021e00981af195d0136152871e8003000402687b10002026445e808b01123152042c1cd0b8638ca000c087119a000446480850a561ea464388c10e46315a043c085010e232215ec37f02131ebc3bc40ad8b0e158c2d840878a5628e451d873e810b23242958c9111a101ae14f83af05d101a614b80db061a0bb2033c0db06261f12026c099117a19d434a804c809f0a5c6578a11002639e2026c0011199012e3268a3e8003021c027804d116215ac0258099117a0004034806700d61da467d87710e06045c1ab8085186223241938a370e3d021604c88bd00020212043c04f009a22c42b58099117a0004034806700d60bcc67d8771022e0d5c042c2c3035e3a82027c04f010a0bcc458856b0eca31e446887a717610216035806900ce1f6446488b10ad630943b888a906ae2d4a027c04f0e061d0a027c8b1009e148c28680ad1169013e02788c900d601a403387d9009a22c42b58001080a22d45a38bbb196e226405383fd02121c7c45a88b1010e0214268832d057a041c062882b1691042645a8099117a0004043808500d2019c0358117186e03140838109065e1d146ec876b989a1c7a202c06b00d2019c3ec804d116215ac00080ad1cbe37aa056c04f1192226429987f0809f22c42b5876911621c0c618404d916201a4033806b009a2324290804f0fb202b4454829f16ae2292056c06b00d2019c027807b0fb1013e458856b009d01ee3ab876a809b) (q (ReplayFast.packedGroup 6 0xb9639187210e4a25e44cb82e50e3a3a640f084fd05e23c5c3908723132e1c944bc82e51d32078438e84fd05da0bcc17887190c4a18a43158f130a0d13f63908723132e1c944bc80e305ca3a640f084fd1e6931b631f8c6c9e273c7c7924bb3971a189229dc5cd0a752cc6322862485cb1c8439189970e4a25e439a8b311766078c1728f131e562bac3a18ca101c614f42824f2b8e421c8c4cb8bb303b6241c598872512f218ac4ad8f2b0a1614c428280db11d93cae04487211e5e247a789c0890e42247c39189971766076c483830303c22cc439289790bae173442e8d9101c22b72172c7210e46265c5d981db16620224392897905ca14142858721120e3c543908f31123d2ece59880890e42247c39189970e4a25e45d9871b05421894314862b0c921afc36089071e460c0c0718add95ba14125d9cb310e421c8c4cb872512f2374479a8f131e460e843608f2b17660bc2789c7210e46265c598872512f23c4c18988ed05e61afc79986269e6b176431486bf0d82003a6e8c0e307460bc2598c7210112247c39189970e4a25e42188dd112b63c5c5988907060618fc79b8f1306263cd278bc43307460e8478b4f378e421c8c4cb872512f2256c31f8089123e0c0c2188dd103c6375c6508f3598ba23b2799c95b0c563172798c9071e5f0c0c39f4f2d886218a2795c2a303c60e8472b4f2986223b52793c399069d3c4e17682e901c60e847898433184d3c860ed83110c923be2787c0e11a913be65cc8b309563191430ec1ab14410b7612d86fc81131c8c390872501122ac44768979132e187416e84ff1e023be448342dd95621c84391899705ba3c2448380891e1d3c760a28182971318fc5c44f0f91da3be61838f0e85bb1c840448ab111da1c944bc861d02e23c7429782e70e46265c0f18db5130a076c16e8f211e4a0a5c3838ef90c42173454d80a7175a25aa77cc72111da14bc77c89069e3b1c84558861d1e423c9439189970e4a25e404488ed052e18a431385d70c56217407082ed05e63c72792c171094e09a4791c00d00222172790c61d0e421c8c55889970e4a25e40f085d91e423c0478484ff1e3e18a2790c7210e462ac44cb85d903c218743928979052e241c78a895b1e4210cc27f82f102e2003c1308199033606bc4c78705145625aa790c5d903c218a478f8ccb02de3c4278fc4a702e209a40074f158c7e256a30ec7211562187439289790e46265c78a84331e31141e56e85069e3b31744ad4f158e4a1c8455889790c3a1c8c4cb829706120e8c78a4b898a622e2278dc0e1099a142278cc3a30ee20a5c18483a1184e0bb278bc00f1e0d3c56789850905da133426581e110b93c4e07082e71e222ece6a486288c3b1c843918ab1132e1c944bc808911da0a5c30e8f1301c2352438f80e11e12241c18384cb12d62174294881317653c4e66585091d331334265885c8c3b0a5c2188f1305e2332c30e8e9910b93c4e14b80e109fa352438f4f0f9e1e256a788c6bf0d82309a77cc62b17112ac677c8ab101c62aea787c63f18b93c3635e89fa8f371af43d4879a9e17118c74a4f09852e0c2c6694f07886210cc006803a9e0b07842ec800f0da234d2781c011001a003c00c4f01852e0c2c76a4eff9d6e205c30987190a113be677c8aba9dfb078c6eb85089df71b0c5c64ef9874a2ac40708089052e0c2417487a91dde1e6c2d08c2704b20f641ef8ef786fa060a77ac14d017d3bbe36286c31bf13bae14b830b18013856257876c9a9317642eb803696b332bc05f805703752ac604487250e4625c446f82970e6a2d641d28b3111f20c1c5584b59929a18ac14b86390c7e25bc47c85cd06163aaa558cd490e7d0dc624b843481130a5c392830d06e22ac45ac8eeb01ae036c7768eef1bf2385403881e10bb2188c314862b094625340448ef112b93bce0d782c69de3149439f4e159dd6035c5588297061a0dc45ac8eef1bf23bb406d85d7085e385431480a705ce1e74392895d0e6a1c1c2ce89a7175a25b2777c1e3076a0ba270acb590bae0dc477580d71dda18a40ed8e149ddb1b443698c269c2b2d642eb8eeb06e218a4173879d061a0dc45ac8eeb01ae35642eb862903c62ac46fc859d093e126414b8afd002e15ec16382c5153638547694eeb95760dc2774cd9f099614225acc7230e4a25c41b8830d052e0e944354ab186e2034c55d437186e20c3414b87230e421c944bc899710d601a406d81e303b607845588039099a02e4052804102d2041c6da818102612ac63908723132e078c392897901b61c1c2eb843109961414284896b0a1605c43b88db51af62d644c243718e461c843928371156225e25acc3fd16b12ac61868297073221aa1b8c30d052e0ebc03582eb10d6035c069897103c6334c0f08743006e10bc36885d71dce1e5c6ac859d093e2ac41b88373025e0d546b0822c95630c344568ab1025e015c05e822d059619ac2fb81ba9dcf0ebc3ce4ee5853a0a6c42e4ee389721cac38b4243890a1eb412183dd07b20524196805d047a057c1a84243890a090c02e81431ace0d3c12b82a50d0a08b2770c66f0cd6065c1154edf8c7e1cf23f7c6ad0fdd3b761898a849db719247054ed987521e5a76bc0bd05893b560ed82ec8de71bcc372824a9da70df41bd805c9da3155c2aa812308b60172767c8950d253b3626784d11011) (ReplayFast.packedGroup 6 0xa941328f85844606627c1c3b10766003a7c0c987119226227bbcf3f1eed3dbe0f58f6e9eff357c3ae89469efb09a4130866c9ef71e1c7bcc9071342247c1818907132e2b1c4d04f779ea2268a7bac7290e5a24b27b9c52112d53d3e7a789a09edf005c20a84110ba617e402c84751ede3dc60b881690ab13dbe009800f0ee204b4130855b0e3a06627b6c13f025930362e98c0c83d7005c0f5845308213dae086810f028a03027b0c0251ec225d27b4c9650b86258a7b3c4c90a0107ae782864d03d53d967698f6386120b0a7abc93b097224e20f5c07503d63d8c78285d3002e004c1c5862b0c822c44208805900b604b42ac85830b2e129c66689a71dae3d5a7b1c1eb00ea005c0098f5b025a01642084f61804a1cbc4c94f5f8ad625827aec77d07821dda7adc59d0ab13d5e7ab8f369eb32e2c79d8f539ea63d527abcf510f0d3d4e6538f529eab26244b7898712a2108c4684f538bd22cd448c81a512013cee6b789a2999b3cec66689789ea31d443ac899a878b0f141e186fc9e9f266446489928b9726842e58f4c811f023c4cc4f4b93121a9c4c341eb802e07ac30bc64d082907ae00b862b1e0a174c320841108ea22c430b81eb0b06165c58889a7054a0e2c1cc8cd10e3e12dc79b8f4b1e9e267c4ac87b512ed3cde39b89a083d73c1400b841108ea190432785f90ba60a9403b8559069206641cc81ea8c2f16743618f370c2d3d3e79f87869e9b009439b4f4b9326258c64d89709e930b2456d80be971726344ca8905171624727a3c9a30b1225da7a2c58912dd3d0e2c48970999b1ca46664ca7994e26242e189869e8325ac28689789e7b3cf44bc4f3f8ea21d4c4ce4f3d883e25aa79dc72f19993cde2e982a519d53cce4c6891d120a2d260128b489e5f16244ba4f2b84f6092a2e5c5cb13413c8e2ec804c9e0b005c20a4eff9dfe1ccc39889709dff249c397892c8c2f17e42e982a5002e104423a847b0ab212a41a484390c2e0662776c02512621ccc4ba4ee988f6104276bc05d08b6361270cc2990cda1a1c68e8e6f1c313b2e0b6816706a93a6602c805b0711186e267861a9d0f06d418e82ca9c7300941828e8682bb05dc2d9815d01ed30c60128c309c3f003c7914df987420f7a6cfc2810c92084a6a3c9e5070215e4438839902520f641ee83130305333e02e8ed31dad319e363879c975b1c7c14d829d00752e6e38d82c6966317340ea8b30964b173431086290c8a0792558c5cd156127ee14e829b1e61207e0d882ca8e4f035428447218b9a191431140258e421c9c0128935199e3b2c35e87a9155a1e5c76c83a71c251f7e13281e485cb168c2d08742804b0b94012878f8d7a20d23c6c6bd11191c960b5829f06aa347c11d822c85cf0b9c2d185a11c721e443c6872316f21c6c40b47238b46168439181e30e4a1c6c1508f310c511c960f182f10e7e13fc45e4723854600340f18e5685cf1c8c1738c668e47004c78d8723076a0edc78347239e360a8c3ce861f1cad0b9e173879d1c3e3cac6658f310a123ba438e803905e10b9e1da83b70f1e3c14783872300e2175c79c82e70c511c8e6fc8efe8bdb0a84036450793b21dec1c18a7689fb036c18982ee81131b144fd40258e46022448b802511fe0c0c6368952804b1c8c01284fd12c5075e0eb82f089fb0b9401284fd0e4a257227ec1db0a0e13f42f685d91e0a0ed43698ccb0c5213fc70f45ed83b6141c1d2873e8a0f076c38d82a305423cc431486d305420a8c38d81db0c523cac7748868804b0b9404487230e4a1cd40128911122e076c2f687df0bb2141c39f47df85ca02240128723122e076c79945ed8112009439289110e46245c15182a1101e10c4797402585ca0224392802505e60c143ef81db103e237c1d2802b164e3cdc38d8eed0bd9207e0ed806b074a2c9c5aa82a11e5e10c46a347df804a0c1417982e501121c8c392897111ca0e9406d8edd16aa3ac419c82a11a8e3ba46cf87a91649009617287230e4a00944b887df01b623942948bad103e265405885290e0e2e6a5d6c0b10e0e16645d6897c903f30ec17247df8e4a1c8c012897105ca207c00a87df1d3210dc79d85a11402265274ccf1b0b463a6279dc723004a0b943928971103e15ac00a84370b4212947738c251281207e39180250e4a25c41728735103e0edc2d18f3b1012132c2818f3d1d6214f279ec7250e4625c417285a3076e0a7c4a0842b1412265279dc2a103a613f240fc0250e4a1c8c4b882e50e6a1c1c40f880909963ce41da81d705de0c5c472853d0a0616646f5856112f93ce6008842d1dd1207e0e9802a8fbf0a8c1da81d71cad141e1db83b51e0a3c1c74c871b103d00960ed82e51e7200941db82f101ba352479940258a0e1c944a68f3903b607bc172802505e20ba477687df01ce00543248627086a128c3ce40258e4a14940ed82e5076a3c0c3688f3b0b9a00944b74f3b8a4a204c3114f3983b60b9438d8f329e6f0edc79ac0d705dd3cce35e85ec9e4b118c33545078a0e3c941518f2f1e6310c401d4f2f8c92270a795c0e31dd93c960ed82e50e6a13f439f83b51e0e3a6440f86490c493a6678d85a10019207e2eb871903b635246bc82ed062e14f239fc4fd05e2395c7768d491e5a00da283c1db05ca0a842ec84fd1e0a0ed475886d30c4618ac39f85290a4a236a27ec3b7103d)))) (q (q (ReplayFast.packedGroup 6 0x2b940b880a10bf212047e882e3078a27942d6807704622c3c52b83c904950f167d38015071618ac3278f4f078a285a7a7c1711fbd0f162af82971f9e3d3a171c7911fa23e947d3838f1f760fa45728171014215142c185f90be212041c5862b078a27947ed82e30a161cdc7c443c58f223f441c7838b078a193c50b43c581420e3c7dd848115ca16040a7814d02e2165c00882691f4217e41e282ca9fa31e441c78fbb07d2028457285f10c5619147ee8f9f1fa205c42a28c771fbf35b42d64fdd82e2165c3b8801104d218a23c8cfbb15ca05c43c8859d00223e8416e4fdb87722c3c52b83c904c2092a7ecc969097225da7aec06f1eb92b960508fbb002a133c5724fd7927225ac046890e9fab259c4ba89570a1e259c5e389749f2b02c426f4f4f9f4a3d3c7ea80bf061a0b0c5a88f949fab0b1c1798fd39f4a1ce27e7c14d029e0b227e6c949184a247a6b6c0751ad93f2618582c6942f3e946bf8c0f128625044a289490d4e285a7ddcb2301413d9614b8f649f1f129c00842dd84d20b72744c1db0c5135b603b83b899d70044007800d1ad92b961f5812c9527145c4bb454f80ea05a4572855c871f02841bcc48108310d163d687be867b09fc7d542e399d60b8c282412d825a15720f5c96912ee318c4cf412d828605a409640a181420cf47c785f103d60e3c1bb83790676017423a867083d73a240b8833d01423e3c2f88f7d068a07ac1c58fcb1f76129c789801117421d443268a92868b3e3c2f8833d01423a243c98fbb0cda153c1a2884e9d130cf40508fcb1d113f0673782c89f1f0cf405081eb082e3dc47458e891f1e3eec253801108293eee335866f0e320d242ad4f8f84d226d40374e898aaa156438c83490ce12a4e006826d004a2a4a19ec0a1067a17c47be81eb1d1205c451b80111a8935e62648d789ebb003413680250b3233a2744c0a1067a17c40f5861b1a8936860b4806d09a2155a6a2cfcb1b42104219ec1eb0142105c7b8833d1a8a3eb42aa8a37094e3a2402d8e849a8b105c6a280110ab6104c38c8da180b63a5219ec2691b423a12050c0a1067a3d6e1b7877c95272a4c42e433d9eb619340f58f5b0bf202847c78fc10be20e2c3158f5d1eee0e647828fbb0b063dbc7dc8fc9099e103c2ad8349067a048c02e827f04953f263c3885c9f773c147dd89f71f5e133c7e3c86110d2318c00c4fbb9eee13247d785830b2e1e1c70f4faf93ee3ee42aa4f8f80ee098412d8f9d15ca3a2c2ad806f067a048c2078fc69edf003424f8e8b89a23a2a7aec3b1075e3d742cc8cab134e3bb439b4f5d875e0ec47e089f71f763ee47768faf002209b47818c6310d102867ae80a094b33c144d08fb50e7102867ad864d0141227628485010a662272050ca591f923d6c0f5838b01423e3c2c18d7f0c9e19047b74f8f94b23f047e483b900ee2b940f58f9d04d23d6c2fc8f8f1f9a3e841e24fcd85963db42ad40a19f820ee47ce85f101413c160128f0513413f267ad864d14b23f047ad85f903d60e2c3158fc91f9a3e7c7e78fd319d23d3a7e9cf9f0c5619147e8cce90a2725144d0851312053f3e14b8f1906120b0c2538499077a0f0437e4fcd874218ac26485971af20034136850b1e993f2652c8fc11eb617e40f58fcd0e3a133c26484d11f923e7c4308869007200dc40782ed0ff60c4c4064fcd9eb617c40f580a09f9711d41f584109f933d941848475058e3db42ac4a599eb607ac1d383a51f8217c452c8fc89637249c58d88f894b335fc25b84cf099213447d68e631e0621643f988690e660a347e5864314b2215a7e5cf030c56318c1364fc99f820ff4050859d0b3200440068ba11e06107c4344fc7849601727e2c0250e713f0e26784d10e6e21827e0c07515ca3dc27dfc9a30e5226527decfa50e6d3eee26480a18e3e155c2aa80a11f7138ce0e68e329f732b941f58070858f0a5c1634c5798ae242a6f2cde5122d2ae64c5899912ae25d455c89929f6f2a944754fb5926a0be448f473b804a1cea7d9c7b1148935e62cb8011001a35e27d8c3e908693e8623d84b49ba71cdc6e9896712ae2f4c4ba4f939af2358a7adcf5b082e105426783ef0ab60d1c38f4d6d90b2201433b8d6c9f231ce47a74f8b92d630244d04f5b882e3dc47c881eb1f423d6c7c58fb11a8a3eb42aa84a71f253e8e14b8afc9f271ebc7d583bd0efd3e2e20b8f711f5e35147d185589eb7105c7b88f8b0c563d6c7c98fb1882e156c2ac84cf099213446b14f5b882e3ebc1fe8d451eb53ebe2ce85551f5b133c26880709eb73d6c2ad8559002200343b88ba10e321e4c42c88050c522cd26a2c011001a35142094fab8f5e1bf27d4cd550ef93e9e7d3875d0eb2250a7d3c9490ec226727cfc0251f3e26827d2c02513261ca44d04fa38f221dda7d0c073082e07ac7ce8f930ab53db604b8f6c9f3f1cac4ba49f592de27d44714d7f9afe251c3b0899a9f3b133c268806e9f37256c4cb887912f13e66384872912c623fc4c38917167223927cbc98f12d6256c4d189971ae60fda7cac96918c625da7c9c415083200546a24f9188f610627c7c25b04d23b4c1e08f8d88f61bf27c5c3e908293dd67ba89350e62265a7c4c78713413dbe7b78f789f0f13d421a4f6f8f0e3c16012872d126107ae0f580171ede3c142e985f91f0e003c09481710ab22b9422d84109f0f) (q (ReplayFast.packedGroup 6 0x18ac32a8fa518121f3a23ac4751f4a1f3c2d68ea508f6267c4cc895713263ab44c5447b8e7211ec17c892f12662cd4495447b922a247459a891888eb3e9431585970b9633a455c44179f4a18ac2fc840f15d2017400882190de509ce08a83eb07de104c267855b024605ec05085f10c9209cc14c836907de0d3420b825708e9105e00b8617045909ce2f88115099e0fac0bd855b02460fbc20b8649014209cc1a0871e84e7005c0de83ef07d209cc02e847b05be229436086fd04b218a2452c017002207947f2427387de185c13984750495185e0088551046e0d3414f82bf1fc917c67d2811507d6133c2ad817b07de104c20b8f770b060ff431586551e7617c40088fa104ee3e222f8cfa515d1154624c84a70df911d610c82631f1a017220bc123099e18ac2fc8641081e3e9402e8ae900220864139824b06823eda209c4cf02f630ac7f8801084631e9465a41158c2e04520ccc9cf0ce104560509009022a08c42a884170c56066420984751f5d1546458855308290ace1528cf48333401c32a864f0bf217c41188115200e15448048417014218ac45282b3054a08a467e8198856730ac1598fa51416154c56a834e94173a2c0bd8ebd10c2378440742b38d6e167c2cc82b31fd23d847e348a58be208c408a90070aa2402420b80a10c5622947d28a0b0aa610544278ad5854e0a7c7e14a0b8ab60d0c33848a58aa217c461590090d6e167c159866d1fd201bc452884e882b0a947dc42b38b3e0a9c09582b31edd08c62a8855508ea104c20a811520121544768822101420dac1a68ad50462282a20ad009022a154476882210be219b42fc841514171b841254415822a40242a88a0b109d045608a8414871f1b143d4838e9f5f3a2c430880f004a407439c41158aa240242f8804d02292ba62c185971ba5045680485511f5e04547458861004a028420b880f15d2407601b803905e60be41778864a03704a41aa50078c821052801c2a70e3d3ffe0128de09fcb128c253862883bf077c0074fc39bce21822a8c4150c9a154420a4f7b9ef624122a8c551099214d22a8c6410992269c7b0862b20063f2c38e85509f7308a41aa4f8587ce24ca20bcb23082e10527a4c56b12c92b960128c08958f1324620457f9f0a003a20bc5f92012028420b8e8b082201642bf4a0f9f4a401a2a8c0a115ca3d844d385508aff0a641b48f488aa33f942f890091d16028438f862b1f862dc42ce8551141e3ffa20bc29908ea105c73785f9069a305c563812b0afe088410e8fb8a033078c17450179fe639e27c0c92b071a3e0259ec35d16790b1e14b830f058e1c7c0c68a9aa01f309448b5009882a089632682249b8f371c4a6851f12b90c9e19389629ff33fe44bb43278ad62652164c2c905860c9c05f4f5d9abe1db2112cb2304492b965728ced094a10da631c0d7184d2df647c8c6311ed0896588900f082a193c32082251eba18ac8049015202640547e584c91f4a35fc5be8fed187e24041e4892ea02b26844cb8907079224d2809c9992023240c4c983e71261403e7ae8415201202842fc86410c9e3e94315900f181e25144798de11215403e184829710d6013a806cc0912d5402e4d089071bc2247a797c95b12f2146c79750099eba10543208fa50c56401e4d390039ba61cdc61e4dd3934e374a7f3c743184e0bba04dc09b006d3cbe7d28f369a8b251c2b58938987b3cbc4d04b15962a25aa112c4150c823d742f880a10c563f2c6a2866b0ce2063c35c8225032a3f9c0bd84c91f4a30f27f3cfe720060bc2615c461185509c6138824aa00b00dc01c800aa00705bc2ac4bf188c22fc27dec9a71f79400614b830b058530f64d38f371efe364c61e4c7b828231ea7fec71d05e21d0c7fe80389ebb3f947ae4ff792763fe46124fe58b3e3f92693c1411a4d3d760508f5d1fed3ffe39b826c9ebb13447ae8b709ffb1c740ee82f09ebb18ac2ce8f5d001e1b143d487969ff7258c4ae8e9f12953f564b3856b1fa93fde7fb84149ff315ac4ae4f5d8b3a3d727fbc5f11f9610442ad805918f61c7a7fac28d126122f640b88bd1a513fce04a8036987b25147978c3d12613fc633582630ce13fbe17c830511ad3fb64a088b51259049e093806c8bdb0a8c2f64feb8c561cda7f4c5dd044a19b27f1c11d024e3f8c02e4fe782ce049c178818f00d93f960508b709fc7087c0364cbf92ee26545f0895898c332fc6304fe185d60ba401b81dd184d3f7e1c689249f8305ac7b64fbb9316266459a899e9f132b9c37e4f7d928e0e344994b379316266459b899e9ef7069448e438f84f21bf2050c0a10c9a0e3a2a7c321058908c614c8f8881432c441c78641014212041188fbb07d60fa42678f7d0a9e3f047d28f770c9e17e41c58581024605342ae8ac70b063dea7e0c4cf07623f0400884991f1f15740a185809efb0fbc1f584cf0ce23df44da83490aba05c47c74fdd8a56248a7edc92b05f224527e8c4a900213f061d883b30022167436184a88827193c209454f82e2153a7dbc5f10e3d3e2615281bc9e9f3edc4994cf98b3a1b3467c4ae58b323d9a563c2991f8108c6050838f0be208c47be8fbb002e04b451b81710021285e3d38a9e8f232514612891a825b133c09643c985fa2b1a096c01508c604b2118c38f0c9a08c21e2c7ad161d0b8e607894884631e441c78fbb002e) (ReplayFast.packedGroup 6 0x6b40d7864f1f4a18ac4da8ac716fa06bc2e781b70d063a5422d8463052e3f4c179830716be13442e78c4096bf333c40649b59d2a118c7d2862b136a301c67f8b5f0ffa31662688c5896bf0e3417e8b5e99ff3b3462c8808980f398c62c8864936b33fc69e45f7835a193c7d28513035a193c31585f6815302a40e3473986060c1c46a45f38e72193c7d2862b136a268480a8f2f0c9e18ac75f85f2936b1ce43278fa50c5626d468f89931332255c3538c07061217ca68fc64f0c5634f439b82f3135217ce14b84c9188217442e985f3202e2e6a4dad0131b2626d469e4cff91e60bf449045f58bea028239cc62b035a193c39c4c07980e25d239ccfa520163e9428985f79f4a34f439b8d69060636522f7c36b047a0d320d6c1ad0bee17bc31586830c9e1a5c56486e50dd233fc39c4a0f853e3c9a39ccec502463e9439c8e71138a0bcc1c58f908e73048c68f87391d4a283a68fc5570992283a39ccfa502920f841798f790e72404a67fc5831eee3e943158d5502792b562118be10c1a12e460848a58ad6252a36fc59d13fd0d1e008834708ba15722f3c62b0aa7009445241ad962206b22a2c2a70bcd14e626785570aaa048c22b805c890f157c3b44225825627dc1a7855d029e11dc2c041ad844a173c5fe8d710c9e02840d6853904da04a40b884150a8a0a6460b8e2b090d15160b8860306f322441bc81b88a7306b411285cf0c9e028431585530532180c0db81af0a72347c243c3731cde3b5c22d86df090e151438f45398b9e2ff46b88fa5002200343fe8ebd0b9e3a9429c8e128bf30c7c66745538b9e2ff46b88fa519fe274c33885530bf205c420a8ad506a917e6007800d0fb237843fe41ad844a173c5fe8d710c9e02842fc826d035a0a6430181af1dbd06b62e78d7117fa09b430181291122274c0d681b9073a10520d6c245035a0d4c153886084db003413645f9844a173c050862b1bce180c0d782990b9e2ff46b88fa50bf23b7c75ecebd0e6d3b7e42784cf09a201b22fcc4c90bf220b46c94ed18a4a3b7a6f3c2251f4a18ac6f38fbc9d7b003c008800d1e06146c4084e69853e39a26f3c5cf0c9e02847f5850b19fe13246b889d3086e14025fec6bb17f9374e45485089093004461388489ae3118435c866a844b089409ec13d13410cce1cd8332844b18ac7d28f77044a160c6aac8a5132630fc4cc4cf58d621f322fccea50ba2174c2fc8ce99e361bca3f5c7cd0fd609ba112c62b141e3e943158f8b0c9e18ac6278993120626641f38931073226644c98225170e106c0e18f6709fa14f2627c62b1f4a22925d5c45d00212a1e02d8c4e905b148441646f386ee1422378cc1706a60984116461785ea2eaa2fcc8a9150e00ea1bcc24506a10dde2e885d3006d08964c988d113310456267801102521572050c0a106f20452050cb1106ee08941f584cf014204542408f8e888f23e44b88973124e07345f143778bf2028408a84811f96104426783e90aba050c094805d19d20ddc22386f10dba185c3794ce9822a12047e580a10822133c7c74c1191ee07344924bf18b861832585c52b12a9185e10c8fd0847708ec33843ef9d8a0d421c7c95513222f4c4b242db8f5a2c2a050c0a1022a12040f5c64d0831028658880a0827b3e94315900c814304542408419071e07ac09e8b7b022a12042c0814f0292015c1f780170a921514050862b0c9e190430b822f05b5185e2cc8c171d4a185c4cc90111341185e7d28de6871f0454240813d0b06185c2ce859f071d185e20c862b0c82185a4dacd9505fa3f720f5c13d07de005c08a8547090218ac4da89d317e23fc43528b7b002207ac74a8057047616046b0877883d7269c2cf8f9f0b0608844f28f3718e607aa09ecb23022b045426783eb027a1552604c94712ee24cc4b4828d1dc52f265b7891c966f329c59b4b7b8b2e166c0084b6f92d224144c68b3911d52d8e2b58924966f17947aa4741869a095c1ec433384f20f7209ec11507d61d0409e864d099e005420c805906652ba64a38fbf181d1d0609e8b6f027a191c329864d022a0fbc1f584cf01420ff42ad817b08262ba459b871f05320d045c587450e8218ac7cb8f530a66057c1ed4b37827a191c326811507d60fbc20984cf02f62ba432980170832016c0dd83e9002a0ff431587b11a023d64608850495d31674118801095732584771896e827b04541f584cf027a1552505c28106220f5a139cb7b133d04f608a83eb099e0054139813d0ab605ec7d449cf85fa2492452c737181220b6295894a8c2f3e946e94475924a2d8c46e413d827a045426783eb0b3209cc00a855b1ae2016420c83fd0c5619044d38f610e6e3f544cf413d87fa028408a8273099e0fac0bd83ef0826156c00a8d551ae204f423a882d0c562cdc1798fc48be30f7413c801088eb005c00a83eb099e156c6b88057045e04f40bd8d550c5619047d28ae900220b6e327864104f20f741eb86dd04d607a416d8fb6882f243c0d288f684e709cc1b7877d04e7045426783eb04e605ec2ce838f80223e841c7427186d608641384273822a0fac1f78413099e05ec2ad8273082e192432083ef099e18ac62d83ef099e0b7c23a891b133e26644c5890308f706945e444759e0a379a20bc123082e11ec1b4862b07fa0fbc23a865488f7103c7624417882e0ff43158fbb082e))) (q (ReplayFast.packedGroup 6 0x3c647f04ccf89923f0c28142c7861e0b1a625c13d0c9a1a3454a87290ca618ac5b78c0f1272315c49b8c1d8b7628aa5b7c4c9064235941638b6f115215742aa8143150e34740dd8ebd1d2a00ec04b8b9a96df13246b28c1d0a1222745478c4b0aae3fcc22d8a870b02053c6ab46098e52138c718860911461abc4eb4a79827a19343468a950e52194c4a88961127e147c6078a791e8a3d4a53cc13d09c2132447e893f0e520c846fb82c712560e340e682fb15310b1e6b28297058e1c7c73c85db1fe51a3609e87b1027a193434689871322258c64b89948d1b29e409e864d194e194c315868d128e266c4b489590a3e2dbc7a38c3997a625da5b7c90513463e144c6895912d20c543df8fd1123a0a1c5b7468d827a193453c86530c5639dc61c883f10fe263c45d8989127e3a3433c8e8d0cf61ca4667868c987318ac09e865314f239dc61c8c9712a930e6315813d0c9a194c53c8b371cee329c2048d6f0e52138461c89431202303c54f83210a6636c4727892f1fa3313c0274e4f871a393a6b7c13d0c9a29e43158d6e9cef24e44b288f712d63edc3948c0f06420f9c5c38925038639da59bcfbf166e25544a888a519092cde6e38b37131e25bc7a28bd2966f102479e8b3712e63f262c48878966f19dc59b4fbf92ba25ac7db8c7c888f3dd47df84469f8f3f7c49c4fc38a0222a46254fbf92f21a9c4b94fbd9bca247a7ddc9550d4e256a7dccf4b131d3ede4b286a712d529e609e87a50f2a1b143cc86df0c9a18ac1d48f8b14f2003c00680111022201442c8ead10d129e66538991132a261c4b18a7912a53ebe17a891a98971554625855c849706cc1254fa9874e0ea41364cf59ec233d27c8c1b51f913e3e0a0805c81e71e8c0794d258d9a3492750c4a51d41225623088949e5f3cbc3cc4f8d82c605b408749ef88b627ba7c5c3a707522e827c4c3b300da347e2688d1e9f07173c6b84f6f93523d3272cc4770ab911d64b18c1108e92dc60128fea8bcf279434e8e58827b179c09e87a91ede2dc46558f798d8a1e5a7b7c5e7027a0ea41d3826d0f521b7a7b3cd1d1ae13d6645f8afb11553d5e007801110093d567a989509e933d244cd4f53930e25845e9896e9e77250449d89371eae2f8279bc3b50f2d3cbe36283b717413c9e0b681691ba61572792c32907bd104e2ed846308252a3e2678a8e9e370ecc7c18011001a21a2785c0d5006d3bae485830511b11dce4f2877304f60f62772c25f031e07b276fc12b00e139de14b82e9071639dc3c24ecd828a051c16243358dfa0cd43374e2f8f5e1dfc1f08181157936ce4b58bc712f1364e18288ec835b1a1c6f3413d835a04f26a6c2a506a533fe0b88db299eb2edc4ba4c6b84c20d3a632c69d07021dfa627c19b145530fe762839b07b927a64f4900296cb254c3468954835b2c440d64b5d86222c9c5aa90048e6f16244a641ad9f4a2d940d687371b26267a585cc3f12a91cde0d68b650c563e94635862b1f4a3ddc3c186a716161cda593c2a116b92bee041807d1166108c22448619c5e347232ac9a710d635322f2cec50bc906b65b281ad0caa3e9462789931316267c4b3875115f6246c3c187870d4a2184215894490c30e2c4b389570a3e0fdc5e9867512ea08944304afb933e1d444b3895715f625146328bd30f0e22d44ba838b126233fc14b8207164e3bac07181d300720fdc3a185db0cea35c257dc99f0ea2255c3c187870d4a0e2c57d86870a3e21845e9822512e91ffe1af87fe96cb06b43158c4f12ae2d9467a89669d7f0a5c1744cf59332262c4cf8c3988122cd22b7c56f0cfa31e25b2cc4f16ca25144b3899f12ae06b44c58993118e222c4258fa50c5616ec20583f70cfe333a5b2cc4f12ce267c0d6898b1326231c445884b1f4a18ac5b2891b0b7616342c7840b0ea2388c1b287c10f9a0946358860b04a21e125b2cc4f12ce255c0d6898b13262d946278957035a262c4b3899f132616ec7d2862b08160fdc33f8c38999f1d442c6858f14721ffc3e08cf50f0930e62c18d9b187a16342c784c91872116c667855c86bf19fc1af8d049d4b17746b88ea5001d2a760cd8a9c9d7b005c2ed8f0a9d4b1aec7f44e638bb6118c44a4de788b622c26f0c45b029a0172635cc6b12a5366e2ed84631ae22ff408a4d95824615726a3c9e504fe351a6c9c99313321a9c63948619aaa21842ed8f24844b132409582a7044a1f541aa859b044e00326aac5dd054a366a68fc2a7044933fe3c388b5071624c41848b5499df0eb41d5826c999f22c409588609873267c3a88afb13a2231c445884b0d4a1ac44dc89d5026601742c0821f13ee218232ac1ad0ca92bee14c8e6f0bc926ae00683368fff28e44d544b18ffe12c22f2c34f069a048c2f24a8f8bb62a3a306c1cb0d62182a2f2c22100b9138e01980310c190d961b28c38885308e457d440b881619f42f243e58922138c1f2842898b303141764c079e320baa5bec9410d4e250a0d6cb1103592d7e1c588c8958f034c01b49b5817a0b2a2fbc90d05f2248a2f9c90f05f224920d6c1ad0bea17cc2e786830bee26d430181b7035e3a542318ee510ba134438f49b59346193c4d086830bea241c48f894906ba0a1c2e78603060633ba2fbc5f30d06173c0d685f50bee180c0db81af1d2a118c4da8c5910c126d62fa85f70be61a0c2e78603036e) (q (ReplayFast.packedGroup 6 0xb660068011001e2e8416c8c249da33da45d790229017202c37c4ad59d5e3b444b18971128212e41438fe7132e333456a4fe78b3a167c81488569da33b447574f3b90f240925d7c3a7175d3b463d88ed1199a1cbc36f859f20523c0a768c5831da23cea7c3c59d0b3e40a47494ed185562c441438fe71da23fa47fb82871f0e3fe27f4ced1162216742cf90291e062e8425c8fe89da30cb43d89017181e0a043298d0d0b5a05c476850178b3a167c81490229fcf0aac5888fe7202e3fdc143842b1ff33fe44d14ff79fee25da80bc7b112ba405c73d8c0e9fcf160c2ce859f20523c0c70390231a82384c18a83a51fcd40a61d39028a04700340089022a0570ed4814c7a51ef1409e43c895aa04b0034008800f1021408e00788689e7724ec49c850d1e753fe63ae8ee28fcb1eac3f242a9802a005c1544fa38df2202c37f4f878eae0a1c5db4eaf866e259c75789449e8b02cc2b684d89da305fc1ef4eaf88562c444cf47c38d5a1f0a740c0131d5d35e62cd8d788e470ed4391472582e21c92121c2431a0d38e61be8e388c1b1ca43064e5b804a3b4257bc02515ed395e1518e5686e70dcc74040cf8916033a604ce5b18110b6e3d682da95c306d45704eaf85463d126b7c3091add1fae04087ea8e830e6c3a046f185321bc2391c6d30e451dd6012808c8e4b01cc39242438eea090a754c05b1d5d2de62d08b789c73015c7544e29853238a2306c6310c1936860b88da08aff0a942bf4ab1802e2ac2298c5311c7138c63988e30952300945484db583c636d259fc025167d33a638c8ce88de71c64379433d8d3a0cf2096c12d0c351fee01287fa976b17645da4d8d8ba636325d3c515174d3a0614b8e80903b009440e4c7f879631fa6ebc1e31bad369e0128da69b0f17746c34f7f804a1cf2632c7af18c93c4e1848fa29de7128c7c34c7b85363bca22fc07708bd0d061a08c7a9cb71e047bf47938f263c4a721c2991c85357627d8d5c9ab70fac6ad46a98492396a0e8c6a903a22f8a7c1c6950eed36ce3418f8296fb17f47fc85fe8bbf0fe42ef4a3d8ba22c8a3b9c773131d09061208a0c866f2c4419b4a0d8e02126c25a4337947a0c5419b8db31e4e0cac190842105c7401c7ba8ebd05c6303c4a1893716fa248447985c30c6e2832793c7a70f2a1e6436f86c51e4d40865c68212886f10dc5274e6d835e39b26d9c421147e36ca80fc4810bf936ce19b840d1b660cdc210901f13463dfc80389951336170c604501f8f621e6436f8f8aa02f405c4b550138e92403619685369b670cdc210900d200e404c6d950179a7e2492809c421201a404c49d89490cce250a80ac58916e5404e2108337201a3bfc80946d584d21b52809cd39181d40461968748a01b1ec43cc8b010e921b7c1d4832d002236bc781800f001a381c16c8bd510d1401e8038824a01739b410a821104ee07b2412c5cf0d0617f42ff8fcb10494026197874e9d2b173c34185fd0bfe3f2c0db81af1d29401e2e786830bfa17fc7e581b303563a52801c1af14413fe67e58feb9fe222843384fe98eae1c5a7c2c91711ca254c47f8bc98602002258fc961121e2c7c47b4337979210843d28a130f321b7c362874905e60c841958f8b075236bc00680111d26003c19b8b1f10093c9e2648f27109137f62b58dea979310843d88f85147a0cac18a832d1eea3af463087471fae142c5e4856b1bf928f62108a3c9fc3025c09f80be9fbf0a0c38a89fd05893f767a3887912b13f5649989051c9e23aa7e9cdf7131d182630489489f9324d44918fc9124d3f46242847d0e013f0e64e81069f0b108451f4f578c6e23f27a9cf47197d2f965f2874a9e8b038473c4dfd9cee37f23b9c91f120e2ce447642db93ca15e42bb831905b6295c13d877307c20e8c0c14ebd981e2502210cb11084139de6078ccf127223cc49b88d908122ce438a84d69bfb24fc48a808d131d37de4ad8b15179d36ce4a08997125a34fc4b84db18f56291c4f28ac49ae326544a0832718492e3e1c58b8e9a970bd418088d6999f242c553891e954b0e2c5524c4f80f6247a625c78911ed2fae26485570aaa22a444e4b6f84ca07b22d4c5d30b51021e14d8086967b3fcc54d46e7801a3d5a346c7a715fd1086210813d0c9a1a3454a89971282194c3738b3d199e303c2998f98967b250409e8653199a303a56ac75d0e2d1b9e21089950d1a04f4329864d16de258c09e89530a3e19344c384091a9625c2210c13d0c9a1a3454a8421131e256c4b584091346252432989070ad61b9c48f828706ba2ce45f58cb711da0bd44bc8dfd12691b9e09e868d152a10844b589a30ad6256c28f864d131e10243298b6f1b651086210813d0c9a26342dd89470d1a2a543948653181e04f4326868d152a3dfc32987b116de1b9c6044a9d850e2cf253ccc610e2d28e62048a2b153a136a41bcc4f05851cde0c38038884304f43d88a790e5204f43468a950ca6312c3048c0f027a29e462586090d1a1b9c2104609927624e47e489368843108439b88b51245108632985bb1b8e18ac3048ff908411826394858915a9108651c835f18f219f42108023106e32dc41944218e52200c21088f11a7e23e2210c7290b76138c30686090846108445989d68dcf0c84329864d148a0a5c16385370e3213442678ca1087235bc23086b91ae21b9c2544d6f852e) (ReplayFast.packedGroup 6 0x24ac4918d9707ed1f6e15287da8d67261c4ca8c971321182e18c85df0c160c642ef86b2973b236c4738ead11c52e3e5c7894b0a46236a5c7c51f0a5a23720ccc4c90b9e30243418fcb17fa06642ae855b16f62c8a59ac32f14992bce51a877114f5274e4a4896b123e0a1c3b9483792c62ee44b244678aba119c2ab46b38b2e166c27b8743171d199e4b1896b11a22592305c5970b36003c6bc45df853e0eac60044478366181220cc57913ca29dc69543c581b62bca193c4830831094e3b882ec80331cd416c82531d1600620d6c3df07b2051c0c1401984a625c44ae873505b20c9c4b78b1112ee0f14488801912e619dc1fb894c803334040d68ce51ce2006421481bb0d12274a1e2c253162225dc193896f12ba0f1464b8972878b094c4bc8b1112ee1d444b8832712de333443b8de7124e339447c81a50c62068c17a81cd03e6182c3068d110d5e1faa193c04b04a625c42068ed11a7223e4193863712990c9e223897084a71cd416c83c504a60a646808369064e0e7c70c842906990c9e12983210e6a0b6414c8369058a029c58885df12c60c9c2868bba8bbf094c39a82d905320da46808b11078a177c3e7896912d610a43a88ad70699177e129873505b20f14286832105320da416280a716222e744c689590b7618bc41b42538f621cd416c8253073e2cd481486df0f322fe442b85831e75094e1e28b1104a6177c1298b11078a1cd416c86670d661f3c4b0896511ee25ac6088631170d1ace64a8f5d0d6635cc1fb895a8d6716245ff466784a60f1439a82d907320c5461c81c30cce1f3c4b0896512d62c1c5c346678e6a0b6414f8399062a0bac0628b1104a6143425c8e35084625544ac866712b5094e6668b110cae379c6fb8883117e258c48b8997132a0c9c496850d0ea20a1441582af18fa344454682cf04a61aca6fbcde7078a1cd416c8df70f9e258447b89250b7638cc4a54df79bce0f14588850d192a15ac7ae8bff0b1237da5ffc8791f9224344ad875117fd3d76286898f0b123d526f3c73505b20a7c1cc85e50d0e379c18a82eb18721ec473d8a45142e079c03780d30a6d3d4e31887669e370e7c3d382438486101264acfdd13290f1602583c4977330445c34b6588c23eb42ad43c58e6a0b6432687b1078a0e7c59a90291a461b7c3cc8bf9065a160c64a8d411c0d0f161e28ed11a722ee47bb840d0a1a3c6c5b28843110622fc48b8997132224b463e8cc90f852d962868f1b1ea6103477f84b916ca16244ce8907010a256a5b2ce9f16ca256a7a9c40d125e199c49a4f1b89723d4a768c64d0b9e36cc34188250f6219341408dd50e013a2e11887a50dbe2fe478140558e2e135c148828f00a92ee64b1896b1f6e2ee270cc7a516d9177e4c3899713222654193867718f10d0e11683431f3a156c2ef871e835b0a642ee82291d16386435c800f02520d4c0d68e6e9d171aec1138e189ce310a40dd82450a8939a602b81b7144538ae745885c9bff0a647378e71058a06dc05e805c9b63180c05085fe992b1d0c0088c271c2639a464a4d719c5608b261cc29f05d13026326821697f3167c5e1c3b30f312ee663e8968966b08c43d286df166a408c2cf879882f305e42d94b8f853e2f0a5a6c3b302521054039859f1f122cde2318114966b0ec478d45e78f56179c2024ad5853e0bac5fc82f094ff1e1c3c1838b0d4a355250bc5db16991d5e2308d951ecd1c165b989888d9f1d5c3ae89a285b30b643678975187a259c6b889928d9f0b64304c7a90c121b7c6558fa91ef118263d487990dbe3ea21c7c1b52015085e2e7821685b30b6419b85830c121c2c3828ad5071e258c4b88fe7132e20ac7f68b8f0f0d0e3e16c860915aa0e3c2dd85b9066e1ec450b86cf081a0a5c73d8a45194e14dc71c8ca11ece16b250bc04b127d1b3e16c860915aa0e3c2dd870b009625bc4958a7f131d0e3e2e183370b3a167c3d38ed1142e0cdc2ce859f0f4e1b3c285858310f20e3c5d7902495ab182438283371ed2242a304c3370b06182448b8fe7132e3fb414b8db1132a258c3d8840d1cf6292452289870c56254c29b84091c72328459a85ad1fee2642304cdff177218243d88bb91b620cdc2c18f871eba16b456a840d1492291473d862b0a1614dc71c8ff7166e30e44ac4ad5866e2ee42c18c0915aa25e2604cdb1177230247c3875709722ee466689b71f913d767c387b1177236c4190833702e205bc0b28a7b07b60d5c7ae8c099812268a7aec56b1eb93e1e3d88bb9199a36c419b896912d61d5c7f485ad1f0e10345228e7b0a6e3efc71c8ff7858e1c647b34f8792d21d5c4b58ccd066e160c7c34fe98b0605c40b78a7b1f0f3f1c3c34bb9866e167c2ce8b11202e3e1c7f4902917423bfc7818e130eae2ee26ffc337122237fc4874c878506321c6304f699fee303c3298f689fef16742cf90290fb13a563268e949bff12e42c1850d1bfd3fa68158c270e8628d2757c757177d0b6616c896712ea3abc4c985831ae321e44ab4ad5916a249a16cceaf15aa3fa46b882ab0b76170c16c893f1286193480342d98e0a0b642dd858305563fdc3268f69181d3fde6e38f549ed31ec419582811a1a16b40b88cf285b3170c2ce859f0f4e3da416c8fe9878a39cc6534f6992862ebc74946cf92e62ebc78142d98f4e170c16c83a70f2e1b3c4cd8f491849)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ae594800e822b006432387b101d2151442385ad09ea1d3c18a8a4303d610c408a8a3f08a60f1c40645e7846e08b21e3c3c70fb5151625184a70c41114e2d68f07108d0f3e6b8835484bb097412c8622878f097c131862285b710244a68bd511b503b611086890cd903a600c85e701d21c642ec85d505b604ac4fb80ed0aba2a1c03b84530a8903b6095885113ed03a600c864701d20f3c0098017054a226403a86bf15d6209431081d503c2061c0c78371008203b468087b10dfe0f1c1e183bd0e9e0d4c7e18536879f006432383cf11321afc41b86210aba10bc76f489981d20064323839d022915162c0822d029e151242ec4a1093a2ed2428ce5918690f3e26784d1007104564238771142a188a074c0190c8e179c68f80e90992230c5758f23022903a62f38d1f0032191c16d80e90d7e2094310842f092e01c467e87b10dfe0f343a442db8bae17642e6889910d2214464b880481d3179c68f80190c8e1ec408a82a51652003c094834f14921d2419683cf01d104563d885e71a3e006432382db0072133c42e8a87022a004413c86c11f4500e601c803b0c4921762aa85570252211c1f8803a85b7347c16d885d0d6a347440b8d2902463e7452f48cd885e26f2112c011001e0892461c5d70bb2089245ec07700ea133c5d58554913b2454142892a902325ac4ad8811123d217668f82db0fd20044007803b10b32ecc45e48499bd6237a423c625171a188241bc4a1093a1882412c623094a1892408c98f120e2f24476480f9f76254a404cc6b0a8a0a9403747db854e2b2a3b3cb0712a23d5c4c347459fa625aa333c247037d17c600b8dd88a731a0c2e78bfc87f327dc11182190a7201ba1a0d0231e0640945e98856828b05141f0433f9f0a261a19bc4cf1f5a00dc7fe42e38d520d4a16dc2db0252347c20a806c85b701cc03a8b36803300640cc85991e4d07ae3d8832b000e0a0432985331f4600fc810419983d600640cc83370b061ec45888ce50f7e0b6c171833f147e18ac1a08f751f4e3e5c41b8fed07f22ee45ce8b0b1d5a250c727890087f33e0449f42e385b600643d887bf19ca066419b859b0b2e0c545228a491d0206b427b862b16f6409400790231356215c3738af3183a203a16dcce503321034326804b05c50b1e2e88c4083d739cc00c8199066e166c2cb84c9058e0b6c3d88ce50f7e0cfc1908d65147e322c27a834307f21c6c14e806f08c62a3c7f8848303d50fe650b8a9b0d7609e403780bb1a3a363c19a826107bd0d0e7498e131c3e26ac7038e4f10ad0d064ca89a31faa251a19fcf751d7a303c6a2893f171e39da16dc19919ca3a543268824856f02c415b42c78032066419b859b0b2e132418a840d0f6233943df82c7035a3a4c3ec828705b506b613c83a103590b6e81189ab1c0e1f6459c86e683d33a4c70f8aa710ad066616d801919ca2c440cc83410b061ec43df859b099217c44f480e50b2e3dd43b381e907f22dec1cd82790cce09ac7d1833f17b230fc2428b6a867f0e6c2648343067e0d2c1ec855b0e8a22a42824343843213244f4871f068623343a287408ecf0a94007871f073609e4111819304d6199e3528f770f063e5a2f8c01905b633940cc83410f621efc2cd859709920134326804b0e921d1c27b810307f22dec2e8839b04f237646ea86ff081e098c61f815f07dd040e153812b001a0294635814b02050fe642e88110ffa2164404876710c90d6642388871186275a1a3c83f10fe22ec4eb43418f622c4400c82db17d62a1c0cc8ce509921efc1ac89e906820a9438f818d032e34041a3839d073603944248dd30a12125c2ae841b142a048c2c084850dee18ac33383f9130e23fc496891709a623921fccf9711a2262448c8901183a25521a3cb8b069a0d5c7bb8bf91f2d0d063d887bf099208941fc871f06820e741cd83468683132411287b1022a2f640728dd30a12157421683410be10d6600c87b10f7e2fac264864d0e9237dc1e1839d07363f44424858116063652112c03b006e14220cccb1119ca0b6c00c84c903321ec444e8359044a1f6a406cf930a6620323edc7db0f7e21a43fe8811100a202440684091a02093e0cd824e844b166c2cb822507360032406c8690ffa2014432880d09a6203a44ec019099235e43ed889c9af313246f3489d803235e422d8687113a366c01d4199833200626bcc019099235e45f54e8b923a24cc142891d126623ac738c2f717ed38d61cd822706a137de00c84c9009a2a1c68f811501ca374c284855d0076048c1fc83e90b0212142fe411580ea01cc094806d022a08b423b83ee9bcf0894095839d07361f544244d798b02048c2ae8dd308c600da61cc35717f10b6e1cc82db053e0c5400c886b1872132416f819303ce096412f835502be1ec41ef460b8f5a090a16dc019062a2a14071839916aa30e414f886b0992182c2ef8b270e86401422e855d0aaa048c16d858108fa12143d882810ca61c02129c0db0636094c4354d398ca62cd2695c71b05e101362e9804c98d731ac1a943598bb6118c5bd86bb06b10fe61fc83f5113934164b1896511ee24944a587678d4e170c31b8766992b25a4475891d131a24145e48958983b069460e4b8b92d226344ac84091715300633b891897ff038c6134bf98eda34147a486771ebd2276264889d0ab9084e13b82129773) (ReplayFast.packedGroup 6 0xf2435f8598856f1d643ad897e819303243998519186d069e4c7896b034e2a444d041a78b8a25ac4c78817056e06940cf81a7120e1f944b588cf1126214c58a84bb1be22614375853311da02c45f9856d19050ade4c7896b0b8a205c6928a2b162e18bc48389970fca1c5458a84bb130a045437589490a6623b45fb82b705e60d745ba89a28fcb136c26b80b10ad623b43f289a29a4b1c442de84d7133a157c2b58e971345347e5d3898499f3036c7b54b2196420f2c4354ced836e01722b2c1871b6d05e62b2817899d712bc4c1856112d132b617c8c678c723bc25c5c64b0e912e061ab8826969b175432587da963f05bc2d34af98b9a2acc29d83a3142916b638d871d07f5169e2d3802b0b592b863bc84850af9235654088d509b12a0625d84b912d9293e3d48a60938f1d545df48d5895e15844c1481f9da6207c02e48d182da0ee244ac4bb130922361bf87ad0ef121364ad88178a3e25aa375c32b00f20062372c71b1d1117164b585c5131d1b4e54089668d9b1a246a786f88d6706dc2ff46998c8a389a304ce8b12d1167e369879488cf18d47bf443782fe3c921f8c6c51e6d03ce58f8938805700ac0798a1700310b267e782c8871f0fc421a42258d321bea079c02b071e03cc1128ea111190f262e686410c410896079838f073e1b0c676412da01e2652079c437079200ac2cf838f099208940798b4d025a30ca21bc3c90056167c1c784c9044a0ea4633412d825a05b421b40f381e60f261c7802b0b3e13241128e61099205b40b48467149d08960068224871f00ac3048af9071e0b6436387950792182457c802b071e0b642ea859f102d0e3e57c860900562c441c786cd17021e5409683c90d661c6469286eb087233e2359c4610d9a23544e3855d150e048468e8e84879311842ea8a19112a35843498622871f1824015884d0056167c4d3860915f21b942e788171716108457086b30752003c70988d114760f246d789ab063a0e3a570c92d1476245c39d8f4d05fa2b8447f4b8ba0460ea4619481798ce1b1c40b46e58c1200ac372884d874a30ca372c9a70b3e1b9435983a917151b9657c86090b3e00ac63386c70f2a04b4372843516091b962ea86c70c921b9421a866d109a2e760c781e495f30e7c359c02b1866182630486b3005629463d48afe8d67347c4d3859f005635ac21086b312ba249c4b88a3b12222be452883c911f12be65ce89708d67347c0158d6b08422c446bf89a70b3e33ac6b186b315f224bc51d891914a232b44804af98e763d346b8863315f130b6215890895f30bcc25c85f70ad62efc26b867507fa230461685fd014e2be26b8c92d14760bf448b8a5111fd1ace5ce86b29ac726544998a8305fa0be45c88905123a29444c64ceb805610842cf8963124a2e444b08ceb1ac62946140831d14a239b40f64d6b873e00ac7304d63995a23da694c92705f2244268fc02b0f1933ae2f9873a998b02e47c84cab8bb22a6a641c5690f8108e611c822c98e306d419182c298ab076c3904c35806600bc6418876983b326c43b4b0b8bb207544124a8192ae10244c549bd8a3e16da3dec52112711d862e68e1a8b3f00ac69d459d944606cc02e458b8b161ef223fc18d037d04d63b08134805716742cf847f0056040c00c45998c861734423402b8b3e167423f800f137a00342cc8f03204632ac0158a811c2635bc1d287d9203a30c2540c857204614343a1813d15021b9c7a6873b0c6a0be44d587d905022942540c50d172100ae23f859d0b3e408c00789bd001a00ec3a1884d00562e8435e902516163adc31585cd0dce1024675402b937a167c2ce800d0e8632ac61385991e06408c5408d6f00561f644d5830315052a064de859f0b3a32ac2cc8f031c26003c006902315021f64594c2f915051f8601787e088ff11fc00c87a7198911fe30485991652269c1d38b110d8a1ea413c813d08fe1be45ac838987b20f7c7628ed30492051c1c44bfd9e9a2fae5c689530c72261a5eac9f111d1119e233855c97a708b44564bcd9d763f120eec3b503ba0a8417848d580ea118462a41d7876a075a24ecfef1bba2352233c49d07e2119a5dcc1af1ccd11be2e6871e88db11bc23685b0959f266c2de898c84af17fc37d82571141186e30d85550aae116c08e8d1d1fc51a3e0db868e90ab215456785fc9767375437d4bab89562f325cecf4d171b18b431989509717215c5c886e684fb09f410a82470df52dee4ca8b9113192d66179873a902f0ea440b4b378bee18e47ed4b298f523312585c59d0b3e205a466c5d7119a0042583c17f18e12c0e4cc898b0cee267a579c6390c7623d2565c1d90e412a9e3d285ea942f1af450949f7876a3b1a4ebc2a1140926f62ce859f002123460068011006922662dd8e328a3b38cc21187110a3921461d283150f89040e32381028d971b2c72a480d944237640dc805b08211f6e0ed83191df11b7e5ac8a9a878f10246b5411581d204542cf8e3c822b03a400c86470f4a08c436f81038d7a3ada074c01901d204542eb85d90baa040c094817108a5040e00c86471746006432381150e3203a43d88ce5147e1d243a3832d078e14dc2cb84f702050f1e2e685d90bae1c644068d62822b006408a80e90b360f1a229c07300da0a9c1e743c78f62191c8098aa2822b006407486470a8a16b40f584c90229)) (q (ReplayFast.packedGroup 6 0x1b6c32f86b70076058c71783a31eea27444c689951c8624744ca898d02c60f843c4890514520cac4cf4a29871626344ca8933123a0bcc3c4890506520a1416981c30c5a28a40cd8e3c9c8716ec4998a611ea62412627c29906a5274635b86b50d0a197c35d86b9007638bc1d18f7502c61b6c36c8675071627444cb893507c20bcc7218949051a313c53089f3120d313e62789489c871aec35c8bae93a31adc35a86bb0d7200ec1d189d09c7b00fc10749d18d4a1d447ba89d09c5f1a9433a86a91ee20e8c1c58e2f1d3633ac3b44e2f9eea3a6c4d189831c57161c3c54e298e32128633684a10ce134d63648d349c370a646808369064210a41628fe106a5384e26684cb00d932d63ca8797196a05c401d4e1186222a122c9c3ab0b2538264e18ed49bef37dc4c24e0790f2236a330c6611c8d28166268a04955b2ab43cc8ec70b4600ea6fbcdf311d9379e1a785ef028601726eec2851ce1374e3ad8dc711aa3fea241c5cd162617fc2418e6a83073b340c14a5f899e297a6a6c2291a9936be1d483a7007536362828d8d0a01369e12381ba908f15144234ba18c8a2e826cfc98f0b0e25ea654c39d06992ebe1ce803a903f207c1bf831d05021ebc55e8a61029238ba57ecf310c522ebc3b8481f86fe0c743d78afd0f5e0dfc18e8ca9158a121440f814914c132a63d78ef515892bf614e8afd058602ec123805d090a2b1263ac8ed05fe24d2268c4d1099e01b2613c53d0a052f2e6d28782975f05c46544ba18b9a3aaa5bac8ed126a25e44b582ff15052cee0ea81a9835201c63248281041901be78c8f0880db01b4038806f00752ade52e8683131e2a264d08a7d8fb2256a52ec649050228663fe86b50baa1bec4e586208ffb1ad402c86870df611cc3fe49ab9d8a0e741ee486983b619244114523865a14cc3a741998f621efc476896b0a4606644c284bb0ac237cc48f804b16e9219636086bf0075215e2c889829077175435f87a918ea21d424f8fe51d9e2862411c5d51c21201646f88f9129a25745e4896e8ffb17546c247f3933e31cc4d045ed861a21aa167c18703c9014e02982cf104514ee62a803903b614ec50a816d05da10c42f647d98c7236aa3a1c5a30b4200ea379c67519211bc601780311752219a12ac78304aa1e1a373c32915111b7e3288d228d17173c34587770bfa14662408a7c89230edc01d43858f2e129c3cc42c98812236a11ec29906ea0d4c378805700b608f42be8acc812f1eac04b42b9870a17f204bc097022a0b2204bc3750ef21dec24284910532004c28c82b900ba38a404b8ea88a33015c0a6832485930dd43bc877b090a124414c8bcb047a0174164814d03120c92248c29906ea1de43bd8a4114ee1a840a18fcf035e1bc2236c7a7175e2ec41a1ce4500190d0631d847a84db11b426b41e995821abc248860e822f1a2c2e7883a8077003413688650ff900d61d282ee801f16144f8400d801e004400687b1007600ac08b8341147e1f6401a8f03013a21a45d084bb0ace1efc6f58e06806b409401d834103d2384c08188570e860044007800d006a03a44d587b10a3a404470343418e860044007800d006a03a44d581e91c2600ec0818857039a1cc4315864d204a20141a08ab71e050d0601d8011001e00343268805204a00ac08b8865013a2e8443484bb0ace2f3a01dc7430022003c006803501d226ac3d881e91c2600ec3ec83210b320d043269025100a14647818c0b0686390c36f451990ae18ac0e68e1f0e5a2ada1a0c7430022003c006803501d200ec51f87d881d3194c52e403b9c3e21940078011001a00ec3f980e9022e1bcc781859116761b9c28c8340967740940078011001a21a425d88651675296e3238b048de740940078011001a21a43f980e913560aac01a8c270de620145e48e07065a14cc7b546f3801e0044006803b0de51fce0078011001a21a43f981e91c2626ac17a82850f6200ec52d85190c8e20143a481a5065a2fdc7034a5b83d2384c70f838d13560bd4142872d14b507a63d88a4919ca191c6138743062a0bbc1d28a85146a07a2379c64d101a16ac3794d6f8b0a21e252dc9f310ad21960078011001a21a428f90248ffb1cec7a6862b05e60044007800d006a1d0c43288570c6a296c3fe486585e60044007800d006a1d0c4328d9f0ff92196008800f001a369c17e87d91ade2192697c7af1a5d36ae2958f4c91870a5c755480b81b203540f580368e4f188438c872711851bae375825d0d82202a6c6c4ff02de211a057c0af09b11f6e32582971e023c3c3ed43eb8b9a38246d540398a7610c40ed86450b9a209462a8e5700720a846658d8d17fd04261bf8695021108ee354814f0bb612041f5823b00b922f624c88bc9b37104c7154d97805624a44bf86b71069365645b802b119d35fe2c48585126a00ac4944b619b5610c42e6864316c2061c0ff880c9af318846b9c6a518e535c64d18587130535ae2c388529ac71cac27640959536025436f4d61893e2c7a6a7c9a31e8e22d2692c719099e134401c81d51b6d33764d1856b12d5320e2eb83e91c952dd62e284d6962b102420f4a81962a00ac3adc75b1502257258ecd9712652c5e6b989a290a725ec4c1867712fd136e3dd84db102f2564204898c817f02fc0a6877e8fcb16f4696475b95023372375c25d163916663238a3e8a33) (q (ReplayFast.packedGroup 6 0x127c19e85270eb63bfc23a45278d0a3a1223ac285194e149a16dc09d01be191c77f865304b21eac5048797094e169c36b86e102ca27641ef855f05e60cb4402847505b632da44ec0df0c8e096448a889d125625444c3899d131e02744b7887912c1267612c80df0c8e261c398865311fa0bd40e682d307160e34305893e91df037c323801891af2424478892511ae2f2449148958ee624a2424ccd1181d1f964c288fb11c224f44948e4f12f91dce4bd88fb12262384269895e8ddf244c25d890e856f242c154c587116900264858939127e23cc0048936848314dc12c809d13a50296052806c81bf090455e87ab01be2c320cac90b127624fc5eb894081cb3bfc630852681bf09043d580e50db6037c154879681bf096412086850d3a279406f80e5157a050c35487ab032a1f9451f86ef056d149e2f78716856f3334653875b056e2614293899c856f329c3ad82b70e2d1bbe1418c61069e0aa61e18748832b096412086850d3a279406f80e50abe1eac2f585991b8e368c3ad831507860cb4668860b032a0aa418a89091c0637ac49242a998c227c446c88e3026a239a0cac9111092257206fc24101ca1bbc36d8abd0292050c34e89e504b21a1434d86750f561d243a38a3f0a660c5467282790786182c63082a90ee622540ca887d01be3bcc234c6270c42064c0f241958bde31842348195121d11a63b38ca7144a25fc4be83e711f5037e44084691a3600ec0b984f901be352431048cd9bee25aa072cce501c922f677f87168f1300ec2d386c5142503963d580e5013a404c3a3419592c6312c4b040ff8286359c1a7819504590396120868504b203fc51f87ab0e921a7455e814913ca1aa434d86750fca0cb407246d59f9224b2072c81107ba1b546b687470a6e03946cf8587122625f43c488fa8dab1b547d140e587ba0e2c61f89ab0076343445e84b713d203942848497142a1bfa45ec2b71eea0a9c44e878b101e3ef4142892d07ee24923f2c7ab14910a9e40882b7194e1c5a07fc7ab149203fa06ec949050e247a01bc0dd006d03fe51f87ab0e921d1c1208abd0292050c34e89e504b21a14354855f0cea03fc1ee838b0a6e027415386a510ca0e7463085ef05521dcc44a87e51c56257a3f2c7e50976244c4bd88e109a623ea3f2c7e51b3e1e2a3f2c8bd123223bc3f2890c917b37b46f588e70fca236a3b9c77312d5225639688108553242449588f11c062ce449242a79f4601dc2198aeb0c4e17640f240ff8e8e142c3a4853301fe225438d871d05523c8c1538e4b00da10bc7d186a50d7a21946d18cd10b4a05cc1c58745056e1e2a44ac895002e175c38f83f31c95225613e88950e3217645ee806c912b1c7c6268e4a85531c6c154827d1b6e188413382be8bdf3b244a1876312fd146644a896a879b383c4bd43379b4a1e2a120c7ab0eee1de40a783370482017219bc7ab0e920f347e842598f56193434a82590e920f343bc42b38a321dda12cc6950c9a1eac3bb8fd1141906b613382590df1034e3d386a281430a5c03480db194236d2044c0730359019e477830511a60be46d482f3004a028447d80d311e6303c3d483a5011223e41f882e700cd02261d284e10926241461d80891369034e6d4839905e623bc18288d3053e21ac47c8517014223ec0128ae11db90286477830511a636a417980250056303c479829f0732028406982ea814300ac4838da9004a23bc60788f307320bcc18288d3053e21ac47c85890a2e2d446a38a0f069a048c09485ef0566240474490191c1a09fc10e803b10ca407419b88cd014222f437d4e898056241c5b988fe8bdf0e6414f85ef1a3a2b2447e8e0d172223fa706d01905d207841164d478056241c0128c0f11e60d5c1b78d4712090f4e37d83d30ded379e480867711f9351e3a88d8111ed2d4601589071b52009460788f30abe351c482875116a20094477802b181e23cc6d4829f0732379c179830511a621ac47c8a0f069a152c4488e0d090223dc64d862b0c0a3aec75382de9c1b36a401288ef0056303c4798399053e283c091855f120e0bcc18288d310d623e42c4851700ba09fc70683d69bcf12143548de69a8f1ebc6a342b38566104c80e4df98f4630ec6508dbf9cc21e5a658c2791bf126d641a86bd0d862c7c3e242c985922372191c32313692b860628c368ef72b843bd4bd197622f44658803a975b24446df85890056247a502c19114090dde2188bac8583005c2e99002817f0b0405f42b981a60ddc15c806c9cef05c42d34bbd8ca22ef26abc32106fe1de40a2c37f157a1a7437481451aad372e3bb8dcb0ef139ce2e981b8988f17346234e7185360a740364e6b8d8600ea733c0bd1ccd2bde1c58af69ccf0c3416246b387d2288205dc0bb00d91a8635086b282ef17346ec83eb101a10bc7d840f78b0e257a07ac7a71c5d02a618080f701ea05dc0544e61894e169a72ccced0585395e709871e9b8b0bec60c4cd38b9e1a0c6e24aaf88f2045e240811690132024635819506e30a9c036427d886a0dc4557421183b619246698ed502da2e647888d490bb2189c07080d306e200fc13e81bf0421395618b8f349c8b01ec4d14e438452173c2fe8e291ab622c22f8c8250c4a36dc7d885f09c7b1ae435d803a9c5f190c8098a429453384c23749d18d061a1433a86a50d761ae435a86d70db2) (ReplayFast.packedGroup 6 0x9be3268c8e80130024709871d063609bc1e2804084df14cc266831b19f109663d887be8487384c50e84f100f10026264809701ca3a6c26684cb1c261c64672826f09e200243268a21081a1cdc3128f750486244c48f89170b0e333c5b98a7f1231090e26480e50012103426587190c9a2884466826f09e2133439b86251eea339404b8ceb1d36384c25b824304b237ac47088e511b2161c5b98a7f11cd09664a589631272304447b8637170e25943418e42848710347ba824199ca303a004c26f09e633943d880e5102200245248315150a191c7cc8243199e303c49c88d9126e23cc5e4893e8013025c67284c919d6225412c84c919ca225404b8c9501ca33ac74d82410012352c24988f2848313246728097192a0394408826f09e23a6c26684cb1c261c6412082430c8e2bac58288590c4a0e7461c8cfc848313246728895012e039474d8e130c0e0904408426f99ca1ec4264809719d6039474d8e13148a1d1c3a58aa30c9a0bcc408889504de0024120c587048620447ba8a7f04821e0a137c89519d60966487890d19662452004cc950eda0d7400488d884870cfc4b1424190223ee43538fb711ae240426988e683f725ac4b187291fad07262d089fe832b1d7c4c140e581ca168c2d09029007503ee470895f122624a430b88fa81cb1e9c3cc83a9074e27fc01d40bf817e2592054c0a912c5037e2e9861c817f239c4bf8df3123102a6472897d1726245a04ec297053a3cc47254097813a03ec04b87ab017e02a447780df0c8e09644b0895f12c6243c2dd89390ec60a1c072844312ba1cbc38b40e5817e027449c80fb04b2258406f8653082e243c323896311ee252c4578833012e1eac522862b11ba0904180803d0b7607ec30685e91bea0d6c13784070f71027604b87ab0732090a04bc09d012e02fc06f865304b20d144b0894b11ee249444c895c812f025c04ec0df0c8e02fc4b1409781ca025c05f80df0ca609644b0894b11ee249446e8939182216ec39882fb1c662a644ae809d0391039605f80df0c8e194c31580e5129623dc4b188dd121e105c60883011831039605f825912c102fe07d80e501be191c05f80a911de1eac16a82c9068a0cb46d18dc7077a1ddc2af86d5032a1352164c25901be194c07d80bf11de22542b082c885ab03ec05f80e511de09646cf889c8593096406f80a901f603943298811017e23bc44a8b8f09ae0b242c3889c81f7037c32982590f56355a05fc7ab01be0c541de8777148a23bc323865301f6110c0448dcb08f211f405f87c509ee038c27c803b17b212a437083de817f096406f80a90f5603ec22180e50ca60c543238e81017e204447783bd1a0e3e643bb855f148a142c1c582d50d4a0cdc6cf84d705931024164841d129d0ef634d86e914ae099e4e483e081f723bc16d83150f56291407280df0b4a14dc13383bd01f603f406b8f13196200ec21c82d50d361ba452b83e088731eac18a8cb101be191c0728a450a1602a4477865304b2182c1ed83df14ae1bd437484790eee3b84254855f194e17bc3a28439002e079c6438ab909ae3b8c3fa43bd84ce0c5447780df0c8e194c3d583bd0eee372c16a847d0f8a09e47d543bd8f56291429b8abd0302037c37483150ca601043d58be519320f8216ac8ef0f561de43bb8dcb077a2daa133c7ab148a037c29b88ef01ca368c3238ccd0a160c5432982590d4a1b5c3708d070eee157c13384c50d7217bc3a282d518921f1216ac0fd05a9099e1348267196203f417744c58076035c1d187c481cb037c3238653013a40a407281458d1a20d442886c3163d039606f865304b21eac2c5832d01ca051444640e581be3c6c47787ab2052039401d86c30f2e0b6c500849f0a4e17bc262809d0c8e02a4263458b81be3c6c47787ab2052039401d86c30f2e0b6c500849f0a4e17bc262809d0c8e3bfc0548537191629e2072c09d01be191c78d80a911de1eac76c86d70d6e131444680e4898f318445e44c591de037c32382590f5616e465381550d0a1adc5a0866a883b37cc486424f849e013a1c8c4f30e3d0cf62b08cb2815323bc3ad8345067a12ec05480df11de1d6c04e86470ca6096444a80970fc90cf606f88ef04b211d432987ab067a355c20b433d81be194c32388ef100a02a460889250b1610743ad862b0f561efc6e2833c815323bc3d5875b08860cf406f8653083a162c01e8647100a096423a809d0a321c54383870d0c56291418a850b1d02022405f86ef05b60c0452981a5108622bc4af80f7098e131405481f7095a1c6c14f82a1038e24e411583910f161a944ee8fb681530c0401e81f7095a070c62c80a890871c5459c480592fa12ec4b1458b929e12ec4a5447592f612ec4b0441d91f612ec47b433d91ba12ec47042db80b6015c2be8c64817f3c4c14b8145017e32ba16acc4907bd0a9e4b88b8712e5071638884c1129e23ec4948e3312f9065612c80df0c8e23bc14282db1eea0a9c0ca86530c5607120cac1c91f3636941c6819483933f1c4b541c59eea0a140e288f71b76258a0e2cdc71eea0a147ac833d186a0bd44f98b1b05a60b544218953132e162c0c284e503920714065841c854f23bc06f86470ca6096468386850dd2222419682a6867b23d447c8be111fd0b6e04e88ef01be191c78d9029050a227412c82db075200ec3618a010932)))) (q (q (ReplayFast.packedGroup 6 0xf340038766879b21643ed831b00320f3418d874a879b1d9458b8fb918e626cc2c183cd0716196a3b3cde70eca261c58e81cd0ecd21664c380ef0eca1cc43948aed10b11d9e3b28b03065a1d9458187db130e262400c8767139a1e9458b8d9f16e51d9e4c38765160626243b38b8710b31d2c58b47db8a1614cc00c87da8e971e9400c8475130e1d2c285853302261f145f087f4909f00ac423c0190b3204546728c0f0039210e432803b04f21be241fc4310866038c0f580e0903f207c28247ef862e1fba06ac81f0a0a140406c80d5108d207e38c89b11c25203623e84b49017384c32486f50ea610c43b282f30fde2c7459a8b031fb639c405c80a502d2049c0b581250f3624fc58b8d9f11691d4e21884331015090e37a862b04860364432832f0c4e075478542438dea0bcc3b2862b0cea090c5818753162e1ea435e8e7c8487090c29985048ea71d9458e862b1fb61e043a985831b3e0f14284475385021cb437a89890ea619d43c38783116a0e2c352893f0e4e189c37d836909320764583803a8fdf036c7048ed508620302002cb8d130e18fc47e89890cf219ec45d883f10fe00943a887650b12146c2b887870f061f044ea838b0d561fbc0028cc9127e286c58e451b8eca2034000851b0b121cac3a886750f061a942d884ab157e18ac408c2810df5203628d848e86f70dec4c4867f06b10dee33d8677068d00061bd8de700022c0c3fa863f100a14947a645958b2a32223e2c9730cee25ba000c80d06f600043d885990f7e1fd4402801910a6159c2cc80191b8e1d6c3e2480d86f6379c179878b06062c0c3d885eb06f600046f3878b06062c0c3d888050fea1efc00c88530eb6159c406896f0a1e1f12406c6770812279c4b9480592ca19dc4b047f592aa19dc4a847db82263d523e2c4d7081225bc0898be1130d1ee63d885ea86f72b3c4c6890506f63dec4ac863d145625a23d5c3a1074600ea3a2c297180d1cde78c811e872303144bb8a93186d0dee4ac8001131a0dec3ec8b0286f71ec42cc8959132a00644b48c0b12ee132c43c4183981635bc4b940018e6e2c743a286f51bce0c043c5830716060bcc1c887ab00b60dec00081828f571d146f386f5060e2c0c1808737163a1ec417985eb0f160e447108ea3009d1e2e600891487230e8c3d885eb07223eca3a2c737163a0bcc48288eb06020c1c48e8b030b321ec4550874507460e460c1804f052e06ec751818d146a0e4407341838f620a5c1bd827f03062e0a3a2c8eb120a0c1c58187b106022474179874506f639323a2c737163a2414475830716060c0448e8a7b1c420bcc14b8ea314211cde39b890505f623aa39bcde705f61bd6473867711c51bbe3d486bd0dee12643c646e185fa2112351c7a90d7a1a8a167c6bd0c8231bc3d48761035a0b3a04dc09b02ce004a04dc09b02ce04ba36bc01d1e9a251236acb9905d11b3e322813c8ccf208c36686928a77192414083199b061bea014c7db00510b6618c853a803b0b6400e8647127228fc3d8800712161d3c5218c57065a0c5446c8ddd12410b6600e893705b214cc49d8667127e1a363d88e2e8ccf025c4a38b1512710b6646c89370a160b6230ecb6118bd0b6649c801d0c8e28fc48580b105b2137c5f983fd127e1034589861d124117be0c381b885b3025c6a2401d803a006449e8939012e251c2b389370976147c16c88d9009617ba30ec19b1bb918663d28e7a8193032449d45ef968a242a00ec01900390b6619689410e6a19346918a4d126e24ec16c8da310f224e22c5c58b0bdd185e4a384a900563542306c63b1e99182e14087a9074a2aec2f68adf02c23bda2f6c3a506220f622d4ca2306fa0c8a2cfc0a70149164e31d8ae48b1700ac7d3443f8bae17647f9443b887610fc26b45279ea22fe228ec5891ac513fe0158d9a89f3005c64144f79ce22cf2173c2cd05cd0f162648d2485430a841e24453824a114a279c2971ccd13c63958d3283a31cc40e844d580563dca151c29f0b25047e14b85ec81830a84060406d823e01b2092c12500d90386070806c816f02dc03640b9817201b2095c12b00d9028e051806c81830a8c036409f813e01b200ac015018104be00a812e8027004c09740e78026039a266c8eb120a2e244ac42e5852e13342f680db00d20edc1da8f3905ca3bf42d481e7198a01b2266c71d099a0e9417544cd81c6133406d8d5d074a3bbc3ce420b8356082a203c31d080d132e4c1858512ed09ae113826a801b1d0c5e1800c898f24cc48284c592ee23ac28e89588243048403644a98d9e357c4a34479882a3c7c50f4371909e0a96152837088872cc4592443986fe207c3bc41f3857239e20f4c631039a07cc30c860d03d21faa20ec39f07b505de0bb8dcd0be1035606a8d4887d710c46c643bd802e10c41f542538636036c129871d15a2384a129c31b0a66377c4d78433077a05c420e871b04a50ef65aa83bc883b14cc4d784331bbe05c41298a1505420a8c57e440786fa0f5a1decf3109fe332a1d3c5d70aaa05ec779835b90ca189a0dfc667037e016c50643459afe249a014c64b0632275c01f8029165a08fc0df433f8b32006204ec71b0536027219bca210316203206fc01701bd0cbe2188d5885ab0b5401580971eed0b5604b819485930cbc5c5429d8f322aac2cf83b3007506566ba81951335) (q (ReplayFast.packedGroup 6 0x247c19087b10bd606621e6c3cd081a17121fcc01d09522d3a1e6ccdd12d6256c476852d1f2a247c66e896b12b623b4296833f0a32135a1e2c16900250ef64f08d4c87570d341d683ab00750e9e2e68e2686f718040c38dd886872d8431141df8e32384c31086230866077a170c3211a45086610c801c8397190c1de40f38c86327a014c4af003216646728115003a00a43b28cdd03962d8a014c4af099200642998029067e10342b588f711ba243c180876519d6045407942d98d6a19b2014c2d900510a762f087351b2218b455b89968487090c63585570ab6127c01d4243825227e2118c05b0d3e1c0a0e5c72d181d06a60518ba482f325944738919153a24020a2c6470f620c540448144821b02e4563810c801b1e9411881c90019057638a8be0800b0a743b2824316061ec40d48005106a201400c88530ace0b8419087f50a3e0d0c4c4874b0dea28fc5b6862b1bce000401e815d095a05e41bd81cb03a207dc58e819b009d0d0e3b2824316062014002801910a6159c65942e18eca090c58182e1162e1e2c40280050032214c25d87b105aa06a4653842b003a034c118839f1ca21b0c05687890f8a2c7c0b5872f15aa2fbc58e42e1900a1d941218b03000a006442984bb0ace0a740d487f50a3e2f3c382429d8eca090c5818005053a2c5c00c8d6a853b1d94015885304862c0c3d88585015a1f120c1c7650056214c1218b030f6206a400283cd100a1fd433b81830dc9090e0d487f5171a36aa0d4c0050fb505ee0008fc4815b40a40e48342800b05ec3b282e1163a02b435e8b170d4a00145818a4b022a00720bdc76510a605ec37a8765000a2c0c3238a3f0f160b8458e82f7050a201423a80b10ace12ec5fb85e309b905ee3b280051606191c42987b1015a1af458b86a50a4613c43e240ad8eca001458187b10eca06a40028b030c8e19d437b84ab02f600740568765000a196c58140ad8eca2c5c37a8765000a2c0c3fa852d015a0454429421985ee2d4a0d4c765000a2c0c32386750f4a1bdc0d4817b003906a63d2829d093232d20bdc765000a2c0c3238859147e1e2a002c3f90fea1d940bd86bd162e08641708b1d0fb21cec7a68fdb000a0bcc00082ff0f8a090c405861f035105ee41f86750eca0fe40bd8b170f5239f4000873a82f71d941d3885307f21cec10c8075107e1d9433a800105021bec6c184b508fa0f140bd43a787f220fc3b286750e7600041408504843320fc33a87650432214c2b183a7162e12243e2851b0fe912262b8803b10ca19d441f83f90eca0e9c58b821910a60b842198aeb0c4e17640f28489113115c64328675107e0fe43b283a7162e086442982790a0b1bec244c4ab01590fe629587f4874f1ea4377884284331d9433a883f10ca0b840158b1704321f241fc87c50fea1684140853b0df61d940158b171e7e1fd42d0852b09920b8458e87c9071a219401287870b061cec17f86f50e4e10cc3a9803b096a140c46281d908fa0e9a1fcc765162e34fc58e4219805619d441f876505c22c7410c839b0076122428283f90f89141643284c911ae22342198aeb0aba189c2ec84951022079210cc675107e219417082190f1614143e284c9065e235c152834f1d8a0f4c6c1847d0ab514163b28b1d05f2227210cc02b0cea20fc432876505c22c7414c8369138a0d3409188d70f8a086424483f98fea1d9458b85891e7e009428d85710a09086601d85a704f208641fc86fb08fa017246bc865065e04ac2ec8aeb03d5141641a8d110a0920fe3b28649000218ac7e247c9928619dc49f42e18cea1d943fa88d705c21f2458b883f1bce000447189218c8e2e8a41fc64900360a0436b85d7198120d633e867913111f2646b883485c31d94170843101821f2441f8b1711df1e6c166872316f120fe170843101821f2441f80e305e2076c6f382eb0fea0c5406080e305d60bcc477483f8f920b8421880c10fea1d946eb82f105d220fc17986470c922c0c6bb8de691df1d9447147c99e2e0b82372c8590f151b5e32481db0c4d16863b2894685c3235c5da87f50eca0b8406d80e10dea175c197801b0c56191c0008c5d1605141612a837a85c3235c5da8e130fea19d43b285090a0a1eac1d28499162e0b847948de7000235dc58186470f621bda170c71b05c1141646b8bb51c2614243fa87650f92141401d85a3162e168438d86e50c42379c000864711c516863fa876511dd141646b8bb51c261424282876514c61e2c28587f50b422c5c36b88ef9e520bac6f38001062a238e6bb8b028daf1c6c372829f0c4218ac3238b030eea1b5a3e4c1e31a561f2246bc76511c62c0c46b87c50fea248447749479bce00046bb4921818210c46d5862b0c7e18e44e188fc91df1fd43b288e3160614ac43288d70f8a038c35e8b171e5234dc6f348e390ca235c3e280e30b321e2c42c801d053e0eb418a82ea91af1d9435e8b170d4a31f245ec8650ee2189a44ec5170e75001639d82f30009226614086750df618ac6d587f4912b0e9408f860a911b166c2cb803a90b30d74198858b1b022012427c32d1a451f6e4c3867713211d9e3d8865b865a17aa1dbc72b181d040e32387a513ee1af450b8a710dee0edc24c810288eb11d437a832d0cb511d64028647147e11d47af8deb0f1511d6383884f08e91d2e2cc83cc8cb71ee41e6c7350fb6) (ReplayFast.packedGroup 6 0x1734040807d1a7a233c35e846b0c4514160e0889f01f2231c181804500c6011c030804300be1f9c1a381a50c7637ea07cc0f909ff025c46540f98382227c03e807f09060b6432387b10a46225c4578b8f01f1120e17a83011146225c12982d9916622bc28682d88383070423ac599118d0706022804700be0184031804303820d261a381190c19070608c8b7116b2120a0dfc0050ed105460df88cb02a207041a48475118e135608c8f4c88eb0c8417084730e99112e1fe844a88e7142c467848b0b5e162401488b286930dec1a488c686f718fc45543498b320702171c8af05b315ac2d742479a4e026a0e0c1c1113e018c030805f008e010c022883d068e054412281c3104509160d2808100fa07d410fc63d115507062ea81ef1122087c0e0824705b107ce34181f2843f07bc4488151042e17ec2ea8fcb0ce1086e396808c837f05443d785d50d6a1a1433586f708e6295c697415182a204645b8417d8a3e22ba0a8c647118d03ae07585cf08e903ae0758349027a26840a8817d05c6263a0bec1ab1b6105460a8891f069204f44d0817d037e23b4182821b1f8906fe26a834909a230ac0a880eb082604f44d081bf12f2087c4c7829d14b203043d58eb0843f0d240be8db0837f05f41a4813d134206fc10dc29d0a0a263a0dfc4e1027a172a0bec349037e3fac22d84d509a230ac0a8891f01d6104c09e89a1050205f402b81b3048a0dec4c7803b053a36845838d931f8905f6075813d156e265c268891f0692135420989a100ba04840be821b11da213439d8fb501822b1c052421b827a2684298895a82fb04f44d080b709fe25aa0a8c0eb069204f44d08ab7152e265c4c7862d0a7103ae4838349027a26842b885d50d6a19b4075891f11223ffc31585ff1b2103ae2b885d506921ad4335845b0cda339c26a8413027a26847388ed301d609fc10f821b09a200ec0938da10c3605bc0b2888d014a0f5c05c830916e903ae2b885d506921ad433684d5082606fc09e89a11dae1a4c0758539017618ac6c881890bfd03ae35a85d51dae19ac22d8ed3082639c40a88ea509a204841628557014a0c7c18480eb0c51054602e8ed3023a05f40a84539827a14e44d04571827a268448389970c6a14e64268f4c8a330a5c73f44d5818611d64c7813d15110d26341898f027a2684171c29d09a906fe28c81bf0cea0b8c38e82a508c61da42af886085c706fc1a487190bb61774331866502560b8c2ad4349837e19d428c8349044e0e6c67b834c869306fc1a486870bc90d2629c84d1037e19d428c8765073a387c23085710ce60cec1a48475048515c64e881be8a7306fc1148539143e38f41ce901a8a73197c2308baf1aa906fe4b5813d037e268226ac4d51e9914664b587651d363cfc6af813d134214640dfc1bf0a37263c14e8ae4837f030c6d98539082606fc70f82a508b60e742f24519827a26842908683131e0a747a644ff8ff623b20dfc8b109fd03a619587b10502194c0748b6d042a061c0df45058b9e36c2278c88b109626ea24ac5cf13b5121e3278e7c8843127c6ad860288330cac68442bb86ba1d94198807b0a4e19d435a86670cd907ce2ea82d88333192473e4149852e01a4516886a818700ac0a480c312d6006461889a0829300ac0618149134230c44b54149805606642e686510832268c2cc855f09e104f66728198818700ac0f9891f0576030c7da8486818704f40f98149029a12541798b4b193a030c3c98e410f5504f60a4814d03e60bcc5a580c30f5607cc015891f057631541798149029a2d2c0618495027a1082061c0c3002a2b1c06082ea892b2d2c268413d805607cc48f82bb027a05240a684991592204209ec651027910860a4807507323db401581f3123e0aec62a814d0aba108423b849500ba09ec1124149805607cc48f82bb0292121e67289a08293052433a802b03e6247c7da830511da121c38c871b0ba2174c56380a51dba04844a48a771c89121e01581f3123e0aec39a86cf0d0619d420c8f7708eb121c4d14149805607cc48f82bb0abe11d46d881b313ca268c27889a10d9e05242fe44f1805604547e644758056173423a8019134111d62e985d10b9a1c6c38c802b03e6247c17987351f6a0c1409e88ed0572029417582ed024211d43028505029111d601581f3123e0aec17981b303fa080402e810707963f4215dc199120e0c0c4d041f385e600ac23a8c7b0ae206d40cc890713420bf418384f10a32146c49a88ed0d520aec24085fd0b9a07ca2b8cb9b05961aa46d84475805611d419f89a088eb053401587350ae206bc0db81b500ba241c2428481060e13c447684750bf915c60a682f30ae20b0c38d8ac91b6115c639a86a91b62173409e860509023b4a28dc02b1da6146617982c505960a5c0da893505fa241a0a4c2f300560aac18283031f6a23b4483848107fa00ac4d185810502053c0a483d70f563cf426480db0b2e36b45914505947a17d44f2802b12d610643508199120e247c4d08303186113c6320813c89bb192409e44898e3a26b470944758ba202e21e6d01918c60baa1bdc6bb0cda086c76b42199d36045425441a7854a1c7a0ccc19912b6025c10c86470b32268c48f819912b6069c79e85cd07fa0dec2f8421992f2265c00c8d1e8333096404b896b11da268c1e689350332086408a88cc8333))) (q (ReplayFast.packedGroup 6 0x224c016888b0062220c01982fd060e0c0c433885b10c6028408f8af710f500ce439802d0132222a017c873005a222c017885f0066219c17e81c0806721bc0198877005e217c0f8886303ea082443941f5805a222c1d281f4841300b472d888a83e300bc42f803310ee00b444580250062220c18182e70de1070672d886e805f21bc0e0802f10c600c44418873005a222c35e863910fe315451d886683830704439802d111614840178863006621dc0188883167e216c3f78e6510cd07060188649110500be43981c1005621ec25d802d111621bc292802f09ad0706015856110f500ce439802d111600940f8402f8062220c1fe840918a221fa016c86f005a21dc01780330a2a0704449802b10f613042c284e6838300b443b8515005e00cc28e402d8062220c3d88a7510de070443f802d0066217c31e82090a16100443942098f6221bc0e0887f0c7a082442d8a9f10c60c0460d42098062220c3d8886f038221fc12985331816219c431821f10be0bd4104421f8c964022104c63d183507060e0831510ce0704179820910c6087c449872d0de1087e10481c10062220c32185cd0d7a0d0a104c321038300c444181c1041221ec08a802b10e6025c447856b07f1082601888830c86293442d88730062220c6f981c18b32218a018c24506820704410834100621cc418a8866838321fc0188729112600ac43d88730ac232cc43740318062070410f887e8383070443b8341048a00c43158873005a00bc3a4874710de0bcc28585330c6e216c42f8bbd1bb6218a018c341048a00c401984e30b72170c2dd888710fe1a0c30786a50c9a334c37c87490412012c2fe85ff1f962244337435998160c3c027434995fe0d1e1f887428683222c5e0886e866f1adc5d88daf0f2d0b8e1b482991ca21d043a14215862e0a820fac30705fa07d2080c1b5063a0a043278e6d042a083416c8e8720022dbc01f810115b10b6618e864f036a0a0410a8e6d06fa288c2e88b9b017200fa122c7b111160914319886e848b1ec44458f4d0a5621ba10fc62f10dd07d642d811f10cd07c627081f08383070443d84c10e5e00bc019858509dd07c62888c34838300ac44985890e5e00bc01984ed0a2a21ba0a8c4d10242029208dc29703b63c241858f01173210fc16241199aa21d8c4c1411784520884092811b08b2017207cc0830d0a1ebc518809713161ddc520868b14ae193c23b81168107025c4ab8097162201fc4b384bb0812394c6a1407f812e260203ccfa3092e1bfa036c85712ed018e359860080c3371c4bb84cb126625a43998dc8808715cc6e040298052010c46388af003222dc2b08063115500a603688cb00c21e04014889b0086231c195847300f101b60218097118d018e03f8083137901864678043118e00a470b889a80bf0dbc69740478e32384c0c385fe808722ac2958042808b01b402e40438e7603e444f8305112e0be4451815111961ebc08c806300c2017c0238043010601142c18c3b119e16242c388b3116e22bc06d84c9161e14241a3841b088a22aa0a8c0f9113e0be44518305112e0bcc0a888cf0ea204642c488b3115e2bc42b58b4f114d046608c848a82a300a444d82810f021ea42f68d9506ae158c61440f98052226c08c815111460bfc44b88ab1e9a03e431c80bd06fa3a1c45d41bd8f520dfc4e48a4e82a305443c08d95023200a444d8895052e182c1d28df91196158c2d7417d807e2cb20a8c02911360bcc0a8889705fe228c0de817d119506f61408f1306fe1ebc1e883e107463c720bec11905c505464678029113622ac08c81511da62b8c31c80f9117606d41914151919e22ac08c805915c603e6014889b0c5618e431988bb117e2b241d3406f8d7e01ba045c29f1d81020614b837f1ec500a601488c700be018402280630086011c07c8b470c6a135203ec297011500a627f87b100be018402280630086011c07c8b4700fe00a444f807d115618dc7ac87bf112e22bc0588b0880fb017c030804500c6010c02380f9168e142c7d988a3039a227c17a808100fa22ac31b81f8805322ac0be804b00be018402280630086011c07c8b47068e16ec31887b111562bec54f88af005211b40028d2c8053142c01485ae81f303e40de88c681f3070444f81510ece225c07c8d0b0c8622ac2968dfb0336112c58940f9838203e438d81ef0c562e8c455863d117607c443e833683e3025c16c88ca838311d40dec37b1f8a054607c81bd113e054423a41bd81f2054446381bd0f5a120c46541bd81f2054446382f30bd5054618182fd113e0a5c45140f982a203e44638045008e017c030806300860d2207cc045008e017c0308063008605441a380f9033606f410f8dfa837b191c022804700be0184031804302a20d1c0de81f1048a166444f41bd85e6054407c819b03de020403e81f5038607042ec85d7037a2a6c27b80b9146a225c17d88a283830bcc3a6850b00fa020c312841b089222aa0a8c151118e070404b88cb08e632320e0c0971196190c03f80830f02323c6ca850b0ac616da0a8c8ab0c7e03e40cd8dfb0c8203e42e682f306060bf4183889f1146225c0db81af194217e44328b2b0d2e18841e985fd058a0fa405c40f9808a018c02380610086017c0a883590382227c07c88c70a0a232c1a088bb01f2231c1bd80f9118e070444f83030c82) (q (ReplayFast.packedGroup 6 0x106c52d424f80c2013c5a68245932a072c19f895912d20b246b888791a7225da0e5c33f03960912027c95912d2013c4bb850f05920cfc257404f809e241419f81cb1a720912027c061039626340f7804105ce066c7bd8297061e093c4bb8599009e2c841ac424f92d20b2419f824f097625644d1850f1d2216644ca42e7839626344ac863d05cd0cfe00c82c903960184672833f022a00744d18c9504a60edc4bb4061859224cc24684b10a66018408a8d4f0039018624684b1059214cc7a38977039626344ac8ce5120a18f44b4806110f2106c4ca85990c8e3dec58283408963072c4c689691266339448288eb09a6131a246c4b1091a0cb43d886470e9d131e48e84c58b3212c64b489590a3e25a41648019095f093c25d81cb131a25646758bce891b24cc4758969039626340038c8b120a134c48e447b891a10fc258442785922ba2204c4a305da05c43b841cb839610244ca864d081a33943d88933120a1d2419684c488131a340e5c64d19ca10242e68599084e10340e58a2103361822213c4090a663232204c64d1c920b2432688eb147e24744b4801919d637a403f43c79f2239e21e1c25f1739061e0c381e68593256407289770a2a00ac05684c1099632fc1e18e19123a03944bb87a514e20e2c30c82c91e9d0f0e1e387a50812285c5388aa71f160f0c686440981ca1e944ca874917460cb426343c792b203944bb8515005602b426084cb0c8e32fa122cceb048907263d286470d7a2a8c1e38a130392168c27a88bc878f1e9453843218b5e1e72171c07307660f3a14dc29b13590b8634b901e81f70aec3b280fb0f02368c00c81150b3200745d6835d0a4e1ec42068d31109103ee3d88583027a00ac17084af003a03ec0258c25175903ee09e802b057612bc07d42bb8b062a546d1813d003204542ea801d0f62166432386b510462eb4366869303e60aea0f4c141013502ae05580b303d10b863cc879507661b0c29140798502192403c8620843f0b4455a41ed875210da0e2c42d19bd060e0f68ee50d7619b20a2c3210f4e29a472882e3043e034a056c1451226093c3d2818311c20f1c4b680ad12fe365c35b8aa50f2d02b60a2891319ca23ec056897b012e260c2e2847a8307093c70e80ad12f6253c4af8409012e33ac65b896c828b025c4c1824f0f4a02b44bd859912fa253c0a288e1181600cc4af896d003a0fdc43c81830b062a520a2c24f05c2253c2cc897d19ca03bc1e3896d028a07142138928878f093c4a780ad12f6025c3d285c5066e257c4bf8853078d17160568ce511f625ec31e894e848f0c545428399048e283a127c95f00ff1cd403f824f12da260c056897b17be107a127c24f1252339405687b10f7e1dcc2cc8e1b0fc9093e2e285cb11c202b44bd8ce511f60c543dc894f12fa10245e4824f1225172e29987b10fed171639a896d129e01fc056897b0812107c4c140fb85aa06fa056c7b101f6193464780ad201a348a07dc73501f617144be40fb9302172c02580fa8b970cb441040fb930234c4206894f11f618dc49481cd027a03ec0cd8b8719a625fa2e2c9811a62190c5368a4917b60bcc196891312520a1447085cd12be38bc0e58a2103362fda2dbc8b5125116b62d682a48b5f01dc03985a68b4331346b2458988ee3a143cb4387829a0e1c16245658b9a15942ff45818d2619bc30a8a068ae7295c795457186561b7a29cc35504be0f3a296c0c101c239e2192c299143e39bc19243778c260dda294c5d50d9219ca1adc43306b5148e2d38b01007508fe4a6863712e1089602b8225047e288a248cced1ec90ed61da84908a3b2bac4328ce3007514462e7866a8a1b177433845058ba2174c05c43ad853e0eb401d44ff9a1a00ea27bc5d10e3d0eb61d683ce86e3266448c82f9125d0136026837108a513c6268812b0ab513be33d86790801139e4ba8c3d0b0a00ac4c044e39b52240c7d7893089ab06bc56d402d85620d8c016444b8fda258a0f4c44b080100a601484f0805b00b40f44397805a00a41cb448b805a00a44d2448380521f8202ac02d00a911d6014802d0ffd0d9e014836688e700b43f54235805208d2067c02d019d1096014842488d700b46f840b5805a00a405a4065805a0192156c02d00520ab2227c02d0f6d112e01687b2889300b401489b8888b00b401487d0887f00a401687cc809300a4024441d80522752200c0290f81071e01481c687f300a401687c287c338f46c243a7889e15021bdc36919510d0e5798de311f90d064c682e792d22b3c40b85e8848b260c4ac88eb12d212ec40b8bec843f05ac7304209925623c4696892283eb0dd4716877a83e33fd44a241c18bae17646ce41bb9cea3fca08cc1190c2d028673880a0805f1ea40e4802e831b063405c85d1037500ce3d4802b063e0da414c8a69073e00cc693817f025e004c050c0b9058902666a8876c80670da420e40318e6a269c39d402f9a7600ea016c02d111600bc42f803111061924019887f0fb221ba019c03111061734439802d111600cc42d8529005e217c3fd873b10c60bcc17f8098806700bc42f8873005a222c43785250e763d3431c803310fd02664618866806700c444185cd0c9200b4445801b10ce0be443181b50b51006e2e6864903b6006c57c8e5510c900be016888b005e18fc437402f90e600b44458c1d005e) (ReplayFast.packedGroup 6 0x5dc1bf862b015a260408d88fb0c7604244bd4099815a26040e489a90131096e0e480ad1ede2602017c7a9005e331c3a1402f8f5238fc01741c9857e096c129833b0cae02b44c081c9013105d631580ad1302253c31f863911f625ec16c8e87036a05d20e4c177059a072449e83410b161af44c2838d06b10d063d781770c5602b44c083c90c4e0d044bd81d90c7623ea1acc0ad178a26021a0c6270c42176421c81e483931ebc0e484048677096c20d894f068225f42e18e3111f6040419d894e868310c44a7825b015a26041a088fb05fa02b46368980868339c418e8ba1067725ec05689811522257a12dc2bf02ee0cec49480ad1302076c12d88fa867724a414b833b066a374431587ab06b605de056898112fa18b431a817712f50cee49480690676238219fc37f1a5d0cee05689810a5e3d3219ac3091d7d0c9670982291c510c860a0801285c716dc49e40f382d60b8a01ac0ad13020c8407989a9013202b44c0832101e626a439d832101e60bcc19288fb03b60e943d1803502de0862192c0ad13020c0c183891311c20e943d18219052e3282190cc690637260c00d830f815a093c4c040998132260a176c29f075607a60f4835484d30c4c14f83cc822f09a40b884a7007501161138221022e00ec22a845f00890b9e1cd8bae85470a0418e83d882ef040447d40998e76006e056898102ee23ec00d897b0c760a8a00dc01b05ce0d5c1b4895f0ad60262173c01b015a26040bb88fb05fa24a414b830711c20bcc3b28253058a0b0c27980a70a0a06bc248895f0142103c46a81498292036c39b811f1e2e384c6bd850882ef02b400d82f31302257c173897b036a0bb449482ff11c205dc0da80ad130214847a6862b0b510bb600d82e712f61d9467581b520020d5c66b809885cf02b44c082c9857e18e44a742bf815a2604151cae512bd09be0af8a0a803702b44c0891306060be418288fb11c202b44948981129e09844be87d90035098605689811782253a00dc01b12f5096e31f894e84b307a41a64253815a130c4c0424f89861cea123c97b0056263a122c329016e041a120c8650ec106b618e81ac80f31af42e68078847b24940368097126508666df8afe84130ecc1d8803b0d861a14500849f0cde0cec3bc41f598d21af453886d709460ed20e4c37505321dec0fa8fcf0286062411e41ad836a00fc53241778a0a2e6a0bac0bd0a0a288a0a2c3291a2503f61eb86ed07b503d641b838e817f17642eb80b9195502ee2e6864302ed01fe18a8399048e0bac174836d0136105415181e680db01fc3d2806d01fa02ec137864d0cb902ee07e80bf01ea3bfc03f806d1c3200ac05680bb194e00141048175028a00720bac755097626da0a2c07f028a01b205dc0fd01f601fc0368e190f4a03d40158765152a1adc3cb81710f12127c0ba86891a3a1a1c05d85a1146e0c940538dd281771c6c2ee85db1b4e02ec1dd4175952a127c3d286b70f2e19ac33785510bba08dc0a28e8281fb01fc3d2800d02ea2a5435b8bb10e861e5c12d826101fa0cd20bac06d00fe003400e8e1901ea02fc01580ad0eaa12ec0ba8ca7000a08241468cc3130e23fc696895282eb012c03640fd8cea3abc00e406d80fe0394036807f005602b42b580fd12de32cc4a640fd80da02fc07a80fb00fe00ac056875501fa05d45d3856b1966261a0bac953005602b425d895117ae248a07ecc93122d01b6036807f0c9a213a036c0bf01f603f403680fd00fe00ac6f980ac81fb237c07a88e501f6381a07ac64701ea07240d680bf00fe00ac05687550ad606fc01586c70baa05d407e862281eb06b407a807e8393385c03f41ad839201fa0bac02b0642188c0f282bf0ed5040e2e6861c81fb28143ef40f38e461d0a05fc0bf00fe15ac01580ad0eaa1da433a8102817f02fc07985371f6503ce7d9807f063603cc1ab83a50f4e0f641ed828104f203f442840f380fe00ac41380ac817f01fc3d2840d00fe2f4401580ad0eaa15ac0df40a98b9e1a0c5be407f8ad604f402a807f0e521c1c7d98ba3081a142c3238987179e254a03fc05519ca02a4607807e815304f402a8ba30c8e006405685871f66142c67287b1062a1d9410c856b0b6605d465880a9030e2b4c71040a980aa2e8c3238019015a2e045cb407f803a045405687b11702091a02ac0a9027a1cb402a807f022a007400c8599185902a602a884700fd015609e8587097614fc02a856b01e606b426b83fd1812012c030832d01522dcc05f41ad9b8e09645c740f380aa12ec2b58643138e19d407983fd09ae371c7248b8e80ab15ac12080ad035a3dd4122856b027a161c3b282190f06093c32b8d1104aa12ec3d8805512a2261c28f8c2f0f3e135c22483ff0f960e9a02acd110b0e095425d8cb3105e254c2dd879f088a01546e387bf171d093e4078cb31e9506b609e8765043215ac0d64245924632cc49541ad8f62191c63c81bf0cea339435a88230dee06b46c181e5031e19ba120c0190b32045400e842b027a242439682408397161c63941258baa35e2036c9111a822422030c7b11041013e092834e801313140278061001221a4122400980c2002414f81cb00da094c213400980c2072c18d824f008201b4004853301b621ac4d78ddf05da3e34652406d809e0cfc4b489590592268c4bb806d0e56143c43c8dc9132a))))) (q (q (q (ReplayFast.packedGroup 6 0xac2548011045217741de401d802e004423185db005612a4091812907c1006668e8412802300ac2548019001a13445b2855b05ce116c23182a50bc900364b4802b0952004400e800d05cd0076003802b09520a94268899f138a0d542f2891d044e11dc3fd855d11d62234563809712ed004601584a90bb6118c52f806d02de0b9c05f8010803300f400c80a70abe1c3426c89688033134401584a9003a00f44b4802b0952176c2318a5f00da0b9c00c80bf111a02ec4bb40bf844e3fc424283ee803300ac254806d05ce297c00c8355044e223205dc007133e0a6414f891d012f2ca44994019800e00f42688977005612a4386899f004a029452f806d05ce0d3c11d801880db00ac006404b800e25a44cf8977014e230201ec4d1005612a42ad845b08c60a947628242803b0a94052401989a2160c2a384e508362a3c2d680a4801b001c74d84a913463d444cf80771b66003400c8eb91edd006600389a31ea23a6c26e899f095201dc00684d108c215744d484a31b662634003899f160a2e444ca400d89a222343ea87570bb604aa004c6c50075001e003800d012e1ec42cc80091816006403680fb0eb63fea006c0bb022a001c0698833012e012c51f85990012112c4b0862b0032258c01e813d01ee1ca45608b7f01a6003400e84750f0d00f60038c8b005e14da003c0070f723234196853701ca025c004806d000e1ec4487813d007a2f6c4b0800d003a0d74143803f11ba03a420b88f706020ac201ec00d003a0c54195821b047900b612d8c68800f006401680bb017e142c5c780070832387401e40078a162e3c1968a5519d6002405d890f017e258c006801d018e11b409e8729000e303a063c00d003a0d7406980c6805b02ec48780bf01a6003400e802d012e0024675835d024a11b406341258176243c0928962805b02ec05f8963005a0a8201ec0bb001a07ea016c90f022a003400e812508da38742b8817911ba23dc31b803d060212b4206823d18221cc40e8802d03f207dc0d08472824b003400e813d0e52339404640bf92c602fc08ac0bb1295034e006801d0e6a1d8c3ae801b0056093a063c0050edd02fe6e3875b12ba36e45f040858056006a03fc71b017d01861c6881a805b0a3406382d6801b1cd403f823d005a01840068eff19ca02144b8897311f2073411f82a7049e034c3528be2810b025c004806d19ca23dc04b800900da01844b1807f047a025c004806d005a2594042894a8207062411c4055805633ec00d400d84c20184016807f012e0034004813d00aa3412067c637170d018603080bb80da0a82030c0bb019e025c004811519d604f407b807f0b3208f4396802d12ca0b54642896100c22b9c08140cf873e1e9c55640bb8b32252c03f87cf11ee00b44b2890f017625842de863d19460014150402d822a006c03f823d012e002403687550f9e23dc0678731024a258409f890f082e0a1417a8875005a04f2092c097001201b43e785cf0d0621d409e81250d4a19b41048221009606e46694125812e0024036807f019e08f4398811500361d5407b8782819f025c004806d0f9e045403f823d12c60aec09e872d01ee033c32181251ae6190c2ea8c5f1a420f0c72f8672819f045404b800900da258c15d813d01ee01fc11e872d00361d5453f8097001201b44b180cf05771b1c06940cf812e0024036896312c201fc3e7830f00e6079418c82bb022a23dc11e813f121e0bd41428417003633ac09e82b106c6033a18cc5d51c26069c35a8f2c861f025c004806d0f9e045400d875519d601fc1878c150fd10c3e2ea803b03ca191c41240cf92ba20cc4a58dc7061e0e4c1ca80ce861f1ccc3aa8786827f025c004806d0f9e045414c83691a02153c2148c4f069a0dec7f0813f025e0f1405c42e387861f7c1a842c9879e026c02b814117a50afe0c781e919f90a8604b800880ff04541508261053e24843d8807e8543025c08a8009003633ac3aa840d037d098604b800900da1f3a129c01d1289093e09e89a0841317745354003861a0a5c00184f31cb102b62e985cd0a0a2b1c18683c6806b1adc3d082090f2d006e18d826112fa094c01a896d04b6261415082bf059205c400d8039125222d4127893c8037094c15f82c904c225f401a896d04b602b44c0801b004a303c49e836f1c8e22443f342c984c225f4129803512da096c2d58433094e0f2215fc26112fa094c01a896d04b602b44c0801b122625ec3d782c90b560afc16dc2810c923432164c7af04c225f4129803512da096c4c282a102e20594164828119fe0f7c1b7831105c50b2605689810036244c15fcb4911f5096e71d8742806b094c130897d015a260400d891309c2145c2d2803504b5094e150826112fa02b44c0801b122631a44c28253061e0c0c47d826112fa20e40568981004a2f2c3528c55059225ea129c253015a260400d825b12250a86130897d0b0631a46d1830f04c225f400d8913015a260417982f906060c1449488fb11c2076c06d82a109fa384c78b850884b72d5c494424f85b61ebc1b7877b080a34bc4e4833301fd07263d7836f073e28243cb8e6119fe1b6c681417786de1e8c1cf8e510f2e198473041758f46141a04cc3190cd5006e05689810132260c00d824e8133026419f897e8133096c0568981039226a404c8177125205d43eb88e082ef) (ReplayFast.packedGroup 6 0x68600384e6832b001c0f84193800e309a014c0070051062600387e282f3001c55b4167800e1fca0a8c0070da505060038b02827f001c677413d800e33d2097c0070ca904960038fa88233001c7824115800e3e92089c0071f3d03ee003879081ef001c28940f5800e3bb2079c0071ec103ae00387f081d3001c59940e7800e14d2072c0071205034e003884a818f001c4cc40c3800e24c205fc007133d02ee0038956816f001c4ba40a3800e14f204dc00712cd025e003891a8123001c4744073800e264a036c007131501ae1078329007d013e19c83a114c6303a026c255090500d6003804e805713040488542804f001c01a8027009a264c015801b005e013e4ba84c109ce3a7c4ab40358d6e00d43d0868502aa277c1c0858914ad009e026802f1352009c015801b16f6013c0898585172225c2027c04d005e26a435b87a9004e00ac00d85631e9a18ac75d82811b11013601787a90d6e1e3441d8ed90b4d0116003893117aa25d2013c04d004e1adc34182090b9e19ac022802b073e1ea42438a6918660de4210404d8b9e1adc341866b004e360c12b862b0aa6173c35b86830cd600bc00389570056006c4ba84e70982013474f8992809b0f2432080f4807b00343b640278d061252008c011075e0a7c015802700e600f417881dd04be078c1a6835503520504097403d804e01dc00883af053e00ac00682ed04be088c035803d0e7e0134675804f037e004414f8b851e65013e179830b1799013600380110056006c4cf8b0319f500f6013802b00ee0ebc17682630135009e14f83af01460d3c1ab801100da0a7c01583af004e013415f806b05e600f40cb871f009e004405b8097007502de7618bcc81470a7c01583af004e013415f803d032e1c7c0c481670afe1b0c77387431899013e1d78b27062e3574773829f00560afc01e81970312013c04bc0e3189901b60038272809f1b0c2bf404d879e013c12c40279c220a7c1d782f1004e1c7c0c986a303cd009e003829f075e0bac17982f10022009c0f38cfd06ae2f341394027853e0ebc0158ccb079e028c026822d069a0504013404d875e332c14f802b00ae009e09780f30d7a3b9a008c027053e0ebc178801119fa22b412f8d19045a016c02b8237053e0ebc1788097040e167438c85d1009a00ec3618ee709321bea008c06d0021026e2d78ee6812f079c35e83c90c823b9c25187251d6d01b61ab800d00563852013c3af053e00ac01381e90699009e01383af053e00ac02782631dce16bc07084fb0ba20b7a027c3cf045a015c04d4027875e0a7c015803d0446009a01ececb012d009e0138ee7007a038c735403d800e009c77386bd1b8e3d8414f802b075e0afc03582f3018a1cec003802b003625d42738c42804f0a7c01583af057e01ac0b787430626039a008c007075e0a7c015801b133e009400880271dce00f404b8223031e1d0c1c882f0807b0ebc14f804f05e214e414f83af009e0bc40138ee70022266c015803d04be0d340a0812f0146001c4cf829f03ae24141d782f103c6265431a81c3004a16bc036841b17e101b6003829f075e0bac1798add133d00f614f83af009e009c77380110076128c24c806d069a05041e48ac9007901b60138ee7002200ec24c829f075e013c015822d1a32015c01e812f014611ba027c3af053e00ac16483af005601dc176825f00d60bcc036402780220ebc14f804f016e02ec01383ce817700ac04d8057028232ec45640b7875e0a7c77d82f0809f00441d7829f0056013c04bc34d06420d52027c01104c639aa008c3af005601d4039801102de059c1768ee71e5e0eb408181970db21b742ff4011875e0a7c17880111dce1c940b58b768023001c14f83af05e2070c4cf802513361a94008845303a6332c48289950c6a2f8a008c075053e005c07987a91e5d0036006819500563dda006c00d1d361adc0084019854a013a008c007001a006c3aa899f002200644c6404b8cda0114335403d85d60bc40f3820704061bea00ec0b7014900460068119003a173c33682271d3600f43a18010807b003474d8119073e30ca008c007001a006c3aa899f02323a6c00e85cf0cda0044335804514d22474113803d12660be4018403d873e0b3414f8ee7040a2a2c5bc8d60803b1a0c003800d00361d544c6899f00331f644ac4011801a04646aa800d1d360e7c08c400d805612a40068011054a04ac11485dd003219cc66a846105cd006601584a9007a0032008c02b0952003409480111c7a398a008c4cf08c6176c01584a9001a04a4091805d0022155471e89ee802300ac254800d0246152400c400d8056003400e8751049e133c23180970ab50036003802b09520a94025801110120d3c1a98d4d0442134412180bf00761f544d380bb001902fe268817102da15746f080a4817700ac25482a50022353426882430ea2093c04bc0c30a3625aa008c0110ea200ac075406d800e267c036873a8023012c01584a91d8a116c50f806d0021012e01584a9054a012c230866905ce0d52025c02b0952012c2ae855909a208a428686a91a99012e01584a9054a129c23c84d109e2157c08b8355044e223458f80a500961d44075401d803a01b6003899f0a4225a201ec1291c79003600e802b09520034095854d143d003601584a9003a0a9401e814f029a35340068150807b)) (q (ReplayFast.packedGroup 6 0x33e0c680e5018e01cc3c0811500060dec03681b7039a2dcc129809b097e034c2c684bd0b1e071c0ae8af501220e64067886d0b0612f425f84b7053e034c20d83e519d21fe462d844f012e0e3c0ce8bf6839b170c1cd41b781ca031c03980c3039a2e1c03980e50c6e02ea0c6c0c7000e1d640c680c70006026c1bd806d0f020454607830900e6170c3c081150eb20a5c09e8717096e280c163418d9382030a0a4c0bf0ad6135a08fc317075903c6164846e809b0a1412980110185012618682e480570124403868080071c2438a870f06f601b406380f101de026c0158253032a0a541468287012e000c05f856b009a020408f80b7034230dc0628abb0522093a08fc287012e1c2412f811f049e0e2c533408186a2026a026c0bf01360d44042824f0ad60a1c04b828d052a03bc38482830e1e200c1ad82af0066047c13282c9073e01a4650838b1dfa0d62019c7090e2a1c3c05b81a1009a13a2001c19504a60a1c04b80ad0626026c141837f1e2602040018c71014e06bc050840f029202dc6e3803305aa0c3c1858352806715845dd402b8056030c142809706f601b40788adb036e0c7c1b48283058a335c0c6867509aa02846ff840f0bfa03940638033051e093a015c0f106f601b40638675005602141278af5016e0e641898283202a01cc32082eb05760ae2015c675075e026c2b080f115ea371c0d080b7059a03bc38487150e1e0044127802b1b7a0a4612a82af054e120a147c62b0c820eaa078c09b01e2030c1428097032a19d41968acd06f601b41b48091076a0a3c1d98283005e11bc127800707610a3e1428097018e0dec148828f050601b4042824f08de01cc5b985830b1e1634464831b07260a6a1dac09b050a025c1b48091076a12241d943b5813602fc2b58b8f0e2a27f2196c09101e2030c14280970cea0ed415e809b065a0b241d943b581e2030c0ca8285012e0da433a83b5057a02fa1dac37b050a025c148828f050601b40638765065a0214127846f00e62dcc2c7858d11920e2c1c98c17053700a47f083e3053604aa1d9c0b703423502078c37b00da0ecc07883b482bb06845b940f1861202fc5c783b702ba0244384809b010e384c05b81a101e105765c7830918ee01cc080808702ba0b1e63b82c70a59057605b81a102ba02ea1dbc56b01350ed61d98097017e024438a8dfd01350ece33a83af04a60a1c04b830906fe1df42af809b171e3f7a1d8c7090e1e314a18ac12b062a13da1d7c7af1a050d361cc834d01161d041ec8cfd0bcd0eb6185805c8207313c635810287570f9c03943a78a16377c6e343a18f5e0dbc1bc8edb0efe1afc406437b8bc205041bd809a873f0bd4174803a87371d6438b437b8cea0e4425d856106f50e463d78384871f0bcc180886b01210e163bc87770616295a1bdce0101750de63d7819886e31d6451240af8ada02ba1adc0c501b620ac05b4359919201ca1a9c3211f82006a1a8c51f01750d1e0ca8716840b1b441e484a30f3504be1d28f0d074a04ba0bdc42f0791053e2ec85d7052e0c345638ed500fd04be0138079052e3c24477812f0b9a053a097c079004e1af4097879c829f0504002820502f504be7848297025e053c31085450e3e0fcc21a414f8c8200140a7412f852e0c341e68545025e18ac3208f4d02810ca61e181e50cda19cc00b8691093e0ca2177c025163105963d08347187501e63d48165012e243429587d917821cec48a891700f206a20b2c097005e26a47a6873b0c560594528419182d600ea0b2c0970b5e0bcc3d48165093a06a414081ed09fd05963d485af074a0d442d38b1f02ca0bbc17583df03220a0453881e686a30e943d4838484831dc4120407f8b9a01fa1a4c5d903c21b52132c06904ca047a0a4c017029103fe25d84da80af015c07f404b8412012a0fac7a103e909ce5658272815b174405641c9805e07221a0c53f0b550cee29f857c802714fc009432d8a7e15ea195c53f18990ca629f8464826314fc098401b8ab6006a190c55500350c6e2ab801a824f049c00d412b8256006a090c12100350c6622e801a862f15e400d411d823a006a091c123003504a6094801a862b152c00d430f88ae006a185c57700350bd62cd801a85db118400d42e98b2e006a16fc46300350b5e22d801a85ab134400d42c98992006a15fc765001a345201ec7650079052618681488577005c2b242a78e561652150c0770dd50a762b7847484330e9410c414f899a02fa07fc14f01fd08460608210803b384c00e40ab80b615ca00fc01f015509ce62a84428047008c24542698742354a056ce710159098e3d58268838b176c0e242618bae3cb212fc7a90691096e184874484b3175469a42578c8a2be2121c5d50d95045e18b8116847f1af43b0423d853a093a0bcc02702f108ee2e68698847334a405b42378f7a094a114ceeb04a5088e2fb80ba84373f6c036420f8be6026a103cfb5049d081675c80be8407364412741fb87d23ba2033c06701c9078e43281e2822f036c10a8e13022d07e6013801083ef156400d411783b63b54177871b018210c479681170a1107c62ae801a83d32f0448641e38c92076c36b872115660fd438d821083bb17442e980e083af00344998b630ed10076785801c83a30ba41848311181d023e45a80c2800f001c04741c3800e0dc20d4c00709c5) (q (ReplayFast.packedGroup 6 0x375440086fa82670cc435f8d6d0df60f5c2558d1681ab06a401c811d05f20bcc06a40fd823a0be40dc40ed8cd603b416b805c81bf083c0d4811d05f200e417980d5001a360448e40d5850201e448f87af11120adc1c240558f062eac2d8403980aa00e410d87d9044501560d4806b019619d405f8055035201ac06580bf0cea081c746820e816b0e4c1ca80b4819b03543a9850281970a0455e87af028901ae08e849d00d6025a031c0cd019600a201cc68303fa06a408e81fb05f201e448f849d004a06bc33a82f31bca0a043278695159224740c0820f0072018c1eb80fd0296242c085838d18062eb43a980d480c706043278079123e09040b6816902e2042c0a68c9101be0c6a01cc1a9023a06bc0fd849d05f201e40fe891f1bca1a5448e8ac902661a5c0e186ad0d560bfc10e803b02a6019401c8223041e14940d48281093a039c2b58b69038d00e655885cd1592193c352816d02e2039c393832f0e42018c1008038843b07ec0d4811d05f201e40fe891f1bca1a9456541fd83fa07ec08e82f900f2247c179849d07160e3448580fd959206041b680fc83fb04740fd82f900f2247c34a89e283f706bc08e81a905e6025c17b81fb040e1a5456480bf012219d40fe8181050219d4102cc1307ad07f6173807b04a507ee34a80bf010a19d467d41c782fe2c1c06c82491f1e05ca0dbcc1f04a5037e06f82d4828b0e0c0a241af823a1a5456486970d0606bc08c8207038600340d4864f050204740db849d05f2071c0eb81b98372088a0e3c181040e04741798911151a34fc1c5890b1d8a0f5a0dccbc1122d06de00682f3012e0bdc0488181036e05740eb8358836f0e2c1c683d71d8a094a0d7c675010a01e417c8cfb017d04760d480c3093a06bc140864f023a24d404287a903da002433a869519f624ca004c7a9050239f424d8008823b06a40d7864f050220a448481b7126606e408e86a50df607ec49681c703fe12d40a987fd07f2070a0e3c1b9035206bc3278281023a1a9437d849704e504760dc8223018606dc49981a9035e127417981c719b604720e3c0c3093a05fc0dc8223035e06a40fe81c703ff033c01d41fd836e24cc0d481af0c9e07ec49681d718fa08e20fdc2231782030a0e6c2ed0cd50476061800d0c9e0a041eb81cd068a04740e381d78b9a2baa0e6cb43018504760618583068a161c08e81c7978224b208ec2c90c9e1734462803b01b205cc2848129023a10c474c805d0822111a0dcc1b70cea075a0dbc1a9035e193c1408223018612743d78695031a126c0618dab1baa18cc2e6892c83671f6410d41af8436088c3ec80c2833b05fc432418d8f5e0a04705869b157a295c0a2418b85560c0c033415785ce0d3a0a4d01917fe0baa09fca2f04a504be43c809a820f005c2eb84311c260fea070c5cd0c821472055c28506e101ae17b8090806b046401780f4805727ac05b40158f521c6c2e885d3005e08641f881e70055000e001824f002a00d4001802f049d00d6042803500e500561bd806d0b9a000c1278675002a1904637823f0d7a0f2403584971ba901ae11286fb03fa17ba015c03705e100561bd806d0006093c33a82ab025e08ec2e6864118de08fc35e81af0fbe0794102825d1765000e1bd806d0cea02ac0018097002a00ac0d78c6e802b0dec0558003012e01b400a8675052e39c4023c5cd0c8213e42fe402b86f6026c0558003012e00ac33a806d0102173432085fd07fa28a45e380b6805719d42af856b017e0dfc3be400386f601b43c0802b04a602ac2e680c7000619040358aeb008e046428e829f027e038c6658e56808f02ac1bd806d0c8217340638003002a00ac129806b0136011c25b84bb034e21f444082f50a39011e03686410b9a01ac02385830b0e220416481a6808f026c3ac87830f0e095435580bb0a3e3d140238deb0b66055c032406b8f02026c3ac80b70342044c25c87830cb21c5a023c6750abe15ac7ad80be805700541bd806d0156026c3c080c701a60234089811900d6011c2b584710ada00aa035c2ab0b9a08cc33d80bf0fce190428e81b90bde062c6e8404781560dec036864106f601b40558675008e309405f40478b9a17f43d782b280730604122401586f601b43c080ab001619d404d80c701c2005405b81a11b8e12e403686750c8a17343ac85fd07fa05243c0800b15ce0de200ac38b019e19142e68aeb007200ec061838d04a601ac2ff8645008e075406785cd15d600ec140823b03fe080422984311b1a028c583817f01b20db400a810680d719142e68625086201ac0d5845280d70a040358070801719142e681130232095c0ed800b0a3903863ac80e102b9002e071800a82bb06843c340e1850201b433a86450b9a2bac64086a51765033e32285cd0d82076413b86270df607ec2fe40ab8cea0dec0368003019e06340ce80c700e6057416480e106de1df418b830b00ba06cc13880ab073e08745af81b70e360c541a741b78e3e180c1a58fcb03e103861bd806d0006033c0c680c7013601cc0ae82c9033a335c04b80bf036e030c14f839906220bac2ef8b2703ba038c070839f079e00ec18c8123085a0c8460283fa836f1d6406988c90f3e34441c9843f06ca13ba0cec37b00da000c067818d0136067405f856b020203ea0cec6750721063606380730b861e0408a83710135) (ReplayFast.packedGroup 6 0xa043d786fd1b0627b475a871b0bba34bc1348381045500d6188836f07320f4200bc0f90312005c0668073018600b405b809b0f5e068401a86a50332032c6a08090806b00b40d080f9018e1d643d78034819b00b407c80c70eb21ebc35381a1006b03340818034802f01b414087af03de0c440fe807301d601c421c821103c6005c1d18eb307b107f601680b701f2031c35389bf017500d60618035012d05f60d08878806b1d6405b8285176e026a016c02d050200d401781150c92045a016c28102fa00b434a864f1c1607ee3d78695141a11f47c1417d8f5e10e2016c02d03f600b40fe817d005e07fc102898f12b60cf44b54205805a03e45f5882d15c507fe065839083f72fac2a9417d805a00bc0fd817d049d07ee0fd8b8f005a07f45f58ae283fb329c03680bb0136000c611807283f700b407c8beb171e2b8a0c6c36f069905f648f895b11da14c44cb402d8c920a0408b8039035200b208fc92b055224fa02cc7af023d00b61408649022e07ec01687af012e093c04d80c70312030c142875902fa032c0c683791b06219438b84bb00b105f604d87af012237cc08fc3850d3a2af408f8b0c822f0c4408b817c83f71ebc35a8685033101863ae806083ef31a471d87a3010a1b1c2ea8ed906523f9401d413b863e060405e811080cb04ec03241eb8f560522095c12b03af1eac1e6412b8baa10a4250812b1b4d07561cc8e5c839b0b7c0f841c38e72019a0b8c0730b8600aa081cac506ea0a640b88abd1f9e050c08140cf83e6033c45041b98d6a1d820d7c56904d9038e16480f101c2030417a80e314dd06160c28960835320b439d419197d62b920c2c7d9129505ce5628a47023d05c61ba877882d33aec7bf41678bae09f20a9c81d11ed051659f88ec8253106c6e38d0e80370b5c00d805380a604a471e40c981922362095c85d0a5104762c2858712f103f631c895a81d329f44c740d5944e026a066c0c30f020464670825280d70bb41904063802e01dc228822c80b70014746824e80a7048c0a68d87025500e602d8dc701aa016c0d08053010a081c07a80390d4a018c07c800d0f05018e01c86a501aa016c0d08053010a081c07a8bfb038501660bf82810e022834373847d02e205a40fb403981aa02ec031805b0342014c042820701ea02dc01c811d035201640e1806b00e6001c21180cd09d901ae3ac800306f202fc5df809a80b3035401c81a900b201cc29d8b6680b3014c04280d50176016c0d0820701ea02dc01c806b023a06a4179860708460164315864f0436087c276406380b6371c0d480e901fa193c03140fd80a6021406a870b00b6068410380f515cd018e06a803903520a0437d8d8301d203f405d87110b72016c0d08053010a081c07a80b7023a0bcc33581c30b8617242e38073028a13a40c282d500c60c8400d824d09320642074c5b901aa00e40d4821b031216ec07480730a7619aa07ec55f0072014c042870b01aa016c0d0820701ea06a41408054819b0b44308405381aa016c0d4806b0072014c05f80f9038603343af80f5023a025c142802a819b02fc3d780f9050206242e1864f00e6311c0c6849b1f41014e02d80f50352047406a8097050a00e403587550012081c05b8dc700a5002614080270f5207b4004864f031200aa02dc02f01aa0bcc0d4806b0072033452e807301f202fc0068119040e025c069811d00b60164327821b0f3e15bc15f80fd1a221124711841c829b0b7c2ed866a81fb0e4c55440598502016437d405b81f21a9471e86b9149605fc06c825305ce016c0b981290b0e059a02dc58302cd01661408d8301fa016402d84b302a6094c52586a50299054e14082e7029a38f43718436829b19bc6c28ee50b9e11fc10640fd9b062834371866f1dca08342888814819b046410380d5007201ac0d482f302a606bc1d080bf019a053435288650d82072c06c839d073e03f20a6c2f3035201ac01c8153035e03341d080d5017e1924001820705021bec08282e704090416219814c819b1924140817f10ca066437d832f07aa0f2c15280cd093207ac1a0812b069d033632488650df6077c39380cd0866272c08281ff00b63a720d7c1a900d600e40a980d50006094c0dc8199033a06ba0dcc0970f5e01ec05f41af823a081c06a8253071a06a4035803902a619240e1875902320a040cc8701141a1b9c35288651b0611f40b881691c5607da0a9c20701aa047400381af02a506ce3d783bf1ada0ee43bf880d05b906be06a81a905020bcc0d78889017d06be10380d5000606ae1db8c7882db31f405b41539496094a0a2c1ab03aa0832099c27b06d6088412540fd825205ca06fc7e90baa082433582ed05be0b5c173803b1d8a006206ac11d05f204cc48580fd01be0d5c0d4803900d60bcc14080d505ce2c1c432803b03fe076413a881500e103560d480fd0c920a0408e82f9028a2eb4111852b01be0d5c01c82f30d7e1bec25580d519e20f5a06ac11d05f205144888079123e03540068ad6828b047417c8133121603f401c806b035205141ce82e708660a0432488650df6053624c87268297175436481cc828b088c29581a901fa037c1ab803900d6051458386491e9a2cdc0eb81fe828b0a040d44133844606cc07e811d05f206a403c891f01aa247410780df06ae0bcc14080390c9214842b581330b9a)))) (q (q (ReplayFast.packedGroup 6 0x2400680bf034202dc25c8b9f08561e1c12a82a7072d005e009803900ae026c03681510165004e0048057017e026c2b5806d0176147c0098a730109004e0048057013602ec28f80bf0ad6025c03680d3002601cc08a862f07ee00a4270801701860a145e784bf097a007c0114017801202fc1fb867f0b7618bc205851f0ad6034c0558045179e020c200809108d62bd40cf813e8027002402b824f0136054405f856b012e01b405981190186004c00b80599b16297200bc009001a06fc05f4015883e02da009c009013602fc022824f0176147c0a8806d01ca023431e8015002e094c02d8059096e12ec2ea86b5002502ce00480bb0a3e02fc2b58097083e02dc00780ab0e0e135a007c311001d02ae12780e5011a2f241298af50121008e004800d017e15ac3b68363008a008c03640838012003405f856b01de1db41ab835d04a60e6402fc26f141d016e004805b017d0166004800d049e02fc06981a1016e12e440c8dc3016a1e1a02bc18503520bcc01c8057122a25440c5800f1782261a02bc1a900720bcc02b818b0322003e007803f03b6078c1d18e5480af1f6448640538c921af43d482811f461bfc24c8794809b1ad406f401f816202cc33f867d083a007c3ee81cf17520b4c0ad80d0808f0024143804c80470ad425f802309bd011600683648053003405b84b9049e045403985bb173e0a9c022813d0972034c14282890516109401484eb080633642414045801a0942021c1231a3a014a016c003036d005e31e8015034a1c4c6f785c10b7e010c00f40158cfe2f9a009c0df034e0c9c16f8106801f0a043248b2e801b0034004c009001e009402b8016801f002408a802f01e5002600780f900b2003c0098045032a02ac016801506fe00243d786950efe311c0238b22808b017c016c00f01f2003c04d8015002600240168085146600bc25d8abd0342371c71c8044805b003c0c480c7049e1d64007809b0026005402c808309760d1a007c01506fe004c0048059005a1e04519802f188a2af44d48a811c72366406580c911f2003c46940c98012004c00a8059010600b4017837f188a28cc55e8e391b32032c4d480c9051a0354786838b0dc227d2065c9a911e22114495402d802a04240098015105a020c02c8009005a241c47882a911e500b601682fd108a032a041c33f0f5e040a016c92b0b26249200ac015005a03e4063402d810600b4042875f002a025c00980c3050a00240178695059e05c2041c0150012020c07b40ab819a031a041c02d00bf1ebc34a8d02805b005404d80970012004c061806d005a02143d184bb00be07dc19b817700e602dc5f4825280bf005403680970026030c14280c7039204d4129402d802a03e400a824f0136025c00980c3018e06240558058802b20b43d780830d2a340c004802d01061a540098039001200540ba8c4514ae0e0424088130bfa39cc3024015802a020c3d786951a060164004805f188e0ff45ad896a8197047c4c74083802600e400480831352032c06a8e3b18d23c3435e83a90b4e128c409846881ab3aec39e40cb802600e400480cb010626a400a4083802600e400480830a42054c4b04083805e004c01c8009019600560d9801380260a5c18487af02e620c415e8387090a0cea009c0150026016404b87af0d2a340c12982870106031c02b80cd80e6170c06a401580261ebc34a8d0300120054016c0791ad1005600980cd0f5e1a5401687af0d2a340c02c800900be0e940ba8c45002a295c240823106563032066c7af00261a54681800902ca35a400981650f5e1a54681800900ae017a041c7af001229040aa8aaf14ad017e0c5805f120e265c7b9846680bf1dd44798237128218d457140578d2a1ebc016c6410b9a0acc62340138f5e002400b802d00be020c1b7839910e20a7c0ea8af500b2057c40a8b8f03860ccc1ee827f045a065c67e8dd10afe004c02b8f5b0dd22bac0b4405f80be020e0168165002e00246b4818b0106032e4c789071ee62112041c775127e23cc11b860c806b142c5c783a7135e036c18984091b9d00b63d78035005a0dbc1cc8871053e07540c6831300a2057c178833307ba063c2f3402d802e26a43d78009005a0e9403c8a71031605a201ac017004e017c016c009181e242c49d893903162a0a00bc08300d90026016800901ea044c0fa80f28013002434a864f1c160a040fd4009805a00d400b8009016e25bc493891112ba32b44a64017837a058a004c0350f5e00b401c80091352005c0658c691e1a0b6c73b40cb97d61cf200bc02d001226a401a8039002e263c07e8f7e8013005c01a80cd01ba1304016824f0342031c04b80c30ebe0a146e380450196002206ec02d004e05e44b58997023a409a066c035002e1ebc0428173048e00e44b5824f18ce256a01ac017050200b4188814512f2005c016828106220514127898f01d6265c31680591e8213040668ca7006a25ac0f7895a806b00d42c584c101ba1c5a0a2c7af18760e946798218819b0a043d780f9067e009c066896b123e263c71e823d074610dc0a240178332005c3c0802d1352058c0d9c039091d058e14087af06fe0c7453082a318fe22240b18abd036507be1bf8a3881d70c44140864901d5066600b802d135232f4188828101d71ebc0758a570d363f443bb40eb8f5e099a066c685006a) (q (ReplayFast.packedGroup 6 0x190411d81ad036a0b641918ac8809f0a840f240499ebe18e4452404780120c2414b80370296075a01bc00906120a5c0a587ab04b60cd480c814900a2078401d82d5006e05bc0e6403d8012173473440398236002201acb8f0e7500be0248008805b002434185cf029a19ac738871f05aa3f2c5dc40198592173c00c401d8b06037200dc009061239b4056813b159212442fe840f0219005e00b89530c7e23fa00ccc410011004e2ba83610079003e3d581d0801b0aac004400b9c6a0062004c00d0016002401c800f00ce025c180809105e6004c320801b04a60a7c1318edd06921afc0bd8ac68037003404b80130036000c03d401b8012002c01c800f00590036004800b0072003c0c580790016002401c800f0316070c01282f3181e242c131808b1dba1afc0f08ac7085e0f2448687d9122900260058039001a009c0048079010a006c0c580628037002c01c82f30f520e940138009050217b41ef8103028e04b400d8d8f0f31006e14087a904be29440f685510b4d0036006801b034202dc039812f0175006e0b2800d00160c1400d88df11ca221446d401b801600344d48039003a006c4cb8aef12b5006e0c58305059a006c3e7802f0212020c05a80ab026a1ed2017c9a9005e25c44a98c9b083e10f45ca402f805e3d3200ec00b05e600e40c5801d001a039c01a86830b9e193c1408399013238f406b817f1caa043c10085fe806b0074005818b0c9e02a200dc115003626a47a68055100600bc4b889531e86264463e813d0d5611143e980930882210403285b4805f18cc4a6901512a9007600689a917f9006e04180b5110a02aa006c00b00720bcc006809700260074048830101ca0a040178e13008e006c14f87cf006a02c402f401b801a004c00e801b008f002c01c809701220c0407280bf008e08a4215809a803b004c0068097001600e400e80bf15ea124c129401d85e6093c08a8af5009e094c00e808c809f036c57a804f04a500360068164805f074c105400d80160034182802f11c9011e1cc8168805f002c1828bc111b500360b2800b022a00e457a80db001a004c179818b003a00bc0b180b4805f158c0178123128100be2b18c2502b9007610a8e130502193c06d839f0a1200bc3d584a5085a125c06086fb1592048400e402f842a384c06d839f0a1222a4140864f16ba22e421683210076215417081c6801b00e419c804f0316242a005c00b010a009c03c800d004a000c01780f500120202018caeb0f520332006c00b00f2004c0178031016e02140d0800d0d7a04a41e4400d810a009c063804700e6170c00640cd854204943a1879a805f00bc0054063817e000c0314031801600bc0184081817e018e12985631841017e3dd80be80ab250431989368047076410940178c6a18cc47a400b802e045400980250016008c02a80be8047005c08c8113022a038c009401b817e158c07d40178352008c0098017017e006c02ac02d0055006e05f8281003600ae0018cfa804706a405f809b049e004c00b8023005a00aa011c0bf0136004c011802a805b07cc448883c80471ad434180df019e20f200dc6410b9a1ad40af40178026006c60781a9049e026c05f80810056094c34185cf017e15ac039802d00aa008c05b8155002e31f202ac4bb0b0e037435280d080470b24021805506da3b1407682d70d76008a02ac2c900aa018a016c141059a00b42c380cd027a0e5c07e85b280ab055c13c839e803706a4127809b017e025c009808100be006c015c0031d19006e14080bf0c9e173c341802b01860a1402a801b0342055406e801787161a9400b40558b0e15ac02a401b8d06173c164806306ae3b14158801b0336120430240638592010c0ab8d4d05d20e7c0c182e70d7609aa015c683050202fc2b5864f0056068402a405f817e15ac07d402d8b9e1a0c1cc829f0086005c1aa84150d4a19a416a802d01b9005e02184150cda19ac076814d044e0bb41b6801680571a0c09985cf073200ac02f8b5d064a12840318ec482d30b24708802b00be2d740ee8ec5063210b420783fa80bf0e6457a805e82af010c0f882df05da0a940ab416583d2245a0b1cbc10155057e341809882bb2f0449b415b804e05120acc29d01990346335844d01a101ee03d80be80570a7c708826917fd00662ea8a0f05c618a412c82611e0e0b9c00c400d801a00aa02ac00d00a90556006815c802300345614009801200420a9c00d08f5051600681be800300240004141801a1e7a09fc00d054d04f6006825481ff002407f413580123f62096c0090711048e004812c823f00240a0411d80122a1a084c0091e8d041e0048f7c8207002474c40fd801a056207cc00d1c0903de0048e3681e700345cf40ef801a1c5a075c00d15190376006878281ab00343c240d1801a1502066c00d0f0d032e0048932817f002405f40c9801223aa05ac009132902ce00489a2815700244ac4083801225da02dc0091319015e0068768809b00343b7404580122412016c58303e100a6021834f18d60b9c1cf82ed03e1008e1cf81f0800b19d40268004803f19d450c8004802f006401d401380120034009803900ae02fc04d856b012e005c01381f90059005e004801300720b3402b80bf013615ac04b806d049e005c03981150176147c00f802301222bd407d4023801202fc2b58bf4803f) (ReplayFast.packedGroup 6 0x74036809b000e0b240068067192e031c35a800f0c52018c311400f800e1ad400e806700120f0c339866d05ae3474344804f00523a8c011400d800a000404d8085049e00e4003400980020014042824f00da026c0038009192e031c747803680130014000803b004a01b404d800700d23c8464b80c7008e34740958029005e008a003c0050002001c04280270055001e00380130002001400b809b0ace12ec198824f0b0e02ec28f81af1d1a209c2d981390091001e00080730026001c0008019049d001e00080050026093c08a8009000e072a004c0050002093c006868300ba004c04d85670976094c2c380bb0a3e1eec26b80a707fa019410b8009011e00047098253022a009401d805f0a5a013c22c81c50b02003a00cc001016e16442608e9f0175004e00080130032093a009c00100361a94009824f000a00040b6401b805a0032009c001049e004c00880188027000412780130033000c00081ab0009004e0008253001a093c00c80c314960034352802c801b001400b8001002601b412785630b0e006c198809b1d1a15bc413867f001a04dc07c401b802600041278073022a00140e5800104a6161c357800100da001400b815880270004002824f0026026c2b580010036010c008805b009602da00dc1450009004e0008073049e0454129801b0186000404d838d1006050406a86b1087e0004002806d0ade0004002801700da004c1af84008037001400b800104a601cc03685bb049e0454166809b0ad6007c07281a3003602dc6e381a1097203bc0798803027a0a5414982ad015e00ca00dc001000a007c04d856b028a00ec012801b00b201e43d580570f8e014a00fc001013601b403980bb07ee047c00f817d016d007e012826900f2006e35c806a802f00040694005817e000600285530002006c01f80450c7e02aa002c017000a007c6cc8034803f007c0108005800200fc002401f8002007c00b803b0082017c02681bb1509012e1c580ea8017175400f804b0412002a004cbb9001101a60a7800880cf01fc00440658d1e0022031c3770011017e28c800880bb0404004405b938a002202cc7370011015e12d800880ab02740044053812a0022006c00d06cd013e7698008809b021c0044049801a08d2020c373001100fe66b800880770c24004402f86fa0022014c0bd0011009614b800880470b2c004401f86d2002200ec31f0011005e004801b00020da414c8c71105a0c7c6ff82c509aa02e42078697188e005a00dc02100aa001600087cf0aa601245f58005028a05e43798a5c800b00042a98beb0092001402b401180120b241b482990051000600d8011004a06a40008d9905e6002403e87a90112021c02781e6803706a4012800101160044042856302b500060d48025003600740118525002200040338016803700940088001005e26a400d8016800300240128011010a06a4000801f1576031406d82ef0105000601281a9000200741a18ae4800300240088abb01b600940d4802714a200042d7878f00120044042807d052e158c01281a905e6061c161835700990096004801100a601ea011c8f505fa248a00ec9cf11ed00460048023002206a46cc804101020bcc03f801d1352039c09d8d7d0c560d0c01e8e6d159201746238b2b081e02e40508111033a0f4a011c08100a206a400e80110046009463a8077007315ac02c8144804b02040d482f300220074073802500a2008c4d4814500923d32012c0090502192452e8d1d017a0604203810b04862342011c0b3020e018a00ec0090352007404082f300461904736806480470074010c3430aa5007e02282fd0195007600481a900220074010808100a20bcc01c8e130502192401f801f0046028c03b805b0076017c40f89fb0049017e7098d9d03820faa02dc4330a02271c1cf402581462e3c7098193103e0e7c2188f0701fe05ac2cf402181960bfc064401d8102014407480090c9206a4179803900b6384c0128021003a39c202dc0d90ea63c2c4328d58804306a4179803900a2008402ac05b0fb202aa01ccb3b0011008600480510502192400f802103520bcc01c886500760cbc7d1824303b202e403882c503620f0411782748073384c0128039003b10c419785090d4a007201cc0090172029467d81268043002432480750d7e10cc57581051616077c19780210e4e1c6c37d8f0b0172029417480f7026100460408011007201544bc895b00be2afa02ac009010200440d482f300d2006c02a8c7715ee00243208e6d14c6027c1f683f31c4a311c1e481610db21b6c1ef40698102004401c89a900d100e600482970c92076c790828100de1b5c01c8cb902cd004604081a905e60234049807501c220b400882031e99004604081a905e6024c03a80e10021024e004829703d50046040808d03520bcc0088b8f00d30d0c7a6401180120a5c4358ca100d2036c1c581e10022384c2c18efc811b192414081168117011418380c880ef249417f88dc80d70b2403b82e905da07c4035811d028634747704081905a020400bc0171e990206004807b905a04045fe407980122ffc12d406780121904160804e80cb027451440638212004202fcf15120d013e02886410b9a1ea411f878f009d0156004864105820b5463b401b80120c2414b8051008219042e6801b03ae2bac07340518012))) (q (ReplayFast.packedGroup 2 0x4003800900a2190401e8675000607cc35a81b900161a4a006c00700120144320805501e1002600080bb00da026c19e8001000a026c2b58151001232dc05b40098002001400780a30122026c04280090186093c03682c9001a039417d8c97018e0044129819500c1003e00080050136054400a80050002) (q (ReplayFast.packedGroup 1 0xc41e480f5016e068409440038002001404d856b049e000c05b81130342371c25c813d027e372442081af0876054a001c001000a093c04d800d1922) (ReplayFast.packedGroup 0 0x2001c00486410b9a000c04286bd0f1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457822 : (runProg 6 (evenMask 217) (s2457822,get4 s2457822 0) p2457822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h48 h58 h64 h96 h100 h106 h112 h120 h122 h123 h125 h181
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s2457822 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,Z980,Z1698,(R Z2591 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3966,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u120 (R u96 Z1207 96) 120),(R u70 Z1949 70),(R Z2779 u56 56)⟩,⟨⟨Z564,Z4043,Z564,Z564⟩,Z1389,(R Z2217 u123 123),(R u120 Z2911 120)⟩,⟨⟨(R u96 Z777 96),Z4137,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1522 96),(R (R Z2381 u106 106) u112 112),Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3905,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1039,Z1752,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z411 65),Z3984,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1257 121),(R u71 Z2000 71),Z2797⟩,⟨⟨Z613,Z4063,Z613,Z613⟩,(R u96 Z1414 96),(R u48 Z2235 48),(R u57 Z3000 57)⟩,⟨⟨Z856,Z4166,Z856,Z856⟩,(R u96 Z1565 96),Z2425,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3926,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1097 70),Z1805,(R u120 Z2674 120)⟩,⟨⟨(R Z472 u106 106),Z4004,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1312,(R u57 Z2076 57),(R u120 Z2839 120)⟩,⟨⟨(R u70 Z667 70),Z4084,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1460,(R Z2297 u173 173),Z3095⟩,⟨Z897,(R u96 Z1617 96),(R u57 Z2497 57),Z3372⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3946,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1150 71),Z1892,Z2730⟩,⟨⟨Z516,Z4023,Z516,Z516⟩,Z1359,Z2170,(R u120 Z2892 120)⟩,⟨⟨(R u71 Z717 71),(R Z4116 u106 106),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1491,(R u48 Z2330 48),(R u57 Z3123 57)⟩,⟨Z939,(R u96 Z1639 96),Z2541,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,Z988,Z1707,(R Z2615 u179 179)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3970,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1225 57),Z1958,(R u120 Z2783 120)⟩,⟨⟨Z575,Z4048,Z575,Z575⟩,(R u96 Z1402 96),(R Z2222 u123 123),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z824 65),Z4148,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1532,(R u48 Z2388 48),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3909,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1048,Z1768,(R Z2646 u123 123)⟩,⟨⟨Z424,Z3988,Z424,Z424⟩,Z1263,Z2005,Z2819⟩,⟨⟨Z622,Z4068,Z622,Z622⟩,(R u96 Z1418 96),Z2239,(R u57 Z3010 57)⟩,⟨Z873,(R u96 Z1570 96),(R Z2431 u112 112),(R u120 (R u96 Z3299 96) 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3930,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R Z1824 u164 164),(R u120 Z2680 120)⟩,⟨⟨Z484,Z4010,Z484,Z484⟩,(R Z1320 u122 122),(R u121 Z2102 121),Z2844⟩,⟨⟨(R u70 Z674 70),Z4089,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2306,(R (R Z3100 u122 122) u123 123)⟩,⟨Z903,(R u96 Z1622 96),(R u57 Z2506 57),Z3378⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3950,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1156 71),(R Z1903 u69 69),Z2742⟩,⟨⟨Z524,Z4029,Z524,Z524⟩,(R Z1370 u123 123),(R Z2193 u171 171),(R u120 Z2898 120)⟩,⟨⟨(R u71 Z726 71),(R Z4121 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1508 96),(R u48 Z2340 48),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z948,(R u65 Z1670 65),(R (R Z2565 u58 58) u178 178),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1001,(R (R Z1741 u100 100) u106 106),(R Z2620 u179 179)⟩,⟨⟨(R u1 Z379 1),Z3976,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1232 57),(R u7 Z1976 7),Z2787⟩,⟨⟨Z579,Z4053,Z579,Z579⟩,(R u96 Z1406 96),Z2226,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z832 65),Z4153,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1550,Z2394,Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3916 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1056 u69 69),Z1786,Z2651⟩,⟨⟨Z437,(R Z3994 u106 106),Z437,Z437⟩,(R (R Z1291 u58 58) u154 154),(R Z2034 u56 56),Z2824⟩,⟨⟨(R Z630 u69 69),Z4074,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1428,Z2243,(R u57 Z3014 57)⟩,⟨Z882,Z1575,(R (R (R u48 Z2456 48) u64 64) u176 176),(R u120 (R u96 Z3308 96) 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3936,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1127 7),Z1879,Z2688⟩,⟨⟨Z496,Z4014,Z496,Z496⟩,Z1330,(R u121 Z2109 121),Z2849⟩,⟨⟨Z682,(R Z4106 u100 100),Z682,Z682⟩,(R Z1478 u125 125),Z2315,(R u57 Z3106 57)⟩,⟨Z916,(R u96 Z1626 96),(R u121 Z2522 121),Z3385⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3956 u100 100),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u96 Z1191 96),(R u6 Z1925 6),(R Z2751 u125 125)⟩,⟨⟨Z528,Z4033,Z528,Z528⟩,(R Z1374 u123 123),Z2198,(R u120 Z2902 120)⟩,⟨⟨(R u71 Z732 71),Z4126,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1512,(R u48 Z2345 48),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z960,(R u65 Z1679 65),Z2570,Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3901,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1032,(R (R Z1745 u100 100) u106 106),Z2632⟩,⟨⟨(R u65 Z403 65),Z3980,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1249 121),(R u71 Z1993 71),(R u120 Z2792 120)⟩,⟨⟨(R Z602 u5 5),Z4058,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1410,(R u48 Z2230 48),(R u121 Z2942 121)⟩,⟨⟨Z840,Z4159,Z840,Z840⟩,(R u96 Z1561 96),Z2420,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3920,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1089 70),(R Z1796 u100 100),Z2661⟩,⟨⟨Z450,Z3998,Z450,Z450⟩,(R (R Z1295 u58 58) u154 154),(R u57 Z2067 57),(R u120 Z2835 120)⟩,⟨⟨(R u6 Z647 6),(R Z4079 u106 106),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1455,(R (R Z2272 u106 106) u112 112),(R (R (R Z3074 u58 58) u64 64) u188 188)⟩,⟨Z892,Z1586,Z2488,Z3320⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3942,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1142 71),Z1884,Z2701⟩,⟨⟨Z507,Z4018,Z507,Z507⟩,Z1349,(R (R Z2140 u58 58) u170 170),(R u120 Z2887 120)⟩,⟨⟨(R u7 Z695 7),(R Z4111 u100 100),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1486,(R Z2326 u125 125),(R u57 Z3116 57)⟩,⟨Z931,(R u96 Z1635 96),(R u121 Z2529 121),Z3417⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3960,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u120 (R u96 Z1198 96) 120),(R u70 Z1941 70),Z2761⟩,⟨⟨(R Z553 u140 140),Z4038,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1379,Z2205,(R u120 Z2907 120)⟩,⟨⟨(R u48 Z752 48),Z4131,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1517,Z2365,(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z976 u148 148),(R u65 Z1685 65),Z2583,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,Z982,Z1701,(R Z2592 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3967,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1216,(R u70 Z1950 70),(R u120 Z2780 120)⟩,⟨⟨Z569,Z4045,Z569,Z569⟩,Z1390,(R Z2219 u123 123),(R u57 Z2919 57)⟩,⟨⟨(R Z787 u112 112),Z4138,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u96 Z1523 96),Z2382,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3906,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1041,Z1754,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z412 65),Z3985,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1258 121),(R u71 Z2002 71),Z2804⟩,⟨⟨Z616,(R Z4065 u100 100),Z616,Z616⟩,Z1415,(R u48 Z2236 48),(R u57 Z3001 57)⟩,⟨⟨Z858,Z4167,Z858,Z858⟩,(R u96 Z1566 96),Z2427,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3927,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1099 70),Z1806,Z2675⟩,⟨⟨(R Z473 u106 106),Z4005,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1317 u122 122),(R u57 Z2080 57),(R u120 Z2840 120)⟩,⟨⟨(R u70 Z668 70),Z4085,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1462,(R Z2299 u173 173),Z3097⟩,⟨Z898,(R u96 Z1618 96),(R u57 Z2499 57),Z3373⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3947,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1152 71),Z1895,Z2732⟩,⟨⟨Z519,Z4025,Z519,Z519⟩,Z1360,Z2181,(R u120 Z2893 120)⟩,⟨⟨(R u71 Z720 71),(R Z4117 u106 106),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1499,(R u48 Z2332 48),(R u57 Z3124 57)⟩,⟨Z942,Z1640,Z2560,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,Z998,Z1710,(R Z2616 u179 179)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3973,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1226 57),(R u7 Z1965 7),Z2784⟩,⟨⟨Z576,Z4049,Z576,Z576⟩,Z1403,Z2223,(R u57 Z2923 57)⟩,⟨⟨(R u65 Z826 65),Z4150,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1534,(R u48 Z2389 48),(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3910,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1051 u69 69),Z1769,Z2647⟩,⟨⟨Z431,(R Z3991 u100 100),Z431,Z431⟩,Z1269,Z2011,Z2820⟩,⟨⟨Z625,Z4070,Z625,Z625⟩,(R u96 Z1419 96),(R u48 Z2240 48),(R u57 Z3011 57)⟩,⟨Z875,Z1571,(R Z2432 u112 112),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3933,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1105,(R Z1825 u164 164),Z2682⟩,⟨⟨Z490,Z4011,Z490,Z490⟩,(R Z1321 u122 122),(R u121 Z2104 121),Z2845⟩,⟨⟨(R u70 Z676 70),(R (R Z4102 u100 100) u106 106),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1471,Z2309,(R (R Z3101 u122 122) u123 123)⟩,⟨Z905,(R u96 Z1623 96),Z2511,Z3380⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3951,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1158,Z1905,(R Z2747 u125 125)⟩,⟨⟨Z525,Z4030,Z525,Z525⟩,(R Z1371 u123 123),(R Z2194 u171 171),(R u120 Z2899 120)⟩,⟨⟨(R u71 Z727 71),(R Z4122 u106 106),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1509 96),(R u48 Z2341 48),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z949,(R u65 Z1673 65),(R (R Z2566 u58 58) u178 178),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3897,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,(R Z1742 u100 100),Z2623⟩,⟨⟨(R u1 Z383 1),Z3977,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1234 57),(R u7 Z1977 7),Z2788⟩,⟨⟨Z590,Z4054,Z590,Z590⟩,(R u96 Z1407 96),Z2227,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z834 65),Z4155,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1552,Z2399,Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3917 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1057,Z1789,Z2655⟩,⟨⟨Z440,Z3995,Z440,Z440⟩,(R (R Z1292 u58 58) u154 154),(R u120 Z2040 120),(R Z2829 u56 56)⟩,⟨⟨Z633,Z4075,Z633,Z633⟩,Z1431,Z2259,(R u57 Z3015 57)⟩,⟨Z884,Z1576,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3317⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3937,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1129 7),Z1880,(R u120 Z2691 120)⟩,⟨⟨Z503,Z4015,Z503,Z503⟩,(R Z1344 u155 155),(R Z2112 u106 106),Z2850⟩,⟨⟨Z686,(R Z4107 u100 100),Z686,Z686⟩,(R Z1479 u125 125),Z2317,(R u57 Z3110 57)⟩,⟨Z926,(R u96 Z1628 96),(R u121 Z2523 121),Z3386⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3957 u106 106),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u120 Z1193 120),(R u70 Z1935 70),(R Z2752 u125 125)⟩,⟨⟨Z532,Z4034,Z532,Z532⟩,Z1375,Z2200,(R u120 Z2903 120)⟩,⟨⟨Z735,Z4127,Z735,Z735⟩,Z1513,Z2346,Z3198⟩,⟨(R Z973 u148 148),(R u65 Z1681 65),Z2571,Z3613⟩⟩⟩,⟨⟨⟨⟨Z35,Z3902,Z35,Z35⟩,Z1034,Z1746,Z2633⟩,⟨⟨(R u65 Z405 65),Z3981,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1251 121),(R u71 Z1994 71),(R u120 Z2793 120)⟩,⟨⟨Z609,Z4060,Z609,Z609⟩,Z1411,Z2231,(R u121 Z2943 121)⟩,⟨⟨Z845,Z4160,Z845,Z845⟩,(R u96 Z1562 96),Z2421,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3921,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1091 70),Z1800,Z2662⟩,⟨⟨Z453,Z4001,Z453,Z453⟩,Z1300,(R u57 Z2070 57),(R u120 Z2836 120)⟩,⟨⟨(R u6 Z648 6),Z4080,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1456,(R (R Z2273 u100 100) u106 106),(R (R (R Z3075 u58 58) u64 64) u188 188)⟩,⟨Z894,(R u96 Z1614 96),(R u57 Z2490 57),Z3321⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3943,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1144 71),Z1886,Z2707⟩,⟨⟨Z510,(R Z4020 u100 100),Z510,Z510⟩,Z1350,(R (R Z2141 u58 58) u170 170),(R u120 Z2889 120)⟩,⟨⟨(R u7 Z703 7),(R Z4112 u100 100),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1487,(R Z2327 u125 125),(R u57 Z3117 57)⟩,⟨Z933,(R u96 Z1636 96),(R u121 Z2531 121),Z3422⟩⟩,⟨⟨⟨Z315,Z3961,Z315,Z315⟩,(R u96 Z1200 96),(R u70 Z1944 70),Z2762⟩,⟨⟨Z557,Z4039,Z557,Z557⟩,Z1383,Z2209,(R u120 Z2908 120)⟩,⟨⟨(R Z760 u32 32),Z4133,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1518 96),(R (R Z2376 u106 106) u112 112),(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z977 u148 148),Z1687,Z2586,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3773,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z984,Z1704,(R Z2593 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3968,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1220 57),(R u70 Z1951 70),(R u120 Z2781 120)⟩,⟨⟨Z571,Z4046,Z571,Z571⟩,Z1391,(R Z2220 u123 123),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z795 1),Z4139,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1525,(R u48 Z2383 48),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3907,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1043,Z1760,(R Z2644 u123 123)⟩,⟨⟨Z417,Z3986,Z417,Z417⟩,(R u121 Z1260 121),(R u71 Z2003 71),Z2806⟩,⟨⟨Z618,(R Z4066 u106 106),Z618,Z618⟩,Z1416,Z2237,(R u57 Z3002 57)⟩,⟨Z860,(R u96 Z1567 96),(R Z2429 u112 112),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3928,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1100 70),(R Z1820 u164 164),Z2677⟩,⟨⟨Z474,Z4006,Z474,Z474⟩,(R Z1318 u122 122),(R u57 Z2081 57),(R u120 Z2841 120)⟩,⟨⟨(R u70 Z670 70),Z4087,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1465,Z2303,Z3098⟩,⟨Z900,(R u96 Z1620 96),(R u57 Z2503 57),Z3375⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3948,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),(R Z1900 u69 69),Z2733⟩,⟨⟨Z521,Z4026,Z521,Z521⟩,Z1362,(R Z2191 u171 171),(R u120 Z2896 120)⟩,⟨⟨(R u71 Z721 71),(R Z4118 u106 106),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1500,(R u48 Z2333 48),Z3158⟩,⟨Z945,(R u1 Z1655 1),(R (R Z2562 u58 58) u178 178),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z999,Z1716,(R Z2618 u179 179)⟩,⟨⟨(R u1 Z373 1),Z3974,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1229 57),(R u7 Z1967 7),Z2785⟩,⟨⟨Z577,(R Z4051 u100 100),Z577,Z577⟩,Z1404,(R u48 Z2224 48),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z828 65),Z4151,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1547,(R u48 Z2390 48),Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3912,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1053 u69 69),Z1783,Z2649⟩,⟨⟨Z433,(R Z3992 u100 100),Z433,Z433⟩,Z1281,(R u48 Z2016 48),Z2821⟩,⟨⟨(R Z627 u69 69),Z4071,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1420 96),(R u48 Z2241 48),(R u57 Z3012 57)⟩,⟨Z878,Z1572,(R Z2433 u112 112),(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3934,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1110,Z1852,(R u120 Z2684 120)⟩,⟨⟨Z493,Z4012,Z493,Z493⟩,Z1322,(R u121 Z2106 121),Z2846⟩,⟨⟨(R u70 Z677 70),(R Z4103 u100 100),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1476 u125 125),Z2311,(R (R Z3102 u122 122) u123 123)⟩,⟨Z907,(R u96 Z1624 96),(R u121 Z2516 121),Z3382⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3952,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1163,(R u6 Z1918 6),(R Z2748 u125 125)⟩,⟨⟨Z526,Z4031,Z526,Z526⟩,(R Z1372 u123 123),(R Z2195 u171 171),(R u120 Z2900 120)⟩,⟨⟨(R u71 Z729 71),Z4123,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1510 96),(R u48 Z2342 48),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z950,(R u65 Z1675 65),(R (R Z2567 u58 58) u178 178),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1003,(R (R Z1743 u100 100) u106 106),Z2627⟩,⟨⟨(R u65 Z396 65),Z3978,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1235 57),(R u71 Z1988 71),(R u120 Z2790 120)⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,(R u96 Z1408 96),(R u48 Z2228 48),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z835 65),Z4156,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1553,Z2401,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3918 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1077 6),(R Z1794 u100 100),Z2656⟩,⟨⟨Z443,Z3996,Z443,Z443⟩,(R (R Z1293 u58 58) u154 154),(R (R Z2059 u100 100) u112 112),(R u120 Z2833 120)⟩,⟨⟨(R u6 Z635 6),Z4076,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1450 u157 157),(R (R (R Z2270 u100 100) u106 106) u112 112),Z3052⟩,⟨Z886,Z1578,(R (R (R u48 Z2460 48) u64 64) u176 176),Z3318⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3938,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1130 7),Z1881,(R Z2697 u100 100)⟩,⟨⟨Z504,Z4016,Z504,Z504⟩,(R Z1345 u155 155),Z2135,Z2858⟩,⟨⟨(R u7 Z691 7),(R Z4108 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1480 u125 125),(R Z2323 u125 125),(R u57 Z3111 57)⟩,⟨Z928,(R u96 Z1629 96),(R u121 Z2525 121),Z3388⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3958 u106 106),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1194 96),(R u70 Z1938 70),Z2753⟩,⟨⟨(R Z551 u140 140),(R Z4036 u100 100),(R Z551 u140 140),(R Z551 u140 140)⟩,Z1377,Z2201,(R u120 Z2904 120)⟩,⟨⟨Z739,Z4129,Z739,Z739⟩,Z1514,Z2348,Z3204⟩,⟨(R Z974 u148 148),(R u65 Z1682 65),Z2579,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3903,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1035,Z1748,Z2636⟩,⟨⟨(R u65 Z408 65),Z3982,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1252 121),(R u71 Z1997 71),(R u120 Z2794 120)⟩,⟨⟨Z610,Z4061,Z610,Z610⟩,(R u96 Z1412 96),Z2232,(R u121 Z2944 121)⟩,⟨⟨Z847,Z4161,Z847,Z847⟩,(R u96 Z1563 96),Z2422,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z161,Z3922,Z161,Z161⟩,(R u70 Z1093 70),Z1802,Z2663⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,Z1301,(R u57 Z2072 57),(R u120 Z2837 120)⟩,⟨⟨(R u70 Z661 70),Z4081,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,(R (R (R Z2275 u100 100) u106 106) u112 112),(R (R Z3076 u58 58) u188 188)⟩,⟨Z895,(R u96 Z1615 96),(R u57 Z2493 57),Z3327⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3944,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1146 71),Z1889,Z2727⟩,⟨⟨Z512,(R Z4021 u106 106),Z512,Z512⟩,Z1353,(R (R Z2142 u58 58) u170 170),(R u120 Z2890 120)⟩,⟨⟨(R u7 Z704 7),(R Z4113 u106 106),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1488,(R Z2328 u125 125),(R u57 Z3118 57)⟩,⟨Z935,(R u96 Z1637 96),(R u121 Z2532 121),Z3424⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3962,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u120 Z1202 120),(R u70 Z1946 70),Z2770⟩,⟨⟨Z560,Z4041,Z560,Z560⟩,Z1384,Z2211,(R u120 Z2909 120)⟩,⟨⟨(R u96 Z768 96),Z4134,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1519 96),(R (R Z2377 u106 106) u112 112),(R (R Z3209 u122 122) u125 125)⟩,⟨Z978,Z1693,(R Z2588 u122 122),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,Z986,Z1705,Z2594⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3969,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1223 57),Z1952,(R u120 Z2782 120)⟩,⟨⟨Z574,Z4047,Z574,Z574⟩,Z1395,(R Z2221 u123 123),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z821 65),Z4147,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,(R u48 Z2385 48),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3908,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1045,Z1763,(R Z2645 u123 123)⟩,⟨⟨Z421,Z3987,Z421,Z421⟩,(R u121 Z1261 121),(R u71 Z2004 71),Z2817⟩,⟨⟨Z619,Z4067,Z619,Z619⟩,Z1417,Z2238,(R u57 Z3003 57)⟩,⟨Z863,(R u96 Z1569 96),(R Z2430 u112 112),(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3929,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1102 70),(R Z1823 u164 164),(R u120 Z2678 120)⟩,⟨⟨Z480,Z4009,Z480,Z480⟩,(R Z1319 u122 122),(R u57 Z2083 57),Z2843⟩,⟨⟨(R u70 Z673 70),Z4088,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1466,Z2304,(R (R Z3099 u122 122) u123 123)⟩,⟨Z902,(R u96 Z1621 96),(R u57 Z2505 57),Z3376⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3949,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1155 71),(R Z1901 u69 69),Z2738⟩,⟨⟨Z522,Z4027,Z522,Z522⟩,Z1365,(R Z2192 u171 171),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z723 71),(R Z4120 u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1502 u32 32),Z2335,Z3178⟩,⟨Z947,(R u1 Z1656 1),(R (R Z2563 u58 58) u178 178),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1000,Z1725,(R Z2619 u179 179)⟩,⟨⟨(R u1 Z377 1),Z3975,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1231 57),(R u7 Z1968 7),Z2786⟩,⟨⟨Z578,(R Z4052 u106 106),Z578,Z578⟩,Z1405,Z2225,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z830 65),Z4152,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,(R u48 Z2392 48),Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3915 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1055 u69 69),Z1784,Z2650⟩,⟨⟨Z434,(R Z3993 u106 106),Z434,Z434⟩,Z1283,(R u48 Z2022 48),Z2823⟩,⟨⟨(R Z628 u69 69),Z4072,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1421,(R u48 Z2242 48),(R u57 Z3013 57)⟩,⟨Z880,Z1573,(R u48 Z2436 48),(R u120 (R u96 Z3305 96) 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3935,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1126 7),(R Z1875 u5 5),(R u120 Z2686 120)⟩,⟨⟨Z495,Z4013,Z495,Z495⟩,Z1328,(R u121 Z2107 121),Z2847⟩,⟨⟨(R u70 Z679 70),(R Z4104 u100 100),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1477 u125 125),Z2313,(R Z3104 u122 122)⟩,⟨Z913,(R u96 Z1625 96),(R u121 Z2519 121),Z3384⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3955 u100 100),(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1187 u32 32) u56 56),(R u6 Z1923 6),(R Z2750 u125 125)⟩,⟨⟨Z527,Z4032,Z527,Z527⟩,(R Z1373 u123 123),(R Z2196 u171 171),(R u120 Z2901 120)⟩,⟨⟨(R u71 Z730 71),Z4125,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1511 96),(R u48 Z2343 48),(R (R Z3183 u58 58) u190 190)⟩,⟨Z951,(R u65 Z1676 65),Z2568,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3900,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1027 u5 5),(R Z1744 u106 106),Z2630⟩,⟨⟨(R u65 Z399 65),Z3979,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1246 121),(R u71 Z1991 71),(R u120 Z2791 120)⟩,⟨⟨(R Z601 u5 5),Z4057,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1409,(R u48 Z2229 48),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u65 Z837 65),Z4157,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1555 u32 32),Z2419,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3919,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1086 70),(R Z1795 u100 100),Z2657⟩,⟨⟨Z448,Z3997,Z448,Z448⟩,(R (R Z1294 u58 58) u154 154),Z2064,(R u120 Z2834 120)⟩,⟨⟨(R u6 Z641 6),(R Z4078 u100 100),(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1453 u157 157),(R (R (R Z2271 u100 100) u106 106) u112 112),(R (R (R Z3073 u58 58) u64 64) u188 188)⟩,⟨Z889,Z1579,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3319⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3940,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1139 71),Z1883,Z2700⟩,⟨⟨Z506,Z4017,Z506,Z506⟩,(R Z1346 u155 155),(R (R Z2138 u58 58) u170 170),(R u120 Z2886 120)⟩,⟨⟨(R u7 Z694 7),(R Z4110 u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1481,(R Z2325 u125 125),(R u57 Z3112 57)⟩,⟨Z929,(R u96 Z1634 96),(R u121 Z2528 121),Z3390⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3959,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u120 Z1196 120),(R u70 Z1940 70),Z2758⟩,⟨⟨(R Z552 u140 140),(R Z4037 u106 106),(R Z552 u140 140),(R Z552 u140 140)⟩,Z1378,Z2203,(R u120 Z2906 120)⟩,⟨⟨(R u48 Z746 48),Z4130,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1516,Z2363,(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z975 u148 148),(R u65 Z1684 65),Z2580,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3904,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1037,Z1751,Z2639⟩,⟨⟨(R u65 Z409 65),Z3983,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1255 121),(R u71 Z1999 71),Z2796⟩,⟨⟨Z612,Z4062,Z612,Z612⟩,(R u96 Z1413 96),(R u48 Z2234 48),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z854,Z4165,Z854,Z854⟩,(R u96 Z1564 96),Z2424,Z3291⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3925,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1095 70),Z1804,Z2667⟩,⟨⟨(R Z469 u106 106),Z4003,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1307,(R u57 Z2074 57),(R u120 Z2838 120)⟩,⟨⟨(R u70 Z664 70),Z4083,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1459,Z2276,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩,⟨Z896,(R u96 Z1616 96),(R u57 Z2496 57),Z3328⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3945,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1148 71),Z1890,Z2729⟩,⟨⟨Z513,Z4022,Z513,Z513⟩,Z1354,(R (R Z2143 u58 58) u170 170),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z714 71),(R Z4114 u106 106),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,Z2329,(R u57 Z3122 57)⟩,⟨Z937,(R u96 Z1638 96),Z2537,Z3425⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3965,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u120 (R u96 Z1204 96) 120),(R u70 Z1947 70),Z2771⟩,⟨⟨Z563,Z4042,Z563,Z563⟩,Z1385,Z2214,(R u120 Z2910 120)⟩,⟨⟨(R u96 Z771 96),Z4135,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1520 96),(R (R Z2378 u106 106) u112 112),(R Z3210 u122 122)⟩,⟨Z979,Z1695,(R Z2589 u122 122),Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457822 ok2457822)
