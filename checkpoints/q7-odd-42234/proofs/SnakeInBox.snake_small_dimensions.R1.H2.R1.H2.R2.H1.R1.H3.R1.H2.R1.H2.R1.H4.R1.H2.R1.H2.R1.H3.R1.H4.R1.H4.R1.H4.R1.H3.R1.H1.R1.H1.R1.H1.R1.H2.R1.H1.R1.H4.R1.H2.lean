import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14093884496544365527102) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 12483338298) (lf 11611185315) (lf 11611185315)) (lf 56630151028807) (lf 52232909938767)) (node (node (lf 1695889) (lf 3211543) (lf 1695889) (lf 1695889)) (node (lf 1053944579064430763) (lf 14362001425) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 129207314768067) (lf 15637979301)) (node (node (lf 18143619751945) (lf 3408193) (lf 18143619751945) (lf 18143619751945)) (node (lf 103366442385556) (lf 117661971955796) (lf 103366442385556) (lf 103366442385556)) (lf 8855446076609906933904) (lf 109412288176132714901618730)) (node (node (lf 14832378013) (lf 3539297) (lf 14832378013) (lf 14832378013)) (lf 139100906021021) (lf 52233044189211) (lf 7584161841))) (node (node (node (lf 303109) (lf 141304224751857) (lf 303109) (lf 303109)) (node (lf 15503532199) (lf 16107217008) (lf 15503532199) (lf 15503532199)) (lf 7896134315035445444742) (lf 140202833862863)) (node (node (lf 1712273) (lf 3522847) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 17046683665) (lf 12684992677) (lf 12684992677)) (lf 14832738507) (lf 131407277777063)) (node (node (lf 119309428072601) (lf 3227975) (lf 119309428072601) (lf 119309428072601)) (node (lf 1515689) (lf 139652339056726) (lf 1515689) (lf 1515689)) (lf 1531274456545656852) (lf 1639378441600598060)) (node (node (lf 86441664369572614550798358) (lf 3375473) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866543) (lf 53332555817045) (lf 1007715))) (node (node (node (lf 40134926082057) (lf 3285391) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 13422362631) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 114912455614661) (lf 53332690051153)) (node (node (lf 46730922074131) (lf 3408169) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 109962437656616) (lf 11745452199) (lf 11745452199)) (lf 14027448523) (lf 66528037642281)) (node (node (lf 10404369013426366930962) (lf 3342673) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 67624059232283) (lf 136354877866086) (lf 67624059232283) (lf 67624059232283)) (lf 14564384967) (lf 69826438291535)) (node (node (lf 6509830175) (lf 3449251) (lf 6509830175) (lf 6509830175)) (lf 1441185969377509408) (lf 105180088500219139439820828) (lf 140754200232120))) (node (node (node (lf 1286289) (lf 3244301) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 16643981319) (lf 58827831877675) (lf 58827831877675)) (lf 8560262142083443753096) (lf 123709890961617)) (node (node (lf 10256524826167014998022) (lf 3227955) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132503030849705) (lf 126456320278586) (lf 132503030849705) (lf 132503030849705)) (lf 62127843418185) (lf 16712016073)) (node (node (lf 1946378261) (lf 3490139) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 123709622493385) (lf 131407411994799)) (node (node (lf 3422855203) (lf 3441023) (lf 3422855203) (lf 3422855203)) (lf 46734412128323) (lf 9298167940976811344076) (lf 1711436586065559612)))) (node (node (node (node (lf 548899) (lf 140203773386943) (lf 548899) (lf 548899)) (node (lf 1417381) (lf 14228168788) (lf 1417381) (lf 1417381)) (lf 98530627489893313900199942) (lf 69825364451359)) (node (node (lf 1433759) (lf 3375385) (lf 1433759) (lf 1433759)) (node (lf 368683) (lf 15033171985) (lf 368683) (lf 368683)) (lf 1679437) (lf 15570862244)) (node (node (lf 10330428900450345598996) (lf 3522881) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819161239) (lf 128657088397396) (lf 12819161239) (lf 12819161239)) (lf 1745043) (lf 130857655943338)) (node (node (lf 8117414157133615939732) (lf 3457383) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 12765696388745191309338) (lf 141303419363561))) (node (node (node (lf 1351813) (lf 1157564759124410608) (lf 1351813) (lf 1351813)) (node (lf 15503581351) (lf 16912523388) (lf 15503581351) (lf 15503581351)) (lf 1646665) (lf 122610245099679)) (node (node (lf 3422724115) (lf 3277089) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 109961363914776) (lf 4228259887) (lf 4228259887)) (lf 990906280989769924) (lf 130857454854310)) (node (node (lf 7969822186296669536392) (lf 3408201) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16711622825) (lf 131956025983066) (lf 16711622825) (lf 16711622825)) (lf 14832803989) (lf 62129856929871)) (node (node (lf 14966595743) (lf 3482023) (lf 14966595743) (lf 14966595743)) (lf 1144019321196232862) (lf 51133398294605) (lf 2039929))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222823) (lf 14362001415) (lf 101716705222823) (lf 101716705222823)) (lf 114912455614601) (lf 1585320401457348688)) (node (node (lf 10268876947) (lf 3522857) (lf 10268876947) (lf 10268876947)) (node (lf 16040452263) (lf 123156577386536) (lf 16040452263) (lf 16040452263)) (lf 13893198023) (lf 16712016103)) (node (node (lf 102814874558611) (lf 3473749) (lf 102814874558611) (lf 102814874558611)) (node (lf 32439015923739) (lf 136355146301546) (lf 32439015923739) (lf 32439015923739)) (lf 14430036119) (lf 110621361574202983892762670)) (node (node (lf 6509830169) (lf 3187075) (lf 6509830169) (lf 6509830169)) (lf 5033730115) (lf 139103322218715) (lf 8389615707))) (node (node (node (lf 1679517) (lf 3162383) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 17046683655) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 58829979607107) (lf 141302345441441)) (node (node (lf 10671562903) (lf 3211577) (lf 10671562903) (lf 10671562903)) (node (lf 1080961229026295952) (lf 138550948364346) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 101553901283135817486237712) (lf 136905372803241)) (node (node (lf 4093911069) (lf 3162463) (lf 4093911069) (lf 4093911069)) (lf 4094124077) (lf 119311307448473) (lf 140203773452463)) (node (node (lf 6644129827) (lf 57349) (lf 6644129827) (lf 6644129827)) (lf 13490495683) (lf 9298154428528259072156) (lf 140754468700348)))) (node (node (node (node (lf 1597575) (lf 1153061708313116862) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 14630821978) (lf 56628003282983) (lf 56628003282983)) (lf 127007083520195) (lf 105785658228184424664121374)) (node (node (lf 1187857) (lf 3490073) (lf 1187857) (lf 1187857)) (node (lf 4094009381) (lf 15704342545) (lf 4094009381) (lf 4094009381)) (lf 5436448837) (lf 61029808365639)) (node (node (lf 88520954929301) (lf 3457347) (lf 88520954929301) (lf 88520954929301)) (node (lf 104465954029718) (lf 139652204838996) (lf 104465954029718) (lf 104465954029718)) (lf 1794243) (lf 7584178253)) (node (node (lf 4228128799) (lf 3441003) (lf 4228128799) (lf 4228128799)) (lf 8523341871) (lf 14832853195) (lf 141303419314353))) (node (node (node (lf 188423) (lf 1157563659344281824) (lf 188423) (lf 188423)) (node (lf 57727649128487) (lf 1105937) (lf 57727649128487) (lf 57727649128487)) (lf 57729796874309) (lf 140202699579551)) (node (node (lf 10109040946669330530323) (lf 3227941) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 4228243495) (lf 123155503644696) (lf 4228243495) (lf 4228243495)) (lf 6376005711) (lf 1908841)) (node (node (lf 50029859676187) (lf 3539273) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622809) (lf 126458870415456) (lf 16711622809) (lf 16711622809)) (lf 990910679573102740) (lf 62129856897071)) (node (node (lf 12819095703) (lf 3391859) (lf 12819095703) (lf 12819095703)) (lf 4228325409) (lf 68725718605853) (lf 206716307046456))) (node (node (node (lf 368657) (lf 3547567) (lf 368657) (lf 368657)) (node (lf 128105521160357) (lf 15033171975) (lf 128105521160357) (lf 128105521160357)) (lf 128107132035269) (lf 1585320401457250336)) (node (node (lf 10537345173) (lf 3309867) (lf 10537345173) (lf 10537345173)) (node (lf 3288719401) (lf 136350717116456) (lf 3288719401) (lf 3288719401)) (lf 16040714439) (lf 132506789404873)) (node (node (lf 120409073901723) (lf 3408215) (lf 120409073901723) (lf 120409073901723)) (node (lf 94905178124558541550600218) (lf 138554572243056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 136903762043093) (lf 132507192090799)) (node (node (lf 123705863954585) (lf 3416479) (lf 123705863954585) (lf 123705863954585)) (lf 13356277955) (lf 139103053766813) (lf 8523833403))) (node (node (node (lf 385041) (lf 3293455) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 11274616849) (lf 129204227498147) (lf 129204227498147)) (lf 113813212455107) (lf 9445746397716005191840)) (node (node (lf 14429708439) (lf 3440955) (lf 14429708439) (lf 14429708439)) (node (lf 12685090981) (lf 119860189937736) (lf 12685090981) (lf 12685090981)) (lf 132505178595529) (lf 1925227)) (node (node (lf 6241624093) (lf 3318163) (lf 6241624093) (lf 6241624093)) (lf 68723570860061) (lf 136904298930329) (lf 9372026984762365821102)) (node (node (lf 11476983971) (lf 1187845) (lf 11476983971) (lf 11476983971)) (lf 13758963909) (lf 53332690034767) (lf 69827243663455)))) (node (node (node (node (lf 873787397950718084) (lf 141304359002337) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342766243) (lf 15436128358) (lf 11342766243) (lf 11342766243)) (lf 118211393151171) (lf 123710025195679)) (node (node (lf 663569) (lf 3277083) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 16643981329) (lf 11611234469) (lf 11611234469)) (lf 630853) (lf 13208337187768711561254)) (node (node (lf 101715631349911) (lf 3227973) (lf 101715631349911) (lf 101715631349911)) (node (lf 8120639529) (lf 128657222615126) (lf 8120639529) (lf 8120639529)) (lf 186923151433796) (lf 8389533773)) (node (node (lf 6375596059) (lf 3342701) (lf 6375596059) (lf 6375596059)) (lf 11732696719070832476190) (lf 14967070875) (lf 1085498367650955440))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582308) (lf 11274616839) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 99135754491495030974873608) (lf 9371954918371161129118)) (node (node (lf 10403111059) (lf 3227943) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 136349643374616) (lf 11879702699) (lf 11879702699)) (lf 7449731147) (lf 66527500755017)) (node (node (lf 50031738740763) (lf 3260747) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638710399019) (lf 138553498501216) (lf 34638710399019) (lf 34638710399019)) (lf 188022797295638) (lf 61030076833871)) (node (node (lf 1318945) (lf 3252619) (lf 1318945) (lf 1318945)) (lf 11806195463340117327904) (lf 68725987057741) (lf 141303956054201))) (node (node (node (lf 630789) (lf 3227913) (lf 630789) (lf 630789)) (node (lf 8560118009301034123400) (lf 15704342535) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7969930299079227113608) (lf 141302345490653)) (node (node (lf 1237015) (lf 3178801) (lf 1237015) (lf 1237015)) (node (lf 7583703085) (lf 116560715481146) (lf 7583703085) (lf 7583703085)) (lf 53331750412361) (lf 128108608430249)) (node (node (lf 981886983818403986) (lf 3539287) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916399583387) (lf 139654889193596) (lf 103916399583387) (lf 103916399583387)) (lf 123709622509721) (lf 140203907735759)) (node (node (lf 1008894837821472912) (lf 3539325) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1630403) (lf 139103322218701) (lf 2072701))) (node (node (node (lf 647215) (lf 3195157) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 13422362641) (lf 129205167055019) (lf 129205167055019)) (lf 129206375243971) (lf 7181492323)) (node (node (lf 13745439023113) (lf 3277119) (lf 13745439023113) (lf 13745439023113)) (node (lf 12617973924) (lf 131954818023496) (lf 12617973924) (lf 12617973924)) (lf 132506252353737) (lf 7181459531)) (node (node (lf 12684861595) (lf 3440993) (lf 12684861595) (lf 12684861595)) (lf 12685107373) (lf 9150593986187843240088) (lf 7584211049)) (node (node (lf 1315075282931302404) (lf 10201636888) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 1630279) (lf 69825498701911) (lf 1720444884832075838))))) (node (node (node (node (node (lf 286725) (lf 141304358887647) (lf 286725) (lf 286725)) (node (lf 1351843) (lf 13422362629) (lf 1351843) (lf 1351843)) (lf 56630687899719) (lf 69825364451415)) (node (node (lf 1302663) (lf 3227927) (lf 1302663) (lf 1302663)) (node (lf 1053944579064422562) (lf 14362484822) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 981897982156300482) (lf 1900740)) (node (node (lf 31338296188949) (lf 3440961) (lf 31338296188949) (lf 31338296188949)) (node (lf 12819308711) (lf 119860995244116) (lf 12819308711) (lf 12819308711)) (lf 1761493) (lf 131407411765419)) (node (node (lf 12684861589) (lf 3359079) (lf 12684861589) (lf 12684861589)) (lf 16980091053) (lf 12765696389844770185290) (lf 7583965233))) (node (node (node (lf 565253) (lf 141304224751841) (lf 565253) (lf 565253)) (node (lf 11745419427) (lf 16643981317) (lf 11745419427) (lf 11745419427)) (lf 8486430125394151096454) (lf 140202833862815)) (node (node (lf 1204243) (lf 3178785) (lf 1204243) (lf 1204243)) (node (lf 846773498580123812) (lf 17046839422) (lf 846773498580123812) (lf 846773498580123812)) (lf 14027432133) (lf 128108608413863)) (node (node (lf 6789122479188201341064) (lf 3260743) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515673) (lf 123159932829786) (lf 1515673) (lf 1515673)) (lf 14832836821) (lf 1957999)) (node (node (lf 10805829787) (lf 3408241) (lf 10805829787) (lf 10805829787)) (lf 140200551866527) (lf 53332555817037) (lf 1007667))) (node (node (node (lf 79790579942186610048679940) (lf 3293443) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824421) (lf 13422878792) (lf 97318121824421) (lf 97318121824421)) (lf 119310502125765) (lf 53332690051105)) (node (node (lf 46731190542357) (lf 3424553) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 116559507521576) (lf 12819226795) (lf 12819226795)) (lf 14027448519) (lf 62129453998121)) (node (node (lf 87421711769747) (lf 3375445) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576115755) (lf 138553901154406) (lf 34638576115755) (lf 34638576115755)) (lf 14564384919) (lf 69826438291503)) (node (node (lf 2214830105) (lf 3473785) (lf 2214830105) (lf 2214830105)) (lf 1441184869865881632) (lf 105181121531399715726917660) (lf 136904768684216))) (node (node (node (lf 1417361) (lf 3260685) (lf 1417361) (lf 1417361)) (node (lf 58827831894059) (lf 16644104312) (lf 58827831894059) (lf 58827831894059)) (lf 1663051) (lf 141302345474265)) (node (node (lf 10256777027746147745798) (lf 3277107) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 132503030833321) (lf 128655343566906) (lf 132503030833321) (lf 132503030833321)) (lf 62128917192781) (lf 16712016041)) (node (node (lf 4093878299) (lf 3178845) (lf 4093878299) (lf 4093878299)) (lf 103366643761306) (lf 136904298930389) (lf 140203773485263)) (node (node (lf 2886000675) (lf 3473791) (lf 2886000675) (lf 2886000675)) (lf 46734412161093) (lf 8265136760400524181660) (lf 141304224522429)))) (node (node (node (node (lf 9518817198302440767492) (lf 140754603065566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 14362001413) (lf 1368103) (lf 1368103)) (lf 98531217785703672605851654) (lf 69825364418639)) (node (node (lf 1695903) (lf 3408153) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 15033573472) (lf 3288703013) (lf 3288703013)) (lf 5436448843) (lf 1605796)) (node (node (lf 10330428896601853558792) (lf 3547567) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12752191654) (lf 131955623329876) (lf 12752191654) (lf 12752191654)) (lf 1794263) (lf 15772237994)) (node (node (lf 1302559) (lf 3506535) (lf 1302559) (lf 1302559)) (lf 4228341807) (lf 12765696389844702937114) (lf 132507192074449))) (node (node (node (lf 1613957) (lf 1157564759124410592) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 17046683653) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535120453701) (lf 140202699612367)) (node (node (lf 1812127763) (lf 3326241) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 116558433779736) (lf 7449485359) (lf 7449485359)) (lf 1695823) (lf 127558852591782)) (node (node (lf 7969822190145161576584) (lf 3424585) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622809) (lf 136354072559706) (lf 16711622809) (lf 16711622809)) (lf 14295802005) (lf 62129856929839)) (node (node (lf 10671579287) (lf 3506545) (lf 10671579287) (lf 10671579287)) (lf 4228358201) (lf 68725718605909) (lf 25233924200))) (node (node (node (lf 7379382255801213173892) (lf 3449251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 14362402902) (lf 128105521160359) (lf 128105521160359)) (lf 119310502125705) (lf 12986944728738600452128)) (node (node (lf 10537312403) (lf 3162411) (lf 10537312403) (lf 10537312403)) (node (lf 16040583343) (lf 126455112319016) (lf 16040583343) (lf 16040583343)) (lf 14966972619) (lf 15638257865)) (node (node (lf 120409073885339) (lf 3490133) (lf 120409073885339) (lf 120409073885339)) (node (lf 67623924883483) (lf 138554169589866) (lf 67623924883483) (lf 67623924883483)) (lf 122609976533143) (lf 132507192090855)) (node (node (lf 87046200935750735069642768) (lf 3219847) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 6644342851) (lf 123709890977949) (lf 8389615675))) (node (node (node (lf 1679533) (lf 3211535) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 17046757502) (lf 102816082665643) (lf 102816082665643)) (lf 12175256455500821782594) (lf 141302345375905)) (node (node (lf 14429659287) (lf 3326265) (lf 14429659287) (lf 14429659287)) (node (lf 3959840803) (lf 139650460008506) (lf 3959840803) (lf 3959840803)) (lf 101553901350691461298487312) (lf 132506789159081)) (node (node (lf 6241394717) (lf 3211615) (lf 6241394717) (lf 6241394717)) (lf 4094124061) (lf 136903762026649) (lf 9372026984762366017742)) (node (node (lf 87650737709102135901454371) (lf 1105925) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13758931139) (lf 9298167940976408625308) (lf 16980345020)))) (node (node (node (node (lf 1335443) (lf 140203706269886) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 15033171973) (lf 56628003266595) (lf 56628003266595)) (lf 118211393167559) (lf 123710025195735)) (node (node (lf 139273) (lf 3522841) (lf 139273) (lf 139273)) (node (lf 368677) (lf 15704662122) (lf 368677) (lf 368677)) (lf 6241787981) (lf 61029808136231)) (node (node (lf 84122774184073) (lf 3490115) (lf 84122774184073) (lf 84122774184073)) (node (lf 12752044182) (lf 119861129461846) (lf 12752044182) (lf 12752044182)) (lf 1794195) (lf 7584178221)) (node (node (lf 6375612447) (lf 3178861) (lf 6375612447) (lf 6375612447)) (lf 8523341855) (lf 14832853147) (lf 141303419117745))) (node (node (node (lf 319495) (lf 3162371) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 1187975) (lf 26940786647049) (lf 26940786647049)) (lf 44535120437257) (lf 9371954918371161194702)) (node (node (lf 10134659219) (lf 3309861) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 126454038577176) (lf 7449468967) (lf 7449468967)) (lf 7449747535) (lf 66528037642343)) (node (node (lf 50029725442067) (lf 3162443) (lf 50029725442067) (lf 50029725442067)) (node (lf 136901614182553) (lf 128657893703776) (lf 136901614182553) (lf 136901614182553)) (lf 1761367) (lf 69826572574799)) (node (node (lf 14966579351) (lf 3424627) (lf 14966579351) (lf 14966579351)) (lf 4228259873) (lf 53332555767885) (lf 206716307046456))) (node (node (node (lf 630801) (lf 3383707) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 15033491552) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128107668906181) (lf 1585320401323032608)) (node (node (lf 14295441557) (lf 3440943) (lf 14295441557) (lf 14295441557)) (node (lf 62125695688745) (lf 138549740404776) (lf 62125695688745) (lf 62125695688745)) (lf 16040845519) (lf 132506789404841)) (node (node (lf 120409073868947) (lf 3424599) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178115550791936065562) (lf 139654083887216) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 119311441764505) (lf 140203907735783)) (node (node (lf 123705863938201) (lf 3441021) (lf 123705863938201) (lf 123705863938201)) (lf 13624713411) (lf 123709890928845) (lf 8255266907))) (node (node (node (lf 647185) (lf 3326223) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 11275477032) (lf 129205167038635) (lf 129205167038635)) (lf 120410416455883) (lf 9445746397716005126304)) (node (node (lf 7895918115861830975622) (lf 3178813) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685090965) (lf 123158724870216) (lf 12685090965) (lf 12685090965)) (lf 132506252353743) (lf 7449960547)) (node (node (lf 85837127663781805736280084) (lf 3342687) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8389107757) (lf 136903761928345) (lf 9372026984762097385646)) (node (node (lf 93469629776035) (lf 1089553) (lf 93469629776035) (lf 93469629776035)) (lf 14295834821) (lf 69825498701915) (lf 69827243532351)))) (node (node (node (node (lf 1089541) (lf 141304358969585) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 15704342533) (lf 127004935774371) (lf 127004935774371)) (lf 127007486173379) (lf 123710025162959)) (node (node (lf 1187977) (lf 3490077) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 16644186232) (lf 12684992683) (lf 12684992683)) (lf 761933) (lf 13208364209916567142438)) (node (node (lf 119307280507017) (lf 3342661) (lf 119307280507017) (lf 119307280507017)) (node (lf 8120639513) (lf 131955757547606) (lf 8120639513) (lf 8120639513)) (lf 186923151433748) (lf 8389533741)) (node (node (lf 4228112407) (lf 3285391) (lf 4228112407) (lf 4228112407)) (lf 12819325103) (lf 14698504347) (lf 1153054011731607728))) (node (node (node (lf 1368199) (lf 3227907) (lf 1368199) (lf 1368199)) (node (lf 89464347790445215167578120) (lf 11275395112) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 12101532526851584983048) (lf 9371954918370892693662)) (node (node (lf 1237139) (lf 3260711) (lf 1237139) (lf 1237139)) (node (lf 11879702695) (lf 138548666662936) (lf 11879702695) (lf 11879702695)) (lf 6375989319) (lf 66527500754985)) (node (node (lf 50031738707987) (lf 3342667) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638710399003) (lf 139653010145376) (lf 34638710399003) (lf 34638710399003)) (lf 188022327394326) (lf 61030076833839)) (node (node (lf 2214846493) (lf 3375481) (lf 2214846493) (lf 2214846493)) (lf 1441185969646010416) (lf 68725987057693) (lf 136904835801273))) (node (node (node (lf 368669) (lf 3326217) (lf 368669) (lf 368669)) (node (lf 8560118009301034107016) (lf 15704580202) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8560226109437932765320) (lf 141302345490649)) (node (node (lf 47830433718291) (lf 3211569) (lf 47830433718291) (lf 47830433718291)) (node (lf 7583703081) (lf 117660227125306) (lf 7583703081) (lf 7583703081)) (lf 62127843434569) (lf 16712081641)) (node (node (lf 981886983952621714) (lf 3359067) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911211163) (lf 136903762043081) (lf 140203907735727)) (node (node (lf 1008894837687255184) (lf 3359103) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1663171) (lf 139103322218653) (lf 8389615709))) (node (node (node (lf 9961593105864873607174) (lf 3227925) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 13422960712) (lf 129205167022243) (lf 129205167022243)) (lf 129207314784459) (lf 6913024067)) (node (node (lf 31337759301653) (lf 3309887) (lf 31337759301653) (lf 31337759301653)) (node (lf 12617973908) (lf 136352864600136) (lf 12617973908) (lf 12617973908)) (lf 8265082710607389065360) (lf 7181459499)) (node (node (lf 14832345243) (lf 3473761) (lf 14832345243) (lf 14832345243)) (lf 12685107357) (lf 9150562459341049888920) (lf 7584211025)) (node (node (lf 11342749859) (lf 11274616837) (lf 11342749859) (lf 11342749859)) (lf 47833655337027) (lf 53332690001951) (lf 1720444884831944766))))) (node (node (node (node (node (lf 548869) (lf 141304358887615) (lf 548869) (lf 548869)) (node (lf 11611218085) (lf 13422862408) (lf 11611218085) (lf 11611218085)) (lf 56630687883331) (lf 52232909938719)) (node (node (lf 1433735) (lf 3277079) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 14630469649) (lf 1417261) (lf 1417261)) (lf 1053955576194228418) (lf 1900708)) (node (node (lf 84626873552489231146975240) (lf 3473729) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819308695) (lf 123159530176596) (lf 12819308695) (lf 12819308695)) (lf 1794261) (lf 15973834954)) (node (node (lf 14832345237) (lf 3408231) (lf 14832345237) (lf 14832345237)) (lf 16980091037) (lf 12765570287955624935450) (lf 62129454063665))) (node (node (node (lf 1122437) (lf 141304224686305) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 16644087928) (lf 127005338427555) (lf 127005338427555)) (lf 8486466154191170060422) (lf 122610245099727)) (node (node (lf 1543675923) (lf 3211553) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 92369177608216) (lf 1433647) (lf 1433647)) (lf 14832771277) (lf 131407143297191)) (node (node (lf 7969714099905612644488) (lf 3342663) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2039993) (lf 126458467762266) (lf 2039993) (lf 2039993)) (lf 14564368581) (lf 62129856929895)) (node (node (lf 10805829783) (lf 3441009) (lf 10805829783) (lf 10805829783)) (lf 17114325167) (lf 68725987057755) (lf 811059))) (node (node (node (lf 79791760605864921497911300) (lf 3326211) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 14227767303) (lf 101716168335525) (lf 101716168335525)) (lf 128106595147973) (lf 53332689952801)) (node (node (lf 10182728842672787832836) (lf 3457321) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16040452267) (lf 117659019165736) (lf 16040452267) (lf 16040452267)) (lf 14966989007) (lf 66527500509225)) (node (node (lf 102815008792731) (lf 3391829) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576115739) (lf 139653412798566) (lf 34638576115739) (lf 34638576115739)) (lf 122610110881943) (lf 110620845065368920025317422)) (node (node (lf 53328528777241) (lf 3506553) (lf 53328528777241) (lf 53328528777241)) (lf 1597507) (lf 123709890978005) (lf 8523849851))) (node (node (node (lf 1679505) (lf 3293453) (lf 1679505) (lf 1679505)) (node (lf 58827831861283) (lf 16912449543) (lf 58827831861283) (lf 58827831861283)) (lf 58829979623499) (lf 141302345474257)) (node (node (lf 10256777031044682629126) (lf 3309875) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 797232803100295312) (lf 131953878499386) (lf 797232803100295312) (lf 797232803100295312)) (lf 62128917192777) (lf 15638012073)) (node (node (lf 6241361947) (lf 3277149) (lf 6241361947) (lf 6241361947)) (lf 104466155389082) (lf 123709622493337) (lf 140203773485231)) (node (node (lf 3422871587) (lf 3506559) (lf 3422871587) (lf 3422871587)) (lf 11953832472922519257092) (lf 9298167940976811344028) (lf 17181941980)))) (node (node (node (node (lf 1204359) (lf 140754603065534) (lf 1204359) (lf 1204359)) (node (lf 25841275035683) (lf 14362386518) (lf 25841275035683) (lf 25841275035683)) (lf 98531217821735768159698950) (lf 69825364418591)) (node (node (lf 1695919) (lf 3424537) (lf 1695919) (lf 1695919)) (node (lf 4094042157) (lf 15435874321) (lf 4094042157) (lf 4094042157)) (lf 5167996997) (lf 15570862244)) (node (node (lf 10330428900450345598984) (lf 3359043) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12752191638) (lf 136353669906516) (lf 12752191638) (lf 12752191638)) (lf 1761475) (lf 130857655943338)) (node (node (lf 2214846491) (lf 3539303) (lf 2214846491) (lf 2214846491)) (lf 4228341791) (lf 14967087323) (lf 141303419363537))) (node (node (node (lf 1105927) (lf 1157564759124345056) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 17046741118) (lf 1384489) (lf 1384489)) (lf 57729259987013) (lf 140202699612319)) (node (node (lf 3422740499) (lf 3522851) (lf 3422740499) (lf 3422740499)) (node (lf 3154468903) (lf 117657945423896) (lf 3154468903) (lf 3154468903)) (lf 5436465227) (lf 1071984270166769830)) (node (node (lf 7969822190145161560200) (lf 3457353) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416524441) (lf 138553095848026) (lf 12416524441) (lf 12416524441)) (lf 119311307415701) (lf 69826572574823)) (node (node (lf 12819095707) (lf 3539313) (lf 12819095707) (lf 12819095707)) (lf 4228358193) (lf 51133398294557) (lf 206716307046456))) (node (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 14630469639) (lf 128104447402121) (lf 128104447402121)) (lf 128106595147913) (lf 1585320401457348640)) (node (node (lf 117108525670547) (lf 3195179) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 128654135607336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16040714443) (lf 15638257833)) (node (node (lf 102815008776339) (lf 3539285) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550665770) (lf 139653681234026) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 999917878962077846) (lf 140203907735787)) (node (node (lf 88521357631641) (lf 3375485) (lf 88521357631641) (lf 88521357631641)) (lf 5033746499) (lf 139103053766869) (lf 8523833451))) (node (node (node (lf 918828892453732484) (lf 3244303) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361732267) (lf 10200743953) (lf 129204361732267) (lf 129204361732267)) (lf 12175328513094859710530) (lf 9445746397716005191888)) (node (node (lf 10671546515) (lf 3359035) (lf 10671546515) (lf 10671546515)) (node (lf 3959840787) (lf 116561655005256) (lf 3959840787) (lf 3959840787)) (lf 123709085573325) (lf 136904835670185)) (node (node (lf 4093878293) (lf 3244383) (lf 4093878293) (lf 4093878293)) (lf 8389107771) (lf 136904298930377) (lf 9372026984762366017710)) (node (node (lf 11208532131) (lf 1089543) (lf 11208532131) (lf 11208532131)) (lf 14295802051) (lf 1826911) (lf 140754468700348)))) (node (node (node (node (lf 1597587) (lf 141304359002361) (lf 1597587) (lf 1597587)) (node (lf 10846892702916925472774) (lf 15033475168) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 127007486189767) (lf 123710025195727)) (node (node (lf 270353) (lf 3162395) (lf 270353) (lf 270353)) (node (lf 499757) (lf 16107044881) (lf 499757) (lf 499757)) (lf 663629) (lf 13208364209916567371846)) (node (node (lf 101715094462613) (lf 3178821) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (lf 981902380739608722) (lf 8389484621)) (node (node (lf 2080595991) (lf 3195245) (lf 2080595991) (lf 2080595991)) (lf 69823216705583) (lf 121510733373595) (lf 1153054011731804368))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 57727649128457) (lf 10200743943) (lf 57727649128457) (lf 57727649128457)) (lf 12101532530700077023300) (lf 8265145767599913156766)) (node (node (lf 10403094675) (lf 3162407) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 128653061865496) (lf 7449600047) (lf 7449600047)) (lf 5302214727) (lf 62129454243913)) (node (node (lf 50031738724379) (lf 3195211) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 131956428636256) (lf 1531963) (lf 1531963)) (lf 52232641372183) (lf 69826572574767)) (node (node (lf 14966841503) (lf 3473779) (lf 14966841503) (lf 14966841503)) (lf 4094107681) (lf 68725987057749) (lf 141303956185305))) (node (node (node (lf 237573) (lf 3178761) (lf 237573) (lf 237573)) (node (lf 8560118009301034123428) (lf 15435874311) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 128106595131529) (lf 123710025212121)) (node (node (lf 14295474325) (lf 3457327) (lf 14295474325) (lf 14295474325)) (node (lf 7583703087) (lf 139649252048936) (lf 7583703087) (lf 7583703087)) (lf 8781650092566125297862) (lf 136904835915977)) (node (node (lf 837756402579759250) (lf 3473751) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105016045559979) (lf 138555109113976) (lf 105016045559979) (lf 105016045559979)) (lf 123709622509769) (lf 132507192058063)) (node (node (lf 725166411895472272) (lf 3473789) (lf 725166411895472272) (lf 725166411895472272)) (lf 1614019) (lf 139103322218709) (lf 8255266875))) (node (node (node (lf 385055) (lf 3424531) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 12482723857) (lf 102816082649251) (lf 102816082649251)) (lf 129206509478091) (lf 9445746397715736690848)) (node (node (lf 1253401) (lf 3277117) (lf 1253401) (lf 1253401)) (node (lf 12416491669) (lf 126457259802696) (lf 12416491669) (lf 12416491669)) (lf 123709085556937) (lf 7449960523)) (node (node (lf 10805813403) (lf 3375457) (lf 10805813403) (lf 10805813403)) (lf 8389107741) (lf 9150593986187843240136) (lf 9372022478413690945710)) (node (node (lf 1351717) (lf 1187973) (lf 1351717) (lf 1351717)) (lf 14295867589) (lf 53332690034719) (lf 69826438225983)))) (node (node (node (node (lf 73733) (lf 141304358969569) (lf 73733) (lf 73733)) (node (lf 11745435815) (lf 15704563818) (lf 11745435815) (lf 11745435815)) (lf 127008023044291) (lf 140202833862871)) (node (node (lf 1319057) (lf 3522845) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 16912449553) (lf 11879686309) (lf 11879686309)) (lf 14027432139) (lf 13208364209366475784230)) (node (node (lf 119309428007063) (lf 3162439) (lf 119309428007063) (lf 119309428007063)) (node (lf 66524279021593) (lf 136353804124246) (lf 66524279021593) (lf 66524279021593)) (lf 186922681532436) (lf 1639371844128178220)) (node (node (lf 6375596055) (lf 3309935) (lf 6375596055) (lf 6375596055)) (lf 12819325087) (lf 999920078253801626) (lf 9445818464106941382832))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 89464347826474012186542088) (lf 12482723847) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 12101532530700077023240) (lf 9371950412022486253726)) (node (node (lf 1269907) (lf 3309863) (lf 1269907) (lf 1269907)) (node (lf 12819243183) (lf 139648178307096) (lf 12819243183) (lf 12819243183)) (lf 7449731143) (lf 57731273269289)) (node (node (lf 10404224882845128286226) (lf 3178833) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33539064487979) (lf 128658296356966) (lf 33539064487979) (lf 33539064487979)) (lf 1540282755446259734) (lf 69826438324303)) (node (node (lf 2214846489) (lf 3408249) (lf 2214846489) (lf 2214846489)) (lf 1441185969646010400) (lf 68725718556749) (lf 140754200363224))) (node (node (node (lf 630813) (lf 3178765) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 16107044871) (lf 1400875) (lf 1400875)) (lf 8560262138234951729288) (lf 141302345490641)) (node (node (lf 47830836387863) (lf 3162419) (lf 47830836387863) (lf 47830836387863)) (node (lf 91882494582086001678942224) (lf 119859250413626) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 62128917192783) (lf 16175145161)) (node (node (lf 1286173) (lf 3391835) (lf 1286173) (lf 1286173)) (lf 104466222637226) (lf 119311441666201) (lf 140203773485287)) (node (node (lf 1335331) (lf 3383707) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 139103053717709) (lf 8389615677))) (node (node (node (lf 1302673) (lf 3277077) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 14227767313) (lf 837765199746654370) (lf 837765199746654370)) (lf 129206509461699) (lf 6913024035)) (node (node (lf 18143619768329) (lf 3350935) (lf 18143619768329) (lf 18143619768329)) (node (lf 12349374612) (lf 138551887888456) (lf 12349374612) (lf 12349374612)) (lf 8855378520966094717072) (lf 7181262891)) (node (node (lf 10805813397) (lf 3490145) (lf 10805813397) (lf 10805813397)) (lf 16980091067) (lf 1794139) (lf 7584210993)) (node (node (lf 11342749859) (lf 11275378728) (lf 11342749859) (lf 11342749859)) (lf 56629748359235) (lf 69825498701903) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 548883) (lf 141304358756543) (lf 548883) (lf 548883)) (node (lf 1384613) (lf 14227767301) (lf 1384613) (lf 1384613)) (lf 56630687948871) (lf 69825364451407)) (node (node (lf 1695879) (lf 3326231) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 14630920282) (lf 3288703019) (lf 3288703019)) (lf 1053962173263995074) (lf 15570862244)) (node (node (lf 10330320810210796666888) (lf 3506497) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416508055) (lf 126458065109076) (lf 12416508055) (lf 12416508055)) (lf 1745091) (lf 15973834922)) (node (node (lf 14832607389) (lf 3424615) (lf 14832607389) (lf 14832607389)) (lf 1135011022429847708) (lf 12765696389844770185242) (lf 13577312605488242360368))) (node (node (node (lf 1220741) (lf 141303956250849) (lf 1220741) (lf 1220741)) (node (lf 15503515811) (lf 16912449541) (lf 15503515811) (lf 15503515811)) (lf 8486466157489704943750) (lf 140202699612375)) (node (node (lf 1812111379) (lf 3244321) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 102264782405656) (lf 3288719399) (lf 3288719399)) (lf 14832738501) (lf 130857454854342)) (node (node (lf 7969822190145161576596) (lf 3375433) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416524441) (lf 128657491050586) (lf 12416524441) (lf 12416524441)) (lf 14832804037) (lf 69826572574827)) (node (node (lf 12819112095) (lf 3457393) (lf 12819112095) (lf 12819112095)) (lf 17114325151) (lf 53332555816989) (lf 203417839222834))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 14228185172) (lf 128104447402149) (lf 128104447402149)) (lf 128107132035271) (lf 53332555735073)) (node (node (lf 10182981046450943836164) (lf 3506473) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819226791) (lf 119858042454056) (lf 12819226791) (lf 12819226791)) (lf 16040730831) (lf 16175145191)) (node (node (lf 120407194837147) (lf 3424597) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 131957099724906) (lf 34638576050203) (lf 34638576050203)) (lf 14967038103) (lf 110621361578709332299202606)) (node (node (lf 6509830173) (lf 3539321) (lf 6509830173) (lf 6509830173)) (lf 4765294659) (lf 123709890977997) (lf 8389615723))) (node (node (node (lf 1417373) (lf 3326221) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 16912539772) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 58829979639883) (lf 141302345474209)) (node (node (lf 10268893331) (lf 3326259) (lf 10268893331) (lf 10268893331)) (node (lf 1080961229026328720) (lf 136351925076026) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 101553310987325458780586000) (lf 136905372803273)) (node (node (lf 2214830101) (lf 3342685) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 136903762026697) (lf 140203773452495)) (node (node (lf 6644097059) (lf 3539327) (lf 6644097059) (lf 6644097059)) (lf 11953868503918561476612) (lf 9298167940976811278492) (lf 17181941948)))) (node (node (node (node (lf 1335431) (lf 140754602934462) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 14630469637) (lf 56627600613411) (lf 56627600613411)) (lf 118210990497987) (lf 105784551419033653416149022)) (node (node (lf 927837191354318982) (lf 3473689) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 401453) (lf 15436226662) (lf 401453) (lf 401453)) (lf 630859) (lf 1892455)) (node (node (lf 10330428900450345582600) (lf 3391811) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12349390998) (lf 138552693194836) (lf 12349390998) (lf 12349390998)) (lf 1761427) (lf 8389533803)) (node (node (lf 2214846487) (lf 3391851) (lf 2214846487) (lf 2214846487)) (lf 8523341883) (lf 122610379350219) (lf 141303419314385))) (node (node (node (lf 73735) (lf 1157564758855909600) (lf 73735) (lf 73735)) (node (lf 26940786663433) (lf 1187847) (lf 26940786663433) (lf 26940786663433)) (lf 44535120453641) (lf 140202699579599)) (node (node (lf 3422773267) (lf 3178789) (lf 3422773267) (lf 3422773267)) (node (lf 4228243499) (lf 119856968712216) (lf 4228243499) (lf 4228243499)) (lf 5436465223) (lf 130857387475110)) (node (node (lf 1269787) (lf 3490121) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 139652607492186) (lf 16711622825) (lf 16711622825)) (lf 121510330671253) (lf 62129856897103)) (node (node (lf 14966579355) (lf 3359091) (lf 14966579355) (lf 14966579355)) (lf 4228358177) (lf 68725718605901) (lf 25233924152))) (node (node (node (lf 237585) (lf 3514795) (lf 237585) (lf 237585)) (node (lf 101716705222821) (lf 14630838362) (lf 101716705222821) (lf 101716705222821)) (lf 119311039013061) (lf 12986944728738600452128)) (node (node (lf 14295408787) (lf 3260715) (lf 14295408787) (lf 14295408787)) (node (lf 1450033) (lf 131952670539816) (lf 1450033) (lf 1450033)) (lf 14966972615) (lf 136905372803303)) (node (node (lf 120407194820755) (lf 3359063) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124558541550665754) (lf 136355548954736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123709622509781) (lf 132507192090831)) (node (node (lf 123705863954589) (lf 3391869) (lf 123705863954589) (lf 123705863954589)) (lf 11880144576919061954627) (lf 139103053766861) (lf 8523833435))) (node (node (node (lf 253969) (lf 3260687) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 10201735192) (lf 102815948431523) (lf 102815948431523)) (lf 12175328519692063703115) (lf 8302034753247350751392)) (node (node (lf 14429642899) (lf 3391803) (lf 14429642899) (lf 14429642899)) (node (lf 1378133375235407890) (lf 117661166649416) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 123709085573321) (lf 9150666052579047833768)) (node (node (lf 6241361941) (lf 3277151) (lf 6241361941) (lf 6241361941)) (lf 68723570860077) (lf 123709622395033) (lf 8855513644349823500462)) (node (node (lf 11476967587) (lf 139269) (lf 11476967587) (lf 11476967587)) (lf 117111747322053) (lf 53332690034775) (lf 2089087)))) (node (node (node (node (lf 1597603) (lf 141304359002353) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 15435874309) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 127008023060679) (lf 140202833862875)) (node (node (lf 401425) (lf 3195163) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 16107315312) (lf 11879686315) (lf 11879686315)) (lf 6241755205) (lf 13208364209916567371814)) (node (node (lf 119307280507029) (lf 3195205) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825541145) (lf 126458199326806) (lf 3825541145) (lf 3825541145)) (lf 1744981) (lf 8389484589)) (node (node (lf 4228112411) (lf 3309933) (lf 4228112411) (lf 4228112411)) (lf 69823216705567) (lf 14967070923) (lf 1153054011731804336))) (node (node (node (lf 1122439) (lf 3195139) (lf 1122439) (lf 1122439)) (node (lf 89462576903014139050622984) (lf 10201653272) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12101424440460528091144) (lf 9371954918371161194654)) (node (node (lf 1220755) (lf 3211559) (lf 1220755) (lf 1220755)) (node (lf 91277957943850287122169894) (lf 131951596797976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6375989323) (lf 62129454243881)) (node (node (lf 32437673615379) (lf 3244363) (lf 32437673615379) (lf 32437673615379)) (node (lf 34638710399027) (lf 136354475212896) (lf 34638710399027) (lf 34638710399027)) (lf 188022797295686) (lf 69826438324327)) (node (node (lf 8191210140627843104918) (lf 3506547) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094042145) (lf 53332555767837) (lf 141303956185273))) (node (node (node (lf 368645) (lf 3211529) (lf 368645) (lf 368645)) (node (lf 8560118005452542083208) (lf 15436144742) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8560262142083443769540) (lf 123710025212113)) (node (node (lf 7822122132367603810436) (lf 3522863) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288703017) (lf 109963645616186) (lf 3288703017) (lf 3288703017)) (lf 1712209) (lf 136904835915945)) (node (node (lf 981871590655615122) (lf 3490135) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105016045559963) (lf 139654620758136) (lf 105016045559963) (lf 105016045559963)) (lf 136904298930391) (lf 132507192058031)) (node (node (lf 1008894837821505680) (lf 3506557) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 13624729795) (lf 123709890928797) (lf 8255135803))) (node (node (node (lf 647199) (lf 3178773) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 12483436602) (lf 129204361715875) (lf 129204361715875)) (lf 120410282221763) (lf 9445746396616225063072)) (node (node (lf 18143619768341) (lf 3162431) (lf 18143619768341) (lf 18143619768341)) (node (lf 12684927125) (lf 128656283091016) (lf 12684927125) (lf 12684927125)) (lf 132506252353741) (lf 7449960491)) (node (node (lf 10537361557) (lf 3408225) (lf 10537361557) (lf 10537361557)) (lf 11658900734477227884572) (lf 8265118743802991411352) (lf 1974385)) (node (node (lf 24741763391523) (lf 10200743941) (lf 24741763391523) (lf 24741763391523)) (lf 7822338331541218279556) (lf 53332690001999) (lf 1720444884832075870)))) (node (node (node (node (lf 172037) (lf 141304358904033) (lf 172037) (lf 172037)) (node (lf 127005338443943) (lf 16107044869) (lf 127005338443943) (lf 127005338443943)) (lf 127008023109831) (lf 123710025162911)) (node (node (lf 1450129) (lf 3440927) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 16912621692) (lf 12685025453) (lf 12685025453)) (lf 13758980293) (lf 131407277777095)) (node (node (lf 101715094446217) (lf 3211591) (lf 101715094446217) (lf 101715094446217)) (node (lf 1405189058262794264) (lf 138552827412566) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 1531274456545656852) (lf 1639378441197944876)) (node (node (lf 6375858207) (lf 3342703) (lf 6375858207) (lf 6375858207)) (lf 17114325179) (lf 1810525) (lf 1153054011328954544))) (node (node (node (lf 1122313) (lf 3260675) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 12483354682) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12101532530700077006856) (lf 1843297)) (node (node (lf 1220629) (lf 3375401) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 102265856147496) (lf 16040468655) (lf 16040468655)) (lf 7449862223) (lf 66528037642313)) (node (node (lf 10404368998033204142098) (lf 3211601) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33539064487963) (lf 131956831289446) (lf 33539064487963) (lf 33539064487963)) (lf 1540282755446259734) (lf 69826438324271)) (node (node (lf 53328528793625) (lf 3424633) (lf 53328528793625) (lf 53328528793625)) (lf 1441185969645944864) (lf 68725718556701) (lf 140754200363192))) (node (node (node (lf 9887797121271134814212) (lf 3195149) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58826892337187) (lf 16107233392) (lf 58826892337187) (lf 58826892337187)) (lf 8560262142083443769480) (lf 141302345490593)) (node (node (lf 47830836371475) (lf 3195187) (lf 47830836371475) (lf 47830836371475)) (node (lf 132503030849709) (lf 123157785346106) (lf 132503030849709) (lf 132503030849709)) (lf 53331750395977) (lf 16175145129)) (node (node (lf 2214830107) (lf 3440987) (lf 2214830107) (lf 2214830107)) (lf 104466222637210) (lf 136903762043033) (lf 131407411994831)) (node (node (lf 2617548835) (lf 3408255) (lf 2617548835) (lf 2617548835)) (lf 46734143692867) (lf 139103053717661) (lf 8389369917))) (node (node (node (lf 1433745) (lf 3162391) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 14228267092) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 129207314800843) (lf 7181459491)) (node (node (lf 31338296188951) (lf 3375425) (lf 31338296188951) (lf 31338296188951)) (node (lf 12617810068) (lf 139651399532616) (lf 12617810068) (lf 12617810068)) (lf 8855446076609906966672) (lf 61030076801099)) (node (node (lf 12684894365) (lf 3514795) (lf 12684894365) (lf 12684894365)) (lf 139100906021037) (lf 52233044189259) (lf 62129856716849)) (node (node (lf 11611185315) (lf 12482723845) (lf 11611185315) (lf 11611185315)) (lf 47834058006599) (lf 69825498701855) (lf 1720444884026638398))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac410586c10d76287c50b86a90e461d2c3a98a1b14561f341188bd105621fe45f3c9db10a62f4e4dd87ae97a327bc00189e900f6085c43688b9937222e2118c6bb142e1b0450f86b104161aa43a98a2b0e96286c3e686c514061aac20a823113fe182c1c78be69247001410580d914162fac490c6bb1242285a002c20b01b200145f548bb827a1f5c09f423190820c4a002c0ff004200745fc800501fe06e40ca812f01b227c44f5805513de000c00089e9054e08c44ff813d112e20e44358881116e1ecc03d8217137612ac429894f13062fbc5e881c9141e286c509884106ca09e40478619036d21064f889eb073a0e6c0474231854e082c0ca80d913e227ac02a89ef000227a411887d10fae28ac09f889710720c4c43583a7074a01ec255808e84630a9c002823101ea27ac4f8801b045a012407f819500b227bc011801f003a27a4420807b10d220d449e87b3137a270c424884d128a24b40e482db1426287c275843f0a3a280c50384f90ac22fd2420c19510820ecc1db87b31376214c476894f13060d343d2834a90830a9c1058055000600044f48a17042e22dc41c88970f6604fc4dd89c30c02214c426894f13b624b429b8bd307f212f450187f714560b6c50f86d10ea61ab2002c20b01fe065406c800113d203944418885107a210443688bb12462fac50589ef004200744f48005042201ec5fb8bf984822f965f288c497ef1ecc4de89c3109221344a2892d17a6280c07a89eb13e2006c11680490046007c0e482db1426287c2aa84f90a3a281c5fac6dd068f0fcc23040059416082c0118021003a001400189e9142e085c1a38079054e280c206824108762fce5ed88c697c71b243de4bdb909e24ba1a3c41717c508c610580d904620d1c5ed86bb17d52fa62b387bc97b703fc06c8bda979b17543f2434b880e14dc25f8694868f08c40ca82ad179a0d2c1a3820b01fe036402a89ef000600044f48a17042e22dc45c88bb107220f4420889710da221409f807b01ca18045ed8beb17cf1ac43608a1f0d521aac391875307f228ac29b880117bb254c4e089e097b7008400e8241118a21344e18bda92431ac43628a03119f105c355434993722482118c195055a2f341a58349068e082c07f80d900ae01544f78003000227a411888cf027e2fa45058be717ba214c4a789af17de01ec4358839119a09a45f8c6790f4d2fbe30084070a6d2f9e156820b13de000c4f48217117220f4436807b095618045f38bea97db0fe43554be793e227ac3d989bb0626214c4ed87fb17cd2fa6156820b01b2015c4f78003000227a429980e51102220c4428839107a2104466886d117609a403d821709561ce45f48beb97b2288a5f4c9f113d61ecc4dd831310a6276c3fc8be794560e9c1d2808e97cb21344e187b097c71b2c3554be18ea61e725efc61d0ce92f4e011801d17a5233e11882ad041603fc06c805713de000c4f48897113220e4420886b110222dc467807b04d22f444c1885317bb26ec5edcbd90f66288a5ecc325061d2f5e3678bd5904e1ef25e9c43b095e10fa5e8c003000227a40728217179f101c33c87390d292f3602b80550006000409e82671132266c4674bcb93ba260a5e4c4a700d92f1e06983310fc60bea5e2c81d0ae21f025e1c7190e36017a5e0c4a10fc92eee2688bba977f1da4268808e977b09ec3864bbb8596023a5dcc81b10152ede13a8364976b1c945984b9793062e4e4ee88be808f011c5c94b8b83de1a2a023c04716661f1c5c54b93972e011c59987c717252ece1ee8518972f011c59987c716721f4c59185cf151628542e8806d06fe294c5cb859306c52ec63ac881710152ebe4d48988972f09bc5c84b95817e146a023cb951672011c5c3c37d0fd5011e5cb8b3b1516294c5c38279175e023c1d180470e06204c5ca8b39101a06bc3f1835e975f2e5459c8b9716762e1c023827b04e62a2c5298a1508ea11f40368019070205245d6c39f06bd2ea61d1863110252e565c3827b14a628545ca4047808e1c125cfcba5129d011e50a8a53170e09ec5c88b230f922ce43e78b3b17521e845458723170a1d343ae87e707462cd4598881506be2cdc0d580470d662e7a5d5c39f10252ea65c3827b14a628541be8b39172b1f245ca4ba79092251428d4ba590a6250a5d1c6b10d052e86429894f0a6d2e7e4dd885313062e7634b8b9b84160c4a5ccc3d50d152e5e5c3827b14a628543e78b9596462e46289851100312e362e7806c970f294c5458b8716762e345c28706971b2e1c59d8b8d07460d925c3cb8d0e160d8c3e28b3907022e1a5c6ca8b14a62e440bc8b8d02a21c1c5c28b3b170e1c2a5c6cb8d17212e4e3f58b3897230d7438381ad1516294c165808f171f13343854b8d96461f245c5c37d16712e263b28706970f2a2c50a87c50f9e2ce4591837f08f601b25c2c7650ec6023a5c1c86b1703017c41c885e96ff1c9434b4b7d9066002a5bdc4810e152de6005805f1066272442e4b7596ea21a25bbc93316eb272449e4b73801601ec41b89cb10d52dc6435807a96df26bc4ee89ba96db0f4c3824b6b8a1a143c00c4b6984361aaa5b3c6b30f592d9611086aa96c707d43454b6187da1a2a023c7af062a0c6418d8ac915621eac35886b30d7e2cc45798221040e011c12b4b5f87e61a0a5aec6b30f552d6e58386b31615) (ReplayFast.packedGroup 6 0x82c6344c778bf21fea631c12f077a0f046318a2b102a289c63b836d073e27fa631c05513de00044f487fb0ff2182c30182ab18c532de37087bc993f001464f8caf863632ba65ac62f19671d9c4054cb1882e1a9a657c01f003a325264fc0d91446327c656c38918b932ae3fb8ca997fe25d264fca2300aa065400089e901ca220441c8897027e04f4505800501b2327a653c2c7011d32964258978993f327c60ec317183a27ea651c94b0fc2213c4eb4ba5974a276a64fc023003e0074087888b111a21244258945120625e464f8c9d0aae15445098a070b421482650c5a50c99327e1de836d144e20544118a2b142617cc281864d0b42281a64ec3250f813266448884f1931326e2fe8651096712cc3fb4c758042007435886ed18e932664e287ae992f139450f4c958f5e043c649c9c5192325fc4484c8f8ef6194a646cb670e5a300a645cbcb12e9322663e87ac990f1b9c3de4c85882e1532641c7370d39320642589be98ff272444a4c7d937e27044814c7b8dda302263cc7fb097e1fe263bc36706da0d7c4ff4c6380f604fc4358c5f9396225a45dc055000222ea62dc6cf04552e163d7892198021fea46ac537097a1fda41ec7330fed001641e800501fe06e409780d913e227ac0e48a1311aa316c5118c631242289c3e487c70f8a283c50d8a2b0c2e06dc5c2881298b7317463b8c5b18be28aa631cc6318ef289c635c7cb0f8a27fc1cf8a2a98c727c44f58c5f14560e941d38c63011d317e3e887cf0f9a27fc5078a1b1082172430a847f0b392486490830d064227ec61586b10fce310e17886849243206451587d117ca27fa46ac00501fe036446a83b312412f961be835e92430e2449087af18bd24861c48021003a310a46ac9210392284c41e800501fe065406c8be5144631ac51388d518d131d611e89fa91ab284c40e8a2b104e287c097805513de00044f4832518e60d9c1b683b713fe04f44208363112e12ac12e883910d601ec39a87f9056e278c4d488d498e720745158827143e008400e8c6f186a281c2b187c30d621b8c4fd823d05b631c646283bb109a2412637c943128a214c42489db12021fe43be83ba98d703646354c6d86ce1f9a635c82318d3008c010801f003a2f6419287c10f7e158c2b686b1140e280c28e894510922304494823d18cf10ec4fd84030442285a62dc82313e227ac011801f074a0e9c04786211762202c50f87670ec6131c50b8a1b0cea19cc33c85630ada167c5038a030a42100c35a894b0d32213c4c54be592420724509800501fe27c44f58c5b14560e7c1d283a713fe023c6318a2706da1ebc4df89c310962134481892d07760b3c5f28a1f103e1d64279879a97cb008c00e8be50f061e044fd843f1406319610386e50d09318e31088191762202c50f87230ece1d8c50b8a1b0f5e1acc33c89c3175e1a5a630c8250fc92f96010801d05b61b045f282369243036409780ff0392284c4908a2b18b6317e5118c5d864a0c3262dc83d01fe008c00f87af137626f4429884913b625143fd86030a3a283c2828a0698b30db43f04c57909a2312620c5d517bf20643f249219242288c40e8bde924324845efc9f113d6203c40686210c46023c16483129243207c40c87af143e289c4df884b120624844ff830d06be0d9c1dd82db064227ea490c36d07760b6c620483d907a2f7c505819500aa00044f48c5514562484072839f110227fc41c87d7112e04fa62ac7cf188b142c50749218a161874507880f0f922064513483d907a24846224c538b6a1482490ca0b037203644f889eb0392284c6298a2b1242111a629c19500aa00044f4838f027a039444b89cb1101311641e8c45144531463a9880c988b001407f80d91889313e3d88c4d8fc2312e4de8c4993a2273a623c849139e1f82622c389004200741d987af1887270c42688c5046e31064fd8c3986420c3241eca0b107a288c00280ff01b230e261ec5510f8530e660e8c39142e27ac00d8c2f17b130e64fd868f187228ac61e8bde987f15443e04c3d8aae30ee010801d064a1f0c3e086b1186608f45c9cb9313b530e60dc89eb17be111e2ab881d0c3a19d42a6850d09861ef42238422986f08841874c358046007c28e4c33904e1fe43968a1e983b27ac00d8c1d17b12f7e0e48a129243155c40e861d0cea153433884c3082e12943de86cf09f920f6505800501fe065406c800113d20394441883d10da2f7c4908a16986317cc3fd4921985a27ec4f5801b18562484617c22716d530b61108c1297bf2f7c5054c1d84322daa5efc1b90392284c61686b30d72287c501855509f23074515881f17bd30b661287b09857008400e8c2997ca08f2118c231118930764f789e90f5e26ec42989db0ff61fe425f8c1c984f0df43f34c258046007c4de8c239092251428e8503140d30861038684983f1c8c3544c1d8e8601ea60dc6df0d092f562ab8bd498330e043f54c1790a6276c3fc4c15937a1eba002c00513f6082c06c8c1386420c3a608c84f1295303e4e88944981b1cb421f8c0b8ff22ffc4934c09865e1f0a603c3f30d1930163d98c038ff230064dd8bff93ba276a5fec20705f12fee34a8bf9979626ea5fbc5a50fc12fae2008694924724b4118c9a91385001610580ff032a0364002892304622faa5fac81d104628ac3e28a2697a327fc3e58a268463)) (q (ReplayFast.packedGroup 6 0x26f44e28849109e25144488c35021e281c0e48a13185631ac1d3839f074a289c04789ff103218843ea880b0ec6286a47cc7d10f8a1f3c4ff8a27141e0df43d789bd1092251461a8c25140d23b6437899b11f1000e07f8a23000603644b488ed145530ee1c187e691db03d400f801d0f5e26ec4de89c510a6212442788ed128a273c4488c35021e281c0dc81c9142630ac4f889eb074e0e7c1d289ff011e188461d880b098e19cc2cf85d518b2289a634c6790d66314e201869498770e2440c881f100a289c50f836d06a21c3c12e8707143525a600e801f01fe288c4b487af138a213c448810f0392284c4de8849128a30d450389bb10a6276c07a80d9187630ae4f889eb00360c341898321041627ec0248c2b0d821b143588a1f1406158427c834698770e243fd860318d130962e687ea9837081c60d4c0b937a21244a2851c92d303fc511831b12d2282a259c4b1096525a661287ae90e727244b448478046007c629469f92e6111e03d884710e503fe06c844701fe1a7c6508c3a8d3f27ac00d8c5d17b20c946358a27102a28ac3e887cf13fe283c1be82f903da2e4207fc0d90006111c34f80ff18163282633c4e50ca1302e6338c5d17b2082c1c4831501ea0c5c4fd8221142e302c509881d0ac628ac5038c33174a30d2605c3891816289c4108815143e28ac63b8bbd13b6280c4298567128632fa605c3890f6a27c44f5801b18e627fc1b68c0b140e159c0258a030806330442988ed1306276c1a78c770f4a28ac34c881b0d6a287a660c8ff077e0b3c103825a98e70e241cf8a2b0bf231dc4ed8853128625d461a864d140e1694634c505141d319e18a87c30dc60c5c4fd4c5593062774493469f81b2111c34f8c3b987607246348a129877007c00e810f111e213642688c5125a319a611c5ef0b0d24be011801d117e231c429884f13b624bc3fd853508751a7e010801d1846284c34f8c5d17b20c9461d83890416158c5038c73186a0d9c1db894505f221244608237040e27ea61dc81d145631745ec83250f860e2410586e313f630ec3648a168d3f007c00e810f111622344478849109621344a28903118a330434f4c238392007400f810f111a212c481888910a6276c62e8389077a31dc5158815073e289c1b689fe983b22fc11e469f8042007462e8bd9064a0e2410587c3077a1ac41b3823d05f2091c4fd444781b2282c34f8c1d1986308c5098557088e31545154cc398462fd45094c238046007c00e81c9021e308c445469f9416036460e869e995f0c543e04c0d928a27444bb4bbd8046007427286b518191a7e50580d9177a1a7c6568557142615446578a068d3f2ef464e444793e227ac30e854d0f7a203c4058bbb0d3e069c2234caf8046007c00e81c9021e222c4468849109625144818521077a167c2da83670fd2289a63dc3d1084531be1c4830c977b2ef4622c389185f036462e4bd18e821fda5deca0b0046007c00e8bbd0aae15445098c2f140d2ef6011801f003a2ef4515881d1036284c50f81c9021e2234447884b109a240c49683c105b627ec6048c7b0d62280c272843e977b282c0018bd1140e31145098823104e289c50f8c351286214c4ed895b13d6006c63787f906da1c8c39389ff1436142c5b58a0f177a16ac2318588993f0c943e14c458046007c00e8c2f8392043c4458849128a14842d08c4497a3140c50548c982a60d9245dc6b10f3d225642888c890831b743cc48399382230a1a0cc2f142d001617a868c8007036400f801d032a00140018c9f068220e451143419176225441a88f306820c5c65089fb17b231741108a17108228ac1cf881517a121061c487d10f8a210451388211046287c509872d0bf21ffa1a0c12f00ae015400f801d021e2234425890318ba0e241de8367068227fc1bb8bad0f8a28aa001c005000632bc5114ca380da0fd43454c638d62308241cc31b1929000e06c8cad193e00140ca80d918c6000c515883919430c5418b8cc29073318c4f889eb0036205440d881d144e287c509831713f62f6462e8221043208741d3839f142e023c4ff84ab06da20e4429894f0dc630246058a070ace280c2018537172217bc5074c0b8b6a328c61a483980aa27bc00089e911fe25d41df82d500f621ac41c8897027e17bc650400381b206540028c9f18c6000c6054cc393f632ee37187be98170c54011801d062e27ec5ec82210f7e285c35886ed0dd2280c50f84030e5a302c21d4cb98ace1e1637087c28007318c18b89fb17b231741108a1700061fec61985f91425000e1108a1704160c5402b89ef000627a44ed89df13c2214c424884b11fe25d44778987108232e41df8cbb144e208c4108a13143e17e416a872d0ca213743c2807b0d2e21ac3d2867910720d3446682689977276c42989430442285c65d86e3181233062b18cbf986a281a65dc7d913c2212c4a989db10a625d43f78a13105a17e4374864d181216d45038567197a280a420c9e11096254c4ed885312ea23fc02c805513de00044f489ff027a210444a8897095620d441c893d10d601ec65d83bf05aa287c4138a130bf219442748cbd880614da65dc31519730d9c5fe4c63803e00740878889111a223c429884b109a276c48188c5125a318c6334c7584421aa2633c023004200745ec832504161efc3588c75047a319c5014c6997b2) (ReplayFast.packedGroup 6 0xf743454d67901a01fc51982f106260c841158d658d421a126b1c07d00c202f40ab4d6180fa28cc05d80f29abb357453f484d909a255a6aeca83013a026c6ae8d5f864604b26aec09d0136357a425ca7f150617b404e809b109629bc6ae8d5f817e146c17989430256355642980d91aa9357604e809b1ab70494182812c9097212c6accc9d1535355e4298d55929e14e2425c36707120c6c3d789bb137a26fc42988491096253c4a289030a72146c07b83bc9aa7005c009858d00ca01842f1861d0a2935460408ced0e09353e30b86729a9b13946a5c5ef0c91352639387f69a8f144c0aa4d4594e6339c5474d4386ce1faa6a0c32f0f7d34fe0df86509a7b314c5474d3b813e026c18a8ce696df1e9c5b787b09a73089c3574d37844e1aaa69ac1c918cd34ce40b87e69a630c6c050809f071e1fe41de872303921e6c4128a8a9a5f205c3f24d2d86361ec2484c9e7077a2146428890898b71cdc34a43b98bf21fda119ca731a5e02fc0fa807f00fa28cc031806113ea03d418b8d2d01b20be41b3838717b20c341058389075220543df86b10466072407e8a8b047e158c16d80d7152e004c62d4233862e043c11983b89a5f07d417e4d2d8216042402081c914f615b45454d2b864a0be2694c4030d31349e04f809b0442094a692c6b10f55348e39b86969a430c543d74d1f8b3e1faa68ec0bf05f9346e36788210f7d346651789f1012203040618b789a2f0d9c17c4d15902a1f92689c39f14ed34462e687e49a1f0e241894837939620da686c1c717072e0c03d4d0b85220a2c1e14d0998aa10d2683c701091e11aa682c9831a07214c4dd87aa97c3028404f881717c1340654787530f3533fe42e805e99fb028404f879e99f72a8c3938a9699f3312c3d74cf78e1e2a5a67ac7530f312df61ee845a906b20d45be4cf3938a304428d4cf188b629ea677c07b0e8a21c44b8899c99db0f6c66f85910fc9098613082650b0e160c09a813b08d211945bc4ceb871e1ff2674c9c91265339e110825899cb128c3414ce38a16140c2f44ce18eae08943544cdf9782120a650c41f1941337625383f699b7336c579855715dd336e2ad856d1629336604e80a115062a2c2ab867499af1d4c5474cd58082043a5c6c5d11719334e20a86a699a31d4c3ca4ccf8da21aa2666c7cf0ff533266648849199726f43d54cc9928a30d2663c1fb0d09331610c830e9987278464087aa925b26a44964caf98061eaa656c61b08261532650c7550d4d31ae4278c349867089c1874c2b8bde19325fac3ed0d052ef6101868493f71d4c354494b981e26f2427c94b109b1eb442789c481c70a840364001800627dc51180e3062a30ac511800117ea038c18a800313ee03644f889eb003621343da86e118ba1b8c63540e39446000c4fb80e3186527be19887c086830cc43df40e394460d0407187b70f6a000c4fb80d913e227ac011801f00361b8428e8a0701a604a4026824d17b1038e4a2884911821b6c50f86c90dc6285c07189fa86830d04426ca23000627dc06c8023003e1f0c2b585730ae2157c5038a031426282c28e894310a6253c4ed884d145632b42fc85370ffe0fe420187230d4e285a426c023003e000c4fb8a230ad6281c28e8945109224a42af8a0b0ae2284c2b98a03003a205440d8a27143e21342728535086d0d064f78a228003288c0008341000627dc6508bbd195d3306105830e977b1ac4011801d1779328618a87be992f2ffc4e64c738abe1f0a1a0c00114460c541a087b50d62000c4fb80d913e227ac010801d003631745ec820b18e6287c37189fb05b608ec4608849128a1b84026812901a632fa639c6e90f6a000c4fb80d913e227ac00d88270dce31ae026812b025205f40d381d68683000c4fb87c30abe0d045054c33865630ae011801d0f7e1ac43e08bbd8ae615c46158a03142625144248929177a10fa615c56b197d30963a68bb8978f224445f40018002288a5dec6db192d27be001832b13ed25a62fc8c77125f2f7429b48f99382254a461cb9f0a6d22464ee894e909b15ac2b98a07140630d42da84e5128e329432440018002000c4fb833101b222443e0856b140e30d442689489123000400189f7066203644f889eb00360d043da889114562f1462e83a70dc61b84026812b025205f40eb489180020d0435880d9004200746568891104e1b8c50f89fb05b6090445f892f10a6280c4ed86d51866285a448c7ef0f6a000c4fb833101b227c44f5801b142631dc4ed8853128630d436d8a07105a034c5e386e3025214c422a804c8683000c4fb8331004600741a08a2b178a205440d8a13144e287c3e1856b0ae6281c5018c350b6a13944a28849125225dc21b85350c910d0600189f70662036465687c30ad615c45038a13186a2e9463b40e38042007435b80548003282c00189f70662157c3e186b10f82008400e800114562f1440a881b0a06284c5138a1f140e211c4a2884911821b8c4fd805585b60902000ca0b000627dc198855f0f821f0c06c89eb003600044f480e318ba2f6443f8389041620d437088a3140601544108823143e284c5de834080ab1fbc358800300aa27bc010801d0dc627ec11e88c31096240c36d8a1f105a0b6c31f83c1031e072a07fc1b90255000e07f8a23063603fc51180d900061ebc47c8a2b01ea27c44f5801f003a))) (q (q (ReplayFast.packedGroup 6 0x29ea5e1cc2714ed273e366868290db21b403d48bb8d62335a44bc7230ea637b469e486b880614ea42fcbfb0f5520ce62587aa8dff383c5438663145e02444f8859f10662a8c3e788bb0f5e26f44df89bb13a227044ee8945139e25744d889e1129e160c2c387f70ff614dc29c82b5097a066c1e680ab00f621ac4e5889710be24d437f8a7f0baa2a7c6f387e1152e058c5e146ff8a3614640b0848d027a11b41a286ff0f4d364e3638682917720cc5518e0f150e167c45d85d514fe0c6c537856f14f61f3c70889c112be27846c94e11928e254c4df85190a6e10b43d548bb9c1e01840328e109067383c0308065106622ec708c5e90aca24ce18d8a6e91770c5404e809b0b3e175453f831b14de15bc53d8be10f5626f44dd89d113ba25144a7851b0a7202fc06c81229067383c331884b0b3e1ebc4de89c3137627444d489dd128a269c4a785371066175453f851b0a320f74499856f14f62f84201842b151e202c39188bb152e1e1c34186cd10b924ce4dd89dd129e14e44df89c1120629bc07b880f071231b41de485d85b629ca419ca87137627744a785390a6e26f44e889b112ba273c517809113e2167c54f87c90fc2160c2c3848f06ce058c14a84b5079a04bc055805f10ba2eb44e48a77106624cc19f800b08da19fc3d34cd78f3a1ae466b4e0f80c2019429185e29c1b26fc4e089791ab22a5c40b88bb1015329635f8ca51ab1382e03d886f133622140704e09902a381e36487be91771c8c050809f0ea637b454784030a6e25544d4898911761a52702c4e51c0707243294e018bde35ba6ffc6dd0f3d32a6654864c9bfb07243268ca5994a1eca69dc31d1a7629ca5f0c6b10d721afc5478be1152d37d635c8a8e92fb25fc4be4deb8bde360a424c39f109137a61b383629b7b116453d485389061c12424c84906be164c6b148498fc60d9c4298663103a207c424806500c217a454f8a97146627d45c8859319170d9413d8dd090932a7c54d859f00ca01842e28a870f921f844e78849137a338c6fc485380c201943f185eb0a0a179a425c59f00fa28cc2f6884b1b7a37a44298a971bea2a6c1928dfb1bfa19644038a8b18ba37ac0798977019e212417d89cf191537f66fa8a9b1096148c64e4dfb813a026c198856b1bb937ae04e809b0c92193427281c914f629bc2b383311bb9322e1b3884b1bd62a7c2cf8c8b0fc137d66fa89cf109226f46de8853152e37a442585ed0b3e37ec30b8a8b1b4e360c3d78a7b14de15a46af4dfb9bea273c42489bd1bd636f4425806500c2179c32a8df98f5e357e18d8d8b14de039c0698d5e9beb37ac54f8853152e37a4425859f0102019462c8a771bea1f843878367152614146fc87050a0e120a6fcc8091bef358c1af4df59bd62a7c4258c8b8f9214145434c598f963162429c5ed1bd2322c40d8a9b0b3e19645458dbd1b0629bc401880706462a0c6fa89bb10a6253c18680d90a7137d6050809f1a4a1e62645cde91b7a2a0c42585ed0b3e37d454d86db0142027c3de87bf0f3a15ac2b3856306521c8c3a98ded14de29ec5458a73151e072420186bd0c9a322c34a4df58142027c6908def8e461d4c6f68a8f1bde1e7a6f9c39f101937be3588d251376214c4c18695080637ba6f8c89112e937be36e8a7a9bdb1d4c3a68a8f0cf22a4a6f5cdbd1096020403e85cd0baa18d26f4cdbd1096020403e863b0b8a18f26f3c7c50142027c67e86b10f5a26ec42989db1bcb1fdc391879a9bc7368434d4de193b627744d04ddf952e020403f870f15261b243b987049bbb034c0964ddb992e1f826ecc36d14ed375e35f87ac9bab1cb43598dd399861fda6e8c70f1525373e32687e11b9b31244bb4dcb813a026c0758dc9865604aa6e3c3f308b137163928dc38cf21a526e0c12f0b0d354640a87870e461c946a88a929b7f20e44bc4553813a026c18a831b14de03ac2a9812a9b7b140c4254dbb875e1932690c0a1013e1e6a425c06500c2212c690861d0c4e178a690c84b00ca0184690850b0bc536e62af89ee9b6f1e243824db58fee1ffc3e883891b1d36ce050809f0f3136c64108daf8db61e7a6d6cce714e535263e68d489b571b243b94da9882e2a3a6d3c6bf1ab232943d54da58ab61f0a6d1c3311ade29ba6acc4e50c91348632a86591a4235626d0c9e11b3f27044c34d9d93ca304428c4d918f9e256c4d789db0b061e9c3fb84630dfe1c8c6c84d9b8e4e36463828a929a43212c3098a870caa36442cf8d209b3303ac5374d21954617b46904d95817e147a690c09d0136365442989bb1a42365c53780eb0255365e18d87ae9b2b1f3c4ad89db1b27161c3fd812f07121fec1c78be514ed3646425806500c217ac30985e89b1f0d7c53b4d8d92a227444d84b9f8a6e2e7c28c4d8b813a026c18a831b1b1304ac5374d87817e361667987ae9b070c6c0e487af0c9a329665289be9b030d9c3f04d7f8dc21b2453d8a8f1afb100c461c8c30a3535ee16d823e9af30fe422c4d77902a32726bac94f10a625d43264d73928a21246b8c9771adf07243264d6d9a4204b26b5c31d1ab9357e04e809b00fa28cc6af80f29097020403e806500c216342f4863d0bc6206442587e69acf22444dd4d5d8d8a1ec26a9c0bf05f5212e2c6806500c2178c32a85e900fa020431e88191aa617b42cf884b1aba35846b3830c9ad3) (ReplayFast.packedGroup 6 0x284119809d00c2019446285e70cea17a454f859f10ba2a8c40e881f10922a6c54b8a7716d631644e989c1137e357a42eca870466018403288c50bd2167c42e89869a4327044a9853699b31b841a34c0599ae2a3a42ec3671506180c54f87c90fc2274c4e689c113ba254c4df89db0ff61fdc1c48723180a29ec66c8a9b1bf6217266cc7ab0a6e1ac435c83f90d4e2a3a602c3470d961b74547872d152d2dae35886bf068e29ea4c3ca83150e180c119806100ca23142f4898713c227044df8b6b1bf22a6a5b5c3250a520bea4c3ca87153e1f245b548c584662a1c42580a1013a231466c8a9b1a421f8c4c38a971b66379c36f88170d622a2c5398aa30be60c643e787b3137e27044f08b6b9b221fea4c3cd210fc6336454d8233150e167c5b58a7b1c1a2a8c3e789870baa29fc6a28a831b1e36446d486cb0dca2a3c539872d06323012709cc010f5936a66c780a1013611841ee8e209b1f028404d86b10d6636a422f4d45813e026c6c787ab0f5e1ac435986c1062a35126c7c603137a26fc4dd89d1138227744ae89e11b1d261e5b58a7b1c1a2a8c4628233150e0184032859f1516178c1a386b10d96261c5474e0d99b22a6c1198a871096028404e809b00c201947098a8b0bc60fcc1a384590d621b941fc8a730632140c54185ef1bef213429b4b6b99b22a6c1198a871096028404e806100ca167c5b58e131c1a178a5b5ccd915361afc3bb8d210fc62314543859f15461f3c7118a8b0baa29fc3d58e25137a26fc4dd83dd13a227044ee895d13c2363c3018a8316d61fe46c8c3891b212dae4fa8a330e4e2a4c383868b03de2daa6c8c38f1bee29da6c7c7cf1b22161c3fd812f07120d146c74e238c7e20ba690ccd9153623141198a871096028404e806100ca167c33a8a8b0bc6348454b8e23068e29ec4058aa30be6369a1a3c0a101360d1a711c6b11c462a3c36586cd14f629cc050809d0cea2a2c4058aa30be635644bc89c1137e0c643d94e238142027433a8a8b10162a8c4c3c72d0142026c3e785f30fee27844ef89db138227444ee898712ba25d46ac8a7b07e611641fc86950cf2160c5498e1988c61c1266cc8c504662a1c42580a1013a36c454b8cd915261f4c70c86b10dc21b243718a7b151e29cc3928e2315161394716880b152e1b8453d84e50dc629cc3588e2a9c5f0b6c3c34e2d902a38ae55185f30fee0b6c714c9e30f0e389e4d489a69c47208c33a4e19846601840328e189c3f1ad46294e1b8806139421a4cd98102019438283db09052316119807f00c202040328cd9118a2a6c6bb87730d92386634187bd10463862707c12d14dd231666c8a970e4608cc54380a10136167c7078a8f1c362a8c70f8a7f118a0f747118e2514f6117c1fc84171506180c5cf4e258d7e3882711c6b11c431eac4a5c94b0a312316341868b0d621b2c36681f514f629cc18c82db0f5626f44e189d1135225144d388c50a321e1c21982409c3f1f3c2cf85d5151617cc3fb89db13ba25d46ac8a7b1c3b1b2c5af4e1b84660194030809d0142212c70985e31c1e2a3c543859f1c361a0c3658a7b1c1b140c7064e1b84660194030809d0142212c7098e198a4e178a706cbe1013a02847098a8b150617bc7068d5f9abe1eca707ccd90466212c050809d00fe018404080650d1e1dcc70785e31c27206433a4e0f99b21a3c1198e0f0a4e384a70bc4031ab238566f885369c271ea4341868b1c23081c3774e0f8142026c1f9845907b228cc0408503084d35b60408065002e07bc241870a99b31c8c1198a871096028404e806100ca33643a6874b15462a3c6d88a9b1bce2a2c6b685e29bdf1b745af4de7904a19d26d8c0a1013e36c26b6c5f30f9e1fdc4f089c1137e1eac35886b90d0634f61f98a7a99b31c8c1198a870142027c04e809b00c201942cf8a930fa6336436387530d061e7c5518821104a2a6c54585e30be614bc3fb89e113b627044ee89bf12ea19340e48d6d14dd34c61968a7299b308cc42580a1013a01fc030808100ca1dd440b86750bc6028404f88170f3e1b6c54d86dd14f61b7c53986b106321ecc4e189a91312225c2818a8284672a1c425806100ca383c31f866304662a0c66c854f153617a4331859f0a9e29fc2aa8a7b0ab229bc698855514f62f842ac8a6f0636153c69e8a7e9a630c6c55187cf1a622a5c35f8d3c9a630c6c050809f0f3e1f9c35883670f6226fc4e0837d120627846988a769aff0e3c3fc4d3d8f6226f44e889450a320f74689c9f514661a2c1018b6a99db26f43d84cd78e5a100c291c92f0fed08ce2918a9b00ca018470785630bd215c453f8a870cc608cc55186030a6601fc03e859f064a1efc6bf8d5306fa0ea442ecd6118b908ce707866300ca01842918a9b0ac617a4425880f0ada29ec2b88a6f14fe08cc68945158026005c28a42338b3e0cd437f851b128a274444588c112020c943df86b10db61b8c54b8a73062e0b6c020823304811bfe425880b00fe018c04080bf064a0bf43df82030db61b24676827d0e161dba291ca871c1e198c425806100ca167c37f86031546148c53f85e91016203c1c4885d062a0c6c18c8a6f14e615bc53d8be10f5626f44e889450a3602fc10382fc90bb1ebc4de89d1128a14641ee87af137e27044818cd7152e1f9c34583670776081c42e4cd78142027c6f74bfb8ade)) (q (ReplayFast.packedGroup 6 0x22840d0486f913e06820b9c89d02e5219e44d8172816321d4058407b90e201ea431c86f00f5017e433805e90c3218402f484590c6017a005c8450015210e421800a907f20fc005483b9076002a759c6b30d621aec56782070d72301c57c42618faa098272cc03d1cb133ae3e88cea98d31c946344c838cf2320a72bc03d1cad2efe01e8bbe85bb025c16e41cb812a072a063c01f018d07e601081f881cb00c407240e18062038210ac0330429085e0198216881300d4204440d806a1032205c03508150f9601183e487cf008c1f344e78132139a021c01d008513ae04c84ea89d302642744045803a0112062c01f01893ac63e287f89c8f1b846d24dcb8abe372a66ec6c71c8d31ee01e8c7a8a0300ac66e44ff81421402213c03d084d108601e8420884b00f42124423807a108a026c037009913ee05084fa89fb028427f40d7814213f2013c02701ad0b9604f82e485d3027c17441d5813a07520ecc09d03b1012601b804883b702740ed404b806e012a5ddc03d177503ce01c80f287ef00ac1fb42e7813e0b9a0ebc09d03ad08ae01d822a92a7127c4a94eaf8aae1f025f8c41f0d5d26c64e889b117e13ab623f87049d571e5c263879e9d5311fc3af87049d4f11fc26a4ea59ce22c2a5f6c20b17d93a8e5f383b89d43180c581498f93a2263a74fc7051d3b127c3414e9b835e0d7a74cc27306b921a6434807a9d2f11d43824e95894e1a2a749c61d101d370e2018dc29d2310f421f83c707cd3a3e2ff87fa9d1b07bc1ae486580be25c44324e8b8c0614da744c5a516053a1e32889a7934e26a44bd4e8598922542741c70f161d23b6476807a906f20dc005491993722462740c1f50d1939fe49f89179396245a73ec1f106b939ee39188129cf30fc4346468783fa1a1a73bc7370fed2dd65ba807a9bf317cc6fc4e7584f60d72739c3e90d0539c63878b089cdf1b8c3e14e6d8dda3692735c3e908b5355e6ab89ba9cd331244d14e6787e21a0a732c2c10e0d24764e4891c9cc708841854e61844e0c4a72fc6b908061eac6b3853c9c73274c4bc85bb1c721f8272ec60d0ff538d63d187a51c6a1fe272dc10b02120724564804115e5396621084c309a21e6272bc39d17753956162827e8bbf177c2ee806c9ca717642ed806c9ca317cc6c14e4f8bee194425785369c9b06d41d44e4385fa0be40c180d69c2b0db45714ddf8dd235026dec9b10f4d36d62158648994f00ec6534da3873e0c4a6c6c75b074220326bbc2e10eb61e72643c55b190d354636d868c9a8b0e9c4074d03857a1e5a678c2bd0f352f0e1d38631101d2e46531808e93b716741ed848490d32724434495387a612124a7cb2b0ace2bc24a3c7a71b1a14da4a2c83110151bfe681894e8b2b16546de8e37046625142e48a8b17222a3c29980a1013628cc040859f1bbe29ec20186ff1546390c2fc8e148dff16546bb89448b2b36f454b8233128a17245458595102a212c407838917222a3c37f89471382269448188150fce0d9c6a287bf0d621b843718a7b14e6139416d8d508dff16544258233128a205440785cd14fe167c28d839f0dfd16562cf884b1c6e2e444a282330b922a2c2e68a7f1b7a393454b807f13ea02040328aa30ee617e45e187e30f6a16544f089db19e227044ee83dd16da0fdc4a3895312ea14842b985390c9a03dc537459597222a3c6de8a970e5a08cc4a285c9151638dc2fc8db50b2a1c125e1ce3717222a3c4a282330b9a29fc5518dbd0b922a2c2fc8a970e5a167c6d187f70fa22f0a6d1c09d013627844ed89c113ba251c4a989750a3614e43268da3017e03dc06c812314dd393654b8a8f00fe0204549876f0e4a392c55187cd0bf21fdc4f089db138227744a3895312ea14e4721864d14f615cc53780f70a35392e40a880a9b7b36c44a2498990361ef21dcc7c50771260e050809b07f2100c6de4945928a14141194945953e38dc5c88a8f1096028404e806100ca167c53f85eb130619d42b8856d14de29ec2018daf152e1ad44c48e4b0d361a54105867b0cfa25144e889510a7603645ec4945928a146428d83e30e363462725c7230e5a202c551498980fe28cc4c2898913a226a44a289550a3614ec05f80d917b20c943df82fd0dc6080c1154daf8142027c6d749839c6e2e4429980a1013628cc0408663103a209c4c18a7b1bbf1b84230845f07d2109a4c1cb91151e2a8c54b872d0f8a38dc119859f08061ad44c189dd128614641ee86830b22377a4c1c94f1306276c29d869b0ff203641058d0e99e3028404d89e113b627044ee895312ea14dc6ac83f919e1392613d870a9c8f028404f874b0f3133662b38cd8972308cc36489f514662e443424e459382251a721ca97154617e46ac4e418d9238fe19287be9723080c5c8488d9382223271ace3513c538f616d83c0925727044954e3b8142027c363879e9c7305a43264e378466142c5414e35975e1a5267accf5151d38ce103868a9c631f343fc4e2d8eba202a715c50b0465388e3918706930f261c5474e0d902e1d4c4054df98f9e374a6f3c4031b6714dc34a8da9975e25526cdcc010fed364670987fa9abf389c4824d45862a0ef41dd81c905b629bc1998a7296d71c8c6cd49bf9b421fda4c3c72d0d29231662c885d98961eb2119c8c500c201942f48503046521261c4830a8bcf1b2435442339096) (ReplayFast.packedGroup 6 0x5ac3284a878fa22a1a7c0c1350b0d3dfe020843a9efb218c4544f7b8ca2124c3264f6d8d8a01047b64f7984521aba7bbc223061529ae01a802f14d629027bac50315013dce3658cb09ee3270c5d7869a9edf0dbc144834c9d731cd475c4f6d896612f421e4f6b871e3d927b4c31d0f5d04fe1a6835105da04fa7b3c49d09f53d961b68f6383920ef27b0c7af1ebf26f47aecc4918b13d6e77a86969d1316d47444f5993c234862018d209eaf2c1c3968b0a81570654055813e9eab066c0c8810c9ea7067c2fb8b7092cb170442289649ea3003c49c4f4f801e25fa777c5b91ddd3d3605285389e971cdc5a04f4989b219427a3c5510ad62ab237dc6fb04d13d1600f801d0006042a7a1c865132e1c727a0c0ab0a713cfe10b823891bb2ebc46e4f3d8dc215da46ac60b11a93cee25e85369e73182c4978bd09e4317f47904f3390d23ccc5b84f378186043a79ac6d119613cce67f83e1106d3cc62fc85389e5f1cdc5994f2d966a1c9c5994f2b87ba1a22780c86916e221b441d8cff1e020f82794c1f104f93c9e1fb868a9e4b089c20f8f169e47024c04b824087c30f8428c4f218966192278fca6f1b962a0a78ec55b14cd32de2ad8cb69e371b6c3df4f1983820ef2779c5b71de53c5e008800d00753c56020823e9e27123c3804f11814e04fa787c8cd16e13c36020843e9e171b1c3424f098e961a9a783c6c90d053c16598872d16693c0e1ee851c96c70f745b14f018b6e16cc5c04eff89ca38ba77ec5b31ddd3bee6ac8ab69b230e3c18c8d909df3017c4cc4ef7951a29545c14ef58422083c5b94ef3838e19326cdcd9b0f593bc62d18eef89be1922776c3dd0d053bae67284fa9dd30b6c1dd4ee781d60c32772c241047e077c10b4ee385b626d266fccdf0bbe1f92770cb4709ca2bda66fc7e705420a6c34587070e160fb42668cde9dbf1b2436d8ecb09ca2cfa76ec3190f5d3b6e5d089ba978325f432448f18e0a1f943f38bc11db50986478895f04c20d32655c72d19563562740c3dd1d013b6e0c385e29db31efc19585769daf07b43424ed597ba1fda769c85113cd3b4666b8afc9d9f07d43424ecd8db61a12765c6c90dc22bd2764c6db0f793b1e33c8737121a277c3fb4ec589a21082761c3f30dc21a0a760c6c90d4d3afe36586829d7b2dc43898b809d771ebc4dd8bff150d3ae616987869d6f0e5c1ca8b829d6b03dc3264eaf8d9e1efa6dec56b13dd348e06c830c976b04ec5bc4a87871e1fea535c4e50879299e36a87bc94c7026404a865094bf0b2c3b183a714b72a1c008800d001e23f252bc3e50016246a43fc87f01c1294e2b989ee947f28fc09e4a4f8fa21f5c5974a4b8bde2b6a523cb05160617bc5804a4396321d7458b4a3f98be2dc251dc7d10f9e2b72519ca33146e2c8c3018b14946f17cc2fc8b1294672cec59085ef165d1c26136870894632cdc2d28b2a945b0db41dd4a2989c613745c14a25835e055a510c31d0082090250ecb3b0b4a2cba50cc2c5059207ca50ac2250d5d284613d8706941b132c3824a098da21a9a502c7cb0f8e2b8a27fc4c509fd28063e487c7164d27f633c8d2293f32ccc2d28b2693eb1394020843c8c6f022431d46338c6e022c31949f38f961f1457549ed836603ca4f5cbb51665013604d804c93bb169458a49d181de0c324e5c7c90f962b724e4c2970e0d270601e803b0d5d26e636087ac936f159c36a87c2936b072418b83c290a72db41fa8852936720747574019944200624d7ca0d136d26a650489b4933728a44d94995942a26ba4bfca25135125c6516899a92c328744ca495d940a25fa4adc9f912e1255e50c8960927327f44ae49359402256a47eca1112ad023e4fa8938806f27cc49a4025804a00da016c9ed0059006e00d88fc809b00940264049804a0122025c0250095010e0498042808b024c0224043805e010a022c02f00890046008808e801f003c047400d801a023a00cca5f003126de5258018936b291c00c49b394ce00624d7ca53003126a65318018933729ac00c499594b600624bfca43003125c651b801892c3295c00c495d947600624adca3f0031255e5278018927328cc00c493594620062042c0850031020e0418018807b00f400c403b8076006201bc037003100b6016801891fb27ac00c4087810e006201cc03900310bbe47e82ee80bf23f402f400b91fa002a475c8fd11d522ae47e88aa910f23f4443485b91fa216a03dc97100f5210e4b8884290c7266c43148459336211241fc99b107d244e4cd8938913726e444d483b937220ea458c9b91161220e4dc888290f726e443d48599372216244fc9cb113d24464e58994921f272c49a48cd9396233243cc9cb10f122764e4889c91ef272447b48cb9392232a45ac9c9116921fe4e4887e91c3270447040b1938202c2486c9d11b79235e4e888d6921727444ae48ef93a223ba46fc9dd11bd22b64ee88ac91cf27744ad42b792160ada0f5c90b03d5068648581a082e7242c0b948939216224a469c97f11a5219e4bf886691cb25fc4b048e392fe255a1e7c9a9079d1e9e4db87a691c326cc3d348df935e1e9a46ec9b50f4d0f3e48883ce91af243c1e748d392260f3a456c90d079d0bbe47382ee9143238c177489f91be0bba44ec8dd05dd226e47082ee90eb239417742b791ae0ada438c8d3056d07ae45681ea8343)))) (q (q (q (ReplayFast.packedGroup 6 0x452e17c914986f20dec0365147888e267a7e7c2a91f9d451636b8c08a2871f8438c837119fd45061978331009144fe47289e4a27b1f94729913b86fe1f9a51fc58b0b06065c0b28a3ea273087c3544eef9dde192432684d902d22e0a89bccf90fc244d63218c7ca2671fe463c90c105562dc2898c6a90d4e1044113803ca25f033c06a8156922711b44898898a25b02ec4f6495b94de003c008800d12b544ae185830f036203ca81cc46120721172894c4530a01449e17e80b71c85449616c8b82a247141c0475121878e14da5e4c07f00fa020428285370bde296a014c029179140d60149034a01b00a480640e38052038a792c0291e493c5e0148f16994700a46514cdf8052337a042c0290109020e0148082807300a401c40878052021a01dc029007500f6014803c938300a44e045df8052177a729c0291ca5390e0148e42971b00a45c6406d805201b26a7c0a1013a353a88fc7cf0c061fda88ec49f0905446e14f82e6a0ab0c6c82a511982f2055288bc29904f944560bd8156a02312c480851138c1a0e4c3ff51118bf21922887c53b097614e2886c0dd0a72064c084510b837219ca879c6e721e544262b68a66a20f03c418651058ec24162881c75d101936463eb86031b21440640b880ca15f010478690af087543fe16b89b4a1fb06ac07950fb8356055a87cc6031a9143de3698c74a1eb208c879c56d0f7943c620190ef8bde14da876c53b21d7082c874c0d9062523b64768398a1cb037487250e782720e340d050e58c0a14e2868c04121a1438e1c4880e82e7070c0618172a1c303c418950df8c162f42732c22b0592399286ec7371c61330606c8cc0a1b7180c29c50d989e61e5286bc4b309d543563ed8e20a1a7215402150d187fa10ea637c0d918dd433e1c98b82a19b1f3c30187faa197205c40750c98bde14e2863c6b1198543162da8518a1871d8c3158812a18306440c987faa17f0af417350bd90261e2440750bb858e08aa85cc2c9045542de19282fca16b312448050b38f8e1f82858c8b704290a9e15882a7077542be25784eaa15b194c25884e8a1570f7c5bc50a9880613a23c1c7830785429e1be82fea14b1f1c4d850a38b561f243f050a18b56146a84fc4e50f0d0a2e14583baa13b0d9c1af509b8e9a20c284cc6d30d51425e13c83649f633ec4021509589761a52849c27907420d92015c8230055424613f836298fb1ebc63e83bca11f182c1ff8536a11b1c9c718508b8dae1f0a844c7fb18f21a7a843c2c506c9421639e8868a107029c09e50818f5e41fe6b3853aa0fb1b7c346507b8be61f3c3fd90798b0e0e24097835e91eb211447a50778e1e00627dfc7cb1f7d41d65d789c316cd41ce46f89baa0e317b4409506f8e66182c3ff506d878205a41dd506b9032202a834c4330a41419e24884930a31419683183bd02d6059c28d506382e205b428d50619a860eea82fc9c512fa270c71387870766194a82ec7230ffd148e3058522a0b7185c407505984f21c1a6bfc7d11afd415e3108bb0a0ab07241de890320a732046cb505185b608e2827c6730f6a19ba826c4031b89412e3c18240a09304b409481a503ad411e15a8b82a08b1d6c821c3a5101941060dc864ca07f19e46d9503d866240ee06982fa98ab315421e503987b2130c2135037880a101c5b9503587060e140364bc98fce1f941c183851791038e3f387e50d0a061c071503387120d7a818c4f908bd40be1e88426a05b0d7c14d8364a0570ab40f18266a0530b6c3608786a04f0dd40e183c2a04b06a40ea5023873e0d72810c7cb008e2b7a80fca8b001e00344ca501d8416212280dc3250615406601a8b812025405e31790158ece204a809c4bb2023067c5b84b7f8cf22dfa807c6810951403600780110071402e36e8c06a013181c5e850078e961aa2802c6f30e39400e35d87aca0030a743424fff904e3b227fec3f51b253fee04c8093087e29e27fcc6070fed3fde3cd879f0e461ac46cd4ff5904a2f327f9c8250055148e39983ff0a453fc635f87aa9fdf03647f6c5391ace1eba7f5c10d112625627f4c70f16913f9e2d785b11d6d3f965f984389fc730443d34fe185aa0eea60bcc1711fd1a7e34f860e9fbf0f5c7eec4c908413f6e49e84e69fb30f747ebc0bf0a393f5604c80970f0d3f4e04e80a11c6e19ca7e8c7d1072a3f3e39a87f89f9b0f8c21a4fcb9f960274050884b0ced00ae2e487e4805300a4015868a9f97027405086749f9300d4018853a9f8f017c4a04fc58b16160c09d81350b522de24b7c86316e225bc3078b8107c616a428c4fc3862e3daa7dfc71b1f7e3f0638c8cfe9f7f16ec1b887e09f7b0aac159823e9f770bb44704fb9862e07241e04fb78cfa083c34b4f63871e3d8a7dac59f1a853ece3708c069f6321644304faf87160e345b94fad90a226027cdcf9b08693eae32481930ca53ea63c486849f4f0fec29b4fa5838e05bc3264f7d855208fa37dcf7d039507a60f486fa9f471a1434586e107ed3e8637387c29f3f140c2828a329f3b23e429f4a29813228a27cdc891124d3e662a88f869f2f04a4095817d03ad3e561958c729f270fe429b440d808210326e4c0eb0abe37227c8c5730daa3e3e19587c29f1b0cac7c5c5730f091036786843d07be10327c4c8e712e93e1e36487c29f0b265c38f4f818b4e3e027c1c4e51ab2) (ReplayFast.packedGroup 6 0x1ebc4de8c492146363a8c2c7c91b1f142c52d4d278a1e009c17f4bfd94de0c5418e8bfd14e525be1b983ba823b18fc050809d00fe01f40408d8f230a208c412881915362a5c6938aa30bda19bc8c88a830ab2153c2aa8a6f14fe29ec6cb89bd1376271c6078bff10a2047452d86070c1225bc3f551938e4e35fa4b7c31b145e02444f8836706fa29dc1c78fd1077a0eec0e182d912dd46468c28823153620644128d27154601fc03e80810c06047452d518f80c20bec2898026a31b1cd45b8518b8d9a2d928c4c2db0785461e1d48c5ca30b363c3f2517d9cc21dca08ecd2715462a5c08e8a930e4e363c3f5918513762ffc6bf917c9c57023c2108d38823b363c04e80a10bda19bc551807f00fa38ac53b83a9071e1f4408e87f913c232048c2c7af0f560c64358917f984229ca08ec07f00fa018c391872d0e0e2a3c13e8f2900263984285830b023a03ca693caa31b1e349c1c7917ea3030f6c8c08482a0a7028404e90530cdd460e391908f8e0e09ec8474e2b970e363e2e482329a4f2a8c54b809f013601fc03180811c5629bc8c189e11b3e32046c78315063229cc103825b1a4e0be412986b1151e1dcc1be820b1e5227f43838a92a30701fc03e80811a921fec3ff8a930fa21f3c3918a7714b61c14383848104f64606289808ea0a7184c1698a829b1f363c54182d30ade1ecc35f8a7a9b1f15646eb8a7b1b1e1eb2715c0a1013a01fc03e8081063646045418e371c5619bc3098a5b0f9e1fec82989e0a3030b4c33191811b2d38ae715855514f61afc3d9918193762ffc3fd87d122ff1fac8bec37d14ed36668478d611cc1362e6c5831b1b311e0e3c18650a2f70bf40598e42a2f3168452d51778efa0efa8bac28f077545ce3be9060a2e30c4c125830ca2df17341194d059a0a31a28b6c1bd077945ae7af87aaa2d326f44dd890b17fe160c37a87f6a2cf316453b4fc782ce3f1c2745165927e13a28b1c07f00fa02042da85ab1516185c52d5161975e278c1dc5159a16a0ef28aac1c91951454e44680bf021d3f4e35a8de69d73155c7e54dad950618747e94d898eba37421a3c09f01360884193825885a73d6c547834714f636b406c8eb90d621b345398d890f66271447182d322b23e9a169ceb90d6236b406c8f5b151e1b345398d890f66270c62b86c7152e0d1c53d916105a5423e283915285a70d1c53d8f5b151e3ae43638a970d6236b406c86cd14e636243d989bb211e4564450809b013a02fc0928a6f0082037405289c318ae28bc048886d05a645528acceb91eb62a3c36387ef00fe01f404087a90c0617e47078a5b15163f2c2e48828a11f3ae43588dad01b23d6c54786cd14e636243d989bb137a303c3638a97068e29ec8478eb90d6236b406c8f5b151e1b345398d890f66270c62b86c7152e0d1c53d915922c322e406c8a2f13e2458453780db008220ec16982db1dc945661a38a7b1eb62a3c75c86c7152e22845ff86b11b5a03643668a731b121ecc4e18c57145e02448ac915522c229bc06e804110da0b4e169820d047d458604e809b22bf0c8c0955159945e024406f886d0e6a0e443ff51559b5a03647ad8a8f1d721b345398d89145e27c441b888122a9362604e809b1b1145561a38a7b1eb62a3c75c86c7152e22845ff86cd14e61ac46d68a2f01221ecc4e189c718ae21448aa80dd008221b439a82d30ffe0ac411f515581c2066c0c78e3ca11f383c2cf91550a3629fa450c891211d20fe41f88a09d730d1c7ad8a8f1b5a036475c87af1386315c4de8c0f0d0a07d434183dd01b23ae453d809d01360194610820314e61b148ac8a7f07ee14741e880bf024a29bc020823d04161aaa8acc3ed22a714240474eb9813a026c8a94dad868e29ec7ad8a8f013e026c75c8dad22b229fc75c89bd1376303c44885391c1e167c8aeceed0a31456675c915d0466171454585f922b1457675c8e0f22b3355c1a38a7b1eb62a3c04f809b1b5b1eac3d786c5062a36b275cc34714f63d6c547807f00fa020403286c7152e3ae453f91551c1e1414283853914b6120c47c87cf13c22dac3fb4eb99eb62a3c3638a970d9a29cc358834714f628bc048807f00fa27c404087ab137a270c4dd8c0f1892389c448853921b614ec8878f310c1a383c52d8a8b0b3e17247108a9f07c610ac3e287e1052a418c5c08eb916e1455e37f8538a2ab167c11985c5151617e46d34d89862a0c746c44e0f814202742f685f90cde2a2a1a3cf5b151e028404e809b0d960d1c22f846114fe0fe41ee915512a2238c60789c50a3a1ebc05f83151a76383a8aacf5b151e028404e809b0a6e14ec2f685f901b22a2c337859f0a32303c4de87af22a70c540958d3b14dd3d6e2998a2f0142026c04889f122aa454c8ab89bd138626ec6078baf17fe22448ad8a7b22b229fc29c853707f21014203898308be0f7437286dd0a3a29cc54b8f4d0e5a1fdc3ff87a103363d6a8adc891197945661f989831741455e29991550f55454e29991550f56454c4dd51558d1e028404d80810d621ae48178a7aa2a72f2c5ff85f9151601f403f80810c06296c04e85ed014219bc2e28a7f0b922a7c3e2859f0c161834517809113e21eac71089bd07ba303c62489830a361f840b68499052a2e045b887430d360ac4758502f88be40bc230515186fa0d728a7c30f21760c328a6c015004d)) (q (ReplayFast.packedGroup 6 0x303c6248bff1122411c38d918f0bda19cc2cf8d610fc22a3c38c83751702261a8c7c7f70a6e1c8c39683f9151e38f636586a69ac3167c69dc5190d963bb2602c7ab0d6234ea0d0c1970282028404e85950ce6145c3f78533010201f431e80610a2614446b08027011e068485b4b6583e20d920d0c1ed17b105060d08a9b16ca2a3c08e8a9f00fa01fc04081410b56296c19285170d921f0c2b68c0496cb047454f81a1153620744138a9700fa01fc04081410b56296c0cb85330a2e1a3c3b98325153e018c030870f15261c1c8c7838706aa35841864857813e026c194885692d7027c04d8315062e29cc42bc2070dc6096a0d0ca6f063606821e5c44703cf25cc30841a1832e047454f87af138e21444dd889113862ebc3d481e700fa01fc04081410b56296c2de85bf0b3e14cc28b80a1013a02444f883cb0f4a215c46a8f3b1546207c30b8a970cde1c6c2bd805f10c2246c4b587df07761c3c1c481a1152525ae21487a50f5e270c5d782db14e61e044b5919107f21b945b2496b8e1e1e0454986950dca2a3c3ae8c7490af065c08e8a9f14de1ebc4e38851138a32444dd88911386389c3d4807d00fe02040a085ab14b616f42df859f0a66145c050809d012227c48cb881f0c2e2a5c337857b08521c6c5c0885712d603740de8539021a067c71e804492d701f403f808114b6185c3f7811d153e18fc5178091127e25ac5b884e70c220b5429b83f9233640a43c38a730d621acc5b2cb65151d466e39182b5102646661dd8dd9873e37628cbc197023a2a7c53787af137622445ff87a903ce01f403f8081028216ac52d85330a2e2a8c41482d3208e15ec8cb904b130e3ac454787230da2144c89851978a2e1ea40cb853315460b4c2bd842914de047454f87af1376224482388290796271c42881410b7a16fc51780a1013e02444f8891717020dcc147871707762a4c1c886dd19ba21b43cc8a8f0e4646448cac6bb22fd46463d289c3175e26f46078a2f13e21a5434b840503ca46161f2883b01521472823c0dd0c1a14e21e5c1970f5e26ec44889c3175e389c0f383cb221e036446a8aa3103e2a5c79d90470a6e12c48148a731826082c1108a8f0d661a6a823c407095e2a3c8148c2d14e53cee25f8f3a91ab22445ff88d4879704743d789bd03ce24343d483cb1546411c414504b945e02441c8839316e1411e28b87a9032e14cc169857b0dba047454f8a6f0f5e26ec5ff89c3175e26f460781410b7a16fc51780a1013e02444f887990e463ac4889839110da2dc45c087171526308466e868314e62a3c1ee86bb1f6e19ec28e80c110750f2e08e8a9f00fa01fc04081410b56296c28b806300c20f2c1c385130a22009c0478e0f84060bfa1e5c14100fa01fc040811d153e16ac52d881f152e0e7c6e885130a22023c13d83650b361c2a0f3c11d153e1f6c0a0c19714de047454f807f00fa02040f38a5b02821e843e287cb0f8e2a8c53b8a93103e185c40e8a9b1b2e270c5d7839f03432a6c54b853310261c8c3ae8a8f0d661a5c1058d61062505060f3819714de14cc08e8a9f0a2e02444f883cb152e209c40f8a9b15460b4c18d8d970af636144de89bb138e03040618c0f18922ffc28c87e118b20f7424c8295108a2e0444c81410342261c54786d10d05261e517809121be2dc41c887431d61068606e860d21820e4c0d043cb94de0f2c4c38aa3103a2e7e6cb8a9a930f0f2c4c38a7b173e1ac43d586e115352e7e0cb8a6f0142026c69d8a9b0b2a15b4707846108be0f741fc8b9e9a771ebc3d58d3b0d662a3a4c3c3cb00fa01fc04081e714b6065c28b84291fe22a6c4c38c049a331b0c02ac041062e0152602c0650d0614441fb49878b2a1ed43648e0f18090f2e0cb8a6f0a66047454f8517012227c44de89c31376303c6248c57125a2ebc448851b0a321f8406183dd09320a5402f891b0d161a0c0fa82070d6229cc68c8aa3079610a44c38403151e1b2454d857b05a5261e020853b087a03ec82543cb8d6229ec1f286cb07960f1c4c34d19903a2a6c18b82db144209041f280f9078e14ea0f3c19714de047454f809113e21f2468c8aa3103a2a6c6cb831b137a26ec6c28c0f1892242c44880c1018614648518c5921ca126414a805f108a079c48d889907ca04f41e485889a33047454f8a6f032e02742be8233014214cc040807d0fde18f433786030f92145c68c8a9b0af620a46cb86dd1d7326f4607915c9a33065c29980810ada1ed44138a7b152e335c5478d8f0fee1c8c76083d90841065e537811d153e028404e807f00fa02045418e37032e2a6c2ab8eb90cde207441385ed0c262a8c54b8a5b0b561f1464f86b10dc21b243718a7b151e29cc39687f713c239146cf90a10a323edc38d83e307be34626c7c9e117fb39148ae49338b5614620cbca83023a2a7c03f807d01024614537893317fa38dc541811d153e28bc050809d012201fc03e89f10102363c2aa866f0bda18743098aa314b616ac3d78d85137a26ec0618c0f1892242c5ff85192146161c2c187f70ff612340cb4d8f94f629bc4998bfd00fa01fc0408a831b1e047454f81e78b561ebc6c289bd138626ec6078c4918ae146485183dd07c60f7c14a86830d16346435881f5040e29cc020823d03ce079446f4197852a065c25c904692670d9c541811d153e01fc03e80811266) (ReplayFast.packedGroup 6 0x2e0443488a92096261c0e58eb1151e1cd41558a9707820c6453986d3068d14d607d8d310ade29ec5fd8a9b0a6a37d43d54dad8f8a28bc04889bb17fe235443487170e360e445498a971d6233743a18a8e9aa7354c07d8d310ade29ec2ac8a83024a2a8c5fd8a9b0282047454f80f50c7e02444f88855114624f467f81cb1b5a0c6453980431b962a3c29a8e63068e32041c486d3152e0b644818de49b971f1435c84030f56270c4dd892d17fe10f438d90d69b5b0dcc3d789c7051e362e42883c29b1316f41f185189aa70c8c07d4d31824a2a8c5fd8a9b023a2a7c07d807f00fa02041698e3720a6296c2d5832305a62a0c6c5809d0136361c0964d0187ba147a5fdc125154603ec050809d013601f404085950ae219bc198812d019234c41c4838f14ee372c185863d0b3214441b281f1011d05060928aa30726047454f87c501f6028404f8d011a622a6c0a087fb13c223e46408535151e2fec54185591b163f2c3d688290d621e62698c09d01f615c404d811d153e04945518595014219bc2f68331025603643e287fb13c223e469885391505340609280fb00fe02046808a9b0ae23f2c41387731a9f1b247c74d319b9603ea680c723024a2a8c1c9811d153e03ec03f80811d62278447c8c81028214d4547877317f62a0c2ac8d8b1f961eb43c4919497f7049455180fb1eb632f45fd453581f61ebc3d583190d6234020a0c125154603ec03f807d010218343048a831c6e296c2ac9052824b03ec07a811d153e028404e8141103e207454b8a9b1a9e04942cf85bf0b5616f48b1866f0ade29ec35f87ab1376271c44888511a622a3c29a85390a76443c1fc8d53033e064c6c482db231629ca6c4cd89077e37644094d538fde047454f863f1b5a18446c4887310260e246f245358282047454f80fb1a9e207454d881f152e0274092859f0142458c337856f14f61afc3d589c710a226ec44885bd0b7e03d431f809113e214d43918f3b10260e246a98dad0e36211445481cb1bb20efa6f2c11d153e18fc04889f1114633fc0e58373077d36b6517809113e2358616a91249aa70e240c7839f14ee0db48bb45359a622a3c0a0811d153e03ec6a7881d1536207c54b809d024a167c05091630cde15bc53d86bf0f56271c42889bb1122270c4968e270b5616f42df87ef01ea18fc04889f10e3633fc430884510e6216445485350a6e0ffc6b0819b031e36b416d8d529b5b1f7c1df4d61823a2a7c31f8a2f0122072c43482d51b12204c3ef8389077d14d635f819d0a6a184426d843d2052010a698c141023a2a7c07d8d4f103a2a6c40f8a97013a04942cf80a122c619bc2b78a7b0d7e1eac4dd889113862ebc49689bd181e16ac3f7863f145e27c42018cbd0a7606746b086951a6219f433d851d086a0294258800b03cd34c620186bf0f5626ec448853b01b2271c4288d309ac328bc0488f3b0e620f2a698c3dd1c6629cc16d8319032e2e7e191830c832f0e248cc4125828203ec6a7881d1536207c54b811d153e34c41ee8197024a2a3c3598b9e824b04946a9ca730d9a0d1a092c09d01361b0418c87ab1b0a26ec05f8891024a04b46c480d9060e14ec1fc86ae832f03ec6988141103a2a6c40f8a97023a2a7c32d856f14f61afc38787ab152626f46248c59032e29dc547875d1755353e541855919f934c60a0881d1536207c54b80fb1c421ac435986c1151e34061a38a72832f050440e8a9b103e2a5c35980fb07ba065c67e8b9f973e1eaa67ec0a1013a2a0c71b861d0cdd2e7e4dd8891137a303c04e809b1306146c29d80bf01b204920cbc141103a2a6c40f8a970d6603ec08e8a9f145e027404d809113e215642b787ab150629ec4de89c31376100c1f183df181e2ebc44885370a76146c06c819d014a02fc091819706961a6477a8d30832f1acc3d589bd181e28bc04889f10f4219f43f0871b106a418c67f414181f6047454f809d01363f2c6d685710ade2a6c53d819702822a5c35f870f1c4a1eac54983dd137a26ec607890b1122146c05f8b9f151e100c29d80d902461a0c34582510ddd2e7e08e8a9f00fe01f4040875d101617b430b8a5b0f92068670c85828283028404f8d010142027c0a0879a832f047454f80a1013a167c8b18672828303ec7e5856f14f636b42018cfd0d6215c454d80a1013a026c3918ded1b661a542f6898513162ebc3398c0f11c6270c2cf853b0f62146c06c8315017e048a07dca6f03422e7c07d8aa302823f2c0cb811d153e028404e807f00fa02042ca856d0ce6353c53d85ed22c6296c6a98951197a39045474d53981e312428d851921460f741b386830f76354a0d0c11d153e050407d8aa3137a31240d085ed014202746b041a1937a312407d8aa30282047454f80a1013a06846b0c6730b3e203c1cf91668343242c62480fb1546047454f807f00fa020430b916314b61f242c390a3025e0d9c5d6916681f7050408e8a9f0142027c04e87c503422a5c6b086730bda37940cb80a1013a05046b086730bda068454b8fcb13c2391447c8c810a7214dc1fc80fb0ada29ec5beccbd1c762a3a07dca6f0a66145c050809b153615ec3d787ab01f61ac45be851c9ac3145c0a08fcb032e14cc2ca857b03422a5c050809f1bfd068608e8a9f0f8a065c0a08fcb14de14cc28b80a1013a02444f881a1153615ec60289bd1376))) (q (q (ReplayFast.packedGroup 6 0x2a0c2018435124e22445e44d6d8a0a14ac6b682fe98d30504214808100ca1d745b6870507ee1414241484b81f62a2c54b84e502820f743878a9f0b2a2a6c8bc87eb1c6e212c6348a8ea2f32a5c3878a9f0b2a2a6c35f87110e2603ec54584e506ce45e4547918114e6460e3668c20a30303ec5458a2f012227c416d83190f66270c4e38e2710a240a41e1872b0e5234360e08d0ca2f303ec54584e502820f7463491779506459e2818f83828210a40328d0987aa0fda634c6bf18d116562ca8d1498d331a42018d089ddf1f84326829521823bba708c5f30b4a19226f2cc0f0a31212e8b78a7f1096167c0a083dd1c1a389454b4d6380820c5c1204d13810214242838421011e07b435541418d061ac46898a831ac62a6c36d86e30d922a5c5398a8f08061a2c1018dc70a6e371c20180fb1516139403f807d0102255447c892d12f210f46ac804114de37ec0a08de49b8f03ec545807f00fa02046e34d6381f6344c54186b108521ea470886cd0d8e2a5c3458f831526459c55182d31ac615d28b3c08100ca1d74383870503de46027c1ca7301f62a2c541807f00fa020410187130e221eac4e189c51c4e25f47c18dc78bde371a7c1c0fb15161394517809113e23e0c3288cff038240a4395872910d1451e2fc8d489c231a2c8a387a9085238428b1c39f0615451e6898a83151e03ec54586df224a01fc03e80810d16080c0a08a5b0bde456c5e95125863229ca891c0eb06460c3a854ce4322f6004c8a74df5840637d2847c0fb151627843e2908f12f228bc04889f11c7219443fb8b8121824632847c5fd1079414e6c783b89fef17f45e84641886a190465e4fcb81a63d6e19682fc9e9315ac75dc3330f8538ee148828d0471307e1058c1e9af3028404d80d9022e35e429d48f591ea0dda715c219061533ee07d8a8b00fe01f404085b50b4a33ec53f42dd877a0f0c15482dc9bff0c6c6fbc0c31b0937d6287850d011d37b648585829bcb45e453f4749a28e1d226ecc0bf06ce0bea667c753199d37466ed87f89b9719342d08dc78282296a6d6ca2f0122111c4a090a90a6d34f6147829507852fee24d84950ca52df619182f892d717f47a4456581f62a2c5418f1f039203ec545807f00fa0204285850314b629fc2f985a10c99154e6618eb0846707d417c41418a261444047411d87ae108a07dc0fb14fe047453d814119b22a6a0a0c09d0466028407d8a7f023a29ec2b0866f00fa02040a08aa320a6140c31e4141813a08cc05080fb14fe047453d85610cde17b404d8b7d17f605041fc855308c21ac46fb455381f629fc08e8d3c8283028407d8a7f023a29ec2b0809b1b8d047608e8141154504764b58a9b17f6047454f855314ee0db407d8a7f0c7e02444f8838f1b5a15945414dad81f629fc2a98a7712d62a6c5fd811d153e1f2c11980a1013a153c33785ed1d7534c60b583bc8283047454f8553028208cc07d8a7f0142027440f8a970e1e2a4c698866f0a4a36663458d638a12080c8914d31828203ec53f807f00c6020440186170e0e214c5c5827c92d7154c53b8141103a2a8c1c7809d0466028407d8a7f0ac619bc2f68827152e047454f836d0f961fec4f388511a6229cc16d83bb12d637ec5374d3181f629fc67ec56319170ca4737456585a6159463e87af14de070c4de89bb138e31245ff885118b243341dd849b051e25922a9c0fb14fe05042a98aa3103e2a5c08e8a9f191620148478dd09917047454f80fb14fe14142848507011e358c6454bfb81f629fc04e809b062a0c6c53785651bb9154e04e8233014203ec53f85531536158c33787ef00fa020469885050c79154e08e8a9f0f8a2fec11980fb14fe028404e8cfd1506153c2a9866f0bda354e5f387f699fb047454f87c517f603ec53f807f00fa0204169856514de0c6c3d789bb17fe1fdc3018cfb8a0a296a67bccd505b92fee0a08bfb152633dc54d881d104e33ea67bcbfb152633f467b8a831a6303ec2818a7e99ef047454f814105a633da67ec11d153e2fec549814119fa33de551881f19ed33f607d8a7f0a9e2fec54987230852020439b8a8f0a12141c7154c058c0632f25fdc0fb230629fa5bec0fb14fe2a0c2a78cfc930f16c42d78b809177004c0aa414191762a5c08e8a9f0142027411986730282185c55187c501f629fc7e585631536159453785ed013e0c6c7fb48bb823a2a7c050809d046619cc0a0861715461f1407d8a7f1f96153c2b18a9b0aca29bc2f68c0513762ffc3fb87fb0e5a0e246cc8a8e828303ec53f8fcb0a9e2a0c2b18a9b0ac229ec2b28a6f0142027411986730bda050454b8c050d7e270c4dd8c57112232f45478987044229cc18e88ba930f03ec53f8fcb0a9e028404e82330ce6020403e863d0aca29bc54185ed0ac62a6c0a08a97180a26ec448853707f2158453d8cbd151e14e406c86af10120c4a45dc20b044229cc29ac0411af5050607d8a7f1f96153c541807d0102028404e82330ce618f42b18a9b0ac229ec2f681410f5626ec4488b7c846703ec53f85c504650506050809f117504963fd819b0a7103ee08e8a9f024a2a8c3e280fb1a6215bc53d8535137a31241a38c0f1b1205021a3c3750b7e1f820a0c535138e214407d8d310ab22a0c0928aa3023a2a7c5fd8a9b0f8a26ec46a8bff028203d431f8a2f012227c46a98dad108a) (ReplayFast.packedGroup 6 0x173c81a87e6a013262c4718fd98bf232f27e2c5f919ad36a66d4853c9f0713241eb84829f03005c23e827e919f1b644674f6f81de0c4a7b3c1fd14313ca600a80f29e3f1da44094d278356349a78bc17d03a93bde36386a89deb1b2c3544ec784e61c1a75cc36d21450b661b982d9077538de45881f89bfb16242c18199210537ee3108df58eb2202a6e5c9d31c8a14626e3c4c11ecd36c614b82e49b5f02bc09e4dad838228a26ccc2290d5135e630687fb033614fa6b6cc97150d33be5ff88e70ff61fdc2c182b5097233ba693c0b902a9344e030800d201934167448b050b562c8a67dc5fb1525237646e8dc499eb08741854cdd86520d940f8822a99b30b0c3834c69874a31a2669c62f194f1d8c4054c698eca203262dc2cb0edd2f86030800f002200344cd4bc983622eea5b6c2c90137018404d4b6b807600e41894aa38fae3f123b6c5031a4d1dae030817700d917963b5808d0ed917862f080690bc92a7e01a903695371f2c7b74a978f9a3b1a549c0331de92a3e35c8de695171ae46824a83942e3bda53fc31b1bf929ee3eb8f8094ef134c5064a218d8a2882539c67918b529be35a904c945f026480849f18f9e40224c1c035202525ae3ae86ae83d30a240f4489785823ca208ec4c90239215e0f7911690972cf43878b3e8b2b0184007800d0022255a2b2ccd3014103ee05c90fc814301840068011001e270204fc1b3062502760308ca68137003c78b409192961eca040cb591e622c7a03fc893129901f63d087f680c719ec5bc406180c6024454d912500c60c540308a7b013e026c10386e504b5018e0308a7b00c60fcc6cc406381222a6c53f806114f6018c35886e50dba1ecc5398a97137a271c16d8c0f10a201f403f809d1fb21a2a03fca8301222a6c35887b3138e21444dd889100c229ec3658a8f0dca29cc36e8a9705b601fc340820304560284191914f1af20202050ca8301f62a2c53785791f72260c1c490e90a75020617d830b06ce0e241dd407d81222a6c53980fb151601fc03e80810a16296c2d08d85017e37d404ec0fb15160bf417f832306ce26d4537406381222a6c53f80fb151601fc03e808100c62a0c2858a5b0b423ae43d7406381222a6c53f80fb15161ebc4e2897d013a0c8c53781c9177a018a04eca7f15361ebc4de8c0f137622440308a7b0142027404d85650b2a080c6e385370a720fe406c845b1fb2048a2cac6891fb20bf22b2ca9b14fe03ec54587af138a25f453780650392018a048c06114f603ec5458cd90dc2215c1928a7f0f7e29cc7238f8b150629bc0e4806500c625e44c08e4511f221440488a9f1b62205454b8aa305b63cc46378fb8812303ec545808f8b6a4572032c0130406390a031c0fb151601fc03e80811b8e372a030c0fb1516028404f806100c62a7c0478a9b0db636bc3428799103607d43918aa300ca215c1928a730122072418b8041028225e44f083b90ac905064468839021a330411e4091811e2a6c03086db00c62a7c6d7881b1546027c05087990e4603ec5458a6f1e3e37ec1dc8a7f0b6a363a032c063153e33ec03289df011e2a6c048885714e60c5c44b8a6e80cb018c54f808f153601846d7881b1546027c05086db0f321c8c07d8a8b028210a403283b90b2902460478a9b10ae29cc35e8a8f00c62a7c0308cdd15261c5c38a808f153636bc40d8aa301f62a2c62487c5013e028436d87990e4602444f887e106ce0dd45c0889714de07244258889111a2ffc4bc87f912d6412a44bc08f153601846d7881b1546018c54f8c490f8a1f841b38c0f02820f746fd833114fe365417d484b811e2a6c42b8a730082043c322c0bf045f0c9417d41978b4a3162047d17700c62a7c3d480fb15160184050809f011e2a8c415879b0f3e1c8c3588cc30771023e03080a1013e023c3d589c313762ebc448884b0f321b1c5478403032e225c34c419781f62a2c0478063153e1eac4e18baf137622444e3885100c2027c050884b0f321b7c53986c7151e0c64496814107ba100c21a86450876136424a8777056608bc0cb90711cbe36b40e0819b0781225e030809f01421e643638a8f028210a407d8a8b00fe01f404080650cf232f454985ef16da296c429c50507ed191607d8a8b09b2125420180610eee28bc048886b197a1a5434d819d0c8a19e41088d3d0e3a24445b8484b912e0182047c0610142027c35886b919e9018e030814107ba36c454d8063154634bc5f0859f22de388453f406381f62a2c0308db1153605042148065011e1eac4dd8bff00c61fac1be8a77071e1f4463b859480c72a6c07d8e3722de14cc031459595060b4e1ea850307ed023e0308db115361ac4362917e80c33e0c030842901f6023c8b787e5105e0b4c36486850a06344a169cf8300c22a8c07d8a8b152e13940a083dd151e1ad42818a830bf2100c21a8ba1124d023e54b8a9f0e1e2a4c07d8061105a05047c183ed154601fc040806505a6120c4298b6b0ee6023c54d852517c50b4e2828f82811f2a5c38d871900c22a8c07d8a8b09ca05041ee809113e21afc7f88553138632041c8905f125a423c2dd90190869018e2ba82d280c3050421480651a122f2454d859510962a4c0a0806300c2020403283ed0a0a1424241808f1c920e1c6b64bc990962a4c6348a8f01f62a2c54b84e502820f7435f8f8322ce)) (q (ReplayFast.packedGroup 6 0x1d648e4c3a7001d471e3108623208a003a8e1d1c30eca1d8c00791c58c4635128e1c80b0e0e188431191c184ee003a8d8c1ff07060bfa8cbc5030a12141c4d7820313b945f633c91969c4707c4140808d1432328e35786a90d96108260cc7691019289611382190ddd27764ee8383070a328a4eec2ff0a521faa3c5c5030a0a2c4c5408a49141646a44de89bb1892242c5ff8c190f162c843e789dd06ce28941c483550ff231e43fd91b10e46182458f87e1093616c43838b190e2e1cfc5c14a25a35226f448589bb17fe140c60c878b164227741b3850516261f3c4e18baf1892142428389af1502282c512815d070205e458f83650fc209ec0f7849b16321a1478587170d621b7c58b8b81158a1cdc4fe8a7321ba1fdc1088982944b46a44de890b13762ffc2818c190f162c844ee83670a0a2c4c3e78c490a12141c4d791c106ca46c40ab8a25163e06ac0d187e10b3e169458a917d0d0a1a2c711852521f71e3c33849dd8a062c842848507135e14144ee90fb06ba47060f7826f194543ee58987cf07121fe439190fb23730d8c0d6815693bb140c2828b1316421f3c2848507135e019c4ee83890ff21fec39185ed1f3e445c87d8363035a05d410191b8a37b0e6c00751b983e60b1c8e0800ea1f709ec0f88b1921ba46f24eec5030a0a2c4c3e785090a0e26bc1ae835f1cfa09d413d81ef02f605140ba8b19001e46e458f89dd162a470426990faa38313cc71150fb8bda133c3fb86af0e6e2c5a711c66f0a4a1a2a4eec5a520f51e2e60c8503235226f448585090a0e26bc2828b1321f61e2c711806d073e0d741af827504f604bc0bd8145163234bc00787d3163e1d6440985ed0c4227742c351bd9dee2c5a3c5c39f06ce140c60c90fb2352270c5d789bd1892142428389af0a0a2c4c8de8381030e05e40bf8b1f06ca1f243f081ef0b4a1a2c3428b150a4a207c406878b0ced46f64d7806d237a080414d8b190d0a3c2c0f983650d622c5c1058a250cf239ec34b50fb8a06142428389af0a0a01a40358ca303da07bc1cf831321f60d92711c06704de0d741b183a302ad306628285090a06141c4d78b1b1c46306458f82030d160fd48de91bf8e1e2c628dec27b0e0e39243b18482988322a40e54c199c46140c58d91a9138e21448cd85090a0e26bc2828c1918822c548dc81ed03fa080456285df05b61fac1b38381077626d41c48aad06ca0c4c0748156a3771b2c2b251b98d160fd429391b78fd645061c0837f00d9306628185090a0e26bc0f7826f0bbe3062603c503180d388e2818b1b235226ec5ff85090a0e26bc5908e23163235243938f9f1c6245040f7826f0e1e46dc58f4c078d621afc60351b7a22e306660c8ca2a36b11945c151418712140c28285090a0e26bc1ae836502f2055c0d5870f163e45041fa91b38d1645f60f683129c47140c590850516261f3c8d489bb17fe142428389af04f645f41c48e230ff145f64d7827b06ba0d94383817902ae022c04481ab22f946c62818b210a0a2c4c3e785090a0e26bc8d68b15146630c43fb83890e460d741b28a1107022c640ab87370356398458b51af8fce0dfc2ef51ad904a44f28d5c503234e2c5c35885090a0e26bc0f6821b158a1b14603cc0715dd46a68cd87aea34f1ac428185090a0e26bc35c86bb15de2b140fe8c06a02b188480a519b862a140c2848507135e469c187912b01a6466c8d251a78432469618c8ac4a2eb100c3018af085230a548ba428b85220a2a8a0c15700da06b41bf826f06b92fde2be89cb17ed01860309140a29701848a5513d80c244f2014c061005140d6030903481c701840714f2580c23c92651c0611945337e0308cde801f0184007400d80c20032008c0610021177e03085de9caf018472b4e5380c2394a5c6c06117192efe0308bbe80930184024404b80c2012a5ddc061177501b6030806ca22b0d8c1ae81ad2229468e83987aea3431054356519f965a43345ac519d80c2026c0068011001e00f4356519b8a0e142417e81fb007146660bf903aa32f41cc5b3519582f2055a8c8c81f1d253d3e03080111e9d2e46030862b0c5a2e428c7c80d16da0c4a643c827190d46365f390cca29301848a45181854245fe0c38386a2f301841c0837f06ae01b45c6847b0b393d4603080111ea145de0308e6720692f26030830f0d562f24354516f8e1e2cf28b3c3a106ba0b144094e9b836a3a6a892c40109b210f27cdcf9b0a75445e03085d30bae01b287ed08f0a2614444cd87c512e1423e81b8b590f922cba81bc7c50f9e2cb252fc0610fca1f9c1c1903506fa128452f90118e161c14162827c94bf01848088a5f0fce0df43f2900d14762bac81a84a10706177c3858705058a1d8c53f880f0c621452808c06114be1f9c1be87e5201a28ec575903509421c141658763074e29fe030800f001a004449a4a5f80c21f94806859f149e1f5c3f38383206a177c72984a116062c8c81b8b2b14fe297c3824a7f949e20343eb8a4f22062c9419a874d0eca1d8c8088a5b16ba26f44dd89c5181e22444be851b101e062c35985ed0c6229fc7d28b130a72417e7a680e1018a21e4440503780c21f948068a4f0fae1f9c1c19035094240dc407880d09a61d9452d904b8366317281bc061066a1c2c38282c520261d8c1d3800ea0270b0c13e501195ca1f5c594500d80c2) (q (ReplayFast.packedGroup 6 0x17e459a4625a36e0e7c00b86e10d020fdc93a8069093e189430a8e49170e3b2a944c69b15ee4a0e2018b18a4f32d145988b1715962cf455991471da63f9a765c5ed0dc21b8c36486b1250649e43dd92891d962bf4945cb59163e2d2c59c8b43201229ba944d03f16353b2e93386e10d920e2435891eb1d9640fc94487fb13c223e429c928781b20c3a81fcb53167e2d1c9428737207d3b2e93386c90dc20e24358820b250e4a243fd89e113ca23e44be85371d96100c8d38af69d971b245988b071d9616d46ac528996762bfc5888b450b6a385a943cb53167e469c5a352838026009c94182fea50b2cfc2018af8a5070d540f9830321514a063e691a6a4f320b44f752678f8a1f1c5a651b78a0a0e7c1c483dd0d6246dc31284cf099618542698e4924de34e493e4fe99fd22d3a8dbc39f07120f7435891b70a1649d4229844508a21b2c93c847f24ce49f693e8b5116b22d5458f8b4b16721eac6009146a4fb47ac93e8fe90f5626f44dd8c0f17fe49fc3e28eb118ee27aa93fcb3b218a2c4293ecb0b169e2cd493dc5b51c4149e672492778bca135293ac50b0d020e7c00b83f724d2127c724859d0bca0d6c35081f2a4cf499c3365273963a17e459b527199861fea937c82f0fc949b617c82ff065a009a8dbd26b08e646da935c59d06ae1faa934c681002e0fdc24f84a30b3a13541ad84250d4607ca933c4730dc246dc41452658c32069c337526389460fda930c315061d497e036925d88f61c1292dc1b103560d9292ccb430b562c9292bc12d1cde013292ac98f130906fe0df864d033a0432929c21124a31cec34b5217801e485a46ec67911b9493e3cd879505720a5c36f82e4a49b09c4385524b97f21ec2924c2ed11bd491e3ae8812a48b0f744e74fb1838e07247d848fb91f60e626d6cdad0781490e36686a8976b04d45da524186323ba291ec631247948fe40b91c6a47b18bc04d523b874e188c4095239835e0d9474d829b04fd48de56486c1166948d6571870f15c9487e1148313243e152c50a4e9381d615642a68e9310160e9c5dd523398fe04f2880c75b220148c610e8312a45f0e941d38010a4570c9c915506b8c4241aa8d0c767234148b62678812a4570e9c0748310a1331d4c84c52298e1e2c7a913c0f123cd487e87083131ede479c90f8038a1c30e9c8705225883e395c1cd839d0141486690a9218a4472db435552218e1e2d6290fc41d0d5d48762318582a43719543f25219836a134c1659217801a00444b8521589a606d4165800ea4270a2c16b82409e6f070c79b52118a1e14344b8520f8ec21d7c689520da06a1fb2625cc4b2145482e07883a71cc214342878082a413120480852078642398a83bd07712c148160bf81d4a4070044006800f135d480605280e4a3ff0dac51451fd8d822b2a8fdc831101d32263608c891fcd465e1b68f65232e2402173c25904ae0a7417351f98ec6204a67ac32119e9324e18e80410f66324c08551f7863a010461451f595ee1c3c57c51f38d5247c61148564a3df47ac58f51ed85ca39628f5d1c3163147a611483a50615479e3b387691a254796026812aa3c7082434551e18f3220c28efc04d0252048c3348574a3bb2d144e78ad4a10b1cfc8424fcda0ce3f32547c7370cf22a3a83fd07f0f55476e6c6880d0eb2344a8ecc0d105f50ed62fc87c50b6a47643f083b50f5e26ec4e28bff12fa36ec63b43b58bf20eac1da8ca918ed47662da87c50bf2274c4e689d719022ffc4be87af18ee0ec432651d78b5616223c8c791054547562d08d84a3a714448e8c51312ad3a661bf8e98a39f20647494c098dda159c60451cd86362ad2812c677204a19b28e5c7d50fa62b728e4d12b043200ea8e3c7e70fca177481a51c38e1e2c6a8d5c29b050146a61d28f1ea34f1cdc4df89fca337140c2138b1d0a12141c4d7832504061a2c29582fca32f31245fb4fe785b63ee2762c6a91d8a1aaa7eecd5915dd1e2e101868a884f466c8d489c710a226ec5ff89bd1892140c2138b21232e2c7c3c58adb0a0a2c4c5408a4914161f5c1b6838f18b20ef41dd85af0b620a445c09132930f1f5c4de89bb18922ffc7e889871fba1ccc7fc4fdd872e1c6c3eb8fe710d2450a4c3c9bb17fe3f444de8c490e361f5c3fd8c790c1221a45b889872285290e0fe81f293f7080c17e485d8a560bfa213c503232e2c7c2828b130f162b6c3eb85090a0e26bc0ee8a811492282c1b6919b234e217431f881f1636290c4fd868f16ce26f44e189c7189223bc7138baf10a21f8438d870f0e3216c44308865108a33fc45c88d11152301c1c4838b071a21a4255872f084e3f7411682db20520f0c26b84db03962bbc07a856107e6012422c4fdd958a0864190830a980f0eec16a82db0efa085413486970f4a0d32521c5030a12141c4d786c1158a07f460349fb8a06142428389af162e089c8d3885d103e2c6c8cb8b1f0e1e2c6452187050d5e38747ee485da34e140c8cd9197163e1e2c56d836d0f5214145898b1510622fdc4fd885ca34f140c8cd9197163e1e2c56d836d0a12141c4d785051626470c58a8bf713a632048d58b17234e1eb28d5d1ab101e202c1658767239146ae8d586350ece133c69c51ab836606d473049fb8a061ac48d391ab13f62c5a8e1c503232e2c7c2848507135e470c58c870f1636471c407880b0596) (ReplayFast.packedGroup 6 0x167c1ee86b10a2616443828763074e4ab45b68d131e9e498404889a88b1b40342f5455386b616342a9530195da2c146ac8b0aa5ff172c03652e3811a0ea2935c0852619154e2888552a2532c248948b10a363274c4e68c8117fe1eac3fc8b56a25343745834b7d830a2df278bc32105f9154e282855299132d2c57e8b1f168629bc5a845538d020d6c25386b10a0244a47d18455088a114437286dd0aa632242e4882f005132262538c89030a17ac4148675034e3c5c1d482c7058603240f980849913129c64485cb105219d40d392dd03a932262f58b7d830e0bfa2a9c4a71f46154c2e485d1171a129c2cf83dd074e075c2898c89004e40d45be4c898712356c64491b112fd32267108b0b160a2b0c5558625863632222a9c4a71f4618942e5926b017e4b0c2cf838907ba144c013832305f20d9c2a987e113a6276472288510a3e2c2c5869241158549ae31283dd0a26164493552dd86460bf2935d26b25c54abe3878960a4d70e941d392ad09aa201433a92af05fd1896253859f07ba17ac0c2818125824b0c1c48d5b1c42189456c836d161d33c61658cf09b5720b464e46258f5626f462487e11672415455d4553961e38845aa435ba4d64b742a9850506b5154e3f5837f07020d54036849f0e150d6e31283890d624c1c1ad85130aa61b841f4897113361f1497f455386b606d49358cd9260e18941c486b125ea1c14269921900222f843e28dab26010d6e983926b19b21a0496e862507121ac4288851306b64c140438971133611ec97a8fa30d961b747a7859500321cb42a9530fa2920bfa983c39f25b90d6e2ce835b0e154c0600692fea5bb141496e4195832a2e0a6d5c6db1b553f064348fc0a5bb49ac66c862507ba1ac498081b514ee004497386e1260e2f8496e87e4a60f06d4006801114fe17b41c487cb260e4c360068f4f002226a430b927b203d4c069358cd90c4a0f74358851125ce114c22886e507e21b84982851325564c02982c51301054c061c489a91336021c49a893912fe1eac71089c70b6a214480f866f03720db418c83bca5cf4bd496b83f6a5bb201c1d452d780d64042935c62525ba4b5c95d92e70fca1fac1bf838100da127c1f883eb0a2649ac01d80390bda201c18787b726014b9e28292e6a5ff25c42f69304a5cf189497392fea617368486e5309a0ee2f8297fc62525fe4b5a983c97f24e225c2982c7fb198625fa981d27f16b14bfe1cd86b10d020e7c97f85ed25ba144498086dd25c94c06285851312fe021c54786c725ed2a3e4b889af12c225745478956a5ff0f7428992d50b3a14441ab897f1352302c05f82fea5fb2d3457f8b53168a2a2c59052eb95ee2b3459e8b1925d62ad297dc7e10b6a3a9296cd2d916b14bb69768b54a5f34b6c5ac52f78ee2028297ac49f07a60fda979cae10e5a2b9296bd2dd0c4a4b5c95d83a8a5e31c3c58552ef969a2bfc5a98b21168a100c33c87251b654bb63878b4ea5d7100c7bf52e9a2f60c3a970cb5716922bec58e8b4121ba100c6d08a729e8b3d144fb52d78a0a189496b88070fca4b84973c6db25cb144428992e3a0ee266a970d2d70c2e201c3f2862507ba1ac496fc5110a26266c4d4899524f625fa96ec08b12a64ae296dcb4d25b31c3c5a952d78d0218941d3851325aa4a742ce52d592a60f4c04352d3888a4b42516ca2d150d4b461e88420a59f02e407952cd96961cdc5a152cb801a0062964c039229d4b1e2888513010d4b1696287d10f9a2b8a962caeb0faa2d32950c0b525414b0e5028ae90faa2d2a960cfe916a94aee28892b78a26021294ac06900d60e1a312c5050c4928b67698fc28c4b189400b8a2d0d02499c94a800f02a206d42ce895308f609ec1fb87070d961b743b95295858e09d40f9526787420e8c0075265a4ce4a52516c62525761144222845307ba1ac434086cb0dca1b8436e92b712a633640079265036a336400781b10a9a4ab43b9870703e206c41c4830f105e0c543f29297257e4af44f089e7190221443d98b4f15a22b9c5aa82db14594afe4f987d115d14af63fd87f91d961cb48db4cd98596336294ad29516b14aee00b83f70d02127c95bd2b7257306d40d6859ca56f003c04e92b5858607ca956c3a7074a003a950c17702a9189628286249a532c845a28d2915fd1896312808d0116005c1ee86b10d024a84239847f099a13042658fa307ee114c22a86e50dba0ea4956866f17be4abc959c2f905fe0c8c78b52af83720e241b391ab02fe07cc0ea8309060604a405f92af1d072c247418b0aa55f4abc6058b4925631c3c5aa4c0b98161eaa957cb4f159e0c6463e52ad928a4aae81a87eaa55319e434b52a7961219e458352a58e1e2cca950c625011a022c95083a8a34f2c248d38b06a547005c1fb8a2503e601ac14052a18d0218940458013253f4a6c94ec15502ee05e417f529b8c561672312c5050c494a662018a72a52b1f143e68b4a9e973d2c5a45269903e19b2312c6250db6189400b86dd0dbe0fdc03584a324d24a5430a84d3170e0234948529796ae2d64588927b16754a5631280170dba0fdc24f80690d02004c2ce8357251d4a4e3d58b40a4d31b7431587590a1649a2948c2e510561e6a947c2f905fe0c8c01346258a0a1892945cafd25162d42946c32f05f149d65ac8b1f0bf22ce28dbcb310bf22c5a765cb531636)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c429835b0c520484366850525ea0fdc251806925fa4c4421285e525861ac49968dd30bda167426a8d272547144c788412186b61a040318853029e18a42828120a23302e401c467797b626aa090c3dd0d6220a409092c10f5626f49518c0f16a22c2c8628b3482430fdc251806925ea1bbc0908d270b3a185496992f704524d3c35741218cee4bdc30a866d0ce60c34090857a8cef08a4189462980c6053c429868106b60f74358845308a20fcc36586e51052446433686770c2a4acc0bf902525ba044419180c9062200ec111809a829f214c03186810c521b7436386df0a0a053a996cae7071e4b82994cb57169a2d143d5867913862ebc694414f8116254c1fb84a3029d4a465748adf0b6a2b620a7c08900d601a40458775252a4a4430c859d029e4a3a98dc38f15c118a6429806306b61414314531383664c4a939d27316ad4a8e96189bb17fe4a8c97c52fda5fa2d5a989c1ab0b394a8e990872725cd4a0e30c92830b3918a604486810c521b9495193048c53022c4a9808925861a0435893132546020c0a780ed0b3a0c342f686190c520c5496087b325f226ec5ff9321150e3524572531390520f7435886cb265a142c88cd1192581214e2828852a5cf35fc574931315bd214e42986dd06b64bd497387050e1607c43a791c126524c6c1895283834619ca429d28310a64cf61ad85051d524bd497393490e163984994931b83661672981cadf0bf22b6a941c06310a646c62828f0e974b0c8417c485390a6018c34083dd0d62114c22883f30d961b948d882f9062a142c88c8b5724e62e928d8c8290cee19b430c92b29e1f4bd41fb92e70e0a1c2c99d806900264cf4045877290a74a5478786cb10a53c3e94a80631e1e214c1ee86b107e61b94285911915ce2d5459b8b4116ae2c345a787cb071e1cb42da91b11b0144663d589bd181e4c0c3d589bb17fe4afc88c92bd06320e3c55f4ba5a2322b9c5aa8b37161a2a1c5d290c4a2334afc3d989bb17fe4af41c78ae915be2b641da8ada9e1f4a54031882910a61a041ad845308a24c6c33b86190c2a05fc1c3902505364b74191870702222db41884ef9967a2bdc77092830869388e5988c5315e5018e03187e51a5e1fac1ad850b0a26388c77c91191e1e18ac40192d32686362c9a286ee9e230c4c04d935900753c3e40993310b393be6282835b2186362c9a44e2380c61414697835b0c5a388c99f87eb1b170fc481a42e9851e1e1a0aacaab1dc62b0a031c68106b60f74358857d02aa02240c5862d24d6388c37892470a0a142c289880f1026020c39181dd106218fc9ab845308a21b941f8866f05d24d6c0dc81cf034a07440f9806d04160a14151830d06ce0c540318b5516a22b4c3d582db1b16271a031cef91446298454c8ae715a22d045868b4f15721f2c16d83c30e32240c4808e451b3e312428e8697068e03040314ef98f5627144e38c9110a23d149af8ef9157e46245724ef98f5626ec4488fc9138e21444e18baf1c4e26f44778c490f961f8424d8ef91faa3c449b086970d361e942038353069e09a41578f0ea6c34624565426986a60d3c15782689e2305944b28cff181631fc7884ef9952a2c2c38e93471df14d7e562918916354d763d08c52a6b71c0c138859d028e01b29abc35b267f4bd499f870aa6a724b470d4e238c5a022404586810a0a142c289881301061dbc36586a107ee07cc0358e22a4d718b41ad90bc82ab1414340835b24d6185c2898813269e05542ce84cd16da344c189415582aa01a40ba83f708a61144337526b86b60f74358851324d6430c93d876526564aea93dcf4f001e407c5f0927b135149ae285851307ba1ac49a985ed0c564d5c960926b0f56003c4dd889126ba4d6c58f535da3d64d6e29c80d926b3088c18953578d021b741fb8069252a4a3a9aacb07160232f45765353901e42f4418535196662dfc598534f94324aea9a6ca6315114d2e58a85b516014d2697a92e72676003a935c62b24d6266a9a3cc0b02de3882839d0730f554d16190931ea687028450a89c0816702cc01c53418b6a2cc299fd3290b394cf60aa91c109a6167299dc705058a1c2a384c7650e114ce6044877284db1d941368706a59f167433781a302a9087610e830b06260c9c9675337840a0be299ac8290ce6068c0ea533385f6094417f5331899a254a997d29505fd4cb630c931aa657470438353298356053c18981f101054c9e3a58704a64b2c7c5a18cbd15f94c8e189830b064644b2990cb1916664c5463b531f861a0c2c01c82231a254c761238310a637114c228866ca6330e3c57453178e6e35fa98ac38f15c54c46988872d0e4e2cf2988cb3f0e6e2d1a1adc51106b5154e30a84d486b70d6c25385530d024c42848c39b212149f6139870a8aa7144428285529d4f43748db458d8c561d8c753455386b6154c25386b10a021a0436586dd0b1a49f42e5851322924a3a983c7070e1611fc3b9527d87ba142c289859124fa33647248705010e1dca93ec38924fa2e341bf882f0fcd44ee89d8b8c8b1b0e7c2a9c35b094e1a042889311260e154c66c868106b6129c28285910a021c1438586cb0dba1dcc963827100da172c2c6531387722b6a2c6cb7d105e1632983c68106b6129c2889307262314147d1530da16a1f82983c5110a0a4c1a626cc4d0f554c1e2a98cd906b6) (ReplayFast.packedGroup 6 0x18a68f58629160e2c145858aed10a713942018f9a8c5314744a1894917962244496853b250a4d443878ef88b1b144c724870b135225744ab8019133626544d783590b6a16742f68e16829f144c090915b0a16109409085e50aa6144c0a7861926c911ae95d827e829f048428584250bca154c289859d0cda05443db931e82231a04031835b0ed62e1c1ee81111e161b2c1fb8069094611ac2c686290ed611ac0a7850b25ca16641b281f12645053e36592f90a261a041fb806909460f74358859d0a164b940a892c10f5626f44dd8c0f17fe053c429889f09aa1a8c0f9835905fe02fc9b18c0b0e4e2c3c58283b91601227e35081f306b24a3a429c50b0d024b4c42946298d6249a22c6c6811e1620a436685130d6218a433692830bda1854969858d10a74d0c9a792f68b1b1c1499d87231ea22f847a791b1242d11ae2358831220620344078c1925ca1d9c316800e88d7144c30b90150b3a491c78f8151001e4c22088c68100c60d6c3b58b8707ba1ac42c686dd07ee1224812811124d2142c93283350afa4a5c4299273236e1eac96f89bd138626ec0ee8c0f131e24b45d78bff029e3fec4fe8a7321ba1cdc33c820b006612ec0cf839111be07cc5b8825d121e227c380800708d549a672492de8223018c1ad876b170e163428986810dba0fdc0349025094601ac36f850b24d204442f686150c322a3c935c00f04ea088c0f94a8f951e25fa088c50b084a1674337866d02a207543c4855325ba044495152698a261ac492f8db726763924391874f0cda4a0c7a88be11e9e25c42f691b18f8a0c646cd50258dba0fdc251902524d6018c289835b07ba1ac496f90bd0c5616645db927aa04b185c934458d80c62e1c340835b0ed6144c1ee86b125aa1bbc1fb806909461634812915b0a16499496092f92516214c3d58ecb137a303c387814ea2b739240438dd2a04b20a4314866d204a17b430a8f5b017e456c6e9931124ca1fdc4f08d9f19124d8c387935e9ba71c1499d87728b1b018c1ad876b0a262e1c96a86ef0d020fdc034926d06ce128c1ee86b10a1610949b4858d25821eac4de89c3181e3124496814f23621f1c6e9458d8b1a4cec724808324f54da61ad876b0a261bbc340926d170e0f7435886170b3a19bc0a8835903aa1c2c7ad80bf26be4d8c3878b5518162c3a9b1cb4f18162c2a9afcb4918162c2296ac68107e245241af814b251d1dae24f91490d020d741af930f02a61dac139826f25a9469e98980f28c6f023431b4f0f84520c2a031c50526be018c37086c90db61a049b1835b07ba1ac47d1850125ea01a478787e50f6e142c17e80bf258a317480d8d27041616742f692ef2622469c3fb89e11c8a14729b3c72d0d354d9698f8f11065644b29b1d35f00c6205468887e50fce129c5c682a11f454d7e28280630d023e8c289935ea6974d2c58f536196a216d459a5341a6822d0a9afc069252a416e17f82f90662009a090c81d20b5018e03181210b9a17445c6868126b70e0c2e15345966e2bec5ab8b1d24e63d6463b4d6d9ada3162967c9f30fc1325e57385eb98b2325c6bf412180c6048428285eaa393370c5a551b196862c7c5a88b391c362bf22f5c4a70d022df42f5412180c61a041ee86b1024217145868b5515ce167c6e5cdcb18b13b4e0748d12824304842e285cb0b85258e3f08e150e1e316457245c38a264a3a090c4a70b9601b414d83670b8a167c1ee812125861eac71089bd188e2c3a090c5910e15018e03181210fca4724363882f2392018c8d881210fd6362c3ec835b0a0a1b3436383670d020f7435892f507ee01a424484a30b862b9c5a48b57169e2b4439382db071e35fc4f3885107760c5418682fd0616289405945c38a1618fc34792c50afa170c4b18ae3157e2b64572831918161c9c05f8d9b25ba17b4289857b259d27067698d7e92c715f4347863f0b861eac4dd8bff0a2635fc54387230bda27042ce8d271cc1170e5758b5316222b5457f831905b61eac71093471386271c2e18c5710a2258c4b39241078622d4455838d07164cf677280410395472603191b102421fac6c591c916ae4cb6358850b2659472603191b102421fac8e48505258a362c1ee86b1267a3f6628587ab13762ffc4489321262e4d1456b8ae11fb22b6a9a2c38f1d4e2a1a99ecb4515fe2cec285864196221eac4dd8891138624b45908e21080619028e4c063236204843f287eb1b160d6c41286ef0a0a179497a83f70946142c21285530642144c9a2917101d247228d8d1b102421fac6c5933ca363018c09087eb1b164d6c36f91b0a6b71f943f58d8b0dde36dc9abc49f20694d2654986988243142c090531796624c5c56f533f95c62d2c5998acd1f862ad2090c50502410456185811506254cbe39b8bf918a54bee1c78ad6a54305ac1e1485390a64a4c3d58b4915f62c7439b86791bcd214e4de89bb181e2ffc3fb814f0e6e2d0c58390c51661053e5a58b33218a2c22090c1210dba0fdc97a80630d8e1b7c0a788530d020f7435892a0a5d71fec97d9314a5434cbc05f92a10b3a17b4975915aa66b026c6898310a5d717b49619295265a0be43d583150646270c4dd8d9b125a2ffc97587fb25f71cdc98d515b968a2c4457f8b210a3a456c4a152b38f56248c7864dd3a5f61c3c59a46299052184c2ce866d0ab24cd2090c50b00c6)) (q (ReplayFast.packedGroup 6 0x1cf450b8a55151a3adc2df8505160d49ee961937f13762ffc4e18baf125a26f44778c490afa4e045488a5914362bdc2858b190806437c93d85f90c1a0db4967849b26fa1d0c3fa84471282259c4cc90d70e3a10d402d8a9b0b821e94176934987be4d229c0cc490afa1cdc33c8a7313fa437492987f7006a12ec1cb850b27024b3c24d87172706370c2028a0314f242941768a92a7070e5c5408a0b088e3adc4b985bb0c1d4e0619b90a4a6ff270c5d78ad715c22b8c39b8dc30a162b6a9bec9bb17fe35fa9bad3110ff14cd60f3839f00c61a2c101820926ea4df48a482f1266a1e3c254859b26fd4cd60f3933526ff11ac1b2533582a24b1c6c69334a6fb11ac1ae537b8c5637d29bac1e700c61a2c104820308d64dd29bccafd08062c7a9bac39f0b260d9289dd13b0fc946f61ce91bca6c32d1c9208acca60b1fac3f385c9105d079e0f380630d162dae5c382091719079e0f38b6b260a4dd49b0851126ef144c4b853059c9209ec982847b08fe1c1c100806d0ee6052c66c8110a6eb14449b1c51312fd4d865b581e700c61ac434582030a22144c8e9915b00321eac23d859b0e5a26ec8a48bff06be0e2487e87f8a60b392413d81f308fe1c1c164877296d72dac0f392f8995f32046924b6b80c61a2c0f392c1262249943588caf040614442898b6a995f0e2465752ff969637145a84d79919a260a0f3c06303ce35e44df928325ee485a6bcc1e7250626fc0318d791e9e4bde345820324bd3d3e0068f4e9af3079c36e86df00c61ac434582090406142c6bc925f8a224c126bcd283045626fc3bb859517c20044689800d24061f1401b893912ba00b420187ab137a270c4dd8c0f125a2ffc44890df0a0a32f46bc92f7135217e439187431f9a407c382925f088e3bf42cd837b1282435c21e804112b6074c0688188a5ef343c949c9bb17fe270c5d787f91d621e849b052838ea2416277ec5c725fd26fe23f874f0e09079e4df86dd15fe2d5c5a281e70bda1ac42858b21151f100c76d87aa937f079c2f692650dba1b7c358850b137e499428285ed151e185430c927b151a29545a18acb15ea2cf45838b17252616544de89c31376271415288d5181e312462b8bff112232446c487f70ff614e40cd908510ee4a0c07a8efd0a361f840b69297814a0312941ca55151a2c5c29c819b10da22e4559831d00823b9479b82d7150526fe5a08afb16922c7439b89bf1b8549ee3d589bb17fe22443fb873724f62bda77ec5bf26f12a3e3d589bd137627146408c4917fe25f43fb87fb151e0ad439e873716862bd45838b311c724d0477e864d0e2e07045414eef8e2e2de2547c7fb0fee0ad49a68a5914362d2c57b8b09166616d477741e78a0a079a177c7371b65079e0f392650dba1b7c19a86b10a160bbc5158a69168a2c445a68b5715aa4ca457f8b21252e19e418c820f0806468c1ef907f015a20fa177c6dd03ce142c03185130d1614441018a8f135e17e44ca428b96fa4a3a0f3d3750a2618fc36e86df066a018c358857d0a1643ec3d589bd138626ec5d7889105162d145a68ad526522bfc5ac8b210cf20d2c1078cbd214a21ac05682ef033a079a145c6b10dbe1b7403190fb0f56271c42889bb17fe270c49689bd1892303c932828b07121fe48948c790ff64a0c5a18acb15ea2cf458b834706321cfc3068d8926ed4a0e3fd8c790ff243743a18a9114b2286c5a58af716322b341a384030c1a0c647e69362a1f71a2c288820312fd0a2e35886df0dba1eac4e3885113762ffc4e18baf125a315c4de8c49181e499487d820b25061fe48948c790ff64bdc5a18acb15ea2cf458b834706321cfc3068d8915060a2c16b8238a5ef27f43a18a9114b2286c5a58af716322b341a384030c1a0c6483f8fcd10d2036467f830d05160c8c97b5283a5062d0c57a8b3d160e2c5c1a38393072223546c493798e2e2a0a87dc30b06260c8c2bd80f3034a43ea9bbc29115054d8e434829119fd4a0e4fe8b1925061fd49b1537580c64dce2e385cb23c601b2151c2a304554dc681a928e9b972c346e58ae6a6df1dbc4094c97992e2d5a9b6cb8d26d7164c8165369810a1dba9b2cb0509ca2bb29b1d2a90d36100c57b52d5a61e0a6496a5361963e2bf46298b42a6bf19e434c535186da2baa997cc0d0a3136a66e184031b514c2657b8b331c2e2cf2151c2c10545018e2888062829f053c59952f795ee2b348fb8ab4a1f743ec33752eb97fe22449728aff164232f45a252e5a5d61fda96fc8b904290a8e15d82a2a5ab45241ae52d384520b32941caf70dfe2cf493dccbd163149b626284d30f3549a66cf8c529c5338a43fb51b1903636328c4cacb0e6e2b32812d3110fed40563e68d9a9df305441b2489f899e134c357485384de07ca3b5c085010e020c97b458d96a21c9c5ac4453a6c22c2a1adcb4723122b32088c27b06c9018e282806306b60444253850122920d7c0a992d482230d6c08884530a161a042c685750aee1eec17e811718b9163608886810a2616343dd85711c8516361ad811108a61a042c6462996aa2d645a18b1f16962bf43d58679265d1636285857b25ba0c8c08b830c829f16d4584411180c60d6c3b585130d621a0408886db0d921b847d180690946416c0a78b8707ba142c2c68c5d064a406c06c82fd041602fc3148b4316a22c7c57e88531671) (ReplayFast.packedGroup 6 0x4dec9bb49bfa6e205949bb9371168226fc5a48679095614140b28b5515ce2c3440f8b370b6a31644e98d9f11f21b7457d86df15a22a6451180630d62142c87d8b1d1b96028c2018cbd07be33ec34c5377a6ee42f41d38f4ea6ef0e9485e537182ca1ac49bb939f0bda18ac31686270f5626ec44893350dba4a0c9b8801127414e7e9d293778dba059435893770bda18ac31686270c2e4e8c40b8d2f1a662e342e7829f09f61eac3cd89bb11224e7a9d1c16526ee185c313862d0c5617b435885050f5626ec44889bd18924d2c29c80d927860e9491792ad27454e7e3ad9203001a16540078011273d4f16583934126fd4f0e189809b04464aea9bbc06302ca4ddc6978d33171a4f06150868aa6ef059485e816526ee1ac4031850b0dba1eac4e18baf277e0e9c1d2937b1016480c0068595001e004439189611b8625729dfc74d27794dde2828165103e1ac43d589bd1892018c34585110a26080c9bb53bd99b24eee38393b990ae1a2a9dbc3a7074a4dec7a753b5951a4ece9c18a78a3b70e7c8ed918ea763053c5a553af95c22b6c65e8ad6a75b0e9c5f053ab942202129d4c4fb0f354e9e65e8b42a74b05941cf90bca74700349bb53a1801a480c2ca939f997a25729a5cb1f2696316456d539d900e33d29bbc99b26ee4e6e62c8934a2d7266c49a937722d54e6640b900ca72f316456f4fab8e621dec7d58b70a72b063c0e54909921243729c9c2a1053e094a9c8c82f20194e3e27e8458a01b40343f24dff8b7e37fa9c6c27b03e505f60be817f05f54e2e5538c59157549269248834a7130b0c1af4d479a8e16729c3c011203d39de3e68e76a70b026404a8652a70702640498a81080610f2904c01724114e06021843ea6ff31645705377935216d44ca5371a506003a93ec59124f919061c886409a7f017c5c089411a7d4c163a084070d2934fe5b884e91a7d4bae1ce839b1e9d3fce8a48ff2a5c3025404b83c0a19f00347a84fc78b3e2e3428d864d0c920a147e350c7927a13a27f9c35f06ba052c6984fd98f8a17f42ff8b71170216ec1ba87e09e3321441484d3184e601b2694c9c710a226f462483751a621f825bac03500661a624b7c2d712dd1e465c088f51e322dc2320c347219d11de2df90630fc10a8e0e386528513068c0ba81d48507212c5a141e786320c6c552416582ca018c14181e726ed0a0e0318e3305122d34144828316a62d143928ad503ce2bac37784290cf22d5c5348aa102ca1ac49828367206a12242e787e5105e18fc69289c3138e389c5d788512052494c6e29241095e139c1c68b7485070a245ab816500c6079c9bb8b450dbe2b5418c86b10dba2bfc7f98b3b0f6626ec4e18baf14562a840318b4d258a19e414187e50fd61e3c81a84a908ee142c3458b211a52080c6e189710a0a1ce40518b110c824bac1ef8cfa85071b7c2e78b8d0ba2173481a820918764dc43c882ff0026005414180b305460b0c189428980c60594144868b1fb2079c98282a1040640d423d901085130a240f38ae71fb24c44358838f1afe278c4f38e2710a2431c372850b25c1431e5a7816500c61ac43778ad105b61e1c26b930506ce40d41dd83bf0b9e12a418a831703721f9423b868b157220bc10182f70ade049c073897e8513018c71982889af308245c687ea8513431c0f38fd9258a4dd498a92e50dde4c440b28063260a40d42e787e5105e13d4254846305110abe6bf8ad885134c6c35887ab0cf226f44e1898f175e1c0453989fd05120abc0f1890d068629d46bc82669fb3059403181e71fb24dde345932d8412080c5c690110fd611ec81a4fd99fb2079c36e932c9fb305940f392c51fe61b743588fd882cb059403185110d16080c9bb53638b7e16f467f532981b221aa0b2c16500c649ee288868b04064d8a0b2d27b03ce059435893290f554df60738038a6534dfc031937d0e461a2c383820326514dfe4dd8bff262235fa93dc1e700c61444345820324f54c1e33d86949efb39947be8223260d4a4e38c8b80927307f4345416583ce018c0b289390d160824101901109024dda49cc16503ce018c345820904064044240936300c60594345820903ce080c80884810dba1b7c358927b2526144c49c52938632142c10187ad071e4a4c391870726534aec42b527b8a2624d20cac4471282065219cc19d06713df60f88e649d6f08447be46f7863a010406e87b1137627144488c910a7a0ce60c9810c832b10ec21e849109d505960f392c30dba1b7c3588339154228ac5348b4516ae2bac5ac8b4d15aa2bfc2859329164208443d589bd138626ec4e28c4911de2ebc4488c911b861ce475b836d259e126c38b86f706a205940ca886a9d6f3124590821104162bac5348a2b15420e241b692cf09361c5c43580d903360c445b8831506462e0455e862982de05ac66a436f83862e0a19cc6dd0d620ce428586288673079c96186dd0d6249ec5118a6115322d045a48afb15ce1cdc33c850b25c22c746e18985175e31244c789e321be0ce45738a9914c2288c967849b0e2e3adc2df850516190ce61b7837106723c4c75b527b8d621eac36e86df0d62270c5d7927b15962b3456087371b86142c562527b8d621b74961937f13762ffc4de88ef18921ddc93d8b3d0a162c5c6bf873d0e7e0db4967849b0e2e1bdc9c087fb06a218340b28a82a703))) (q (q (ReplayFast.packedGroup 6 0x14e4202895511f2389c5d789790f0e494c7db8ef3092a1c4c67f8a29106a07041c6813710dd1c268068207281a4e745c8458f8b1e1c245c65349a7a22c345738b1d166e2d043e594450b6a31642f685f70bf6274c4eb89391c8a367c470897d218a0bb49e783dd1532288c58e8b0d064251445688afb08061af49a45451966e0c8c1908ab90af201240e4846109ae194aa27c67d0cf61e841b685b50fc2274c4eb8e4511f225f48628c350a3632f47e485390c9202948338a56a89b2ef4963544b91f23cc2a24c3a519e93dde7bb92baa88f303c6248d8127c551162da87cb18b2274c4eb8e4511f223844be8c35218a146c7e4912105da0bac779864d106a072443b80c4a887081c96e54419a26026c5ec543f8456081c8bd543d8416406a9e8c32527a24f3aa1dc2bf0f3d3b463d08b591da22d42a1cc3a5286d50be0068011285d50de40d875b101950d62cf8d14a8670034008800f12b950c61998cbaa85f003c4d4542d8e4a2c22a15c5770f81377e40d8ddea8531b9c2b98988a84f3e345775425880a251a9dbd3b7101d450e38d9142a57b1fbc95e5197866a465a5e6c8231799390e2858e429f6302547d8521f874a487a8fbc6c523ed48e60da9238a2ef1b748bb53d58eee4f5266fcd1119bd34fe3ae9103196a202c3188d3ea8472094a10cc3b1ca61f92a0fc75d103a4e3e4058621101a06d469fccd90141301e1488c068f234b843c84a6394c634fa677c7cf19dd19063e2864084c31f4c130535b80ce4d6a8a1c7cb228547ee04591faa267025c8994a05804a4e3a37bc6c50ded258e50289629e73101c79c421d811208727d8c01d1f61487e3b4921e99271b146495239811248e292bcf8b24ad434635e90d0842719f410952d580d64b52929c67924a530c63e78c30a3af1f248eb4d4b8b42352a9d5c76527554f5634793d4a83b14cc2134e938c3a3a4a792c2291e493e060468f80a57f1fbc95f521990124862896c547225944761e9911ca83712641f25419871a070463e5417812a025c1e154158bf6504e0e0864c84271cc41098696a8231cc41538696a81f1cbc5b8540d92721a12a05c5f91ced502640b93b72195501e9968684a80b144401c54039cf240d2a00c2090d0942d63cf8eab09f53dae62c90b51ed54ffe9ff86bd0d6a2b3a9ffcaf90d6e2b029fed2a516694fee1038ba4a7f3129c3414e318e6e42944ef8e30a7ef254c34153f5904e38fa9f9c4e70f0d3e3e2b88f8ea7e324e49f653ef905a38fa9f6c325279f30842898511279e1a129f5c89513594fa6342868325ea4f9e99d88570e154f961998f8aa257144c2888bbd0105390e289851122564e8472140b5816a05dc0134ebb8abe3aea9f1cb9505f54f86252879ea7bf100c272804118a94f7619290a8a7b72e844d087869fc73f8c28c53d990161d8c87d46778cee10f29ebcb510e5a2d6299cc08b26714e3e01e8087271d4f56988872516994f4e00792ca927324e49e8c6e3064a018c34585130a224f3e10192c898ab315434a40d78982127406b53cd81b2453a9e5c70f15ed4f26032914ea78f2f6462e820b07124c2c5bf503f96363b2c81f53bb866215c406881d324ad4eb634582090406404423f92bb0ee64eea7bec6e300c6144c288868b1efa080c9d4c03917b14e967be8bd9203606c466c83a89a3b07d468e53a38ae227ba9d0c1ed00754e7e2018968a6ef2c8439b8b18a4f72c2439b8b10909f213c28d501f874e48bc80f493980c624e493d4591971a1644926537384021a2a49cc93900c64dcc71985130a221fac345820305e24b229b9d1e317194dc659981c915694da61038f16a6c3144c28892c726d14cd658b872516354bde1d28812a5470e9c409516b8b922f7a62dc0f11a252dee92e92aa927326fc358916b0c7e2dec49c86ef0852316c5a88a2714ca2a745a18ae915a62d2c392867906320b6c3d689c3138e389c5d788512052371492984950e2612bc273893d127e21a45c0838d20d93d465a390291599316e4df8f5116f64b0c289850b0a22290c69289bd1892258c2cf91fb18b64c7c951929d864603ca8fdc513099a4b1c2ce820325393d464df893916f60594288851310260e240318d25138e21447a8870f0f1600627a8ce1526c124e64df8b7b1272290c8b580630a26081c9b9929d269e1674266876e9487022c044876e9273018c0b288131272144428991fa927324e404e8f510586290c95d4f51813a344c609493980c624e49634d4795c22b9456b8adb15162b8a5bdcd4702ca1d947a880630d16215c5bd85130406266a7a8c1651a8e1d944df93351d5a018c35892f716da00347a887ab138e2144008800d001e006453f8d1306260db41c49240a66b018c71951fb9272020a6a3c16500c6351a8b5d16b266a26fc0b2937118b647ea9b8c0630f164b1a8b5c505266a05943b28763137e1ac48b583a723f545ae008800f001a45aa99ac9bf128a05926a3d3bd102505d60ba8d46a1f7203c16593ac9d5b1d8c7564f5d8a72372e887861099f7069c0d8812a937f05949b889bf19f62e44941933499f74e944dfd3710dba05944df862b0c2e2e443ad8cfb102e34bc6998b8d0b9e0a7c9d44cfba6e22d040b289bf16aa1b743138617166e2c742f68ae715f614145868cbd0b6a3d744a849bfa6e205944df8bb126ed26fe9b88165137e) (ReplayFast.packedGroup 6 0x4ac2898e310d9e4dac045808d0eaa3ddc2b286a70836021c10d86cf08d639629b5ce310d9e4dac670800f02a24db6a3a8364a6d7144c71886cf0a2200ee01d803d0d554c7e1628770a6132bbc5798af9228e2bda911ce6700d9474e35586a705921dc28adca110ec2003a89dd22326853cb63938b089df33cb459d444b8d5208940f88ef9233909663e1844b04b1413e1948e629e231aac5b686a68257142c71886c9209e38c4788882d2276294c095476b8d921a14101876a8257144c364812b2262022492f8770a27738c476cc6c91db22f8a74ec4211d3a1a12788ce310d923c44827d04f1eed41de26684c90d4d413e289851127421a127bbc6a909a21aaa788ce311e221b249b687eb0d060fc48a04f119c621b249b685130d0a1a0ca0292d11d3b4e8435549db8b3a3a744ed4bc586622f12718c1171c62185c9f8839f024138c62858119822e4d1408c4dd38022003c00690769ba3331c96349af81f60d924abc2bb0f2d197e3e28dd088d70b9414b829f06b90b8e1718eaa8233046436d93f5022d04ae28980f32785046608b8dd30256045c08c86190c2a11ac2888513225a4f0c1c491bd12ad04ae08b81190ae239bc02685710c3218544f7832b0cbe04ac689839b1eed11ae08b81190c32185428985110b324c2208cc1172276456c4d7838902323bf42e385110a2638c423549af822e04642a9d36b1df904668ad8119022e44ec289838908d6144421285e5237a26bc0a5859b0aa613b4718806c935f167497a84c108e626bc718c2011f4526be03686830d16413c0f7817f06c511ae28891d312c2257400c89af133625c49ea8e3108061ad471a4119a2b61794a3b8511084a144c08b81190296166c2358f110aa613b403683f726e53c4698f8f11065603ea235c511258e51ea08cc513022e1674816836508d609d40f781f1001e3374342830b098203cc08c904e92af25844ae801912ae26bc4b8840324fb1ad4985515b822e456c93e8efca2b7144c288947f0b36456aa3fc5110a2651dc2ce847f261151f686083bca61351f48de9308a8fb0444a3dc0391e2151e610482fe9cdf0ccc737547782a20e741b285130a22020ca3ac1f1203544ee411913aa8e749ec5835471943629645488b82a78b4f145a146e98dd23aea9c4d38906c551be3cf8795057e0b92a36c45f08ba128c27e546b95ae3bfc55f546981360b9aa33d3ff167e2b2c3618af499770ca465d546587124372a31cb3326e23b84328546196664dc47708652a7bb07d49ee530ba61629caa2cc7eb09524502a02c6830fd60fac8a050c387a21a0a81fc2bf04b133160758cc49efb00e401d830e822f142c08b4b6ba54a2ce208bc7a90b1e045c7be9459022e1ea42c78f7d16d6430c8f74f7d822e50147be903f23dd4a36103928ca80b1ea45b5858ea7db0e7c71553a9873a03b462e53098a2614444cac03b27511c2636d881b1c7d045e3d4858f022e0c948b18513132a14449d0870917794a2e101938c822f045c81fc6db27d9265619291770a2650148a741179efa1ea42c78b6b105a327471f86b10dc2144c945903f25f215dc2888117261239c208bc32516622ccc4ca93c7022e27ea984c5f90b6a1c3c9844f7d8f52163c5b58f7ca8bf0cc4964d14922960bec10480d100d93df619285130a22390c7be86db177a30849644f7d905a3df41a04b6b86fa0c945b582f8a8bb2daca2dc68b00c61a12a2cd1b110364dec9e79202a187424c86183a31d5a480a861d0932186497c901509f8d6a427aa2bd37b17c1368e04d8d131b451e0e816827e8c8f25e4481859f0c8e1fac1b38782a8ab13946b08786a60f101498349f5880627d2a29c835122a506aa28cf8d15fd512e36d881b068150361ee93df8db61a0a9e7c62d0746203a9d6c1c50c994eae0e0865085470a8c5c053a58746497a849d3a502a6424a92fc1510222497a9d2c76504f24eac240870ca73b512c4bc4cdd861a337418953498fee4afe3918a109f4315cc7d04dd3a7e2185c2f68dd315b62b84575802b257e35e4572872d0fee278447c8cbd15ae4d1619292549ba74fc430b861500564d145a18d79109614446e9847b1f46081c9d25345a68a4fc430b86150bda35e454389e111f20c9492a939d197a2c7c58d870f26922c629cecaf915fa1c3c57b9349a75a4bd46e95345a7e2185c2f68d7916a60c9492a8aff0d6a4bbc7be8f8f1c8549562b68784a2ef1b8c6104d79904e2dee36d8e3e92ff1f2c3e88b58811f303c047458fa7a22cdc5738b41163a2c342c7816524e625fc33c944f1692501c5aa497f963a2d5c0b2927316822c343e8838f268a2cdca228b55201a20bc34291771af1163e9e88b3715ce2d0458e8b0d0b1e19e45a4886f16aa16d4a27851318b217b428889d3127225fc72282031e564312437d32d280e1c26031868a8b1f4f4459b8ae71682298454c8a23163a2c342be934916aa4e645a7900d0e122b449ce85ed1722201c40182a51eee0c8c55c886f1692163c5bd486f8d6e1f54392886f1b66037406d8407080a2dc454f890f04ca3edc92a8d06a73b4f449a48b5527322d3c5a0870915a21adc59b8b1d1272501c5a48725273a0c8c55c93cf27be2bea9e7c5c3279e0bc43f553cfa8061faa2e1d00d0ba22e343f182090b854e765de914f1c86039c288897e90df1c9416d86b71b66)) (q (ReplayFast.packedGroup 6 0x8524aec7770ede204c1d392ad245e0034a34803d12c22a2c4ae946d1efa0c8c2bc40df84da24e43bb92b51662539c95784ab0a0a2c1c59e8a55151a285c49c87ab137a271c60788510e2253a43898b8d23f6204c1c490651702211448f887d01be358483040df8f5626ec44885fb289e14e429b84e501be037420580c5078e302a5c6c59f171a3cac71054e98632308456554e78ede4a8c2ca54e58eee4d6c95a826d0a0a2eac1cf8a43251f0df48a88be50296054c788928f03e2538e14c827ea9c3081c19682f8a9bb1dbca6e8f4ea9bf35841dd54dd8746204a82ac7eb06ce4152a6dc00d01363c42965c3a7255a48bc965544f938a25f44dd88910bf614e40c78650a6b7144ca27826d1c1a4ad4288935b258e020c97b535b8a0a089c10181f326b60a02089c207022548ae8c58221248648ac5df52438442490aa53c0e9173d526e01a80310a76292278bc2eb2491044e61682211e2e2e94190917b0226446c1295483977a4daa97bc00d001e0284a4187230d964bdaa49c035006241fc524544f84da4ad45d5839f0ece368c0a88bad06ca1e0c8a081ef04de127c34554378406516aa0dc6bf0d822b02a01c1c915511e468328790a69f02fc8534b8b97160d9297bc00f1e9e4e1c0089433292600647f884e50d9a270c8678e2720514aee6108acea56f2cc43598b34a56b4ad410192baa56b09b495d934f10260b1c95a52af8d7e1b0457a8acb253b081ca018ba4a273022404692f7074a2db42898f1186164a74189462b8e225152313c369170109b6316862b04da003ca4d800d007a189c2828e3117231b2478846278c5a18ac13693870c4e480c282942f0bda44e42ca8b9117c2368ca248a7e972309b4315862d001e526c0068b91273200625c8c26d0c5618b49c38b91227217b4282862b0c5a50bc31392030b2a2d744dd88910a6e32f429c89c512fa368c53f800f001a526c77992af10de2582957c59516ba270c5d786b3001e003401b8d1301364744a0d92532413304c867513984da44e28f4c00d001e4aba89cc62d0c56344ca5388031012463a705c3672481340e0188e0a8b331b5c89c426d8b32424c3b2862d0c564cac1369209256d166628285990eb647a4718943710361b3c6815449a89e5112777cadf16724e5c17583470b7a3bba9e1c9bd137632044488e390e2e1c5467f890d0a6e0bb41758405106947a68f48599137e2ef495d522996621ae457951e98b3223263ad86c71b31191e19291e88b33232431385050c8e163c1d085988c8f189c46485ed27862c5c58a8b1916364cd45ae86b3138632047138baf16fe082c914900d100e33d41858ac5062a0c8c8148aad0c8e360a68fcd1f0a314f0e46493c329b62cfc35d9449159d536e35986c128922b2a9e1c62d0c5617b43d589bb112214e406c83a52785506e20287ab137622447e489bd181e30d43ea890d05da0bac41a8a9f10ee245406e80c52836302a464c6270ed218b431588c91dea089495d48c991924aeaa6ccb7709cd535e57c8db527e153569b28b0aa9a74b443414bb7a9722bd435f8b3e8b3316645db92baa09b2c045858aed209a2c1aa68cb3115e632f458a54cf8a362c127a9cb8107163d4aa66c10d14d9468611091a0a99709fc81142cd84460b329acc3a526b153263b292f6a97b3ab4a5e46878dca1a1aa63c3a5246152fe52194bea98b0e8c0a8902c892f125c2488648a987012422d54c18d0a1e6415c8856a74b4e947a754bf835a204a63dcc7b0d0552f69d28da2a84b19eca1254bb8d721aec6108ac0a9731acc35c8af8a96f0e7c4074f2b84123caaa5ac04d024552cea008c2128fd52c63ef83baa95f01b43f582a10d0952b635c8a8e8403080434254aba48e1d7466c94a9874e02829fbd07727ed529e315862d0141529620884569d5f206c75754a38ea62ee2a50c3a51831527e11082e6a93b03ec18951d18cf24742a4dc62b0c5a0042a4cc56b1cdd51a60068011004939ee1c48e7aa07f51a45b6903ea92f100c27293daa92b18ac6594be98dc22fa24fac6b713e928563678a14a2731d8489c549388423c42a48c06b07ed523e11083291792398aa46c8230f79522e56b8ae50d862afa9b6c7610e19112e718812b089618b41d18151248e4db4a3bc151074651ea50ac7532339112e71886c90895232600b800f08421da450a444b825651dc3158e310896522c00683a11191096619782588897003c93387690895522e09594770c5638c401d90c31e2152261d08c18a8ef04ac71894850a261b24a3b548782fa075aa42c3a11e3d51de718948528ee003a0aacb0502aa2c2aa42c12b1c62520e01d94811cb23c7c00854818ece106c353547f85ca1e62a3dc0890f053386670800e9bb71f146ed87f69193456c4645405899e134c35353f18a6e2c6a3c1c78306c9456e16082c50d511dae11392c6825738c4364876b1c6251dc0954f2d9e5a2c2a3b5d2c7025704ac718876b0d9e209c8ad80170a161ef42b684211a6d456e71894050ed74fc48ad801700261dac718525f95f21c9c57b515b9c624fc48de925f22b55016367936a825704ac71894050d9238c4a3bced71eed09be137859ca8eb13342648d3884df173c5c6914104de0d8aa02d2c7025704ac8de93f19c621b24718936b8a22144c01d4e599e2202745dd86a884370b2c3b8412b8a16) (ReplayFast.packedGroup 6 0x21aa19ec06301be207c8e1826f01be207c145833d062a0c6456793ed258d0cf62a980df103e0a2c59f8679143e297454a85050c7e018c13784ab25e21f1c3f7857d0f5e468c4de89bb181e31244488347258e077419e85bd0e2e218467f891910e6351c20184052309351e9f890811a8b0674308455384de1d9c06f861717550cf63d789bd1892361485980bf06ce383a145c70f00c509be3ea80630516037c30b83a302a2154c137428b81be207c6e940638a161f5403188b7067a18b4a2b828a9a8313cc3ac8794867b037c30b949521f6202a031c0df103e2064031850b05172d445a58b430e4a1acc33c8a65144e2a742be8b1f0f56217c4de89c31376271c2038405131e2ebc428869705160cf4574428b96a22d2c5a187250cf21acc3d589c3175e1a5c10580df0c2e0e7c5d5851314863c42031c7d51a82037c40c881f051620143b38be116a2520c35886cb0d9a018c3d58afd15a6270c16d8c57294e2aec3458d4383ea358a145c0df16a248ec5f080df0c2e204c1c4923b0a0a490c56983191372271c428924106ce144c963947504060a2c94f4d418faa037c40c8617073e2eac3b38be102a2531477e826e971b22dc9584b8b874a203a546c769101522de8b580de8fab142c06f8617227118b63168d4481bf142c28280df1c621b2495a87d50a2644c43b388b7074e4dac113901a916f1b242b28bbf17211f5606f87d50a0a38c436494811eee1a1428993a08fab141406f8e310d9214442898e9c8b871b5c6a0458f96fa416a1ebc3d70841037e28580de84db1b1c35340df8a0a037c2e188b70b1e3aa406f85c304da141445b858f256a1f5245bc0df1d5a22da4edc7630e0922de13692b501be1f5428288b70b8625141c48511255a0e9c9018be114fe50bc00693870b2a1f2c1b69449226e0c547be495d8e364d8c8a149459026426c40748b781be170c43747d5a48e1d74a5445c381be4ad4a5e459396962d4435992a8868700448f4426f93b6018c5c5878281bf037c95a826d0a0a0d0c137858f17560e7c40788310eb23d3ca3b815107460d940f793cf10263ea4418426f84da4ad428280df06862cdc5aa8b0d0b6a164c1378ae718b2274c722851907ba0e9c7a78767128a1b1c45b45939026203c3a9883084df09b4137875317550d0e28280df04da164c2e1893906864d2c4e98c810f5e0c646108ac48687164c13685c31272141495a834312ba09b43ea4a8b817e4da24aec7af062a2ef446b94db294e0c2ca1f830c91af0e9c917800d1ef91e461d394a686870d0c3c8859304da170c49c80df258614144de89c31376303c6248baf112230d49e2949b151625749d885b525223084852867915120bb45648eef116e1aec20283dd260e1bd446b4a8b981e30d462492c3256a09b4282895d276216d494890a50cf22a249c382ed074e3bbc40984050e4643b434e495d9892023c9cb479184da170c2c987d50f2122de3448203258d1e4606f92b517c20e9c3c88d97294e2aea3c8c26d256a037c28283430b86164c5f083a710261c8c5a18b4b127226f44e18c0f175e529c34183dd12a614642cf93131c860c4c190820b15a61aec95445c38686037c2c992b504da1e4445b895d256a1d4c1368813074e170c8ce495d906232cc407922f074e47a496548b78d621eac4de8c490d8e20c44b18cb3101e16d480f479181be4ad413687910ea6204c1d385c317c11e464188945196643ea1a1c0df0b264b0c282826d140e29f45228b0516022c3c5848ad9068624e458392a70f2216e42dd8a8b06da1ebc9e187171ea644da3c8cc5913a61dae6408a8b0f5d0d0e28292b504da0d0c418875310260e9ca1785c38ed63bda1a1ccb30686203a2c9c0df256a09b45d5839f101e20c43c487591b4651dc0a8836503de1a12137c0df106209b465992b5279e4bda06fd35b256a09b428280df1682163ca0494dd169e09bc35886b71ba22b42137c0df0a0a4ad49ad858f04da2eaca04839f29ba131c2668b4f163a2d0459b936104de164ca2c87eb07ba018c8a0868507e207b457d83130806139406c8f9a81bf4d6c06f826d0b861e443eac93928991e4606f935b0b86022c28292b5073e4a3a2e1c26d256a4e64965936e86870e9ca1740dfa6b64ad4136877729ca24e406f8a0b14922c5458c9335162e2d7435989c3138e389c5d788510e260d0c2e188130712308456282db2052494c18c906d1b590d0e3b792a32405037e282935b29ca037c13692b51272257445b8b5d138e21443598343171a170c409838918422b346a19240868715f4255834316ba26f46078c35138e21444e18baf1c4e263c4dd86b3292609b449c87770fb219e43928b7f1faa1c4c983833d1a8e170c94e8813157e0e2418c92530e221e4219ec7d511be0bb41758faf067922de2be850526b6539406f826d256a24e44ae84ab06862c242e18813071222dc545c31918422b0a45bc7250a0a291450386b30eee1ecc4e189bb138e389c5d7889110a21c4c5bf904d041622dc94e8ac305b640a4929906d145122de2fd81c10a720f0406c82db18262b0a19ec7d505da0bac41b800b116e24ec6838263067a2a2a2e1c5050b8647ea1a1c6b31426294456f8b3313d61eac3ea8679137a270c4e3890d131e2ebc42882ed05d62dfc9838837001622dc49d8d0704c60cf41a18a8ba482)))) (q (q (q (ReplayFast.packedGroup 6 0x2de2476c9611f66080c476496192c225c2476c50711d925c606a8325193e0bf417d8681030e14c24b0c8f7157a2bfc06a80690ac6154459d81c926d20c9456a82fb0a0a0c5c020903522922cbc5198b5915d61694326897913022234428810d188a3d9247bd499009a22da476c50912e122de06a83310ad64664096462d85ca0ae415e835c857f1f54341808d057e18b43ca47d58d063aac3cf862d889e3baa30bc2030c7e18b45a286e10db62bfc5a987d50c2e48443eec63f164228cc70b47d58db62d4c16d86e115fe139431f86b10412080c3168b45045a177c5c38503164228cc20193db0e464f549de86fb9cca406a316c505022d185e588863f0b422cbc806882f022e154e3649482867b208ca10428b8bb240d209bc803100a06da090c68b0412080c80884a100d9037e015816500c7140c718402b80c6037c30b881d101614147189495151a528ca0f802b024218b487d83432595018e0318ead026e037c14580630c2e52aca64893922563d3a145c13700c6424c9d2413780c6037c30b833d194e018c19e813701be185c634862d10161d341cc417593921e5a09bc063067a142c45b81750aa6037c30b8e2d127214142be8c690c5a0a2c407942f001e165409b87a505d6235c18a86fa8aa7037c30b93d8867b018c75680df103e018c30b8175295624e4a64833d22560e6600893d2867b142c06f861700c6532440c8175295624e4282857d05160cf41cc86b30aa604dc3d282eb0df60c5418c879124760e9c391830b04161a5c5fc8b5c8f23344c04d92088df71acca49836d0f961bc45b389bd138626ec4e38c4911de2ebc44888510e361c641a386fb2256480a37dd4170d665044635834b10c2219467f88b911a221a41c68c06826f1acc2a9949301be185ca6486f10c7e1fbc2be86fb06360c6409b92030f222ab209bc6b306da1f2c3d589bd137631244488347026e308453846fb8aa60db43e580df0c2e5324378863f0fde15f45b389bd1376271c624889110a20d1ca0b851122561bea09bcc490e36303c3e58c35026d1bee624871b0d66524c3e5800d001e480c00d8137826e25722a9c0df0c2e5324282912b285d0e6606f8617299252ac49c912b0b290cf606f8617103205d4a6494ab127244ac5f0428ba99252ac31f8ad913fe28f453a8ae915b62b8453f86b30516062c91d8b5d0e4626f44e189bb138e303c7138baf1122214438d833d20ca0e643d287190696314c5c08d61127e4fca19ec31b06790e663598b5d13862ebc983871b138e21444dd8891137a303c53f818b14ea28f44ff906507321e841a587190fba537a1cccb5d1376224453f818b0d6629d451e89ff0fde1c645b78cff0cfa21cc41a8f5d01b60cf2145cb5d137622444e18baf0d6629d451e89ff0fde0e2440987230eca29fc0c5828b0f420d2c34b82b111d90a2e5ae89c31c4e1acc38d89bb112226f46248719068e33fc5c088f710e624fc1cc807905aa35149f94175a12652f209bc873119631fc477890d0cf619f441a826901563d0409b8dca822716f45c0406381be185c031811302ea4edc5a7417580c62e345a4415f831a057c37d411380c62d2406f881f10324bb2031c96102261f54a4a8b3d0aa6018c06f86170516202c5a3817516ba167c4dfc9bd1892258a4b0c55301be185c08987d500c61414405937b02ea167c77e896313a63914978851912a70f748f14175898e133404580df0c2e4a6c0ba86728fab142c08987d512a618b41ad495380c61f642a992c302261f5406f861712a618b4405880f14fe004404d8d13001a003c90185950e460e2401b801b005a474418783150f5e468c4e18d2905da0bac1378baf10760c8498386bb219d254e3ea80630226037c30b880f10161d4c38792ca8aa7044c06f8617296d0a2e06f89bf1a8109be38a871710c1044e28580df103e141403187d90faa185c31f87ef0afa09bc961828b1612286c5488b4715c62c6470a811312722cf45ae89bd138626ec4e38c491c4e224442883470e32257438d8b8110e624fc2a984ab1a8a139c6108acd1ea239ec92045538ede48ec1adc011001a003c4b041138226473418c922b1599044e5718a1b01be207c5a38a910a0a2c2470a87d925861ebc38d89bd1386271c38c8c4918ae21441a3895d10c222d4458868f01be207c5a385050226144c2888acd12c21b0416d924103ba0e2c0fc8f3e8517037c40f80632386018c13780df103e1f5430b828b06b60c6c18c8ab7159e48ac49c92ba86b7037c40f850516162b9450f8a5d152a1f64961863f0fde15f43d789bd13761c5438b8c49112231641a3859f19fe21cc2a984ab1a8e0d6c59f8679214a101478b455381be185c96588130ede536c2898511294e020c7308203234e254c345435b8116144c963820328ea4a7a19eca7f0f222a9a137c06304de154c19e8b3d06b60c5418c9163159a0864963435b8a0a2c2458c80df103e2d1c5ae89c710a226ec44889c3175e1acc5488a1b0956185c31f87ef0afa36b438d87190fb643543ee8d8506b6218467f891910e62eac6a287231ba34c1c1f2435b817e37fc0b38ab528860d6a6d6c50516122c6406f881f168e2d744dd88911386389c4de8c491522286c25586170c7e1fbc2be83470e361c6467f8b8110e624fc5d587231a8a2bdc2738f510dca37426a2ccbd1a8a) (ReplayFast.packedGroup 6 0x44006800f0f22433c18c86bb0f6626ec5ff909b270e32341cc89c3175e1a3c01e80250d32044c4d485032406433420188fd286605942b04113a8823d3c3d28791219e1aec18c8569242e1ecc4e18baf0d320044006800f13762ffc84d93870ff21d0c646839918f21fec4e38851137a303c347803d006e009400d802d12c2480c83290cd0806183447e943316e2059427c845b28460f745f0809112de044a4b0d4411e9e1e943c890cf0d760c642b492170f66270c5d786990022003400789bb17fe426c9c387fb0bda32341cc89c710a2315c4de8c49181e00f401b801b005a344c04d854d062615542ac850b075250cc4ad91ad14b60ff402091f717c24284851921303c236244b04f1197a21d0425d869a8ac315848184da38f22433ca2083191e9d31b640c8bdf05161f9a4d8c7d3136115a60078011001a15a44cd94411e9e1e4486786bb0f56271c4288c6d270e2064a208f4f0f22433c6898011001e026c006942300320c4c1c490fc98db51047a78791219e003c008800d0d761eac2b4899b0632271c428868f1a26026c189914f07120c8c4ad8fe703920e641de881718d915a60078011001a15a44d4802b14b616ac6d1912a8ad315a45f08da328823d3c50289c710a226ec448802b14b61e448678011001e003401b801b005a026c49a850324062fbc89585af0b620c641b68f110712235c1dd83bd12de0c8c1688cff12b606f4434512b8022003400794411e9e28144de8c49273515a63c890cf28823d3c35d83190f6626ec4488011001e00342b494330056296c8e38819270e43c421350fd98da4902876c6b9109a21aa86ac48f0b111e461168790a13f17243f783a9001e0044006803d01361abc2ca872d213e17b48bc87eaa16f0df49fd509f9a26026c68787fe92d751047a7800f0022003401e809b0d621acc35585948687026c4b583429dab436c3018ed49e371f3c3018cd69d93209c2b18ec89c53206c78d4a058f5e0c643c8456987e600f40418087010a00942b485050ac217542818a5b08ba116490186b10d961b7437284d717be165400c90cf242e0b6c3e786030e5a38a22b4cdef07e600e484f856900d201ac9118e1d0d161b943f582f1229d15a684f8087010602141f98503240600649c3803d006e009400d84fd140a116c2b385690d621b2c3728f4f12b616545bc90cf063a296c24187b3138626ec5d7889121de43245f7840501b603745498b7f06b61a2ca2c93e6a13f0fcc8f185dea1370044007800d18ee30c4901850b11f932162aa8c849f53128c2538672838b51b4263845e82672c442da8b5882631e5c7d48794820f1f4c02084e50b4235642c1858712f21194233888d1256103448f8925110e1c4c5c081c50266030c09880e5020d3dbe061851a9ecf0d9c8514c5b8662372477381a7290d19d602484608077462c20e82210d9a3ddc9218f6f007639847b38c5a83ab129c17f8b7d0a5e178a0c0c66d0cea06040ea5093817e034c28d8b10a0c32a140158aa0a0b7312460790a30a320a540b68499108a017c43e8999181e146424c87c912161c7406280a9014e243437c91d6a03f1f2400380a723ae161c25b846c97832f044f24ea99d5227d27e2c2db0d6a139402081c90ca625e44bd88391256389c6bd843d0d26427a7d9c7c51f893ebe8b08c529f5313ec03582e48c4f0dac3134f9b96b217cc5964f5d9f061c127a9c6f50b05347668e810e9cb72b2455883171cb5287650e8b589e7f2c5458f85a516253c26288936b1a37089c76247fd8d9e4fd20bec17d04063c2a0bec6cf0ffa05f48618ec082fb346c413817d0ff9346e3678e3e97232ab46b78b148ffb1b3c71f8f090d9e00ec8bb94011042209c28480b701761ff4036868307e2327c192857705f63ea49d483868ffb209c41086cf007614242898dad1e12206c51990fd017645dc0348f3f04da346c5c887230d064ea462e83f707123e347a987fd13ca25f43268d8f03922aaa7a9cb59165e3d4c56a4f3f904e2084367803b0a12144c78480bd017602dc8bb8f5d1e7e1a947d48f9b216d3ea61988f91290e52d27cdc5e103b206241788f8723e215da7aec6cf1e12022c2108c9f08863afa7a9cabd15d60c5c8cb4f51811a0b9279fc6a91eee1d5c0064b9184da1d545c84f098d9e143c01d407f80fe043a0bec6cf0d061d5c3aa8c2128020fa41f58011009a01b464f832502fa3c242868f3e9e1303a47a94d1b84da1d5436786ab16da30843a987231e12500459d8c9f064a089c68d868326623d441f483eb1e7e013403681cd81d207347a9c0d102453d461ee8b39064a3df407693a918ba4b9c4f08e450a4a2c1428c859f2572341279fc50707d215da795c915123621a402f84bd05d13c5e2a88c8a9dfb1f343e78b269ddf4cdc0364eeb90464e8a756ce451a3d3aa6493889121e13a762b1948c9cf708240364e6b87fa10045b94dd38b4e4eb26e5c50d27420be26d6cd05165a2ce42d08b0e889b11340264d47904644f26a2c6d70f7d0fbe81e80d30fc640d41f785309a831b5ca47436f87760ef4168836e98d706cc31a4c458a3a2c42603ce7900d92fe62088e6a8c772c3c58f8b2d0b4230aa31ac635005618ea5c6cb4f16822dfc5a44b79805605924e4c9c90a352dbe5948b3521922c6a4e4cd050b422cb24b8c2d107163ee24b0c0a902da)) (q (ReplayFast.packedGroup 6 0x3df62838505211e1fec9a483891efa039c186500791f23914a6889c926a93f76192914f011206c47e3c22b20351eee2af87bb0aa201943648543229d3d3e3648429045a0134361883905b6316c1928ab11ac607d428190a89bf7428428c8d89018603048554da384f60d8a1cac743072a1fe2687c67b1219325e40f8dfa85cf0b9c044903e8d0f0fcc3434a19992e2d52112c22514321aa2668c1a50cdd329e342868304120fd40364c0d957a1c9c55a4bed8be62c125f0c75f0ec200325ddc5ab1625281667d809c93531aa47bb87708a27144c2888082810f28ec3fb40858e4e2d3a041c083010e0214006499b8e961e6424e8704932b0884369900692d72c442d58b2e92b72c342d58b2a8eaf1d5c3aa800c926b19cc33884f90af523f63018b2c915b105450447f196aa376c5ab47ed86463b9a3c8c81f0c3a20423b9c6dd280251ba332c6d119a1185e8668bdd21b51656301892f2199163e1d283a7234200322b0d243007608848c58bbb03620c3a250c7f7056a1fea237c6e516bd11860068621194d11363018de685df180c17740618d86315c4968d7b17da10ea002c6e119720fcc5f4806108c21994002853087331f9434180e3894e038a1bfc77d07850d6e1d3800c868750b4585412b8ffe04ac3fd424d981a146a013c37d004e0c9405b82fa804f009c5c341658e5a3b52095c7cf0e5a2ca204dcab3167e2cc469a8af4804f309c40a809106fa026c88a80270bbe0a6469540278b1e07bc14c8995004e061417d87b701430f543414027804e01b417d84a70f6e1a0a04dc5cd025502461be87e7102a208c1be833105f60324068903b08960be404881ef05323df4036809b16764a3456a83eb0d063c1c30b409b86fa0cc417d903b089603244118815013628cc050816481230df4048416586fa0cc417d80c901a240ec22582f925924a3410182091efa2e1c1f584a10d061b248a780e902ae0d7c848838920ba1c12050c33106fa40ec225882305f20bec064809b102a28cc41080bf13c2279472288f912fa4b247c6928d04063df45c383eb0b3e1a0c36494d126aa453c29080d929ae14e47ee409b8662372c8914091a372454201ecbff11ce41ea01bcec507b21aaa016cd6316c63c32008cf950abe316c89180eb049a11342a6400f8be62a1a006c00d001e004401e8791219e006c2ca8025242e368c01b801912d64d0c89d87230d9650cc048899b005a270c7138eff270e2f7c40c85d51ca617643f383f72781024600d85950022009490b800d001e00f401b8343003100de0129217001e0044006803d003616543a9826c804b51047a78d13013602445f087c5140a26ec5ff80250e4600da048c01b0b2a003c008800d007a026c04894411e9e1e448678319005a26ec5ff8d130022003c04d800d004a35fc3e7893528ba23f2048c7230d5d00de00d80a10b2900b6a2087af1e9d009668787f88037344c04d8d0f002200340078569242e00943e788fd0036142c901401b804a1e84a208f4f0f22433c18c86bb0ad2485c3d989bb1122270c5d7801b197a1fc4629401b801e00440068533005a26a43c890cf28823d3c35d8569242e00943d083190f66270c5d793050fa224d43e788fd0f8a266c4dd8bff21ba0d6c4e2897d137a303c01b801b1a26026ca198091270e18d42fc87ff0e5a0c4c8bc87eb0b3e3f1c089c4970a3102463478569288200340078011242e00943e788fd02ca1f4449a87c513361e442e48091104a13e43f6837f28dd02460078011001a15a490b80250f8a266c3e788fd28823d3c3c890cf06321aec3d989bb17fe43741ad868f1a26026c00c8773213e0c4a016c011001a003c2b49217004a1f3c28288fc804b51047a78791219e0c6435d8569242e1ecc4dd8bff0ff2024401286912345009634785692882003400780111e9e1e4486783190d76485c3d989bb17fe32343fd87f918f2426c04881132406433447e81650e8600dc016860d16e24e1c1cc8025003611bca1984f9205e15bc8d1907f12b619f433d80db106d11be2b4921728823d3c3c890cf06321aec3d989bb17fe1fe43a18c790022003c006802d006e1fec646909b0122044c901860d10c622a486688fd10d2270c496801b12c211bc28289a888df0c643d989c710a2270c49689bd181e41947e681cb19fe0b5c1e04113a70e15a490b87430bda0044006800f28823d3c3c890cf06321aec3d989c3125a26f401e8037005a344c2a685550ab2142ca19895b121a296c02086910c120652048d4411e9e15a490b8011001a003c3c890cf06321aec3d989bb17fe426c9c387f90e861fec2f68c79191a270c496803d006e00b468981130d260244901854d0aaa1564285943312b6296c30489608123003c008800d0ac226a4a208f4f0f22433c18c86bb0ad2485c3d989bb17fe1fe408986930f4a426c9c387430e4632341cc8c790ff643744e1892d0d1e00f401b8025003600b4866860d20fe23f45b88863015a05944878885152603844b0943309f2116c3ca83dd104a02444568be10b7a11ba2b0d4411e9e1e4486783190d7615a490b87b313762ffc3fc81130d260044006800f21364e1c3a187fb191a0e6463c8891138624b4347803d006e0094016850324064334306853b11fa218c0568165110a03842b0943312c301040ca41138f4a51047a78569242e) (ReplayFast.packedGroup 6 0x2be459f8d4f12a2485c58d8403180a43bc5a991a71669485e08e8f949a9f303c04880191c622ca45858b510b5603d454a8a1f0255047608e8d4f103a27ba6a7c0191f1a2be490b8b1b01222cfc7188b2901ea2cd46a790f0a42f047419589b31f1a322c7bec04d18b504ae82d851a823b1ac40488b3f1f1a2be400c8e3116522d4c7be8f5916362d440759123025617b4286854d22560fe408e842309a207c4985870d168d04ae0488b3f1f1a2be400c8b0b1c622ca45a98f591636448c198812b13be31248518367242e372a7acc6031eb243327bec33116a600640488e3116523e3457c8b3f07120e3c62e8ae5193a0364075882d1636100c301853f17ba3df2177c4030cf20bba2eec5070bba177c9268271171e120aa21c02b1651006628494410a0e080c00c544181a64b727cecf9d13c1461e2b587c29a9f48b44a84d13950e2b92048d1e91e3a344c8678b351d96353c3da882d26b63e4478e8d1316a6433c58d809115ca1f441c78a870aa625a44f08b29230e23e406c90daa6b715ac6a74d139a263c761958e069a27353c78e87b90f6a344a916cb0b16522d4459a85a5152a287c607905b1391344e8b1839f04520c3407491e71a2648b43534f1d80562ca440a8b51103a2cd42d290cf163617bc5728d4f0ae615ac5858c5913a6275c72288f912fa535c28c4cb18daa3c7465891a7102a4d6a72cc1b51cb150fe402901aa867105ca17cd37225550b60699048a843159c8a1540996623cbe7978b3aa117071c32843338ad60ccc8454bd78ada2f5a3cec6a904921e729f9c1c516754fc63649400a7db13945e053e1a11a4c829edc2210d59154e28285531c614f3e20e86a6817302e40159265004e4b1205cd3cf27324f4c05c4a8d901e32cc54693d9874600329e9c8150d920e629ccca0127322d2a05cd3cf089e061c40a80b8a35f46bc3f240b9873e52dc40684d314861dbc8c782c520460d941c080b902ad4f3e77e8b4d0fa62cba9e2c70f164d4f0e13d8b8ea7831b6c4c453b7830e3bac59a41a1921606829d6c46327cd4656285850f22564cac90a8111232a39d29d4cf370b5a2e9c44553a58c5e37d29cdc3dd277937366e690a2a7331f4c596532ba65644aa9c8c7630eca00329c3d2ad083e34e2376c6ed1621304628d8c11118d4dee5558ab5156e2abc55e85a10fa64aba9b5c50326d604843db936f80ca44aa9b5c50326c7009c9f453618be639da8dac467236929de8818e2d036a29dc31a49ed861a0c2c4f680130455235e95688d697db2fb458151cb95822b1465e8aca9a2334447185057811602243ba4821a0ae2084822835aa2030e3c56e4d51959a2b0494c8ac49043440431190ca81db20340da880a807303b401c444fa3962b8c3eb8b26830f208436d844f0f7e1f943f38187053e01b425384a51aa2093ca3740e381c61f92227c6db10421e7c3de87e50fce19849f08187216a01b422782a11aa1255e1648956857f1f5415f8684a6b7156c78e8417105a200c913854ca6971b7473353438f92312448587e10b0e0d9c0978360a66f19f448681e50d314cd63018a86a6632b3c55f919315994bee57c8af725f642328ffc38b071a0da48ff53138d16516c0ea52f780564e42977cd4d134f269c8f852ed9a9a4b8e4bb890b1ea54b2e35886b70d1a081c5684cd38d96474a5e0cbc1150d2f0e6698c6917860032963c2450d094b0e40a8a52a5470fe49514e178bde385a95cc7c30f7e155c41652b5942244aa958c55f06621b8c36480eb22461fb48a781f119f62e3c04e513fa27e161a8c2c6c323094abe2f98caa81cf039c0508082a5471c8c760529fa7ce41dc88e529b836a18d2949ca3325dd45568aa8a86a30f0fe47ca8b1b102a009c9428ec10d560b249f491d30116461a15fc2bf251f0a74172526395864904585522b81a2484290bc0c924230c8c17d41d583aa1faa904c9990e41480e01588190bc5048661387e50fce00a40c381208197032c0414ce599ca51ba8fdc44124c5188e3108622a3e31b0c77f51e9866215c47c351d1902a4736407880d148646e62698634a34f20743de51a19cf60be2638c6c3062e0b6c1b6838f18e201528ccc75d0e0913f65fc841109fa131c76051859dfe37846bf4ebb8dae3aea8bcc1f5028145ae37092228c47188c0065161899e06cc00651438f861f04373882c818f043408780a5018d359600b8013274235923a8c74f0ea20032898c0131a6e44c42688770834b069c0d28312a27715b441651399206274c16c834725252e3e5c7870697e31d7c5f8512b8a1e143404150978736425a88ac3251c85071656a802715d62af428b81c5064a390c19d50fd98ba42ae04592e286770b6c0e4863f165e28cc527864d12ee260448588510b0e26d419d8fe6838b1ddc31f90ab15fe096436a8f910ab6105c02481c50d4d42ae85590cf8d923e52855c4e5157a38144bc8839125600b48c18ad4805b0b6c361802ca13f38c43eec7dd0ddb168459742598dda4a72102c17d1f221bb46169207044245ec0d88205075242fc16582590d59426e5ee8c04a1231cb488f507ba82a192409e8913895a244a82eccb5101e306481fc631001940c65768b03160a2c046f8cd4d1be232f2066c0cd01053df64138f7d205f49948124f7d9efa38c484787fb0fee4d241c48723061a039c04183db0e09))) (q (q (ReplayFast.packedGroup 6 0x2b64a7f8aa72a0e2b7c0e48ca915d653bc4bc8e4529ba542640a8e3ea9df19d47188add2a0e2b7c5e286e11c02327a654c5f3195253baa83d345178954162b68c9ea9ff3e345e253f5a7ea2b92608c82721e527b692989ec978b2b5c33a8e3115ba2b6457093f515ca2f142d585a115d22b7c411832518da30425e2d3f515ca2b5c33a8e3115ba2b645708bc515be385c56d94ff2a0745dc7be54ff95b22a9c7028dcb12f22afca7dce451516146a5e2d3f515ca2b5c33a8e3115ba2b64570832529f62f141b390a315d231b44118c1195d61f0478d855715b52f1619293f515ca2b5c33a8ad91c622b745708d2b05f64a340fa8203017e2afc8a78c11154e2f140758aeb1e362b6a608cc111a3153ee19293f515ca2b5c33a89d3107253fc575881d178a32ec55394fb215153fe4e68bff13a620e4192886f27ea2b9456b86751c622b74570872d21221fe456d83890aae31743f68c8b22f62a9ca7dcabf29cb07d468c53f58db653949fa8adea9cb19d47188add15b2061c57485ab29d61b6c71f881b15d617cca728943181e39145ff897713a61fec32683af214506362d08d5912f225dc7228c491216063270bc5a11c2d19d633a94fb103a2bac2b18fff15ca2b840028ad70a0a2b7478d950088c3118490b54fb8cea33062b18c9c8ceb19d436d8cc1193d19d62828ae515be3b0ca7d8ad7157e2b8433a8aeb29fe54062818adaa9ff100c0158add1d5243bc55388f91b7a25e440a8d4d0b4a2ba2a7ec1c929f153ee3718c8b19831494341453d9cee278447c8d9f0a7a330464154f98b4a35d62f78d7521e127b6201892912a214ec5f780dd032918de31b8e4d13d938062b9855b154e380456d54f7a7ce516aa7acad721e22b6aa79c6e121e953c67138baf0f0e10ac6e2467595ba2b845728abf0d6e0b6c39694ef13c6389c3c3946b09ae1b847c6856707e619d2a77ca3b0be64bca6bbc6eb1aed53b636e8794a58b2064410486fa9d621bc227d2c5089d53ae574897f0056272a437c86f234e2baa437c86f147553a61108312a9cf12fc1558868a0b7156c36a8c9e831b27fc2d0851b0f921f840b68519093229d414a8cff19d231fc2c38583014e0f2409e94db031a1c3c3268ae512f225dc64094e515ce1ebc18d905aa9cb1684a06d40d0a31537e1f28e7f09d153765748adf0b4a4572a6dc7c90b0e160c80f813d00ee11b24eec9dd29af080c28454c58b7e37daa5fc5bd0932252aa5ec3470e2a33fc32090850ff152a63a194a89cbb0e4c72e54b58e6a52a61c887f8a94b17fc860864c8257303c09552c580564b128d3c81908c2469aa4ac623101d524e89083e4a91f10ac28c547b902a20329d4c2270a1101fe03f851aa7432ce42728b509dbf1b2476f8b30a59734648e8ce0515910dbe18b836e9c3f387c5ac516981864ea2604c7cd22d1081660482049393145c4e44055a8ce0152817c18723a13c263f7902e9c871acc96545dd835e52fa1cac7d1072916462858f0882b30534a3d40cf819e177208cc02b0231055e2828e42819f16442894083819e020a0a4c1490105050e0a18082829b053404140ef81de020a064c0c90105054e0a98082817b02f404140b7816e020a05dc0bb0105028e0518082802b00540ab401380260562956c01302ad056e009815a81e7004c079405595962acc57a8055167d48f656991f715f9414618b81409f8b2b04793c31720a1372e18b8fc493672d44569805515f9143e56385ab15850956281850f2256143412a830f061a4d6410c93a1073e4ab491e91271b962ef42ae804d1e4e26cc62d4f279e4e28945d892948abb104c2ae854c99db26c435d8cec84ab44ac28180eb00c9094e0fe825304aa1b9402554838a9a18c6318862f2655520626b81b90cdd51de5b387ad0d762b3aa09c5a1282551a62d483e31c4151662d484911c41515e04680890c6a5322a27cb2d167217bc58f544d8bde13946a686510b4a4962a21cb29165e2c945788fb316254ffe5a88b5916862cb457e8f1b163d4bce3fb8a8725e53bee00c8ab69da32aa45588ed11df54ede05f90a0a4b32ce40e48aba88c331a41d38460a45b080c0f95217903a469e407880d0eca188a284c5090a0e020a804c5f316493dde56485f3158d3b4655885f3155d38ae92c8b06826704cc59d4c0396b22d449eb8c0316b92f8e4168be285cf3ddc17349d193a238ac0414e1f8e5a2ce493a8b1f15fa3b448048e1e99933324503507b81960bea4bfc97f13e62ba2820cedb0f5d3b2e3608ad49297252c3d74d4f87d25292656c00d0ebe1592461c55519591366299863f0bde510c765411d81ce453a048c16902e2193200cc01916163e3457c811d0ae22cd42af8b1b012238c459485a1167e100c8778951181e14641f183df0bde23e44f089791216230c07a8d4f16a64104a1893ff159e2c2c59a8b1b1652168420190ef12a2303c28c83e307be17bc47c897912aa2ebc4618a9514ba287c9168649282a136483d8a5f94be02e283dc90b0b0e160c99b80a710762a4c49b886d0d361cec2365041902a48b26a7c5ef0b421f3c2c385831de639dc54380a720f50476645811d0656353c5a98091003238c459493b70be62c2c2d08f8d15f23bac59f804d1efa2c6c2018c05118623e405f8979208204b26a7c11d102a27ba08ec11d012200647188b291f1a) (ReplayFast.packedGroup 6 0x3ae49e249eda8ce24044948951276a0db44f6904d15662b2c774c3171dd141361928065229e036429d8403279527b6a338b3f16522adc52e8af9168e27b45674a8d873e091a521cb0716122bb435a904c848f155c2b8881d242e091c546880d2756203c52186230c420b144d7918e8b8732ec5654247a7e2486c9ec92170ada15c440e82470e1e255459e8af7156a170c56686c900c1091e9ad85630ae2207480d8e3f064a317406c917b0a72091c0f685ed1022381c85c4dfb8b5637ea9f8d35b0d1e486c3ec93d90eee485c2ab85630ae22074015901b1c7e0c9462e820b0d6203648bd824703da3f741158f29059202cc40882fb0bda0d9c29c8e8312a225546248baf16fe428c593521ba7b21ddc9ad92170aae15b49f893f52436322457e898b0806238c617853aa437207490d53f5a7e2207490d8b42a7e3207460c53d9820e20749ec93f118322cfa9f8d217168e19e49ad856d15f22a5450f8a5d0ae22adc0158b290ac62c2c40e93f127b60cf45a853f195f21a3c4a88985197a17b44088cbb0e46519c62953db8b56303c4d882eb0e2e37ea9ecc81d16f54d6e2ab881d26b62dec58d53ab903a46c4a4a535b8aae485c8df8557103a2c7c90dd21b101d306660c9494951b207454694890c454b2e36b8c749bc3378488f529b8eb248ce9ec880e93db01044c289ec9d1f0e4c74751598b76313a884c69905661a5287ac39328f940ee191903aa12b45643f04cdd835e337283dc5ef0b4a26f44dd89c5189222444be87e1052a41ea81fc62f207d41ee4858539012219349c2890d0b0e063c0568cff067e48ca82ec7171cee437480c8a729f57207c6c6862310153b663ef83bc9d5734e48954e018da64f6a6b8c0411dc934fe3d78c01223d34363cb8eab0ee92856367881b29421d4ca518c510f2a0e9c2628a14986f16ac0954bd1864e2f425b4cb6922552f460758c36824b18340924bc581a615ac6de88b7104e412253fc6231021299e4e989cd19022ffc3d787fb165617cc59b46758cea06ac9564675a23206ac00a45998c92193424a8d0c85471cbc3bd82a31f550cce5e8874121290b9e5e4830a831b18241c987fa820f041c68a8675031a29fc41184fc831b041c33a818d15d60b9c40e910885cf19d408386d515be327c33a81070daa0634575802b15ba2ba41998ad90b3240f4700418d95d2041c7c68aa70cea1b5468a833315b216643f7818d15be0b9c2ad8adb011e17e46b842e7905a299a0c6d0f5020f19d417394dd1a2a2b940c68aeb15be2b5c1998ad90cea0b9c8678aa70a66166434789ff14ea14a455f948b29fe2b8c2a98add0be6041c7c48d588a530ca42b042e7831a2bac56b8d1515ca0ccc2cc867515b60b9c56f85f91ab225d45ff914729fe2b8a173ca7f10de345433a882315d21b247c78aa7009614a4194822105ce31d2294c18d15d62b6c1998ad915ae166433a8d1515ca1b246c78e5d0a4627fc53a8a3d157e018418b894913aa14a46c48bc494ff390433a418d95ae345457285990cea063440e941f18da2ba49d18aa70d9232ec55f896300c227520c6c02b15ba2b5c68a8ae506662b642cc867515be29fc574818d0bde2b6c36490cf154e38144bd806122ee2afa53fc3330cea2054a508d3f14fe0e9c82e8ed89a7f19d46598767099e3b0253bcd3f14ed32c62ad8cb089fb3e3436493f1064a30848b58bbd009201a41c284fd20f543d6a778674a17f132c94d503d811e25da7e0c571291937767028ce780c225ea4dbc6c916bd1f8ea6b86848a530b6c29488bf18ae2ffc48294b518f20a448138fc08a531b249fa43338a5214ac33a8325136e075c0258aa70a5205f42cc82fb05fa0a8487a856306661b5c90390bf19cd0cce56b8ae515be13940fa83dd157e522c7868931125a22544bd92ca83af0c944db83330ad636f40699441207a013409482a1116e3774074806d03ae208c94a4529864a1f8c2b58dbd01a614a4298517f9e5614220d8c32506162f640d88f289e570c941138f2a8fc74d6c33a45298a1214a417d82fd0fc607fc8bf535b864a140c28493a91e570c2c5ec8e81836203ca2ccc5991d022b642b190f50ce916662cc8ae51a2b05f433a459995be34545758f2b09361662795ce8115b2169c2828adc9a2b2b7c2cf802b15ba169468a8ae88b333a0456c859915ae387433a45998cea3a0456c935b2a023a0456c8adf09ca10a43bb8675154e012c0e48f2b0dae3c5c56d85f90ca225d41948bff293e451c2cc8ae29e571394214877713fe29d451e8abf291651ac02087352a0a260449893ab087a3cac7485505862e0b6c0e48851136a34f43ef88f4aa033a0456c8adf09ca26ac4be9505154e072432885f92a0154167408ad926b619d2740ce810b42154c56e53ab8bfe4eaaa7fc6c927d13a0633a8adf1d0253be36a9504a9bb155c87ac6c9193d3a0633a918315ae19d456f87fd15ca2afca4586c923d22a9c03089491d02147405f90f527eb3b3c68c50f58cea1ff45728abf0d9247a4553806113aa241418b82db13fe29d451e88c717b63c3426d84e1064a38fc17d8823103a0d9c5748aeb178a0eea740c67519531b247764061862e010462b80611d0234625e2c71b0c8120f6305883c8ceb19d456c8e3115ba2f143708ca90b56168457490f515bd32a69fa8777178a1b8433a8e3115ba)) (q (ReplayFast.packedGroup 6 0xe940da87bf001a0c0c26786ac95231c8c47b825f27521aa22f3c6c30d4e179c35449f983d623dc57f8ef913f22a4456a9371157a010418b81f703d62bfc56a86c30cb6139412f88f70e463b0401b85e787f2082c2f34a9184be1c8c96549f983d62bfc77c865b164207dc12f87230aa62cbc51986ed1a9a25e447c8f931d81196e12f832511ee1c8c32d49eb92fa1c3c57b8b331c0a2ad232dc6a70a821f0a2f3c43d17e635ea12fc1eb03ee4fc412f88f72a124f5a12fc5e703d607dc9f88725048e27ac01588f704be2ad41988f95230e1f0ca07857315ed097e0f581f727e200ac12389eb04be03d432d81c9191d196e0fb81eb27e2091c4f587251302214455a88f70efa196c70a89b50ef33084566465b83ee07ac9f8824713d600ac12f87250e6225e447c897718922c9c05c871b0e32242c7228a9114361cbc19a865b1632140c9ed834721421464a388cff0bea31fc67485830792536a32dc02b164e4324192839f1a45179e8b781f684bf27ac4fc85a50e4a2c920fbc1eb16a600ac5948247166a02e447b8b472a122d442d28efb039207dc58d85ef25c619320fbc8f7193e0c9477d81eb16a6091c59a81c90e4654245a8802b1652169461e855b16162be40fb896313a6275c722897d0a32146c3298431086602fc17e936903ea414456741f797560e7c2a28c5c83d7179c32d8b510aa64f743f7931111ee1de474e8ef90be62d1c39e873f1df62a5450f8a5d0172009c64f81070aa2159c1c7800f22aa2c6c92f89e113ce169c2d1861711f22f7406c80db1f4e21a45b88c2d17b220dc67f8acf041619fc12f82eb03ee07aa3bcc8f70bce196c5a8855327ba1fbc77d8f2d004e38fc08388231df216842f991548cb723dc98887231d82430c2f387790fde23dc3ec832525722c6c64f8e3f105a15b4331865b26221c8c76083f9177a4fdc796842119ce3174059921b1819339e3bc8f2d0fde23dc1c490ab08964f742d58d8f2199303606c91190a7616744a893dd1892428a3bcc8f7193e1fbc3ec88f70ac64fba2f3c7ef11ee339c2f387791e5a15ac3de8d5510591de63939311181a2c643bc8f870656179a6aac5e711ee3e3a606c5e7219e4c423bcc5170bce1c9c6738b4b0fde23dc2b9857124be3be49d884e5207a44422f3c7272622179c8c18acc8bcf23dc98887271f822ccc2f38f2d0fde30346738b4b1522286c52c87330e6a1a3c05c82db062e327c2b6855724be2c64361804117ba01ec3bc88bd07121fd47728c5d1aaa22fa5eece5d17ba411a3bcc2db00f62dc445e913910723b922f3c8f70e4e3f0459985630f861fbc6068727262223dc391877b0ef23b0470e8f0707f2179c342925f07ba09140fa8acd1a3201047f24fc18c7e339c3f788f727dd339e9888723248623dc2a98fc126223a743f78ef927ea4f742f989b70e4e2b343f78c0d2622497c6739462a7eb23dc7e093718656461a7e0c55327ba1c9c98887ef11ee1c8c79693711f823be42d093f516323e4492f8d4d12f223e4760941f87f23a2a9fad311219e4dc62a993dd1e5a1c9c98887ef181a4fd44118ef926e217cc2d0864d1302214401393151a823f9c56653f591ee38fa7f5cfeb21b54f765948727164d23de47b86c926214f6e1a18b0691ef1c8c9ed88f7102a392c821903f27ea294c00c8dbd0d9223dc3918e4b0bda091c2a980b927ba27ac272940f167a2c9458b8b071a961684971540f8e4a0d0c5938e171631439e06e90e6a7eb23dc39186e11c962054821903f048e32744ee8576a7b72d4c36493f091ef1b2447b48b7866215ac45b942c91ef1b8498893d727b64f7437193f10056091c4f5916f009a1c945668b2713f2372c55a88f71612385c62d8b1891ef15ac19888f728594fc69ea8b44a7bb2bd43928af6a7b71b849eb832526222d4c1238b3500562ca42d28efb15f22cfc0e48d7504aa2c6a9ebcb4316a21c945a55215a7ae2d0a8dec0eb1dce453c13d91bd0aba4854265870ca7b3539434553cb8fc24eee05f921aa7573c346f28928a6b715442af92b1864a4dba919c5570aa2142c682521b86ce08ba90bc74b0e0d47d6194882d1a892a3ea5c8a8e9ff3063443490851ff1470e282844aa31f1f3c39986071b3536c68ad8db10f3114be2ef83830bbe082417f85df041214bc34541d5970e177c2e6820903aa1a2a75ac5ef1d6a4322826c5a11b0539be31192329b9301844f14a05a78a2ca24f7c5030aae27bc41182471cde4eec026904d1b920cc40758c5d224642ac5024dc9a3d238c42ab8e6f1f2a1ac44f788230662006412380eb18ba0e748918dc92562453c1c492ad03e206e41b18367231e2d645a193c71695463e96d931126ea197c4f3850f10a20b6c1df50b9a78a16ac7385099998a44aa826c2470a16423a0bbc1770ce920763878b28848f20741238c9c9beb1cc4a074a8d9d722c1a1d0c80d10160e8431149ed9016410c3114283a0d603b607690430019091e1418247103a0e941d3862319660032230c6c90ea64264760824525a21a22141c557050620742308b191c7e0cf458f86db23850a0e19e8247074a0e9c0068623103a118454683890aae158c2b685710c7e32ec6fa81070056519c741828315fa2aec5a88c8915a6263416d889527ba358a141c9ed181e312461a828323ea41345948ab714ba2a549ed8b46a09b) (q (ReplayFast.packedGroup 6 0x2de40fa8b5d06320b6c5978a1d211e270c4e28c4f1c4e315c4be837504720a8c108902909ba28a42fa859885671bb45ab8b5316760acca2d868b165e28741ee8da7252628cca0e8b1085672d6438d870f0e322cec35f87ab138a25f44e18c571c4e13945508a2b14d207d41038ad506320b6c77f823905663b2c28281331b4e194c1518193097e1d22765cb590e361c3c38c8b3b0d7e1eac4e2897d154228ac5348b2f143a369c15185f50be21d22376c82f16ae2d4c59d91871d962bfc5758aa1145629a4090900d089e2d34597920d0dda4f5483989dd162141ce33c86bf0b423fc4949885f1b4e41cc4e185f505d60bb4a7882d51cd51bb659784e5154228ac53491dd063235743888713137a270c4dd890b1c4e40a437986f513ba2c44376929311be16241ef82eb176948368068b2f07ba4a4c588852f07ea4832949c5a11c493b2e8c38aeb105e2d5c5a98b3b145629a421492f7149e04845a689dd16221bb49498b4525b20f7471091831d954b6675f8b44a5271acc5ae867927aa38844dd88df10be0bac17683c728a5497e2fa9412a443102425a84bb0b05486e17588dea30f20bc613516f908a218444c883b079237f28b5c0eb227739848954ed39e1e3b4c186416982d205b40874b939afe2e4c68c5139802e34d282ec71520b9427e847844b12fd424e59485f31669414666086e11d79411e59385ab16113f96a1b85129d433a845804ebd9c7e44ec64f4e9d90ae023488e4d158d6e27846cf92531d79330637086850dc239cc3709401040645ac1c28cc084b31a149f38683223a0fc41f4808d10ae34d20fbc1f70dc21a0c34283f107d209641048203206a45ac660c0cb045d096666081f71d862c44370868307d20fc4342820900da080c0658b5904b204cc1ee85191c8a274c74e48eda12e0e7400641f7a08e2af46608b3b15fe34545908ad5039207dc5ac88ed168a53e49e88b2e93e71b6c65348ed82fa1b245a98fe511da329a0fbccc1004e345459d89dd030e07dc5a98aff29fe427c588425984b227ca823d047162203d468a8aff19822cec8288b532126427e84f8b44a127330407a904720a207dc195909316b2430e3649362a1271f644168e06a0a3345457f8cc1167605f40c38b590eee2c445908aa114562d147188b2f21e230dc4a85047809a330445b4d159a2a33047be4d158a06330455e8ad5208e33040c3813315aa2cec57f80410db634544458ebb01b205f41928bbd229d411e55e8aff16a607dc9b58fe5967604cc6e58b451fa71b246ee4d15830e2d645888c0f1892316468a844b165e3f0685193bb21413e8e49888931d77072418b810c99832f1c6bc8b52978f4d1457f8ad50eee07dc7258b5919823aec2ab85630ae21ee43da8b11157a2f1c030894900ca1a0c1ee85190b56144c5974ebb9d7633043bb81f71c964d1410186850d161edc4fd82f90a561a2c00b8fa325ea392494a4ebb8a12144c75d4f938d160fb40414ebb965e1ddc0fb8e4b211e33045ac9345162216ac64f86c90f6e3aec8958bc69d772d143bb81f71c962d649a28aff13de2c84201914f01b214ec4a88c0f1892424c74ed21b0fc133066608e9c914f229c0e54e9d9d3a155c64e4e9da68a4e8c7208bc7957a2b545908aff168a100c19280652152453c0fa80d91a322f1c29d4e4b904604826f0ca110a1135563708c9e9a6b1c1c38584cd0905339e2d58c8f8c06376a606cde10f0d2f361ae839d073600324fcc08d011218f212cc44b211d07de0fb8b1104b22f3497c425983ee2d345a98259244123de4168be884b32c445a68b5303d6154c47b8b450cf227e4606825915a930365a68b450cf2154c5a981eb0d6e140c5908a33181a379c57f4c0d885251424fcc8f7168a2c444fc8503164127e60f58b530aa62d3433c8abd04b22b545978b3b1d523b0c57f425984b23c5c57f8b2114663f4a47bcb1106771b2419d465b81ba036c5b9433b8a06141c2848227136e3b120fbcb4d03ee23dc2a992d90cb6096456a851716761bb45a987dd1f1a2af419d89f88fbb156c64f465b981a2d1428b8b3b16a62bfc3ee91770cb5303628b8b3b0dda2d4c0f58c0d15fe339c8bb8c8f15aa377455e4ce79676145c3768b2f164235346168978991f2bfc75d8ad523e22694616ce4519521462606cb530a2e2cec37682591f224fca47bc1f711ed27e6013810691ef1ac428b86c90dc61b845a28e312526196e59d86ed15fe2b545a98f7d1b964dea0fbc517169a2d4c0f592db16b2208c32d86b10d921b8c3708b4515aa2bfc16d8eeb157a0c9464e90a90aae07d45908d63172e370a0f5c1eb03ee07141238b4d0e1e1ab60f581c5048e23dc5ac865b904638fa2c7c58f209d097e48b83e4838b07143ec88f727de27e412f87230cb60e941d391ba8cb7097c39188f710261c8c3538d9922c231720e2c9f90cb6097c0fb88f70e46154c0e286ad1f2249645f9cec316723e4455d8b0f1b5a18ec4bc89811c8a214428d80bf045e0d9c7718ad317bb163c90341c583d6154c4fc825f03ee3be45ac82591f222f7458886ed03892f7676189f896d74f145964a9195de34d455649f993f2097c47b87230d5a23dc32d8a9113f200ac0fb8b6b1b5a02e45ee8bf316122c9c5a58b19207a35325f9cdad0e1e2c7c596944f25d92f7657b870f15f91ab6725947b102a) (ReplayFast.packedGroup 6 0x2a122b8c63f00c629e4037807100a201cc027805304622a0c0088a9d030e2a5411683ab14da3aa47ba43ab809a22da031c011153a0eac55088150056018c0c385710e4607ac4788011153a0eac550881517d115c60088a9d07562a8440a906100c62a24037807100a201cc027805304622a0c0c38a950d6e3f544d5897d01322fa465b8a7d1a962a021d5c011153a061c3f79050820b17cc8124063802253cc54e4011846204140088a8100c60eac123905087571f6454483ab150a00ac47b8e308757025404c85a50bde193c4bb86e11d86023c53e406380222a040828a9500de01c40288073009e014c1188a830d6e025453c806315123ecca7c906080c701bc038805100e6013c0298a83012e02641238aa10e5a30349e88a848023041454a806f00e20144039804f00a608c454186b7012e024c0088839064a018c1238aa10f8a1cb47ea89a11c8e2ffc4f787f914da0e2418b943d047d018e0828a9500de01c40288073009e014c1188a830d6e026454483ab15421cb47ea89ab12fa38440318a8487572a240828a9500de01c40288073009e014c1188a830d6e025c04c87ef20c216949c2897b1c4e1e1c008892b1072041454a806f00e20144039804f00a608c454186b7012e024c04c857114f23fec21e83dd0d260eac3454571802220e40828a9500de01c40288073009e014c1188a830d6e391c37083150d0a07d47914011820a2a54037807100a201cc027805304622a0c35b8097012a02644818979134a1e1c391872d154241841238a890b4a193c2f6881307123f9c0088a6c875707d411d410580de01c40288073009e014c1188a83045a025c04a8105062a0c5c5368fa114f2013435e8bc514fa38c454283ab2146274c4ec892b10a20efc1c487ed27050eae18b8a6d062a01bc038805100e6013c0298231150608b41b383ab06da34ac53a843f073e2a847ac8a811d9607b48914105846208b4082941725c20d9c1b6838914ea10fe695901b03da08ac04682c117990416037807100a201cc027805304622a0c481890712fa041435886bd14f2304464f8a890fb2025404c843f0ace194c0158dac820b24ac41c888d00de01c40288073009e014c1188a83012e024c04a8f23047e07d4105832517b20bf406c80bf020a29b47d09123276508de3d585a119e508c69dd81f50462025c0498099046e29e42b88a990d92282454a81eb0d86192c11d820b0d560fe433b8fd4941340f42b8c23714f21b149dd81f51a7508de2b882312776414c5eb86cb0d56282439181ed0ea62a84028807300a601c4027806f28e21f348958a8104162a640fa82370c06307a11bc09701261fdc4f08839063208da5ebc6cb17ae061c70e8ec115122a7453e8ccf28662a02829c6cb03ea025c049809920a62a64355820b1c3a29f482894331f1a1fbc1238a8114da418454483171a9636fc11b5053952a1b2c360809701261aac353820b0e4608ec325d3eb1fa915c69dd81f5082e15c454a8e1d0c962a643608d3b8f56270c62b90528c9729f45408095013241443f7824720c22a242d085ef0c9625e47228d3aa0a70c6479145718ae240f60be8a98999f16d4391875320a62a822b8d3bb03ea025c049820306321ebc4e189bb18ae2ffc11b820b082e2a0477b8ccf0e462a8488f8c1e8a5f2054828443f95122a849a693850bf248cc5404231887e14bc54e857115320c641188a950d063c2c1ee81f504064cb43628a791bde29f44a585ab183f144c54242319d9e08c22b8c57127e614bc54e843f02fa2a54544822d27b629e4026903d14fa329c45b806914da0c5c6ee8c1f282e4b842d2836d07122a147f98a74a07b10fc2978a9d0ae240f454453dba7b62a229f9c52f153a10fc0be8a9515121b0c53c93db9c3a29f481ec5b5207a4e122b8c43f048e1ff454a857127b61b0c8288a78800b15b40024571862a0c5c3e1857114d94f6e3fe8a95087e14bc54e8c1f282e4b841b3836d071229d473a8509045e3e3c05a835ea77710fc34242318d8208c44dc532d8f5a08c61188f228a5f10fc34183dd253e2a6418c85df170e167c297894b14f9177e342932d28021a0c9f38259093e4bd42ef92aaa65b5174996529f8d061a140139407253d307e21f80970126240c48288391c4e3f5460f823ea41f03c4907443f8d921b2c53c86b127762a6404980990f62270c62b892d1e462d8c21f53bb8d920c6454c53b18ff21fdc0cf93b1276a2dc4542911f15014ed6526911f14914ec6305860716254dee35c87aaa15b42b432641f7a2ee07da9b1c1fd0a1147d60be91f498ab1af433c8c54a5db048c093856f00994b663a88706a5272ca48518b0aa41b207c8eec74d13d92dce5308a2316e5461e3a687069cb3501472c4c5588061cdc62a507392464ed2806cf030d193bfe2d88c4e9d97448c85d8ee69b4f081c1b38ba491db23b41b24b798d762b5226ec4dd0be2192250ece0f22551bb648c83e485670f2423642a385661bb45a98b590e361c6457f8b57054628746d387ab137a303c5bc868307ba49fa5bcc6cb16f12ece6078bb30d1928760998b1116b22a845158b2f211e28746d3c6b10d82308456a4a1d8f56313471089bd06da0dd4607890b19fe21848508c7f123237f41e483e485472d6438d871916ae2cec5508a2b14d20fcc70e846f16be1a2c5a28ad50d62))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc4e18baf0a9e28e435d8b750cf22a122a7c07d14920c9c12a407194c20c6c038854f14a101c60178031039201c22a7c07d1492298429f8a691512464453080630a7e29a4544831b01ea00ac526807d14920e241d3839f074a28f481f800d176229948cb836d14a213cc0c0854f0f5e312c5224a898a7e29a452e86b315122d7254ac31b16cd2a2603e8a4900c600d44e18baf1b8a2a165e18a5893d3202c4068cd9207d14fe03e8a490a7e44ac53c89e9147129e61938cc493d30c644f44a7589f253b229fca350a7e28e418e89e98d76018c019802f006a1ec44e18c57125a2ebc11f8a750d360b3c52e87230f2e1e6c36e8a4109ae10f229fca351b2e2714648831b005e00c406fca8b0215018e4f48a6501be298403e8a49006600bc53c8a8514721aec031881714ba35ec62b89c31371018e29f80df14c22a1451c86bb00fa29244f48a6514f200cc0178063147a0df461481f52625018e29f80df105e29a45308a8514721aec03e8a4913d2299401a8335071e4c2c52c85df22561e2410180628a7f2a1451c807d1492037c4f48a6514f220644128a690a7e2972542c07d149229f451a9369017e037c53c8a61005e00c40858c91138a365a53ec321213129e653c8a6093d3037c530807d149227a453cc31506360c6451a8a6da13228e24f4ca79148a037c530807d149200cc01a89e9005629f452687ad0f9216ac4e18c4f175e0db45ba869b147a19e43918bab17522964317919493d3004403e8a4914f2291406f8a610fb200cc01789e9006a29a441487c514da2a143d689bd1386303c6248c57175e0d1c641850b1836293451c85ab214608f471d83671e8607d417f84991b292a1603e8a4901be298435d8a391503081c1909099224d29f60158a4d0b56037c53086b10d7628e410387af176626f253cc0df14c201f42134a75806600d4359936694db037c5308033006a1acc3968f7116cd256639192b48a7f00cc01780350e5a1adc34d8b971af5037e8bb8a39006600d406f8a65030e20540138a5d14d228f439686b71bc635fa06fd177147201f45248033005e00d429f8a6d14d21f144ac807d14921a3c2d285b5149a037c5224a6d8056091c52685a514a114fe8bb8a3900fa292429f8a69048e206c5288a5d14da28d46e58a4114e31b843ee4a6da2ee091c03e8a491f1a3df229fd177147201f45248033005e00d43e2853f12b329444138a5d0e5a1adc34d898d175e22544f18d7b0ff20c5c1c487ed146914fe03e8a490d1e14fc5268e3101bf037c03e8a49124f154464f453f8be61f1449386db0dc214fc52e492780fa292437fcbbd225514fe6558a4087330cbc12a407d806200d45368a4d073201f45348a7514f2091c29f8a5111f225e437f88151036299452e85a51ab21adc5208a3927ca35bc51a46ff94da2934018803514ea29e429f8959112601f4534824714a20e640178cbb14721adc35e8a5d148250a475d8a3480fb0e64493807d14e2298203eca6d149a00c401a86030a7e23e44f08955175e1bfc528807d14ba061c5328033190625444858c4913d22a0237fc03514da293401886030a7e23e44f08533276a00d40198a6d149a00c4301853f12aa2ebc6418a59124e1c8c3968a5d0873209c9ef879509e64474382439994da29344938033005e00c44f480350dfe29841cc8a6514f214fc4a889551892242c4968baf0d321a6c33c872314b21a0c1ee8a7d14d21cb452e8a8114a2209c3ca84d709f210e45204a8180221f242d287e10b06161c14a848f02c63d0a53ec7c9048e294438285a5243929e630185ef03ee091c52843998dfe29841cc818714ba29b45268533006200d4411881514d228cc7ce90908733249c1cc4a6d94da29d65308927006200d483f8a718d76308451c4a6d8d1e4f4203ec033006a1cb403e869c924f29b453086b10db61b8452e8a7114a229ac49388911f9129c65368a610db6297437186b1006600d41238bc70e5a1a6c4c588e31f9129b635886ff8dfe3f2212fc3c904bd282658085a11629266e43788fd93961f5c59648f79216161a478c27b04e605340a2847900d919de0458bcc8c972ca40c38b2a8ae323f458f4231927611b2071c70513363e0a04cc06b112d0146008801d005e2e0a008c051153200448bb8a70812f3b5c89540958ece41aa049c81901c63afa039c81f1f5636343ac8e6e80df05240364051802229c41908051002229c40378093012a29b49b480bf192901c664c810c80df01bc18d8a6c80df0c54028c01114e24264632801100a229c2029d3631f950146610801114e21ac436690730f55013e23e800c8023004454c806f00e20144039804f00a608c454186bb0f56004454c8319138e21444e28c911386315c037807100a201cc027805304622a0c0088a990d76025c0498095047e082c1e0838906160c4c19180d92999018e345931326ae1c12008c06f00e20144039804f00a608c4541822d00222a740c38a9500c629e404c8a7d1c622a142b88aa1048e2a242d08e171b962a047be8a6c8ae3004454e8187152a08c404c8e31150a01bc038805100e6013c0298a830d6e1cb43e78fd513422ffc6bf87f714ea17cc6a38a888133004454e85711512208c1188d11150a01bc038805100e6013c0298a83030e2a541238aa10e5a1adc04b8099181a3dd22b8c5710aa6) (ReplayFast.packedGroup 6 0x418665d8ac716520b6c59286b7048e2c8c82581eb1626525c57886e11c7d412e1238e2d1786309484291b91012412a612d4b7184a4182716c6c920e638b2842c80d217e1c1283ec70f165941ce72c910294bf297c595506198d2202c7ea880ea0bb4f0c8955053811a022431a503da5be21b281cd2a9251140664858950a003072418b8ebb2402043a7fdc4f90f293fe655785ef156128b65a18b31156628b45654fdb93662aea7ecc05f12353f567ba876306b53f2619289fa9f7f14ac34549af935e31727d9c36505821e0a7d1c0ef229d2ee60418fdd1e5104c640d8bb9026213143ca4f9d84f614227c2c35b100a201c26a4f8386623c02757ceaf08d93dd699c83a89ee321947c2446f95e217bc579411f87e632e437090390a6211bc08f462b838e07043154f51811a1d64a3f4f4387124c2a6afcd5f23e138ee9098e3b018d3cce1cf949d17593c060698f009e47034c1918f0193f6142276bc75f0e19136626c8b1a971718d45c5800c9d5f243c52e4e818a12140c01bc227006d13eea3790b51ea213ea3cec79d15e539e657786bd162d047e08f80489cdf2bcc56486c316691e7635e8b3088c33abc40d875308c209b4261879c9cd740043cc452d840e451419789cf0a5a0bf271dc87b10c137ee59c857d163e513c99290ef0ea637d61fc826c86b70e941ad4de384324e4a6cac20720f936363c585089ac34f9c3454d3b90d23f6a68acca10eae36640064d1186d6340e02f920899ff0a3447a4cf395420f04677cb83078533660e08aa0999f454456e408583d60212662c72324864c42654cca9001922ee10383211cf2452a0d6c1ad02f20d5c45d4ca9873a1e0a042c0851691326638b871514a912d659b8b1d24e617bc0158b2a842f085c45c886c8587003404e82c3245908c660d92f682c7242c6248dad0e1e1f842c385830e361c640b183cd096a017c1184c95964a32f45784c4b906a295261bc86914a92dce5628ac715962b3c78d8ac0802300445b94c2980223d0a017c02f002245ba60fc02f00223452608c011186d196e01780110cb52f5e008905c978f00bc00890888b3300bc0088598978b00bc0088ff8976b00bc0088df49767004401791b49753004401794e6825700440954b97805e0044a5e46278022189a5c1c02f23fd2e0601780111cd52dd601780111bf51d26008802f0e910dbe017801106dd2586017801112c1057e017801102bd2dc601780111e010f2e017801107952576008895c84df0044137462b805e00443154b698022340a551c02f0022515252bc02f14ad2a8601780111ac12a7e017924894c700bc531469f802200bc34f4641805e00443204a9d802200bc7ec4195802200bc0ca4a99805e00445da4a93805e00448424987802200bc4c34a89805e004467748f5802223d251fc02f002228fa542c02f226528be0178a2e930700444c14a6d80223efa535c02f00222a8a534c011153d2996008901892cb00444b24a61805e00447994a29805e28a2421c02f1085002e017800a906f00bc41b4261802200bc130483b805e20ea41ac02f10692976017801116e121b6017801110d921a6008802f10d1111e0178011088d218e017801110c501ee017801100f52116008884490cb0044432405f8022017a430c01110c129660088b8094ab004467f4a5180222a4a526c7510e09292635e8c52907f00bc41f4a458eb61e42520c79b19e20b9251ec56f2985056e0d6815a94730c3c740830a946b2f6480d83a701e52636375845691fb23f4a7547bba3b201b236cc0c905f5153e58185ef160910de4e587e0840b249420540df965216ac58540cd958a1b0458d406395861b0458540358c36187c006403388f24f9a018c0cd02860622017c03514c200bc01880331472018c51a831b0f5e271464880de80c708140198a3900c629544dd889117a2526a102c033147200d4530820514ba3fc46328a40840b00cc51c806314aa1b4c6104033806a29841028bd3006a298401986c514821ac40318a55112250cca4d42bf8eae47ca019c03514c20c6401a8a610f5a00bc01989c318ae08f40fa806314aa35ec7858a5c840b00d418c8a6080e3105c36c8b68806b00d40388891293501c60388a41268a22240318a5500e2290436a802f006229447c88325146a3aec51c858f23ea009c102407180c629540388a3523d229440be8a5d0d9210a4019802f1a8228e416d86c314d61a1449881f5112a08ea03ec5771f0d01c601a8a4900c62954364817d2306297451c806112aa3f2201ac325006a142c526403580c629547c3855714a21b2461e8a451c8e2904038807d129224b40318a55005e00d40be8a5d0d86139451c9245086d01f62d0806314aa14641ee817d139e29743618a3880e3018c52a8e47148200bc01a8071195210ea038c06314aa14a451c86c91f0e155c5288c73146a00bc0188fa280c701f4524807100c60afc65b8a410d7a32ec51c42bf80fa29240388063006600d43dd867914b2153c34d872313d229a43968a5d0db63b345ea87970f7e1ef412782be8f772dd42a7c98d112a01f4524807100c61a3c019802f197628e42a7823d03ea36e41928c3f2151153e031807d149201c465d83150f7e1eec3e0453fa08a40fa038c071146a298403e8a490a7e0c5418c8a6c8a7f01c451a8a6100fa292429f8a6900c6)) (q (ReplayFast.packedGroup 6 0x52fc5954349811e2cac18c87af137a31243ec908f068e18fc59789c710a226ec5ff89c3125a2c4c50788c70c1e1a7c4b9896d05a252a41c888ab06922c944b787f90782017c39181cb1e6a2bc424a86c50819231e0478b2b06321ebc3ec908f165e26ec5ff8a870ff61fdc56e83890e46231c244871522922c9c73a912a918f2cbc0478b2b0f5e26f46248a0f0c821c5c95a8b2687430e84847464b90360cd466e8e8687df1ccc52e43ab8ad636f41f783aa8bcf4d6c6d540b18fca2cb2047c5e715e21b845af80b103ee091c59185e715e22c0c52f88150dc22cb4047864b0bce2bc405881f7048e2c8c7c68aaf14be20546d69177158e206c5948b2d120225dc7718fe71ade0d9c1b683890bda041c923843e8c9702c40fb8a5f102a206c50245e7a2ee297c05881f710362ca42f38b25048e2c8c3258f83155e07245638041062e140c58989f51262224c284810f017e3f222f3c0b103ee091c591864b1f062abc52f881b165213943649183158e010418b80610bce223c4028c2f1d75192e52f80b103ee206c5948247164620546d69177158e192c5578dcb1fa62c92325ca5f016207dc40d8b29102a10a48bb8b2d0e1e2c9c198864b0d92231c97a868b23c6080c732943f0e0e091c0af916328ae09f2463ca5f016207dc40a881b16522cb43878b2726761c1440287631093529c006464b94be02c40fb881b165220542149177158e2cb41238dad16461b0c3878b2716063e54589868307ba4bd428c919912924d4c592433b89ca00b2197c72320e1057e7c69502816302c4594817d01622ca436d832f1f2a297c3f7864b211e2cb419780b116521b6c4138b2302be2c4c63b89e111f228cc7c68c9482bf0e24195937118e62c0c1868b1301b23cc4047895081630cbc8bb8ac70c962cb43f7908f14be283c3bb882d02be231c59286b701620c5492a8af113de3e0c5898b030e1e1c6c593852319ae183419d87f907120c2c3dbc5151cc90cee20189e113be39146cf8c491b1211dc34d8a55042221a20afca5f0c961fbc3bb882d065e1cb43db40b194be192c3f78777105a0cbc19d8d9f118e2c947c6832b15e227bc58984030d36082c424864b165a45dc56382db14be1fbc3bb882d118e2c9419d8d9f065e423c7c68af113de2c4c524871b08061a6c108820b0f4a4c1c7db863f01ea283c3fc89e313ce389c428878707760f04836849509b60d9c0af8a5517b208bc41a80d9017e02c2463d1e9065d0cee3259177158e0b6c59689a513a627843c3871b092a0cea3dbd1e916490cee197864b165a1fbc8478a0f0ff212cc3208f8316050cbe8bb8ac70c962cb43f7908f14be283c5578317065e209c59482db06762c9435b872d118e52d43fc87f70f6e315c41c8905134a409c3c3871b0e32351e52c8a2e8f6f2abc8bb8ac714be1fbc197833b16f62bc4020882716522c94396864b211e231c3fc8389062e1adc68c8d7b03ea082c18587b70d092dee4139050918f297c3259177158e2abc18b832f104e2ca419d8b250e5a1adc16d8b2d141e27844f388391b3e21447db871b204e1c6443288b314be209c59481f9064a346492a8af08677297c3f7864b211e0cbc4138b2906762c0c59686c922ee2b1c557905115e201844ea871913c61b0c5078f070d0a0f740fa8d19118e2f6c7bf8f0d07f2136c76087230ff2253e38d8640865f192c3f78a5f105a0cbc4a786db1c3a3a024a7c32f155e297c32587ef105a1b6c59181c922ee2b1c18b8b25158e1fbc3d48325193e30f45de914f129e2c4c51980d90082100c0868ba111110cbe52f864b0fde20b436d917702fa3b341978203064a3f746d29060865f45dc52f864b0fde20b40be86db177a0c9464f914f0a8615da12dd25317ad095e10386e3065e095c12d82bb223634aa325d1770c95208e8c18b248c97297c013910110462c8c51d8b7b162631dc4f38851020e1ea43258ac71fce2abc7c683ab15e2351c8c24b7b804e041c52f8823030e1ea432587ef22ee2b1c5bd8af11abe07ac6a38f8326d5357e8c28b229a8f061c3d4864b03d61cb48618b2496f7061c8284a5f9abe07dc3d48b7b165a192c0c38a5f20a22bc48448b131a8e3bac78e8a3319ae2c926a3cd471c822c926a3cd5f03ee42245898cbb158e1ea45bd8b2d0c96061c8288af10d86100c3968d47020e44048c2930b1646392c59350899976357c5bd8b2d030e414457887a90c962b1c0fb8db926d62abc0f58325004e381c61f90a9020e41ce0fa8b929a8f2abc65d8d5f16f62cb40c3905115e21ea43258ac71a8e1f94591859f1b952dee5bd935b19392dee65d8b7b1abe41441928c9d1c0e510c59193a30ac601947ee9061a29e412e79480ba9abf1c246af4fbb90d23262743c10723624a6c4054d5fa09607ac5949061048e2c8c407838920e642245578e87196e2bc465d8ac71abe3f9a743cb1320e62c948448aaf20962c9c33c9061101e0e240f58b290172091c5918a0f197652dc56381071fce1adc74389030bf6367c6e292531f6e3eec5345089a0962c9c59281eb1652091c591943114a62b1c57891f1134a367c6dc8a6f162541ce830880f19660d6a830ce4120c128165028b2ca0c317b47434cdd873e2034269943923b606cc66e4e878e1232ec563904b048e2c8c59481eb20c232dc6dc8af1155e13948f881c91d0d) (ReplayFast.packedGroup 6 0x1b5c92c846115762c7c08f8afd0a522d6461093ef064a2ef40be8ad3229e0c5c02080d91fd526be23086d70a52047c3f1c577193d1b5e076852906824dc4416817d0dad1ef63918bff223d1b5e076909f08c22c3c58f811f15fa2ce493a8b59168638c49d3939f1e72023c6d6895111f20e3c1c983911afa242c4bc8a5d0b0e317c7d290828c774a8c88f4567814a2da2294c461023e03b436d86c916a2387c5a1446188c205f423086db1f2a2aec23086db17aa49642948503022d14a608f8afd0a522b4c5a186bd0a06118436d8bd5167203b47cd852915a60c5c08f8afd008236b46b789790d0a0c948bc452988c21b6c5ea8b3901da1ba455d8529065230f45878e311b5a3e6c6b794fb12f1118608f8afd16a2140c230863b0a52159a31dcb3901da427c5ac8b431c6236b47cd8caa8acf118407685670abe2f8a2b3cb510a0611845698abb0d92047c57e8b3901da2d640308ddd120a36b47f3844b26311186281811f13de4ac2086c317111a20e4085810d1af603040de8a50838b07d47ed411f94e20c94076811f0dc21efc92a817d1059047e37080ed023e15b45bd87bc823f3e3437080ed167249646aa85671c622c3c31d811f12f23914a068ebc823f167c6d68567023d03b60e280ed0fba03b40e28b5f048e2ce40768f8d163e1184015944f24b22c3c31d89791c8a23e419289c90a72019405f80d90a634da48a7446181da3e44230881b01da32c4123802b08c2496440d8b51038a2fcc07644619c7e071637080ec826307b411540ed838a377c5698461048e2bf40768b1f0056513c0e2853116864c9435e8955175e50e409887230e9a4722298c2470ea6528c829813088c31b6c0e243d380823aea076c1c5103603b43ac875b207e43ea076c1c510364e940764399903631420e2c399038a2d0c57e824716722d44015808f07a62c3c70b815f163d0f4e1e9824702bd0f4e57e8b51038a2d0c35a824716724e84015808f163e4de48788955125a10f401f88b687330e645698abb038a091c59c8afd16a200ac0478b431b963aa46d68503163d071636487e302fa2d44364839915a62bf41238b390056023c6d68ddd15763e5458f92ef185e07121ccc39900560f4c57e8247167236b4a278461264a23e44bc8d591bbe2d42230cb1f048e00ac04783d3161e2bf459c8dad0dc611845a88d4d17fa25e21e9c3d31e0e00ac78b8b1f048e513c57e86e31e9214c21e9c02b1e2e2c7c123944f15fa1b8c7a483ed07a614c699288f912f214c465d43d39e2e0f4a298c247167200ac047881b289a2d421e9c6e304423b121b7c3d30d0504668bb8a0514be1f642988f3f1a0a3e0c7fc8317011e169450986010c0a16c42d7836f12060464519881b09b20b6c387871b0fbe27d452a83bb10d20e241c581071f3a26ba298ca5f011e1f24519836f13a611be2c787e086df297c519858f0232297c519881b09b245dc502808f0dae17b4237872310260e246128c2f0a6218043028a37176a17bc5098e4505b61c6c66e805d188e24041b783bf1ff2059c7c194ce988f1f246234cdd8e361c6452c4c2594be28cc36b8c2f08de023c29886050232206c26c8a37176a17bc50985af0b621c6c52c454f862e072a237c53114be28cc8bb86d7185e28dc04785ef142618043028d9f140a046440d84d90a9e34142d785b1184a3b0c23784030d360844639c8690e362952617c6c90eba3b0474f8f5c984b136450286b71cde387451b454f8a62297c47c8e4522ee28146128315062e3fe47c68f8308de153c28a851907ba3c1c51b9329229d309652f808f0dae28cc8bb8a050232206c26c82db0f9230942c7930d0775309651985ed0712491c8fc88130eca003480d8fdd03da14547df8fc88a63046452f8a33103613648bb85310e46023c58a87d91e7e28143e4858f05b64c344da8aad1f1a2bbc8f88e690fc114c652f8a330b1e046452f8a33103613648bb8a05011e1f243ec8f3f0dae17b44098389162a39149868fe7155a3e0c5808bab2736146222ac4550a611b5e08c8a5f1466206c36b84d989b22cd25c5c1790ce91b5e38789f482ef05dc117458f86ce0db4117810702ef0e7c5d6817718b9046e36b881b065246a411091450b1e527c025811b259620141884a5f805604643ec882d02fa4f4251dcf290165046608c8e3e946f2cc44058b16940b2b244058ac493eb2ccc58c880b8bf217bc0fb802b011d04664058a330d92141408c480b8db6202a206c04112e21034800480b901600ac04785ef0bda13643878b191c5a30948df480b93ea1b6c40591c31465202e59a85ed101e202c1d18b8b0ec64a924fac5ed13ea28cc364893893eb1b2459886db166a1a3c2f6870f184a2cca36ac6d50ac925ce78290930e5a40224b6ca4f14762baa43ac3270c1f4df4187440d910621b21a4c5f3146e140c581423586921f648478b2f011e2cac18c87af138e21444dd8bff00ee0e4c72e90c11db208d219cc55901d61fb419191230a9a489417c8203217508d60478b2b06321ebc4e38851072625bc4de8c49068e26ec5ff87fb21820ef41b6840d07821fe4507884510fa017c4cc8a59123e21943918777011e2cac3d789c51922270c5d789bd1b0a08d4802890c846b2c4c0478b2b0f4a02a443a80c5001207940f0833923ee08d457884090d323cd4592440d811e))) (q (q (ReplayFast.packedGroup 6 0x48c1e288071c0d0f16081816300fa433c01585170d9214540738c5c8247058c081832b00fa048c3b3817786b63b4a091c16300fa12341ad8cb300fa12345d58163020646a486781190056023c3e483c50b6a206c08d817713a627344eb8e4511ce25f42c18463020601f41e28163219e04642da83a706b60cac01585170daa013428d864d0c9202fc0dc84d702463e1428a841b01751236409807c8207058c03e8103091a15ce90f903e891b01f40b18103091a097c409448d8ece489c1ad913a887f1d74923825fa70e44aa0bbc02b185e258a081c16300fa00ac04783c50b6a040c8518367142a191c695817710ae258c3ae87068207275c4be851700fa058c08c802b011e0f142da87d917221b240818429289a15dc4c48c1c820701f41e285b513ae25f408c802b011e1f244e688e70b06192425689d31c8a14641e4848d0206537a0b1c78504be1ee40b1843f00fa00ac047851700ca15cc851836705f64a348a78fdd147515ce12f807d103610fc08c802b011e0f142da89d313ae39144be8c1d0207040c5ca425f864a10fc0b185170f0a15dc37087be82c701f40b1802b0b1d058e21f87850ae6058c57780f5023201f4015808f0f920f142da85170fb2428c6e789d3139a391447c900711ce146429c8f4d0b0612340c780e104be22020b1c43f023201f4015808f078a058c61686458b6a37346ac41638f0a15cc21f811900fa00ac1e285b50a2e1f641b38163103600646ac89790c8a401a0b1c7850ae610fc08c807d0056023c3e483c50b6a145c3ec944b003235644bc89771c8a23e46cf9007108e058c65d82950a6e519c5bd9337162d30b61958e2900312e563e485b52146274c4e689d71c8a239c4be85190b06137424b8d5907920f9448a8ce90e1e11b23c2c785087e0d9c03e81190056023c3e483c50b6a040c4a188e70b0e04bc5d6836d020d040e1b383c50b6a040a3c2cb950fb201f421f81190056023c3e483c50b6a145c85189d313ae25f460e8d59064a1e148038dcf017e35bc0dc925715513096a138aac983b35bc77d4b95a78201f221fc9f500fb01f43ec8517213e07dc1e28b95087e023a48dc5b513c2277c4f28e4512fa211c48d443f82fa16d436d8d8f0b6a17cc6b681070ff612840c68389087e0d9c85189d7174225f443b8f2110d110fe946843e9743274c4e689d71c8a239c4be851b0b0e35bc77980a701892e5603e851702fa38c203ec3c50fb2145c84f85b500fa27844ef8e4518921f841b38103972a08ba03ecc250a2e1f648288103064a04640fb909f00fa1fec3fb83890e46317480d8ed3044e4df420d8ec080fb0c9403e4103864a309408c83c503ee1f6428b909f0b6a38c4047917720a2519c62392bd185a0e2457c8b3f00323bec5678b1b250a406c6ba8d7d215201045d0820b020607d460e4c478a2e38c408c83c50fb2427c2da89e113be401c62493ca985b4af43fb83890e5a317457a8b1701b24e746ac4c258fb2179a5e3cbc71c612fce05381610279246e32681c918210f161e286e117e61f6475e8517078a0c94723811917e62cd42149021142600ac0478d050b1e428c4e989cd1c8a239c28c94cf0b06161c1e4848d02c20f9448d871b00bd2fce1e28bf30fbb1b9c3ee4bf397e62cec40d83c50dce38fa5f9c7ef02fa2cc45f98f2f162a145c7188d05011e04648108d6d020e0c945fe90cd26920e248bb86fa97fb511c4ef4bf382fa145c71885171a0a023c08c8b151bb6447c1b389e11c8a1914a674bd592a214da5e3c44b29ee4bd47834a059fa22f1a3f1cf031e0d0f1657985170fb20f140be91830d922cd45648a05011e00ac22581f7105a041c1a08ab10d0a07d463843c58a2e38c40478a05166a1c2428b8e31011e281459a86db1a0a40840fb8bd5064a511c19285171c62023c3f18ab116622ef4579888b1182277c4f8818d22ee2b248a780d91cb601040608317064a2cc4509822d0f3a1a147d181f5078a294411e4be3970225825eac5171c6234140478a1301ea3e545ea812b12a12f5608c94d0940b28141988bd5167616ac579902122ee2b245f18b1502322fcc5988bfd185a274a5fec6c90e1e4e5c599945f0eba3a7a5f9c5ab197a511c4a84be3866240847ca8f4f13a61f841b382f914bf080c8954a0597aa2cec52f8a0497ab1f643f78777105a39045988a5f14e12dee6078c491216362428c87e10e1e0f7c0b6886114aa20ec674901e94e32bcc78d8b1494bf1f643bb89f50bcd28160158517204234142bb8119064a163c7c387e11d0a53424fac32504a90cf619e80ec939305341af49af93be242c4f08e450b5a146c0b085868daf06342508a5c8b2308649c644398872072a2b8ca9314a9118625984608a53111c4a0446190d2431a21cc8631151047e273805f128103b621c86c9023e164408f8afd08c22c7c0768b590ae21b5c4d7919f13c223e429b83f913c62d4421c86c90a523e3c8c58abb00c22b4a4d7c6d716a2047c57e8461163e10e4364852901da2d641c49319209e470c7c78ad3011e15c455d863b80c225544f1863b0a6d1b5e21c87fd0a5110e623080ed27a22d642b886d713c22d0c0768b591cee2d2c2948461023e26bc84f8e310fee4ffc39186db087126be2948461023e03b4764850527fd1b5e5a18461163e047c6908afc8a5326bc28280ed011e) (ReplayFast.packedGroup 6 0x32c606c886b18ca2bc2643c02b011e2cac665802b181e081c345936907ba02fc295851d160531ce1b687cb011e2cac50786c105b60c6462787ad003a271c28b88510e361c6440dc81b12c931be5a2802b1649311e3d789bb0f8a2354a5f8c36985f30741b04c2d8eae3bda60ed15b04fd26761848bc8924706cc66848fb80f623ea3a3c8911e762f2c03d899d0e8e1ae4201869911be079481e8d6b124625825f4c6b91b852f8e79d8bbb8e5629725cac1bf1f7524a62d7892896f70f747bf4a3b80c22412130c7d311c2098251bc35b142b49b45d849a786b6203a4c4c80d0f2a1b7c520497b9c1a1d4c6288e01099e0d6a4b5cc2103cd256e3f08347052a126461449298f92257c86a47c78f8e16bc2d58a0714b11f1e5078b030b7a29623bec08f165600745638b030fb21df47158b67137a303c103868b07ba3f5c9b4477d811e2cac00e9183158d06463be8bb5077606441e143a18fb2423c500881f0e9a0e821ebc3d710d20a944e3885113762ffc4de8c490a66126c38b85ab141e16fc42288a900fa256c439870f01be1f7c3e38e890fb236b42cf8b9712d6184440f86231fda222c1de82a985520f0a445c1b9272a03d449a43d787ae16ac2df8a0f19310f5e50383d71605220690b874b1b61211e4b782d706e60e4421c83c2897f2eec580401d863226e416d89c710a252c418c82db1372271c428881b0d82270c713871918ae00744dd88911d121f646d6859f097e1c6c8148a5514b2135c3ed87df114a24fc1e181b90322072c4458d9b108e25ac2d58881095e136c29b8af1162618742aa866e91032204434488b927e28bc25888818562201c273484786320b6c4dc89c710a2270c71386c1103612fc3ef83c303221c6462b801d0e3629644528e89039606e43ed870f208e295481489bb11221f646cd896b108e2c0429b8539095e03f443482b11af5211e26b83891b5a167c30e866f248e15547158aed09b6010475b886890370dd495044bf8d820c644dc89c30e320b6c62b801d138e214425f81910fbe0f0a399c7ed1601007600e8021048112fe15a83890632206c63987d91b5a12fc3978733097a1ca4715896b2082411c923861d1625206e18c89b91376224436087d91b5a16ac38d870f14aa29648238869176a463c25f84bd1c5625ac923861d0a6e2c02403c31d1e2909a62d885af21221cb44f089df1b3e23bc9838fb70e36295454c88cb106a0bb454b87df04d11ab620b86d1285d08c63db8b4116621ab411887af13762ffc6188b25150e142c8db47b796623e347c18e3115ea2c1c592807d0b4217cc5a18027030e2b849f68b3e8d5b08c498d86ad16861edc5a08f8300fa2c1a3dbcb3104624c6c1c487ed0d5a2d0c58b8323076a3c0458346ad8646009c1be8b4120760bec5c38b070b8702fc2cf8d8484632cc42e18b07100e08c43568b2507120ec43db85a10be61f3c3f6812f162e161c7c48c2a900f170c5838b43268201f43e28b4106322b2c1038ba518420d9c3588c4c8f6f0e245f2931a8d5b2cc42e18b0704622c942d085f30d5a2d040c38f8d167e2bd46ac897517fe3332356c5a1063230c456594fb13c108c62e18e3116820c641188aca8b87014c7c18acb06322d0219dc765207d057e59f8247166200ac592833b160e01f42d08b43102a048435685c3156650c49618acb15ea4bbc0af8b168b8701f401582471686205409086ad164a2cc42d08b3f0b8632dc8bb8af51596269c70245c3848e2cc40e4802b00fa2d0c40a8121164a168459f8a37239a19341c4898110a232ec7f38aca86772cfc1238b311f062acc19d87d9102a337c5f486ad15ea50d4702897b1c4e47c42e1433b848e2cc40158b25168616945a182471662072459f807d160e0cec3298e051dbe2d7c57a433b967e01f45838979107224ac1238b311d8645dc57a833b159516a623285a90b051bee4e2897d13762ffca5246d5837a0e4c48443d78b62326211ec18d13e221a2085d07707ad01f63ec8517100e45dc03e8247213e07dc08591e91c62023c2d5823d0c0635b4083884713be4334812934907121bea11ec07d0daa042c8f48807003227bc28b8e31011e45dc423807d048e07dc28b8e31162e1cb43ec909f13be1c3c3fc8b1907121edc80d410b864a1f6428b880722ee01f4123863f02161b247c38685257207d488a808f108e230411e8b1b19b62ab468c8ac4847b0c9436487d90a2e01f4123909f03ee16ac42386031b1e25443fd8c6f21b5042e192851700ca1f6436a880722ee01f4123909f03ee18fc71894672152453c04781f501b2206c5678ab715f2287c59f83170082211c44588c11252277c0858d63047a27c40c680c105a2083c5f1481b8a2e38c404788470a2e0c943ec86d5100e45dc85481f528ce019403e8247213e07dc460898513be015439687f90712406c105822b05920b0440d89fd0e0e2ad240dc517064a42a40fa86d5100e519c7e28517064a0194895881a908f303c6248fc09037145c19290a903ea38c4047914f1fba201c36a807d048e07dc5b98f291a3202cc460822f18923d9a403cd7900f91ee6006861b03011e163018bff11ce235436b858718be04f236ad34500f9191e1238c8720a1123610189fb0d160f1605f8d0082c7008c00f851e824721ec4364103a1e2385c608895080fb01f40b181030656)) (q (ReplayFast.packedGroup 6 0x313c244881a87eb2c0c6d8808f16561ebc5818db109c22cbc40f80251a6a26f462483ed160636c42708b2f28462cb440f80250c7e283c62c90e30cc90fb65818db109c22cbc636899b27322c0c2e088cf0d160bfc1fa83ed01aa23c2467d4d7160517068a483f51b19138658187ef09c225b484785d5170d13862a285c1129e270c62b84e10d1e170446782db0a8a2bc40478b2b0d7e1ddc581863f1376271c5ff8851296a259488089670e4637849ee4967811e2cac31f854515e2170435f88cf05b613843478c5713762ffc4e38851296a25941c98e27160640a426d886d11723b94020892092cb41b43fd8c790782064c434886d114622e499e44e18b821514592872d129e270c4dd8bff0fee2ebc27087f8929f2bc40478dd7165513862e08b250e5a233c0478b2b0a8a2bc435f839307222c0c31f8e27125a40a426d84e1145e1a7c48b8403260e0f9c7bf89219e462aba467c54515e2023c59585c10d7e2c0c5638c210d9a2c943d98c8d138626ec1c88393175e2ffc21388ab8e5a20f42018c530d3619f481e45c19652170460d8ac68c53100c43490d303291706594808f165615145788b030d8a3c8c55787b3137a27146248c911fea2cb42e083750c521f822e0c08f1656151457886c50f5a26ec5ff89c3125a26f46248b030c7e283c2e087e106ce0dcc81d8aaf008222ac430805f1232250486b8e9091571b1424a8499256517060478b2b0a8a2bc431f8a0f0d8a1eb44e388511386315c24d866512ca17041c98d3d05ae0a4c4b38a211156072a332c9c71e3234a424d89648a8b2c0c235c3f31b190e0627c881f0cc9087e6bc808f16562c4c5078347188d00964a78381119e2cbc10f89f9124200942f68d5f13762ffc5438add173a08b423586dd0a892e764a78381158e1bac6bc808f1656233c59785ed0f5e26ec5ff8a8711762b725c5d243158d253e2f6808f16560e046bc821f16262bc43d789bb112224840128c95240e2b1c4a78aaf06463b4c267826c929f023c59586c5119e2cbc2f68381129e0e846bc821f16261ebc4dd8bff0fee128472e89c3125a1ddc012863f00823db46fa8194929f0e04a118b2c919f0e0440f8623004a410a1c0c381165e188c0478b2b165200944678b250d66253c40c8b2d131a2b7482c8b6a931b18fc6438c73158d253e597828318d22daa467c381165e188c310821f004a08a465183d91ef10e061c08b25043e2c4c2f689211652023c59586b30e5a1eac4e18dd51aae2ebc3d080d917390e061c08b2d011e2cac594821f1626248401285ed0a96233c8208fed07f203648b886a6919f24842a5808f1656087c58980250bda2b1c36082db1372270c4dd8c5717fe2a1c6a48add164e284428490411fda0fe406c86af041608e418681f50cbb0c8c5f280b5214d152e0478b2b0632481c5634381811e2cac6bc87af0f8a35e40478b2b1652087c58980250bda283c4de89bb18922ffc5438d490ff620f456e8b271422142458194bf129d087e2f680350c3e187430d8b2f07022ca410f89bb17fe2a1c6a48add232a2c9a10fcb291af2023c59587ad13722d9c10f88ce8a8b1e5c32e8798870335e40478b2b0c3a2cbc2f6838115ba2f9c5434381870200d44908545011e2cac9188313158e08a466e45458702186c01a8921004a023c595854b0a8a296c7558275164a03bc35c86bb15e22b1c27c83e91319296e5e688c797160d921c0c921006a1874597808f16560e0481b8b2d1af217b46cd8cf5158e151c1898229164a1d0428188c716050e06a11861d165e00d449085ed16520e0456e8a8713c232040478b2b19ea1fb456381e713710e060478b2b0c3a2cbc01a89210bda296c467830b06260c541c08279164e4f7480a4a5b85824542490c921074a2484163808d036a17b40478b2b165e18f452d8add150e27848918c811b2e2aba52dc39b124306d41c485ed0c46296c7268b2f0996337c59491ad206e24846af4cdf811e2cac01285ed1af2337c36086b31c3e2b1a6a9ce530fd5337e0478b2b165e1eb44dd8bff1a921c14593402589a6337c16581b5004a486266fccdf165e188c3ad876516522c9c636907c99bf023c59587230bda337c04389e11902355266fc08f16561c8c2f68cdf206e35e46a94cdfa27a200c716908f165e3bf44b684d319be00940d78be49c5b200c59787230bda1fdc4f08e2b9902357a467cb29011e2cac36086bf0d662b1c57888cf164934d6a5b8adc91e334c469a406f84f209cc478800d08ea3e04037421f964a087c5634e298e3230da70fd24316493816020840312c21d0c75b87f89bbb023c59586c50d762bc470e8b249b9b1ebc4e28c9102d245626bccd79160636c60478b2b06320c6c5638053155d36ae7e8886912b935e60478b2b1ad70c64563820726d202fc3458c2107ba1ac46054d5f811e2cac6aacd051dba2b1a682cd0518413496a538aae9a0b023c6928b2a9a03188c418438186ba0d941c0867499bf0b14164909706ba2e2c189405b80b6072a66ec6bb164926263c38293092a2962410c817208a336c410903f131220348dc881710422c8c0478b2b294e1f94557859f1b05262640b8cdb06b620242628c3b1311336e8658bb106b533460ee912a87430e844e54ccd8cfa20ea665c08f0f5e2caa038c07115e132de01587ef073e0c84731830d18de) (ReplayFast.packedGroup 6 0x2cac5d587531652088456386c1290a1d9c006839f248e089c3c181ab061a0c543d989c318ae389c0ac86a104161c8c0478b2b0d82009459190291af647c426b803f17f22bc2027c227225500960478b2b07da0f5c5638319009e26e44de8c490162145c012863f06722cb4639801d15ba1c3c5938071087e10dc8478d8080e3023c59583ed009e2b1c18c89b90a2e00743878b270c7e31cc56e89c3175e01c40588025141e2c941fa8b2f17561c8c9c890e109c2082c1b386970f42313a270c39f1cea39921fac319137226ec5ff89c31c4e26f462487c50e361cb438c83470ff21fdca5a8d4720510ce61eb8ac70162009463683f506fa0ce45c385db1ca608243b64437a256089c13d8bf117990fd656e808f16560c6402789b9138e21444dd8bff05b602c4299863f165e25b48808a0521820f021ebc0b107da145c54042738cc62e1a10fc2731ca501c6058804f011e2cac36086b30d7e2b1c0388b248163013c0478b2b01621b043598823158d02c610f8b2d0162122481a808f16560fb416cc7eb0b3e394c4a98e208163023c59583ed1ad602c2145c3dd181502c610f8b2d18da2cbc058808f16560fb4589804f141e1ebc4de89bb138e303c5ff885120de42348328b2705162a841dd83670fd6167c729895312950a2e72e911312da1c8c5c38ec71ca508d60ce83ca843f087c027808f165608d435886c10d661afc5638b2517ba2bc210fc04f016235e40478b2b07da2c4c3d789c710a20b644dd8bff137a31243ec8b2f211e3974a5a821e846b08d4012804f131a2b745d59391073e491ca64808f16560fb45898d790f5e271c42889bb112202c428b8cb70a2a529c563822b1c163cca11ad3c5009d02c6058804f0eee023c1458829165a2cac1c48025046a1acc5929247278908d60478b2b07da2c4c02780b11af21ebc4dd889107421ddc1458829165a270c5d78e27137a303c28b80250c7e263411a8add00f20b5415a82b10f0e1c3c5d59067164e1df43ae894b164a4c1c34d948f07ca39fc27343a18336067c29c423587420a2c596804f07da35e411a43a185162cb402780b10eee023c414898d16560fb45898d790f5e252c1ee870f164e00941c492470fde26ec448868b040e080c73288fb21d2443a16ec72d13762ffc4e18baf26ba22aa145c0b110322cbc88083ed011e2cac6bc87af137a303c1c4837d0fd6167c729851b017e4b52058cd7905ba2cb41d0828b05ba02c21d0c2dd0fce2cb216ec3ed009e2c4c28b82dd06ce0dd41b9836d075a2b743be83ed011e2cac02787af137a303c1c4894b0e1e146c59380bf1cea0d7c1ae806f07ba023c595804f0f5e26ec44889c318ae389c507871914b2218448c86830d161c14358933303ea1c8c56382390f0e09041588a2f0866524a16ec7d9011e2cac3d789bd1892009416e84370fc252dc84742dd809e0fb411ac5170ef9013e0478b2b07da145c0128b2909c235e41d0804f165e207c03991dd15ba2c9c1b682351626357c4de89c31376271c6248baf1122214438b834718b21f1c46d83f505ba0ef41c4838d10220f5c3a98b250cf21aec1a543f5965213841d0808f07da08d46af89bd18920d1c28b804f165e01cc56e8c59103e47745938d7916261c5c3e388a50b3e26ec44880250c7e222c887853903260f5a11ac4e11652013c597807315ba0db440f8d79011e2cac0128e93155e365c4de89c71892214462c859f046a0e241ad83bd09e6442a11acb29009e2cbc40f8025101d013e59484e1074235e4047863f1656013c59388470a660fd43d689c313762ebc5ff823515e21ab459286792952437473b833307261a7a11ac81b158e023c59584e11af20fd43d689bb17fe270c5d7892d108e14cc0278b270fde2ca41d083ed046a31e4259873d0712366c25d8a73087a2c94020916b155d206e60d8b2887eb211c6bc8b29011e2cac40d8b250d5a2bc43d786c5137a2b1c624803b231648941fa4847809e2c9c59484e107420fb45078b131abe26f44dd8c4917fe235472e8717172d206e358808f16561ae435d8af1158e19946af88bb07e9013e02786659c56274a027cb291836023c59584e11af22ca43328b25158e1aec3d683f5074226ec5ff94a9138e21444e18baf125a315c1f683470c7e283c40d83890726013c39187510fee3edc4678533297e2354983821f2762211c48b88371c0a0f940608c0a919f2c4c34f80f117363c42027c08f16562ca43328b25158e1aec383870514224164037822b06be0c4c06c88cf162603bc078804e919f023c5958d790f5a26ec4488b290cca2c9483f853922ea4d2c8a4481b811e2cac2708d791652199459286bb0f5a0fd41d089bb17fe52a44e3885107da1fe44b787230e0e09ec8958b131cba087a1fac9c710a226ec5ff8b2909c20e841f683471af2145c56e910106da0fd2332c74b0d8e2654136888109ee3d72270c4e11659151627c855503011386a118b2887eb0ef41dd87e105221f1c54243ed87da2c945818db109c22cbc1fa8b290a8a2bc40478b2b0d7e31b4596898d15ba253c4e18baf004a140c5d58b130e462dac201869b0a12082c94543ed87ea2ca45818db109c22cbc6368b2d011e2cac1f6871b0a8a2bc435f898d15ba253c4e388510c7e283c281850904063a043668ac705b6199417f80d3044e3cca332c3672292)))) (q (q (q (ReplayFast.packedGroup 6 0x283c0e48f630782194c1b4836b059e0aac5d484d71452295459484df10822bc21a4c08f16560094591860f0a2e1ebc4dd8bff06922a1a423c08f1656183c1c78b85011e2cac0128b23103a0dac1b4838f141e17fc32187af1376271c5ff88511afe0f045d4849b14a920761c78be7226a2a1a3bec60f071e023c5958025164635e41b691371709183e012860f165a357c4de8c49103a1df462c481d8c1e2cb45978d5f137a31240478b2b004a2c8c56e839f103a2abc00d8dad0fc2360c1b385ed20462eb45d58945016a4b547078e54903b2cbc3078b2d1abe26f462480250b720d9c3f0877d803636b2307c77d15ba1f1c1b38b2f011e2cac0128b23103a2abc18d81c91996271c42883bd071227743078b290f8a2b1c411c20718420c84410d17b22e12076597877d15ba1f1c40489dd103700fc19182550a2a02ec0648530901340d41b3808f16560fac345868303ea081c17886b1158e0c643d689c3138e315c42884e116520b6c920901d04711f1e0478b2b165e34cc59487c7155e538456386c10fff023c59594e1158e0c6481d832316060bec05f87eb0b3e213a2aec7ed06b603ac317855c8f8f34cc59487c527f62b1a3e2c08f16560c6c36087b3138e21444e2897d1386389c0128b230392023c5958a0f065f189477183891706194419790288efb2cbc0478b2b004a0df461381d5102e2ca401f839f175a16e459280b5155e1acc5ae93691c1e429c4e18ac703ea315c793868784160c4c79986398a1a4462319c6c10481183e41085ed219516e6191839f24562eb433a830c8a9707041d083bc89c3336c2f688208037006c28443f58e9a205c6f943ed8e4609b21ebc71114a90aa60378704819f1acc594401b941e023c59580251646006c59384270a06277459693991af20aa406787af1376224400b870f165237bc64a86c71a35033e2fb85fb019d0aa60478b2b13ba2cb46bc87af137a312400d8b2721660d9c70782031f7d033e3d789c710a216ec2dc86431a7a295443487df055244da04fc0d91cc1006e0478b2b003636c43d7401b938e21441eb80cf011e2cac04f801b07120094591923f16520fb482a8aae87db023c5958053158e49041b3903a87af023c5958d790f5e271c4288b2d1af2027c00d8389004a2c8c1eb8add040651047b28aae87af09ec93380b18ec61c1a04fc01b07122cbc04f80b1165a357c4dd8bff257e3ac2058c09f235e09ec00d8025011e0e7496c882e813f02c456e407184f6454200dc01b00e22c941eb809f0406140c58983ed16520fce85e868487db0094591808f165635e43d7868b13860f741f9892d1c362bc21ebc0b115ba170473a40b1965e293c6bc808f16560cd40128b23013e1eb44dd8bff0a062c4c8808c76813f01c4592808f16561ac46ee94bb0d0e2b1a00dc01b1cea04440d7809182f24ab200dc01b0e4617b40388b2503ba009456e80911652027c401939106762c4c05891c7165902c60478b2b0d6600945918a0f1af21ebc4de89c3137631245d7889114da4c1c41a853901b6349204fc4d3267218e2048c0250e9a140c319401b941a1c1c0f8827700e22c9404f801a80e300fc0388389011e2cac0128b2f01221ebc4dd8bff1122109c7cf85370ffe0fe43918d388123023c5958025062a089c1878bc9084e3e7c06c86b122ad01c6730822701b20c2c18a808f165600942138f9f1fd900fe0488add073e023c5958025007e15cc0388d790f5e26ec4488b130bda2c8c0588dad0a72360c06c8b9f155d02c60488add01622c9c3ae8de08163023c0128071016220c4119ce1d0d8e3a02058c09115ba0e7c0388b2d18a22072048c08f165600940388b2d1af21ebc4e38851137a31245918c591b5a02441c48f65124102460128071011e2cac01f85731af21ebc4de8c4907da3984113889f18d501c603880b1007e15cc9914071811e2cac0128b2300e200fc2f68a0f04422b1c1198323155e072404888211652332c16d8625138a271c4be885119de1942048c025164608cc1918aaf03920884563820b0162023c59580710fb200fc2f68a0f07ae2ca466586c105b6270c4e289c718ae25f44288f271ef60f0c685809111e90f5e40b8c50846702c40478b2b00e200fc2b98b130bda3fbc18640b1811e2cac038803f0bda0e241ad88091042133c5948d391996270c4e38c5710a202c4557832303f6082c1108ac724821b0416d8367046608e20fdc3d70c1d01c601f808f165601c456382210636152c557835b1012133c1eb8d3910e901c60478319165500fe0478b2b03f60884563831903f60884563820b007e2b740478b2b07ea383459486c105b6332c4e189c700e2315c428881304720e2418181f51a2e49021fac08f165630540fd8227007e2b7462483ed804a2cb462c85091b5907ee0fd8b2906731d4c77b41fb811e2cac19c831506320c6c2a591a9061e235c5638aaf01d61d9c1eb887503f6510428a4339807e2b74665807110260ce41ebd22f08361aba19cc03f15ba26ec4e3889110a201c4409838901622abc891832316260c3c06c937d1a720fe429d40b1804a2c8c7f38b8a80e3271c42889c31c4e0094591808f1656283c39187670ed20d6c0069207294e2b1c55790290c4a2e0c771403f804a023ca42839f296e2eac3b38753001a00fc18981ab175a0df4418403f811e) (ReplayFast.packedGroup 6 0x5940be86c91f1e20b41a0416586560e6401380ed089602cc237851500fa2c048bb801b229e0364074937d07b62934076807d160e07dc3e48165161511be23785571ffe0c9432389ef26dd11be013839922ee0c942f3817d08de157c2c7c543279111be01383990bce1b6c64f4399804e03b403e844b22ee091c1cf8dad073211bc4ec88510c8614cc399858f02a9190e225802701da091c6d6846f01660e7c8bb851528ae190c7e3446f80361f242374643804e03b4123811900fa2c04225839916162c146d6801b0f9245dc4e689d713b2239c4be88510b0e35340978aed175a3e441b3815487330e7c1cc40b3804e03b403e80b3073e190c58583998732192a321c07d1ce102ce8bb802701da112c05986430aae3ffc03e8ea48c8707dc076807d003636b45f681f700fa2c243878b0b0fba01f45828f7d15560724326897517fe05f49b08b068167112c8bb8027016603b403e8b0103ee3a8458492f1104e4e8c8798aed16121ff41928e3f27922c1ca3986b101b236a2059c0ed00fa07dc7508b09003636b45828ea5064a05f4583947326c2376c4f0836711f21b6c5de822f26aa3f748a780b31f423ca2317c3d90d46166605d8312856f084415b44e195862c2c5828aed1b962aaa232c5a10f9e32ac3968ed515dd0dde4f886d685e7101452b428da50a06162818b1a819f041c57340b183ee2d5a047c46908ca312a01fc70b0e0e13345e64025880218ac329401b819e2b1c0c28b2905b6006c0478b2b06321ebc4e18c57004a1fbc0588377165a00fc59286bb051a2b743e387c51012206c557428d86fa429c2dc839f175a383c0fa868704710616012837709c22cb2067c0b126d10096146808f16560094591801b16060ddc596896d165e2e1c2cf80b106fa0bec18a87af137a303c28c89c710a227144be8d85149e283c1908323158e2abc0e480c31b06194c3f984911f7233fc1de40b1811e2cac012801b16060ddc596828d017e02c44b68b870b3e06146c285e30632129c7198ac6816302fc067859f011e2cac0128b2300360ddc596828d007e02c455780b5063607246cb89c51922042406c8599158e0bcc9e445998642304c2cc821907b602da179c2f30fd22eb440b8add0f8a2ca2058c0bf019e18bc00d8377165a0a342708b29158e0b6c0478b2b06320094591803f164a2d744e3885113762244359832301622c4c28a914f01b214e432183c306ce1ffa058c3230fda448c765839f06b607c4058844e8c5f29f41bb8b2d051a023c595803f164a006c2708b2916ba26ec44883231626145406483db19621666a63830d073e235c4ed844e819f023c595801b16060ddc596851b181e26f401f84e10f56033c59244df94221c1c2e0870500de0d7a1bbc599164a0a344e587d9211e28046bc87a1011e2cac0128b23141e18bc1bb874d27222ca441883a30d662d9c40789c3137627144e385ed06763a6c5d7889112fa214458983670e36504426f43778c5e0a344e587d9211e28040478b2b004a2c8c1bb83a3128a17b46c18d248c5f1f6c1464377851a1f6484789cb011e00941bb88311be50dde1bb801b1605183e52c916486ef0ddc006828d011e2cac0128b231af21ebc4de8c0f0a3227144be89bb11221ddc2cc8b250fb2423c4e584ab0c1e2c4c5d585ed0c9232f424b912129bd183e14687d9211e272c3178baa8b330a343ec803f211d137e3248537095e16621bbc28d140241644e542ab8e0e37bc3828dc7249d078e10a81e30012341a146c08f1656137c557831b17a6009459184df155e07240478b2b0636183c5078bff1d1e0a341c882ab165a1ebc4de89c5138e3204624897d10a2326c69e886906ee0b3e71c8f7b14a90aae3078bff051a0e2426f82cf15ba2f9415587f70e461dfc07d8389059e2b745f28ccf06fa137c1898e7d058219945f292d5055209fa3bfc28d07120b3c56e8be5199e137c33285c3214d199600d80b485572ffc1468389059e2b745f28ccf06fa183c26f87ef0556199400d865c8ccb009451985c383de44aa155c2fb061a02d40d5912e851b0094591860f1d1e137c55782cf0ff61fe463c82ab051a2cb2155c025164607240478b2b0636183c50787af226e299c4e289c706e625f442883c105560dde5fd8a9c851b009459181c9011e2cac18d87d90f5e27144e38c9112fa21441e083bd05562ea414688d911e624f41bb805d02da05c4329877f19ee13a226fc01b011e2cac2e18b2d06460b3c56e92c90912137c56383190c1e00945918a0f160636b41da87af0df62c4c4de89bb138a271c3f68c4917fe25f44288389068e3c844b787fb172e2a74a5a8c288b870c8c1678add011e2cac26f8ac706320df44ee82fb170e170c58144df840e0c8c33284de8efb0df45d244df9f960be41678add004a0d9c1be8b2d1b5a1f82167c60f0fde023c5958025059e0c6418d8ac7155e34144dd8bff150e29f45194349a06a48ac77742cf908e023c595802516461df4596860f071e0cd43f78a0f06922c0c3d789bd137627144e386fb181e23bc5ff897d10a235fc543872314660b3c55783232246137c0e3852100d6122444b813f07760da452a8a930e0e2c9a09fc38f150a0edc62f8a59050e04fa290c323206a48ac8d044df877a0f04329836706d20dac5d482fb14aa02fc2488520859f1c8c1c780251646)) (q (ReplayFast.packedGroup 6 0x6c19580ed1b5a01f40be8b0b06da31644eb89d912fa21446a68aed1f220ca408d8154865714cc06980050656061c3648c9f09fa15da195c32b1e3910e6328864d0b424d92195c81503ee034c7c88331030e009c083855300361f5c6a0804d065607ac88f8ed513c2036447c8bd918ba3a2c11490ab07520fe467d87b523a50cae7c890c28653034c0be83250a660014828882d2855034e01381d70a6645fa030c325065207dc0028061162a009c083838f0fa2034c8bb8ac9062e284c1958b3108722cd478292bd05b61adc4f089e313ce367c71388510f0e0eec1e0906d052212541b681bd1ee219e49828c1e887300141958b31065207dc0308b15004e041c0c380ed00fa04645828a87284227846908af286570014195817d16690cae70386c9065207dc0028061004e041c1c787d122ee2b240698777105a414494f8af31b924f82030c027020e001419481f7071e034c8bb8ac9062e391c579832b1f321b24582807d01da061c59a82db00c2252448283bb06ce08bc05f87e2865700148bb8ac901a6391c579832903ee009c083832b166a3c146bf8b9313c207d47a78684865700140c382470ab6450a194c3290a060ca419593a90652034c07a8a390a110cae0028b15065245dc56480d301ea284c5988cb915e61e7402084030e122cd4195820b17b228d406c8bb90a760bf44aa81f518ae3462195c3171af622fc5e588910d321a6c79d853b0cfa19ec398865a8653001406980f5160a01f407688150f7e1f0479e800522ee2c1403e80ed01a603d419e8b0500fa3824076411b8652351408d88032595034e8bb800515620cac7c8804d18b6034a1d5c90313c241b41e08c79031a10e2069c027020e001422a81f7071e034c0c38ab106563e441d58b1521861b242a9801b0c2e165406c83f921fa474a22ac00501a62ac419583311c110cae069800515622cc422a88151b720caa22ac00507562ac40698cc115e638c400d8b311592061c77d8027020e07dc3968d7f14e227847a78f948757034c00283ab1561034e0698005156203b403e94991609034e0028ab101da01f458293710ad6001401388b701a65104026822f23021152195c0051562061c40a8efb28622b2435b8815030e2c54347802b14a60cac6de8af30242100c0f5828d1316238c28a93cd0a750506192824728ce001401381070ac62b3c3678efb15f20724020855703ee1f447b183671a5607d40a089e11afe4bcc9e889728ac70c94026800518b6026c01381070ac62b0455284e50392155c0fb872d1afe27944be86510bda3ddc08b89391879155e026800518b6091c2ab4563809a001462d809b048e009c08387a902e22aa413480b10aaf00ac19e850309c10cf61928815187e163c3e042698e5a46120b8c2db004e041c3d48fe7136a0e241c7836706da406c0588d2b01da04c4164947a8137091c0268005004e041c5988acb167e2bd427282db067a316c1348ab312f20c5c7f381c91c0626d44b8838d071e34f45fd809b02e231bc2f88a82867b240c134c839111a2bd456580051662091c0268c5b064a2acc02a83170392010468e4247830e03b436d824700fa249c5834247830e03b40df86db124d06fe03e8533000a009c0838b05158638c45768e890d7a31644e989d713b22234495897d10a23df45558317008244940df840c800b091c0fb8027020e00141c7826923060cf403e824703ee38c4583801b1916155c2b68b011eb22bb2134c005067a01f45618027020e0db412381f7071e281c134864715da158c555831700821dfc58582db0e361b0c63883bb1206240441c8c491af63164387871903be2c240fc8bc71166006c2d888648eff09a42ab8ffe8ac727bc41393a284d3001419e807d1586281c01381070f96091c0fb8b010ac60c5c5558f8f27461ac44138b0b23d238c4583801b1d4209a22b1c33d00fa00145618027020e0db412381f7071e158c555877f02fa2c2c82882db15da0eec3648a3a8eff001419e807d1586158c1928b01048e009c08381f7071e38c49e4801b01b2185a2b1c33d00fa2c041238027020e0db40fb838f2746209c58582db077647a47f288ff160e006c5ff9090800b3b2467e877f004e041c12381f7071e00142b187c50f86327c3648505250a165400d47c58a66158c64f824703ee1b242828b728f873e0c12381f7004e041c19e836d071e158c3e582db193e1ac436485050036180c86689e710a20eec18b89f7156609a639682690bd51dfe0138107067a0db412381f7071e158c7c18503193e2b1458d8aad0d920b6c18b8b1707761cb44e046cf9df60c5c5674687844600d2332c1ef29c5192e06a89f28c8739e4562463b8d7a4a02270c0ed1b5a01f42708b068bcf192432684e52805131e26984c70cdd11be3c1867500ce05e4a65444b83e2231c73e4399958a2bbc8f88b1a851b2ccc5988b150cf2388a0b2c1f700364ff42f985a50fb220b46de8f0913ca25f4a3087d903ee006ca3393fd0be63c244f08d9f14e61c3c1464027804e0c94284820301c7170417c40b3925a2582013c02702ca112c237851522ee0c947ee904b2791009e0b2839903ee009c076844b016611bc03e8ea122ee006c2f3874b1d8e1b3c6cc86a705ca038a2f3c32501da01f458586c9155607dc5808ac30f861efc416856d0c762bb20b2c399004e) (ReplayFast.packedGroup 6 0x41e00091031a02491a076c447133d034e05c8a1111f902e605c802b12fe14440a9859b1c9102e6015897f0172368c28940b9817200ac4bf925d229102e6015897f017211fc38188ec817300ac4bf8e490a2501160008b55045a1ddc55d831b163e00ac00d80b916724964a2787af1b0626ec4e285a70b4616844488c9112fa393c877865107f2034c5a18cbd09d224fc4a0887910b6011406340d38ea6380205cc0010056006c3f78b550eee2aec18d863f00e6207c4cd80b923ba2d0c5a580d30dd613e408380ed1aee1d642b44107903e4712076c0ed0f2243641ad40ed95760c6c8ee8b4b00564e6400d87ef1ff6034e58f867915fa4de435c87b1138626ec5d7889117d24424872874681731d4c4f6409b8002288c5738b49027604d4047408784420b9a03ec4270a12432410c928680c30df40ea402792a232f200cc50b003500162018946800301840028027020e034c04d83310002061c7d080ed022e01f47188dad160e2bb462c801b13a623e48788b010dd2091a000c09b06623e2c0be81eb013600640698061000a009c08381171c62006c00085a11b5a2c1c57692a70d6a021c7ca8db9102a07dc3718156810f2bb45808a471bcd000606981171c62006c0be81eb0136006405c8061000a009c08387a902323e541a0848d00fa03b440a81f71466021c118838f1782119465589e113be3b84271800115de39144d889690a320bac17682f28233045c0be811901da01f4741411981a61b8c35881171c62006c0be81eb0136006419880f500c2001401381070f52046457a8aed14062bdc33c8f7d0a423094244880b1b66101408d80b1102a40bc28a87e70712453c1b380d904c214e417582ed12a2295c6f2411ba78e0364232411981a6045c718801b02fa026c00c80b900c2046c08c8db9102a4abc0fb411b8136034c002815f0f6e07da08cc11701a638c4002809b0032123403084e50dc6006c0be81eb004e041c3d48e17158a282c58c839905b609a44d289ab135a02c42908e4512fa40bc244851b24be1374329838902ce1c4c52a886904c60ada08bc09b000a22dc029804c8137026c60d809b037e012c12b40fb8056006a04dc09b0e12075c076800501a606fc04d8247023205f405c8061004e041c0fb92e5064a28b44f38851267e03ec321853d08062aa47e18ac081f7034c0be81bf03ae03b404d824703ee001401380b902324b944f08d9f13ce214499f86db020e28b439b84fd022e40e41058bd9203606c4325868501f642ac1178c6b23024a54242859c8137075c076807d02fa00147418141105a046c04d800503ae050441680d3004e03b403e817d037e3a0c19281651c7e18dc49c409b828207dc0df817d01a60014013809b167e4c6c93c414181a6057c0eb80ed00c200ac00d85a500fa05f40df8e8302823bec57c81c91aea06120a0c1d701da01842d281bf01a605f4002817104b205044f5890684b32bbc5628dcb155905c60eb80ed037e14cc0b841d793ba05f40c381eb0aa606fc069800504b232742bb833d03ad09660c3881503ad06fe06986e1064a38fc65c8e310aa2061c297417d804e041c06984551c62006c3eb817d00c2001412c84e1030e03b46d6807d0a5a2c1c55581bf06da07246ef8dcf0be607da270c259064a034c22a8e3102fa0014032917727923f74270936b2095096606984551c62009c37082588aa30014013810701da36b403e836d18b22764428852d1cda369437381548a5b001403e8027020e31644eb897d00c22aac0e481190c99115676189dd0aa211540be852d0e1232ec076802b0036034c0af8c9d00c216940b88aef1e8e2c6c6e58ac482e301842d280050232034c2ab8af915522b042f38fad02e1155e03085a51be253e40e48efa8a5b154422a8cbb0a59154608d845581a6001422a882d0aa23c5c123455188aa00144168c1b0a5b034c0fb8027020e05f403093d10036003c27ec0ed00c2006c06981f7004e041c0028119145a279c42889e512fa278447c85a5172243c48e58fc31551115619294d705fa11546954137826e4e4222ac0d50056009c94a83870a0e0a6c89c808282fb3e0c1988f8b02fa115440a8120891b2c1c523903088ab009c083802b0036034c030800501da36b403e8b0715da31644e988f921e22c042af8c8b037d0cae0e38cd882fb01840028027020e07dc7c68f83178e006c2f9832b01a645dc0fb8f831f1a01840138107030e006422a8b070e5a05f222ac027020e018406981f71f1a3e0c5e381870fa2006c2f992f313be242c4f08e4506621684246858308c64b5c290432b81da36b46b640d381a61b2437f41d783ae07da194cd1915d9075e030801b0be600140138107010e27944be817d0b424554768417d9616055e57691851585046e2a88c9c81a71ea406980b127a6046a069c0d31a822b14030811b030e2c6c0028027020e1fbc1c7832502fa2ab479581571fce006c519890712fa14245048d6e82fb1fbc6a080d30236061c0308005004e041c7c881d702fa26845ff86c927d2154c0f58a3319d505f60c38f91004e075c1cc94ff03d5046e0698061000a009c08380ed00fa046c1948b010232075c0be836d155a2c6c548898110a23b8c2968ac486531b240be80051c7e27d4416411ba0b603b403e80d3136e2c02069c061000a009c08380d30aa6))) (q (q (ReplayFast.packedGroup 6 0x71c6e740cb81960622050cb31168616949bf409180022b4455c831700022cdc5aa8ae7232e2ae2037d20d01e60e7c00080f30122461c3a68a110e0a01bc050810b0d061a2c36e86df009a0d7c178837b05ee412426f8574821703cc3a68705005644742658baa81231d340798a110a121d3438280f307ea461c508806f04f200ac2f0809110260e8c1aa800d03b211f423a80b7031223c2048c0f307ea00ac6d6804701221d343828463003617b42658583223a257c657868281e71d34382802b230e055c42b868b223a022c0a086dd25ea127c36386b101e6042c04880a108c6097400d8bb103b2011c3d589bd13763124477889110260e24284852b084e149c6fd827102b601b40a68189025617bc1b3858106a22b7a0abc0a128ad03ce3a68705230e00ac07986dd02831a1474e868281e71d3438291871b8e5304358874d0e0a02846e380f50122118c8c38777249e205c0a080f2829b011c015801b0f5626f44dd890b1122160c015801b1e7e4c942d28b31197a2bca0a0d45710ae5102095d39718b2292a079c02b003636b407987ab289e291c4de8e21004604aa085c0a10e9a1c148c3802b0996414c88e93b881e7011c015801b1b5a1eac6f689bc81431d34050874d0c61037e36e868281231d3404886310e9a0244050c9e90e0a028406f87990dba204c28192f5277e0e8c82e932a81bf461c15c829718360b92050c02b093a13043c780f281231d34382802b012212742608dc709061b741b740918002288c3a6870508c600ac378877701be011c5aa80a1012228c44af88e51bde39144eb8b0d12b61462079c36f090502460008afb08c62c7425a8091168232f480c80a081bf461c3a68817249d0286000802b003612d40238b551462160a048c26d0d8e042a022c0011b3e32043d68b8c803b0e7c00e8313008a39f48118bad0582199434583d5017901161cf801d062601140f882c106b21e0a022c045003a0284048839f06261a841148116812301141cf836502f200ac2ee8091029902e601581110f5e26f462487e121724a4a050c39f003a01ce621830c808b0e7c00e8313008a01cc050903f217a025a050c01d26b244aa039c073073e0c4c05c80a10592414c5d540b9873e0d94189802b03da02440d783f2814308ac3a9826d0d8e2eac2679239233901161cf8c38803b0e7c015801d118e0d7200ec0a1073e00ac05c82c5175600747d590530a1a03ba00ec00100560e7c05080b9058a37cc160801d06be0d9c8b18bab0bda0114418861d00020c5406c802b008e142496087af137a26ec62488910fc214e425f401d80560e7c05080b9058a2eac00e854720a50076050802b223204bc1cf80b90582458c18a82c5175617b4022801b008e01cc30e8507043a04443d789bd1216161c06f801d0a1d02e63c1827f00ce19d2050c39f005602e413a80a08173496c04840a180560e7c05c81ab01e2028205cc02b073e112c8b1832304ba02e43118bab03de003407985030a86034c90291491d2a131a069cbad016a383a05cc00101722eaca5b80d301e200343ac8830822300047f440d3808a02e45d5802b073e112c8b1831503ba036402380d30f5e26f44dd8c49131e22440a08b191e7e04420a0c72301b200ac00d853921922ccc088857f0e0219e43878b310ea62dba088c0d900561f84387836716de2eb43ac81ab0019034e000802b0036288c5a48b1d146212d459b853912a223e448585870b061c5c37c890d1c7202bc04740b980560e7c2259163036640fc0884045873e00ac02280b91756034c048827503e240fc189811122c5034e1cf814106263ecc1cf81410626011401580d305820d740bc814d802a02f2069c39f028202e46f98bab008a003431184cf098a045c13680d282830e7c015846f000202e4015839f011a296c1609163062a03645d585ed16aa44b40758fed163d02e6022839f017205040a690870f050536015867500ce05e472a9022828300043918b55073e0c4c186820b16da0c543ac876716a22d0c83a8592817301141cf802b012207c405c831281230d740488364817300ac1cf844b22c601148f38b430e462d2c12e82c50cca00343ac80b902230c8c07940b980560e7c225916300022d545a886b3062a19e40ee8a27066a00ac00d80470a062c3c5b3917d137a263c38084690d1620fc1ee80a9181501161cf802b0116022402281ab01e232a4050c35f0b821452022c39f062601145d59239035e2d92022c001073e0c3418a831304162d545a58723008a056410c8e6115a62d0c35d924b255101161cf8313008a1a8405040458116005c1cf830d062602243b7822b064e14340224047808e4e640159264808f02e484788fd008e4e443ae81110277005c1d1850d294e0f5434582071cca458c1788f32822302e484780470eba23f49c883a30eca04ec088814106260c34115824b258d050605c88fd211e011c9c883a30276044401c413b817223f48478047272206ac0a680b9211e011c3b188fd27220e8c724911d2365046e00087ab16a90466154870681a700041868313045645c412491e0808f02e447e908f1756000405c908f11fa1c1c13c903f0c461c1426586350746447463580470bda006c3e480d300de2d541af86830d16081c17b82f10b8236b46c19085022e2aec36e91de822f00044068d011025) (ReplayFast.packedGroup 6 0x3ec8c18f232376121c0fd830904b202dc1ed841b17323e14136820905ee075427687ba84ef201412f83a7074a0d6c00e80fb237607148c183d907f2130c19c829b04ee3b140eb8abb15a62bf43588d2d1386315c49689b316c63dfa19cd1830d8e50047a8427787b2460c1c4811105363b1435887ab137a271c624885112c616ac3ef926304ee142217ac0bb061d0a6e1ec8303044e1a8c28480b70d060fdc94a82fa838b1abc353820b04420c0c358826d2752449c0fa829b02221eac0d7c9bd1892258c2d58ea4831306240d4c573202e3c7c905800c8313046407d81c50452089c19c8753103e204c78586c70d4e50148b0800d061a06bc0d482f505e214241ec8515084206249a58e7a8673071411483390c46075219cc1c5044e14241059207003a011c40987670d421a945b686830d0a529c1ea81f5009200e405e830d036e075418a86690cd6117c05cc29b022202e43d787df137d0a6e2888aba838b00740e293230a123c7c13bd22d04061a2c8d5885c838b03ec243830b06460c4c06c8315240e09dc58f8ad31576075c7b48fed138626ec2f68c571122204c29d875323ce0fe45a880390d561b045cc86cb038909de1858315003a03ec19c81110f5e26f462489630b563a0a08cc75d0e0e04646cc83a51ef209dc31741198eba01bc14d80991be60e7c08c8be503a902663ae8707233201bc07d8a7703aa10fc1ed834f06b652ac0a9809926450d3e3ae87072332132c8fc847528ea404c955850900ce480a14dc75d0e0e4664037834f2476188c083800d17561324a3a901310ae1abc14d830305f1024e3658092869f1d7440c938e81c312bc205891f124a243c44380e11e82161c2c287d3091611b2143c7130e22071c3158a591775099635f87b3138a25f463381c1194a167c272908b01f63bc44e38851137622444e18e270fde43bc1ff8aa30e920ad48b941bb8812247c49288370426111a0c9c1c916d104e640b853f19b5023e1c681390fa60d441a783bb077a0a1c13282ed0376064c047858a854f19e41539250865719e439c8bea85d320cc85141a18b560682028c4e520521e1c16a8051080217742fa886d10b20ba419581c909324e02174c65317f6169c550405189ca1e1c16a82e9205210f421a84991f62319c32985f50be2169c02845dd89ca1944778832a8ba3027461642e78da20b9a2e7c22705cd17363d589bd181e419a2e5c4950f0d0b1e89182c70fd916460fe85908abf011c2af40f38b7603ca2e4c6c71101171e22793208a5b06f42964119942204622e2c81712f516a63e985a88b730c144ce41cd864607322bec57d0c79168e2be85e88b3b15f42f140138afa004a2cdc57d255900562be80148a2b15f42f044878afa1452241c57d090d054e2be84828037054c00d45978ba2006a0a3c1470035052e0a5801a82a3054400d45938b2e006a2c7c5cd003516062e7801a8aff186400d457b8c2a006a2bcc613003515de2e5801a8aeb172400d456d8b8e006a2b5c5c5003511fe23f801a88e711cc00d44818902006a23dc47b0035144e289801a8a0b141400d45698fb2011c3f0402f803e00ba2b1c7c920f5157e60181d682171e8c085428d88de0a322adc7cf0dad008601089888aaf1f345e2455388522a3a2a8c5ab203d14f622792e486ef1f3c1bb452f902e285211ec7cf047914b630290e68a570b2c7ea452794862c2a288d23d03ad143e2c981d6805700ac2dc450b8922537a283c6c5100d13f618e8cd4887f15cc21f44e385963dd2270c6dd1175131e36292b2898b0c8c76544c1947a115a001c0030cb506363e7818c897f1f3c76a434986460d2225ac6cb1a9d12763aa88ac892f1b2c5fc448d8d6252ea066c0cd03610a0e40c828288fb332410e446fa45208ba232d2b7045d115691b822e88972d6c0c343f587a247ea1f9c59d00350e8e4de8c491d710e66359869686df07740a682470d6e0a5a1a0c7d10ff50cf60238b5103ae37545a14331857a0c4a000c0011e950c9e00084b485470004151401180020042192c0011c850bce0008a18856f000449a42a980021fc214bc001171909fe00092ea84d3000497e4261800249ba12cc00123bd095e0008a24849700042ba4249800220a2123c00115a108be0008b36843b000451141f7800220ba0f6c0010af107ae0008b4883bb00045a741d9800220aa0ebc00116a907560008830837f000457d41b180022c720d5c0010af5061e0008b0c830b000455c417d80021bba0a6c001168105060008141166e2d5403780b1008e05340b8c5f3003105960788c32829b000458685b500de02c46b680cf029a4d24895414d80022c342da80f314461bc43bb89df13ca31244be87e10c920dcc24a8c288283000459b8b55161a16d403780b11446011c3788777163a12d40798d6d019e050400d815b06e60534244847b14aa4c9c5a08f3902be27844ef8e451892256c862415f9d1e1284434415b8b6a1f846e789d3139a07240e08e4511f22ffc46a851b0a723d340abc4a116d1053600085b514460dcc7f983890ff625a44f089e51c8a25f486284970c9210ac257860e828316d403780b10de21ddc48d8e8f0ff6050454489cd12ea36ec3f041418b6a01bc0588d6d019e1ddc48d87fb0712447c391934906ee21e45d087e102324272085c5830b1206646d740f386ea)) (q (ReplayFast.packedGroup 6 0x27740eb40ff81fe3c8c0c342fd841213ea0afc6cb286503fe11780ff02be168400c415f8916057c05880ff0f4608bc0f58511063e133c17e894317fe05c43fd42fd8e26077428c83dd1b2614641ee851b017e053486e89e710a20a4418a878b05fa081c2624511845e125424c8519181e25dc0b88648863f075c05880f50f4a08bc267831f0eee07dc27fcc270612033a18fc21d0e42340c4c989991222071c19c88eb13c227944f38e4512fa214428d8ef302da17fc2fe83bd077e2974168831e899f0e243f6448b82be03fc088822f0b6a02c40f584c9029a0c8c3f6848b28c9132652f8f0a89870074067415f81fe055e191825481ff08bc0d8832702be075c07f80b101f616840ab8e4511f2146c28c8539017e0f7406c878b064602e4298415781f6168407a87a303d60874481895f12f2161c2c1925f015e1bd437e846908ce055c067809b05d60d1405c828f0522004441b814d10e223a4108831e82af0df401540ff82be075c19381b10f4608bc0f580ff13c22a1c8a387f7019e07740008521170e1b1c9fc40ff8fde075c19381b101ea08bc47c8539015a03fc5c384c90b3e055c88840ff815a036411781b109861fbc0eb83270a2e03d43d280cf071e2a1c191852102ae279c779885101fe1ddc38981f7061103fe10e81dd1a06306c9a5828f052a092c02680ff077d132647c8537095e39145c38c270b3e07dc28c948f0eee4484285415783621e8c4bc897511f22ffc46a812502ad130e24a849b09324cbc88843d78e260f5a0afc32703621e8c11781eb043a03cc64c84c3019e16d43ec87a303d6007419180b109160ee439e815e89871e94a2241578f4606c419381570a71122e3d18bfc88eb239c7a9443d8f4617cc89f87f688731604036440b86c64e2433243a58112199433b43518cba42a21a7c5710fed0ce63e68e8f15261fe2126c5a1049a35ba194c5b71edd0c26117821d0fce40d43f2859f0b0217cc00781db13bd0c0e6b7822e84ef04d461b41fb862a0eea04dc0cf05d6026a0edc7d31216076c234858283b7242c486858705d62a620e2c089011a1d9499541378186183a009c503234e2f0c07d81c50ec64e4440290e1294e03c41868321026208ac32e801703e21c2c0a9806903b6004c09b41c5a07e204c5d5835b171e44ac382885704e211d40368b7d25550626a0d8acf0d8a2be2073c20d03f102e608c80fb0172039c1ad83a5074e1d9c83581fb0312097c0e28b1b166a13648c191bb13ba2b3c57c8b0b06321b146ae85a120822714710897d1b690716073825f023202e40c4835b0ece41ac1d383a50d1e03ec0e28a1b16662c648c191bb0bde2b3457b831904c9097e1ad876704bd0716073835b0ece490c0e281190172039c0c4835b0ece41ac1d2839f03f6113c25583a7071203ec8dd89dd04be092ca0d87ab138627144e38e2712fa214413b8a0b16022b1458a8aef06320b6c92f8287078109dea0d87ab138e21444e2897d137622444e18c571c4e26f44858c0f06b612ac07d847d04ee2c14a6a8aed0bde19440e0828684ef03ec13b8d4b0bde43bc2d084d70b060fe42318f8484ef506c026838915922bcc18c82db24820f041b381b90fd6167c710851b07ba02fc3458d5b03ea288455841c5823202e4073818906b61d9c83583a5073e07ec22783a701f6471c01487e70fca32d465983850b3e17b48dd868b009a092ca0d81f505e20bdc82487ab137a270c4dd89c51216389c62b889112fa160c0e285e717221bd47108ac915e614dc215902883130d6c1d2839f03f6113c0f5818903b907ee2e288170a5e30ec172418986b61d9c835822f074e0e9407d918323762774123825f037e061c0d883270b42356497192ee825b206460c40e78352481c05c80fb18da27742438189102e07ec2908323294e3c3c186948723ce4df4073881323760f6c5cc86b10bda13fc026824b201e04b42cf80bf04ee1eac4de89c5181e25f428d930084ef07740d88187045e06fc1268d4c83f702e40d48c6d13ba03ec24381fb1d7e0fc41ee83d5255640d405b859f05f60c5413b8185030e0c9c117829b9ae6146213bc7af137a303c28c8b05155637ac58041fb8172062440b81a918da277407d8487240e046403986b103f618bc40986af0bda44b4105830d062a09dc3d789c512fa518c14d8af915e62aa40e48438853709dc3d789c519223d144be89bb1122270c62b8e2705362b2459a853515610a6e14d8ab7209a2c2a14dca9118ce14dc0e083ff050d09de12381dd030a061c11781bf008216846ac8dbf1af507ee05c81a901f6277424380730312205c63692070e461da43b3800d0d420c2c189831501b200e45cc81f505e21fac2cf81fb048e07740d8822f25de06fa0fdc7af13762714448897d04ee07ec57c8aef15e617bc2f341fb938a25f40fd91d1159d09de55890c9155907ee4e28c911386315c1e98d19166907165558ac306522c2a039c9dd0d060f5428080bb00e61faa0c4c1a90052203c40686830d424c8a05cc119008e00740c481c518a23064407880d240e06a43b391b918d6529c9918e61061a012410586a10d4a142418a868503da07d4a3680b8838b528400e80fb06b60e9c3b38cb51966133c4f68d39230646ec284889f038a0134125830306123e5a0c4c1190312201412f827706460e9c40283a506b6) (q (ReplayFast.packedGroup 6 0x61c2d0814d043a06c419388e11fc650944af88df000a161c4a184290a3609861f281611fb1001619381bf000a06c20d4c1eb0152053433c807f016203ec3e98061045e040c91f81d70b4a06a40d8832711be1e9c4e688e311ca316485990f10b0e033c1b381bf025e102c80541a98a06040a09bc5831f121932081c77703d602a40a6867900fe02c407d87d300c2040c0eb8139045e061c2d0814d03620c9c4708fe3284a25e44a38d4b0806101c2854103845e01fc05880fb030e16840f580a9029a19e43e98061043a1f6438a813703620c9c7f19425091603cc08186ed04dd04de03f80b101521ddc13081eb0e2a1c5c3ec822f00fe02c407d81870b4202a410e801d019e31644e989d71c8a25f461081a905a206140e48d6f0a36194c2f8813685a32ef42624261845e1b7c36e81bf0353061c12385330fb203ec2d0801d019e31644e989d713b23914446897d10a2146492f83dd0f1613140c2840d1c0612c46b740ff84be06a206fc6cd198e490c110918b0d061d9c1e88bbf06b600e601c8312815301fc05c80b080ff1fbc03f80ff0152005c3c582031e161a1408886cb03ae140413040a980c207ac03f818701fe0cdc1a281dd015208bc19c82d107ba25d475f80de868b01840f5807f030e03fc363868307ba0cdc05483398a320b444a143378fde08bc2cf85b50b42075c3f281f7063f3c2c184c2030a250bf61be8b8708164fe40bd859c85a31f345ff88df0de61fda14dd12b1a6e1524730428f844226a212dc1d70b6a0bca100c7e50fce16048a040ff83d601840a686790f9a08bc47089e126c239dc00c832681cb3c2c363820103de3384036814506c1037e6ac81be812321a41eb407f863e08bc03f85a50a0901fe088807f030a37bc0df87ef0fb2076411781eb00a60244123814d00021af433c8faf049901fe3f787d903b207ac38a87170e1e044428b822f043a0724048814d01ca01fc1ba825b01fe037a12dcdef037d03fe38b871510c221ec02086bd018e223c4448baf17fe096a072c31701bf306c123407f8fde1f640ec8091029a08bc0e4807f1211024670e9183053501fe117821d1836091c1c983910f9a42cc4eb897d061101860f580ff030a024405880e5048e01fc147822f03921e8c10e82d1071e0e441c980cf00c2037c0eb870f0e2e0bf41848977189242cc54e8375069d0c260e482fd0ca6193479084610bf22a74436804113a6220c446900085fb277c4f28c4912fa2a7432642d18a2e0c5c11781c90f46087416880cf00c2037c0eb870f0e2e42541ba886114aa017c43d8339128227844f2888d12fa031c02090ac85a30c5c1178f6b063d0a3e03f851701fe06140728247062e0244058822f03d6087424d828f019e0e3c17e88ff05a22ffc02090dd037e38740a642fd862e072469e8fe71eca34441de42d18392240c47f888d17fe043c19c816f10ee031a147c0ff093601fc0c280e5048e0c5c04887a3045e07ac10e806103ae076408887170fbe16ec52a828f029a387414dcf0b1ffa1b1c17e428f8162072448486d5072221a479c824d8a0606c206fc489092a126c247871503ae45043f5858f0be6193c7c4858280ff024405887a503d601fc08881dd03ee075c389871109fd01fe07f8187030a0a3c101807f0d8e1a0c1ee822f01520a6c2d08512815344ac193407f8eee03fc0c3818501ca091c18b8091016208bc0e481eb043a053403f890921ba0a544f089df13ca279c7228c4912fa21445fd83c105a202a41948d02815316d454e8d6e80ff02440588001029a0a3c10480ff030e0394123822f030a1e8c0f5821d07120e3c06780a903ae093403f83dd0082037c0df40a9970e2f942cf812f02f610f421c407f87260e441c7831703921e8c38a85b5049a01fc06180a9193209bc44e8869123200240f285fd0c760f92147c0ff030e06140728247062e0244058822f03921e8c0f5821d1e16053418486dd037e010419b828f03ae35a41264337921243741b389e122a60bfa184c14d030e061412383170162072410e868d07ba09340eb828f121243741b38ead13c10a3e0588389071e0d44067424d8e2e1c542da85191286303c7228bff12ee274c79081ed8c824372072c24d03ae277407f818703ae0244058822f030a07243d281eb043a460c10380010efa033c1c78d7f26d22e944f089e7017e0d9c81a8e4510a20efc244851b051e16dc1848d030eee07da04dc06106fa0bec17c80b5081502460f68503098603ec117809b0be217d40f680ff030a1e8c0f581870b4203943ec801d0122033c17682eb18b20e2c1a28011139a11a4473858881cb02e40a680fb0b42091c18b8533039207ac10e81d7027207743898711066e0844434886307ae2214061851b129a224c08480ad01c90cde0a6824703ba1adc18b821d06de01144c28903181e3f9c771851b066e05b447a44c383da11761908254849b306c088409b83da140c07d822f01fe06140e487a3030e09342d08d6f017e25dc4c0890b10a24da42c38583048e04bc18b8d3d013600741cf8be483db03ec07f8185045e08740d883270986061c0f6824d0b4235bc05f80a912f2391447c8d9f26d202e428c90e50a6e091c024814d07ba44841fc8407080629440df836f0dba1172261c22f0f46061419389dd091703ec0e481d70b4a373c1b684c2863f) (ReplayFast.packedGroup 6 0x1d4c6c980310162022c00880af0d4a06940b092d12696110c16f8e590cdd058630f85410cdd02be0c3800502c21b1c78583370116075c3558d37012e0b8c2894031800a05843638f0b066e13dc03681cf03521e3427c87530162022c15081d70022364c16981b1006e48ac0188187056e02bc2bf403197ea00c20d4c6c7066e022404590f705ca1e6427c84f71b260b4c0d443378eae43dc6cc800d09e64a3c3cc42e3815e06c2150c2a11e150b7e1e883f50d4a0fdc189844312450a860b082a105be0b8c0358d9285c7058416f81b10466061c0eb808b040602e428980b1015f16ac05742df8d8e1ab465083451b260b4c94a83eb04fe2ef40ac417b85e20c32035c6c70eae43dc1368d990aca4b4420d91ec80cf37bc74040278f9a0e3c40089df121616a40ed401182c2009c0588005002213cc16f814d000205ec32a857b0c36019c03542df811a1d54363924305531e6473582e482f7009c0588011000a07ac0a6800102f6198c03382a90ad6175c2e98ce300d50aa600281eb0022009c0a680b1000205ec331866700ce06fc0eb87150e2e12ac10e818703da391447c82a9180a06c46688b75030a29f419180eb23c90aa610e81eb002212ac01380b103ae1c5c38a814d030e07b46cf8e450b3e000417980050ada051c15480190d62370c0d8406783d6053401380b10002075c38a8717000a004427984ab0b3e08746f786dd030e0bcc0f68e4500ce15b40a382a98b3e082434683c5261d019e2cf82f30dba023403384e105ca1e64268845f08ae01241f8826b86464b220bdc67903ae1c5438b80b109e612ac2cf821d02f6061c17981ed11f2367c13581b1055206fc36e82df00ce1384a3742df8dba50040a342a99492314c60282470d620b8c0a3426b816205ec15481bf04d60062154c08b118603ac2a2426b843a12ac0eb87170e2a061c0f6859f0eee09ac4ef8261182109ae10e81d70e2e1c540c381ed0b3e43741c4821d04c21fb40c241ed93a627840f642618cf21f347228d9f11c22dd428c81e513fa10b4641417b8ad637bc281806b837e06c484d911e804f001400884f3011a03ec40f92c50c461d6453f879b0f2a29d436386df148201ac033829d0a062d84212848309a9004600280110cae19642f6859f004e15e430e80350c3e05ec72982df0f360b14164922d225505ee67880b103d6075c1a2814d000239dc17989df26860b14927402780220014013817b1192188a0bdc005002217b40bd81b10b3e02c40b080af83d61f4c05781d682f7167c0bd4027800a004432b86590bda167c013817b81f615d40a3817b0161009e0f5814d0cf206c401380b10afa000482b87950d62113436e81be804f07ac33c85ed000a0874962801d0c46075c067875b0e2e1c5453a81db004e06fa008c005002209840584181a4362a7a033c06b00ce168a008c01102c2075c02381b10b3e00140f580af0ada051c0f5804703ae02bc3f7818105e60cdc000418184fe40b40a8800d04d645245e6417b83ae1fbc6b680cf04fe40b40a8800d04d60b7c5e6836705521c8c9698000815f08743018d6d019e09fc0bd836706ea326463f818113c2277c47c890b2686161c2c186f9121a02bc09e818b21ca00340c282c10646045417d41818942155a0bdc603191e42cc23a89cc82c3508c002401182c200140bd801103021ab46c9850d0a01060600680f11ca62094962877514ea06043cd8661054b15340dbc3d90845060614f87e68023001496280b1104a44f4067838f1ca60a140c3857503d61f4c2ec87d90b3e1ddc04482a505be0d140a680010cf2004433085550ab206dc3cf81bf030a200435886df0c0e1824123844713321c8424a8499275500469628089068a053415280b10bb2394c2ba88250b3e0044075912b069e15349b983f519e10046412913d019e0e3c14281870fb21ddc10e818109f206fc0db88010c0e182422389990e42123c24c8fe30a320bb4175894917020f3c00841b7830e2784722851b017e40d4a3c417b8b3e00140bd800d068a0ce4058800105e606dc006912b04ea48b21a7c313036f088c895417b800a05841a7814703ae167c0f5808901e20d440bd85a3094e0984058800105e609fc189830d064204c4345417b8316167c10e815d039e05ec64c81b704fe0e9c06780b1152617aa1a8c0f10316058400281d70b3e07ac10e835102ba073c0bd8c99036e0e2413f825f019e02c41b68a930cbd0d46363834f028e4fe42d1434f80d6019c6714161800a15ac2ea85d70ba6445c6718160868b1b1c68a433986b629120b0cdef03d605840d881bf0fa6098405886030fee278447c8c05029a0cde1048f0a84c3207c4d341618e4606a400080b106b605820d4cd9325a209b20b0c81f1021051e2b6857700d902a61f584a8814f15d45c3407f814e147a030c14707e500961ee8d92800b06a408881d713ba07ac054814d0352077403f80b101f601841178005037e061c27286b50b421c943e9821d136223744bb89a300490016214807f0162018407d81eb0fa602a40a68679035207743898711000a14cc1178187136226143e9867911c226443d388e511be250c2d08725043a3f8c28d82610bea17c419b8007001211a41e385890e021a740b082ad14c10cde1ee83e5122a247420483251b8909863e985830b0e11a41304005845e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29cc6cf89a5175e278c3e681dd05b652d49858e770f0e0e4c2588d3a812f02c4342868307e2025c985838f019e4504746912a812f077435b81ed048d011600280010222075c0ac804519a60004088800503ae05642f280010222011400285550346075c0ac809701e200340d480b1019e0e3c0d9409786261534343912a808b068c00080050222075c0ac80b1010a07740f581bf0436091c127817d008a0614048c0eb012e0c4a022c005000204440eb8159029a077416d86c3034602c4042853303d61c44389863f043a0c5c020804507220e4c04889a513c21e1c73b84db145e1a7c8b48a58812322346cf8f3706560242022c041062e1b0c98590dd08020ff44f0804521d6043211fc0b1071e08fa127c005000204440eb81592256089c69c8771058a48b210dc159016229f40df918b029a1ad410d89e11afe033c89581a9198e003407891708437145c6cf824513f9068e00080050222075c0ac80b1010a145c0f581dd0e220e2410d81a3036606fc755814d21ba27846cf823f0d6a27f453e82458416090e103832125d108fe058814d21ba279c42881bf03ba49f4200821d048e0b6c0be82d1030a0c5c1e0906d037a307a0d9c001016202140f581dd0e221c4c002863f043a10a47b9814d21ba27844f189e71b3e389c42881b3052e29cc1058223048e0b6c8918787030a12bc2738317127e41b452c42238dca07b6663912a83671adc6328246834705641c480b103ba1c4438983f90346105c207814d2616437435886b70f0227844f382471b3e21446638da7190603bc1dd820b24c1068e1fc8159071202c428b81dd037e49f40a6841d03460196075830500ca03ba0d1c38904fe033c0ac81dd01620fe40df927d029a490c12386c305b6068c1ee81b30d460c3c8918315048e06fc10e818500823dfc4988893112a3cdc6b181b5847e21840ef8e368367025c35441a3837e077412383f924fa0534345868303ea1a8c1878323172606120bdce530a02478a0acc35b239d02be52481be8073180c497911e8063203c4f6875906b5004660d84f90ee500060f58005002231840eb87150e2e00c403380b1000202bc0ac8223007105660578011000a019c0f58c6103ae1c5438b8031016200040a6867909e605640bd86850d161e2436e86df037e091c0d185030a0a06c488f8da11491068e0df84ab011a19e410e818725ea07b46cf86951b860fe40d8803509a905ee0028011006207ac63081d7011a019c05880010f9a199410185090a2644ac0c385ab03620bcc6478603223e0d9c4ef8363121637020acc08d00ce31840eb80b1000207ac3e686b10d0a1a0c33283d502b2080c05d41598d621a14046814d02b2306c09841598d621a0c1ea868500ce02c4189838921561fe44ef8c491836091c35e81bf1bde061c1018513017a37a485140af8022001403381eb18c2075c38a8717006202c4000814d015e00e427981590d621a143418d0d053a0f54a37824303fa093c17a415989e612ac0338c6103ae02c43e68679043a0564339866d02f606fc6f786dd14ea15bc0c38683099a0a240f683dd07e63914499417b8cf208740bd81b105de100c6298505261626140c38c490c8105ee10e80190a0615640c381850b5609840f641598bda134c30d87f714ea06c44f09269037d00e60028067016200c40a681eb02b200e2057c0670162053404680ae82b317b400681b503660c34189820b25021ac43428245026100e6018800500ce02c400081eb029a19e40088039104a075c38b8715044600343ba82a102f61e3c36e81bf0346033c0f594a7056e19945cc868b057a07c40ac42bd834a0c4c33780f10a4a06aa15bc185037e02c410e867706ca0d9c2e08151030e16ac851826113a505ee0eb8067016207ac33c86850cca0adc06783a524b605ea15bc1a3037e13e4a5942a180ce02c413f80cf034606fc27c86dd2965088e41281d700ce02c40a6867904460e6c15e82cb019e068c0df84f91081088e41281d700ce02c43e6814d0cf2087411181bf0346033c0d481b108060adc35882a10d290ade34282c3058a0b2415b8bcc85871a0c1ea82c309ee1e4c1fb850904ea0b32161c6850f3239ac17082bb0c5a0ade178830a844713e436e868307aa0adc3cc82b90576088a15bc2c50592088e189922d017500e6018800500ce02c4000814d002207ac3f281d70e2e1c5401c80af815e088c0df84f90dba50ec53a42238f9a19e410e81a3019e06a40d8822305432ebc6cf89e3223e437c28281ed030d088e6298a490d62091c342868312ae07f41ea8598835344ac13a82232459068e1b68d7f13c2277c6cf8c491836091c52481b1233600648518186815f022403380b10f9a0e2467882bd05961fe427c879713c206fc3588d9f1b860b0c89581b08073019c058800103d61f340a68679043a00343ba818b14ea06fc01c838904fe1fe406789e113be367c60d82470d7a292498592531f6e06c45c0801905da26c201cc0670fca075c0588001029a07ac01c86b10dbe091c057820b026208ac4fe868b03e226145d78c4913c635fc067867706ca0d9c0d18151214619c42928186815f0694189867301e203a426b81b1030a010462a40399a1a1a14341829d05ca0f5412181fd0071019e40f8c97208a0d6ca4a40318d8e50043638067000a1b1c78583370352) (ReplayFast.packedGroup 6 0x1bc000428787163f82132c5ef01f61eb44e2897d1376224486490ef1386389c2a98264838f071c2d38c2a84cb319c13283ff031e0a1a0a8c007079a28fa049c09302a21d42169cd7f05020b7456d42cd871e2b6a164c273058b43343e78c8d162d0b0e5f381fc856f2e3c0a942a196760e3c56f41b3864206ca14ec38f260614f214bcea70a790a0e5568aa7266a2af2140cb53071e2b9213fc7b3137622448c78aff164209e61ff86010a6d09ce5a990cd163509860a9870c84bf51d476b424fa23e1fdc2f98b14846f08dc98b8b32847f26f44dd89c512162ffc4be823f0f9e076c3019078847f2c545c8823b8bde17cc59042378be614f2111cadf1df235fa10dc6b1184206220fec1ed16322c6c0fdd19315b507b630190cd150e4c5487c8ae483b730c48668b14838b10fc009c1c5002506de18c8ad48367140c28480530353086451c417b8fd611ec81a4159844e28e2096c7cf0be6366a086c5f514b902f60eb82371671025623d870a81270244508801a81231204382408d9f520fda039c2791711019623f80459c92144a01cc73507dd009e3af8026806f00348e0936c804f11fc382400b8d6e1acc1234003a60e000a002d3f116a50006000811103ae00144ee8186800b0014000811103ae07ac0ee8713008a06c401b803918da02c40a687250cf21c4410e806504fe033c005859f0aea180c013400b80161faa032c005000204440eb81eb03ba011401c8c6d01621c4403285750fd6002c05380ce80171f340a687250cf206c431f821d1afe27844ef89e31b3e23844c78e2714de0bb417581bf206a0fc427a8325095227f4983930508c6002c4218701128222f413184e71c5e0852032c005000204440eb81eb03ba1c4c02281b1007231b4058814d0e4a19e410e8603223e2a5c4f089df11f2367c4858cbd037e01943f58b87019e009c17682eb0b5a40d41eb83f1106a0c9498340658f9a08742cf85d9004e161c067812f22820d7a01cc037000204440eb800500720d6c0964039800a000408881d7008a00dc01c806500e602163c5851280e74b448e986810a26089c69c931f03e5019600280010222075c0588085008a00dc01c8073048e06c40df81eb03ba1c4438980650d160f7405886030f9a0774361821d05b6447c25f8c0d13c226bc722883911f20f5c28e8e8b1f4e029421788350cfe23840f281e1047501ce8c586cd29a501960fa80b10362180c04281eb0f9a077410e86c305b6447c25f8c0d13c226bc722883911f2218468c8e8b10f610ac94b851c8073024c3658ebf23a61a141f883e907f200e410185130126033c05881b1071e165201cc27f22821fac1af83a50aea176c2cd80bc806f000408881d7000a00dc01c86cb1d7e0fc4a0090351aa500e60008039016202140f58045006e04440eb80050bca01943e684ef0362033c89e80730b3e15d432c8603223e27844ef88f91216160c231941f09a901ce5c380ce80cb07ac0a68679000200e405880850f9a0114002803709de06c40ee87130222075c10e80651afe27844ef8d9f11c2242c17592ab07e20c94254930708c611cc3018a6a80cb07ac0a68679000200e405887cd008a06c40ee87110e2604440eb8005043a167c2ba860303b6277c8124039800204440eb8c6d000900de02280010222075c0ee800500ca02540008111011a00140ee81d7008a019404881b10a2e02c404280370072005c1138073245a199414094910d1501ce113889f28ea121c2ba83f30fd60d648a081f309da403a01cc0b1037e077412386c300e600e4289911f13c20b6c7228c0d291e037e2cf8b8680e706fc039868b03ea033c058824703ba42ac6bf8b9313c2061447c83230a26025e69190da80e7033c05882470a2e077485582db1afe0e3c4f3885107aa05ec05d87eb061a0d9c0fd403783ba019428b80370d06025c8558072812f0f542808b86807300e4289409181be1b341474065836206fc255808b0a2e07ac0a686790e4a29bc20186b513162ebc6d988e313c617b463680b1180a01942ba80f50fd606ac9028d7f0cde033c276914080cb1c9433c86b5080636cc537898b11c614ec0ce8baf13c61f3446e80ad296a2da2022c517000204440eb800503d6011404880652316088c30d912b002e07f434592f50a02025c169406583d60014000811103ae0114048861b011a022c03284ef0aaa230c075912b0032012400b845908be1ee41f886cb1032120c93b406583d60014000811103ae011404681dd0e2201948e780b1010a04340ac91cf03d62e1c0d480cf227608fa0d4c247037e03ac0c28517239e02c404281dd170e033c839917b060e1fac81a91ab07d607cc0774159a39e02c40df824703ba1a2c34181f502fa44ec0758185170e2e4c067410d9ca6478c2ec82d280cb019400b912a80cb000400280450c3607ac08881d70122145c086825f00ca05620d1c59f0a35056630d854d215609cc89e410d82fa1a0c97a83f70a02025e2518bdf24ed02460ee83f9083e13442098419029a0a0c0df86b501623d0c0ee81bf029a1ad40588a7313162f6c04b824702fa02440c28eed1efd025e19089d0808b07ac00081dd0e2204440eb80050346011404b810d036e1a8c2a48312821b0a6c63d409787f20564058808503d6105c0a68097082e053421483f90c7e1ac437282470162)) (q (ReplayFast.packedGroup 6 0x5ee06f81a307ba07ac345857502f64f9a06fc9dd16222bfc0d180ed01be07ae5908aff1fe226ec44883a10d1e270c62b8e270d7e1bc41ee868b139e07d40db8ad504fe0b6c11c8633056210cc3a48786834727745888aff1fe2271c42886bf03464fa43668ad524820d9c16c41a393ba2c4457f8ff1138e21444de8c0f0212037e06f8e248213277458883dd139e2b54920836703461faa038c37d086d016e01d89dd021207bc1c48393071e0e440f5807115b24fa456b829900b61a3c1a4c17d14fa0b4e19082071041016e7f889bb17fe090c3fb89c710a2270c62b8e270d621bc431f87d9003251a4303886310da01ec45488b9132e016c14a871e85331c8c382870725ea170c345407183d600ec0f7838900e244aa0f5c03b03de0e441c7839302121bc431f89dd0fb20b2c4e189bb138e389c62b8bff10a207ac9f48adb15ae1ac4450886310da01ec45488b9132e0a6488f828f06ce016c34782d3045a05f202dc6b115c21b3455f831905b63b942e583c30e3e010402d42998e461cb4382870715c24bd47ef86af0d160a6444b43258afe00320f7c109007627740f7832513c2320416543259afe1fe43e780ed10dd0b2e10d87aa83df1c8c382870725ea1a2c0f7912b05950b86103817c85971c8c383870525ea1a2c14c8e530fd60d9c34186b103de1cb43d589bb138e2ffc42892410a26433458b89cf158909a608f878684871f44437420d8b5a059c6c241fd8c1a3974543886e821300ec4ee810915ca0a049f486b10f5626ec5ff8d7f0e461c1c38292f50d160a640f78e53255611ec8958272821300ec08481eb8712067e74c8e53170d042601d81090f5e03b44dd87cf17fe1fe44ac827282130c6418d8acf156e0df41a485d90fd503b6147804508f64502073c0ed0e8900ee31f89dd05c2113c01d81eb169a2bdc5a38ae316124c5435f8ff11376271c5ff88510ff252d463c8cc5159a0c6416d9241078241b41b490c128e2218c1f185cd1152131c0e5403b85c2113c4ee8325033e02c45158aeb16222bfc7f886bf138626ec4e289c7175e324442880e704d21c4c388803b168a19e4195885f25520ff410581fd07120e341c58a5d14b21fb4189830b157a036418a80c3038604220fec0b1145607f40db8ad505b63edc8368a9f14a907f653e8242807727741708325033e039c1348aff01622c447f889c31c4e1afc3888713138e214462b89bd181e2bac515868f007606dc0268ad505b640a426d81fd071a0e2c4368a5d1172189c52c8ee50786059c0b5906883fb02c47f889c31c4e40a426d82db0e221c4c4e3885118ae3204515863f24820f0483681fd0c4e218403a826310e2083445288b1039607e468c426981ce067c57f80b105c20c944ee8b111fe2270c62b86bf15d64fc49ea87290e5600ec0db804d15aa0b6c0fe8389071a21b445c8ee500821fb455e41fd85b602c47f889c710a21afc5159241078206e400c94690c4e29740de8abd0ab203ac8af40e7833e2bfc05882e1064a27745888ff1137622444e18c571c4e1afc5758a2b04d22c8434781fd0e261c448c181b715aa0b6c81484db01ce0e841c5886d14ba22e452c8ee508664d1a073cff11386389c81484db05b61c4438989c710a2315c4de8c0f190218fc832924114b221841e08367114a22c4147818f14ba072c131887101ce3462147c5750fd507f63478b2113ba02c45888ff1137622444e18c570d7e2bac3918f3b0e56490c04f81b715aa0b6c0fe8389074221b445c8ee500822af4054c3230a423b4c18685d909da4df423880a883fb0b6c0588ff1138e21444dd88910d7e28ac92083c10a2651a43138be3031f18140c78fec833f07f41708325033e000201dc6cd248600ec165828e833f086c0cf8cc325f5067e4ee819e848b16b46fb419f8a661c9c227863f069e3fc44e189bb1c4e2ffc3898711211a1fdc6bf94b50712067c4ff824526620c6481484db145e1a7c52c85ad0fda36140618aa6848b3fc44dd8bff211a0e244e18baf0e4e29f401d931b048a4aa21a7ccc3055d07f6000821b13ba0b8419287270f5626ec5ff92fb03fa0abc393844f0f5626ec5ff87f7211a067c388838f0e2652d44ff8adb0a46297452c93470a260f743c54325889e07745a98281061e0c943fc89e119021eac3d78189176e0c542b0432595f207743919311064a1ac463a8188864b4c4439f873d0e4607744ee8b0b15ca287c3ec87ab1376271c5ff885124864cc418c8019031a155ca348a5d1326189c1dd82d70e410c3e0ee821b060f2c6c1408b5303ba113c3d592711376180c5ff87f926ea1c8c289809f802e089c69c8ca307f242ac04f907e85c300044ee830705c22bdc1928b0885c30c1c17089dd014e086c1878b11064a2bfa187c7d306fa18fc393830f27f62b0418c89b905b6463c80a8339938626ec3048e2717fe172c81494b51a750c3e1878325860a3fc2187c37d13ba4fec5618319137226ec5ff908d07122e1c3f6835f1ca602d496a430793ba2c2c10d87ab060b0c144de42e18002277410d87ab05c226f45888305981e0b8a17ac3df08d20fec46942e18f56029c4dd8bff137a303c4ee82e105c72e1c0d1ce53034608249a742e196122c2c87c8b0085bf53d457042658f5a27144be89c3125a389c3bb80fb04ca01443928b1884cb1afc13280fa85bb) (ReplayFast.packedGroup 6 0x14842ec84f507e21e2c2548e6508f24df4188852b2779016e000803f03ce14841f88ba3036e0c646619330807f1b9494e402d807e0004002831506fa42dc17d82f903ce03442058203074a1b6400a80a6800b00844ee80050162077401680cf0002027c0a6872d1afe278c4f38e2710a21cb437880cf071e08743ec85df18ca1ac412382db20da172c1488f70805b00fc0008005804210a431f89dd005a28ac5888b5316421ebc4e189bb138e389c4488851033e2bac002809f168a1acc02d8bef18ca2b54054c2db019603b405480f7a052172c052829109ce0e2c29440cb8e621ebc4dd889117de1acc4e388511386315c4de8c0f05b603b405488691146032c1b483c30526072c1208f2701fa1a4c83f40cb80e2295204fc1eb02fd0016016819f15d627745888b210f5e26ec44889c3175e2d4c5158021085218fc5a6844f013e00145a286790d662dfc8be834b260e1c4c17582ed02ce20dc16a82db2161027e0168b4d033e27745888b210f5e270c71389bd181e2d4c5158021085218fc3658c6528022b5472992230d8205741c2809f0e4640a438980f7023d027e3658d990d4e027c2b28411039e050c065419f93ba00b458883050f5d047e833811e82cf1ebc4e38851137622444e18e27137a303c2e58787014a139c832893d07420ac4434402d804200b40cf8243035a059c0f587af13762ffc16292f30c060b320f5c6cb1d7e1a141f883e927ce41dc0a941678502059a0d6c02d0042016e2ba828f00b640d20bfc57500b60a3c3658ebf0d0a52bc9f3817f0a26164c69b844307ea19ba0cfc03f0059063e69f8b1a805b063c161818f0486067c0d68b1915b61c9c01641ad831e090c010819f0f5e26f44e189bb131e2ebc5ff88d503fa52d452e88cd121e06b498893751afe4c5498d86790d6645f498383990e26341c0f28266835b1b2c0d1c51304060894898419f96362b9414087af060e26ec3588bff03da35fc9ba87230d52089c289418f866a0084214863f13ba063c053803716321c9c0cf8be7045a1c9c2148335006e1f3c0c694b50ff21fdc1c4860710da22e40d187af162e26f44e186790d6626c45d7803b0d2d068e8c594e9090e104405d419f8f9e033456287af1b36463c16d8338831f00845a38b1b0f9a1ebc4dd8bff1122029c301911f1d16409439183f91c79016e27a83f100b500de3e787af0c0637544de89bb2082242c5ff88d51cba1feca5a803682cf2f9c1394165895e029207ccf7301f21d8401a40f99ee6483c64240f7895e12c482040ed86d60f0c0b3816b109d02a61d0818f078102962e5826880e3126424d851880b711ec254403b83ca085201bc44702a20812016cbe71afd0086016802103ba02c40a6872d00b6033c6bf89e11c8a277401d93e902fa00dc0d88187040e1a2c1ee92f50e0a138c68f8383202229e4169405b807600fe1be8b87043e00fa01bc1dd029a1cb40df86b51e36100c076828f04864fa406783670a46335c0be838f1afe18341168e3513c2277c6cf88ef266e1a6c1a682ad207900b601d89dd00420774058802d00e24fa4366824705b6090c08492f500b64cec382875f001a1c8c067838f06ce0e0c8088165062a305c1dd402d8076008405889dd005a0e241c7819f019d00b60c381bf0362077405880a527d21ac4366824702420b6c01b90cd0b2a185c4f089e313ce036472288391256389c428802d0a3214742cf80bf0fd60d9c1df83bb01ee0c5412c8184805b091c16d83dd08561e2c3c3802d0e4606149de80a8806f15d4013828f25560e141c1847b202200dc2bf83f31a4e06b473040a581da43344f08e4505c5016e00c87eb1ca617648958017249a09c415b4043a2561fac72985db03fe1db2010c03b13ba016c5888b5315fe1afc01080430712068c05280f906fa0d249f440f993ba2c4457f86bf014a0d9c1c48ff1138e21444e1892d18ae03e49f486cd036e2b5471282db0b3e0f0c0dc87ed157a44ac0168e6109ae151c2a1866e81f3277407c8b10834700840bdc3dd02131e2c895404393ba016c5888b5315fe3fc44e388510d7e010c052836724822b545458c0a81f30df4052c7eb0b3e3882021c03b00b62d4c57f83dd0d161a0c17083dd13ba2c441f18ff1138e21444de8c0f14561bc43ec8109139e2bac0db8ad505b6490483683691ee100864ee805b16222d4c57f8ff1138e21444dd8891138624b44de8c0f0d7e28ac01d863f164200845a28cbd10d6100c0ce8fcd02f631147129347086a10ec05280f90b3e136c3f58aa106ce21fc42a88a30086072c18c83c282f705ec1c4805b16422bfc5a98ff11376224401d8021168a21ac06c83dd0d161a0c0be8251263905ee02d8b2113ba2c445a98aff1fe226f460786bf138624b401d8021168a100c7e689bb112221ac65e819d138e21445d78a2b0c7e05ec1ee92f5188a38949a3843508761c1405280f90b3e136c39187eb1542314c98383670cfa0efc41d88a682f7016c5a9803b0042037e34582e10d05008659089dd16222bfc7f889c710a226ec44889c318ae389c4de8c0f0d7e1bc431f868f03460e241d080df27d22bac366838b036e2b5416d817b188a38949a380bf0b3e1fac1b383c303d609fc4348a5d0e92228c0108d19039507ae2cf8b21004e4aac289847b013e080c6b2878b006e4b7499184a30579))) (q (q (ReplayFast.packedGroup 6 0x168402d87af137a26ec60788910a320f743418d930f161b745a28aff21e244ac590412f8be61f3c4de89bb138a1bec607890b17fe2a244be81130a32160c25089f107923aba084c1090632048c08186f100b61ddc00289dd025e04dc60d8ac8826f1f3c2f985a1026e0e3c0078bc124e206e44ef84910862242c2c183c9095a11b45bb84e8826f16842f987cf026e27844ef89e51c8a242c4be81130a3614642c1858724be19241e4891317e504de2d085f30f9e063461884a10fee05fc1d880e7097204da097cc1b15850426091805b02061bc43bb800513ba1ebc4dd8bff031a04bc0b889dd000a016c08181230f5e04bc4dd8bff0242067c2ef82a10dba36dc0ed92f50211067e09180050f5e0df45c3859f1b0a02fc17d8323143a08fa097c9bb17fe26f448587cf160a17cc618800f07122b645c38be50b3e04bc6c18c230e662aaa0b8c5f30b422a24007817e8247040c02d89dd02e2048a0c9c74b1ded048e09085df0dba36dc23d92f52556478c0914171812605c4022c47b008905c68a08da30a25048e2cb806c8207016c00289dd0246040a089c5b30225048e0cf805b000a27740b8844f03262c445a68b3b02461eac3d786b1184206da091c5a115d61ddc4de89c3138a271c607890b175e32444be88510a36146492f80bf07ba364c5a289b105da0bac3c5936915aa1aec92981bb1b06160c53d80c508ce048a0ddcad524be1684515823b0bde17c4262886d088e2af441d8941039210341f090ac832705c4227819f00b61ddc00289dd0376073c2d081eb0f561ebc35883190ef216842f9819283d726f44dd8c0f17fe14640128236839f00140e787ab0f5e1ac418c8c211591073e002817105422b7c599819f13ba113c0dd805b137a26ec6078bff046e35fc0c681db1e161b1c6c98723152607d41ee8c750d523dcc9e788770a321474564820b044e2bcc05185ad23ee03120ddcb0515b217cc1c7800f24e22784358876a82e305c40dd87af216e06da0ddc17103762d140cf89dd1622001459d85a1137a303c28d80bf138a25f492f89c710a2270c5d78b4d12161f4c5158335216e0df49f190a715aa102c19186bb025e2af492985870b120ca45d985f105ae23ec7dc4171866a067c02d8777039e06ec0f585a102e22cf40bf89e11c8a320428c802107ba3654566417f8b4217cc3e78c3106ee063462f814312ee26f432683b10f5d050e607814282e316842f987cf02e227844ef89e51c8a3204485897d0a3205fc3d541718b4217cc3e787f709421cf40c6817114ba1ebc8ea8c5f137a2fcc47b41eb8376073c0cf80051666502459881eb13c2320401090b7159107ae00287cf21ba063412789f129520e244368005066a42dc5c387ed1592167c55881e7004233b435d8d850182270c44d8baf1f6d073e0cf805b000a277458281bb28e62c1c6fc86bb0d722b0c2708aec8377067c02d800513ba3c2c36382fc837330c42d08d9c833f016c002819f169a06e40dd80190b8d06ee4f08c810f5e306c18c8acc83730064002819f16662d3458c85f9170e167c2c08d8304d62ad20cfc019039e067c33c87a1000a06e45a291b715c24c6c0f5927113c21ac464087af046225aa0cfc01903de06ec02d8b2103722d140e7844f15d6306c0028b3b145606dc56a87af23461aec4de89c3137627144e382ed05d6303c4c78baf112225f44289253033e07dc5349040833f17ec2fb819f0a762da41948b7106d243fa0fbd4151f6a152a0f7c0190372073c00281eb13c232043d586b103db2ef428941eb853a0a5a0e7c1bb216e2e1c2cf85970b0209ac03681e704121ebc85389bd017e2e9a0e5c7231be906ee4ee8b11000a06e4a398b070f9a06ec3fb89e1190200849bd8ac318ca2bb20ddcb050bf2006458041b9863e016a0cfc40514d220ec131873b126e341a0c9c17113c2277c4f28e45121625f428c817f8b0619241e484670862142a0b8c5a10f9e1fdc3fd818d150e1cf41d8855b0c9a317c4bc89771c8a050e485851b17e6161a08fc32306210416747890d08c202b40c9865080b700140fb81210002016c082811f02862edc35986c1007e2b2a0a1c1050f55047e59f87ab004252e401f8ace820b26ec5ff80050546016c0fb811f020a080400c8142820b1f3c082411f800a0a8c4dd8bff03ee309c111405b80b6047c3d586b10dfd047e02d817f023e001415189bb17fe088c0cf81711a91067e08f800503ee0a8c98a819e835b3cb4157405b823e00140a189e119021ebc02d82ca82ff047c00281f705462cd4140817f033e27846408d970f5e2adc18c8bd1159d067e61887e50b02165c61d806c82ff047c0028143061e2784640805b0f5d050e15182230b8e050c8a381fa82871364689411f800a07dc61340ed85ae0a4c6b140a7808245a407684c70a32434424980a681db0f8c1ef80a78302295204fc32b0cf2100c17a8cbd26be18145284043a4262962010c31920050016a1180050042027c0af80a72256010c6c5878a814f148426283f10f15027e01f8020805b0f1c0dd400580422774002802d00b6027c05380b103ba033c0a68243071e1cb43fc89e313ce389c42883150bbe00fc3588247062e0b6c0c287870a42135c2ec83f10fd61a2c3c584a906ce0bdc23c83bf26fa06e497640a7804200b4002805b13ba027c18a803f03ce) (ReplayFast.packedGroup 6 0xa5c5f481d886d31aec1b2c6b915810d8e09f83ba823b04740c341139a7a30a2082c1410001020619c8c0f02fe0a740408537197a07ec089869102090d862d28b9484b706e414e8e7703b1034e3048340808f011c0694143808e050a082c0470209054602381508303011c0c04005800a096a05ec0050179068602381a086b700148f7433d800a0cf21acc04724e10506002814081e7011c07940a1800a028200ec0050039045e0028116820f00140834353808e0eaa0f1c04703c50b3e02382ce827f011c09f4351808e37321a7c04710790d360238784869300147ed4347800a4de21a1c047244100be023802e8677011c23b4333808e0cca19cc0471fed049602381248623011c747430f808e52a2183c0050b190c160029214860700149eb42fd808e3132099c00502650bd60238e5c85e7011ca5a42ed800a26ca171c0050abd0b86002925885b3011c5cb42d5800a0bca169c047266d0b360238f108597011c62742c5808e3752161c00525fd0b06002850e857b001474142b9808e4dd215bc047288d0ad6002938a8563011c69442a1808e341a14ec00524e90a660028452852f0014966411b800a046a147c00519110a3600292908503011c6cd427d800a4be2139c047257909c600292e684d3001498c4265800a4a52131c0471bf90206002808084b3011c8d14251808e28fa127c047068d092602388d48487011c7e7423f808e44da11ec04721bd08ee0238522846f011c2c34231808e3ce2115c0471e2508960238c788447011c71c421f800a338a102c047096508060238c8c83ff001451341fb808e1fda0fbc0470ff107be002824883d7011c2c141d9800a2d2a0ebc0470ff5075600281d8839f00140eb41c7800a07520e2c005157507060028b0e837700145a841b9800a2d0a0cfc0051671066e0028b58831f001457e417f800a2c7a0bdc04706a505d6023834c82e3011c3804167800a0e1a0adc00515a505560028ae882a7011c3d689bb17fe08f452a83751dfd04e638381750f2e0ae417241379636039e023889117fe180c88f88d5024a128407341319376180c6048a88825f06342ab8a9307223ac2091c04721e9004e0238012824319f48148214823b001402380b1045e075c193815b0361043653989fd21ba0ac45344109808e1834938819b1cbd03fe07f87aa8207011c3d789bb11222ffc0928c46804f009c04884211a72144a07fcc111379011e002804681a717f439e8d9a801f003c3d540b78f9e093a04fc2c70262448a04cc2b10a0d00fe58d8603031e46348208fed056a12f40cd80e6805b127c0a94029a9060cec2a640139a1e33344864005800a00a407f8013005900f62f8810c805327740148187000a03ec0d8803d045e0c9c2d0803f02060534016806f0242515c0ee84871c2e08ac0df8099013e177a01fd369007e460c05f81bf1afa0532053c6210c460d6c67a402d800200a600280fb13ba31b4014806f024207142439457005a016c73280990bbe05f404fc09f0d020fc481a9312813f35848f183db04fa02ec38388050625026e61a8b1516622b2459a8adf17de0c64054409986fa00ac799405ba6d2081c5cc80b6805b07143ae809923322eac1be84cb1d3618d2014c10300520014016845d0272026c0818c6d01f626f44e189bb138a303c713892d175e016c04f85a102f6146204fcc35089e2ccc5988adf08aa2b2459a867906320b6c3928dc516fe1c4c3c3820b095e448c55880a7014a16b41b581350186070c433405b938e21444e2897d13862ebc4968e27000a00b409c809b020631b407d89dd140e2c245828b0715b22c2c225834316fe01441058aed224600fc5558155158618945c19028805b040c0168029800a1ebc3d583150d622ef4014811d03cd00a601f8bb7102e00a46ca402d800a03ec081805b013e034c4de8c0f0b42146c05f93690a3230d44e2897d13862ebc04d8c6d24be038458c8adb234a2b144d886bb05da00b458d881719b6411461d85ed05ca2e442978a37109100b658c800501f6371413284dd005903864e2897d137622442f790c9038e3ad482f40d3938a25f44dd8891137a242c6078b1724be038204fc05b137a303c61a89bb1122270c5d789c5000a026c0818c6d01f62ccc58a8b3115be2fbc4d882ed01a62b2435d809f15e6042440b8d331a5e1b7461d946f094a40d2084cb3115921aec18c8b33166a1c9416d8b7f0e26059a069c09b000a31b456f89bd01f62ccc59889b105d62c544dd889113862ebc116803f08de0a3457994d10e76100c302903d26bd016e08189dd160e016c010937b158600fc576405b800a31b44ee8b0501f62c042f7809b15b2040c58392a71612281c22789bd138626ec4e2890b121a2ebc448897d14f60bb4175935521de00fc2028ac3106a0c6435d925314d20704a0c8f7b00b5026e0028c6d13ba0df41cf802b20462eb4069809b0cba19948b382c120a618e4189410381720012070c5a10a32146c2f790ef2192352c75a9121291e038202dc36914a900f66368004801f168409740058206048409189dd0212061c05887cf000a08bc2d085f300b600f406785df001e36dc4ef84631bd900f609189dd0212061c002822f0b4202c42f9837d007a250c4ba851b060602fc90881848213016c0848137183606da09bc12313ba042458880051676)) (q (ReplayFast.packedGroup 6 0x146456c407580ae01fc40f80f500de1ddc07d8f231d261ec44de8c0f197e01d40bd80ff160d05ee3d889bd181e32fc07f813d8f6226f46078cbf138e21444dd889113862ebc48588ef16122c04462836d054e023c5f785b11f7501fe02b87ad137a303c62480f50eee03ec7918cbf00fe03fc09cc1971609047e36e8323269650045de87bb06ce428c5fb8509160903be8728210815703fc555409d8656494c1b0407f93fe01d607f8ad880af015c0dc819b04d20e9c03a8057033609a40aa807f033607048c6817f0eee06e40ff8c1b02b61aec010800f1376271c5ff885113e202641ca8d7f10d229743918091031e51a431383bd07760b5c1068a5481231b7427c868328021a143cc83e904060b9415d80ef066101fe03a8057033605540dc8c1b02b61aec6c8842680eb015c0cd826902aa01d43bb819b0372306c0ad86bb0042270c4dd892d17fe224486e8395150e35fc11281d90e460064048870502fe11ec2fc8341047e063c1a383f710d625843c580a316d101d602b819b04d205543bb819b0372306c0ad86bb0042270c4dd892d17fe0e545438225003237bc0bf818f068e17e41a08f2312c2071202bc07500ae01fc5a28a2b15d62d4c1b686b316ce231438c89bb138e16c42d5889110a22c4438d82871e46295455e823910d2140c5f78b2080ff015c03a807f142e2b8459f89870f5d01fe02b8075013a0db41c78201143e0f24759807f089502764ff8ae50d66080438c871b0722054a02bc07500ae2d14575836d013a01fc588409d86da28ac3bb8c1b15aa1aec01088c51386271c2d785b118ae2ebc4288f231bde2af457f8041047201646148a59054e0cac52e405985ae0a4c120405780ea015c570836d00b22c1c03fc5ab070d016660d8def15960f3c6c88503162d015e03a805700b201fc3d740799186027202cc07500f22b6402c85ab07ad01e602b8075183601e403f87ad1bde0da203fc38f137a26ec4e3837f18922ffc4288c5913e2437404c83950522126ca38407980ea27fc5718377157e270c35d8baf0e2e1c54929815280af1ddc03a86f11836015c02c87af071e0db44de89c706fe312442890a318b2281c1e3405980ea27fc56c8377157e16ac4de89bb19021aec1658c0f17fe0dcc1ba89f1031a0c3c0a988631252126444c807f0279015e378877700ea37bc24687ad13762ffc4f8818d061e111c4cc80790792015c02c871c80f337bc281837c80eb01e403a8b4514562bac1518b5306da18fc3598b67118a26f44e189bb138e31244778baf1122214438d828700321c64590816b260e141458885bf12ba31fc465818103d21e9433e817502f620d41d080ab1e82443c1e5407580f2047c50b8ae126362cfc38d8019162e141458387af137a26ec1588249020631245ff80751b55047e03c80190a0a08543d689bd1376303c6248bff197e047c1e48138842b1ac435d86b3257504e656d8ae5061e0b3208fcf57055d01e6282813906c62bac5888a2b168a18fc08f8b4d0cf2006459087af04b226f44e189bb05d631245d7889106e2326445a8873030210148209081033a184403c8f3b06961a7435d821484730e348b6411f962228ac5a287770de2006460d823f16422b541b48aff0f5e231487689c3138e126c2df80d918ae2144614829105ae0a4c1c482391ac6082c08f8abc87ab1c1428982030f161a1436e92f486c714141ea8a1715c24c6c583836d00322c5c3d794bf18fa26f44dd89c706fe23bc5ff885106820d8a1eac3d5047e12321eac019027214143bb87ad137a26ec4e38c0f18922ffc4488851197e306c11f83d501ea0f2431f93af15b62b640fe830f049e182c1eccc4710c6310469e423f8dba07b209cc50502722bac0998f608273075411f80190f5e26ec5ff82710e461cdc2e38c1b0e0e1c1409c924f0dba371a1ebcda7070d0f563d789c519223d144dd8bff138624b41ea83c9871e0f221eac63f157e2a9c56b8adb03fa0c3c0208403032b08f40ca423f95c24c6c598836d103a08fc6b6412d9c264242007c1c10336067c007873702590f465808b0528e63a8a1e7c36915ea1b1456543c984021eb446289bb138e0dfc5ff885121ba0f1e1488397893630a21bfc38f05610dc62df83710ad10b3e54e8869059d0d3e04f9440859b093c1e4419185e60f120b5c37f032205ac52c424383fe017c53289991b8a1c7a102c6411d6104863208861040a0ccc16688b9024105a620d937c81a734844f081fa81330e5c06940398f5e271464889bd18921b0438d8041007205a42b4816b02de13f201cc9bb17fe0d3c0208719078e29644dd8bff1386315c01c8a5d1d62090c04c43c78f5e2714648860d078d0f2638d8102878f3d541ac43c5a31e38a21e0c60305890ec638d8a82875726e45b38aca868318341cb8340874f08040dd429d962a11bc5988af316665024201867910bd094e14e817f037252b40c742198432094a1d2c5a516090d86020836085bf0b7c56f40978712224404b41cb82fe447c0e58e8a873309a4866817e81cb05140728c2e87170e74883438799f215a21c2c723139a1c14473846303d50a9624c8373185108464b0804104223ef434d408b8116187c07882a4870706e40bf818f0d722134602437d95c22b6c56b8c051ace4dea1b2c3651aa10dde5708021157d0dbe0dc818f02fe) (ReplayFast.packedGroup 6 0x2aac38d8c5906da11740b585b1050e08e4055902914aa136c43440bd8b5614641ee80de80fb01540188013176e1eb44de8c0f017a015c07d80f500ce271c4288c4900fa121c02d40bd8062004c04e40a1a14616ac14a824f1b0a017e422805f10fa24ec2a880c4813b29f40be82d0802700c402a805701f6027405387af137a303c624890b197e02842d58d850a32428c38c8963056a4dfc06180c107ba0a5442288611ac22264009846323ae0cfc08540a180aa0284018809d0f5e26f46078cbf138e21444dd88911386389c624805701f6029c214803d0c7e2c1c56c844b16022aac1b6852d0e36316438c8bef02d616c455080a48143015c04e803d0aaa117405040a795ca2c2c0538ab6814300f402b861d00aa03ec05580a1075626f44e189c71892389c42880bd01c316ac85183671b0e287205ec0a10d821c6402a803d160e281c56c836d05b6231438d816b0786167ca40902881430154018805701f62cfc58586bb0b56023a04ec03100aa015c07d80f518ca01d43d789bd138e303c6248851014201f607d8323013a01f407d82bd15860db492084870712399418540a1981e32fc6088b0a813b2b6403ec5ab2146376428d40758aba015a02ac03108d62edc3d689c710a2271464889bb1122270c4968c571c4e015c07d8f23013a1c642818f4500fa1c6c04d80750b6202844308ab315ea015456588b103f201040ef8d7a80eb00c42358bb705960d9c03a40a18e363d1407d85b114aa29641b6816b050e028411c886917de109a050caa9154a2ab49209029145e154a03ecad7154e2b8456d84030a12080c03e817d157e2dec344409d807a3c8c02b803108d62edc3d689c710a226ec44889c3175e24b462b863f01f62cfc5728ab715f20db411c85031636100c5f78211159e026e10393691f2601f619081a8807b00c402b80fb007a026c0ff81b902aa06ec0cf81c50d661ecc4de89c5138e303c4be885105c201f40e085a124be0ca426e865328b233ca03ec09b007a015c0188155038a0b840dc81bb0d661ecc4e38851138a25f44dd88911386389c0cf81bb01f602740ad832100f902760ff832e813700c402b80fb0136169401e87af137a31244b181c7178616943d789bd18920ad40958d82813700c40e3803d00ae03ec5988b3515be284c558846516ce1c64462836d1376271c2d8889110a21c6c387828704722954599886917862fbc58a408f918a2b9203ad3fb0a1201460be8bbc807b00c402b80fb007a07fc0dc81bb033e1acc0e38075031e1ecc4e189bb138a389c496889112fa01448788723060627a40bf4075833e03ec23581c10236168405e89c502ae25f40bf925f01c100f60188057007a2edc3d689bd137631244488f2301f6055c16f8eb9027100f6018803d00ae10a4235807528ee26f44e189bb138e303c624890b1c4e224442880fb0646055c10a808f01362c12047c0fb0b4a2fdc4b1812b06ce07ac9d682f880ff16ac8ae4067943e03fc585403d8062015c07d8c65176e1eb44de8c0f1892081c029868b07ba01fc4998138806300c40338056806300c402b806f03b205540dc81ff01f6067c60d815b0d7600f40e282e1023626f44e189bb138a271c62b8baf112232444be8851011e063c020832b21e20f4c206819d24be0e347788dd31c75023e17081c5033e1ddc21486dd16be303c0ff81c10b420ca46c186530be2516469e860e807b00c460d815b033e06e402b80fb007a063c6ae89bb112243c40ab817e807b1b7460d8031033e015c07d832302ae2ef40bf914f0bde3fba018c057007a028404e808f007a015c07d8def006202ac35d8ae1160e0e8c3d740ab954a2b0c55f80a78b563d7c6cb403180ae00c4050c03d0d62308402b80fb00ea1ebc35d89bd15922afc6248196811f015c01e808f0023207c008809d80620f3a047c03d00ae03ec3d789bd18921ac408f8c21079d01d602b80fb19f2028201ec05700de01d401e809d006201d401e80ab0f6227146488f45137622444e18baf125a315c4de8c4900ae01bc04e863f0eee03ec0538517027a023c59e8acb15662c5c57a937f0e2e01042d785b114b2218449f8919215e3a441f384eb0c023e9a047c7b1138a32447a289c710a226ec44889c3175e315c4de890b11de23141b685af0b6205ec04782a7193221a41958bef15dd05ee5668ab515ee30a40208058827b2b845538adb15ae2afc077c40317de03ba055c05700de01d401e809d1bde00c4053c7b1137a312402b80fb014e2a340bd813c814f1ec44de8c0f197e26ec44889c3175e015c07d8ae115c62a9c56d8abf15b22fbc8729253298a3eea018c81f014e00c204ec05701f61eb44de89c3137627144e38c49175e22446488851014202ac7a2809d118a0db42d285b104722ccc58a8c99054e2fbc434409d8f5a2b8c56f8adb0e2a19e42b1403d80ae019c03a805700de03ec3d689bd138627144e38c49175e324442880a1007a3d1422e809d015623142d285af0b622ccc5648af306da1c5c929832b047230da055cab10b4a0ad204ec7ad138a32447a2897d13862ebc4de8c4915c62b7c5538ad7157e2fdc1ba809c807b1eb44e28c91137a3124037877701f61b745af8f450156117401e813902f716ac462403d8f5a270c5d78ae315be2afc1468ad91bfe360c38a871724a6296401e407f851a)))) (q (q (q (ReplayFast.packedGroup 6 0x15ec23983f281532c145808f2d0771021e10a91fc806302a40018315010e079c06f86c728022ef4018804d01d23b4c2e885b903a20734976806d01920fac6c940e98d8e2ef43aa90ab04da05a418640318d8e2ef427c856f00620afa06fc0a900060c5404381d50d8e500406583150d8e1a14a0081e726960b9c24e82bf0f7608a476980e9034e0bdc17287d5024d021e3698086809f013c89140d182b60c740e240a980060c540548c1b03ce06dc01a91a51e46031400181e7062a037c35883cf177a50049a5806d01a2074c976805726f9037e00181e701c203d43bb847d0f56270c4dd892d17fe08f418c830f1586037c07f823f1581038618c8aca81170c645614035813e0b1c3f680eb0ab24b7417c80350752069c67d854d01a209940458449043e058206fc63f03fa18a2054c003183602a4062c31902b502a60018c1b036e02848d280a9063202f656483b5158502a600180a79e46079a050c00303ce0c541a7809f003200f416882f90d620d9c17e40998f5626f44dd8c0f112232fc07f8b071602301457640898af60c9202bc6dd1ce5009e278874f0f31004e0c78f3b02b606ec16d86bf038a0d2487280410a0e077c7de82168007004c05c80028027004c04481bb00ae063c0cd815500061a3c8c1815b004e09a46eb82db0d7e26ec5ff8fd1044a0264618807b117a270c6408c571ae20d4a047c38903ee1c8c75540278026000c04481bb00ae063c35f819b02aa09a400c87b313762ffc6bf908d0e46009c0ec40898026066c00186c700ae02a4009818f0006460c0ad86c5177a1ec489589bb17fe0e6202bc0030026066c1348089231a057c0bf40298e7e07da009c0030172004c02b80a7018a26f462480bd0052428c9a880030026015c05380c5137a312405e80290b56460c0c4808f0e32258c37890a3052a303c0b1890b01be028205ec0030026015c05380c5138e21444dd8bff137a23bc624918301c2258c13e80bd246a1f7c0d68371071e4cc41dd8123077a490450f813e81c3000c0098057014e07bc04680e081e30cec081408d8032009c2898be11aca005c3c5857f034a0232070c0030026029c06289bb17fe0a8c00c80270e4609c2053c0031b260f7400180a900ae1b1c5de912b014d032e0ea8ce509f5015e07080cb0a0a004c00192db246a015c8c1870f03122b3c6c8850306b5038637880578026032c001918303121eb44e28c91137a31242828f231e8a015c3ef8295011e0ad49a880df8f5a271c42889bb17fe261c55f82f305b6409c061c18d0789015e00980cb0006460c0c487ad138a32447918f45138e21444dd8bff1386315c4de8c490a0a1a3c967849b0b62140c02b80c305061c6c4c3886115aa2bfc45c804105b60a1c77240cb8466000a01cc0391599031610d87ac8187004c0c487ad138a32447a28aeb15ca2b5c55f8aa700722b6a05ec7190e2a2d1a055cad50d8a2bfa054c31f0005026e0988b0080c31b1ca009217112e064a014ca07005100f62d583a48027000c0098e1d007a03ec03081af0f5d018607d86cb0eba500474f8ef50d4e225c20a841104c100f60018e1d0112026c3d789bb17fe018475f83dd0079029e3d7803d13762ffc030409b82be000a044c00300fb1b2c0f64057826e2d4a014cb1100522b6201fc03f16a500a64c38b0a8027000c0098381005100f63d789bd181e312428c92cf06da2b62014c01309f2000c36886ad0052387401e80490f5e26f44dd8c0f17fe1724a00934b092e0afc24e806d090a0224172805700c2364c3cc83dd0e4614641578b1080c316ac5888ad9266a2c0202bc1470afe018201ec003002613e4368856f06460afc2e7803183a203a409384b5019100a6110832105cd004e00180b903aa000c368801300521ebc4de89bb181e2ffc8c18d9328020f74a37927f08820fb413840298d5a000a009ce1d0007015c07d8031000606e40dd86b3002600a401e807d0f62270c62b848700b605f4767834880fb00a400181b9007a0d1c0c78013006206ec35987b3138624b40e2809b1b1a2dec0ad403d8006004c0e2802902fe015c07d8031037606e4359815503fe00f431f84290f6626f44e189bb138e303c713889110a214b45f7846b0382015403e815b040e4da437280bf201901f635982db019603da014c03100ae00a403ac45d02fa1bfa014c0030026071401881bb02aa06e401e805701f6140c0e08a95138e01540e281b903762a544e18baf1c4e26f460781c108521acc0ff863f08ba056c16d80290606076416190290e260592014c61d0aaa44ac101878b0d0a0f7422284510a321474014859f017e03c433792051439015609a85ad06d605ca009c0030372015c009817f00aa063c87680d91e4603ec191848700b6453a02ac003002605fc0188057007a06e40aa81bb0d6607fc31f80fb085211ac0e0811b138626ec4e38e27112221445f78c650152056a009c03100ea0272001c03100ae03ec0098bb70f5a26f460780bd00aa015c055807d0062004c5db87ad138a32447a280fb014e1c644e38851137622444e18baf137a31245838ad915da2c04555871b18b20db4201886b17de05ac14382d3000502ae0188013176e1eb402b80fb137a3124070807d0062004c5db87ad138a324402a8f4500ae03ec0538719138e21444e18e27137a31245838ad915da) (ReplayFast.packedGroup 6 0x44145f08e970019014e0118f2300cd00f61588c368047000c0158023064600cc1358513040627ec113926b05f204541ab80de8057013401e4015864600741cf830d294e4e44508811726fa425c0158179002901360078086807b3c8c029805f00060c8c1358489010a019c387871b007a00748b184871cc900f604585ab009a06dc515803d0f550136033805f009a46941e080e0809b022c2d587af059626f4607890b197e0132045c06700be022c5808b07025a2c42033c00f01ea019a042c00304d6014c02f8023001e03ec02292db01420fc4042405380be003c001832d00a6081c63292c91eb61a2c05f83dd07d64bd43d580c9137a270c7248c0f175e14742934087976e3194025405f809e017a041c7ad13762ffc0614079831a064202fc003001e008c03c809c807b0bf44de890b009900c61da8b1a8047008c00781c700063c8c02f804f01260a8c018803d08aa1b0406683b5161500f67918083007a000c0118033001e071c027809305460c8c3d582fd137a26ec4e28367181e2ffc4be82fb03b602dc05f83890e461fd48508f0f23764c02041c0230646000c034c5130406089c17c81f306aa0c2a02fd1830045013607a8d8502da017a011c0870046003c0e380f50006024c151808300961eac4dd89c517fe25f4034804d00ce02dc3bd8e1080d3008c0078003038e024c15180870106012c3d589bb17fe09cc4de8c0f197e31240188b35160a2c5418c83910e3603c2026c00f0046021c191800304d6020c042806907d60fc4026824b02fa41245de80c881270e7ca5b8df3294e46e2041c087001e000c9b4826b040e319404182990e1e1a2c0a783eb0b220322043c053000640ec1bd800f08d605f465340238a06006401e8023001e000c19182551dce0b4404f82a3071205f417c91bd06ce4c4432f40238a06003c001832d29c2081c63292c906ce3d6c5db82fd05321a2c38792f507d6053c72480c8801f000c007802180de0072007c003001e042c04980230336306c06280950706008c0dc8c1b02b6003c2818021137622444de8c0f012a07040498559009a066c04384c5017e3c0c3c54093863e008c0cd80031836056c0dc802113862ebc049801906de0114135400f8046306c062815b0eee026400781b90d8e500404a80ca801f067c35d800f08d6140c0c7817f0f66359c87840998006306c04980990006008c049801904a5008e60d877701ea02540118a2b0156049c07f8f231621049e0118127063e2d12093c1271836025401180ab036e1eb44dd889113862ebc57f8ad50c7e000c1358019008a2c845a68cbd10d6494c195823481331b1c04c4127804602540018c1b015603dc19181b7162204cc17e836705f602fc4274023812a000c60d8023079e042c60d809500461ac404cd4010195008e00180230132042e363868500660cda04cc0230d8e500404a8c1b0195008e08580950006306c3bb80f506463c8c04c84c5013e448c773838b05f249ac0f8838906ce2e3c01189e113be320462487ad2146022a011c0232251042e18f80951836006408580a18a0a1eac4de8c0f197e271c42889bb11222ffc624863f01ea000c1358045014207dc8949189049e0c644b7812701d72c5c09280ea824f1d0c081937681431eac4de8c0f197e270c5d78c4913760e4c075836506320282075cbff162e2c1c59e824901d502861c983910f5626f46078cbf138e21444e18baf189226ec08f824f0142048e577937716320a04195869e823f2bb4580927b254e314a085c019012a000c60d804d064609ac03480f70062092c18c9049017e00441e8829d0b6a361207bc5c1207503ae38b82d8817b4a0c15440a795861aec58340a184920f6204ac00301274d2c1354087864604a406c80eb21b605fa03cc32322463b9c075838b00f10046008851280670e74a534031817a2b12011c5ab00450046049827b1b4602548a4400380060c5400881e726d24fec0c18167053e086402d40118062000c07b8011014e00cc05c80868067000c07b8011014e3c8c18a803101f6031404585ab05fa02841b3870f0412080c3dd86d900663852008c0f70062004408580b9079d042e0188777000603dc79180fb018a022c07a847d01fd004600180f71e46022c062803101f60c5436e934b177a50043dd83670216428c4e988f90246004408f4123893a05da08fc00301ee0c540188255234a03ec070914f0d7603648648ac8821703dc00183150dba4d2ca0087bb06ce3c8c01880fb018a0ba404540a1806203ec2d58003062a0bf43d58367137a0c0460793b681074fec8c18367176e0bf2011ce21004603fa025c215010e2cfa018c0030062012c0f381b7018a020c053808b0142042c0918189009e047c8d2412382160284001804b0106022c06281b702be1b2c8d2838f0246363c2d5807c8247433403e411f8f5611f44de89bb18922ffc4488249024a36aa085c04b00060c6455f40a18006012c041808b0062029c06281b701c2021c39680a1234a1eac162847d137a26ec3058c4917fe1c6438d82048143000c02580c503ce0c5401a80a0814f0c6456740838006029c025c0f700964da49fd82650306453463283f71c65012e00180f7062a081c9b48c6527f62d8406a804b0106378c0b340f780a6081c63293fb04ca1a2c5cc83f681d3399c0c440df8ada)) (q (ReplayFast.packedGroup 6 0x2aac5808201009a0e24024c045008f45241af835d029634c2019c02b0de200243d689bb137a242c007803315662c5c02685048067002401586f10f5a271464889bb17fe26f4485800f061e3d14282805300661c6c0414033801e2adc0268b1a80570024016802b25b600b442580330e1e287c01e40338f5a26f4624824f005a26ec5ff8b4714361c6c03c80188057002401685031d490056029871b00f1002600a8033001e00243d689bd181e30d44e38851138a32444dd889113862ebc0158b45157a2d345908dff179e01247dd90e5008d012692982a71b4e2b52023c003001e2af40de80dd074244341de8fed20fe21ac05f83670bf60fe457f93691c1e0bfc59d86dd09f2102c26083e9003500ae3d689bd181e30d428b89bb11222ffc624802b01d600f63d689bb17fe00a44de8c49049e270c5d78bd680571eb44de8c49049e003c6078c350a2e271c42889bb11222ffc4e18c57156a2cf458c830f047a52fc092810310d234f448a8291071200ac56680ed00b2040407e8c0b20fe10141f2402b801e208a00ac01518361bc4019800f00121eb44de8c0f186a145c3bb89bb1122270c5d7892d18ae000c5a28abd1bfe00f431f8011005616ac36e915c807b003c55e87ad138e21444de8c0f167649fc0e4849902250056378803300121eb44de8c0f186a1ddc4dd8bff1892093c01e85ab214600544f8818d0a320a5418788690932295201ec0110005002601987ad137a00b401e800f157a37fc5a68b45145614cc4e18baf1216303c0018335003216ac85082b7214a030464c826f0642226c48e8ad50012078416981e523ee0d0a01ec77700321eb44dd8bff137a312460785ab2146058c14a824f0a32126402e8c2880671eb44dd8bff13862ebc4de898f001e000c045809700662c1c5888a07160251cc9538b09023e0c3c4fe8a73047a0f4417a911f260e1b74270820b07f213e422380491586116c49d8a5107d20a84051825d245900ce60d809701161ddc3d689c5192226ec4488bff13862ebc007803d0066023c31f8def008e3d14029818d010a2b2c59e8b1715ea00a413c8041013902164dd8bff13862ebc1878d51012a0212047c00f016e023c0499408807b306c04b808b0eee1eb44e18baf125a315c0078a2b168a2af456a8b4d16422f3c01e8def15fe100c37b8210807b1eb44e18baf179e494c4e3885100060cd40e487151a7a00f4020840306a21bdc61b403d813217ec47d803c813327144be8c810446298a019cc1b012e022c3bb87ad13762ffc4e18baf001e00cc31f8def008e02645658b3d162e2bd401482f50082027439e860b0501027600787ad138a32447a289c318ae26f4624807b10c621a445e887d1dca02741588c98813b0eb41d98569021e05bc063409980061eb44dd8bff13862ebc4de898f066a0c3c6a880851cee19e44fe8a7321ba1cdc199820f0726260c09188cd121e1c5c2028267054102164dd8bff138624b457b8b190082100c0848194808f2acc55a8aad25322aa2019c7ad138e21444dd8bff190202640198b3d166246dc02380290e2a0c440e482231a7a2a0a019c7ad13762ffc04c800f138a32447a28003138e21444be89c3175e26f44c78c4919020cd41878033162a2ccca0482f5047a19e44fe930700f6111c38b88d11276021204cc00f15662ad4556940b156100ce187833903920c4469e8032812f022c3d68503160e2c445038b090032014c04ac9bb17fe270c5d7830f17ad024e2d28e50811f2acc55a93611561022e3d689bb11222ffc4de890b005a022c0078003160e2c445558b01061e08f40498010811700b460d86f10eee1eb44e28c91137622445ff89c3175e24b462b89bd1216312400780031bde3d140088053002a022c31f802b13e20634187886310fa023c0498ac515de010410880c7012a3ac41d7856901da0e5a04ac7ad012a26ec5ff830f138e21444e18c57137a312434987f50a0e25bc1db81530b5e15a204ac9bb17fe270c62b81fb03ae1a4c1d985068127000c19a8d3f231a436c301872301b63864128408f801e2ab46028aa8811737bc00781d505561c8c05b8abd16762c84a7e8afe805b000c00bc0192256417400b878b005a3922042d02b054100a61c8802880d3070c83183c280bf000c281800f0a1209ec113815904be4e341788bcc80bb04bc52a40538b620dd4165404d912243945ff8003066a0b2486d86031d1609241c880db0ab60544128890f08da01742d7834c80672fec167402b801e2b5455e8b2101de2bfa011c00908da098a00acb1701ce2d12007c00f004606ec00a804d0d82460c0ad40158646008c0078003005600540cd803302fe046c30189bb012e0d62019c0230006003c015801503360c8c0dd91231dce0e2c1c48a7d018a1eb410089bb03722ffc792808e8057008c001826b0646003c0dd80fb033600ac062815b0f5a270c4dd8e27175e2ffc179801902fe092417a8447128201a4011817f01f6066c244800f0376000c182833d205217e402284e708520a3a015c0230056070410393690d1602fc145402b81ee000a011c0230d6200ac0078003230603a413540238056003c00180b90066008c96d806704d5008e011805f1e46000c015803300a61c3c00780f5230609ac033835b16122b3430185ab063236141ac8fed231e0e4c1c8856680cf) (ReplayFast.packedGroup 6 0x3ff48a486b10052383c284400980060024003802f0042012a004c007000600240dc86b30d761ae40dd815b09c2063a004c009010e001a004c009000e003c3bb802f03ce0f3c053801b0b56003401387af1b0a0e1c4de89bb003e0dd46078c4917fe00aa013c02d000d003600386b1000650049a5805725061a14172914900da080c0138149001a0e741af401b805e00240018007014e0f3c00781e700221ebc4de8c0f006e00c417f8e0f0816015c00d4031861200c201bc00f0006004400386b1017e02d401b840b201900de17b8031800e1ac4001837906f6301a017cc63000d00b65bc8b44805303546534009800e1ac4610804b1bde0f3a003c00700060074003800300120e7c3ae806f20b2041a00ac01501f500260018007003a002400380fb000600b400ac48700270e7c037807300b6399408b8313272204ec05d4009800e000c00e8007000617041cf8e750a11001e003800f0012071400a81c1033607fc8c1815b01a21ec44de89c31376271c6078e2718ae2ffc4488851004a06ec17982db00260764183908d1a9240a438985cb145e01a452c40138376003c8c180d10d1e000c19a802d007a05fc01b911f0852004a012c19b00060c7c0e580238d8e0d141ce829a800f00240dc800f038a00540e0819b00060cd418d8d97137a270c4dd898f175e2ffc187800703760c1419e82e30712008c0ec82c3058219e438984bb13062334487902b045605c412183cd048a0a82011c19b000600b40bf90910091001e00481b9033600540e0800f038a365c4dd8bff061e270c5d789bd00060cd401181d9052e19e44fe8a7321ba0ccc1c9807b088e21b445e8925004a447c4d881e5113600ec00380c1015a324c20440258012066c00a81c1001e07146cb89bb17fe06e401181d921ba0e4c18789c3175e19e4199807b117a39dc5398983121e0fe44fe8297137a263c60781ff0032078c0bf836f04b608b47db86dd09f2043426080c11e05008e3bb81b90336003c0e28d9713762ffc18789c512fa22444de831b0006306c016817f0046004488f83830e461b7427c80bc804707040cd8081033d005600480151c3a063c007819b038a460c282805f02b603440ec80410f66270c4dd8c5717fe00a42ab88af004606ec17687131af6077c0fc40238012005402f81d9001e460c06887b313762ffc0018505033600a42ab8877138a32444e18c571c3a063c0e2815b0082145c3638ffd28024524036815d01aa031c17f81f50a0609040bf83b32199005600a80090376003c0e281b903361414281817f1a5a30048484015802a00240dc819b004607646f7818f05de140c0bf4023802a00240dc819b001e07140168def02fe0d1c69686031db5005600180090336003c0e280110a0634b44e18baf1bde0dba004c0150012003c0f38315040e449a00ac009062a003c00181e7040e038a004c023005e002400a92da801300c40178023001e1eb44e28c9100123d144dd8bff137a3124607877700a600ac58885ab004a1462015c03900562c22018c02f0046003c3d689c5192200247a289c318ae26ec70e80312306014c00a8abd15aa2d4c57f82db1a321c6438d804103690056029800f0f5a27146488f4513762ffc00a8039168d00c670e800f00061b1c60d8ffd2802452403680d505fe07d40188abd15aa2bfc8fb820b1dee1aac3ab8e57028a0d7a018c6c728023ff4036815d0eee1a3c5ff8031007304bc64c403181ce140c58c402f804600bc96d831f001100be00480230a0a0c7c0f780030032003c2898203044e214c0f9827513521b2c0d5802f028e0224336867101ae0a241f9402f8012008c3d689bb17fe141418f80030a26089c10181f304ea26a436591830032003c4e28c911e8a26f462480a92612093c0178b1516660bd412480291f7500be018800f06b6451c01c8ab48047003c3d689c5192200247a289bd121631246078003066a1bc4016803f157a0134029805f162216ac85190a10a320dcc03880c107ba2954614802f1d7e31fc674827f004501360238008807f002401686f10d1e011c026801500b200fa00ac00f0f5a27146488f4513762ffc00a4059a3061b1c3a585c90d060fd4353404d80be0022023c003007b144c019c227251500ae2d590a3054a1462004c009005600cc02391eb25b61eb44de8c0f186a26ec5ff8c4905720924a5f8059007a190438d8b46808f00ac00780330f5a26f46078c35001226ec448890b00060cd4378804d168a2af45908b531bfe1c6438d8a5518fe33a402385ab21422fbc28c82b304c5011e0018045808a011c1cd839d00ca0032026c02b00661eb44de8c0f186a00244dd8bff1892016402689f10b56428c1648519052a12643204059801e2ffc5598b17167e37fc12494bf05ea0bcc1d8404d8f5a26f46078c3513762ffc4e18baf1c4e3124127830f009a1c6438d872d02420802026c7ad13762ffc18789bd1892093c0018c0f186a271c4288b1b02060114142914900da052c81982908067002401992db001200ac01991eb1d4a1eb44dd8bff2622447c2824033805600243d689bb1122270c5d78e27001e00cc1518a2b168a2af45888b2116a618fc2828bef21ca1c6c02987191542295452c886110d22ed41099307014a20ec06d886a806700ac00186f100121eb44dd89bd1216003c0198b0b160e))) (q (q (ReplayFast.packedGroup 5 0x409c14383bb14b2029451784ad03d5007e0078007001216ac391872f0e621c1423191d703d6066413b401b8002000c003811108d6061c002814d045e071c5e181b1064e0054a2480ce800b000400180070012003c2358187000a18fc0a680b10e5a10a4088871b18ca091c00582db002206c400d80450b56180c88f8ce7181a277c4f183751216389c0f584ad0149006e00180070012003c16d80b1019e0b541b6838f1afe16fc00d89e313ce22947138851014a0eec1df80770a9d004600080070006044400c80170b560b52002c00f00060534214846b000a31940054005801e000c0a680b10e5a08bc0c380050002003c0018009000e053438d8187045e1cb40888719002e06c419383b901e627844308e451b3e24646e890c4801f000400181dc8003003c05c8003000e003c3639401003e061c0588021036200042d586031ada033c5de8d8f03ae447c1c4872300b23074136934307f22f52000c0030002004400740218992003a00fc233001d00460088060801f000c16e8003029a02c400f800f0042061c0118025036200040018007001218fc3bb8c1b048e009c0df86bd180a100c7ac823112a225541c9839101663042013c0070012306c37886030b561ddc36e84f92696500405e806d0e460574673911f06e6277c614890b091e07aa012c0030002005c007402380060414010c0030002000c007801f016205346f781bf0a0606c4301840300421c8c0694021800606c426f83890b29003e00180070012007c058814d019e00840c385ab05aa0e3c0068c591ada1c8c3a08743183605044e989d90c12180c52e82471c8a20e442881b1001e02440c281bf062e010402a8d890d7a010a010c003019e007c058814d1bde06fc1c785031eb206c200fc003000200440048007000600640d880b1029a1ddc067836d071e14140c3800d0de2306c123801f0e4635fc32f89e113be16f42df8d9f11de30a454d823f0f4a02ba00fc50507aa003200dc007001216f42df8a58801f0c8c01a400d80060002004c0030439001e0e78003800e1ac4006800303761b04610815a8007000c010800f001a071418d80090f5e26ec5ff88910049003600386b1001e00bc00681e70f5e26f4607807f01f6006c0178009008e001c0c486b10345003600d800d005e018c003401b800e1ac400494010eee0034007802f0d1e000c02c831f03ce00743d789bd181e006c0558023003e364c03583dd0316146404d401f801e00bc0f387af138a32447a289bb17fe26f46248c0f001a16c4015401b801200340018059000e1ac4a00934b057e12748a4806d073a0392006c0030012001c0178e1d0312) (ReplayFast.packedGroup 4 0xc003800f0162033c1178015037e0db400b8187023a00642f98644802f003c0018007045e00540df84e5016214142d285f3178100560038003000a08bc0588e1d00fa061c2f9836d1d7204744e68f7317fe1c8c67540139d020012008d183000b00140088017003a00540094017800e00040078003019e004407d8017030e3ae44e988f9107239142d5814d000a06fc35a801b0362121c201851b0a3214ec05f83dd01b24da48a7824702fa0c8c16d86891a86061200dc0010022001403a40178002001428481b300a100460008003000e0444001800f002202c400281bf029a005489581b11e36011200ac00104062ef412b938c8023003c0038009000602c40a68005037e1ad400a871b030e1cb406782d506da0e3c6bf85bd0b7e27844ef801114aa23e46cf88ef036232f4201860b0c1a38d434d8869055a05d200ac0030162000c0078005037e053428181b11e361412005cee9001d00160008007000611ac00281110016033c00b801480170004003800f0006002400d863f0222319412382db029a002c00287190e361c3c07d846b030e16ac2148eb913a627544e689d91b3e389c4738851003e1e1c01081b1260e008c7db8a988047001c2d591d7046e12dca6c846c8043000c0038009001e1e1c1b680fb085209542ae8315030a)) (q (ReplayFast.packedGroup 3 0x9ac68493d90309006e0018007030e02c400a81b1002e180c46088bf0f7a068200cc003000e005c0c385ab002a06c4058860321460e146734013800a002c88286cb1d7e32b41f883e9073a45244e44001800a00040058e1d0026142412b928a802f001401e800a802b001400580332255002e00280b90002001c00180050162033c0088247002a005c0f7838f06da006400d81871d7227344ec8bff10a2433400581b1009e061200dc0070006000400a80cf002e07bc058838f06da006400882471e46061400588ff17fe43341264019800a141404640178006001c00280b11c3a01f407c81870b5606c43018d6c802b) (q (ReplayFast.packedGroup 1 0x16ac0058015090e06c40588603066a004c0df823b00320dcc1ba80110912019c52c88450316156c44c814313bd0046001800f037e00040058011048e) (ReplayFast.packedGroup 0 0x3400281190006003c00380050012000400d8017030e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h54 h58 h59 h64 h90 h91 h113 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have u105 := (R (R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123) u125 125)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3237 u59 59),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z878 114),Z3912,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1752,Z2393⟩,⟨⟨(R u71 Z303 71),Z3424,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1054 u69 69),Z3995,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1895,(R u114 Z2583 114)⟩,⟨⟨Z538,Z3615,Z538,Z538⟩,⟨(R (R u90 Z1321 90) u122 122),Z4113,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,Z2062,Z2726⟩,⟨⟨(R u70 Z674 70),Z3764,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1517,Z2280,(R u54 Z2872 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3301,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z933 91),Z3932,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1794,Z2416⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3467,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z4013,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1940 70),Z2627⟩,⟨⟨Z572,Z3645,Z572,Z572⟩,⟨(R u91 (R u90 Z1403 90) 91),Z4131,(R u91 (R u90 Z1403 90) 91),(R u91 (R u90 Z1403 90) 91)⟩,(R (R Z2143 u44 44) u58 58),(R u54 (R Z2779 u50 50) 54)⟩,⟨⟨Z709,Z3826,Z709,Z709⟩,Z1575,Z2330,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z161,Z3324,Z161,Z161⟩,⟨Z977,Z3955,Z977,Z977⟩,Z1826,Z2437⟩,⟨⟨Z425,Z3509,Z425,Z425⟩,⟨(R u71 Z1148 71),Z4036,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1988 71),Z2665⟩,⟨⟨(R Z605 u5 5),Z3696,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨Z1438,Z4155,Z1438,Z1438⟩,(R u105 Z2198 105),Z2823⟩,⟨⟨(R u32 Z749 32),Z3861,(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R u32 Z1612 32) u64 64),Z2351,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3375,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,Z3973,Z1013,Z1013⟩,Z1851,Z2472⟩,⟨⟨(R Z495 u27 27),Z3557,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1196,Z4084,Z1196,Z1196⟩,Z2023,(R u114 Z2687 114)⟩,⟨⟨(R u6 Z638 6),Z3739,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1478 u125 125),Z2260,Z2845⟩,⟨⟨(R u1 Z800 1),Z3883,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1698,Z2376,(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3257,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 (R u90 Z889 90) 114),Z3918,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,Z1768,Z2398⟩,⟨⟨(R u71 Z311 71),Z3432,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3999,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1905,(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R Z550 u44 44),Z3619,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u91 Z1365 91),Z4118,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u121 (R u105 Z2100 105) 121),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z682,Z3789,Z682,Z682⟩,Z1534,(R Z2301 u41 41),Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3312 u96 96),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z942 91),Z3936,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1799,Z2421⟩,⟨⟨(R u1 Z376 1),Z3472,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1118 7),Z4020,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1952 u118 118),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z577,Z3653,Z577,Z577⟩,⟨(R u91 Z1410 91),Z4136,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u105 Z2150 105),Z2809⟩,⟨⟨(R u71 Z721 71),Z3830,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1584 u96 96),Z2334,Z3052⟩⟩,⟨⟨⟨Z188,Z3331,Z188,Z188⟩,⟨Z982,Z3959,Z982,Z982⟩,Z1832,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u90 Z450 90),Z3515,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u71 Z1155 71),Z4040,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1997 71),(R u114 Z2675 114)⟩,⟨⟨Z612,Z3712,Z612,Z612⟩,⟨Z1445,Z4159,Z1445,Z1445⟩,(R u105 Z2211 105),Z2832⟩,⟨⟨(R u32 Z758 32),Z3866,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u1 Z1647 1),Z2358,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3382,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z3977,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1869,Z2480⟩,⟨⟨(R u91 Z506 91),Z3582,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R Z1214 u96 96),Z4088,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z2034,Z2691⟩,⟨⟨(R u6 Z647 6),Z3750,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1483 32),Z2264,Z2850⟩,⟨⟨(R u1 Z811 1),Z3895,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u114 Z1722 114),Z2380,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3262 u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z3922,Z905,Z905⟩,Z1775,Z2406⟩,⟨⟨Z315,Z3437,Z315,Z315⟩,⟨(R u6 Z1074 6),Z4005,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1918 6),Z2606⟩,⟨⟨Z554,Z3627,Z554,Z554⟩,⟨(R (R u91 Z1373 91) u123 123),Z4122,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u121 (R u105 Z2107 105) 121),(R u54 Z2756 54)⟩,⟨⟨(R u7 Z694 7),Z3805,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1543 32),(R u105 Z2307 105),Z2903⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3316 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z3941,Z958,Z958⟩,Z1811,Z2427⟩,⟨⟨(R Z391 u41 41),Z3491,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u7 Z1127 7),Z4024,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1967 7),Z2647⟩,⟨⟨Z584,Z3660,Z584,Z584⟩,⟨(R u90 Z1417 90),Z4141,(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R Z2169 u122 122),Z2813⟩,⟨⟨(R u71 Z729 71),Z3835,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1593 32),Z2339,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3339,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z992,Z3963,Z992,Z992⟩,Z1837,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u90 Z459 90),Z3524,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u32 Z1168 32),Z4045,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z2003 71),Z2679⟩,⟨⟨Z622,Z3718,Z622,Z622⟩,⟨Z1452,Z4163,Z1452,Z1452⟩,Z2252,Z2836⟩,⟨⟨Z772,Z3875,Z772,Z772⟩,(R u65 Z1670 65),Z2365,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3388,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1037,Z3981,Z1037,Z1037⟩,Z1879,Z2484⟩,⟨⟨(R u91 Z519 91),Z3593,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u90 Z1306 90),Z4104,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z2043,Z2700⟩,⟨⟨(R u6 Z653 6),Z3756,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1491,Z2268,Z2856⟩,⟨⟨(R u65 Z830 65),Z3900,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u114 Z1731 114),Z2384,Z3225⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3293,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z926 91),Z3928,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1783,Z2412⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3446,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z4009,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u54 (R u6 Z1924 6) 54),(R Z2618 u59 59)⟩,⟨⟨Z559,Z3635,Z559,Z559⟩,⟨(R u32 Z1393 32),Z4127,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u54 Z2767 54)⟩,⟨⟨(R u7 Z701 7),Z3817,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1560 u27 27),(R u105 Z2315 105),(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3320,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z3945,Z973,Z973⟩,Z1822,Z2432⟩,⟨⟨(R u65 Z405 65),Z3501,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),Z4029,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1974 7),Z2655⟩,⟨⟨Z596,Z3666,Z596,Z596⟩,⟨Z1430,Z4145,Z1430,Z1430⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2818⟩,⟨⟨Z739,Z3854,Z739,Z739⟩,(R u32 Z1608 32),Z2343,Z3097⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3353,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1002,Z3969,Z1002,Z1002⟩,Z1847,Z2464⟩,⟨⟨Z474,Z3545,Z474,Z474⟩,⟨(R u32 Z1178 32),Z4079,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z2016,Z2683⟩,⟨⟨(R Z631 u69 69),Z3724,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1462,Z4167,Z1462,Z1462⟩,Z2256,Z2840⟩,⟨⟨(R Z790 u96 96),Z3879,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u105 (R u65 Z1681 65) 105),Z2369,Z3158⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3413,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1045,Z3991,Z1045,Z1045⟩,Z1884,(R u57 Z2499 57)⟩,⟨⟨Z529,Z3610,Z529,Z529⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),Z4109,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩,Z2054,(R u54 Z2706 54)⟩,⟨⟨(R u70 Z667 70),Z3760,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u90 Z1512 90),Z2272,(R u54 Z2860 54)⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3904,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1746,Z2388,(R (R Z3233 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3245,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 (R u90 Z880 90) 114),Z3915,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,Z1754,Z2394⟩,⟨⟨(R u71 Z308 71),Z3425,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1056 u69 69),Z3996,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1900 u69 69),(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z539,Z3616,Z539,Z539⟩,⟨(R u91 Z1353 91),Z4114,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u121 (R u105 Z2093 105) 121),Z2742⟩,⟨⟨(R u70 Z676 70),Z3784,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u90 Z1525 90),(R Z2297 u41 41),(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3302,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z935 91),Z3933,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1795,Z2418⟩,⟨⟨Z368,Z3469,Z368,Z368⟩,⟨(R Z1105 u118 118),Z4014,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u70 Z1944 70),Z2630⟩,⟨⟨Z574,Z3647,Z574,Z574⟩,⟨(R u91 (R u90 Z1404 90) 91),Z4132,(R u91 (R u90 Z1404 90) 91),(R u91 (R u90 Z1404 90) 91)⟩,(R u105 Z2144 105),Z2806⟩,⟨⟨(R u71 Z714 71),Z3827,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1576,Z2331,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z162,Z3325,Z162,Z162⟩,⟨Z978,Z3956,Z978,Z978⟩,Z1827,Z2439⟩,⟨⟨Z434,Z3510,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4037,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1991 71),Z2666⟩,⟨⟨Z607,Z3707,Z607,Z607⟩,⟨Z1439,Z4156,Z1439,Z1439⟩,(R u105 Z2200 105),Z2824⟩,⟨⟨(R u32 Z751 32),Z3862,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R u32 Z1613 32) u64 64),Z2353,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3376,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1019,Z3974,Z1019,Z1019⟩,Z1852,Z2473⟩,⟨⟨(R Z498 u27 27),Z3559,(R Z498 u27 27),(R Z498 u27 27)⟩,⟨Z1202,Z4085,Z1202,Z1202⟩,Z2025,(R u114 Z2688 114)⟩,⟨⟨(R u6 Z641 6),Z3742,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1479 u89 89) u125 125),Z2261,Z2846⟩,⟨⟨(R u1 Z804 1),Z3884,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1704,Z2377,Z3200⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3258 u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3919,Z898,Z898⟩,Z1769,Z2399⟩,⟨⟨(R u71 Z312 71),Z3433,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),Z4000,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1909 6),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R Z551 u44 44),Z3620,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R u91 (R Z1370 u89 89) 91) u123 123),Z4119,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u91 (R Z1370 u89 89) 91) u123 123)⟩,(R u121 (R u105 Z2102 105) 121),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z686,Z3791,Z686,Z686⟩,(R u32 Z1536 32),(R Z2302 u41 41),Z2891⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3313 u96 96),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,Z3937,Z947,Z947⟩,Z1800,Z2422⟩,⟨⟨(R u1 Z379 1),Z3475,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4021,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1958,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z578,Z3654,Z578,Z578⟩,⟨(R u91 Z1411 91),Z4137,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u105 Z2152 105),Z2810⟩,⟨⟨(R u71 Z723 71),Z3831,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1588 32),Z2335,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z189,Z3333,Z189,Z189⟩,⟨Z986,Z3960,Z986,Z986⟩,Z1834,(R Z2457 u44 44)⟩,⟨⟨(R u90 Z453 90),Z3517,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u71 Z1156 71),Z4042,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1999 71),(R u114 Z2676 114)⟩,⟨⟨Z616,Z3713,Z616,Z616⟩,⟨Z1448,Z4160,Z1448,Z1448⟩,Z2214,Z2833⟩,⟨⟨Z761,Z3868,Z761,Z761⟩,(R u1 Z1650 1),Z2359,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3384,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z3978,Z1032,Z1032⟩,(R Z1874 u5 5),Z2481⟩,⟨⟨(R u91 Z510 91),Z3587,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u57 Z1234 57),Z4089,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2035,Z2692⟩,⟨⟨(R u6 Z648 6),Z3752,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1484 32),Z2265,Z2853⟩,⟨⟨Z814,Z3896,Z814,Z814⟩,(R u114 Z1725 114),Z2381,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3263 u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z3923,Z911,Z911⟩,Z1777,Z2409⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3439,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4006,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u6 Z1920 6),Z2613⟩,⟨⟨Z555,Z3629,Z555,Z555⟩,⟨(R (R u91 (R Z1374 u89 89) 91) u123 123),Z4123,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u91 (R Z1374 u89 89) 91) u123 123)⟩,(R u121 (R u105 Z2109 105) 121),(R u54 Z2757 54)⟩,⟨⟨(R u7 Z695 7),Z3810,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1544 32),(R u105 Z2309 105),Z2905⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3317,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z963,Z3942,Z963,Z963⟩,Z1812,Z2429⟩,⟨⟨(R u65 Z396 65),Z3495,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),Z4026,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1968 7),Z2652⟩,⟨⟨Z587,Z3661,Z587,Z587⟩,⟨Z1421,Z4142,Z1421,Z1421⟩,Z2170,Z2814⟩,⟨⟨(R u71 Z730 71),Z3837,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1595 32),Z2340,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3341,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z3964,Z998,Z998⟩,Z1839,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u90 Z463 90),Z3539,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨Z1170,Z4046,Z1170,Z1170⟩,(R u71 Z2004 71),Z2680⟩,⟨⟨Z625,Z3719,Z625,Z625⟩,⟨Z1453,Z4164,Z1453,Z1453⟩,Z2253,Z2837⟩,⟨⟨Z778,Z3876,Z778,Z778⟩,(R u65 Z1673 65),Z2366,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3390,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1039,Z3982,Z1039,Z1039⟩,Z1880,Z2485⟩,⟨⟨Z522,Z3598,Z522,Z522⟩,⟨(R u90 Z1307 90),Z4105,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z2045,(R u54 Z2701 54)⟩,⟨⟨Z656,Z3757,Z656,Z656⟩,(R u32 Z1496 32),Z2269,Z2857⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3901,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u114 Z1733 114),Z2385,Z3227⟩⟩⟩,⟨⟨⟨⟨Z35,Z3295,Z35,Z35⟩,⟨Z928,Z3929,Z928,Z928⟩,Z1784,Z2413⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3456,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),Z4010,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u54 (R u6 Z1925 6) 54),(R Z2619 u59 59)⟩,⟨⟨Z562,Z3641,Z562,Z562⟩,⟨(R u32 Z1394 32),Z4128,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u54 Z2768 54)⟩,⟨⟨(R u7 Z703 7),Z3823,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1571 91),(R u105 Z2320 105),(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3321,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,Z3946,Z974,Z974⟩,(R Z1823 u44 44),Z2433⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3503,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u71 Z1142 71),Z4030,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1976 7),Z2656⟩,⟨⟨Z599,Z3670,Z599,Z599⟩,⟨Z1431,Z4146,Z1431,Z1431⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2819⟩,⟨⟨(R u32 Z742 32),Z3858,(R u32 Z742 32),(R u32 Z742 32)⟩,(R (R u32 Z1609 32) u64 64),Z2345,Z3098⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3359,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1003,Z3970,Z1003,Z1003⟩,Z1848,Z2467⟩,⟨⟨Z478,Z3546,Z478,Z478⟩,⟨(R u32 Z1181 32),Z4080,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z2017,(R u114 Z2684 114)⟩,⟨⟨(R Z632 u69 69),Z3733,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1468,Z2257,Z2841⟩,⟨⟨(R Z791 u96 96),Z3880,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u105 (R u65 Z1684 65) 105),Z2371,(R u54 Z3166 54)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3415,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,Z3992,Z1048,Z1048⟩,Z1886,(R u57 Z2502 57)⟩,⟨⟨Z530,Z3611,Z530,Z530⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),Z4110,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩,Z2059,(R u54 Z2707 54)⟩,⟨⟨(R u70 Z668 70),Z3761,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u90 Z1513 90),Z2273,(R u54 Z2862 54)⟩,⟨⟨(R u90 Z873 90),Z3905,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1748,Z2389,(R (R Z3234 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3246,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 Z882 90),Z3916,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1760,Z2395⟩,⟨⟨(R u71 Z309 71),Z3427,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z3997,Z1057,Z1057⟩,(R Z1901 u69 69),(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨Z548,Z3617,Z548,Z548⟩,⟨(R u91 Z1354 91),Z4115,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u121 (R u105 Z2096 105) 121),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u70 Z677 70),Z3786,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u90 Z1526 90),(R Z2298 u41 41),Z2878⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3304,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,Z3934,Z937,Z937⟩,Z1796,Z2419⟩,⟨⟨(R u1 Z370 1),Z3470,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4015,Z1110,Z1110⟩,(R u70 Z1946 70),Z2639⟩,⟨⟨Z575,Z3651,Z575,Z575⟩,⟨(R u91 (R u90 Z1405 90) 91),Z4134,(R u91 (R u90 Z1405 90) 91),(R u91 (R u90 Z1405 90) 91)⟩,(R u105 Z2145 105),Z2807⟩,⟨⟨(R u71 Z717 71),Z3828,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1578 91),Z2332,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z164,Z3327,Z164,Z164⟩,⟨Z979,Z3957,Z979,Z979⟩,Z1828,Z2444⟩,⟨⟨(R Z442 u26 26),Z3512,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u71 Z1152 71),Z4038,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1993 71),Z2667⟩,⟨⟨Z609,Z3708,Z609,Z609⟩,⟨Z1440,Z4157,Z1440,Z1440⟩,Z2203,Z2829⟩,⟨⟨Z752,Z3863,Z752,Z752⟩,Z1640,Z2356,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3378,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1022,Z3975,Z1022,Z1022⟩,Z1860,Z2475⟩,⟨⟨(R Z500 u27 27),Z3560,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R Z1210 u96 96),Z4086,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z2028,(R u114 Z2689 114)⟩,⟨⟨(R u6 Z642 6),Z3746,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1480 u89 89) u125 125),Z2262,Z2847⟩,⟨⟨(R u1 Z806 1),Z3885,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1716 u50 50),Z2378,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3259 u123 123) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z3920,Z899,Z899⟩,Z1772,Z2401⟩,⟨⟨(R u71 Z313 71),Z3434,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1071 6),Z4003,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1912 6),(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R Z552 u44 44),Z3621,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R u91 (R Z1371 u89 89) 91) u123 123),Z4120,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u91 (R Z1371 u89 89) 91) u123 123)⟩,(R u121 (R u105 Z2104 105) 121),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z688 7),Z3792,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1537 32),(R u105 Z2303 105),Z2893⟩⟩,⟨⟨⟨Z88,(R Z3314 u96 96),Z88,Z88⟩,⟨Z951,Z3938,Z951,Z951⟩,Z1802,Z2424⟩,⟨⟨(R u1 Z382 1),Z3486,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1122 7),Z4022,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1962 7),(R Z2645 u123 123)⟩,⟨⟨Z579,Z3656,Z579,Z579⟩,⟨(R u90 Z1415 90),Z4138,(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2158,Z2811⟩,⟨⟨(R u71 Z726 71),Z3832,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1589 32),Z2336,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z190,Z3335,Z190,Z190⟩,⟨Z987,Z3961,Z987,Z987⟩,Z1835,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z454,Z3519,Z454,Z454⟩,⟨Z1158,Z4043,Z1158,Z1158⟩,(R u71 Z2000 71),(R u114 Z2677 114)⟩,⟨⟨Z618,Z3715,Z618,Z618⟩,⟨Z1450,Z4161,Z1450,Z1450⟩,(R Z2221 u123 123),Z2834⟩,⟨⟨Z766,Z3873,Z766,Z766⟩,(R u1 Z1653 1),Z2361,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3385,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1034,Z3979,Z1034,Z1034⟩,(R Z1875 u5 5),Z2482⟩,⟨⟨(R u91 Z512 91),Z3589,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u57 Z1235 57),Z4102,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2039,Z2693⟩,⟨⟨(R u6 Z650 6),Z3753,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1485 32),Z2266,Z2854⟩,⟨⟨(R u65 Z821 65),Z3897,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u114 Z1727 114),Z2382,(R (R Z3210 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3291,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z919 u27 27),Z3924,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1778,Z2410⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3441,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4007,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u54 (R u6 Z1921 6) 54),(R Z2615 u59 59)⟩,⟨⟨Z556,Z3632,Z556,Z556⟩,⟨Z1375,Z4124,Z1375,Z1375⟩,(R u105 Z2112 105),(R u54 Z2761 54)⟩,⟨⟨(R u7 Z697 7),Z3811,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1549,Z2311,(R Z2906 u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3318,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z970,Z3943,Z970,Z970⟩,(R Z1820 u44 44),Z2430⟩,⟨⟨(R u65 Z399 65),Z3498,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),Z4027,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1971 7),Z2653⟩,⟨⟨Z590,Z3663,Z590,Z590⟩,⟨Z1428,Z4143,Z1428,Z1428⟩,Z2188,Z2815⟩,⟨⟨(R u71 Z732 71),Z3839,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1599 32),Z2341,Z3095⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3351,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z999,Z3967,Z999,Z999⟩,Z1841,Z2462⟩,⟨⟨(R u90 Z466 90),Z3540,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u32 Z1172 32),Z4047,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z2005,Z2681⟩,⟨⟨(R Z627 u69 69),Z3721,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1456,Z4165,Z1456,Z1456⟩,Z2254,Z2838⟩,⟨⟨(R Z786 u96 96),Z3877,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u105 (R u65 Z1675 65) 105),Z2367,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3405,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z3987,Z1041,Z1041⟩,Z1881,Z2486⟩,⟨⟨Z527,Z3602,Z527,Z527⟩,⟨(R u90 Z1309 90),Z4107,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z2048,(R u54 Z2703 54)⟩,⟨⟨(R u70 Z661 70),Z3758,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1497 32),Z2270,Z2858⟩,⟨⟨Z845,Z3902,Z845,Z845⟩,(R u114 Z1736 114),Z2386,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3296,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z929 91),Z3930,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1786,Z2414⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3458,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4011,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1935 70),(R Z2620 u59 59)⟩,⟨⟨Z563,Z3642,Z563,Z563⟩,⟨Z1395,Z4129,Z1395,Z1395⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),(R u54 (R Z2776 u50 50) 54)⟩,⟨⟨(R u7 Z704 7),Z3824,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u91 Z1572 91),(R Z2326 u125 125),Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3322,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z975,Z3951,Z975,Z975⟩,(R Z1824 u44 44),Z2434⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3505,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u71 Z1144 71),Z4031,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1977 7),Z2657⟩,⟨⟨(R Z601 u5 5),Z3689,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1433,Z4153,Z1433,Z1433⟩,(R (R Z2195 u44 44) u59 59),Z2820⟩,⟨⟨(R u32 Z745 32),Z3859,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R u32 Z1610 32) u64 64),Z2346,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3372,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z3971,Z1004,Z1004⟩,Z1849,Z2469⟩,⟨⟨Z481,Z3553,Z481,Z481⟩,⟨Z1186,Z4081,Z1186,Z1186⟩,Z2019,(R u114 Z2685 114)⟩,⟨⟨Z633,Z3735,Z633,Z633⟩,(R (R Z1476 u89 89) u125 125),Z2258,Z2843⟩,⟨⟨Z792,Z3881,Z792,Z792⟩,Z1693,Z2372,(R u54 Z3167 54)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3417,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z3993,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1890,(R u57 Z2503 57)⟩,⟨⟨Z532,Z3613,Z532,Z532⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),Z4111,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩,Z2060,(R u54 Z2710 54)⟩,⟨⟨(R u70 Z670 70),Z3762,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u90 Z1514 90),Z2276,(R u54 Z2863 54)⟩,⟨⟨(R u114 Z875 114),Z3906,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1749,Z2390,(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3247,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 (R u90 Z886 90) 114),Z3917,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,Z1763,Z2396⟩,⟨⟨(R u71 Z310 71),Z3430,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1060 6),Z3998,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1903 u69 69),(R (R u114 (R Z2590 u113 113) 114) u118 118)⟩,⟨⟨(R Z549 u44 44),Z3618,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u91 Z1356 91),Z4117,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u121 (R u105 Z2098 105) 121),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3787,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1531 u96 96),(R Z2299 u41 41),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3307,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z939 91),Z3935,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1798,Z2420⟩,⟨⟨(R u1 Z373 1),Z3471,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),Z4018,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1949 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z576,Z3652,Z576,Z576⟩,⟨(R u91 Z1409 91),Z4135,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u105 Z2148 105),Z2808⟩,⟨⟨(R u71 Z720 71),Z3829,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1579 91),Z2333,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z187,Z3328,Z187,Z187⟩,⟨Z981,Z3958,Z981,Z981⟩,Z1831,Z2450⟩,⟨⟨(R Z446 u26 26),Z3514,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨(R u71 Z1153 71),Z4039,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1994 71),(R u114 Z2674 114)⟩,⟨⟨Z610,Z3710,Z610,Z610⟩,⟨Z1442,Z4158,Z1442,Z1442⟩,(R u105 Z2209 105),Z2831⟩,⟨⟨(R u32 Z755 32),Z3864,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u1 Z1644 1),Z2357,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3380,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),Z3976,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1866,Z2477⟩,⟨⟨(R u91 Z503 91),Z3561,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1213 u96 96),Z4087,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z2033,Z2690⟩,⟨⟨(R u6 Z644 6),Z3749,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,Z2263,Z2849⟩,⟨⟨(R u1 Z808 1),Z3886,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1718 u50 50),Z2379,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3260 u123 123) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z3921,Z902,Z902⟩,Z1774,Z2404⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3436,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4004,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u54 (R u6 Z1915 6) 54),Z2594⟩,⟨⟨(R Z553 u44 44),Z3623,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R u91 (R Z1372 u89 89) 91) u123 123),Z4121,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u91 (R Z1372 u89 89) 91) u123 123)⟩,(R u121 (R u105 Z2106 105) 121),(R u54 Z2755 54)⟩,⟨⟨(R u7 Z691 7),Z3803,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1538 32),Z2304,Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3315 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z957,Z3940,Z957,Z957⟩,Z1806,Z2425⟩,⟨⟨(R u1 Z385 1),Z3488,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1124 7),Z4023,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1965 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z580,Z3658,Z580,Z580⟩,⟨(R u90 Z1416 90),Z4139,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2161,Z2812⟩,⟨⟨(R u71 Z727 71),Z3833,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1590 32),Z2337,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3337,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z988,Z3962,Z988,Z988⟩,Z1836,(R Z2459 u64 64)⟩,⟨⟨(R u90 Z457 90),Z3522,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨Z1163,Z4044,Z1163,Z1163⟩,(R u71 Z2002 71),Z2678⟩,⟨⟨Z619,Z3716,Z619,Z619⟩,⟨Z1451,Z4162,Z1451,Z1451⟩,Z2250,Z2835⟩,⟨⟨Z769,Z3874,Z769,Z769⟩,(R Z1661 u41 41),Z2363,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3386,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1035,Z3980,Z1035,Z1035⟩,(R Z1876 u5 5),Z2483⟩,⟨⟨(R u91 Z516 91),Z3591,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R (R Z1237 u26 26) u27 27),Z4103,(R (R Z1237 u26 26) u27 27),(R (R Z1237 u26 26) u27 27)⟩,Z2042,Z2698⟩,⟨⟨(R u6 Z651 6),Z3754,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1490,Z2267,Z2855⟩,⟨⟨(R u65 Z824 65),Z3899,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1730,Z2383,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3292,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z924 u27 27),Z3927,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1780,Z2411⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3443,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z4008,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1923 6),(R Z2616 u59 59)⟩,⟨⟨Z557,Z3633,Z557,Z557⟩,⟨(R u32 Z1392 32),Z4126,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2117,(R u54 Z2762 54)⟩,⟨⟨(R u7 Z700 7),Z3816,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1550,(R u105 Z2313 105),(R Z2907 u118 118)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3319,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z972,Z3944,Z972,Z972⟩,(R Z1821 u44 44),Z2431⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3500,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1132,Z4028,Z1132,Z1132⟩,(R u7 Z1973 7),Z2654⟩,⟨⟨Z592,Z3665,Z592,Z592⟩,⟨Z1429,Z4144,Z1429,Z1429⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2817⟩,⟨⟨Z735,Z3840,Z735,Z735⟩,(R u32 Z1601 32),Z2342,Z3096⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3352,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1001,Z3968,Z1001,Z1001⟩,Z1846,Z2463⟩,⟨⟨Z469,Z3543,Z469,Z469⟩,⟨(R u32 Z1174 32),Z4078,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z2011,Z2682⟩,⟨⟨(R Z628 u69 69),Z3722,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1457,Z4166,Z1457,Z1457⟩,Z2255,Z2839⟩,⟨⟨(R Z789 u96 96),Z3878,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u65 Z1679 65),Z2368,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3412,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,Z3988,Z1043,Z1043⟩,Z1883,Z2487⟩,⟨⟨Z528,Z3606,Z528,Z528⟩,⟨(R u90 Z1312 90),Z4108,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z2051,(R u54 Z2704 54)⟩,⟨⟨(R u70 Z664 70),Z3759,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1506 u26 26),Z2271,Z2859⟩,⟨⟨Z846,Z3903,Z846,Z846⟩,Z1741,Z2387,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3298,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z931,Z3931,Z931,Z931⟩,Z1789,Z2415⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3463,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z4012,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1938 70),Z2626⟩,⟨⟨Z567,Z3644,Z567,Z567⟩,⟨(R (R Z1399 u26 26) u27 27),Z4130,(R (R Z1399 u26 26) u27 27),(R (R Z1399 u26 26) u27 27)⟩,(R (R Z2142 u41 41) u58 58),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨(R u7 Z706 7),Z3825,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1573 91),Z2329,(R Z2911 u118 118)⟩⟩,⟨⟨⟨Z141,Z3323,Z141,Z141⟩,⟨Z976,Z3952,Z976,Z976⟩,(R Z1825 u44 44),Z2435⟩,⟨⟨Z421,Z3508,Z421,Z421⟩,⟨(R u71 Z1146 71),Z4034,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1978 7),Z2664⟩,⟨⟨(R Z602 u5 5),Z3690,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1434,Z4154,Z1434,Z1434⟩,(R (R Z2196 u41 41) u59 59),Z2821⟩,⟨⟨Z746,Z3860,Z746,Z746⟩,(R (R u32 Z1611 32) u64 64),Z2348,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3373,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1011,Z3972,Z1011,Z1011⟩,Z1850,Z2471⟩,⟨⟨Z487,Z3555,Z487,Z487⟩,⟨Z1193,Z4082,Z1193,Z1193⟩,Z2022,(R u114 Z2686 114)⟩,⟨⟨(R u6 Z635 6),Z3737,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1477 u89 89) u125 125),Z2259,Z2844⟩,⟨⟨(R u1 Z795 1),Z3882,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1695,Z2374,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3422,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z3994,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1892,(R u57 Z2506 57)⟩,⟨⟨Z533,Z3614,Z533,Z533⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),Z4112,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,Z2061,Z2712⟩,⟨⟨(R u70 Z673 70),Z3763,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1516,Z2278,Z2869⟩,⟨⟨(R u90 Z876 90),Z3911,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1751,Z2392,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
