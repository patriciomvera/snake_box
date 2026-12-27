import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249067257) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 15704342535) (lf 55528894308389) (lf 55528894308389)) (lf 16980091061) (lf 123709890977949)) (node (node (lf 647199) (lf 3457315) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 119858847760436) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235326147) (lf 6913040483)) (node (node (lf 10256632915856606773254) (lf 3227987) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1466419) (lf 5436448843) (lf 16712016103)) (node (node (lf 14832345243) (lf 3383707) (lf 14832345243) (lf 14832345243)) (lf 12416639157) (lf 5704933397) (lf 17248936113))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 12482723857) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819325111) (lf 9298167940976811278492)) (node (node (lf 401425) (lf 3260715) (lf 401425) (lf 401425)) (node (lf 3020251173) (lf 138550679928886) (lf 3020251173) (lf 3020251173)) (lf 15369609413) (lf 15504007331)) (node (node (lf 3825410071) (lf 3490145) (lf 3825410071) (lf 3825410071)) (lf 12550824099) (lf 6376005711) (lf 61030076801099)) (node (node (lf 6375858207) (lf 11274616837) (lf 6375858207) (lf 6375858207)) (lf 16711622809) (lf 14966907031) (lf 1666398938913718322))) (node (node (node (lf 581639) (lf 3178765) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 16912449553) (lf 127005338443943) (lf 127005338443943)) (lf 9371806279240076607646) (lf 15101321423)) (node (node (lf 10403094675) (lf 3522871) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 136353669906516) (lf 1433647) (lf 1433647)) (lf 14027382981) (lf 127558718357668)) (node (node (lf 1269787) (lf 3391851) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 16040845519) (lf 8389435469)) (node (node (lf 10625473221738958618640) (lf 15435874309) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399648923) (lf 104576584825608357357961242) (lf 8523833451))) (node (node (node (lf 1286289) (lf 3277077) (lf 1286289) (lf 1286289)) (node (lf 89464347826474012186542088) (lf 139648178307096) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 855787295642878112) (lf 6510321697)) (node (node (lf 99516071190675) (lf 3350935) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 1044962122311188646)) (node (node (lf 120409073868947) (lf 3408249) (lf 120409073868947) (lf 120409073868947)) (lf 828762948696850582) (lf 5704933443) (lf 16040943791)) (node (node (lf 87650737709102135901454371) (lf 11275395112) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860061) (lf 1810525) (lf 1720444884832075870)))) (node (node (node (node (lf 286727) (lf 17249050873) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 16912449543) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971869) (lf 139103053766861)) (node (node (lf 1433745) (lf 3211559) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 128654940913716) (lf 102816082665643) (lf 102816082665643)) (lf 8338874188302428700867) (lf 7181492323)) (node (node (lf 100615985504407) (lf 3473749) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 663629) (lf 15638241449)) (node (node (lf 12684861589) (lf 3506559) (lf 12684861589) (lf 12684861589)) (lf 12416639145) (lf 6241820693) (lf 15638077617))) (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 14630469649) (lf 56627600613411) (lf 56627600613411)) (lf 12819292335) (lf 53332690034767)) (node (node (lf 1450129) (lf 3244337) (lf 1450129) (lf 1450129)) (node (lf 4094042157) (lf 123157785346106) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 7047258211)) (node (node (lf 84626873552489231146975240) (lf 3342691) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 33538661834789) (lf 6375989319) (lf 131407411765419)) (node (node (lf 14966595743) (lf 12214255621) (lf 14966595743) (lf 14966595743)) (lf 34638710399003) (lf 14094483606) (lf 15168323762))) (node (node (node (lf 1630343) (lf 3293453) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 92369177608216) (lf 127005875298467) (lf 127005875298467)) (lf 17248542909) (lf 140202833862815)) (node (node (lf 12013756563) (lf 3359035) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 125358956118106) (lf 3154468903) (lf 3154468903)) (lf 15638077637) (lf 61029808365607)) (node (node (lf 50031738740763) (lf 3211631) (lf 50031738740763) (lf 50031738740763)) (lf 34638307680295) (lf 1513254010252525584) (lf 1957999)) (node (node (lf 15100813471) (lf 16643981317) (lf 15100813471) (lf 15100813471)) (lf 105015911211163) (lf 122610379350227) (lf 8255266875))) (node (node (node (lf 1679493) (lf 3490073) (lf 1679493) (lf 1679493)) (node (lf 92919941079177) (lf 116559507521576) (lf 92919941079177) (lf 92919941079177)) (lf 1153025970560958624) (lf 123710025212065)) (node (node (lf 117110136283283) (lf 3342661) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 139653278580836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206509478091) (lf 66527500755045)) (node (node (lf 1286173) (lf 3506553) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 12470404363979179180050) (lf 17114718415)) (node (node (lf 15235063971) (lf 12214919222) (lf 15235063971) (lf 15235063971)) (lf 11658900734477227884572) (lf 68725718605909) (lf 141304358887647)))) (node (node (node (node (lf 548899) (lf 17249050849) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 10200743953) (lf 125905692565667) (lf 125905692565667)) (lf 34638576148511) (lf 123709890928797)) (node (node (lf 1695879) (lf 3375401) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 102266795671606) (lf 129205167038635) (lf 129205167038635)) (lf 11953868503918561476612) (lf 7181459491)) (node (node (lf 10671546515) (lf 3440987) (lf 10671546515) (lf 10671546515)) (lf 3959840787) (lf 13758980293) (lf 1908905)) (node (node (lf 1302559) (lf 1089543) (lf 1302559) (lf 1302559)) (lf 136901614297241) (lf 121510330671253) (lf 140753461969072))) (node (node (node (lf 565253) (lf 3449251) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 15301640209) (lf 56628540203047) (lf 56628540203047)) (lf 17114325151) (lf 69825498701855)) (node (node (lf 1812111379) (lf 3424565) (lf 1812111379) (lf 1812111379)) (node (lf 499757) (lf 136351925076026) (lf 499757) (lf 499757)) (lf 1630403) (lf 6778560549)) (node (node (lf 88520954929289) (lf 3457381) (lf 88520954929289) (lf 88520954929289)) (lf 11363464596172608782356) (lf 14027448519) (lf 130857655943338)) (node (node (lf 12819095703) (lf 14227767301) (lf 12819095703) (lf 12819095703)) (lf 94905178124558541550665770) (lf 6510256153) (lf 17181909224))) (node (node (node (lf 6198790635083801870468) (lf 3244303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 116558433779736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 17248542897) (lf 140202699612367)) (node (node (lf 29139004465171) (lf 3522875) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 138553095848026) (lf 7449468967) (lf 7449468967)) (lf 1044949476048404616) (lf 13208364209916567142438)) (node (node (lf 102815008792731) (lf 3482023) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835947542) (lf 1712335) (lf 69826438324271)) (node (node (lf 8264866511433774596240) (lf 17046683653) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295844155546) (lf 121510733373595) (lf 1711436586065559612))) (node (node (node (lf 918828892453732484) (lf 3277083) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 126455112319016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033730115) (lf 123709890896033)) (node (node (lf 117110136348821) (lf 3342663) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702701) (lf 139653412798566) (lf 11879702701) (lf 11879702701)) (lf 120410416439491) (lf 1621361843598295080)) (node (node (lf 2214830101) (lf 3375485) (lf 2214830101) (lf 2214830101)) (lf 66524279136297) (lf 14295916691) (lf 140203773485263)) (node (node (lf 12013887651) (lf 14630469639) (lf 12013887651) (lf 12013887651)) (lf 16980091067) (lf 68725987057741) (lf 140754603065566)))) (node (node (node (node (lf 1597573) (lf 2105569) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 12080021521) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672815) (lf 139103053717661)) (node (node (lf 927837191354318982) (lf 3522857) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 125356540198966) (lf 129205167022243) (lf 129205167022243)) (lf 117111747289283) (lf 15369789635)) (node (node (lf 1253401) (lf 3342687) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 14832738501) (lf 7449960523)) (node (node (lf 4228112411) (lf 1089553) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 117112082825364) (lf 1007667))) (node (node (node (lf 1613957) (lf 3178761) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 15704342545) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866543) (lf 15101321435)) (node (node (lf 3422773267) (lf 3359031) (lf 3422773267) (lf 3422773267)) (node (lf 11879686309) (lf 123159530176596) (lf 11879686309) (lf 11879686309)) (lf 1892551) (lf 127558718603460)) (node (node (lf 828750302635278484) (lf 3424615) (lf 828750302635278484) (lf 828750302635278484)) (lf 103916265447573) (lf 14966972619) (lf 7181475917)) (node (node (lf 1318945) (lf 15033171973) (lf 1318945) (lf 1318945)) (lf 94905178124557991190806554) (lf 1794139) (lf 8523849851))) (node (node (node (lf 368669) (lf 3522835) (lf 368669) (lf 368669)) (node (lf 31338833174565) (lf 126454038577176) (lf 31338833174565) (lf 31338833174565)) (lf 17248526521) (lf 9371954918371161129118)) (node (node (lf 46732801187861) (lf 3211583) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 128657893703776) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 131407143526599)) (node (node (lf 120409073885339) (lf 3473779) (lf 120409073885339) (lf 120409073885339)) (lf 101717107957911) (lf 15101206733) (lf 13503584176538449985582)) (node (node (lf 6644080675) (lf 1187975) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 999920078253867162) (lf 16980345020))) (node (node (node (lf 253959) (lf 3211553) (lf 253959) (lf 253959)) (node (lf 8560118009301034107016) (lf 139649252048936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570650179) (lf 9445746397716005126304)) (node (node (lf 1237015) (lf 3490127) (lf 1237015) (lf 1237015)) (node (lf 11879686313) (lf 138555109113976) (lf 11879686313) (lf 11879686313)) (lf 981897982156300482) (lf 128108608659625)) (node (node (lf 85837127663781805736280084) (lf 3473789) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279119897) (lf 14698569923) (lf 9372022478413690945710)) (node (node (lf 29139809902627) (lf 15301640199) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 105180088500219139439820828) (lf 140203706269886))))) (node (node (node (node (node (lf 286725) (lf 17249067233) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 15704580202) (lf 55528894341157) (lf 55528894341157)) (lf 16980091053) (lf 121510733455565)) (node (node (lf 647215) (lf 3522851) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 123157382692916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624729795) (lf 7181475939)) (node (node (lf 87421443301523) (lf 3277139) (lf 87421443301523) (lf 87421443301523)) (lf 3691421747) (lf 5167996997) (lf 15638257833)) (node (node (lf 10805813397) (lf 3408255) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 51132995624981) (lf 16040730801))) (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 12483436602) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819325103) (lf 9298154428528259072156)) (node (node (lf 663569) (lf 3309867) (lf 663569) (lf 663569)) (node (lf 4094009387) (lf 139650191573046) (lf 4094009387) (lf 4094009387)) (lf 15369674949) (lf 15772442819)) (node (node (lf 2214797333) (lf 3514795) (lf 2214797333) (lf 2214797333)) (lf 12550824083) (lf 7449747535) (lf 61030076801067)) (node (node (lf 10805829787) (lf 11275378728) (lf 10805829787) (lf 10805829787)) (lf 9150418326558640242840) (lf 14899888326) (lf 1859795))) (node (node (node (lf 1122439) (lf 3195149) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 16912621692) (lf 127005875314855) (lf 127005875314855)) (lf 12819341497) (lf 17114603743)) (node (node (lf 12013707411) (lf 3178809) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 138552693194836) (lf 3288719399) (lf 3288719399)) (lf 15637995717) (lf 1892455)) (node (node (lf 32437673631771) (lf 3457387) (lf 32437673631771) (lf 32437673631771)) (lf 846776247694688404) (lf 8781650092566125297862) (lf 8389435437)) (node (node (lf 10805829789) (lf 15436128358) (lf 10805829789) (lf 10805829789)) (lf 103916399583387) (lf 104576584825608357357895706) (lf 8523833435))) (node (node (node (lf 1417361) (lf 3211543) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678582280) (lf 98967321215016) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1153025970829459632) (lf 12986944728738600452128)) (node (node (lf 117108257235091) (lf 3547567) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 128658162139236) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 1071984270166769830)) (node (node (lf 837756402579759250) (lf 3424633) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552431766) (lf 5704933395) (lf 17114718439)) (node (node (lf 11208532131) (lf 12080021511) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 53332555817045) (lf 1720444884832075838)))) (node (node (node (node (lf 548871) (lf 17249050873) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 16912539772) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 139103053766813)) (node (node (lf 1695889) (lf 3227943) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 136351522422836) (lf 129204361732267) (lf 129204361732267)) (lf 1613893) (lf 6913024067)) (node (node (lf 10671562903) (lf 3178841) (lf 10671562903) (lf 10671562903)) (lf 3959873587) (lf 630853) (lf 16712016101)) (node (node (lf 14832345237) (lf 3539327) (lf 14832345237) (lf 14832345237)) (lf 12416639129) (lf 5704818709) (lf 140753462165712))) (node (node (node (lf 73733) (lf 3326211) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 14630920282) (lf 56628003282983) (lf 56628003282983)) (lf 12819292319) (lf 69825498701915)) (node (node (lf 1712273) (lf 3309873) (lf 1712273) (lf 1712273)) (node (lf 401453) (lf 125356808634426) (lf 401453) (lf 401453)) (lf 56630151012419) (lf 6778806309)) (node (node (lf 88520954929301) (lf 3375461) (lf 88520954929301) (lf 88520954929301)) (lf 33538661834773) (lf 7449731143) (lf 129207851638955)) (node (node (lf 10671579287) (lf 12214902838) (lf 10671579287) (lf 10671579287)) (lf 33539064487963) (lf 14899789974) (lf 2039929))) (node (node (node (lf 1122313) (lf 3326221) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 98966247473176) (lf 127005875364007) (lf 127005875364007)) (lf 12819308721) (lf 14967070927)) (node (node (lf 7748434236364146507923) (lf 3391803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 126458467762266) (lf 4228243499) (lf 4228243499)) (lf 15637979273) (lf 13208364209916567371846)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 34638307680279) (lf 14027448525) (lf 69826438324327)) (node (node (lf 10805813401) (lf 16644087928) (lf 10805813401) (lf 10805813401)) (lf 102816351084699) (lf 122610379350219) (lf 8255135803))) (node (node (node (lf 1417373) (lf 3162395) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 119858042454056) (lf 128104447402149) (lf 128104447402149)) (lf 1153024871049330848) (lf 141302345490641)) (node (node (lf 99516339658901) (lf 3162439) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 128658296356966) (lf 1450033) (lf 1450033)) (lf 120410282221763) (lf 57731273498665)) (node (node (lf 1946378261) (lf 3539321) (lf 1946378261) (lf 1946378261)) (lf 31339772813337) (lf 1745107) (lf 17114718383)) (node (node (lf 11476983971) (lf 12482723847) (lf 11476983971) (lf 11476983971)) (lf 12685107381) (lf 68725718605901) (lf 141304358887615)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249018081) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 10201735192) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705591) (lf 139103322218701)) (node (node (lf 1433759) (lf 3408169) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 116560447045686) (lf 102816082649251) (lf 102816082649251)) (lf 13758931139) (lf 106993846205060452603936802)) (node (node (lf 12282159251) (lf 3490139) (lf 12282159251) (lf 12282159251)) (lf 12282405043) (lf 14832738507) (lf 16712016041)) (node (node (lf 4228128799) (lf 1106053) (lf 4228128799) (lf 4228128799)) (lf 12416622761) (lf 120960574963908) (lf 1153052362061512880))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 15302008932) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 69825364451407)) (node (node (lf 5570207763) (lf 3473717) (lf 5570207763) (lf 5570207763)) (node (lf 11879686315) (lf 138550948364346) (lf 11879686315) (lf 11879686315)) (lf 15503777987) (lf 13134550210374361710628)) (node (node (lf 88520954912905) (lf 3539301) (lf 88520954912905) (lf 88520954912905)) (lf 11363446580124630417428) (lf 14966989007) (lf 129207784521898)) (node (node (lf 14966579351) (lf 14228168788) (lf 14966579351) (lf 14966579351)) (lf 94905178124558541550665754) (lf 8120868889) (lf 140754200363192))) (node (node (node (lf 237585) (lf 3260687) (lf 237585) (lf 237585)) (node (lf 8486322024707362447494) (lf 119856968712216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 17248542881) (lf 140202699612319)) (node (node (lf 46732801122323) (lf 3178813) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 139652607492186) (lf 7449600047) (lf 7449600047)) (lf 127556637982856) (lf 13208364209366475784230)) (node (node (lf 120407194837147) (lf 3359091) (lf 120407194837147) (lf 120407194837147)) (lf 11437233557518980268054) (lf 15101206735) (lf 69826438291535)) (node (node (lf 1335331) (lf 17046741118) (lf 1335331) (lf 1335331)) (lf 846779546229620890) (lf 122610245001371) (lf 17181941980))) (node (node (node (lf 253969) (lf 3440925) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 128654135607336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570601027) (lf 1153045214564942032)) (node (node (lf 6641530511650192507012) (lf 3162443) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702697) (lf 136355146301546) (lf 11879702697) (lf 11879702697)) (lf 129206509461699) (lf 15638257893)) (node (node (lf 4093911069) (lf 3391869) (lf 4093911069) (lf 4093911069)) (lf 66524279136281) (lf 1794259) (lf 140203773485231)) (node (node (lf 15235113123) (lf 14630838362) (lf 15235113123) (lf 15235113123)) (lf 103916399665325) (lf 68725987057693) (lf 140754603065534)))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 12080783412) (lf 125906229502117) (lf 125906229502117)) (lf 69823216672799) (lf 9298167940976811344076)) (node (node (lf 1187857) (lf 3162411) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 126456051843126) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 15369789603)) (node (node (lf 1677910037) (lf 3375457) (lf 1677910037) (lf 1677910037)) (lf 12550856883) (lf 990906280989769924) (lf 7449960491)) (node (node (lf 6375596059) (lf 1187973) (lf 6375596059) (lf 6375596059)) (lf 136901614280857) (lf 990909030104334484) (lf 811091))) (node (node (node (lf 73735) (lf 3211529) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 15704662122) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866527) (lf 123710025195727)) (node (node (lf 5570256915) (lf 3408183) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 125358553464916) (lf 12685025453) (lf 12685025453)) (lf 13893165251) (lf 127558718603428)) (node (node (lf 828746454143238280) (lf 3457383) (lf 828746454143238280) (lf 828746454143238280)) (lf 103915996881045) (lf 16040714443) (lf 7181475885)) (node (node (lf 53328528793629) (lf 15033475168) (lf 53328528793629) (lf 53328528793629)) (lf 105016045559987) (lf 52233044189211) (lf 8389615723))) (node (node (node (lf 630813) (lf 3178773) (lf 630813) (lf 630813)) (node (lf 57728185999397) (lf 128653061865496) (lf 57728185999397) (lf 57728185999397)) (lf 12685025441) (lf 1843297)) (node (node (lf 83417800140907063963435012) (lf 3244351) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 136354475212896) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 131407143297191)) (node (node (lf 102815008776339) (lf 3539315) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 1843409) (lf 16040943847)) (node (node (lf 2886000675) (lf 10200743943) (lf 2886000675) (lf 2886000675)) (lf 33539064504349) (lf 999920078253801626) (lf 140754468700348))) (node (node (node (lf 385031) (lf 3277089) (lf 385031) (lf 385031)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 1153045214564843680)) (node (node (lf 30238247673875) (lf 3178833) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686313) (lf 139654620758136) (lf 11879686313) (lf 11879686313)) (lf 1053955576194228418) (lf 16712016103)) (node (node (lf 10805813403) (lf 3506557) (lf 10805813403) (lf 10805813403)) (lf 66524279021593) (lf 14698569875) (lf 17248936169)) (node (node (lf 55528088969251) (lf 15301927012) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 123709890978005) (lf 17249067261))))) (node (node (node (node (node (lf 548869) (lf 2105599) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 16643981319) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091037) (lf 139103053766869)) (node (node (lf 9961593105864873607174) (lf 3195173) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736881380318609451) (lf 125356405981236) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15235342531) (lf 6778806339)) (node (node (lf 100615582834835) (lf 3375445) (lf 100615582834835) (lf 100615582834835)) (lf 3959857203) (lf 6241755211) (lf 16712016101)) (node (node (lf 12684894365) (lf 3441023) (lf 12684894365) (lf 12684894365)) (lf 101717107974297) (lf 46734814781461) (lf 17248886993))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 14227767313) (lf 1368103) (lf 1368103)) (lf 12819325087) (lf 9298167940976408625308)) (node (node (lf 1187977) (lf 3178801) (lf 1187977) (lf 1187977)) (node (lf 368683) (lf 116560715481146) (lf 368683) (lf 368683)) (lf 125908377247941) (lf 15772442787)) (node (node (lf 3825410069) (lf 3195235) (lf 3825410069) (lf 3825410069)) (lf 6863008549520194945170) (lf 5302214727) (lf 109412288176132714901618730)) (node (node (lf 10805829783) (lf 12080021509) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 122059885166742) (lf 1859763))) (node (node (node (lf 1237127) (lf 3244301) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 17046683665) (lf 100617059360931) (lf 100617059360931)) (lf 12819341489) (lf 15101321375)) (node (node (lf 10403111059) (lf 3211577) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 139652204838996) (lf 4228259887) (lf 4228259887)) (lf 14027382921) (lf 61029942616163)) (node (node (lf 50029859676187) (lf 3309933) (lf 50029859676187) (lf 50029859676187)) (lf 846777897163456660) (lf 1712209) (lf 1639368545190641708)) (node (node (lf 10805829785) (lf 15704342533) (lf 10805829785) (lf 10805829785)) (lf 105015911276715) (lf 104576584816600607743361050) (lf 8523833403))) (node (node (node (lf 1679505) (lf 3227927) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678565896) (lf 100066832859176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1153025970829459616) (lf 123710025212113)) (node (node (lf 99516339626131) (lf 3195205) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 136354743648356) (lf 16040452263) (lf 16040452263)) (lf 113813212455107) (lf 1071983720075411622)) (node (node (lf 981871590655615122) (lf 3449251) (lf 981871590655615122) (lf 981871590655615122)) (lf 855784546461073558) (lf 6107586627) (lf 16040911055)) (node (node (lf 11476967587) (lf 12080701492) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 68725987057755) (lf 1720444884831944766)))) (node (node (node (node (lf 286739) (lf 17249050849) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 17046683655) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 123709890928845)) (node (node (lf 1302663) (lf 3309863) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 138550545711156) (lf 102815948431523) (lf 102815948431523)) (lf 55531042021443) (lf 6913024035)) (node (node (lf 12282175639) (lf 3359067) (lf 12282175639) (lf 12282175639)) (lf 3691405347) (lf 761933) (lf 15638241449)) (node (node (lf 14832607389) (lf 57349) (lf 14832607389) (lf 14832607389)) (lf 16711622839) (lf 12544200348022960848916) (lf 140753462165680))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 15033171985) (lf 56628540153895) (lf 56628540153895)) (lf 17114325175) (lf 53332690034719)) (node (node (lf 1204243) (lf 3375413) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 126456320278586) (lf 4094009381) (lf 4094009381)) (lf 1468216364241534982) (lf 7047258181)) (node (node (lf 84122774184073) (lf 3391845) (lf 84122774184073) (lf 84122774184073)) (lf 29140480991253) (lf 7449862223) (lf 130857656139978)) (node (node (lf 12819095707) (lf 12482723845) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 122059885166742) (lf 8121032761))) (node (node (node (lf 9739988966106397196292) (lf 3162383) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6715398561535624495238) (lf 100065759117336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 17248542905) (lf 17114587355)) (node (node (lf 1220629) (lf 3440955) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 128657491050586) (lf 7449468971) (lf 7449468971)) (lf 127557309087940) (lf 13208364209916567371814)) (node (node (lf 10404224882845128286226) (lf 3309935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307581975) (lf 14027448525) (lf 61030076833839)) (node (node (lf 15100813469) (lf 16912449541) (lf 15100813469) (lf 15100813469)) (lf 855787295844221098) (lf 122610379350171) (lf 2072701))) (node (node (node (lf 1679517) (lf 3195163) (lf 1679517) (lf 1679517)) (node (lf 101716168335497) (lf 123156577386536) (lf 101716168335497) (lf 101716168335497)) (lf 1597507) (lf 123710025113761)) (node (node (lf 117108525703317) (lf 3211591) (lf 117108525703317) (lf 117108525703317)) (node (lf 1369121227842879504) (lf 136354877866086) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 129206375243971) (lf 66527500754985)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (lf 66524279136309) (lf 14698586323) (lf 131407411994831)) (node (node (lf 12013854883) (lf 14227767303) (lf 12013854883) (lf 12013854883)) (lf 12685107373) (lf 68725718605853) (lf 141304358756543)))) (node (node (node (node (lf 1204357) (lf 2105593) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 11274616849) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 139103322218653)) (node (node (lf 1695903) (lf 3424553) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 119858981978166) (lf 129204361715875) (lf 129204361715875)) (lf 14295802051) (lf 15504023779)) (node (node (lf 12282224791) (lf 3277149) (lf 12282224791) (lf 12282224791)) (lf 12550840499) (lf 14027432133) (lf 1925227)) (node (node (lf 6375612447) (lf 139269) (lf 6375612447) (lf 6375612447)) (lf 12416622745) (lf 990909030104334484) (lf 140753059315888))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 15435874321) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309471) (lf 69825364451359)) (node (node (lf 1812127763) (lf 3506485) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 139650460008506) (lf 11611234469) (lf 11611234469)) (lf 1695943) (lf 128108474425541)) (node (node (lf 6789122479188201341064) (lf 3359079) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464594523139899412) (lf 16040730831) (lf 1071985919098699946)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 94905178124558541550600218) (lf 8120967193) (lf 17181909176))) (node (node (node (lf 368657) (lf 3293455) (lf 368657) (lf 368657)) (node (lf 8486322024707295297670) (lf 123155503644696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12685090993) (lf 17114587343)) (node (node (lf 29139004497941) (lf 3277117) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 125359358771296) (lf 11879702699) (lf 11879702699)) (lf 127557309087880) (lf 128108608643271)) (node (node (lf 102814874558611) (lf 3391859) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579666835849238) (lf 15101206733) (lf 69826438291503)) (node (node (lf 2617548835) (lf 139271) (lf 2617548835) (lf 2617548835)) (lf 855786745484361882) (lf 120410684874907) (lf 17181941948))) (node (node (node (lf 385041) (lf 3522845) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 136350717116456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033746499) (lf 1013431976714698912)) (node (node (lf 7822122132367603810436) (lf 3195211) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702697) (lf 138554169589866) (lf 11879702697) (lf 11879702697)) (lf 129207314800843) (lf 136904835916005)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 1728707) (lf 140203773452495)) (node (node (lf 8338730055520019054755) (lf 15033171975) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665309) (lf 68725718556749) (lf 140754602934462)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 12214255633) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11732412989545260630046) (lf 8265136760400524181660)) (node (node (lf 139273) (lf 3195179) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 128655075131446) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377182403) (lf 15772475619)) (node (node (lf 2214797335) (lf 3408225) (lf 2214797335) (lf 2214797335)) (lf 12282388643) (lf 1695823) (lf 7181459531)) (node (node (lf 4228112407) (lf 10200743941) (lf 4228112407) (lf 4228112407)) (lf 12416524441) (lf 120960574849172) (lf 811059))) (node (node (node (lf 188423) (lf 3227913) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 16643981329) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833775) (lf 140202833862875)) (node (node (lf 82814444134824463330082835) (lf 3424567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 126458065109076) (lf 12684992677) (lf 12684992677)) (lf 15503777987) (lf 1044961022799544484)) (node (node (lf 828750302635278472) (lf 3539303) (lf 828750302635278472) (lf 828750302635278472)) (lf 846777897163571364) (lf 14966972615) (lf 8389484621)) (node (node (lf 53328528793625) (lf 15301640197) (lf 53328528793625) (lf 53328528793625)) (lf 105016045559963) (lf 51133398278171) (lf 8389615707))) (node (node (node (lf 630829) (lf 3195157) (lf 630829) (lf 630829)) (node (lf 89462576903014139050622984) (lf 136349643374616) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17248526497) (lf 6510338141)) (node (node (lf 83418980732527781374738436) (lf 3277119) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 138553498501216) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 1071984270166999238)) (node (node (lf 120407194820755) (lf 3252619) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552530086) (lf 1728595) (lf 17114718443)) (node (node (lf 6644097059) (lf 10201653272) (lf 6644097059) (lf 6644097059)) (lf 68723570860085) (lf 990912328639266970) (lf 2089087))) (node (node (node (lf 647175) (lf 3359011) (lf 647175) (lf 647175)) (node (lf 58827831894059) (lf 102266661453876) (lf 58827831894059) (lf 58827831894059)) (lf 13356277955) (lf 1153045214430625952)) (node (node (lf 30238650343447) (lf 3211601) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450157) (lf 139654889193596) (lf 1450157) (lf 1450157)) (lf 1053962173398212802) (lf 1908967)) (node (node (lf 10537361557) (lf 3539325) (lf 10537361557) (lf 10537361557)) (lf 11511308765289750265880) (lf 1744981) (lf 16040927409)) (node (node (lf 55528894275619) (lf 15435874311) (lf 55528894275619) (lf 55528894275619)) (lf 12685058221) (lf 123709890977997) (lf 17249067261))))) (node (node (node (node (node (lf 155655) (lf 17249067233) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 16644104312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 121510733455517)) (node (node (lf 1302673) (lf 3227941) (lf 1302673) (lf 1302673)) (node (lf 96218878664867) (lf 126455917625396) (lf 96218878664867) (lf 96218878664867)) (lf 15235375299) (lf 6778806307)) (node (node (lf 10268893331) (lf 3424597) (lf 10268893331) (lf 10268893331)) (lf 3557187619) (lf 630859) (lf 1908965)) (node (node (lf 14832378013) (lf 3473791) (lf 14832378013) (lf 14832378013)) (lf 136901614297269) (lf 6241820741) (lf 17248886961))) (node (node (node (lf 873787397950718084) (lf 3260675) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 14228267092) (lf 30239321546787) (lf 30239321546787)) (lf 17114325179) (lf 1826911)) (node (node (lf 1319057) (lf 3211569) (lf 1319057) (lf 1319057)) (node (lf 3288703013) (lf 119859250413626) (lf 3288703013) (lf 3288703013)) (lf 8412670172895966150788) (lf 1876069)) (node (node (lf 2214797321) (lf 3309923) (lf 2214797321) (lf 2214797321)) (lf 1482805) (lf 7449731147) (lf 131407411962059)) (node (node (lf 12819112095) (lf 12080685108) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 14899888278) (lf 1728691))) (node (node (node (lf 1368199) (lf 3260685) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 17046839422) (lf 127005338427555) (lf 127005338427555)) (lf 12819341473) (lf 140202833862863)) (node (node (lf 12013723795) (lf 3277113) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 123159932829786) (lf 7449485359) (lf 7449485359)) (lf 15637995657) (lf 61029942616103)) (node (node (lf 50031738724379) (lf 3342701) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 53331750412365) (lf 1639378441197944876)) (node (node (lf 123705863954585) (lf 15704563818) (lf 123705863954585) (lf 123705863954585)) (lf 105015911276699) (lf 104576584825607806998102042) (lf 8255266907))) (node (node (node (lf 1286277) (lf 3277079) (lf 1286277) (lf 1286277)) (node (lf 101716168335525) (lf 102265856147496) (lf 101716168335525) (lf 101716168335525)) (lf 1153025970829394080) (lf 141302345490653)) (node (node (lf 117108525670547) (lf 3227973) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 138553766936676) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 1908841)) (node (node (lf 981886983818403986) (lf 3473785) (lf 981886983818403986) (lf 981886983818403986)) (lf 1515577) (lf 6107586579) (lf 16040911023)) (node (node (lf 12013838499) (lf 12214255623) (lf 12013838499) (lf 12013838499)) (lf 11658617006051033448476) (lf 53332555816989) (lf 14093884496544365527102)))) (node (node (node (node (lf 548883) (lf 2105597) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 17046757502) (lf 99517413499043) (lf 99517413499043)) (lf 34638576148527) (lf 139103322218709)) (node (node (lf 1433735) (lf 3326247) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 139650057355316) (lf 129204227498147) (lf 129204227498147)) (lf 55531042086981) (lf 7181459523)) (node (node (lf 100615985488019) (lf 3391835) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 14027432139) (lf 2040041)) (node (node (lf 8117414157133615939732) (lf 1105925) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107875993) (lf 121510330785989) (lf 130857454665904))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 15033573472) (lf 56628540137507) (lf 56628540137507)) (lf 17114325167) (lf 69825498701903)) (node (node (lf 1543675923) (lf 3391797) (lf 1543675923) (lf 1543675923)) (node (lf 368677) (lf 128655343566906) (lf 368677) (lf 368677)) (lf 1468229558381068294) (lf 7047258149)) (node (node (lf 101715094462613) (lf 3424613) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608782372) (lf 100949364644900102929465414) (lf 130857656139946)) (node (node (lf 14966579355) (lf 12483338298) (lf 14966579355) (lf 14966579355)) (lf 34638576115739) (lf 8120967253) (lf 206716307046456))) (node (node (node (lf 11342651529) (lf 3211535) (lf 11342651529) (lf 11342651529)) (node (lf 8486285992611741450374) (lf 102264782405656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12819243169) (lf 14967070879)) (node (node (lf 29138736029715) (lf 3506491) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 136354072559706) (lf 4228243495) (lf 4228243495)) (lf 114362498449544) (lf 13208337187768711561254)) (node (node (lf 10404368998033204142098) (lf 3342703) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835947558) (lf 15101206735) (lf 69826438324303)) (node (node (lf 15100813465) (lf 16912523388) (lf 15100813465) (lf 15100813465)) (lf 855787295844221082) (lf 121510733439131) (lf 8389369917))) (node (node (node (lf 1679533) (lf 3244315) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 125355600674856) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4765294659) (lf 141302345490593)) (node (node (lf 117110136316053) (lf 3227975) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702701) (lf 138553901154406) (lf 11879702701) (lf 11879702701)) (lf 129207314784459) (lf 66527500738601)) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (lf 31339772715033) (lf 14295916739) (lf 131407411994799)) (node (node (lf 15235080355) (lf 14228185172) (lf 15235080355) (lf 15235080355)) (lf 12685107357) (lf 68725987057749) (lf 140203773386943)))) (node (node (node (node (lf 1335429) (lf 17249018081) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 11275477032) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 139103053717709)) (node (node (lf 1695919) (lf 3457321) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 123157516910646) (lf 129205167055019) (lf 129205167055019)) (lf 15369543875) (lf 15772459235)) (node (node (lf 6715326495144419672198) (lf 3318163) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148170915) (lf 14832771277) (lf 7449960547)) (node (node (lf 2080595991) (lf 1187845) (lf 2080595991) (lf 2080595991)) (lf 16711622837) (lf 120960574963860) (lf 1007699))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 15436226662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866551) (lf 12913153249393756454942)) (node (node (lf 5570224147) (lf 3522869) (lf 5570224147) (lf 5570224147)) (node (lf 12684992683) (lf 119860995244116) (lf 12684992683) (lf 12684992683)) (lf 15503843527) (lf 128108474179749)) (node (node (lf 720660063086346376) (lf 3408231) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464596172608667668) (lf 13893198023) (lf 8389484645)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 94905178115550791936065562) (lf 189124053729304) (lf 16712007864))) (node (node (node (lf 630801) (lf 3326223) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 125354526933016) (lf 1384489) (lf 1384489)) (lf 12685090977) (lf 17114587295)) (node (node (lf 46732801155093) (lf 3162431) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 126458870415456) (lf 11879702695) (lf 11879702695)) (lf 127557309071496) (lf 131407277777063)) (node (node (lf 120407060603027) (lf 3424627) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579116744491030) (lf 1712333) (lf 13503516619794991923246)) (node (node (lf 2885984291) (lf 1187847) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 999920078253867210) (lf 140754468700348))) (node (node (node (lf 647185) (lf 3178785) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 138549740404776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570617411) (lf 1153045214564941984)) (node (node (lf 7822230220957683957892) (lf 3342667) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450159) (lf 139653681234026) (lf 1450159) (lf 1450159)) (lf 129207314768067) (lf 15638257893)) (node (node (lf 6241361941) (lf 3441021) (lf 6241361941) (lf 6241361941)) (lf 66524279119913) (lf 1728659) (lf 140203773452463)) (node (node (lf 1351717) (lf 15033491552) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 68725718556701) (lf 1153061708313116862)))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 12215001142) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11732696719070832476190) (lf 9298167940976811344028)) (node (node (lf 270353) (lf 3244331) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (lf 14295867589) (lf 15504007363)) (node (node (lf 1677910025) (lf 3440993) (lf 1677910025) (lf 1677910025)) (lf 12282388627) (lf 5436465227) (lf 7181459499)) (node (node (lf 6375596055) (lf 10201636888) (lf 6375596055) (lf 6375596055)) (lf 16711622825) (lf 14161600663) (lf 679987))) (node (node (node (lf 319495) (lf 3293449) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 16644186232) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 123710025195679)) (node (node (lf 10134659219) (lf 3473719) (lf 10134659219) (lf 10134659219)) (node (lf 846773498580123812) (lf 128657088397396) (lf 846773498580123812) (lf 846773498580123812)) (lf 15503843527) (lf 125909249589412)) (node (node (lf 828750302635262088) (lf 3228009) (lf 828750302635262088) (lf 828750302635262088)) (lf 846777897163571348) (lf 16040714439) (lf 8389484589)) (node (node (lf 53328528777241) (lf 15301910628) (lf 53328528777241) (lf 53328528777241)) (lf 103916399648939) (lf 104576584825608357357961290) (lf 8389615675))) (node (node (node (lf 9887797121271134814212) (lf 3227925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582308) (lf 138548666662936) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 12416589985) (lf 6510321745)) (node (node (lf 86321931657363) (lf 3309887) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 139653010145376) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 1071984270166999206)) (node (node (lf 120409073901723) (lf 3375481) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552530070) (lf 6107603027) (lf 16040943823)) (node (node (lf 6644129827) (lf 11274616839) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 999919527894007962) (lf 69826438225983))) (node (node (node (lf 385055) (lf 3391779) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 116560312827956) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 1859683)) (node (node (lf 10256524826167014998022) (lf 3162451) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1450153) (lf 1679437) (lf 15638257833)) (node (node (lf 12684861595) (lf 3359103) (lf 12684861595) (lf 12684861595)) (lf 11511308765289616048152) (lf 5704933445) (lf 17248936145)) (node (node (lf 29140078370853) (lf 15436144742) (lf 29140078370853) (lf 29140078370853)) (lf 12685058205) (lf 139103322218715) (lf 17249067257))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c1264c678a32129a632c7670f25318e34a86bc98c31f4c3ea84031675317e3158ace98bb06940d884669677182c59d4c5b8ed215443c94c59885a1fd262bc39d039e04f262ac4b70db9314e3208672912f225c41989670f5d22de0e78bb8906b22dc41a87ae98a30bfc2314c4f892e1af2626c79505b61e2a625c20d18931a6c35d4c478f461aea622c23904e9310e0f1833c988308ec1b04c3f8f4e0d7a61ec641187712d42d54c398eca1b7261bc04f027930d610986ba9837306c4e24c33857a01c2618c39b0f6930be1b387b4985b0d9c3db4c2b974625c2614c3d70fa9301e4ce8bf787421ed25fac9c1184626f246ec085083a214c4a588dc97cf08943684bd9880e1f525d3c6970f512e5e10c87090a471a5c35d45218a42148a5c8c39317d52e0e25c84d4931f0e4c5dc498d8c1e1f6a46dc60f0fa520d641a896a915f0c541f5833c90af0e4c17f8460905b0214416885691230f741d948258f4a1cba1fbc573180d0d363a987e082030c0c1994001823203e40148001020227242d985b517ea26c44dc89d10ad62f643e287b90f8626b44e689b50c0a05840ac859701e60d2e1fb87d8820300043cc812101f22e5c5c68b83135222bc5fb882f11262f9a000c12101f222444e485b30b6a2fd44d889b913a22e9c6148997131e03e42b585a716ea14f43228099058212e44e08627096212a40ce840d000226342ad834b135204045e18b9506ca21944d2823f104a268446d86ed083a1ebc5a78b9086970bdc206898f00520d341a58413135a2ce46158837126a25fc3f087490f261b9c38386cf0d0226f2615c2f7005e00b4456895f06661ebc4d286e707d61e4c17083cc98532e9c07c8bf513a216d44dc85b3136204844cb898f0ad6169c5ba853d0c8a026431387e512fe156c17b883712be1ebc3738794974f16d440c89b8913320d444c48918242205460589a5171a26a41818891069a2f9c449882f115e2e0a448c0f90242205460589a506062e9c448489592ca2252613c7130f6d309658987d0984700c40178b9a984310b45e14b13962622c260fc6810d95307634086ce98371cdc4de4be988422fa260cc2430dbd305e34a8c1589721b72609c7e11746246a608c2e30131303e38287b0981b1bec3d84387870e1ed2291c5230fc1234e46983e897cf1ec4017802b0dce1c4c5f34c0b872e1ed2604c975115d301e31c85a6970700bc0168b830f692e9e5d389d117ea2fdc4e44ba797ee27242d985b5136226e42b58225132e263c5ba85a70a7a12e431386451382026411689a105e62e9a602c55b0e221e525d3c7e512fe20dc456895f005e00b43d783330dce1ba44d28ba71379300e25c85a8925b25d44964891805e00ac3da87b1072e0e7c37389a513420c0c130834f16522242434c92310d1300638787b097ff12e42d54bfd8e961b4a5fdc60d17f3127c2c94bf78f6208945b58bf6906320c44b1486b92da21aa5fbc9c10e2608b44d04bf58b6616d44d88bbf13712fce2da89c897e31f9429687e297df02140a7884f10db25bc4364bed8fc20b4c20e4beb85fe11a25f4c31b06bd2f9e13089a097cb08645d94be3901a1f4a5f0c4a500e12f7e419889697bb1e84456898112a52f6e32584f50bbd2f663dc87c3139a26d42b985ff0c7217625ebc3f10fa92f5624c859297a722b441b897f0fc12f4631387e0979f1d8c3f94bcd8c2e1f4a5e5c7d112c22f264ba8972978f18ac3f24bc58c4e169a5e1c31307020d7a5e0c55b0cf52efe2b586430b4d2e665cc8896977b193c2d64bbb84321aea5dcc2ff08d52ede27b85de976b20d445b4bb38e121aea5d8c40300e12ebe40c8794975b25844ba88af06652e5e400880b172d2eae59f88b29753128c3604ba7872608641384ba592be2e8e4c0897e97432d944af4b9f8c9a16b25cec5e50fa12e6e34086b2973325444b34b9793a21ee44e64b95931e00a418f831d004d222e4ae888a8f670e343d94b938762232641b88c897230c145c7c02f005a0cca5c6c38d0f692e2e25c8b74971312a45ba4b878e0e2e1625184d697070e5c19989a497031bd43d84b7f872e20543d94b7d8c8a19ea5bdc4b90dc123be4ae88ee96f31a243d04b778d2a2c025bac56b0b512dce40386430cf52d3e5a788ae96e310042354b6f8ffa2db620087d496d712e438086e10f4616a2450c94b11412da618283dd065d2d9e1818369045a0ccc36788ad16cb260449a4b6387fa01c25b0c5130fa52d7e2b585a696b714fc5ad4b5d85321cd25adc2e701312d66341872496af1e9c1e085d896ab1ff43fa4b538d361ea25a8c92d169f25d44b04b4d869e1b345a5c8bf1693254449d4b47819a0cca5a2c3cf036a17625a1c1610bb12d0621283ce967f20cc4984b3d845a0d3a59dc60900e12ce61908323004d2cde2458598966b213c410c05f1042210a40dc81b00252cce35184f70e652cc635186a5004d2cbe009805f103625b44204b2d869e2cae4af8b29930222e2592cb2510992c9e4798b2592da23ea591c4f50ca2175a590c31507d60f3a58fc7a516112c7620987e2963712e42d14b19845e08c458bc013010a207c4b7884e962b213c0424b13906225da588c48108fe1cb2587c38f02792c3611e86e0961704342d44b0984861b82583c1f70d7d2c1624e86be960703a42cc4b0189461ae257fc0ef0b31) (ReplayFast.packedGroup 6 0x28ca694c7af0b6a33242d38a13021a287a693c7c10fc534962ef872b07a5348e39583d49a430c6c3d44caf995e1cb268fc39d08c1346649c85730cce169a686c9391a0f17fc3028cf1145d336604389d9022e031c06283ce9273199c05580a700c2019449c861d1a0e188a49cc66719ee336449c4cef974a1f8266cc80f1a3132b668687e4927332b451f8a3719b228cc34086e91a32183c5178a2b0cce24e452387f10e9232b451f8cd914661a043748d190cce33bc67dc96712a224ec6704cef99f61eba49cc7c30c5633bc3f0898512ca24e4670c6cb0952340a65ecce10b4d32b668c86671a3e32b452387f5197a1ed2656cd190c1e28bc68f86671a41328605480a7081a3284656846899df02ac0548cee9a4328ac31587c316e2286c3da8367071a287c1818ca10fca26144b288bd06a203e45af4ca18152029c6504d1f9016346268eccc30fc1346e11e86de99b3336468cc06100ca188433380ab014e206433d4d1786261ea265fccc9197e287a68ac4490679344e40b867a9a2310341ae4d0f8e1620ca682c6e710653366682870719b134365d287ae9a172ce414d4d058cce02ac053806100ca341434b8d070c3a34263838b009a0f203433d4d05815602a403080651a0a1a5437986b90f2a2034251861c9a0b02ac054808901161de43fd8cfe9a0715ac2d14b718152029c1cb8b7090a321440424d018d2a1bcc35c4cff8e0e1e5267ec80f0f2133ee6648a1f19f31ff462c49219246248267bc56b163533d60118161194d33ce1e58b3899e316bc5134ce181f20d421e5c7a709ee177c1e58b3299771e943964c8d8dea2e1634a86ba92ff284c0778395027d20de3df83dd0fa120ce05580a5170920be3b1875d146e1a2451d46678cce25fc41787b5147d20be333882f143e20cc6708a43148e32ec3138cc9106d25fe333883319c2290c523862706ce300451f88378f7202ac0548c8d0dce1ebc4af883712fe1f84677c7490f21325e3408c96825f021c4ec812f017e045a333c667102a28fa66fc315079d199e419808b010e199c32c85cd0b9628bc4178a1f19c2290c5238cbb0c4e332466f844d08b233c43d785b514260e746778a1699e31ee4044806312be20dc4bf87e10fca1d242098a23079e0f443d283210e5a0a72677c0ab014a1b9c37784d7094628ca676c40d07ae1182664c0a7014a0d9c1b683731436284c077813e905f20cc5238ce11486189c2f0882f06ce33243dc80a9014e11a4235840d07ae1f94675cc2b0fa120be4178ce9147e02ac05487af0dce33243ca4cdb98561f82664cce9147e199c5178cc919ad20be4198ce11486291c3dc86270bc202ac05480a70116021c4af8961106e20bc4bf89730fc21f943e88749081a0f5c3c886670cb211842e6838114360f7466d8a2299d30e34673c70f0f6d33965e4891c99c7029c052810d072204f2670ccbb0116021c302860f0cb1337e66b8cbb0156029c052813d027e16842c884ce99af16d45094b5d8d4a2d7265ec4430fa932ce18d83cc996310343f94b37819a2cda49acc29065d24c60868b749067019432680610c8618843fd80ab01521e44326806100ca190c31087fb196228ec05580a9014e1d243f7876308d2119c51b836707ae0fc420086890f2a288c50d83050e221c1c51986e7146e02ac0528a1704020cbc45688b3106e20cc49a89310d9632cc3594cbb80ca018465d86430c9a187265dccbb144e32f466b8a2e99bb08043594cd799ae16bc3878a3e99af02ac05487951012335a66dc31b079d336605580a90f1d335e2d78a3e99ab16c45094cd381ae0cca668c22d0d9932f63338cbd180228fa667c34f199b2614665c9651179330e4c28cc192ca24e265eca47144e330c50d8cbd143e0db418186391456289c2f08cc0997b32f4664c0a7014a331e086838b027933062af8627198e26046604cbf814e02941b38379197d331e3e1890d12a625fc2df87a10fc2136433f87210e921cb451d4cc58d3a1cb2661c6391456289c3338cbb0bc2291c3e1855f1986189c05480a7198220dc4bf87e5081a10042334cc1998232f2661c0a9014e0d9c5b84cc192be241405580a7014a1ebc37384d509ae16842458137019a163265fca13021a04f265ec5b3142532ee03280610c4a18e43114cb9890a12042684cb7862632d634a87a8973708045cd4cb3891612a42674cb1815602a43ae8790995f1d243654cad871a287a655c2490dc932a612486e0994f13ec2ef4ca58152029437386ef04f2285a651c74b0d953286206841308ce0fc45114c9f8e961b3264ec38108d5326e3a486cc993320343ed4c97845a1b3a64ac5610ac62cba649c3d70679324630287d2903f25bc40f4b35966a0212647c30306a11386392850709c12106420805e991b02ac054879499171d8c3c7481d990e28ea40dc81d1035322606b8330990f1cdc5194bdb8ae62f6a642c0850eae215448b894c91e725b44794c8388fe14442534c818ada176263fc80f179b1f545e6840498fb1ee43e88971106e25fc58e4bb18ab21e52063c0c7022d10162028bb098f7145435c4c798ae615ac3114c778ece091c36f4c7587120d72637cc6f18e7184c3e94c71839a185433b4c6f8fa61f5430a8bb098db2d8427c4c39897e30e2635c575097a31a436e85ad0ece1d9408a809898d3009425e86dd0dc2)) (q (ReplayFast.packedGroup 6 0x3fa176c0a105d9070604f81c081bb00b406e4b1d8f8a2c72102c02f0409081e0178206846b00fc11a4233807e08ca11bc03f046d12b602084ac895f0104257449180621242026c02b00991526051854881b700b406d4d8f8f721f8a6c6c70b0f6d353e15a8d4e9a770e4c69d4c678072319a063c045018d03ce01a80f281eb00d407a40f7806a03da028c04300a1074605381d096b701245ad4117808a045a129c04704a50936023824c84a3011c1284255808e0952127c047049d129e01c84a6844700dc111421f806e087a110c0370441087601b821c8347029c0d1492f8a2224ba641c0391905362e4078bd69b1313d42eb4d8789ea1cca6c2c64b0bad360e25f86e496f3073c33e495592ea25545bc4d818f1a14d43ca4d7f8d2a30e26bec4f50d3a1db43964d7b809e13526bcc4f50a8535de2b985a2928725444a14d75809e04fa458c9651161250610b86ba909f25d44a048438f7235ac3a78085109e25bc421873f0e7a017a6b9c497091135c60d783ce909b21340424d6f89d21cb26b6c6430fe935ae2f98d6987ca1f426b3c2d305a20d3a6b2c41b1ac718c43f24d6181aa0f941984d5f82ee0cc2424c05f122e21226aec5e5156d356e23b86ca9ab31a0455d4d5785fe1c443c6481f903e004a6aac0f91aa712a42d54c17982e2af249dc96712a224ec4b0897512aa1a0436587a108ee12b2412c8250799239e4ae88e69aa30a5c1e648e592de23926a7c1e5044504d6027813483db07b40f583cc9a9b1a6469e4d4b856a0f326a4c737157d351e117868d0d99351625086c09a871d2c3f04b258a922c940424d4185320f3269fc315079934f624b86b89a7708644574d398962168a69bc5730f51117622e87948347068c0bd81d09a6b013c62b4d3385fe1e32698c4f30e5934be27984888f2720642ad87929a5b156c3ca4d2589421ae2475c96d11d53466121835c9a270c2c20983b29a1b09241b24ca98d4232a2682cb4f065d186630c861700e11856309861500e133ce37487af17421b3a671c341067a062407a4cdd885604241af4cd980721af2664c9550f412d363448b4c995f06c42d34c8b8ffe3002608c0471821321e3b584390fe52dc601a80390b312ce638286c096630b643c84a3b860a0c0c5484a238ad6165a4ecc5170fa5275e21f89738cae1fd24b1ca07013124e6340868315d521364b6884c925f11fc27d4907806a00e42cd48bd884e1fe245cc305065d1c9e14c8732825f2594483409b89ee1cb2032c965125d018649c809b147e01843028a270bfe28bc0328ce319a901963338939013628fc03085730b4612a42d38605144e287c04389d9011601944058b710f6a1ec450d83a1073e1b9c5098117018e285c06b8d2f0f5219fc34b869d146628dc1008b6680c322e450f8a43013628fc49c85730cce018c03085e10b4e03e44b189d714361c9c0978a23081620dc4bb8965117a25cc5238a3b081a20043fa4a3b86060d441b3899790021ed24b9ca23106e25dc4b288bd143e0c0c05480a70112021c3ee841308820d441b38460825f24e433385730b4e168c05480a71336276459c848308fa177c2cc83c1078e04bc23047278bc224e404d8a3f148622e433385730b4e258c4eb899b13b21c9c08387a9166228ec6878c86918320546064727943e286c18185730b4e03e4044808700c6266c4ec808b00ca284c08b836b018a1c9c52387b9132e0d4445d88c112ea238c4b9898b106e1f443f18a2307ae1d2467a8d251915265e0458065132d1c9e2b985a7018a1c9a4ebc09b13ae28fa393c7a91a5e177c39388010fe1265e2068413132e288a4ebc8151815265e67a83d50f521cac2ef49638cce026c51f80ab014e01840328d130c4922e604d8ce9147d20be34086eb19b9026e686809b127215cc33385a7021a284c2da85b3145e17ec513481d895232ba04dc82f148e290c33380ab014e018403285e10136265c40e8a3712c61ebc68288b892c71ee405580a9014e25844b1897512ca25cc4c287d107ae1e443a487e3081a119a4cbc09b143e199c05580a700c2019466488b98cf6189240eca43013602ac05487910f2a1d6c379881c813724e42b986671636287c68c882f148e290c3dc89390ae6199c030899b13b201942f08a37117210342098a23103228bc3128d050f5e25844b3896312ea25444b289731276247c3e883d7013628cc4cb8cd90cfe1a243d48cf31475265e0448063133627643a4874b14761a5c645409b85620f5c50f84131446106420d840d13ae026c4cb86810e8233643a987df010a213c426896f12da210c47d805f02e615243314cd98152029c2308a1f0d9a1b2c11684a9142e16b41ce8cd89a531a243a58cd09a3301840328cc91032189245cc8b901f2346245cca37143e20bc5238a430f7224e42b9808900c601844cd89d900ca178440c8625199234143d7896112c6257c4ba8965130225cc4c288b90fa21f8c1aa835107ae1d243a5822d06020c0c51d8a1714360e4c645833f01d22cc2685c0e9067d341e47188c099c31a5c35c4c8b8f521cb439784f703e2342a417c9391a0e20bc33380ab014e200c33d482f927215cc333806100ca28bc3128c8b1a52259c4a8893b1a5a1d243b1882f19c228da697c023018a329a696c6671a5720143f84c8b815602a43738d05191628da682c6e91a0a) (q (ReplayFast.packedGroup 6 0x2e2a716cdcf14ca1ebc5d28d969be308041bb87af12c2257c6048ba31be222e2715ca3513fa2cd2714c2ed04c938662b586289bc72e3454a4c6d8bc2170a59bcde315f918a64968c090d662cdc19941e19bba303c70c86270c522b7c4fa8add137228b44dd8a2f14da2b1c56d8a8318da0ddc319863515b233dc0f08ad699f715ac316c10d0b4d18a670c8627181e18a431589b714d628ac5408ad1159e0ddc6368acd19ee2b2c376874b0d1233ec3d746299c32189c6078ddd13a62bec4e88a0d148a291c53c8afd15a62a3c63683770c5218b457b8cf715e2078637687af12c207844b34e278d1e38962b2890283c32d2418286891206159c2b28e1d0d9a1d34428882304fe07e40f04e1d845608a458b4e19981e386457e8a8f1c3a2bec53c837715e21bb43d7896118120c142b584a30b320334711cc29066133be67787ae9c431a543798b009c33303c6ee8e19151a29dc57c83771c3a2bbc37687af12be2e8c3f0874b15ea387e34b8d089c3b1a5437b8e149c37128c5c584b90b3204b42694e198e0e15ac5b884a31066164c30c86c1057a1f5270bc6951c2b33dc5c58c150a8206cc32c4e1386ee1eba708c38b1c1f04341af4e0d87b207fc1974e0b84ca098c0ea823698db31b430c87d298db1a5c3ea82bd056e1afc3978733093a14ec6364e0991f216fc2e08df70d16140428f814711e7138c47988409bd737ac1984e078d2a2a4c3c686df0d760bf4124821c9c031a5c39687d30faa2d847004e059b2e1ecc53d4e038d2e1f4c3ea86b90a3238060c6861c9bff078c35d4dfb9b2e104c1b4822d1bf537f66658dcc9bf733346e64df988260d426fbc6890e96240c4c187e09beb1d243c54a37938628dc5e64df3937e28cc5e64df18fca1f843a787390e760f6c6f7c417082a2cd26f6c9cb147e2f326f5c3d70fb537a61c887b49bcf052c5974de590be21126f1c9d3148e2f326f0ca2b003e006c00e88e09bbf0c144814dd19ba205326eec7c50f962b4a432c86510a1376e18e824e9bb3365c48189829baf0704415887a9bab1a044814dd390f207026e8c86d1629373e6e7837106ee29ea6e7ca6306da29926e6c30b069d372e14587309b93166423e85a89b8f2b6c2f28ace9b8b195432b801e9b8714cc29e84d4890b368424285a89b83244c39b89269b7f03c41ff833e9b3f367c5304dbd9b7a29941bd8a4c9b7b0dcc1b88a489b7711fc2ee4db9953a1cdc54c4db795be17945694db595d21bbc53c4db385c20b940fa4db1848e1b926d7ca9f1562365c57d4dad95ca36ae39b8af29b530a643974da78a721cb26d2c6fd0db9368e3df87bb155d368602480450b51367e5278d97149936763de87bb1599327e3448c9e9b3706bc0b14d9995ee1cdc5744cd9806e33626cbc4130fc9325e5748a7915e2325c5514d95806e00d41a04d938d4a0c5c3d44d4f8f7e1ee455a4cc98ade1a8c3d44c6f893e133a635c69f0db931a618b87a903d20cf2507c33f068a0c5c10f4a0b83c222fa503cad50b6a295a501cad50bca2b224ffc039093a27a24fdc5990316164a4fbc3190ae21ea24f9c11306bd27be3de87bf154d25d6010831912e927a61928045008e0d8a4f2c06d02c5278601b80350689277602480470dc925960f2896493371a5c39786bb03e225924c9c20116d126062e5872c92eb03a44b7c341067e0af410f47018e021eda4b6c4f70911259615a821c92bb1a7c635495b902231ba4acc69f18d1009e4d9802692a726ac4a94951939e25424a5c9bb129524fe4e5893e9253274c4944927938e249a492c9a71249248e4cf8922922f270c48b4913937e244a487c9a3121d23864db88e08133266c04c40438066010a4abc0371a9d01460198050809b027401d804c8133264c04c401f803e026200ec01d0131006e00d8098804f27bc013495393d2009a4a8ca0b004d252e4fb8026927f281c0134929941e009a493ca03004d24964f2802692472774013491793fe009a489c9fb004d243e4f0802691c327cc013408f811e009a046c08d004d01260248026808f011c01340438086009a048c091004d0116022802680bf238402f401391c2004a447c8e1111d021648b80849053245c414483f922e20fa423c94b108d20ae4a5882a904f252c413487392ba21ca411c95d104524364ae893e910f2574443486592ba219242fc95d10bd20f64ae883c8d2725bc34948f592de23d244ec96f113922164b7888490bb25bc42e487592da21d246bc96d11ad226e4b6889a91f3259447c490392ea332242cc97510b124064ba890e919725d446548839302220a429c98110a5238e4c0890c90ab238c42a417991c605e205ec8e30179234647188d08a5f248c29748ff9246244a0f0c95103c11e864ad87a091f3255c3d0488392a61e82440c9590f411a4e492869290ff24a4349487d924e1a4a2b4c9030ad121d647f856890e724042b4452f91f214ba0f0c88103c1216643f81e090ab220c0f0485390fa07820bcc87502f1212e4398178817b216405e408590aa0212423c8530109017e425805e908b211402f482b908e017a009c82b002520a64148012904f209c00948239046004a635c01f18d531a600f8c68963300fc58c4cf58af633d26c8c80f18c133ce3408cf297fb1a245fe4d0d863a343266ec38b19b931de3508c7698e3204463840ff807a) (ReplayFast.packedGroup 6 0x1f4a725c9ab18c139162b0868f11f13806352828f0e5d377618283db01b20cc249dc9a3142e3182314c1e10c521f147008afc8c5307843148ddd12762bf26f8c1a908cd32f600f801b008d24ee6f88ac314ee2be449d862f0c62189c2b683771c362584604895f1652232c1828e550fbe32f41ed8e35866205ac1d94cbd981229dc57c8377148228245618cbd066638d455083511ace02bc58a885d0b6a037271ac749158615b471a8af50d2e391271ace35158532f653b8af906ee15b40fb8cbd0ada392c71ac74b1c69395653b8af9158615b41bb8e1b12be2e8c58e8aa119f639462da8a5e9c972bd434b87a9063a0c7c5828950927718bc318862714ee2be42b683771c3625846048daf125a27345208a09060a2b9c377883507b624ec7198e34997b32f4550493b8dde257c5d18a4114121f8c20a882d11e224ec71a4df1958629dc57c8df115ce392c37386ed16ee2bba725cac314ee15b41bb8e1b12be2e8c3f28415082e1f844b08c091b5e259c5ef8e511c95394e436889d05060edc058814e9ca31d2453b81f71ca22bd434b89650e5d39463a48a4114121d2c3a78aef109a1bcc34a88a50dbe0bb4727c22504bd392e3f08e4b15ea1a5c35f84a31585393634b86be9c971d2c5778e398d2a1bcc35d4df195f215b41bb8e1b12be2e8c6cb8aa10fc21d244b089cd1482282418286ef1be22bd471c8aef0d3a39163d4831d063e026c4a84e1b8f5e1b9c37786ed0b6a2b9c5778e1b14bd38f63d786ed1c6b33dc5774e3384021a043aa8e3c906b080437788351171388e4588e03866237b606685968c5307846ee8ac314ee2bf42b68ded0c4e1ec45af80f90c521c1457346298dce1ed4701830504020e34550841306a222ec31486810df62bba701c3691c6937b653b8ac30f5638cc6f64e0199222b126eecc911bb937ae1668bee9bbb26cc5138c608a3f14e449741e183c2147c53f8a831bba16bc5454ddd950629fc5e8c5b10f6a0e84525451f83c23774182851f15722b7c56e8a6d158e157c7228adb06ee392c56a8deb115a2ed45d1888312d619fc3d786e70dda16cc56b8a55182a393c3a48bd09bd73774536837715be0c146f58e23158e18d43198627157229b47258ad506ee157c51689b913ea0c1406980d714aa39444c28e4f0f5e25844818e4d15b2380470187490dee1f8c56b84150d161a3458b4e4d8c6a18cc7138e4c9c9f29b437386ed15ae1a547274e5194da20c447c87af0cfe1b9c3768ad71c9f12e460a87670dc216ac35d81e3021a0932726c691103e393458a4deb94da0ddc1828e231bba2ae45638a6d1c962b546f58adf019a035c52a8e4f0fca365c2068a97071604341b1835f02761e9c18e831f1c86010a727cab906ee2b1c2af8305130a260c41888f912021ebc2df86e70e3a380c56c4deb94da0c146f54e4d882a1d443f14deb8bc20ddc2c48dea9c970ddc2af83050dde1ebc4b089030cfe1a043418ad715b212e437e8e498eb61b72722c1e10a3e2ae4563855f1bba3914723cc0f15a9391653683051c8a22b44418681181a2b5a722c201185e0c141998e3f81ae31b65fb8a548a3f078428f8ac518da38362d78afa98db2b142d88a2b97ee298228fc1e11bba28ac28f8c6d0c5637ce2d78ab69b5f0ddc6cfc3051c1931b62d78c6c8b0b0ccc3cd85850d6531b65158377158618744b0895f18122e8c6cb87e11b5e367c55d47d78e5a31b43eb4daf8e92380455f874b157a1bcc7034d9f86ee08046f9461d8f5e1b9c37786ed15762af434a84b9182a1d9c37086b90d76125c0f18027049a15dc18f87a88a3f377430e8ac315a22be4315851f1b2e38d228fc62b0bc6157c4e68a09060a26144c1898911f2240449085b10b7e17040a3814b0292147c6fd461d9bba18746cf862b156e38fc5674c9583f207fc64a4d9f9bba1f9420683a51b3e2b044e58daf0b622974086838b06be0d8c3d3831d063e011c721c5a90b4e12f425d86590126093a6cfcddd074a390c3da85b1171a0e846cf4e439b2e38ee5c68a928c3b262449089831202261418283a51c762b044e48a05159e157c2f1862b11f216c42e085bf0cfe051c0a5814909b2147c572871d15e638043ea87d30e66063415b82e10c3a0a6c28c81e50d7d147e23d86830d0e207c009887911ee070433185010a3e138a71dce3b0c56390a71dce3b1c8738fc55b4e418ac2158c40d4e3f8b622fdc5294e3b9c76390471f85b11bf71ec43da8b8d0742295c52686f51bf6296271fcabb157e380c71f87b49c830c143d887b51c7e157c6fb85b10742295c37a8a589c7f2aec37a838d157a37ec5494e3b985e0804718c985116237ce61488b8945729a45158b378b5e29d251bc10d027128ae53487b5074216c452441e183c22b7451789bb179907860f089a714362f3454649358ace208a0f0cb3703c237747188a371be628ac1008377060a1bbc3d7896118120cbc4af8ba30ad61f941d489351c762b42636c4d918d938f63598b150a16208271dcc090666033448085970c5217843cd85c0926b08041bb8c09126938e610086810c5138de3a3805f128d37ce6f98ae6946f28dc515c62b136e28ac5e68ad0946f37747198a3715f237b66068aee946f37b46068a369c6737ec7198af91c6b2e345504e33980237b2718ca77142e268c5e64e2d9c5a16d45248e2f821a)))) (q (q (ReplayFast.packedGroup 6 0x2c5444d874f050512be2da8415082e12bc4108879162a070431785210cc512be2da8415082e0c141ee84af0fc239c42a3874f0cc6394c6e94e71908e2c544308e5301ba02cc05888f90e460eda257c415082e0c141ee862f095e2c5232fcb15104212be39e8e5283bb105420b830507ba20dc6b585e10be22fcc0ee88b110622e3c45c8d9f0662264c0fc8821109220ac06688ed10c2197432f887d0b6a037400780b311f2001c2578b1490fb2b04297c56d0b2d12be3d786ed095e21f4421871d0fc214bc4c44bf387ba28f451288350ada27fc51841dd83ba2fcc0ee8e710b6a2812738c1dd130a20dc6b58415082e17c42f085b50cba2b043f0857313fe1d245728dad0e86208458a834d15da39be34e8e62972b261446688370be235ac20a8417060a0f7445c8d9f1d0a07e44108849076e2c54451862f0506210c3f041dd906e17841ee81dd14ba294441a856d14ae27fe2518592911f22e46cf887f83f22cba0eec8370bc2104c20683dd074a15cc43f81dd140a27b44f38835071604344fc835f063a0c7c4ff859290ff27244d889a9106a0e2c08689bd06be2e5441fc49d0b2507764c288cd106e17c41ee8d6b082a105c2dc83051ce219743f0884303ba0edc152884911462514141874503be2f744c941dd8fc210542098417060a0f7474288b3115a2f7c4418e8903fe1d0c15581dd029e00340078e8b069a21f443f883f111e08dc7374e8b810a214443e883d0d9239ba0eec86f10e220f44458847069a39bc0ee82369d132084424882b1112229c58a894510e20d340a782ed0e8a003410086a9046e097a742c3051b3e0cc441580b110e2053a738c985119a20dc2f883dd1ad6105420b83050cba1f844218e71076e0a94424882b11460a0c741c00d002215a2738c4150826105c05d814f10de21c441e888b10e6211c4158011069a07fc6cf82ab046e22cc5ef8e6f809a09724e3c1e1138e2b7c53c8e3f9c7e28ae1bb837514562bea71fc5ef106e25dc458830507ba16bc1988afb01ae28aa4e3c1e1074a353c4e38e6f14da39f47388e85060a0f7471f87e5130a260c4588bc90662162441b4e3f860a0f740cd83b3119a22c471f83309ce339f453685b91d063a1451689b9060a0f747438e710fc53a1e18283dd0ea21d541668ad915ae0ec434e86fb119a22c445c899303ee1aec56a4e839cfa29b451689b913ea16e47418e8586ea31b2741c30507ba39fc5f88e71930a260c4588bc9119637746cf8837076617d4738886b108139fe18283dd108e21344388e7f106e17d42fb88411d03367c1528b93972622b273fc30512ee25c445888c91ce20eca73eca6d060a0f7456d8377106a2b5473d896112be232c5d183b10fc61c6c13d874918c21cbc56c4e7b95b629b451789bb0f5e1b9c37685b30ae62b5c52a8e798d2a300c61c8e57182a042c08389590ece00740224e6f8b720c141ee85ef106e25dc4b888b111922e8c1d983b10fc61f9416686310c5e2cdc2d88e6f142a277c4238871185e39c2737c9770b720f7473c83691cdd39e616688b1060a22e46cf83311ce207e42c0887111f2228473bc723050539d606c8334966f18bc3188627166e24ee2f7883712ee22c42dc83dd0b5e16c42b98a05147a297458a886d1ce20da449d4e71860a377419880d3029d271e1d281e11a9e104c4e38e71171a2a5a738c4131ce22e345324e719ce20dd4739c4131cdd39c62f7883712ee22c4209830507ba0cc406b8e6f97ee39b65c68a4c938f271c59b8a6c938f105420984170b72271c4fa89b9145a2a5c56d83771cd61ebc2d986ed0ae6295472b8ad69cd70ddc18283dd12c2257c5e48c09119620dc6d788b91bba0cc428681f901a6160c42088451046220c435889b0d1e053c14183b6938f104c20683a51cce0d9c1bb8375153e271c52e4e698ae618b2733c5ef106e25dc4588413081a0c141ee83a50662035c2d78a9f0c5329741c589c683c307843148a8d17a2324453f4bd1950639945e88a8a9ccb16bc5414e638dfa305247ac8f516291bd63438685103d18a60f086290dea2b7272cc6bb18c31a5434b8ad712331d2c56c4637905a246431b46f5945e26ec63046298c521bd472c85b114bd39862b08563103d396e0f5829a9cb316bc5fb8af8948f22ec4c183510fca03e45e246f58c52078437a87c5148d1bd637a8a47948e274c6304e57821a300a725c573194209242d6864b1979328612484bf1979271e4e58573021a328237ac6f5138d38c604e80a104c932861af85a916770c7418f84b113d10b1e16382d104bd2ce61668b34938f16bc4e58a3f18c121961a88d6710ca03fa49dc62d153d1bd637a893b06d21f543e9840300c2396237ac93b0dea271c59c86310c5e1f7c18287d50fa639841eb840300c222b459d8b29119226444cc83b307620b3442388671cb60d4405a85b101fd2ce63ea87d307ae100c03088b9167622b45d18d971cad271e0fb82010faa1f4c2018061167600e459c89be8deb1bd471887e3163a328472d46f592760c140fb82011cc61f8c58e840d1942392c3d986e7071a1f543e98e61080622cc59d8b49007226fc35f86f50f4a1a5c4e1835d138e089464f4e63860a26144588e618faa1f4c1eb840300c20cc459d80d71cbf2fdc4cf4e5d832e0d4272dc7d50fa6100c72ccb3b1caf2e344d54e5580c2) (ReplayFast.packedGroup 6 0xf742f788370b5e25dc4b88acf1392281451e88b111c62e8c315855f11720cc43f085bf11f207e4069852708f62c5a000c00114f228ac4e34c6d832e02d40a749c7938e0004562856d14f20c140f083dd18da25dc458833113262ba40668879158931b65628a790ada002c57d83dd106e31b44598b3f158a17842c9848b13fe3034574882f15e1380e34086eb0d6531b62f08bee80172b1418283dd106a2ba474b83dd106a2ba40058ac497df0c147014915816202cc1db8903059638ba000c9c70b720e940f08d4f000229b455c856d122a31b451689b913ea0c141ee8b3915b63a044bb8971116223245d1833107661f8c3f28bf102d602c4743819b17dd3a0618283dd106e143474085f902de05dc1d983311162233248ac91518db0ddc1ba8c6d15b524562098a9716722e3456d45f98bf220ac48a4b3995720c141ee883515aa2ce474bc97711620cc471dc0cd10f12ce655c83dd106a2b54005c8370bc227fa000c9c70b7207841d28d4f0002002c5348b3906ce38ec3f28983179220dc2f08deb1d2b0d9c534856d1346285c6e78379149233ec349864f0c9610a400f801b1d2300744874e3b86ce19846f5c7b514e919866e783790cc2292259cc9a1142a0c141ee8dd316721f944c2898311622f2446588b9066220dc1d983b10542075c05885f1108a21244158887114621c4103814f0e6e01fc1414b399ba6277c50a830507ba18c43178e9112ee25c445888c917460cc41d983b10fc602c46f54873860a25844af8c0911962e8c45c83b10fc60abc59c400b874a353c71d800b06ce0da41bb837510e61f944c18bc9106e17843da8e9284a707d404982529d272a7c52e8a3f139615b467d86930c9e192c21489629c6b007449f48738f6a1c8e54f866114b9002e71d856d0b720c141ee8dd317e6388c4bb8971116223245d18b8f1172367c198899307660ec43f187e503f202c41668631029e21bc438885f11420374141874b0e4623e4439800b1d1e28c45c08a349c470c141ee88370bc23a443f28e231309374e18283dd1c692fce2dc830507ba2fcc4bb8971116223245d18b8f1172367c19883b307621f8c3f281f901620b34318814f10de21c442f88a101ba0a0c39188f910e6002c74785b514792fce18283dd106e17842f88e8117e63a443f28985130622c44658b8f0662264c1d9882b019a02c443080dd0b6a374a748c65d106d38ee73c8e9106d238ea748c30507ba2e345498e911c6b35ac4bb89711162232471a4e91944a26c42dc830507ba3a443f28985130622c46658bc911960d4441b83b3032e17c47424e9193da28944d885b9060a3a345e48573148d3a3e3178631060a0f74746897712e222c44648ba306620ecc1d887e3019e37aa746c62f0c620c141ee88370be23a044108849162a251474687e3130a260c45888cb1d0a0eca746c30507ba1d4416683b10e8a233445889929d030c147404de59bca037273cca25136226cc51385b907ba2b041bb8835157639cc3d785b50dce1bb452885731cf22af2739c30507ba25844af8bc91812232c5d188371ad60ecc3f285f10c623a12000c9c7082600045328e731d132e3453a4e7394d239c62098a65081a2e162da89a3074a29241c58b3b821a2dd459d835e8003271c1d281e11a9e00041b387b517091ece38287b2970b07841d28d4f138e00041ba837706ce104c2068ac1153e29743308b8512e22e8c3f08981930215b454f89cb0d25394e17e879493031d244e58cfb021a2dd41b1835f0f4a0c7418f8981008e2bcc25e8c078e962bb25c2cac108262a7c52e856d1396103441b85e10d2522d63f0834d0e922bb437e869d0f1a1b7c39782d705fa092414d4693821a0d7c5ba8363063a0c7c2c9847d008d19863138cfa8003104c0ee8001171a2872000c1dd082a104c20b85b9060a0f7400088b1171e22e46cf8331132607e40668e731ac2048c744856d0b2e178441b897112f623245d189210556197c33187e10a422c54745874b1ca50aae4f38e7113f100062dc88cd12ee26145c28837116622b445a85e10cba19845ef88690d260004155803d007627b4094802b819a288a000c02d0056000409442ab8fc2104c1554693980e104c34987e1055716e4155834d1d172e346068a9a8cbf105420b830507ba18bc32f4e8995262aec738c38d1b1938be38f82828557105420b8847162a21c4155469397ee276a155c8370be20f746b58415082e0c14410884303fe0a943a182ab076e053c05d800d001e220c34986c50d92097a5caca931cd229425c2c977106e17841ee8305171e0cc45ca80cd144627b20eec41303ba25dc4188b85147a289450e87af0b6a15b43768a111cae28d25c2c3dd060a07744bb88b10662033445c81f903ee264c6cf8b8f12f624844b88ba3119220c420a8413082e16e46e987af0b6a12bc376805b0be603440b8816b076e2c944f689db13ce27f42b68e56964b2e14331852116492e1641887af0dce16d4313862f010a2144451882305061a3c47c855d1c5e2e1467d8cf714b12e1654c8b85153538be549862d14a1374e5608ae50ada21e625185988a8f043409d44af92ee20c420987af0b6a1bb425789ed13b6279c71789fc895f0f744bb88b1117207e418283311b3e2e3c4bd892112e22e8c4648415082e12bc2f8865d1d0a208442087e1076e)) (q (ReplayFast.packedGroup 6 0x14f448a470595062a0431587e5081a365c53d8a8b074a16d459d8a4a824700045478a6302461c143d9c98519961eca630c3df054a0ec25afc417082a2c523d9c7b506ce0e3453d84131b9a08b46068a868e0b00040f083a51a9e2a3c0918a830e0a17c42f9865d1b2e1f947028a7b082e10543d98a851432278c4d2874318c11c165e88a7f0e0a25dc6658b5f16ef365c5bb4b5f8c4e2d7c3da80f906ce0e3453d888f861637e2382ca1913c626943e883df07c21c146cb87e51c0a29ec20b8415111e31864108b150df60d3454347058e0a2c745bbcb8d14f5048e0008bd114fe048c4c2883116ed317e2da8a4a96ef2a2c5418a63074a2cb43d785b506ce373c5258a4719f610a4215864b1229048e0008a8b03c20e946a78a8f150616d40914a2b8e0e1aea091ca8b17a229fc2b683a51496048c5e48a2b1b2e1f9453d840d16770e2c523c9a7167528ae3138cfb14f6373c1858413148d048e5258bd114fe15b44d38a830246178432e8d970fca29ec2068c5e8247292c5458bd114fe286c4d387d107ae28ac6cb87e514f610341c5810d02460c741af4b2d8dce1bbc3768a8516ee2a1a515ca4b14c6189c67d8a7b1b9e0c2c2098cf7150e266e376822d165a1eba382c7d107be0f8438249159436006c00f801d12491c1654185730c5e18c450c89e3134a1d2448a8b1510421d0439e8a8515121c1434b899b0f5124563a487550ea22a1c544869d0df63052447c7410f662a12091c10d071611942318363038a0b5c725824e800307840008123111d230e3d786e70dda2454578488f94f228ac53c888f1b6e20dc4bb88b113262ba44618c0f15f5230e562856b0015223e71f8ade824700041d281e11a9e048c1b3888f14da28544ef8a6b0bca30ac41b840d082e104c20a897114ca238c5d188c314d237ac4d1836706f22e1452448c38c561f842af85b10b7e149c2d7884d11860df2447c123000207841b4837706ea223c6308d5c9b3f2f2441b4c61874a353c6158c61159d223e091837506ee0da44478d5d952e2b6c6f48a54911f048c1b387b5111d318654a8de914a5223e091836706d20ddc1ba81e10002223c20683a513962a7c52e8b858ad604341b1835f063a0c7c72189e8911f0e946a787b50a011c862f78d5c8a03105420b830515822b3c6e38a05147a157c315883712ee25c44bd88f911c62e8c49085bf0b821f84293872108f6051c416884711ee21ec27181c10a02198a091c00103c20e946a7812314da29ac615840d0826299474485bb94da16bc5c28a688247000418281e107ba0e946a78123158e223c63088ad176a23245d1897d07661f942dd883698c3223c5c789931c8d311e41b85e114452e3e563830507ba0e946a78adb106a2b546cf8b8f106e311c45688c91bc52e3e4bb897110622e8c3d787e30dce1bb43a48c61171d311e1ee83050662033445c81f7106e17846fd87af0dce311c2cb4dfb92c2257c4658de397460ecc2dd87e49b3f2b6c1828ab90bd2157c41b897712e220c447c8ba30f5e19fc3f186e70dda1d245c7cc1515ad223e1d28d4f08262a5c5c6865f958e0f7456d883515aa197c4478bb512d61ebc37386ed16ee2b5a447c3dd15b620d456a8ac70cbe22e40fb888f12ee20c43d786e70dda2b5c48ac4a318c5223e1ee88b903f207dc18283311b3e2b6c41a8ad5158e105420b8a2d137227d441b850d0bda20844248b15114625143198b8f122a223c7138744971f25844c187af0fc21b9c72c49159196245232fcadb08262a5c206830507ba2ae42f4883712ee22c441883310f5e035c3768a5515ae0e2c0868c3f1cad048e00083a503c2353c32f81231ba630ac4da89f1145239cc1558acf171e22b45da8ba312fa3a343f24b8f985628a44f889b51ba6197c18283dd1172367c0fc8bf714a63a3c3f2898513062f2446588371c460ecc1d8850d0aba212474288f9114601fc71742ab87ba20d43d78ac90dce1bb470b8aca8247104c7368123176a25f441b85e51bc5048e73684150826105c18283dd171e22e46cf8331132607e473f85e50c5620dc4bb897112f6238c5d189211bf6033c09182ab0cc6028c2908b151d16207c2b28e089bf7264c6fd4e7f8826378a736c4130cbe0c141ee80d10bca20dc4bb88b110620cc44c980cd02e22b94592c4a3095f15ac2cc41718f5e16d4376856b10f2295c54c8e5715c1034620a8413082e15f418283dd136a27c45148acf106a39b44bb897112f622c441888c91746248445c8d9f06621ebc0fb81f9095e1bb402d85f302e203440b58b25076d39b62098a95136e103441b85e10b6a294c2b58c5f87161a4a32fc30507ba197c61589b513e228a455b85ef106e25c44648ba307621f8c3f28bf1059a18c473f4c2b8bca18ac41b8c2b0fc9305e2f7883712e22e8c2d78c5f0fc9197e20989c70cbe2adc54985e5106e25dc45889930f662aea32fc4150826105c18283dd0bde20dc4bb897112f622c44718ba312422e3c45c8ddd1b3e0cc44c981f901a6035c32f862b0abe1f842df88f90a4e1c8423d8e81182e39b2740c4e311ee017c4ea8012982f015c2808663038221dc42689e713f20e446c6465f81ae17bc41b8971119227c4514865f1bf5271e1ee89c7156e2b042f2862b106a20dc55d897712e220c45d187af0fc21b9c3768749182d271e20a8417060a) (q (ReplayFast.packedGroup 6 0x1f145418a63074a2cb402e895f16522e8c3f1895d14f6373c6e6822d148d25763a4895d150e1d2c5448be71a06169c25884b5022604544928915048a0bdc214829505d12cb653186ed148f2a1c67b8be68e0b01643e283a50fca26144188b2d00bb2a2c5418a630f5e16bc1b38dcf06f62cec53f405995162a0c53183a5081a104c53d80590c4e18ac5408573148e01744b38b490e0a317a4aeca1b0dfa2572523ca1b14c61b9c3768a8712bb12e44ae8ca90b5a044c4924059882629ec20687c514c60e94596805d12be2e8c02c87e080bb2a2c02e87ae80b3104c53d840d15160e9402c805d86ce0dec5258a8b150616bc5238a7e80b3104c53d8415082e10345458a1913c62a0c3d7896717be16d4525838b00b21d4c4268839114a013402e8ce584c6098415382ec80bb292c53d8225021a0d8a02cca4b082629ec20a84171432278c4d28a871ba621344288839114a222c0268e0b05da016402e8ce49ba71bf43a48a1b134e14743a78a890d3a1b7c6d28249049612cc4ee8cbd063e33726dbc6971601339620a8417105a37bc4a7873f0ead2cb65458a8314c62cb45f34c89801637a45464be78b5e29fa382c5730c4e286c4d383a5081a104c3ef8a7b0716043438285ad06c62a1c2548be6966f1a3411486cc8f671a7437b87b30e5d002e00080d114f22cdc005881515f5305e672866297e715b44ff4b8f8d1e1d125c2c1b911872484331400b87ba2b7c1bb88350b5e2ba4562800b106e25dc458883116d207dc461400b95be0ddc2d78ac51b6e15b40054b398b5e2b1259bc0d11bd22bf2589c4a313d315ac2c949c7815e03fa4d1c2011bda0cca4c0c4a30b321e8c35f493b8ada18142cb40d18002205406841df83be38ba439cb13106d19861ba8c888cbf2c4c19843918722339a32ec79b0d6518761d087008a0323ac25642ab99f6297a0b8c53709f5048e71185d681a31f1430e80d114ea2b6c0b8837506d22a7c1558ac102462b3c2808c2a82472b6c2f7883712e22e8c46483dd0f8a0c1409187e50fc60ecc1d88bf10c4e18c4166893a8247048c56d42ab81a229d430e817106d22a7c1ba8a5d06ce272c56d87c5074a19741558ace8cbb034453a861d02e20da41ba83670cba260c5e488370bc23a4a32ec0d114ea18740b8836906ea1c8c54f8a5d06ce1f143f287e1081a26022ddce3915d905c656d8a7507ba1f14182865d02e22b0460b85ef106e25c44648ba307660ec43f185bb0fc9197651e8a0513922b6c53a83dd0f8a0c145f98acf1b8e18ac615883712ee25c445888e317462da419889930fc207e40668ae510f2157444185bf0b8211ec293814b103e2d7a0eec0cd1649034630e83dd0f8a03444fa89b9145a29b41bb883515aa19742dc81dd157239ec73e8417082a39aa32ec7c50cbe2e3a0eec57d06ee15b459c40d181a20ddc0ee89e88b770b3459b41dd81a20de41bb8a491346373c1b3861d0f8a0e940ee8a6b055730ac2068b8483bb15f41bb81dd13062f2441b85e11d2907762b683770cc20de452489a31b9e0d9c3e287e50fc210343a487ad1c5a043467d869314e20d7c2e5874b0f4a1cb453940d18c3a16bc0688985116220c45b487af03ee1abc37381dd14d22ea453741dd8c3a03444c18bc9106e16bc3e281dd02e239e439041dd8c3a03444c18bc9106e17944c2883117e60aaa068c61d0f8a03440ee8a6b0c5630ac6cb840d0b7629920eec5af14d2277c4d08a150f8a15b473887e30fca2fc4313863103ba16d43d7865d149218b467b883714ca29c44bb86c71bf907763e28dd307ba25845e488370be221ca068c61d0b5e1f140688171185639e455b41718f8a271c73381dc81a318743e281710c562fcc06882ab136a28a47394bf38afa1f140ee8dd30afa1f140ee8bf282e315f41ee88350f8a0c146cb87e503ba03442f2883712ee22c44188331019a05c230ec0010c3a37aa5bbc6bf12ca1cca3d9c9650d7518763d98df900022ddc4c2883113d20ddc2d7861c9bf3000470b8b768bcf179c6fc4b8997121b2a70bce1b0f6626144188de914ee0ddc3d786e70dde1bb45738e1715dd38b63e28e2c9c371ecc4c288310ada37a453b8af906ee386a5cdc59313fe122c5cd8ae49cb303e45c547b38f6637a456e4e47863a390e35287a89c7f0c745a94df9828e1702282c5c10a0a171a3d9c7b31bd22be23d9c7c51bf2365c3d98de9154216d452f838b19f6297c3e28d971542273c3f2840d074a2e1452f87c51b2e2a8452189cf0fc21d243f2840d074a15b408686930e0a0d7c2e58aef0f4a1cb43a58af49c4706bc2ee487b8382211c43d4e09848a0d72702c17d018203ca6fcc00116ee16d431387b31bd229dc52f837719f633dc5508aef08261bb411687af165637326afc3051abd1ece00087b31bd7203c56e4de9901e00026f1c6f7182930fe0868c3f0c5918a63a486289abf0f6c6af47b38f6600025e8c5af15251ece5e887b29abb16bc51e4bd18b5e2dde4078af893d316bc53447b3901e2b0a091c40d074a048a382c573021a0d7c1b18d0d063e092c4f48e4b097a2ef2314c27b0e5d07862d78e6914b9048e2d7862880030e940f08d4f00022a3c53181230e0a1ecc5418a810c562dda382ca8317a229fc53183a515161c144c28831165a1ebc2da83671b9e2cee5258a4719f604345ba84290856) (ReplayFast.packedGroup 6 0x240448185c10b8a11ec38e86330a0e23ca70cc69d1c91382e34383071205381e020882117c537d61ca88ae9bc720045fb4cdb900e35b2638c1ab022d2f8e29481a116292f861a882cf06a52eae067830906612e6e2cb8599031a2f825b1cdbf16c52e0e02784d2916b1bbc3d745f5893e27a21d3c01d003e0112005c001074a002c3e688b510320f74209840d074e2e0c41a85f5153d2e0e1d38001074a002c3e688b510320f74209840d153217d62fa8be319b517d61d3800b000217d45cd43a780020e9400587cd116a2064209840d074e2e0c54f8be314b92e0e1d3800b06ee000440c80ab0f8a156c3838de312ee25c44188ba30f5e1bb45c181cf0cf6189c6fa87e0970701445c18a5896bf073c09f498d8e0e2ea21d3c00100162064055811900a20e9c2d989cb131928ae319834c874f002c00088190156046402883a7136626365d58000916b2d7c00583dd082610340008a2b0bea22d441a8c70916b20644c645f587ba104c3e28305074a16cc33089c9140a28f454f8ae5115a2ed440c8ba312fa156c41b8dad0bc217d42fb87430ce637bc31388b494572d7c209840d0002381c5158c71903231c2515c37700160f743e283051bc625dc4588b690662160447c867f03ee28aa6f1c001103202ac2ad88370bc219f40e7899f1bc5381e5af800b000204642d989cb147e378e0288baa99b7297452b883586ee20d2644c75b0dbd2eae40c80ab0f8a156c38384d709421e2c3ca874905fa01c40e6867d0cf617843138cdb106d2d7e000881900160f74209840d16be2e6c4c68de3106a31c25cdc001103202ac00583dd02320dd40288c890ab62e6c5d585e112ee20da644cac1106a2aea5d5c375116220c44c98ae50f5e1b9c37684d509722b825cdc55b06ea20643e286730c4e2eac45988ad176a2cfc5d1896b0fc21d243c586e70dfa1ebc576856b17352eae1ba802a96bf000440c8413081a2d7c5d58c8898e32a7c6388a5c9bc70d9c1bb8465039e2972015c30507ba00ac198459d806a00e42ce4c899bc62a4a5d5c7070ab6206405583a7006601440e787950cfa0bf4308860d00e12d7e000881901560464028800b17562ed44be88370bc22d7a629c55318a52f4e37687ae96bf2064055855b0e0e135433e87950f162d7c29f81c905ee0bf400e821c9757000440c80ab023201441ba800b16d207dc40c855b0e0e13545afce390f2a1e2c35d82f70a7e1a5c3bc400b8002002c409c81318011ece1998bab1c05002e3e283050002002c3d989cb147e2be44068e2f07ae101430985590ce619f4313845b039e1e4452e874917a619823d9c413081a0e943d985b316be2a8452f881917c7073c1c584690576102c0c6855b0cf92e1e2ac867c96bf203405585b308262f8c3098405006600d44d5899f039e0e2c09f4a4388b619f24c6ca9918e2295a3d9c413081a38bc2d98e068deb16cc52b45058abe1702005c00b139628fc57c8c7f1581077605f80f2801700040058b870c4e0ddc282883511b62b9c71e8377060a258460481dd066114161bb8413081a0c141eb85050f66263410086ef0f5e25844b38c0917be0ccc71883d91c0e033c1828c09066603346fc8ad10c662d7c37a8e18931b0f5c1ec8a4315ce2634703400b8002002c52088db1449273e4b087ae8017000400589cf170f322456149cf8826103400083a5170e236c4e78aa11032388c52f81cf071611a415d840b0c22382a711c377106a2b9c521898d8232263246dc80d11b52e1e209840d170e0f64703caa114be20646384b8782320ddc41a83d914862b9c4c6c051074d1f5e17e8790874f156c5c3400b86ee104c20683d70a0a1ecc00588310f5e1b9c37686ef1c46289c1d38abd0232156c0288b828f6727341ec89b08a0b28244f683d9901a26321d3cac314a22a4c4068c7080171f144c287e10e920f5c1bb841300161ebc37386ed0dde388c5618abd15762034703400b8f8a26143f08911074e0ea41ec83db082a105c182896112be302400587b316be37bc416894f0a0a1e6c2b38565103e07e44298e1d0eae136c28685c28f671f144c287e10e9224441d483d70ea61d3c29385c70b8615742f087b3019a165c5618abd157e203434e87d68f670f5c1bb8305066608047118abd157e1ecc55d4e239c5e3952005c3d71cce38b47338e2312c230241eb8377060a0ccc1008c9915a2002c5734e2d819a38b2733cac3156e374e4068dd29cab2bbc7108ae69c5f20343ea4e2d9c4637e464c8ad09c47183c2fd8ad0969f2d3c19842a183ae0a841414e1b8b66292270bc6391cd107660ec82069c1715ac3494e0981a6208a6fec7c5119a26146fe4b8d902e2e326fec3b10e361f8a51bc38b146d37e62b685fb0b2d2fce40b8e5517e537b63228641197937ae01d803f13f208041304de99c6208045184de394a231c60e7838b08c92fce4ad869718e102ae0558bf28ccf00d401c89b30c1e1672055c0a70156199c33e4dd38bfe1f4a638c03700721afa5f9c0a7015619ea4dbcc71002a26dc2ff857317e617640e481629913289c4d9895a8587099413082c305d92fce2ff86390ced2cee18283db1ce92cb634a8de2948f073c663495d8c1e2c4a005c5fb17e50006000881500151c162f9805d87c21f4202cc31d1c11002e644800b151e2a0c02c87050c4e18ac54085731516))))) (q (q (q (ReplayFast.packedGroup 6 0x26cc2d9899f0716151a40bc42d0fe5202e1878563120520263dd89548f6f17a43de87d08f6b0f5c1e7459d8bde20da23dc80918010c9614b83d4859b14a43654099852e10e41ea406783fe21fa01cc9770fa100de3f28bf10c6d00a600b801500320b3401489cb006b006400a80170066248c2d889bb0e1e302a019c3a119cd00a60338325006a00dc01489a707d60d0a014c9ab0132274c0338019002e0054019890f005200e44df40bd87ae17843e840af8e9e213201cc039006e02bc4e186950d7d02be1b680af0f5e259c5a480390032005c00a8037045a327c3da40af807200dc37386ed18c500a600c8017002a00a44a883f1002a005c00c86bd12a100a610086ef06da0c0c1d2899900521ee43d7896112be25ac4968c0917462ca43a18333065e0f943a08841108a21ac4738137015e035c067814d017a1e6c139c6b308e6124209bc41b06a2067c3f240af86da080418186ef0f5e2584604832f07ca0ccc1d2886b04e602bc058814c815f1ee41b687af12c21d0c014830318120cbc1f289990e82211442f895f1746259c5a48019002e005439b892719b20f5c1998b29064a00e401a8137137616bc01380dd016602bc481847b06a219fc470840d0e5a15b41e785d10b2904de4cf81cf103204da139c36d04020c0c37787af12c230243e7832e817b0c0c4c880291206382c342881b01f6033c05e40fd883603f41a84033807200cc00b803705fe16744dd87110ab609cc3c984d105ca1b6c12a459d8b6a267c388859c8f6b393449346bd901e1f52335c56d0b35199e31587c30fca17042068141079d046e1f4882b11a901a64078c5080cf019c034811b133e006400b8015127e254422b85af1376073c4088137806a00cc09b80390066156c4f084ce8b3b0e743db4457802e005400c82cc8237006400b8015127e254408d85b51ce5046e00a8017003216cc49f4069802a005c00c806712a202644e989ab00d226ec08d85b1059b009c0cbc56b16e1046e00a80170032019c4a8880b1cbd01a64d787c508260c2c0348017002a006473c89250cd6202c08d890311760d441a780f9044a1ed41cf890f16d608b448b411b802e005400c880b0236249c5f989bf0d0230344e1411b8d061a244df8b81138501a6333880b0032005c00a855f11c218e44db4067935e02644d582cd0236269c0338e711395019e4d580990236269c4e98d950f9a0c9401c80350032005c00a803700ce257c3d786e7068201a41c987a3121e1af437789be80d30c9401a8019002e005401b834116e20e544cb89b280cf1f14209830b17462ca46cb83510c4e03e42d3832500ce00d4034803718f20d041a18e7b08ae19da08dc9d30f8a104c1858999132200a41ee866b02360cc445688b117462ca446489771b1e365c5f883511ace0ecc6308837033e2134286816f1081046e1ee87c508260c2c4cc89910b3a20dc63e897712e2332c5d188c906a22fc41d980af0236065c432459d8032005c00a85e10b121674013466b806a00cc1b3836b16be267a166c09913a626bc3e289ab08260c2c4cc89910032005c00a89bb0cd6249461583dd11c2241c41b8c7d12ee25c44588ccb174623246b28bf107660ec41668573162a21b440b89cb1a560dac40a8e5e9a570cc41a8816b18d919ae19280350032005c00a80371ce20d0449f83950b6a248a04ccd2b0cd60262221c34108860d0a04cc80501321fca695c0991a55205e00c8017002a205a1f3c82b11aa0f9a73dc325006a00dc1a084590685241e2b9890698c7318c4e14e71864a00d401b8e708133026432b8431100a1fd204cc76b0ed2026273cc325006a00dc73ac401068539ce33389ba9b2b0c941b3836d1b2a269a738c397068139b61f583cc9ac71f1420b8d6296cf08fc2148362864b2d9c19288191375302e2ad8c0a9cab10646b387e2864b006400b8015064933664cc8019002e00a400a87490eb61f8c3f089170832381c3748c1e985b0a5c39749078032005c00a85e10bde241c0134325864a24fc3d388178b5e205a605c0390066135a5b3c019002e0054192893f0f4e00e401a80330b3226cc2d985af133e26ec2ad84cf039e04dc4f0c5a10cf51ede01980370f6d265e2d98922902f2dc401347b785fe09e23d9c76b06b310bc3f9432586b20c944cb89d2864b0c944d38315135e005400b801906b2278420089510f7e0f5c72a89b3102e26ec2f787d112e223245d1806900ce189418989ab0f4e365c68986270c5605042ec88e086b30c941cb89a6864b006400b801506b2254440583248f631a14343881a871b08043d94325802a005c00c835912a21ed43ea838d06490d6638783588cd7195c32a842f0131151e01a80330a8d0d6661687a519b226fc72a89b3007200cc00c8017002a134c26b87b10f6e12a425c891706b2035c1d0899e86b31a0472a89b306021e9c00c8017002a0e7c48782010dd60ccc5b388b112a625dc18d8359135e169c41b866b0bde26ea597c7430d0a1a1c5974817902e302a247c48f091a2cba735c88312e1399e29c85dc864b005c00a840107e20c9272ac7a716e13926077833e8813101c204807098671f543e986bb031a30ca71ecd070f4138b61008a78856f0f3c15b83d485930b240ed828081871ea406183210091388e3ce832e8a07140c24848f3945e007400d894a88f7) (ReplayFast.packedGroup 6 0xb7c14d4c2780c23494619439f873e309a786c02509e60a725bdc70316f53c2e08983649e131ddc3fc4ecb83563b2a783c6f30dbd3c16148872e9e071ba45434f01896a168a77fc6411dfb12d46814efb8e962a226fdc7111bf53be61b98a7a9def20646994ef5839e19ea779c7690fe13bc617e846a9ddf01843eb86149ddb01843c6878b05fa156430a84050fb53bae088808c9dd3260c58e4ee788260c2c1ab4ee5839219da771c00114f93b8633687909dbf08fc63a40b98172053276ec23d04e93b6e48189830fcd3b6629e83a09daf0af41e64ed59746238c3f287e10b7e0b4c2938c849da71cdc5444ed194fa0c2c53d44fb8a2613ea767caab0402299a766c06b0c493b2e06281629d9301843fa8e270fe13b1e030801b074d3b163908ab90bd22b1a761cc830bbe175c0c08ec18a32189275fc10b0b4d3af611f835c9d770b7c3974eb9887a39fa75bc6550ee31dc43f84e7f8ee61fca72dc061003a007c00d89509c57134c26a8515094d389e0d88b5a9c3b013c13c4dfb809e09da6fbc2e50155372608a85a6815701840554db180c2195c6e2801d00363644023804506c9002e193800a81a30c9c06844e58d4613924f9c31f13e5187e030817d00e1186e30d806d0c3d002e12b800a9b4f1f146fd4c618f7e318264ac02f192930ae3df8c2a81a31f7406841e18b6207826cbc7c11bed363601f8e1c89cb139473f487b813e21ea689c56f1b91343e4e08e2a8e0b1efc38246938ad61a4a2f3c7cb0bcd328e3e38e2698e315046d34c638d12328a242c7a3090928ae3e18a2a97c701045f14c558d4236c2608c7c51b2d2d9e3e28d128e4f1a943934a3f87122d9a281c4710a05077e15281de94670b7472d49e183ca2782517c0c518e114c6269853109ad289e030801d0036007c48b49dd98aa20ce030801b003e00744ee43a180c23042055c01d18c501860308a33106628fc6878a27015628bc1d088331b1a28fa419ceb700c228cc0558833145d3ade0308707146536360308d8d14653ad618583529d670e04216835c9d63104c6e64eaf8042084c6054ead86421ea2755c56b0f513a8e06783329d2f0c4c086838506c13a56086838b1bb503ce01080f299db0c4c6058e97004239ca66bc02302c532fe06b836b06613296317834c855b0ab4154825e973f079410f4a1f907201341314a1b904612ac3654a17821a3082509c0ef1445268e2b98b9e92ff08ec1ae4915804203da054c75d100a029e21387f2814b00840f18c0a81170094253408986060d4a030cc01147e02ac517806119ad021e1f887d880c71d546c782cf1d4d0186031895f16522584604808b0112021c4bf8915180228fc0558a2f014e02942d78061144e15ac6638cbf143e0c0c054839d1346285a054c0a9014e029409e813f01f2286c676835080c7022c044808712fe24546008a3f015628bc2da8a1300c616bc3d78cbf144d018e4bf8c01147e1a9c03186e70dde285c1ce8ea3194925fe6008a3f1d2a289c0558a2f014e02942da897e9d2b300474a4cd5804603ca600c81518010e861d08cd49d5333ac3f14ea39d46088a753c6810d993a9618d8d369d4702a4052827903c609da74aca3f1d2a02ae40c80aa9437033419880ef14353a862fb87d09bb70d7c6ed83629d3f0e2468c4b438af62d0a74ec21306853a6e3aa8d8e9d3313dc2eb4b098df22c2274bc341017e302a74ac5af145d3a4e0b083d299e31e941c4835e91fb23f42a44833906633c2747c0bf0b513a3624084a69d171de43c74e8982c21772743ccc30fc53a1607785969d031acc3ce83329cff126c396853f091139f62108e7b02fa2c8273dc381067d39e65488ab51a522aba739c36111c20d7a738c02301e9399e18a833d1cbf0fcc1fa80709c9b0c8419189529c9723fc4c44e238d361afa49ac5651269374625c8b8b1cc61b8c63581070d42011a2e3c5c70b7e06640b78dd09bdb01944588e230d6536862ad86729b2b090436f47fd88621fd21acc7fd0eee0d626c8ca1f003a006c00f89529a57203c682c2ff0f29338e18b8319137d336e2ad88190cf933664ce8a1110911d1602f89470e8932f63558e22994315b47338c8096c7284c00e801f0036248a00ac01516c5102600a840898ff00546f643a7802a0e9a5e6c015179930ce00a8c32973700545cd40c3802a030a349c0150d2531e600a8ca098c7005465e4c51802a392a047c015011d023600a808c808b00540224091802a0242023c015008d303600a8da08093005402449dd802a2772242c0150909186600a86188c2b005430a4c0b802a338a5f9c01518fd101600a8404970300546c84071802a01c25b8c18d03020f425b5c51109f105fe0bf8162937f00544df4b5f8f4616b24f0c2b50535274e0c381d09397203c5b649c386da0c0c68287ae937f1e9c6d0495b802a256a22bc22b058e1b3201ac1fd060e0cca014c38906c5006608a835e802f10b466d40158032005c00a8035005224fa01ac03508ad21ce4398b6893771a743b78c2c936f1fec3f949b38c6a1f924d7c11506c926ae1f280d5066d269e232878708c1267e3a58d269333154c3c549978bae15043964195832606543f249918ff21dec3fa496b8716241e0868be891c30b8c127487f839e1182436c22506c9205e18489028a8f1eec3e84197900a205a014c029032e)) (q (ReplayFast.packedGroup 6 0x3fe65d187e51f993fde0da81ad0bb53fd67f685969fe703445598ff195561cdc5574fef863a3f94078820f00e13fb60be81629fd700045594891860a22427f4c6890d993c8e7918a6c9fcf192c7f04fe59ec23f8e1c0833c9fc315cc7efc4c30b453f7657e8af51a3a2bba728ce5115b93f6e49c86b30e6e2a241008a729fb3373c3d7444d8f721f0457a444b889a112c3c84fd7872a39227eacaf315ca1cdc57c4c07980e2bca7e9cae30e962b827e8cafb1f9f3ef45624fcd9b322bf27e5cae7141229045778a7715422a340cec30303393f263e08d1c927324e4571868915c11eee3dc87bb15ed3f1e17c82be9f8b08ec0fa4fc38ae6175a7e0c07109de1cb27dfc06d00de102a77ac8191de92e863748ea717421eba7dec5af15bd3eee2d7863915bd3a662bc8e989f5f103c2088b149f3308ac3a686cc9ef319143208f73803a3e625c3c819170d3dbe21484689edb0bfc37f82769e9315b4650892f0bb93c9e7b683429e171d7c3b08ec69e13124c268850f09113b760388f611ecd379e1058edc9ba30a3c3994dc58a323d826d8c7a50681343610c86f90d75315610a8344895f03bc25749af828e379a419c4b91ef11fae171824c8dab195c36a47e98dfa37423bacdb915411b5632a80aa887f1a547a4431f863e0c744df43a7887e195c32a83a70fda1fa436a8db10f4a20ca36ac6570caa1b5412587750f4a0c747d686e48eeb092c1b289af0b42315236ac31f0036092c78543a7887e195432b83a702260c7c00d843d1e4d0e9e21f86550cae1b543f9843d0eea0e9c24288328dab10fc32a86570eee1fbc6e28db10eea26fa21fc43f0daa3eea21fc0211f2e1fac21e843f16bd1fae7cb831f0ff21b6c78546d58daa1fe47848f731a1a3eb42d68f6f0f4e011c1b246d5887a10fc3f5877516be1b54048869f1f5e0d6c37246d5874e1b527ddc7f50fe210fc7b98b5b0b553ee6086838b06c526de3b589b69f6f127434c86b8963f1c0c2598b1e9f6b2b0c7d9cd4915753ec6179826e9f5f007c25d8f6e9f5b12f40244f73822a3dca4d7c9af06ca3c2c7b98f7d1f4a01124d7c43f135d3eae6fb86e096131a545844fa98d421b943b2876700393e9e08a842b06c93e4e25f842b08523e4a7d2c4bd0dc93e8e21083ce9f432e2c7cfc1131ef93e767138e9e9f3710143ea4f998036007c4944f97822615dc2d64f9588560e84189838108523b1c1b04f93803a2d7a7c8c7650ece3b1a7c7c88710893e3639b8ae09f171d8c40287f69f1313dc7884f2f86260e0c68c4b5f897a12fc00d80488eeb0924350801d0eea360a36acf2f10661b545af4f8787fe07427c2c05109a93e0e18983831d793e060388f7f894a164a7bec6a10d3e0112605cc0b01ea01ac10f4f7b8e6e29da4eec6df049627727bcc7030dc53dde78e85969eeb084c1a04f738eea1ddc7634f7184361afa7b7cdc50aea16b2609cc130cc53db618c831712513dae398872d03e60a6a057c751015d3da664387f30ed23b1a7b3c0eb067d315e12183608a9f1ebc2d7836715aa153c5378371153219d61898e97021a383c66e8c3d0741153e1b3804f18ae073c0858d7501d63d9c17982f91d8e01c425a86410a9e133c28c86749ecf013c62b8107039e35d40758f69148e2a6407c87dd04de08947b3846107d63b9c5554f69842a082c03889130aaa12c424984ce9ecf013c62b810b148e0e8417184b50a9e110426a826b1be93d963d785af06da0de456a8a991c2e295a7b1c787057d3d861ff83fd00e13d7e112822d1d2e2a627adcf5b0bb13d762b68c811eb7175c0ac84ef00e13d663d1872c9eaf1f243e38aa68c2f1f543e98617081134763a58d1d193d3d56105833c9ea7084c35f4f51852a00727a7c7d908921f4a7a6c6750f0a19da7a5c3ef07da01c27a4c6f713b90fee3ec83f987f60fe40384f4789b62cd27a2c7d507f218627a1c42106b932163f18bf1190930ce1e48c329e831d7c3b0801a9e7f3cfc35186a5121d3cfe396873305c21d7c7484b9d8b7227bc5ce4f3d8f462c6a79dc0e30b2d3ce679c8a6f0dda2b8279cc6e90dde29c2733cae70dde29da030c0611ccd00560308014881301842044c7f80c231fa1d3c061074d2f360308bcc973701845cd4c7980c231e2628c06118a10076030801c8037018400d401f80c2007a6e2c0611b89186603086188c2b018430a4bf380c22fca4adc06112b510160308404970301845c0405180c201425adc06116b501c603080709e6f0ac41f34f358ac2158c58c4f33865e0ccc35981750a162112798c20305620cba797c0610156006c00f801d00921b8a796c0610c0e180c0384f2b857a088a794c38f1c1d38d6030801f1c69258e03086510ca6258a793c7f31bee0d92792c79d06a53c8e54b822d15ad397e0308e5e9e43018400a8e48941f03ac1ca8a0e9d23018400f8e909c4f01841b086e11c4e1b7a6b8c53b0ae6177c4d185d703023b2a499c8d30b4e15ac2bb80f491a702fc08b42a9836a35c20cec369045a1bac34082010d6624ac4998b65165222645da8ea70d9e0d3c1a9845704be0cbc199852b033a0aa40ba884d11a53c7e172824c9e3b0184306861100e13c6e6618ea69e33180c2ee4f179e2a15ec2bc89510f7224a278acf1315fa1ef45694f138f721f0c5684f118e661cb4170829a9e1f1cb439886a51867) (q (ReplayFast.packedGroup 6 0x322761ca9906da2a1221cc2910e6503265c080c8872f16bc53640c9872e402423f847d099215e40648ec30bbe108477a905281930e5c804847f08fa132421c80c90a32132c24081b51e9e3aec588875f003d3d3e0da864b1e9e007a21cc4390876007c32887690a8540263889008a0ab192c7634e8f836a3a3a825c6b50f51402682584a30192412c30290171e5a16441cb8519081a122c37384c30dfa108c212842107da0bf482a83a51f96402414887ed205540267ea8fcd1fb240244b08fdb925a3f6a82acf2d07da0c542258fd7056a0f4c2e69053945e16aa828c3210441413e326904d16b61fc2826c64d1aed112e18a844aa0970324824c70718cd0f160d88ec687770f141dd82bea08f2ac441b8a8aa07f0dc44cd50378f52364c18c808ca05f29e4547866114c1408e3008070a02f19347f043978e0e0e5a808c317063230327fbc18b031a0d0a79dc0951e753f961c190369b0f0b9c3f84d8586263f92469c385206d1fb6147801d0d4a361a1dec31320650e5e1cb80c90a32130c7f081b50b96192c1de801f1d8e2dd425347139d7611021cbcd8501921fb446986050b2217ec28c84950e26405c67183971f873d8419f4d859fc2032446985fb0c0a1fb43138f2d0b2215b428c840d0dce36141b384950e22405c7b08975068a083c6064b3185ce2cc279dc09708811fb606488d30c0a3f8426486510fde1fb40da8b311b83396c00f801d00363702747c095035a24bc2ef48d38192320c2648c67004615e44698e8f0bbe06d480f82e705b233f2747c0c90a32132c63384c919063a3c79d81b5203e1c3c7a7c627081a1b9c31c86250316061c7ea8d8506ce1c4409f84291b793cee0648c670af23f7a747c02311a615e42ef81b50fda1fbc3288b31003d234e0c081ad02c5032638380c88897397c1a140c99fee40442259023019215b47e184951e9e3032064cff7202215b422580c91f8610cc74784c31e76165c4698b74a047112c0648fc31d322d0c805c045009216aa7fbc44b01923f0c6418ff71d123a347478f0f0a82007c01380910e1e38d431c85af11e53c3e39687310f460f242ee4e8f85ce2c440474e8d8bae176c3d183c90e65112e064844b0d6a3aec7e18e8d036a4072746c0c908961ad475d8fc31d32130c3858d89008a16aa6c4c57b1b12006a385c1ad011a15ec2ec444b9f860324225901113ca1c2c7e180c9089640448174c7180923b1c4d149e58ada402c2ec470b9f860324225856d05ce2c4404784c31d1d112e6418ff7077a0f1c81185d718e21504746806f1e1d0f1e64189e5003e177425387a300de3c421dec2e71b963c3a064c44b01921ad41de856d1e920f1c3d443bd88961c2c7e1844b0d6e03241de903f0ae6404c31c864b003e006c820c93f004e16bc4a55013968640e42eb43bd812e0b7c16c9013125e3a242ee808f077a056424d90409e9f006c29c8e898af63a22064cf4f01913a3e7478a229b472bec81a87ae802b0c4c1c0801506790326225870b01912e9657a8aa115de34a453b40c98192411c2258fc3081a412482586271b461b9c38486f30c722e940008a3b14f9412e7e1844b0192411c81f844120261adc2618497181a16a418c80bf0885412681f844120263f7a73ccaad1cf2299a823d03f1f863f84214901d8ae64072064c44b1f861ad42b980c8a08b3d841a140c98c9a0322821cab115160c141d95041857e01c281fc095125e3fda81dc47d1aed14be0008ab481931ea42ec85d7019240e2225c44b0a5e3f0c7a48161078e40ea81ec74b0fcd40ee2b687a90902303281cc92f08fe024281bc31306813b3e7678a7c9df73bec543503595460db45475033870225ba818c36d0ee940be2b6901ca05b169c6818ec7022612ec02450299f1a2baa805d0150b2d3ffe57a874b15dd14be2258f49035a4054297444b8896320c7ff8fc3205215e4805502b84420afa814cc83204f15cc2ee902182c230327ffcfc308963ffc387902119063fdc20684210dce409c313864b003638d46c88d850e220dc4748502799062d0c2eb8579204b37044a8502199063fdc81290209fff112c6418fc3202617740b083c7011e12043d44d85889a3f343f2898510621ebc7ea444b9f86112c6418ff71ffe27948118d849fff320c7ff50258ca2175c811c5790af60242810c01f0036370472d49e5803e006c4f284a6a03f192c00f501d8c96007c00d8c0ca03705fc3ec5019a0321f143e08aaea0332ad43e48af68897320c7e190130896177280ac0c11fd9368e6d18ab30f922bd2225c0930996404c16c82e70992130c3c884290896114c80a85a8a02f3f340008ff314f940560628a2f1fda04fa809c5790af6023a806cac3200716bc56e4ff59ff62aea7f3c20f057d3f0e7fa8fc31fce40448064ff59fce3f0c8088ff500392e9680187e5174a401a808c1b5035a3202807c5b514c13fd67fa86a51d753fd60498fc30ada00847fa8f489f871c1c7e15001852607d27e1d0011fce320c7e181b5201b108c00e500b8fb20ef42ee500994de2b845718a99133e330c694444d8f761132800c7072001401e0008fd9156140166a787c515653aee1738ebaa00729e457d8a8f06ee29e45788afb13362a8a800c025094e320c7fb806d0042058c7ffc5730bb911362268afc9ffb20643c84ffb8b5e2b527ddcfbb1589) (ReplayFast.packedGroup 6 0x113431388191d4a3f548459031150a3b4c546426b851209ac15f44c98d6e009411084930991348e144901e921f080453a46b78d6e126c264c64b00e2007c1448f6285e307b423f85790bba048c0ac80c905e20c5424980711cbe0f3414482b30ba6007a178c1ed08fe15e42ee812305e2056426484930e2201c47a580250442243c00f8925851241fa487c5410fad174e29985410f210bc60ac85790d6e126c038864b003e0a2417882bf0782412a261c5790246265c1fcd05b003d0efe2268fdc86973b4c54241f3864626fa0f6c70f0e22130c06483c703da07cc1e187070ae60d2c37383be87871c9c2e9851e877f0f5c1df87a507863a2449f8925008e0114487891306ca08044e1895287871e942e98d22877f0f0c28883f9077e1d746a0872e877f0f0c2e98627077e0f546a0c29107de01c2261c1ed078e032430f87110985187e1908d40898715cc1e380c909861e9481083ce89871c1c26181f303da15cc1e3834b01921b9c3ec861f0eba2d5e40287f28c3f189c30f8c8320da165a35ac1cd19b5187e74481230e5a3cfc49f8925125225443a49060877f0c8c18d83bf127e24a44a88dcf0e5e1ee481243c38bba0f0c399451f8642187a0f9c71103e607b41e385731eb60a4406483ed079a2094804877d057d07ce1e381ed0ae63d6c1488b43019207cc1e6832106c7012402285ac83e707b41e3857316ae2e9a0f7c23905d107b60f68087078d07b638890170d6a0d2c1e38573213a147c09183630642032437381ef079a07b44b281f3200107be28f85dd07863f3422681230642189c01087a903de192c00e82f705d21d247ea87e1130a20c47ec8cef06ce36e284ec3c706c60c842b980c9122e0a341f683cca1371dac402905ca117422c677506f958a404e2d98a60a003192c80049178bae1764288815900e11ad61e385730d6a3ab41b1c6fd0ae60f1c1a580c90dce404c313851f1d1224fc4928917124e0d8c32689290e961f046774363808a011c1b3836d06c6254a830c7b906ee33ba824c53d0a821b92135c26b05d141063138cee9a97418453b461f85320f521a5c3c701920c5430f834b0a3216447968e5f1a96112a81cc31507d63f5a812c74919dd0d2e1e3861f0ada03241a5859701e203a4251849f062a397c03883cd051a0a44812461fa0921c3c1e380c90c3e3a2418a9039208215cc2eb81230c9600741498e6ca003400400e5039878e0324837861f862a14446418e5f0d6e0f3466f844b02c2187c148828d20710f1e38783c6a133092c1ae4f498ada06bc7a4892f012a405284bcd4f0fa14256671833ca127042476343c78e0e0f1a848cd29211f330c58e508d834218da845d0570e96422655e90878b5e2b5a842c0ab1d8e0d8a837c57320dd03160628044a10700045544bbd8ae62ef24cbc4f5132d4206145907f85de0afa014c045008e00a283ec2bb08153dde03880f11eed41ee31c8d76a0f306640a75077876e0ecc165828293cb1efc4f250758eba1fda122c7a7048a0d92839c92f127619443fb507186162a7a5a7cb4f0f5d41be31c85d6a0d302fc022505b8e5a0b84399505986da0de45264f0b95562c7454c4dcb955a304454d4d91873a04ea65dc215067924ee29d892e878f2e042b9893b0192122c3739017078e146463385911e5a416c261871105fa1bf45a88f61197636443bd846718ba06a42d54d9196a20574700808d063204440654cbb8a323d846338f2d05fa416c49d80c919761dec2338463072a274a65dc51918ce3cb42c88cbb0b963f7a65dcdcb0e6232ec4f09044878f405c49d848b0dce0f1c09184ef19061c4437e8d910efa1ca47a08b511e16165a7a0c1c919b53c2e07880e91ec201c47f3808c9b2324ec1e381230dfa13bc3888c83202e122c373815d1902165c31f8b5101e203a482c4b5180022ac45558a671d9e29f4556837716a10f1e38883c693cb0f741db43c7a02e24ec06486e720d21d243b08f410ebe37dc785801d1ee6243c49f83c7200a27943138cef06ce0dc41b18d90a0d324ec26190690b2e06bc27a905f20db16a405f8c0ca0bf1a947a8cf510e5d37463528dd082bb054c0ae9059a0b201c25a8c7af16a2380a0d7c5d7035e177282cce0101193b4651d8ed0927715cc49d4db986be0d7402282451d8d24ee6dc905f20b2130c49d506b9f762bea49dd05f20d63d2449d81af835e4052835d05f20d136e67f086391b71401e0e78cda9fe7330c3f34f2185ee3ff26dccfe10c4e405c80c80c90dce132c26186fd0e223fcc833906b093e3f347ea8db9200e1ebc07783671e4225d409d8317008941ae31390672032319c2538c831f9a01b42ee8fd51b72366c76587af01820d9c09d4ff38c4e3f348368fd51fe641aa836c64b0c9e16a44f98ec700b23032835d01906ce1ebc4af8ba30fc20e0477d5069894e320c2ee806d1d9616a2833cfcd20323f546dc8dbd0f5d418e56d8a5d0b622b026dcc95f1746418c6dc87e4a0cb2acc2098aa09b7336e42098ff0a0c72acc5778af515421d2c58e50598bae4164641506184022a3282fc60518cd417617b879082c7006c0b1505b8bf6319a82cc5d713ca02544975057957e41562d78ad8877740241dd50518ada340c82a85a881931c3c0645009862a4142064d009092e0322829c2df05b20afa7a7cabf0b66296a064d009092a)))) (q (q (ReplayFast.packedGroup 6 0x3f026d6cabb1ff63d944b38b490f7227e451885b90cb62a7468ec7e3187f1d2485d4a9d8fbe068436686cb04560996294863684b31c1c373826504b22a7461f80c915fe296c6d685b515b130fe5398aeb12722afc61f8dd320a92e7e15a8b9e987f34744af8ba3157e113461f8af49a3b2afc3d790af0b660dc468e4c3f8fca10342d78ad9103230fc1b3837b14b6073c66d84650bfa3d8261fca3914021f843aa90b8953b0964575870715c6099449c8a9d1ba62b6485385af157d2a763738c3f12be2e8c2268a9c987f189c5398f7b0f5d2a7657a862714e61b9c61f8fdf06e20dec54e8cfb14b53f7e31389671692428c2b68a730dce355454e8d771fbe169c25885930b32044c02286031fdd35564af8b2912ce2d2411686cf1aaa0d52851c6e70fbe42d261fc627187e3dee1b8837b1a3b2a747348a5a987f2afc4b38b4900c6280451c90bc8a9f004411484ad0d9d0c461168355033e428a12cc70704b22b8439b8aef214e2af46e990868557189c3d7837106f62a6c7348a5884b3099438386e70a9e09645c08f7a84b324e41888b8112720aac1bd874b0f821f8468e898504b2019466087370d662e9452f848b15fe42b2155c36706e2189c1bd82ab1692261c4cf840d0e6e2a8461f8a5e8557189c1bd8737174a0aac856431197021ebc4af8ba3133e259c5a48c6312c224b4611874b17421f046778e09034214a4427822d045600fc042885111be23bc20e8b590622240a5acc529075b11dc256431186220eb46c6847516b1382639b8a408a9f1c1c537874b0f82099449c86e70b72153c704837b14ae3d7e0648afe9c131ebc4b38b492169153e55d8e0906f6295c2a78f5f193d42de40c8f33839e2f022a7c93d1692341c4b3854e9c132aec4fc8a310e961f0449c87af19de259c4af8b491746318c7cc90b7133d2f8e10083770f5e258449686b3091a259c5a48bdf08ae302459b8be30f323cc47998e0906652f8e1bb87af12ce2d2459b86cb0d9a257c5d1896119de1f8c29481a117c63634730881684cb2e0413250bf8c0a03242c94f8d85921c92132c7070dce11341328a0914822bbc5738af514ee3ffc54683770f5e33bc5d0896712be08ac1168b49174642fc6314265889a1c1c49c86e71f1a2b8c5758a8904ca29ca860c8e90921099610083770f5e259c5a48bdf08ae25845e487410e86271451c90b50e9242ec56c8d6b10922114455883d05da09942da804ca16b33bc830d0610d953e367c690b5068e113449c87370e9628c44fc8a6f150a0ddc3d78cef12ce257c5a48ba318c63e6485fc99f0a52068400588dca17b16bc56c90b98b7242ec3a490b8a17720642ad86390fae3f2c33950b98f5e257c5d18967169233bc3658d8f216f14a40d090a29c671d4c71950b59f1a3f644b38b4912721d2c39b8a6f19a22a62859c113216312c402450af957e18e482a50ad870229dc806837b0cea297a855cf9506bd42a6074866aa14f181406490a58ada164a2d2c5730c721692082c10500892bfe2b68afea14716bc31b50a1841a1afa583cc09160d18a641883dd0c51427e53f836d1525427677a8a60a1170c2c81f501b8ada03c480d4dad8ada36b2583cb0716d118a64668985076218a43f1507f87ba0c141d8506786ee0dec52550618952412e3138d76a0773d2c7d1c31b1f4540c67968c808ca3194477950258ed21e42811c7690fed40862a687909d270c8c749501f9d7606d47ed501b9e5a166a80bc4b1091140060b08b43056e0f3c2ef8f2d1f96063428986249fc33f2c33b4edd872a3b727eec323127d3f6e00d8e34985b1d846164d519d7635427e5c5fd20453b5e76b821c9f2f13d43af872c83db108c0f64f5b86f6297a79fc96b1b9d3b4e1f187d09a833e5c6a04ecd909a22941764dc18ada03246d6c5fb0b25214e0fc83070452214a6cdc06f1d9935065a885ac99bf337c1e982df053934de3eb80709a471ea45a8c6990d360112417c5df02be37022e5c579003e057c2ef45c995da29d4572882f151503260648fe0899719c4233447d94d208b454943c785222cca1e0cd2315a9061e7a582910c3e08840bdc2fd1e960afa08bcf4b07a103263878b8102f614645a886390c4a06340c3818b0b960f1c23e80230b9a172431380c909161b9c326864f089a34dc7e684cb0dfa1c441e083a519be0f3c2d4831b022e3f2c09f83671b5a3f6467789611fb63f4a69bc497078d2d4624a83c68b970f1c240817b0b96416c5a843c782f603241e385191a6e1c1c2534d378b9a17247968d411a6e0ada6a0c321051a0f5269bc3231819348e39b8ad896a3192c327801e924b18ec31f801e8f0f2a5c2f78a9284d70f3416a846283db0bdc233417b8e1e07b40bd903a82ff0bfc1c4846082f707b423f8579004609ac0bd85dd0246406a0bdc64d019207b4135847f0902130c24b85790bba008c6cd817b024605fc24583c18c4e1b9c1e089a70dfa1c445a88381072a419a1e0c8190c76119c17b801e84d707b423f85790bba09ac24087d9078234da264ca7f040229a2135c64d04d50bc61f6892484d707b423f8481098615e409185dd05e21bf40ac826b09920fac3738fcd09023d2c24c8d408d6f08fc17444c989363d2a135c0c904d60c541e684931a4601c2135c6b70f0e1dec24080c90dce1324325801f04d601c424c8fcd1a83) (q (ReplayFast.packedGroup 6 0x34744b0892d18462f7c5e487e312a200047f58a9d14fa2aa43a18d6b0c6238ca4a8c7e30e92189c4a88f2d1c02266a5b1c5b51421266e2b68599209603a485847b58b6a293a1e5c6271e960eec3a487e319a210345ca831b079639321ddcf4b0c4e1ed41cb8f5d05fa0a44700902a872f3d2c7968397030e0bf41dd495199023a64854866b02ba3fb2476c7df20c11ed672f831513d20e5e1cb8f2c8f0b17ec364c8191b41067e12c819f157a1b242ab8265210d1b2655e90870f0a2af20cfcb81033d1ad60008aaa8813006c748439785221cc42e883d2862310243ec419f833e1c1c12c831115762b9c7fd87b914de1b9c1cb895f0c721b221cbc8190ab609945d186b4862309641888a69072e29a42ad82650f0b16cc31c8b62862323b47ef88ed033e09641888ac30f6a0d9c1b8837706f62a4c53f8a510626383c3c28e6891f71ee44b0895f17921d045d187430e0a0d346f787e48f6b1ee455c89b113da1b9c3d78cef12c2257c3a4875317921d045d180c90e861f942068817154a23ec036806f09de155c7e0851b0e4e1e9435185e1004e1f440b087b491f727b44d88ab90f7233bc3a987af12c22f243a0892d0e86257c5d187e5102e2a9420687491e9630fc53f8d6b1c66209420d85b5052e2a4c74a8a50902f1c146f7431191da0c443dc900c89ff30fc752840d13362a82188c8ed09fe0d9c1b8837706f616bc5418a9714aa0c441898e0f0f0b192c7ca45cd91f6152227fc8ed033e096437387af19de1d243a980c9102e1e14036806f09fe13bc2ab8fc10a361e942f085cd2006257c5d187e5081a1a044b38b491a3a25844968c2317921d0c3e885af07ae0f3c55483e11bdd1e164af8ba30fca103406486e71a6e192c3278e5b0f0a3fac7a5829710491e16327864b1cb60bdc2068f61187e41941c083131b72383c23180510f0a133a40bc6e70e0e067c47687af12be2e8c3f2840d019233bc3a482591b5a01b403784ef0aae3f0428d87a30f4a1a9435185e10bbe087c40b8951200203047f5903320c9205e34087af12c2259c5a48d1d19de1d4c5e488170fa216bc1eb8a83129603041a14dad8dce067c47687af19de1d4c12c90031a6f257c5d187e5081a1a044b38b491a3a25844968c2317921d043a188170b5e2a0c61f8aa91bde17dc02e48ed84b223b41bd86391b591ad63f087491a6e180435a4dad8ab609945b148ed8c7223b25f1c76105ee108c770846691db1c1c37387af12ce2f7c12c855b04ca067c4768be315861ee46d64be38dce1a043d78967169234744b0892d1846156c1328f7b0f72428c7b28a8d0e922f8a7bdc6e70ab609946d6cf7b19dd30fe72f8315172b0f3c1e681591b5923b62ad82650dce3f8454e419f97020964373819f14e22af457782ab11da421a162c2c71b1e0b14167825e91db189c4af8ba312c22f242ad82650f7220647b287490efa1d7c3b08d8f144e10340e48467017b02f433c4265819230fa0cfc19f14d20e5c53486270ab616cc77a8a48833f189c37388ed033e1ebc1b8837b062216bc5ca419f91da067c132837106f641545cac6271729415631385af06232a5c7348a5484cb40347ef87430dce259c5a4908d0d0234745ef862704ca2ae43178631109a20e445282ed0b6a013452882631cd211f2132c7b90dce259c5a4908d0d0234744af8b291746189c2dc85af04ca2fc41888637152e205c0c88a831aee36e61c08313096a12c47ca89f31b7125b6351896c9fbf28942d78a2c91db189c12c86e70ab623b43d7837b10322d8c2fe867296c7156c40c8f651dea19ec3af876103922d8a476c7070ab6067c340862704b2259c5ef8b49019223b461f90551fbe428e37388191ec23d943a4877d0ebe1d846688e5b1542072464e508d84561d5475350858b66297a7efc55b187e3f7a82ac55b1fc20dec77a8a109fc3028404e86e71c62098c0fb822d1b0a28727efc95f17461b9c3dc865b0c4e16e413287e31ef71d247b2c55b10321f5c7a8c071039a3f82752cf610626108473e83cd1b5b0a440384c3f89de17f428d48ed8dce1a044b38b491a3a25844968c2317be2a744768a8d158630fc5f148ed8dce23b268ec041007e1b3a476c7b912be2e8c2dc865b04ca347240bc68112c224b43a087431846259c5a48bc904023a8435988211082211424688ed0a9e390440b88229aab16cc52542658d02257c5d189671692018c3ef81a11d4e1b2c01f8264953b28641bb8de8833f1c1c12c8ae114de2e040cf46298d4a0c8430f8f97185a0f4c0d6801c833f1b9c3138abb0d92257c5d18ae7033e18a2364c7af0b660dc452b8e691531067e55d86e712ce257c5a48b29153a3fec3dc867f1b5a16e40cf86c91aa936b616087550fc6103420a841915562a64590838102be3e5c84246c98a5a14a43688573045a345c54c419f8f3a19fc3dc8627032206840cf87e30e921b241ab8a991aee0fdc25a84b102263d440224d558cb627e45188636953b2aec7fd86270ab62a741bd8ef514ad2a762dc86e7146227e455d865b153a189c6aa8a991c2e1bd254ec96716922a72314cae715761b9c5428dad1ff61b9c7b2879d0cfe259c5a489f91462189c2dc865b0c521f7c0058aab1ef6423420c8ea515313a861f28ea09ef714a43688ea5045a2a62314c7b90fc618a43a48aab10321cbc1488fe1039a) (ReplayFast.packedGroup 6 0x1d246c7419387e60bec1488215057d036e0c98662802b2e0400a40658c0a27a200ac0150e0e2b9457c8dab002a2be43dc8707019229d457280db151608040cf856d04b20194558800107ba0c142fd82650b2a261406688b106690196383801501b62b94545819f04b223b42be8af90f7203245768681147a27246e08f4b15b60e5c4c2898300ca2f242e487431ad61d0402f88e9092211cc47c830106062e542108a9e81371a8c04d425991da0324313878500022ac412c8f4b0622187c2a7419f802a036c064819f00022ac41dd83b50a9f15cc3be893f0ae60584191900117b60f54327829700350f0e3528da8833f00540cf42658fca09940058ab084cb156c1328f4b0fc21f943a4840d1ffa3d941e18b9505ee24947ee419f9032156c31c90bb04b2067a1dac7270c3e07862778f4a833f1d847ed8187839219ea06dc0150192036c4768f610ada1df44f485991e5a03a417e8923127d036e00a8af90e0e03245728aed0d0229d43738ac1030e2b6c0cf8ab1076a07843a186810e8217bc19387b9147a28144e485730efa193c3258fdb0ec2417c49f80ad129626144c1812f19822f24382805f1056211442088f110c2036c3a98b371435036e340854f1046390424685b101b616324a5c7e51822103454f838113e507863a186810e821ee412c894b03c21d4c1a68985198233447538a9f044a0fee189838106b9078656d87430d021d043dc8a3d139207844c2898317921c1402f884111e20fea0f0cadb1822078454f494b95b61ee451e89c9081a1f944c2898319822f24382805f108223c41fd875319a23e5454f43fb99822b6c50289c90a9e390447c81e120e10ed600a8aed0e0e2b9453a8af90d02061c56d8743033e2ac43738741147a28144e486270c5e18c42b983fb076a01b427785df0d6b3b2c2d343fb8c5e28f450289c9081a1f7c40b841312ee2a7c660831307023a9c112835c876b1ee434083b50eaa3a1c84643b5962a2144477889d0e2a20840b4870507c218944bb89710bb2330446481410a9e0a0c1da419f862a0fac1dd8c3f16420f34277819f02be0a5c3518f97003d0eee18884f50ebe1c9c78787311b3630cc5ed4311884610947ed42598ebe154425a8d78830f156c0c388191562096431f863b1fb61d8482e42598ab609947b088190dce3d447b282fd0e921d7c3b08fdb0392327454f908f19a1061e2ad82651cbe30fc0c3863f0c763f6c80f82970d4a1a8c749893e833f1c9c0b0893e830f397c61f8315030e2d0c74c8e8d127e13d43528299185a0f4c0af8e34830f3f2c1488b331d260f4c49f85d10e4d005600a870704b2067c47681870c0a374c18883fb0d69061e0648707002a29bc0cf82590dce2b9c6e087b912962a14000837715561ebc4af8ba3072e1c1c373801514de252c54283770f5e257c5d18259033e37040008aab15ce0324476862707761d246c7840d030e3cb47ae494b802a1c1c0cf8dc101922bfc5034923851e3f9a3bec6a309ee405a00ac19f0ada42fc00a42ab8ada03c42cb401585561c1c12c819f0dce03246e0801514e22bbc3dc877d00022a1c55683770f5e257c5d183968efb2b5c0648aff09ff16d452c401584b2067c06488ed0dce00543cc90050f8a1ee44e68a4114ee13fc5468d4b06ee1ebc4b0892d1812380c7988333065e142c0ba811a89ff2bfc7ad84fe802b1b9c3838259033e23b415580c91b820054536877d0002299c7a58397130a20c47ec842106362e521cbc7e10e920e5a3becaff0b6a292200ac6e70e0e09640cf88ed055603246e0801500021df43d78fd906ee419c47dc96b14f91df600088ed12c2259c4af8c0917be2e8c54e87e10fca1d242068923072e3b3c53e8feb06ee259c5a4908d0d0234744b0892d18462f7c5e487410e8623ec6b5811910921df4422439791da0e5c4f4492395062aa410083771e962e541cb8301168e19aa00ac6e7019215b457f80150f5e0d9c6de859912ea0c4c7f78cc91819005634086e712c2259c4968b4918463474728895f17461f942068c3f069a1d043a1801516c623ee47d87b4802b103461f8a2d155230446f78a9702d20e0400a807112ea0ad41078b3312951df6455883d009a38a21e5c7b515510aae373870704b2067c47683cb14e20aac4af8b291746259c5ef89611792189c3c28ad70c6218bc57787b9138227f451a856d01921df455680010e0a2bfc4fd8a5900e20dec14f87411a1e37bc16287e303ee0b4400a8dcd15351df6064862711da15b41dd8f4b0ef61df43af8761144e31742d348ed89de155c24f86030a350f2e3838259033e189c06483cb200a1ee41dd875f0ec2396c212815f187e061c81843cb81921c1c12c819f0c4e1e1437383cb14da23b43d785b51492248c67d8fd891db29dc53686310c5e28544ef89a10ada25844b3895f17921d045a48ba300c62c54042885111be23bc4768a670e0a20844fd829f00e123b65d18681074a0eec3a48ea70fc61b2c20e8b590692220a1e5c0c90e0e067c31386e70796261441887af06f6248c7ec8cfb20cd0f2e064870704b2067c31387850dce0f2c3d7836706ee0dec4768ee312470d9c2b68aff12ea16646de8fef1aee12c449148ed81923d2c1dd87490ef61df43f1840d08c50f2e06486810e0e09640cf86270f0a1b9c4b38b49079623b434089671692))) (q (ReplayFast.packedGroup 6 0xafa400c321137d1ffe0e28d1e8ca7090437146518ca6200432887ff003a007c00d804920a1194e40086530ff91dbe3b78d949817302c4b7439b87361c02825c093011a0c8c15b4c7798ee0072675c7b919d61f82819c53d0a821b7215bc2b707a933d616d82d70dbd30fe16e82e10dbd2d0e0b08c3f16851b6e36d878e987f30fc67a50319a4a01c2816c01f003a0d8a80fca8506062a6280ec6e11bee1b7280dc53709993a4e16f8e930642023a808c2d70f193aa63dc8ea8a0131a5c21c4cbf860632fa802c4391f95400e21387f4a0030bdc3c64d178d32345a7f6c0d7066938ce7198abc9fcf1cdc4e2c9c5140228e459a4fe5937a27e45188b3499a70dac6694fe185ea08fc13b4ead8d363ab216fc2df07a52d462d1810709622d447568c0c9fbb04547634e438642390a7ecca5b0e6e295a27dc5df09f61762240c4d3090238aa7bcc64b0c9e00747bc4ebd863610cc75e4fd3842e1b02620c10d1881354615e8d50999f333c3f1465f8cbe1f427e8c21b0d753a2672f807102b2337a494ce891251018618a8e5f00c20cfc10d80eb00e1032635f80c90d750ade15b829c9f6310ec3fa4f998fc21d241e14ddf8f7e1f1457e4dd98f8a0c2c6ec4963900a3e6432889631bbe3e5a7ccc8050fea19446ef4c4d8ab6313273fc42f1cfd1ffe21787ff1f2f1dac3f94ebb8d2e3aea7c4c2f9042e38727bdc4a100e135ee2ad8d7a90871d444214d91809e36427bcc64f203939f632d80d093431c1c61343ff87fe26825ecc3f51cf920364068bd90c2a1f4a76ac7c31da9002e3ee800a9d9b0284766426b884609aa66fc31519bd3bbe2b5902c941f206477749a180d6283a031c6e900c519be33789a09eeb1bac846417b80de05ea7a4c5911e911c2e0da870a9ddb1a247cc4bc78f862f1a33ac3850ce9314640c8eec8497092c62840658f4e01923c2c56b0f09214e34688529a831e8c6a049e5860a2792448c7bf112132ae3508caa9e3315b478c4e7d862639f263cc24b18f132be4028cae9ba71a6c6e94f658c863de27b1c3171ee93c3604b8f0c96d71f74802447f88fe2daa7afc3050bde1efc73588369c3b0e7470e4f5d816241da7adc86b029d348e0898d22999b33344474f519e16086413c827505e60952787c27f09c13c2e1098c489df71d2c40489831a4d3b8682d89e10e653b3e51785a682fb1e5416d877881eb03040be80f4953b1bac54e4eaf8a2e1e52752c2e304a93a467858ae89c47084c7114e8d862e3aba489c01b12253a1e0f180468e1f1c3c00a4e5b889e3ff2726cefb151d38d67e98ae89c672afc3a58ac49c530da45454df1842e0afa6efc42f08623f6a6e9c2110d7d374610c8fe49b8b2f4454b4d718a7e35c2599c2b51665370625a904c9b5b069c0d8813c9b570be4230415d89de0572648c7fb192132be3b5842f0fed30fe28985de94371efc83f499187e630fa00ac015100a26423e4c7c91435264e1bb89929227007400f8912932319344c8466b8cd625bc1a0820f1e5926462b98990994f058c00f8ca6887b10f43f949919322413c3268cae9b53073433c4d99873a11a26bcc56d0bb240542cd44c38d4613dc2614d4380d6406a69cc4310ca61fda4b6c57912d934de083804498bb0a4462e8b33125132766478a510b5e2952647c5b50b662ae25f3cbe71505317e62f8a82990329f41bc8a4e98bb0a447494c3385ba07ac12a4c238f8a377a5a3c0ed1bf127ce55485af154923b627f8ad68f0b12bc3c2849520211e162578e851b8a3f5a2cac6f5157509be11c8fb084cb255c137418586da323a0c1c183030a0cfa032cd392021005600a80c900ca27ca00ac7110029082605980dc802b005457e82090e0e165455a8265168e3f422cac707002a29e41048ae915e21a0457d86e70f0a27cc6198a8f1f9a0ddc47687af1e96259c0648b490b2a192c3278c2298672b7c81c900e93e7082400a906a8f0b00543838afd0412099631d863f0ab63dcc17b89f31b3108265c08711002a1e141328209156a2d1e00a800115be2bec2da8f5f14c11e163c28265802a2b1457d8fbd002a2b1457d855b18b9082600a8afd0e0e08241328d988c530de45304265968618a474c8f4b072e24a2104c01515fa1c1c5a38ac51e5a180c6cc83ed05220994749817b186624a4104900907a52d1e00a8afb168e0fb47e58fbc968f00543838afb1f7a2bf45a38d9898bb16cc84e4c3f851a083c7b14c338ba205846e889288c532d0c74c8929053218a2611c5c91ee624a414b8e92968f3f2c5a3829104ca1d7c3b08e931ee624a40af8b9586420f4a5a3c29104ca3804749892895ff06d46f84a9d86061f04340820106d234a42c2893685bf0b7c1e74a1b860a220a4f9c7611ff9268617b87611dc1266e14483cc91e7007c479497f9e96108c2334585925a30242c2890292eb1f046a14069881a104c0348a9e92a30e24014c93f13e600a2034c405071201a24a5c6b30a161d1a49fc31d12fd16562b68594924b3d2c5ca48e983fa41da40bc743102d207617f839310323d84231477d9d4e0b3c3f140158e220052302c3f3042a0c5419e45c98d4a3e5c2e4801c8b9700943518f888b931d8482f45958d4613dc40e84888a9f082414782be87770e740e7846a872f13bc393431189de062c03842658d4613dc7cb8c2d0b9509660c58344833f) (q (ReplayFast.packedGroup 6 0x3b16530837315453a8e3d383171f5a16a22bdc57b0af2023274ccf951e5d258e1c98dbf1ec2258a737c75b1cdd33163ad878f0a1e3312747c999003539fe37f8d329bcf3d2c21284669bcb090c37f8c269b831d9c3b2801a9b5731fc2d64d9994f6298c6e78c8b845a33ca644c811080a1192641c4b71b49309e34e8c88981b2be46758afa980b0e147074beb8ec6398a5bbc8030c861fda024c04f00912d2e0f1824c944f34a45a588f2806b07f40068035065e05d46f2497382162e2a4aac6570caa006a4a9c03d007e02244f349278fc20b4c3f24091873a2faa047c697184d0236048808f011a006a333cba311c6199a489ce7f1d6e006c218897282370ccc19781750562046a479c371045a3ac2294c34d0ea614a436847df8f3e1e6c3768cd10fbe40fa409cbc3000116963e38954890b1a5c5bb440983fa24d448140ab8a0e1712024c55b0e221352021c2ff0e221e4a00fc2ff1032301200ec6271821006e0138813003e006c00e8027181a15cc8058c8b0cb1009e7ed8913003a007c00d804900863b1c6cc8dab004e16bc47985a5090a402c37e87070e2236b46f086271eca289c64184090f863034763801f003a02ac00d892719de1e9c1b3837106c2254a6d6c55b099d36ae00e801f003601247638b74924f1d243a5872d124d36667ed801d003e006c02480431d8e13542ad88f30b5e2dd40134913803a007c00d804900861b9c6cc8a2718023f6c37489129b331b9c00e801f0036012476380ab090a1b82489c91309a61354251855b004e16bc4794d898c1e27fa6c3c5990a32288a6bcc5150a3219e26bac5a1036640726b8d033203a06cc2d44b4386260c5c0638fad168535b678f86e09a73014426b4cbb9806398c0858f90994f14fc26a4bcb97961eba302c3930c0924a6261892898cb28a40b18a4498ab1ef45518163152931160358620981725bc05f8c0a8f0f1e1c55046fb8df62dfa60ccac915a21cdc5664b8f99ea31925adc7b90fa2141c0b68f36968706cc2d14b098f821f0c5664963997601c2400c21b00e10c8e19188008db73b145688add0bc62b0a2cfc7b1171d1206348890286c73514038435b8d2a3064584826788562d6a111c4b3092e134209ac04f073a315417f8f6d1c3a02ac0e28135056a0af46d68266826b013c02382ff073a3db470e823d06b601c411181351d0e125c6804135873a037c09a435b80de155c11184a10db61342137c7a50f4e1222081c39d009e2d0c13b404782060e74027813b186e03840e2804706b609bc2d584b120150d6e02381031875011e02780470e22370a023c103186e0714027839d0276038413790b1009e0e740818c37038a09bc1ad804684df082c137801c808f013c1ce8103027603840778485008e2dec74b87111ea238aa1adc5750b510bce0e58d7482071c44085810312c60bcc25a8ec685e7258c1798e1d0416041c258859f0b420d8a081c103073a013c07780eb02561204834835b0962134a240c02504163c2c622801d096a38aa1add06909263d8403882f906b5040e1ce804f0e06379c62a81031d8e12dc4b184d509a603bc8348535092e120460a41038e060e740278de7020606c40e2808d1aea12cc07584d509a614547b08dab00e1315612082f304ed0d6e599827708c20d6c12a4b33812e024c1798277074211824b1c39d009e35d426a84d3039614547b08c5500e104d608181c50269201e1bc83091d451dc629a85410cf518f62af8ad28b972ccc2e541ad9f76058e0d681630c7a201c3b8880702c618f42b98d6d12c6329c0d883f689f7053c83b41ad82c618f440384fb035a35c43f841ad900e41540b1863d0ae635b40d68ca69a1b25047e549a38e7a1cfc42244fb82c618f482a857309f6057c6e08ca6924f007c00d801d124d258e6c38d6c89f715cc0b1863d09f5201e40381628eff07146cc443d8ed610f2326c5730b4d058e60089631b82193482a8573194e058c64e85731d7d06b62b981b1035a1dfc4d14ca7803640b2648c80520e931c60f5824c98b708b41314b439c3a078c12a4b23829e0eda49dc2b505391ff634a8d0c89f7177c27d85a28ca71a5478346518d76085c03842b38e06194a0b1c7fd1e5a058c3ae8e01013619342b682b30223023408885a68567058c32890510c9a41543fe875d1e5a0acc700809b0ada006c1b142b38aa213d415947fd8ada058c59190550c9a1d740ae8d891d320074638443b9e721eba0b1c64d0ca241442b6843b195e20143fe893b0bae177c3038f2d05fa316c0b18e8f0fe924ee402893b125e20be2a8878a8ffb201465784a3192215b421387f720e61da4417443b8c9a1944828856d20aa10ec4028b430ed2429430386030ffa329a5a1c8050ada34e46bc86071e5a180c17e8c5b194d1dfe27d85de8877193432890510ada2d0c82f815f087641742ef87f509f61dfc2664b439686058480d85dea0bf193482a856d1e02007c00e900aa0bb10ec3fc501b8aa2406a82ac64d195d414637e80149fc30e3c0278fe09bd328646f48a148d6f0bd435b504f95ce380c53b4ef995ce307c5774a4ba0b23be4525504d84aa09c227dc537090613ea61bc39d186d2eb65d687ae9b2b0b544f04d1f86d22a7a0aece990bae05742ec4c49a0f20eda159c73105661e3a4dfc46520fa11a2108c2111891099e17c846104ce) (ReplayFast.packedGroup 6 0x1e8c5868576985f37043c743bf87222b8c3a189c487231cfc39b8fe4870f0e1c1c88a73077e30bc7ea83710eea339c0b344459ec211148104ce787220e1c1df8a73185e3f541b8877519ce3a5c0868f93049215dc2d44ce7877e0e445398c2f1faa0dc43ba8313070e0d9c0b38e9711c2078c68a8e9702ce23840f18ce9021a0c4c67384450679339e2e98c3a98631cdc3a18a391d3e2baa617c033070d0efe1c88a7306960ddc7ea8815185d0e461b38a7707222a341bb8ce71fa90e4653b838707221dd41b88fd5102a30c21c8c38706ce0c4c1c88fd5077e20640b384491c9240321dfc387077e33a2854c4290856006a853c313215533a67ca8166877f33a41c383911faa399c8538e971876089431385410ca60efa853c10d070d33a650b8387a14e1dd41c38fd914e60dec6748fd4870f429c3ba8a7714be0dd41bd8a8d1faa20541c350a7a14e29dc1b78a5ea14f29cc1b78fd8a14b20647b0846508c60734851c2fd00e120be32387f68ca71bf441740a7900a1d8c05341ab8ec61bcc71c88050ca63a545a5416582ca06ac8394165818a06ac0b241f1839207c2850cef5069b426c32342cd869a1d4c1664e279c4e0d7284ec6f90029423e0fe86b2a11b0db4843c303026d41fe0e78819012141f640c8d049ca7394c78e507b9b26023283cc1cd1d9541d625c907a97772eec6e88f0b1d931a640464bbf8c862efc7648d029ea31c347a8479783fa1e5c705506d839e0e2c23450198e0e1e2a778d0191de13e1e5598ddf02c627ba610c2ff100a10b4610906d172206947c3506d885a0e242314bff8c8a042c5ff4e9f8e82018c59a435b8df20d6c74f501982c6406282ac30901a60cca3cbc7970f361e7c2c2504b8c8e1fd2821c19b0342410a2cfcb430422038a002c0050b3d24a60b1892898bb058c62e4eb98f823ae26d5c5771b553e463d5800a80d311ec0344c418f8a3e42513c6ed144d0c7618e8c40986b056c8254c058aee41b258fc31720a915c62ba8c34864b0c6c19241678626301207bcb1f063d03a62b780f6811b03a4046415582aa02320adc15b0119044e089808c81bf037c04640e381c60232070c0e1011905860b0808c81ef15c404640c181820232056c0ad0119008e01180f682cb008c0b240218042059a839c02102c941ae55e90638b662962830c20d0e1a09c2587c04f161d417e1918ba6a0bb0a5c1744fb19f62006a82ac21303e9055e0ab808ca07b3c2c072833e9bbf377c6a78ab291a703bc469503388723cb27bec6eb045a224c45d89371306097c09b8f750a523b32685c07f01021d5a083c1071ef93096612832e92332b5c48c8ade98d71e946858c6aa023370437143198f4a0c5c18c4c6b8d3e1a8404644bd897a31aa7c5cd9d1f162bd27a2cf450fa53f6e14c8fda9f5b104c6154f9f8caa3bca7c5c7c715a13dbe315897496f708f45bd431986260c647d68d6c9e8f13747a34f69803604242158dda9eaf06cc7b44cfd88b607148168cfc9e7f24e4778890296e30254049877896ab299c1828a628197032c04649b7936e191c5aa41f18862119a0c0c18116e20f3c0f8829c821f2ad41828a8e808b043c0224ef19eae2abc3e58acc8c7b18f45624eb9882640f274ac2e520213a1e0e7881908d5092e1898e97021a33741254d258e0e3492644c313085a0d7464486470fee3e2c3b48df7049e07240f184691b0a33b43c1860d0cf132266578e930cda426a1d3c43d1d0d0aee15d8a6306f229241b68dcf1912299c0008805085a10f41d38e949913298c1bc8f3f149129ce539873714dd0aee53183791b9e0d9c40c8a49039e401c15d8b6b9d72185215dca49039e3a4c644801b0aa6401c2f08a6314ee0aec232840d085a108453c8a6716d620dc4b88ba30fca189c77a42bb94ee29240e78e931912006c2a990070bc20f5c15d840d085a111453c8ffd0e923aa215dc18d1492073c15d84689913292480381cf085632242328469031a0aee15d840b0636383a75cc4031de132260e7842b18e63222749c2f71edd3a1e3238c589adb35b436e48cf8772233c2e249d79d6e3ae44eb801a9987330c6684e4b9c96170268cc413199d19262f085c081cb039404646478c8e192247fc0f5067d12165b0851909091926324801a919f23fc46741f39d260b7c0f881f298af090c37f8d1918ae3e7c7134d958f161e342a9847f1b2a1cc236bc02500423a1c36b86baa05b1d7c3b0801aa03712c4585500b862a0f4a71ec30b1c7a37327edc7a31f771cbc29d87329b071db46c145778aee15d40464d8787122fa219cc7a31cbe0ce46c3432588660c92073c0e70119334e7a583ce83a30c0c6694183830607425dbc579176d2e5614c8b949f231d5420a87e29b5320646d44e258d1638927c0c431085e006a7b6c5710ade02343d18f6589464282797c4b3193b12542664c358d3e12f42d1864118692c0e581808c986b16a46ba85a293ef02fc2b589f696873c747c0461181e218442cb49f78d2a32d44fb8b42817f12e405f85770aea02343d18c9d0dee30d264ec5770aea02343d186fd04db38ac370823d00a102fe25c85a90b4606cc05f8f7d0dfa3a8a134cc9d20c502fe25c85a30b5206cc01180bf1e3e1bf46e08ea31c561b8c028826d04d236c278fc6950dee3a8e819901c96872d0c7514f07884a0f32763c4250035)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84630e870f1802058c108869b0d321e8c57d894115be16bc2da8ac514c2128c6e9494182c617ec56285b314c234dc1fb421182c6300457d8211151e3f447e58f2d1f9d08460b18c0115f60c9c0b18d2d191e2b144a082110a5d323e0b18d2d1f79187630e8c0102c62bec6478adf0d2a1bcc7e88f2d1671323e34a8fcb0436032230ec6f31a5a058c6008afb0c3a298464786f30d2a3cb435d82171a193d762d98ac48c3b18746008ef31a1a34b67e5881905fa34b2686c16318023bcc34a852f0422058c70642119e5a1ae41f686bb093a084415a816106460f4a30ec6950df218744a0c9411e59187630e81630df21a5457d8ac51a1a3ef279fcc0114f20ddc57d4f1f98022bea1a0c5910681383656f8ac518023832779c6f300292d060af8b409da71bfc00a4ec987b641da71ac3131fc5145e07484af13d216644fd8051011a01c425885169c0f3d8c69b49258846416c277892485530aa40db4e05a132424c1af4dd381c6166236fc0250d4a1b7a6e4c73d1f2535c61c48a3f06be3de485490ab0b5935a63b0872f05163f02663c555194f128426b476d97fe1db47d545178a2e133a64ed033125131de077834098df038c2cb4c398392379a19cc3150d4a0ce404683428dbf1cbc399853b09f11b76046833e848f1e8c2bb86dd048e1b7a0aecf7902ba006a618c75b0e5d306e3748e6f15e12d165a282df0bb2177429c801a968b057c5a24b9b8ad62e6a601c7a70b252e6e086834919f628fc320801a960b306458243418682086c5cd8599067e1274671434198060d025c2c0dd001a3d72582c7a310f1186634c8b04880f18642038b8498331a6c7644b858c32086c5c2834318071e945828ce2970b186410d85910d7e374c7644b838bca3b4a571c4b916361a5437b8d7094e7300c0858f1f0b45091e12384bf0035255e3238fb081e733540798c048fdf17b4422451580e23c7433985150b250f1617383c48eeb072400d471983de2b9a366ce050b311516653877887833e345fe434b896232721a4c6451b910b4629f877884db0c2c79f422b8d9e0b4436541ef8f9a017405ecc011fa9017605e826d0fde0d243748e351e720bfc37387bb0f9a3f3402e83c106961dd4503822b02063874023804f073a16bc04b809312ae407c13b8fb3074237dc0f782251e56333c2098ff107a20efc062853581c604ea1dfc4b1092a2e0a1a6c389009e0c747f08cc70aee07143168dc300350d2e3f783490dd209b479c86e700ba0f043d585af140e3ecc0278cfb1fc2331c6e181a9004d0d263e6805d07820d243d785af070e16d47d987111fb21e14027834b06da1dd467d8cc71fc2370c0d4801a869302f43dd87cd1f9a01741e087ef04da24e460d90ad12c2259c4af8bc916922e8c68e8ca5069a2b8c518873f12ea327c4cf8c630c620b3c703882d0e0a23c446e8b590692240a1a6c05d07821f3405e8fcd0fde1eec6528bc904da306c2da85af1fb23ecc3c2834b1ad630c46b18d651fe225ac3ba422b940e011c76140bd900a02f40f8cef3100a3e043fa40bd80ba0f043e68163183217947c5880504da189c05e85450a663e044aa82f70ed61e343738711070e31dc3d783d712d22e1423340bda136255202ec05d0ab60d3413688190ab630e43e6801f070e1ebc4af8ba30a6a014402e86270f563f343dd87e10e923ff43c587d705ee005460c87191f663c7433e8f41039a006c038853d18dd01763e6805d02c63e2c29a8fd9103209b42ad8c39003e0e1c3d78961179202f417e8d68817b32bc40c8bdd0036072405e81f080bb20643d587ef04da24e43e68fcd0f76007c53983871e721ebc4b0896712be2f245a48ba31a3a0b342ad90b105fa1f5c3ca8749002a33bc3f186cd19a23064814822b077e014c2f6805d11b942c629a8fd9103235a66b485b31f6540a63d581a10c6a1f8c60c8749002a1e2a7c9c73f12ea267c7038c62877f09b449c87ef1a3a306c85683bf18623bb45714d699e3a36825dcc5ed1ad11fbe13690288a6b206479985351f26191a29ac26d1032073c29a86270fde3ecc3e68fcd0f762ee41c38cef0e92156c33e90af8fae3c725dcc7bb0f9a3f341368819039e14d431382ff0122174c1dd840d215206d43f287750036261459888310ab21ebc7b0836d06951fbe0e7881904da42dc5dc85358dce3ce461c80911a6614d417387ef0ef12ee685b8627039e20643e686391f1630642ad90a11f9a1c644b8895f0f6e1ebc1eb836717720e1a38cc55f0bd242b43e68ba311c61f843f289270a0a16fc3a481990a4e010c1df83870e313e4e2ad909a97bb154c7c9497386062f7465f426d8f9a09b44608fd491eb200c3f8cc870c8e1fc23f4cf3d1cc509b63f4826d078216d42d78fd912e63eca136c6fd04d91e0e0e488190f0615646f347e99b821bf424083c10b6a16bc7ec87e91f651c6602985ed179605b42e185c108f2149c38c84e3140223d2856c7410e7a2b8a855c53d0a6e175a812c6410c8a006a810c1130b5140062a884d49f2720148124d058f1a36043bc4c778f9a0e1c79c8bca98731b9c6828f3893330bf478e4481903237044cc848084db12e468a85ab1f261e8c61c857718ee15d42b5810b04d93e4e2d18d159032190432284819b82400400d430d861a1202673cb0d0b51041e58685a90b46042c0838ea2961b) (ReplayFast.packedGroup 6 0xedc0cc80b11406053a06bc02b17921efc1ee87d10a1a30241828335005a0494353817701ba1d1405981971802232c57d80d7153e240c209849c81af0c1460080b300562f243df83dd0fa214346048335005a0494353817701ba1d14216886f14ba035c7108ac090df04641a3819718022bec5e487bf07ba1f442868c09060a0cd401681770056037441088c5024a1a9c3a280b311720df442dcc0111961efc18289030016127638f8a1a81bb302418283dd066a2f243df87d10b1203720efc32706ee0aec1b6886e81bb302418283dd066a1efc4658bc9054a0edc058814118c20664206873f016604943e88177019a22e41b387cd064e0e940ef837706da0de448182bb01ba19fc42d886b029e16e45ce849d10df2a5c83f9058893b127452886db10530bfc355c81920d9127638483a5132a1aec35c820d093a0c7c0658105008a295452d902d103236520efcc0115820494600873f1c3e2bca059cc09060a0f7419a8bc90f7e1f440bb85e1019a22e4600802b1196160c05981df054a31841db81990b7a053c437885f01ba0de443e8ace83bf02cc2c1855d02ee178428680cd005a20ac43080dd06f2165c560412598120c141ee833517921efc3e88177005a22e40ef858301661aac09280dc904f20ac4388ac10bc205042de814f159e06442618ca10b92006c0898a3e8d572f243df83dd0fa214340cb802b11960c1442d886110d620ac3a182a518c22ba41db84170b7a053a0efcc09060a0f7419a8bc90f7e1f440bb850d005a22e4600802b1206077c1bc80cf140a2cbc57241df8f7e0c144818bc903de1c5460483dd066a1f440bb850d005a22e40cb8c010056232c19386ab15ca27e4574874506ee3b0c1528c61057637941db8ae101621a343458827105221c443088a303be280e3db80dc8d572f243df83dd0fa205dc286802d0056232c18287431c1620ac424887110c2228c5c290770bd21aaa4cac7a30f4e03a410689951f89279632d85f893af1a5c06446ab97921efc75083dd0fa2232c182858301a6240c0a781990d55077e20a841703be2c8a355ca1b11221aac0ef49d597921efc1ee87d10bda143401588cb060a27544eb42a18542286a4ebc1d912051fce0158bc90f7e0f743e885ed0fe6268a3facbc907ba1efc3e885e117351fce286802b11961efc1ee83050812275448144098f7e1a4439f84088ed7200c3b5904a8eff28144e48b16832f065c401877f086210bc00d864717ba154c227867a8eff065c40187f50c86065a390c7091a651a163848ba8885b20245764197832e058c6008c0917921efc1ee87cd060a1f442f086db1406371c40287210fe610b45b4833103ee38e45658809019a1a12216c163064e0ddc1b6837905762a54529870905fe10b46998d810efe1dac6f047f3832e058c5e487bf07ba1f445018721159a1a5c4028c011b8e1f3436d87f302c62b341b689d715291c860b18c0117921efc1ee87d11b8e065c50187cd0db617841d28b9d0e420f741d28bc9173a26e44fa87bf0fa217b4286802b119630241828b69055e21144ea89030cfe1fca204c8cb19461c7c20449d58b7a24d40eb89e48fe7128c583472186ce0db41bc8a9714aa10b434946858aba165a0cbc80502c61a9c5e48197158e07bc3ae87bf07ba1f4439085e111960c144ea87f3081a286c13d872f0f463adc34249d58e6209ec65883b0881326bc1db419782c61a9c600802b18122f243df83dd060a0e943e88743173a07bc2868dc70bda26e43ae8993108a29b440289b913ea30240cb8d33152e1b9c1b689c3197a10220ecc2af1f1e07624cac27b03d634441d8483f86d6333460846ab80fe053a342c47f0b25167e34e8c30805700ac51e8c09102a167c5b4839f142a08046078a308b3f167c5228685073e0342342c815171a28745fb836b1421167e6f1839f14220dd450a402b98120f74182859f019a0cc41bc8a1106da287402b805300ea01dc02a807300563f9419a81fd03ee0d9c4c98a150f561a1451289d5132a232c5e487bf0fa21cdc0f786ab0bc2240c17f883f145216f449a889f20ed20fe2618ed301c608ec138459f97921a146238a2480571eac3428a2518122f243df83dd060a0e940158a2918ca15b43e885e10b3e034484e8597019a0cd40fb80c90d821a5c7a4459f97921efc1ee802b0fa217843428a25145215b43d58bef06ee0de450a8a11213a20fc5a3859f1bf12fbe3428a25005628a45e487bf07ba1f442f0856d173730245f7402b8d0a28946cf85e10bca28b4015837706da0de450a8a1d17362842015c685144a30240154685979220dc34288a1980228f2342c5e9145217bc5168c0907ba0c142d98a110d0a160c7c6468591420c141ee85e90b66284451485ef145a1784604868501a63e36198836d1c2e2872342c7bf060a240c514807500e6014c465868510de227c0a781df13c91a163df8305120628544ea899500aa30241ee888703b222e41b68a1d0d0a208c348868d1c1628e451a8a3109860c7c1ad468588da1a14345831f14620d6c51a41d98d560762450c5e918ca1eac03a807300a6232c60487bf07ba0c141bb800b0662286c44880d30b06053c48188711142077a696c5ed17952cc617b8819039e2cc42344d0d8aee395a647c3131d2e23847074941892a33542cc470f842e2ea230ec16107a5)) (q (ReplayFast.packedGroup 6 0xed43938925084a13d47b9402b80fa2b146008afb00563ef203fc4f500fe30b400d402b829e15ec06b8fcb0646058401581e1168900263e68d4f0f763c5405d800901ae0c8c06987270056053c7e5416f85220f4a004cf150c0205641f78b951e2e00220a7c3ed18b9035e35184f7200a130a05dc0bb1c19034e277807f1e9601c44928b410fda317205dc7cd1e2a1eec03e8d4e81670e4c457407d80fa1a8c352816100fe00ac78c8f2d1e96317203fc6a30d4a05843d2872b09de3d2c1e9407d80fa249403f84ef09ea3d2c5a0801a80ff1c9c64e407d86460c8427b8c9c80cf01c478e8bf880571c9c49440098bba2d1427b8322800b0f741828c091802065c05981f7000e2bec0048a791e7e264c1988ae9019a00146ee89811589001660483dd060a065c003800918022bec53c899315d202cc0fc8daf064e0004506802f03ee00ac48087bf000a019c4228935120610243a240678b72206479f8331019a0c9c2f5850713022b1431e902f0b7e189c79940059812065c003800918022bec53c899315d202cc0fb8ad3000a1cf44eb8af6800b065c0038c0918022bec0048a7915a60f741828f3f066203340598daf064e0004506802b0f7e00146fc8ac4800b00bc4248945108207e472080d3120600140334009803e01fc12b8197000e02cc017802b11962f243df83dd060a0e9456f8b9d0fa20abc286882b03b221c4481807d001200340eb8c4880ff065c0038c0115f6232c6048bc90f7e0f7418283270fa21c140b78d5f15be0ecc1bc9035081a20a4530407d97921efc1ee87d10166232c50d889103ae16f400440079802001c502807d016600bc01588cb17921efc1ee87d1055e143403f80bb1436075c06b825704021d1438f80b3005e2f243df83dd0fa21434157802b1082065c18283270fe6240c0008e4113c9035e5e487bf07ba1f4428680b3055e00bc01588451802281418281d913aa002448140bb816600bc5e487bf07ba1f4428682af005601f4003807f1056231c4308c01023230241828413001607641be83311206160c104407f9802232c60487bf07ba1f341828327074a05a42f9816f1abe2b6c1d983671032073c20689be800f01f44658c0917921efc1ee8305064e1f442f080070be63a840b78d5f01ae0ecc1b382bb081a0bfc0ef86ab0d262ae2003cbc90f7e0f743e8850d01660abc017802b11960c144158845109221c444388a30406034412b81d91206001c24e8009001a075c1d883b7082e053a004c0b317920abc3df83dd0fa21434015802f1092228c4228887105621c44658305040e1cdc83b80bb029e01fc0cc82a0800f1efc1d2800700f200244fa8207173a1cdc27d4203816600bc5e487bf07ba1f4428682af005620ac438884100fa232c18283270cb620640e780d703b2080c48182bb0122103450d889103ae02ec2de85f9029e01e4720407d97920f741d2807d0b3a034412b85bb0fde2e744fa849c8fdf294c342c5b5158d16ee03e859d01a22f243df83dd0fa202cc0fb85b90fde1fd434285ba8fdf16e42ce8bc90f7e0f7403e87d10fde16ec3fac5ef0b6629522ddc5bb14a11fbe5e481ef0e2a16e42ce87bf07ba1f4428680b3055e00bc01588cb18120c142be87ef20b20cc46af882b1092218445185bb17091fbe2b68bc9180201f43df83dd0fa217840f784c301a23b4c17f80b303ee0e2418f82710476044c6b845bb97921efc1ee87d10a1a02cc157802f0056302418283791ac216d42fc459d979230043e6807d0f7e0f743e8850d0bc202cc157802f03ee065c01588cb060a29746e38adb0b7221bc2ce8d6b1582212445185bb14ea076417f89030fde2a7c1c4827104762ea45728fd503fa1cdc2619077015a209a3f7c0b3005e2f243df83dd0fa21434157802b105621c460088cb064e0e945b380bb029e31b4821883e8b770c9c12b800080fb02cc600802b0f7e0f74182807d0fde21f452e81f704022b94604866106ea0cc40668bab1ac216ec39e87f48b772b041008ae5140a00bc0fb80670b7637e456745bb9c4a16ea43ec7ef10b7300400f8a748feb148c57947ef8cb630245e487bf07ba1f4406b87ef1abe080a3f7c327003e0aea101c7bf060a00ac059802f17920f743e8850d03b2240c2ae82af0cb6302419885830bf212743fa89ec81af02cc5e482af0f7e0f743e8850d005e00ac4658c09060a264c7c8837711220cc46af874510b6160c06b407d8cb602cc017802b18122f243df83dd060a1b9c10187d10a1a0abc03e89931f220ddc6af87af0e8a20c46fe407d980201f44ed8a49093a3b4c529449d81662f2415787bf07ba1f44286802f005627543f7407d81662f2415787bf07ba1f44286802f0056302418283790b66358424e85f9108a01f44ea4203816600bc600802b11961efc1ee8305140a21bc567887d14ea1c2437f8ae515da080c0fe8e250d02240c3a08935135e227c39b907690fb300405982010e0e2b92437cef31da6243c572449d81662f2415787bf07ba1f4428686e7005e30040158c09060a0de46b087af0bf2259c6d38b49082e002c6f7841503b234744ef86ff1a1d10b606285ac824b154c83e40dd8aa615043c540d78b7a17e2059cc09060a0f7419a802d117200ac4658bc90f7e1f442868177024a1a9c05980dd10561d14438886101ae0de4481871f0762) (q (ReplayFast.packedGroup 6 0x762110c38119120a6c62c420d980228f4522807300ea015403b805300ae00cc68786ed04421ebc1b3837706e20dec50c8a1d142220141068c59145a0a6e32381cf1d2508865228c01147a088450c829b06e20dec190429b844228644b38bdf148a01cc03a805500ee014c02b80331a1e300451e86ed014202741318225045a28741898eb28443259c5ef8a4500e601d402a807700a6015c0198d0f180228f437680a1013a0ddc0ef81ab04c6288450e8225086e0c6c1b288051eae400a0f3c33d070a2d8a0ecc95b148106ae039807500aa01dc02980570066343c050809d06d2316a0a9c1e31d2d00ce0198a1902a6095c4608a3d03560aac0f38220835700cc50c88c1147a054c3d282570de607640f386b9043a125c15c8323063e28840d58d6d148a13045d780d083b30af4019c29f00660e6c51e40338066272c5204033853600cc0ec805500ee015c03a805300e6271409181f71c720e4214fc2a1053e203c52043b7892a164a150c29f1482185c05f429f82a600cc02a807700ae01d40298073138a095c18c86f307210a6e0a982570dce0c620ecc15303b228f41b3870083b30ddc1b88a19062628720a9c05500ae01cc03a807700a60a7c7f282a1147a1bbc0ec81f70536054a1dac5b50b6628b43078a2485370a7c1508a3d03b207dc02a805700e601d403b80531fca1bbc14d8122854300cc02a805700e601d403b8053053e3f9402a807700ae01d40298073138a1cdc1504321943a285c508429f8972095c01981d90d2a1bdc3708da50e9237043b381e30ec629145a5805500ee015c03a805300e627143e0809f014604545de85771b562dd42d38a29145a289431385e31825076614f8a3d03b20af650c82ab86ee015403b805700ea014c0398e391fca08043778122853f0a7c150c47b14810a7e02a807700ae01d402980730066271403b807500e6015c0298c8d072107660ec86fb147907660ec829b86e20dec50e8a110517083433a8a2c83b3015403b805700ea014c0398033138a028404e809f03b203341458fe50dde1a0c45a896112ce25a45ef886904c60a6c50880bf1cb204a214dc22501de3a5c5128a1d0b5e28b483a8a290f8e157c481830b1bea2882145c69513ee1bdc0758fd12061076601981d91cea29020ecc05500ee015c03a805300e6271439b81d880671bf40198b7f147a0844145869d0ae212e42b58cf7206e3a8a145c69d017e12e43b68c14842328b4106c5af0b6a28943c28a1083b338e4518403383b2286403b807500e6015c02980551c723f9437e8c27044a00cc5ef89671142080e1bb88b480670804050809d04ba0ddc1ba8a3d006628420ecc25712ca167a0a9ca1906ee048e3d78b991c61039e34e875b0e5a1e2c28784050d79037e24a859881931a74755402b95fa3ffc77c400998022bec00484c300561e8c35280c914c2037c2da8adf0b2e41a41fb40df819229846008f5d15f503266008afb00561a943d181230012130c6378ac51a6e34d47de402b82460024261802b156a300457d8153151e00144b080df01922ba460d87af1b460d9c1bc831f14c2039c2b68997035f42a470740e798022bec0d68e688193083406440df80562ad40a98a8f000a25846008afb01be06bc530837901ce1eba0d7c0090af6265c0158ab502a62a3c00289610246130c6008afb035e2ba460d8da3063e42a479441af81be0322073cc1b13ae2ba206fc02b1dc213bc004857b132e2ad40a98a8f000a258409184c318022bec17f80df00d6085c15e8d6915d2006c60d870b0ffe18a43d740df8af60024261807101be165c03e40df98022bec07380df20dd05768078ade82a7048c00484c30056300457d81af0af6054c10a8ee109de053c0388157035a17620a9c009035e15ec4cb81230726130c6008ed305fe39bc138815d07fa420415f815304a9057609181af0012130c015815d1e2106be09183930012130c600820b1da60bfc13881eb0e660576277814f00f9054e67183811f2a2f0c1a2835d03d641a2091ca7900562ad46008afb02461a743ad872f02a62a3c4b281df0dce1aec6da415382461a743ad872f1afa00240a98e01051615ec0ae415382461a743ad80091f820aac03e412394f200240158ab518022bec57880150dda077c54781d900fa15b40a984ef035e048a0a9c4c300e23d846a180f11e4e054c2e484a3043d048e2618ce3024617248168f110e621a5c14d82d5173e25bc3c684591e4d054e0388f6102a6070c0c741d998022bec0158ab514f22bc437681df151e002417e81d900f907e634b8fd083bf00141bb89ce83b315b403784c31ec2248c0cbc08d0b2d00260158ab50012300457d85e104222ba460d807d0bf63cb4301829f1cde2bc400a81df032e164453c800103b23d8455181e1862639ea0efc07d1e5a0a7c30185fb04222ba46008afb0012306c2f0802b156a2bc400a819714f200040ec8aa306260e046c2866b041e172c04641d998022bec4e88a0d148a0c2c1b8822d207e2f2c5d08cf3081e10443a083e10a562cd20cbc2fd18022bec60d81971ec20e4c10a8e350a9e420482641978012300457d8a8f07ba2f2c81a8379069a29820a7cce312c5035e59b8229183a14ac25640d3839219c48168ffc81770e54743407d958a300457d81ad0b5e16cc56f90b714c100ae01583210d4a) (ReplayFast.packedGroup 6 0x2ac418283d70f8a220c456832f1a3e10142ab847b07e22ac418283d7101e2f345608661066a29740668cfd146d0156407847b0d021a0c5768af30dfa039a029c47b159d00ce41b83dd12ee22c47f6402780662854013839f1479009e02a805700e601d403b8053013e3f9401386e9146a01fc51684b90dce00cc50a810716c501fe019801f1429009e01387af00fe25844af8b29015204946c58a40824b015402b807300ea01dc029809f1fca01fc7f340a980aa015c039807500ee014c04f8fe5138a1a0c14d8225024a28740138a211de20c2c758890318ca157c5128bf31c1101fe013805500ae01cc03a807700a6027c7f287af12be2ca414d8225024a28740e18d0f17421d2403f8a211d623734522840d16ad01fe02a805700e601d403b8053013e3f94013829b044a070c6878ba10e92049403f83c31d4901fe0548a451b1629043dc805500ae01cc03a807700a6027c7f28027053608940e18d0f17421d2409283c304aa024c04b8c330f5e25845e481f507ae1cbc5e587a30bc21cc403f847f1452164c3db8a2483eb015402b807300ea01dc029809f1fca009c14d82250386343c5d08749024a30cc41241c3804e1ebc4af8b29053608940928a1d004e070c5108eb11b9a29142068805179d070e0198a150dfe0bfc6628e190eb61a7414d823d04823c147a58071097a2d7c1918155084a070c77582a8814715dc25c8a72813f027c0198a150e120a6c17f8819014629145ee8d331bee10c43b540a3813e028c5128033142a1c2440c82ff176207d452087b9103200cc50a82ff053608940928a1d004e34cc6c087950e9237dc3c18a21061634620fac40507b1028e04f8033142a1c2414d81250b6628446bd84b905fe010c1728102813f28b40198a150e1201dc03a807300ae027c02980a300aa07d4402880f148a29043dc85af144a15ac6db84a3160238844ff8599138a1a6c34c8d0f0bc241a43a58bc518250ed62518f6d13f507d65168033142a0bfc1da8a410e120a6c6c08d331d2a37dc0fa83f708131e8c6ff857683eb1b547bc8aff148a28a41eb81f487ef3afc5b143b5806628543848d2b13b23e6a1cdc55300350e463068b8686430efc58084a30d36374a15ec80311ea321c3b4895685433db44ff429f85fe0a7a14dc033142a0a8414d42ab8e1a086419e87a5189e338a150c033142a0bfc2da8a11053f0e746fd429b803e28b2108c15500e104960928a2d04220a6a092c033142a0e2409282110541049614f8033142a42a43848124853f0a7c108c31f0f4e084480d8a110b66289424a89fb12810a7e0198a1507120a6c516829f054300cc50a8f2906be0d7449f8a11022a08fc63f85b31dde289214fc05500ae01cc03a807700a63f9414d8a2d0422286401384212152288414f8d0f0dd2273c2a980051482190440c8ef50ce60ed4508429f806628541c48c56853700cc50a85af144a2d8c14ac10d1e522dd467d828b8a7a42a2108c033142a0a2c50885b50b6628b4512856b06923bfc00d90a91f05079e3848bba804f009c5168367006628540f38a1906f20db45088a1d0b5e2894086831d0aee2c2c02784b10a6907d63dc809f014618ac2f28c170fa1079e013821083bf1d9474c41d98f72206417f895f17461f8c2068b91214a072481681ef02fb1c245d84027806628540138a1d06da0dcc50c80471421009e0198a15004e05f4508804f148d05f60198a1506f216cc50c8a25029e04a62b58bfa804f1eac0198a150aea12c41a48b0b0b4628443208379004e42a47c18a1882470c7c24a8c0281432dac66d409d8c4e42da019cc01147a00cc1bd8a1106e228741bb828b143100ce0ec807300ea015403b805300ae00cc68781e70e9628e43a480a1013a300451e86ed02fa29043d7896717be098c1168a1d044a095c0918381143237a40ef869714420c6c21083c30e5e1cb47d3836502260a5c279801a824707d4508807300ea015403b805300ae00cc68780a1013a300451e86ed02fa29043d7896717be098c1168a1d044a25a4434812303ee027c1068a2103be2864189835d06c203e409480cd0885083618d8f4283eb01cc03a805500ee014c02b80331a1e028404e8c01147a1bb40be8a410f5e259c5ef8263045a2874112838b1d2e241c50c81df1441079e0ec807300ea015403b805300ae00cc6878c01147a1bb40be8a410f5e257c5d18d8f081a028404e896717be098c1168a1d044a079c5128fb90b6628420f3c56b00e601d402a807700a6015c0198d0f014202746008a3d0dda07640be8a410f5e259c5ef8263045a28743dc8cef0c4e08945a4812303ee168c2d384a9096212d408a86cb18c60c7c08980270cfe28e414a81f482fb05f450c81e7101a28b20f3c07300ea015403b805300ae00cc6878c01147a1bb444b817d14321004039807500aa01dc02980570066343c050809d180228f43768263045a28741898e3103ee079a0d5c31308023f8a0bec07300ea015403b805300ae00cc6878c01147a1bb412b8327041a259c5ef8e311bd206ac0fb8a1d101e07646008a3d04ae05f45168e7d14423d147ef417d980228f414d8a1103b21f74019810d0ab61c1c61e878b0a4605f214dc5b312ba2892106cc01147a01cc03a805500ee014c02b803317a6343a0ecc20d14822fcc51281d9145a30046ae41d9841a)))) (q (q (ReplayFast.packedGroup 6 0x42dc0fa426181be3f5a125c1f5039e178466d41f581422a8454b81f50bc217943c38e850ada2a520faca9701422a8412281c704422f2c1eb824b03e909163dc8c548443011c53286e70dda1bbc12241f584422a5a050c40103ea3f5c54985af01422a5a0fac0df03ea2a4a125c0df17a108867eb8bd0838f1e140e383710441091654c803d1535088654981ab0b5e2a5a0fac4010b5e38bc54b40df99c61e9c07780de838f011c3c28a690b5e29b40d5c3950153156c77a8b31204902860e783951022028203cc6a10972310c37040418e922c7201dc0a90076282403c8a05008227f402ece6f00b90496657801a820f338c81e403b97e600ea054c03b008238844fe403b80f228144f680a9008227f401d807b13bd00ee03c8a0513da00ec054c5b313b500ee02089fd00f2281401d86ef13f21a5437380a389722cb405186d70dc100fe6e089dc807b1a5418c8d251fa23b7201dc079140a01044fe803b06e20dec1bb89e713b6278c74b82491a1900ee03c8a050f5e00fc01d896717be09840fb803d13c637ac0208e3913f900f601e89e7007600fc4b38bdf04c207dc4b08bc9008227f41c081ab141202a44f8824b017d02a618989ed19261eda01ec03b007e259c5ef826305d6257c59480a9141a27b403c8a05008227f401e8ee701120d544f589e3081a0fac2d780bf13ea0e5443f40a9808227f405489f50187190c79e8bea815301e414a8a04811f12e43818b0d163501ee38184b9020d01e602088c113f901066008a05024a00fc020808f141a071c4ed891314021a24061819f13ce01e44ef839d00f622fc5a486d30d9e1d243738d3280f7279c092803f007a254c1a989e3061602a44f5407980f600fc01d8079007a1bb468e893d1132341c1318261054e0bb445288d706aa0d4c185841e833f316421e89548187030c0cf89de8187049448980c313ce0db44f18b6f053607bc50440c3821a030c62c41c7940a04940478a0d038e09140fa8f9f1f0107d615e89eb0c8632bc092891314021a2401f803d008207d45bb89b700361d2450481c90da624dc49e80051a0e278c5c882211d6a279a122c5b513e907d632a9022838f04641b9837906f6279c4f189df074e30820cfc37706e2278c50b89e6818728fc4aa40a987d60c54801826b12a9023e06189e7011e276c1b980a913be1bb40fa40a986e60aa44fc803f007a01040548a0117fa24f46838ee7011227ac69d89e281531c246db85b313d9023e06189e7011e27d4054836d06e2278c02389de815300fc0208cf313f2067c4ef86ed0f5e16bc4b389ed16921c1c6db80a8833f010401f8cf313f2030c4f3803d0e12067c044829b13c5067e020803f19e627e445f8b4917fa28042d78697160227b2047c0c313ce0494361803f007a01042ad81c70dce1bb437489df13f2013c12282d706aa22fc6658b49130a2ff4500808f0f16067c50442d7881a41fa122c9e706ce0db47a889e2838f049401f803d038e22fc4b38ee713d61ebc1b3836d06e2278c4ef83eb116d071e092803f007601045ef8b49183a1b444fc87490f221e2c175870913be0dc413141af871e0c72061c0c3035e071c4fa85af13da15ac49884a3096238fc6e941c78186043461e81c700360d243d38cdc838f030c70b89f10f8606bc0e3810d007e010419082d70f5e189c4b3862d169215dc5fe82451d762802190c6e70dda3f844ef42d7824a33bc3a482b18ab640620d7c9f901860aa41b381c713ea16bc4f68931096212d418f81ae838f0d9c0868125187a0ac40e38645027a19ec26285aa8563049400d90a91f720b5c83642a9808200fc67940c3807e01044ed82a913be0dec06189e30b6a16cc4fa89ed0ad60aac67989f8855718442518b430b32086c60c86be8187276c1bd86ed13b616cc4f6856b0b6a27d4193803f008233cc3d789f912c2259c6c484a313fe2f245a48a090b3227ec2f088371a3a03cc66a89eb0cfe030a154c9db007e010415489e306f233cc4fc85b50b6627d44f6870d0ad60ed42518fd316850aa615485b50b6627d44f68eff1f290aa61c1831306be3e0c49f8115003615dc08984bb0b6a168c32089f4824b04944f18815140a20644fa85af0b6a27b43c289da85370e4c1558709043235147b042958b5e27b20fac03f007a1ebc4b3895f16922ca47928d1c824b04944028a0c824b2054502803f008204941b3837906da0ddc4ed89e713be241c4f581f51412001449b8bfd140220644fa82950dce0d3214ac815140a00fc02085af183a27b44fc823d8e1a36da0fac815140a20444fa85af13da070e498829509620c7a092c815140a00fc0208cf313f2206440789f514121ee40e1896112ce257c0038b4917462ca44f58bfd12a60c6c5008125174d070e020803f102a281467989f90b6a1ebc2d789db0dce1bb44f689df0ad60c82092c5770ae63e6431589f081cf009c3de85e50fa216fc2e082b10a0e05b43a240a997fa280204fc7a300ff1a6c34c8dd280ef0ea43f24075885e20147cb4073954a2acc3db8aa680af27bc3e58ad080ab0a64148815b02a213b4038405388f6203c5b68a8b0faa1014407847b0aae0154572805314ea1c4469540558d2e2682029c47b080a155c02a805315f50156201840507e2203c3ae909b16c23daa029c20100aa11ec4078bcd15822e04029855f07e2) (q (ReplayFast.packedGroup 6 0x4ae0138844824b009c41040eb804e2102050c0271b19026e013803b108501f60138b1880f30fac7834077a0e22ac203acdcb15e101ce38884cc80832bec5588aed15ca2a7c3408dd8804339c48344015872a02a43c281c71396005401083d707d6015c03980211ec2011c0e380770f0a272c00a83eb0082128430d86e70aae338469284cd0a361a6425a84fc80af015c7c3404187ae0102039c6db17964032020c6db008212e437e8e6f05aa3e2c3d18beb1cc608843a48dc1021616ac31387e11f99010636d8f390f5e25845e4824500e62b445618aef15ce0c2c2af87cb1ba900861ca8075004212c484a4021872a01d41a28021008216a409690950926133c287826f067901d6020806f008e0e5403a821f00f21a64692407999c6092a03ac021072a31a2010c04100da00544e5878500ee071c023839502321e8c2ae87a70aee15d419e833f0426079403a8021038a0a4c83984a9097212d41e9801b054e3ce421787f90f5e0a8c3b9826d12c100860f2806d00f201f4218810b1e0e00840db407d900a3e7c092407983c607940e9806d00f241cc1e9807d09723ea203ec11906320a9c25485ab025a38ac38989a680f304640858f070b5612a425c82a680eb15dc0f181e503a61e9c3d1811900fa01d403c81b51e0e119423087811cc61cbc18c407983a641cc1e9807880fb15dc0e987a70f4604640e2907307a601e403ac07512a901e632c85390a82412439a831880830e5402087a70aee0cf41078edc80830054020807900fa026c05081c50cb204c46e140a180fa16a404d807d002a010403c89cb0f0a186c0238395021619646e185330a8204b42668345014201c4045818f1e16125c06240a1872a0d1415c878e8137168c03ec015008201e44e58077038e011c1ca84a9097212c425a807d0136072c03885a7025634dc107834481370e5408c82d71e160a9c2d3810b0036108c17b846080fb0e5432c85a1038a06d409c846101d6428a03cc39500f22554217809b039601c4177807c813725542178395100a1192045c08b043d01e62d18ebf0141010602081cb038a01c403c809b0b46028625a81248137072c038839512aa0bbc217807d900a118a03cc9cb038a005403b81c7008e0e5408c86fd0e0e0bf403c846300fa196400d8293084612a4153407d896a174c149407985fa1c1c37e81c70f0a1b9c4e587af12be2e8c4b38b4912c2005478a81c5039601dc02383950232114c3bd80790526189c32c853901360ad43988939014201f473c40a18616304431e890281370a541a2407d87a205942d440798ef61c1c37e84a9096a0a9c00d8991051209441744041872a010425884b5098e0b5c09e813f021603ac00d807105de083c829846080831b9c00a89cb0f0a071c3d7895f1746168c1ca86270082255421789a680833c544d3840d0fca3f3a00ac7ab20a2272c0b1804105523d8400a831d0ae61e1403b81c7072a09ac00d80a11bbe01e418080650b52189c07c82f708c210341a88ccb130a1f9403e4079872a01041548f611396005418e807905ae09ac00d80a10ae61e140e380471aee189c16a82f708c21034173809b1ece01c204dc1631bbe01ac6cd809b19ae177449784871ee23ce43d78ff912bd09ae2b9864b0b4501e64e5816300820aa47b08015063a1e1403b81c7008e0e5408c802503a60c5c7858079094e133413585c906310c760858bbc8633377c79c87af12be2ca45d189671692258473c81331f9909ae5a080a10aa2006a00ac16300ee071c023839502321eac25484b90962005467182d71e160a9c5a0826a854f377c15342a98082272c15442d781c234dc09c42a980de15cc1ca87ab20a2155c15483eb062a2d04050826b1ef2133428c89168553011c2b987ab20a20b540b18ddf05510b5665d84b912b216a43508d368553155c3d5905102c601dc0e38047072a0464154813905aa133425484b11c0e0a9a16ac06d1d9615cc28885190bb90aa62ab87ab20a215cc0b1811905520a9c25484d5025a16a2154c06f1a4a12840f486c0854f009c01d8f390f5e25844b3895f16922e8c5948c9705460c2c58e8c11082604cc09b852d001a2192151caad1556322c5334133804e00ec465830b163a3044209888f1caa04dc2968865010a02dc05a88a312062d9c1dc82a31ced01064e587ab02c601dc0e38047072a072c0e2905102660a9c25484b9096212d4671801b05ee0aa40708f0b1e721ebc4b3895f16922e8c64b82d50aae17243c780411cf10b567b08071041e0cf2154c4b119c60e547e181c5096a006c17b84b119c61eac82883950aae117419f42a7a0a204cc2b982a70aae1354098c1310b510a9e0e585730f0a0e547b0862500e20a9c1a2820f0b5204c47658d371b76134a153c573052b04ac2d4429380ca16ac095833e826707142b9826b02663de46bb4133862a0fac1ca842305be34fc144829705263a2419f81610aae04cc65c8f0884d70c541f584b1096a006c21182df1a7e0a4c0b041e983d2038434c821e8497038419f424593de1f42110c985130620c45e487af212e399a0fac3b1077205b463640a1884634fc16a846080ef07d403b863904d501de54a826b004e07d40508aa1048a08840e3824b17960f5c1308a930abe1ebc4af8ba312c224045e489a9064e189c32185bf0b822a8c03b8b5a84d7) (ReplayFast.packedGroup 6 0x2a52094c721070220646008acf0dce04a453586ed0dde2b2c56486951a4a2e3c3c0842b214904a66008acf05fe04a40ef8acb05361ec20aac15318022b3c1a38155130a20c43d787ab156e061c00f8a6a830f300456786ed0dde2b2c7108ac882ab0d1c40c879d0c4a0dc43a487e10fc62c74313840d154e0fac1118155030d088e17f839308c5055637383eb10321e743e68c01159e29ac37686ef15962b2400a855b1b821a543ad8b0100a2072469286bb1fa2088c33c8623042605542f5418786e23004567879d02a61ebc0ec818714d507661c981d8830f3004567879d02a61ebc4b38b490c4a0dc43a487e10c4e20642ad8187205a37042ba437186e2156c7fe4575959634a456645439ec215647fe44618e8204921b8c2ff14d60bdc17e8c01159e054c1b887af12ce2d2440c855b204a1fa433d8acb039a0724694807100362b3427484b50a850dc640c86e70b5504a6373879281df03bc55b8c01159e16bc1b88ac681df0e040948a530aea03ba133cac7180216d4567412998022b3c094868483070e0418990a908c2060c0d290a682530e041898dbf0ba639240f0833d00a204a47f78071011a0ae424a87211ffa36b413390a48ba70ff47b08f1d0be9054e0d781530fda2adc1b38c01159e0984529837306f62a54535831312c618343908819170e19cc2e98447127e152e0748bd5032d0cee105833b0a95174e17f84630ba642a2130c1cf07223d8413047ed82a606bc1b8cc01159e16cc33a8a5283b31d240ec4153835e30045678ac70fda29ac1bd8371152a1fbc6f980ef94a603bc469815307791fbe6008acf0fda29ac1bd8a53158e06bc1b385af0aea2ada3f6c1af18022b1c567804705e716d45294277834605fa0e1c681059a0fda0d7cc01159e2a041bb836d06f229ac52981af03862a5213ac2f304ea071413b41af98022b3c1bc8a5306da2a541bb8a6b156e06bc0868577147e1fb4812862c8fdb30043e5cacf0b5e2b1a3dfc2ff1d0d1d8e10c876317c91eee15e8ad28ceb19d400a443d8ff610f44aa8cf88c4b18944f747b18dd22b223d5cc01159e16cc00a8a528f3b256c56847879592058c5744783952616cc52645eb8bd60f423c0cdc1087d17ae61f829c8b971a6c7b2419781d2065a27ec2ff0eb633144b184fd029d069e17f8463131e34cc0d38dc084571a0460e822b0b9502ae2f580aa8eff39bc0f7477b9c76197a055c7bd122202aa312c7cd1e2a3674401875d0c491dce6008acf0edb16cc55b476b89721bf465485710aee40823b1c50f1b61160e17e8de689a70c0c5f0421d8d361e944b2821d09a6160a3a5c7070946156c3a584d7042e01423a5c7070946156c78e82a11a7109d613a8fe100351d160d785768e430e042ac8553215242921ddc2ff07751c4e4af8b2917462584758822702651c2e40c87208047008c69b47019a2e167237dc62b1746238c3f28927194a17040cc84008dbf1d0c07546db9c3207ba36bc251113d1b560ad83ce8b9b14842e646d385de1aca2e6c1c70b991b4624886b28d7b2f6c00d46ab9c1e14f41b081b5074119c66e88e7285bb0b74638466b83c6093a18bc3171d39198644e82448c8f12ec697413b81c634dc09d42f381da0bca31eccf70972193c75140f7871203dc1218f9c80271e7418383090d66004c86046378946027c684438f86ee0e3a314c7110aae135a179c39d05e5165e3a48c1e8a9703a42cb453584aa30cc3b0872e896f12dc800438f8dde08045d6427782122c3a13ac04f071e152c0388531092a09d411d81050a6909d613a82b904ed152e24f854b09ad18963f88f148c3b3ff42a985591872006a2c2c06f05fa0a4436f902a881f1bac2c2840e8c373c6c3f1461792ca3b5a2fccfdb0aed179e18a8e6c8b97088444582328b930dbc59e45c7880a32622dec4051f8d16ee7318cf717161bf43b28d748b57156c3c545a98a7a24ca2d0c1b51db1167618f81131ce5160e0378c448aeb03bc63b8f6301d1153e829899a8a5b20046c2451b81e230647b880708a231e8c7a980e8818f06cc063450f8d321a6c07041ff83fe0f8c4e140b3841602ca283ce5f05bd13f63d284b31b4913ee57d8ae917422bc2279cead20be30d2269c6990d361872263c73f0e7a03aa21bc5e7086d13166e78a751c522a7a253c2131be912767ad80ea891f13b439644879ab22af21ecc91112ee26142e085bf18220f6223dc24b01d511760e380ea88b33fcc7534027804e1dfa229c0270e89110e0138dd68077009c6e440378076009c01b4437804e00ec7a3440f80763df2200c03b004e23721fbc02700763a7a01ac02700690f9e01d8027091d0f660138b5a8237009c08d43a9804e268a1cfc0271c6d0e0e013803b102d0d5601383e6868b00ec766432f804e00ec31b4321804e00ec642431d804e00ec7d743198076009c4d742ef80761ec2057c03b004e02ba0cec02700760672174c0271e6d0b5e0138f34856b00ec0138ed4855300ec01385c6854f00ec49a42a38076398214ac03b1c810a4e01d802719290a26013803b1bdd09be01d887a84db00ec0138864802700ec009426b8076207a128c03b1045092e01d881a848b00ec0138b14844300ec0138850838f009c01d884c831f00ec013882c82cb00ec0138846810b00ec01380848263009c415412d804e212202fc02700bd))) (q (ReplayFast.packedGroup 6 0xbac32c854100fe2b2c04b843e85d701fc56589550eee2cb40d7c07f159625543bb8c0101222b441338a81159e2b24175800507ba258441a815514d609040d742eb80fe2b2c0538aa6834b12e4673409180fe2b2c0d282eb006e203c04886591b82194a048c80f034a30045678037158e06d40d4837101220bca1b8c07f159606941758267006e00045eb8aa686b301fc7378aca85d70d644aa41a580fe2b2c0adc037158e300456785af19ee2ada07ec61f06460f3c1e6815b052e378203fc0fd00fe0dc207ec431156d01fe1338a81006e2b1c6008acf0f9a054c03f8aa700ae0c1400283dd0b5e258455b8155034a1ba42f0856b0ef62b2203fcc01006e1f34567826715022b1c4da8431156e07c45698f1500fe06944b0896712be2f245a48ba31ad632941758ac90e860fdc6b280fc859f0b3c20042eb88622adc03f8b12834b300456781550dd22c4c564407f88622adc6008037158e2b3c2f0807f0c4e15ac0d285b502aa294c37485a716a22b220d2c1f115a600dc56385e100fe18bc31887cd1e2a10c455b8c01159e099c54089b512c2259c4af8bc916922e8c6b587d107c60fdc56481a5152a10bc0e384c71c3e2b320d2c431156e30045678037158e07c456985e100fe18c43e68f1504ce2a044b08bc91ad6259c5a4862f136a257c5d187d107c60fdc56483d70ad6189c1d28421063633ec5d38acd03be29ac0bf8d87034a274a03fc1f108622adc1338a8100fe03f654a8037158e300456785b512d6294a03fc7cd1e2a2b4c600803702a62b1c56783030ad6111c20d8d6502fa26143748ccb10622b2407e82eb094601fc5294447980200dc5638acf0b6a294c223815505d61ba456484a300fd111e6008037159e2b1c4da896112ce257c5e48b49174635ac3e88ca507c618dc1fb8ac88863300401b87ca885f106474d421f87d60c541a1833f0726087a216c6a50d461cac29c8537085a402a213c6a30e59015602a872c880702bc58e41f1900a07c43d9895483e320140f8426784ce0d1c01b8ac718022b3c00a82f284cf2a542018037158e300456785af04ce2adc5298cfb0a7a33a2201ca95006e2b1c6008acf0b5e099c55b893114a5099e01b8266876f0a5c4aa43a7959a2c2405787e085d7054c6008acf0f5e1b9c37482ea86e32fcc56842eb96022b2216cc7450c59093e386870e832f03a41db81968423213c39241af98022b3c37786e914d620cc565417d98022b3c7898cac81df0e2c18d8e0481870b9c0da8541003500de40c803718022b3c00f8a6b01861bb45658dc103922f046008acf003e29ac06186ed15961b9c68a40c382fa03bc568801f0ab620640618a81035e25840028aa7049e084478e82fd07da1e54383858503dd093e0778ad10c4a300456780c31502007c53583770ab600dc3a490b72142189c6778ad2835f300456780c31502007c7098a6a82fb300456780c31502007c535837702fa1ebc0778ad101862a044b08005035e2a9a108c77314a506be0be80ef15a218946008acf01862a0400f8a6b06ee156c40c80370e921eec820867282fb156c40c8b7914a6007c5358c01159e061c3b640ef98022b3c2ad881901de2de45298bf30ed903be6008acf103200dc3078615156e100c17e85b314a6073c85b80ef08cd04a617f817c81df0b9c812407d911e03f407d807c818b0c0c72a403781862a046008acf006e03bc5688129018a1c2c5358211159a1a5c0d78acb0dda05544b08005154e187c412872d12ca01541e7832316221afa108c0c50e1629ac6008acf035e2b2c3768155035e2b2c01b8129018a1c2c53580ef15a2189440c80c315023004567896112ce257c0028b4917462a9c0ef8ad30fee20bc84d866d03d9077e3768eed0d120b34694899f12ea068420041af818a206437985aa818b2b240d7812901de2b440a98819006e030c540855b008629ac10081df12c2259c4af8c09000a2f7c5d18b290e6e2a9c566861f04222b4c16287410e863c84127846705d6097c112861f0f16209437e8acb045a2a5418d8fa300aa1cb435180c506c9093e6008acf01de2b44021855b0c4a054c40c803701862a044da81cf039a0724529801b13561e443eb86530a3a049422f8071049e0914274908d0e5a2a543d2835c842320643fb8be3105d077e0618a811802080c56741af98022b3c377804314d505560a98c010f5e2b3a094c55b07ae03bc568862502a620646008acf0f161e44373845b1796178433e40ef806e055409480ef02ab206420286130ab2290c3c841298ab2206462885c70f12132a077c8190251015614b829100aa006c2748f0d042100de06181af081a030c540865b18022b3c0aa8ad303be2b4478a80ef0aa642a40ec8a95154e28ec00288bb1306423472a803681df03bc7fe41df83be38bc4088405088e184c33e41df9c5e155420241d988463b1a0aac0ef086210bc5ee801a81df156c07782d9204904a650787da81df113c228867a818720640a98c01159e03bc56983a7152a04a453580c315961bb411687af12ce257c5a48b2902aa190c3fb8c910e923fa45664155881a109c6e68aa6818703bc0618ad2825320640778ad305fe1e7414d81ef0eba04a42a185531f02088a094c0ef15a60bfc3ae8ffc81df1e740a98c01159e055454a872102521ebc07782ff03b23ff2077c15501de) (q (ReplayFast.packedGroup 6 0x1d2c4c6415b92021f1c18685a5061e056c05c464b9622171204fc09f0d71114654182dd09da16bc2284647949641fc1ea4643864e0de427c800514bd18fe2af8e6b0f6d188624985570999092635082491c4d0b8e74b82e302cd0b6681282d8806b1bac01a4003860e000a05cc79f0171069e37f81a686731a8c19c42d59cae0b5201ec6f700790606035818080ab0f0c02a41058d3204122dcc5b90c4118f62dc86588c4716e431145dd8b7241ca01bc5dd006d175e2eb80368bb3176401b416182c200da0abc157006d13c627880368c07180c01b46078c0e00da305c60b006d17462e8803682b3056401b415f82be00da2e7c5cf006d13ae27580368c13182401b463b8c9e00da31cc63f006d189631d80368c3f18e401b46018c0200da2ffc5ff006d17f62fe80368bf717ec01b44f589ea00da2bdc64b006d139e273803689ef13dc01b44ef89de00da2b9c57b006d15be2b980368adb15b401b43838f9a00246b540d78f9a00243e840358022035a001c003006902e63cc80b8818b0db406241a78726069a06fc7410705031e06f80c689fb1c4427e43998c7a3852019c30500650b5603d82d4807b0e6401e44498ade2502222c4490889184e3de8b82831b0e2c7b44181831a0602307cd9905b9130e2618c968bbf1c2432845bd80de16f22edc385191d0d36388834c826b1c0c09a43e780620f9a2ead00d05e5174e8128eee8b8f10a476f410599c60412077d0a901dd17163518646896f1bf425b40f78e0603da2c7c69f1f490d062c78340833f20140cf4079862a01e22d5c381214d166e3b28c828b0b1a746c145798e1a3e222bac69d0edd155672882f287330e643b145438d362c7a29bc6a116f513ee4f9817c89f332040be44ed98be0b7226dd09f05d5134681a8f1e898b399c17944c39b6a3c7a25eca0703610aee15d83a688ff176c01b447b8bbe00da228c63714fd113e3d28c56889b1a6434d8112888f1f143f2443f8f5e10c637488ec86bb0d741c083890001001e608800713050fe66008c0687ab300426243d3980213ea03bcc0100ed009e60080268083300402043c7980230321e2cc01208d002e600800a876f300439143a7980229d21d1cc0115b50e5e60089c886e33004579435998020e8a188cc01153d0bce6008af885d7300456042dd98022a2a134cc0114b907ce6008aec83633004572419b947e10a440940b98b7e17140cd80b8835f2a342f28a82835b08bc6a38cf30a561d620b1c5771e0103b60768d12829b05342e140c38aaa1342060cc0104d100260048f8b02c6113204cc4ed202d015e19186d48013002478a875d00123c5402b81ad01321a8c1db872e813303040d6800900ae3c54191809912a9030660081ad001200dc3de80c315f2015c78a80550f461a8c060865512aa190c14b8731035e403202ac0550e5d06b60048f15117a015a065c18f129d030e00483c300ad00260b18ddf0012030c0b082990d4a1cbc00481631bbe030c0b0832302be056416e87270baa1a941cb899700e2006c6a88db28187002416e84c28013058c6ef800909ee15e45db82eb0bba1ee478f83c71e5a06b2004c1631bbe0c8c00481f3079e0f4c5ca82910af62d1435e857b036a06c42ef83110195002606187b902c60022061c0c302c6377c1f68f4b09de2d7417990268187058c6ef832306b213d439483d5078a030c326435982c6377c1ac85df0e4e15ea1acc1631bbe0c8c06183d5052e3de2175c1631bbe13dc2bc85dd05d60bce6008af91f963cb480642eb8d4610e216ec1631bbe174417581610d461cb40b18ddf05d6058435185d102be0fe40b18ddf05d6058435185d102b214fc16e42eb8ba2058c3938dde85bb25b428c843900e10b4e14b84330d6d0a0e0b18036818f338c03284b1018e2dd20f2c1e5127509b6330828084cf15ac834887883eb0b743f583d08367144c39841af89f211fc289859a834b15ac18d8cc91c86044a0c3cd6f00e105f66008ab082b7137c26d847a814b0c4c1b080a51ce5055609288fc82a708cc0ed801109c104ce5f8830b0266003413641058d361a542878105070a19c207ec28303e901fe1848250806f01fc565803702b5026e04d862f0489029e3188d0b0fc1024610082c4806f0b4c01b865715a500de01b80911e26029c16981b30322189c6008ad100fe2b2c1338a81158e2b3c4da86f306b22b3404d81550b5e069455b818714d5026e4b0895f17922e8c04d87e0814f0b4c0da8191012a189c600803701222b440a9807f1596099c5408ac7159e26d456482eb02aa25844b3895f179200145ef8ba3154e029c39b8201159a1a740d78ad31e2a1d040be82c50e8635ac3f0812d0e9222ac46f82ed083a097c4e1822507ae3e9407e40a784ce2a040488ad105d605544b08005154e01fc5658a6b05e6029c56942f384ce2a040488ad1006e0bac0aa8961000a2a9c4af8ba317922b2416981b503220254313807f15962b1c4da8f130e821d0c6b587e101d61d241d382ff0dfe331425e8f4b01f90bae56482d3012a300401b807f15962b1c56786e70dde29ac09a82f285a7189c01b809115a201fc56582eb15a63c5432c851d097e0dc456482d30dce1b6a169c07f180200dc0488ad102a62b3c1338a81158e26d40aa817d19de25841698bc90e861d046b5812d129a1cdc3ab4371806e) (ReplayFast.packedGroup 6 0x351a013c17d00d206c4074800d00c202841b881f30d120fe417587c107460c3c17985ef05360b741e28f5f07ba25e42b1856119d63aa44a186310c5e10540c7802711ee3c3a050c37103e60df41754061814205f4006806112d60302030c069036202840be81f3074e074c18880e901c2106420d822d001a0bac1b887c107460e5c03082dd02960bcc2f785b103ce03641f2865e83cf1cf439f87c1098e0ea409681c7107a22ac3178ca5009a0bb46cb89850526225412e414b86fa0c3a030c00d05d60e8c03083950ca103d61ca80f5164101860be831507d60034175806903620e8c19f8651029601820e9c311074e0d9c1b783d504d20fac18a8061067e052e2878d2481c30e9c0f98311045a0fe41b887c1133e333c4c2836706de0f54660826907d60c546948bfd094e018419f86e70952188407040a1874e0dc40f9868907f2003417587c101d20e8c1cb80a102960c44209822d061e0bcc2f78efb1d522c748488ccf07c2262c12d84c704520a520a5c37101d200343ee8069036200041c281d281431a243e083970abe18ac2f188f90f423b6c21b8911082e105415782a50a0a16fc0a584df09ba028442a802683a707cc18986890f820e8c0f389851ede15bc0e941e7862623e42ae81d396a6195a006c0e900d206c41b88bf3001a05f471083f91a1207cc17981d305360b740028983133e2c742068311089a33c20e9c7c10fba0e9c00081d30622104c1168ccf06de084a0e9c7a50f46079c327400d80d206c47108bf300d206c407483a306e20fe40e982f3001a18dc25187071a12263459280510a621e9434d8c1902f7076430b400d83e61a241d2857d0f820e5c14d870905ba3edc191800d189602b40b081e9130a260c0bd88f883d315b43e087e1133e189c20685d9079e180c7a5417b8d121cf439f87c11792213c1c184c70262226c2b4847908ee0f02006c2dd0e7a1cfc2be8397126e2f24404838302f6131c006801110e905ee3e08b49130e1f843188ca5133e24dc4278689074a05ec0f484790e4905ee2b68689074a1f041cb893716922f2442789870fc2267c65286270c6207a439284e109b223dc2eb805f02f60e0c16e41e9859609b20e9c1f305e61f040d883a30bca3dbc4c18bc90a8e202471283d70aba159c0e984a31a1226340f4821d0b25074e0f98f6f13062f244c28cc10d1206c41cb829b0e120b741c184c70752092c48681d31f6e099c12b86f1171105fe210817e842718dc13441e98ad6128c4f48e2313f6101c28b806f0b710416313862b0ade168a051c6950dee028a074c069036203a40f4817d00ee0c1416e803d820a2f940b38e970e0e00f478588e083d3084c188830305ba01a40d880e91bea086c1ca83eb06020cfc69d81e91a4a0182109c96b01d107964b5831081d30c0403481b106820c4403b830305ba0fac060864d0bc205ec288821303ca03a4225451180d206c41a0807706220c0c16e80c10c9a101c0bd83011fee18642dc806903620d04188830305ba030432685190a22388c581444b828218ea0bdc6030c0e01c410d817b051a112c30c808c8c9b01a432681b088b31b9c37984588c770c041d181f1196a3c7c1fc85ce868301a40d8863b0c9a03040f3c38103ce0d042888e230caf32dc38046558aae329a327c3811b7e3dfc296464d9626030231dc0690362030416e830502fa10841808d09131a1a6c2268cf10c2d173e3cf87990c56392c3f0449d82c2173c34c87a880d31a9c05e80691b1605f21c2c3850181079680582df03c9116669481f286fb0e8c315855f1b2d050e37e82d480d31a9c0f880bd00d20e8c78f862b061d01a61b886a7017a07c4326864f028601a21b4c63b0af6006a0a1c143074609fc328430f901e1f543e98609080909fe37e830e82871b0c78f87c10e761ce434183970622104c4e582dd04fe0df413e871b1db61f9c2b182a3052a26144c18863111203ac4588ccb11960f6c6ee8b67197e0da40a1823501fe0d5a1bec27f05ba0c4420987c10d060e5c1be87e70e921d3c3a8849d074e0f54100845907b62e4c59d4459824a03ac122829511f21e844668d071cba0ee21bec98513063914465880b04960ec41ed80ea84ff0b7418884130f821a0c1cb800d04fe07f46ec855f06fa116424ec80f1cfd116618883a707aa089c5058dcc86fb1d246e087e7032226144c188b111962cec24e83b880d30dc435380bd03e219343278f1f03e60fe403489cb06f908a613f822886fb0c443e086831d72261445884131db6262c39d8739072e0b7454e83a706fa0a5407583db167632fc357826908b2089414f437d8d0609fc0fe8229845e2152034c6a7017a0e5c1b883a30d061cec0f88f1f0c9a193c1fc843703e61f044e582dd06fa1e843e488811db62ed44958b49081a08a403483a70dd608047018ea7167608941f38fb920aa194e1ba826886fb0d1c1cb83a30d061cec21b87c10e7208a41518295118a03ac32983a700d21f9c4c288b106f9194e1008b3b11662cfc2bf8e0284531a0c13f81fd0ca60e9c3758229166e215449e465384fe203c3e080690fce260c465865280d3203c03486090fa5194e61483b086fb16c41be8ddc8ca316c413444378f82157c2f188f91db6244420a8417086e16fa327c30513960b72326c6a7017a2fcc175430f897232a4686430d8c6e))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc2eb4147832a09ba011c915004503d61ea831114960d9c07a8711053e013c17f827903c6051a0a4c29f0e220bfc17281030eca04d20a3ca97009e0c442d78a93077e04ea094c71105fe025c2a88c2f020503d618880e194960f5432390b70092168414f40dd864e0ddc15d40c383b20f3a058c08d0c22150c1438b42815f42647ee835e80d71304680406180de01ac31140178d2a1bcc01f400d801a256c00680610ed6005a050c5fd0c0201c200bc0bd0142003403087071032156c3ca82f7003e42dc02882b1002e1512050c00d1032018405080bd015e20643ed86150cd2199450782fd0a8242a423340af98e61012050c707001a206406e8645189a006a043c819025101a617b82e50f21018600680b10186021c03083eb0e0e02842fe8601214601a2050c707103204bc2ad82b10f2a0b6c00d86250a76175c785857280c3003405880c3010e256c179881905063c7c057831106e20b74181815b00c217f43008f4b00e20bf403486e70de61c240f983a7045a05645a64069903236043ca81d90995018618882dd01860a0c78f800d0162021c4ad82f3015e0dc439f87c1074a01a4175839701c2103403080a104d232fc4598b49128604bc0a3848103e61a244b9855d0c3e176407a8a2f1aa62ff20a3c70903d104be40c86391dc9028640c81cf01f204bc00d8639014219e42ac8f4a825f073c40c82f7170e25fa07cc5530c4a19e2030c0c305063c7c18880e10836106420682dd001a02c4043895b05e620641b8839707ae0f9426381c70a3a01840e781ed003602860af8639079e1e9c2ec40619032018400d814903920d64232406185060bdc231835901420182070c00d0162021c061895b05e6056c18882dd06060a0c78f80af06e21cfc3e0806905d60e5c0a3815107ae0f946938ccf098e26146658cc11c8a0d4407c80e104d2074407d81d50495038640c82831e3e0c441b881cf07760e9c07084590902057c31c812e82b70b7440c831107aa0dac38482ff04d236040ec907e82a30c0c40c895b05e61cfc0a38cbf04d2073c30f8676828f0a0c78f87c1074a0e5c45988ad12862e8c59487e7069e0d4431380f901ea220c34481f30de612040af81c9025f10940db40f58aba1e6c2b185610bae136439282c903b61b5a043c0c30162003405e85ff010d030e05880c305e600341f88e2e818701a4175855f01620e94188800d06e20e5c0f7873f0bd204bc78f8147074e206406184c710d6074c07a81cd039212040f9822d02b624dc5fe84a90ab61e5426682fd1ef503d61b8831100d202c41d282eb0abe07bc39f85e9025e3c7c0a383a701860e5c263886b03a6003410980f504d212043e68d15084a024c40c8ef50ab219dc0c0862281eb20642ad879505fa120408c8171084a1a547a5807108ca05441ac80f5062e17aa109c37106220e942af85e91e3e0e9c0e98819042e3d2c0f682b10ee21de20e9c3970de611640f9815b126d030e097800d028e07bc0b481d3042601c40618707042f156440c87950f160bdc5b8801b0a8214fc6bc84cc8187156440c81c9039e014438384a105621e5406182f70a7e006a109c81905fa075e2ad8cfe83a705a4006881903de02c437984810392074c2c1807083a700340f781718de612040e488191a0234546bc40af801a20640f78371072e1d241fc86f309021e343c5819105fa1564057807102d2131a0a4c70910320bfc0e48bb11bcd051e00f800c825f02c415e800c816300340eb80bd016220642ad82b121361da400d81c916e502c61b881d705e61cf439f807702fa3bc403482eb06220e5c78f8413016217a40a48985028e0f8458e8c1117e2131c3a88635038d02c678f81d705e602f403b817d1de201a4188800d06e205c410986f30902074c34786910e2e1c7c34a86f308262c741758397130a260c09788cb07720ec40b687cf0d72131c245824b016216320e9c191072e1e8447c88d1130a074c20983b9076205b420184c6842705c40be83111e3e104c1b881d705e601dc77d81f284233d842ac8ef482e3003430f855d02e2187c2ae88190d6a0734300867682e311ec2ec85fd02e2168a0f4c459074d079e1b5826882e3120c0b841d391f226140e941d792b600320e9c71b163905262af8e4511f21a4438f871d0632233a0a3c8cd130a0ecc1d88149028e1c6c13e80eb0fce18cc0e34159881a119c23181cf06b101a6006806911b602f2034c30d001b00340f88f1e804f030478585da801b01a40d8800d004e052e05180c081d31f045d188830e2e1f82050c6f90d2a1d9c12082f50dc61e3c26086b880c31c243ca8d050f1a0b9c17083d1079a05643d28c7b0bbd009e03481b101d2003403080a1004e0dc40f9868907f21f042b7814b07e21f64305860900e2085c17885bd06d209ec14681d3081a0f244cf847b1306136410841d397661e9424e83ce829701a40d880e9001a0184050837105d607cc2b780271a760b7412b83f907460bcc0a58311063610841c4835f1d7a24fc226811502260da415b801b09e2056425d85d71d8212220a5c6890f820e5c0a58983133e32946b28419031e071c12288f7098e3a841f280d912ee25e44588e4511f2250c19a82a303ae13820a5c73d0e7e1f041cb8bc910123a8426383a9024a0a54486814b133e32946b284190489052e4c28cc10de2) (ReplayFast.packedGroup 6 0x91e02980090ab61ba456189b10f5e25844b3895f000a1cdc5a48ba316521d0c5528abf059a091c2ae879f013a0fdc0c8908d15260c6c6908e430d46044c40c8421187a0d94034801a848f014c00486e915861ebc4af8ba312ce2d2416689610e6e2afc0028aa512060c0c549824700a6002456189b10e6e2afc5e4874312022ee41fb8635052a1f92123c56f0566091c72190b2852b20641cd81990c9105de53f83b9062d027600483e5179605dc5a7404983e201241cf809d0ab60a543738f390b660a8c52b429580a62b9c2d98a5707721ebc4b08bc9000a2aac40c90b7039e187c81287b707ae07b208cc61f0d9101261cf83a900921ba437782d880930e7c04e83a902320ee40248af10d0200244e887af12c224b45e480050f2e1d043a18ea1156a03ac14a890306060c2455183e7059238b4359404980120ee41cf87af12c2259c4af892d17921e5c5a48ba316522fd43a18ea104060b64340874100c60b3409680eb07ee223414a908d0466240c67984a900922d544b58a6485b3156c53887110547013c02484d70962319c803411980a62bf4577805300121a0437489cd077204643d7896112ce257c3cb8b4917462ca416683bb1206157c2b182a30c3e0b64550908d05c90eee029830506062acc4b58aa0877303741d8d0b700920a7c2d0907e875302741cf83b101c20ea41d9c01f1e710ea61cc901300120ea43d7896112ce257c4968bc916922e8c5948bf50e863a8484685b3038629621d8d01307320ec4374906287630d1c1d483af803e0b9a1d4c0090f5e25844b3895f125a2f243cb8b4917462fd43a18ea1040616cc52c8a490d021d040318cd9111a08cc64d80428737156c6d0867d0cde4092167c81905fe0e241af8213205a08fc1cd8ffc813b014c547839f059e2a341d480e114f61ebc4188d55075e17a42af805300122694546809d07b10ebe30f90b6875306746aa420380121bbc100820312c224b45e48c090f2e1d0c750874120aa03ac1f386d281230024062809114c90e7e0a1839e848f187c2b785a682872ffc37e81431b82091a1cfce6f001a0e7c73780531f690e7e73781ef0733014c84242a58c3e0a921acc3ef06b1074e3ad81d286db014c38c40bd80a602f2187c0531f99090e37e881905fe090c07b838900860d7c36c90108013014c00442ad817e3d3c15685b314c229345138a58855b2b145498a271579014e4ad805283f7076400d81c908c906761c580a882e3386c534405397e6014a051c1fb04bd014e0518053001a028e051836d01d3005406040a38146014c00680a397e6203c0748bd7075e0db40b880c11b8a114482b84fb03e2028c7e7839914da289c56b40e997e60c3c1b680e102e207c41d4819d1f9e03042d78dc50c5639bc0a18a7f157629a455f88b50aba0c0c074895e833b0ea40f8836d01c205c43e68f3907621c542d78dc5136229fc55d8a69157a0c0c000843b099208b40ce838f12ce270c2858bdf055a05d41cf43b182e22ce42d78030875307c4407817115062f5c1d4436d93960db21d7c80f02e21f543e9848508090e661cc8fce86db362c5f9843d06da05c477183a99f9e420c1ccce7d09f50e16060862d161604341c586aa86fb36bc1cf437785c603021b6c053001905c65f9880f06d60d340b8436b803e03021afc1c9085611a21acc1d908cd0d46738859c868325ac5544335a15202ba0edc69703b613d4804431983ee0402171c2e30cd63a5a18bca5106f229fa0afc56f06d2057a17cc55f0bc6199a0afc2290bb2057c00d42f5818e258a178c7030d3a0e62173d06705750b96431824501fe134a170c22f050a216216dcb270a910b662b7862c80632ae45348e33157a1bb4132402f818212e46558d0c805b00c4016802f1d022692167cf0315090b2e0af86390bb10b2618d8f2908660b6215ec7c30c6614942df42b783420b3a159c56f0c3e168a152c56f16350a7625c82b3204a023a149c2011c9d0a2e192801a850f18e400d415782ae176213ec29900ad032e065875680ff0c1c03f427b860a0a9c18c889f1d9204aa13cc4a90b2d003e0078475055109c6351848e84df13bc01b8135826a057c816426d886212f2133c54b00e109963e1862b19dd097604a85a8847b08f4006425b8f3e0ebc2e0424199f61a4c1458930845313d42eb421d804a025c272829c842f17f40508f6105fa034c23542138e2209c20f4cce31eaa02320e5c7a50d4a1a8c36e416189de1cca09fc055164104d609483c302c104a627b8426821710643aa82310c3503d63508d1a81c30f5417f80e105ba04fc07a8367015204d43888149053e355c08583a3020638743c78c3304723a94402880f0252155c26882f300460076795801d001907160028ee8803b15dc398882502fa3eb427b80051a6e260c00e85a680471c442bc863700e2072c011410b838a042a0f3cc3304c9076e148843903b2174408b41d585f20fb41488df082b713d4804872702b5074e4dd869d07861cb427a84f709de076400d8f4b00ad07461918cd2826b04d404a812883031cb478284ef00e1038607083d505fe04fc388829f01c70efc70e81e31a6e038c6c841718292355a070c4db01ea0db40708e64827f03d452581e705b9008e0278c37021604fc00d802303122cca085c10b186d056e050857302b313d431285d682a3)) (q (ReplayFast.packedGroup 6 0x1ee004805315de1ba43d789610d02308c4818ab306062a841c4842100523af41068be9044a04545d0801b0e92192c7ff40138012014c57e802d15de1ba402487af12ce2d244af8ba302ee1a041668961120230244968add151a273400e857d14ee352c0008feb209e142c08d8303154215ac03d8013054b04d481d829d8c0609ba009c05300122734285811b06121e7c3158bc7055211c400940498092200c5df801c84bf002437487af12be2e8c4b38b49049a0f84696424d80121d0c3748681059a1d041fb8289136506860298009181224b434086e9139a063c110894700fe240c79882a703fa252a024c01f04be0684024802d003a093421d8961000a0a5455a424d8092068412f802d003a002421d89611e7224b45fa895f1746259c5a48819053a1a04166824d00122f243a18191039219141fb8677177217ea0e1c819205a1e2c3c6855303850a7640c843b12c200140698aac84bf068412f8a7d003a0a5640c80d284bf2a3c0168f39150e1ebc4af8a63165206844798a7b003a15ac1a4824da05a074e40c8110834307bc02440d387363c7430682fd0222034c6f3902c8223156c857839a80f7014c57a8aef0e72380c4e68b49005611bc009404980a600b453b8a8d1e72007421d896112ce257c4968c0916922e8c03d8053151a29dc5778d4b1c06142c38a80491566122c4e6811b06062a842b5896b069240b41e185d30d9a0c92024c053139a01241be407b80a60024577868115fa0b340bb8fff19de1f8c66881a11f221002001c2a70b6a000a016c1f1005901261ed8834805b0124016801d054a093403d40f59e560b7a03dc02d00920a9403d404980a60074016811115ce03d4000804915550446088877f00a6000401682c9098a352c02987af12c2302455989cd03a62bd439c811b0606079e16c8aa08223007401680f58bf6079a057c6ff0ae21d6c70c857501ea2d7c8128110805b02bc016801d046e093617881ee846f1bfc0f7875b1ded06de02b801a815f014c01686ff003a02bc2aa856b05a902be37f855b1e5e14dc14a829c80f7014c03d8554805b00b4029877f15cd00b6016805315fa1cdc7378af6812320645f19024805b002416486c3003a15f411b87af015e25844b3895f12d224b45e48c0917be2e8c5948921005a0b140f787370e861d040028bb901221a74092825f14ca299c3ad908d13760f0c02a8321048a0934206851d0a4218cc00d81b714da179433185b5088506de2c7902503923bac0db425f80121d0c3d7896117922ee43a0812d11560bb409588e7111a049439b895f16522e8c4b38bdf125a0804008825f1386423411387cf048a0a9c31982b4858b002402987af12c224b4604802d12be2ca45d186c31a962a84181908d059e000456e811b0c561ce4285850d0cba0ad211bc0530efe1312057c009068e0b24361801d0afa1ebc4b0896712be24b45e48c0917be2e8c01682e5177207bc39b87430e820014096812b111a22ac46f894d11ce00440578a6d0c562f1c0538bec8023080416282ed04be08dc00886870da102be40c875b0d3a299c18d842100aa26ec3968fa3207618742748455015d0b9602982cf00022acc16cc96b0aa90b3e40c86fd03ce156c72942c980a61dfc546429597163bac6e04203839a0d620f3c6fd200e3d040288dc1096e1e4c0e1c2f7003500e600481c2803b07c410180391e3e0074070829505b905264b58268803b07c4029820305ba00e417580c100960bcc1d181b11e3e0a2c0f9829506220b241d3871105fe0524027829f073a040c70e81e704723a9400e42c980121a043a18201081d0a56060824712d603440be427784ee3e8a07bc38901ed0a2e737800c84f30d0452a42038072080c070828b04f229fa145c03904060384732827981ba091e1a680c081ef113c07b42038072080c53f8abb052a014c00480c115862ae44d88247157a1ba43d7896112ce257c5e4800516922e8c5948743070613ec65283f7211a25ac549424780a62b0c7378d48840700e47fd80391cca091c2d78ad703e2014c00486810dd216bc4dc8add01823f3c3d7820312c2259c4af8a6d17922d245d18b29069a1d0c75082cd1b8a421c1fb424780a600e473280c10b5e01ec56e89b9040629b2024c1d303dd00e601c804903cb0b7400f83a706ce0dd40b1c0a904d100e60f8803880970c1418181e502f900e61cf8049036207cc025803882830bfc021881907120d7c109823f047637dc81281628073002401c855b00920e7c0d881f30d020bac16e8141091615fc2c58903110624dc456833304020e9c021827900e5050601c839f009206c40f982eb05ba216c00486810402380c1c6892b0b02220a01cc049073e06c401c812783e6012e375885a80730b7478f81f30072014c1838309072e0bac246824b107201fc45485870b16122c1818311060a05f4180855b05e600343a186b107ce0f9419b88b311622f7c5a4801f074e3dd416182ed0096013412f84cf024e08944258fa7096a0504145403985ba0bac0f986810072014c18183110f3e0bac17982470b1a242459f82c90d6500e6004805305e61624196832b1bda00e2164c00d03ee080416783a6854710840be40d980120f942fb80d90cbd091e2f085e9023105de00487550ef901260248abb073e2af42438a7f02ee091c14ac1f11589) (q (ReplayFast.packedGroup 6 0x29e40538aa301ea10340ec834f030a147411780b70eb2356c12840f58dd203d420f834f030a08bc05b82a704a204d414e846d03a103d638a88ef0d0202043ac83ad0d95029e2108d87022a40b407a407f86062a8c21083010dd21ebc4b0892d17ea259c5a48bdf0d0204ac096812500fe2534236895114f20c3c100845708da1ba43d789671692029c12284ab19e6307c112874906ca0f0c08940a78e2a0644040902d0eb20f0c1e9811310d9027600486e90f5e25840028681125a2f243a1802d17ea257c5d18967169224046048049003a15f43a082cd00c602741c18039025604b402f813101d618c46b2885f1116228c47b8cef0fca25d41428749081a066405380cf01fa041408181ee820b00242b285e509c6170a081c0090ad61ba43d7895f17461f94206857d1d0604d414e82331e9633cc1e784770f4a01ec43a40fd955e2a4407e8a66819f1e7c1c780cf041103f60048389005211b427181290bca170a053c00900921ba43d7802d12c224b45fa868117921d0c002895f1746259c5a4809d070600e43188d65120603f40048301003a15ac3f2840d014e07bc09a829d19a503f600485e50df5029e1808ed11c221ed204ec0090dd21ebc4b38b4912be2e8c03189610e820014340892d0e862ca4604873715522b64053809d120600e409680eb03224234451902d152e0a1413c8421019e29b407ac38905a600a400d86a31a61033e10088531c06201c239824a814f002437487af12c200145548bc90e86257c5d1896716922f7c1818a97014e0f945dc8bcb026a1784192815e814f0c0c54b80051552108418080630e821ba401c812b025a064403f88ab205a11b417683c30226361c1b2829314d90046004801300061ba434080490f5e25844968bc90e8600b45fa89691242257c5948ba312ce2d24480801d0afa2a3c5418741059a018c053879f00221c142f98a7d0e6e07bc3e883d702da05cc06281351f4629ec09b824502ca033c44288e51d06095c102827281c713dc313847a819f29ec3cf8a630c1e08b41a98477016e15a2062c0090be618ac2b285c30cc60b6c27140a7801201245418a8f00061ba401687af12c224b45fa895f17921a04009801d12060c042b580110e0a17cc53e81ef0fa20f5c333809b826a0f3c16f81d906d200ae27a847a802300245418a8f0dd21ebc3a1895f1746259c5a480390c62358c6778a7d1c9a0024029874115061ba401c83551aca2f2c53d85e1035e057c09a83248007004c024802d003a2bc40018961087e1ebc21d839d0dce0bfc0718dfa8007004400e857d005a012454389c115ae2f24604874107061d0c095885f00561b9c79c82ff00062614418843f0b6a0d3470e820906322a6a001c009003a15f40168049150e2b5c008802b1e720bfc3738005155a1e7c00182c1124e026c54d81031caa2cac21f409b8712108408284b10051000e004801d0afa00b40248a8717921d0c4e08ad70e820e0c0988011181204ac01586e71e720bfc0018e83000a2ab437781251292236444482350e6e2bac05381350642026c206841d087e147c1a383bf1c3a040c19180f4813700244af8b291382049404d402b8012001455687af12be2e8c594802b018a2a6c4b584fe805700245e4874313821d041c1812512921ebc4af8ba300561cdc053402b80122f243a189c10e820e0c0988901000a04944a480eb10d6033c74188890256217c01582350f5e257c5948ba301372364431879f01360c8420e8353016e16d407f40cf80121ebc4af8ba30c56099439b85670bca249c3ab85271a160532015c79f034a0e3a008c01d0afa00b40248a870ad62b5c00886e71e720bfc0158961087e016e1a6839d053e0efc0278103047204ea015c0090afa15ac0088f3913822f24002874107061d0c556812b00b61aa44814011801227043d7896112be2f240028ba316521d041c18743155a0494075812b12920044538802b00b6240c33f89390d060bbc09a80a700f6189c317847b1a1e13bc062903b153501ee0048cef1f321d2405684f70e6a11ec14b836880b72704181807f153611b41c48421005100ae0048ba30c561cdc2f280a70569004600487af12c22f243a08743070604ac4738125114e222441d80eb12be2e8c4b38bdf181224b4100801105860404181890305de033c026401380a60024024802d003a15f45468aef15ba2bf437486810f5e25844b3895f1812213c5a48ba316520b340bb80130ad601ec3cf8f3101fa0e940a981a1154204dc0b2818f010a3a0c47b88a3050200ac38a80090dd21ebc4af8ba30d02259c5a482cd02ee2ca43cf8137031e251c0b288d510c225846048f310e8e016c1f48331034b16d4104402b80a6002457e8af51ffe00ac23b84e08343014c5778389041a2fa41128ba1034a3ffa0a9c00900a61ba43d7896112ce2d244af8ba302ee1a041668add1ede054c6b281e681fb014c0048aef0dd21ebc4b08c090ad601ec3cf8f3112ce2d244af8ba302ee1a041668b2911962b745598d6302ca021443888a303422a848328eb1111e267c5e3822f01f90686029800915de1ba43d7895f17461a044b38b49059a05dc56e8d6302ca25842b5807b04ae213c2be834702361c540a98e83045612a4498855482a715940d0411b80a6002457782cd0442222c0c788f715ea3ffc7b78153193d) (ReplayFast.packedGroup 6 0x42a2008c01100061c2405c84a3013e00a62da80d48023000c00880290b963db431b870916022c4c1da8b250d320774602824f0b4e097403881d90c0613cc31e402994763db431b80af07ba0f2a008c00300520042066c7090b3227ec0ee8cf10d7100a621083890e123edc014401180220c141ee856b015f21e415080cd0bc20682008c709155209d43da400b933e25d415b8c9e800707c400580110006038c00e8237059d002e00880030016049c0d840619e0a061a02bc0970ebe187202ac4211965002e001800d00063c7c00e80110ad6000c16e81b101c60e5c40c815500c202bc34e875b074e002c0be89bb0786015478290250c3a015c78e845b0ced002e100800510e6002c44989830bda111c0828147005a18d4163824480c30074008800301c606c40aa87410e861c5416e81f30d0206bc14a82dd01c60e5c0be83c5060a21cc4bb897103fa0514464856500c106be0d881f301c61d043a183970bda00b40d7829502f906be3408005126e260c1188177051209140bfc635088d055640c856b0bf6187c01586770bb241e42d3401183e20042085c7430e820e0c09240079e3e0b740718007000203dc188405b8e6e0dc2008c0030362007402d8011051607ca008c6e71e3e0e8c36186eb074e0124006826900220b72041c11d12a215441a5405f800a22ec0e286c71d61004e07180051306111c003840d12a20c42008c7150dd60e9c07183970d5e004c0be802b002225dc4b888b1174626ac02f40118c56038c2f28397002605f43a087430d020e0c06b802d07ae0534665805f13062624490810b0a3a020c08e8311060600440a2411d8636361c2e38fdc82170e5c07185e50c5602040aa82450cc606e408e84d302fe0c42040c081037a0554331405f805a18ac2f287410e8608240d7815500be091448d810a829b247c4c28209035e0554122810b829a198a009c7410e8600140098983005a08246b18289048a1d54082405b8006016c00640578d3a3e8c0fa86e50b0a163c5af81d900ad016e001801d0362016c73781f280130024085425b8012096a007c009001d0186004827a80a7014c03042a5801218fa14ec0530b710a4e02986228523014c321428580a61552099c00902650a0600485cc84e7002438941df8012077a131c00907b108e60048e54846b0024846423380a60e1a118c009059908260048ca4840f00246124205801238920f3c0091c79074602983c68383002429441bb80122f2a0d7c009124d0696029904e8343002432f41998012333a0cac0531b3506460298ffe830b014c2ea417980a62e920b5c05320c9057e0298fbe82a7014c2624137801204da0a6c009032905260048504828f00245f84145801223e209dc009110504c60048902823f00246b2411980a6273208bc0090fc1041600487e28207014c57a410180121f9207ac0531541038e02982f281b7014c54640d580a6297a069c0531585033e0298aee8173014c56e40ad80a62bf2053c053081502760298ae6810b014c53b407f80a62aca02dc00d1e3e0e8c16e857d0e2a01fc015800900a60e8c78f83a50e2a1a0417983970e82016c4bb897112f625f46608ba312420b340bb805f010a071c4858053001218ac17985e50b9a198c0df85b6810b014c00482f307ca17940dd81451aca05e418880d50291017e004862b17461f9447187410e86179402f802d11ee09146b28199020a1bea02dc00900a60bcc3a08743074617941d28f1f072e0e0c3e8802d001204c4438812b0c561a0402d891d126e260c16681770fca055406d824480b700244738681125a016c71289030922423c153405b9202302449680b906560ca42818e80805715ac02d813503b215ec015407f80a6002434082dd05e60e5c0be8005126e260c16681771ac6021412288a300120f741828743005a0e0c2f989710cbe3094464816b11d100b63a18460802700241ee83050be6035432f400383e2014c0018ae703de004c01683b300a6004c40c800315ce2a1400e87af12c200140698aaa80f717ec08c405b853a04d47a58117079e0a44191807109ee181c01b401380062b54016801d00261b9c79c84bd00930bfc02d401380a600240018ae715d200b45708a85137a1ebc4b0895f12d22f245d189210706329400982650c5617943098f6f0eaa114c28486630b6a051a009c0530012000c5748ae7005a2b843d7895f174632945428961000a2aac594801d0ad626f41b6829d026a0a947a58b951532407c009842f026e19fc345868d048a09ac05680e300f5004e029800315ce00b45708a85003a15f454c901f00260f8c15789c2802700240298ae70f5e2584481895f174632942178b29026e059474181c710ee0914442885d17920e0c4b4892112ce2d245ef8c091fca0d142f885090026081c0d2810080271f7c11682630cc60d4c08f81c080230c0c340812b025a0a9c45181fd05c1000e0f88049005a007400980030022027456f86e90e821ebc4b08bc90706001455a892d0e862fd44af8b2912ce2d245ef807f019e03d453c80fd1546108418d80a718ea2bdc112874d174103f66b3823107a503d6340820108ad033e02986e90f5e25845e4874307061d04096894d11be228c09580eb000a3f3400486810dd21ebc4b089030ad6217c55a895f1652259c5a48c09125a15f438a8285019e)))) (q (q (ReplayFast.packedGroup 6 0xaec00290670ca60b72002c00301c200440008243000a0b3c00e400183e20004003800d0022000c07080f70095001e00080030022038407b82bb05ba0dd41348347003a0edc003896b02f900060f880030022038407b80dd05ce000447d40118022000c0cf80e08023004400981e50005004e008800306ce02a41d740118006038400c82dd0026013c1348375074e0044093800c8023006478f83a30026013c008862b01c6179416e800304d20dd41d384f907ba07441fc85b1013e0baa008c00306ce038416e826906ea0e9c17f80830aee0e8c07180d909f2033417585ef006607dc109823f06d202bc2d68d41022a044c00d84f10021013e00c82dd0006038478f896b02fa0d34068401380320e8c78f82dd0006038400e804f04d20dd41d380930c56004c38880af06962dd468185510185004e4a880130545024e16e800304d20dd41d380e1015e340c1b485c7063e048c3038448809f0d9c0868cfb126214f4053863d012606a40da813d009e376a053ccfb06d204344b5819b02f9020e11d90608033006404180a7018103662108154815f12c425a90a912a1029e00182e7015e0382041c0a717ce000c070834d01b9006600e80a709da020c001801d014e0b9c070836706f2295c5308a5514b218ac37480d906360064210811d041a25441128fc914b61a8c8168d3081b30de406a8a5514c20b9c2b580e109f20a446158983081a3dbc4a88a5b096212542e28b750b46030e08a863c81070074053808318bd00e65e487051ac600e2041c01d014e000c1bc8a5714c2295452c800305ce15f407087110186108404140c38dd21a041bc899d01aa419c070834709f20a4418289371306018c1048d63044209140b288ef021625dc0a28e83075a08aa053c00301c20d9c0868cfb12d60904498853d2152383c18f80ed014e0da40c6801b053a0bfc0af87fe814f038451f819b01ba29f2047c0510e0e2c942518b130316135c2ab829c8113034c035c5af017100462588d72800707c400140059032073c1c58e93000a0254215810906be119409c82fd031203bc05340058de63704747400380060014379801100d619140a18088803310d400c40898ab612e40478f8480d7000c3798d7f0d2a370400d901d19ea000c379806b0f1d021e2d986ed1491017e32281c910320e4433b89991bcd00160088003000a0224021c03b0e0e2064061804300be0144054804d1e961154757405f81860c34383855b1032135466384b50526006c17b8202809b206485b81cf03da4092021c0c3061a206404382ff00860a4c0e687710405001600280110077072440c855b16f90016002800300221c1c0e1800c800b0044001830d01b21784044800515e202b45478ab5021e2b141ee8873054a07dc344805f15ed001600880030112001406d807f061a034c2af8305019e1c1c0e18191020616944b089830f5e16cc58e86ed01ce0352002c01101b217840028a87000629f44d287070bc2070c544803b0dda007c531403b8f5e06ec4b3895f07c22d245d18c410075001602683dd10e606ec0fb800480bf1c1c2914005800a260c001830d00be41ac85b819d0c4e372a02fc6ed00be039c3c1814102e1039e0ce80a9073a2992026c003061a2a945568707038601343d785b30dda293c1d88a6681b3004400180c38ab62064339902505ee075a05aca69157e1bb407940ab8d2e04d40ad81d902ae147c8168573059617f40ed80a0809b007c02640898022008c001404d92c2259c4af800516922e8c5568a6703be2aba011c8190c3e36840eb82fd0141004600880030046052a025c59f12ca38e2011c0031c4200460018011004600040c082dd1e3e05f417583a3072e038c2d880c1009625ac383804d1306039c006404d86221c1c07183a703e60e5c006811f041208b406c85ef01ce224c45d8b3d011210640e3816510722294433804d01fe271c6728563016a06841eb83e3018603ac31580ab022e1b140a240e78e2a17bc3538bc91202035c1eb80c30abe18ac07340c38ade05ec06182f706d106060088fcf004600040088187036e2b5c5418a6d0dda1ebc4b3895f17be2d245d18b2915ae29b437680b90b6609e454b8f23085e08d40ff81c1030106de0088023000216bc0c341af83be29220c3ca7f157a2a9453486ed0f5e259c4af8bdf17462ca455c820914d21bb406980c10b6a25ac549847d085e08d40ff8181838e0d1450f40238022008c001417b8d2e15bc0bd83d71e96081c13781f70a321b020bdc56f026a030c5ca857b06d214d40ec876120b9008e17f870901820e7414f8e1d009e091c0f18255012e008c250862882af04d428f872f0e5a0604094829709ea0fbc0db412783aa1a5c210811d024e25442fc8fbb043a3d2a0aac56f1b0e04740938951089a3d2c27884bb09361222093c42112d609da061c13508f613dc27a8323018500460088003047a0004093817c819b003404fc56b0e121a5c6708c4b1f6e129400985df0c4e18ac30381568023004400180cd013e14ba066c01100020332093c09f00050336001809f019903ce3d7896712be2d245d181de813f15ac2518707164a027c58089fb1d5a03cc3d284b502f61b02066caad14ce1bb43d7896712be2d245d181df1c3e2aba008c011000618dc27640af8ad61c242518275076a2c9406680f3096a) (q (ReplayFast.packedGroup 6 0x2064383855b03ae0ac426a82f705a102c6383803b038502960d58000811f000414d8313070202a474680a50aee348a018c00112c22f24074800105360c4c1c0808f00621edc1eb83770679023e000829b00e7030400083810626059c67482e30ebe111419e402380e6008c001401180020a6c30f838100221c840528ced1d1a167410d80a11b5214b476584eb08fd01ce000806901d200042b78313070901a600080030ad601a4155807280eb00042b58611168601bc29683fd0436206417e8619057e338c61990450162306428d90250d76164462987751e9901ce00080030c6e0a6c0474069800600042518b25018a146a027c001155216d43c28a4e8053065c00040078bee0f8406b400380d2001c00180cf00fe02b404e804f01a603d434086e90cb60c2c3d7896112be04c42af802880d3001c0018069157600042d9801514ad00a6209830b17462ca40148c1080d301a4003800300e62bc45628ab515461a04374830b0f5e2584098855f00e901ce003800300e6000455e85b3002a2962014c239028e00a2039c06900e61ba43d78961125a2fd412f807480e7001c00180728147000430f8819039e0e5410b867680eb000430f81ef1032156c01d839b0cf6002c22f821680e7000455285b3002a293a034c001000e000c0744029826e0cba003c0070006034c0148001070202a41cc40078052000c0038abb00020e0405486f4800f000c0148007157a00041c080a920c5001e00083810052000c0038ac50152404a005c03903dd001e37487af12c224b45fa80290006001c005825f00cb00040f783811032085c1cd400b80020e0453380a9014a33b4028811503ee380c2458db91b59001e37487af12c224b45fa80290016097c003400b8002257c5d1868112ce2d24374823107020d1c00588190e420bfc557835f007340b43c84029800602240018ff500063f3c0148f39087625844968bf512be259c5a4800309f642243a18ba3018600e412f8749123200041c0831302521674352872d0e5e13d40f590a906b900a61238003805201cc00180cf00fe02b4042804901ea05ac8454049903200042b586110692012485484290c82314c77785150c1a083c6c2404980021c841c0856b0c220fec852806f0a2a01a4812400380e63ce43d7896112ce257c4968bdf16922ca45fa80cd00062bc45518ab515d229e4261830b0d0208b43a18b3d01fa0d4c6688131082214ac23b80b7068a08840518250800703340398f390f5e25844968bf512be2ca45d180290006019400c804914e22a6c03a827306162c74758888f0c6608e4065822701f60914651826a80cb00ec0684003800215ac2fd861f144607bc00185d91eee065c0329015041e0a3c3528252819b00a406c8ae90ad60d2440c8737019a2bda06cc02900e6000479c87af12be2e8c2b5861110321c8406c840d2152363c32087491cb619ea06cc00107024294037806681a3257c5d1896716922ab4533881903be2abc066d02d0221029e000821504163c74133407d80020bfc1c9881d04462e442ac860d067607246298ffd1bee084a039c01f0051012600c825f14562a64748830b08263ac4099820500f900a60258029009e012421d8f3912c2259c4af8969106224b45e4890116922e8c4908bf5019a01cc5568a91156a299c5548aab14561d046948743023e2e742f2862b07ee05cc0b680a6819b3ce421d8961125a2fd44af8b2912ce2d245e480cd01a22bc45518adf0f0e29e4261868106161d04382874319a22cf4092852b0639034679c843b12c224b45fa895f16522e8c4b38b4901a22b8453788f3153103465e4874301a22b5c54d80750e821c146b1830b047218bc22e40d18e8600e453688f3152d03360008f39087625844968bf512be2e8c4b38b49155a2a4455a8a6715522aac73c822d0e86047c1048ba107ee1d242f981bb02520f5c6718fd70f69013e067807f015a027405c80f502d61ba43d7896112be2e8c59481051ac616d40994049805215ac02780cd00e61b9c024826c80e71ebc4af8ba300e62ba456a8a9908262f1a039c7af12c224b45fa895f16522e8c4b38b4900e60f7c1f080d115e22a8c340830b0e821cdc07e8131025604b4153894d0359034612f8ad70c5601d2066c00100520bd4062c6030be9013e0258aad135a2a4455a8aa915561a0437487af0e8225844b3895f12d220c44808b49174624843a18231023e0fdc2f981bb03de1cdc1eb817302da013c31580a7818a098a027c0010726072c17f87a91b26338c29a84f71dc2084a014c04f019e02b404e80b90d021ba43d7896712be2d245d18177014e027c01440c380021ba43d7895f17460c4c5d08105044a10341ae40a7815a01fc3d7895f1746358c4b38b4912c2213c1a38257023600043d7895f174602b418989630b8e024c1328bc70e92103413889508127180c1b48002809f013c2b58092813f000417188d2812707bc041c0010626391c664808d077901ce3d781bb12ce257c2f285ed16922e8c56b89b915be093456a404f80020c4c4b180af009e127c5ba8d03022a18f42998072809f000418985c7015e0da4681404b864e0002019c69509721b842048ae2803b0a341e84019882e05fa009c5b301a500462b7861f0c59001e05782b2800b0b2c0ac801a800715bc0a840018002004400180e10486) (ReplayFast.packedGroup 6 0x37411088ef052a02e43158bc7006a12b4153800e805700ac001400b802a002c05f81ef00060254064800a80c3025405980e90c1a046a017c00300fe005404a86ff00da02cc07480e705fe03c4017810f03b2206409285ea80bf3c1409483c303b2044405780608017002c0f7401d81de019c02f807f1b5a166425884b5011a07642ee801c802f005400183a5002e2b1405a8abc820700b412240db802a41aa014c0150b29002e001807f01b600a406680911032042400a80950076156c816801b001619ec1e18c3d08be0382066c015018101e603f8079084a09f2014c003009e036c00a80551b7a10ec4b0892d17ea0e9401485e103760a5425e81030e8205a4066410380060a7403785130a321c9c082405580fe01545cf81028053000c01483c3053201e4816405785fe015c0fd410988460a5c08440db825a00541b540bb8006039c04a80e9016601fc2b5801500f6180c27580db0346175c05d857b03b104b604c81ee822702542b58eab0d461a9408980e7022104960d180ba81bb18d420d8100813315ac00180dd012a01fc03680b301d20444093812509320262000c217000104a609f8000824f072c000412583d20002091cb970001047621680008237152c000411589fa0002089d07b0001044610f8000821f069c000410d8e420002085c261000102ce05980008213179c000410783c20002082c5170001040e71a800080f301e400040ff83f2000207ecc19000103ee19c800081f333a400040f78b560002072c0e500010236046800081e7338c00040f198d60002077c611000102fe05f800081db27dc00040e992c60002073c6050001038660580008097012c1aa40dd8326000206dccdf0001036681c800081af12bc00040d39dba0002068ce8d0001033602582e881970ffc00040c797b20002061cd3b000102ee42b8000816f0e0400040af81e20002054c3130001029e025837e81370d0c0004097867e000204ac3150001023e1f9800081170fd4000407f87d6000203ec219000101b61c9800080d729a43768abc800b02840008315026a01ac002403794260002002c573006e0014277850680d7000409a8299172a1a940b08e5e802b0004001896b0029013e000856f07d60c5404d400383e2000a00bca6906f62942008c7850001000e000801700060044027402f8eca15343c740118006005c03a802f002202243bf402f81ea0dcc06a40178022000c1b3802f00020c4c054804901ee01ac04a8765097e190400b8cab0aee302c05b402f8022000c1b3807f00d61d94017406b80020c4c19a4047810a0dec06a40118022000c02380d506f6021400f8011050a011e00880010cea06140008047013e005200cc00100d601b4189881905ee0bf400c80a100e219dc097845b0036139c47f847e80d700043908819039e3a4c00c86790bfa02847b082fd01750066312828680230004001806b009e01ac00c800306ce0124008808f00cb00040ce8051009200ec6dc8dad00ca014c28c8f610526022c12c4065800200ec6dc819d00a236b440c8da118a640948548059214a124c2ce401180920044032406b803e0062012c00105fe20642b58611014e01f41098f3b1d4a0e8401281c90722053a034c00120fe1efc03481b508823d842ac8b3080d3000410887be80c728cc10940458ade025c2bd84f5008a08a201ec7071a7900c60008fdd0b550066000803d00060064018804f802a36f2018c00101d2000c00082ff0ad60d9c00a87111d8a009c4b180c50aae127c1a5878f13d216643a485e103d20f5c63e803119d5009e0638000803300f402780190e0e009c03440198002000c061836700d60c4c3d680af097a03046df8a5914c2267452a8a490d0217943158019125625c43a181ef0e0a2e743a080eb024a04ac1eb88eb029a38d466081f7173e00d435982a7091605144f483ab0b9e0a743a481b2803318ac2f2868117462d944718063145600645e3818f0442096c478813b006a0a9a061c37b0b6a29b2057c0010626000c04f810d19d230ec1c285390a823d64119406b80020c4c2b783850f0a03146df8f611b0a01c415c81830af63bf2027c00106261c44057824712c6155c24f84cc808b06547b5403d809e13ea001c001007a030c069800300d60114000827f017d030e01e8003007e000403f8015050900ce3798032816f00041c0831306c22f0c2d6842b18f102263fe8000807b00040018089017e00f40a18002808b005405f803f803e0b3a01ec001000602240748001062600fc1ad803c807f07bc00086fd06260e04124869d1c32166c01f84b3008a16aa044c0031c421dfa03fcfa10b7501d6023800080d3029406040278002009c00a400383e2000a011c6e70149000e0008023015a01fc067800305360214034808900ea03d451380b1020501d6011800300d2023c04440238002008c55a8003053601d405b8fcf14f2000433a80b1055902de01180750006023c7e740758046000c31b807502b901b60008819070201b40e68601214a03e4854403d8e0e009c028865500021c1c1c08f610a5a35340834027807a0002011c00100461b9c001829b014a009c00a8051016e030a013c00100461b9c001829b014a023c01340c381d20002052c001160a2c02018c62b152d008e000802300d21ebc001829b0062029402880b78162))) (q (ReplayFast.packedGroup 5 0x2d2466887491032156c1cd87d701410006001800d002e001c40c806d000201a42b7861f1d9e176200bc003002e001c00680b7021a2064000812f003200e2002c0050019005e03d80078016001c02781ee802b000c006401181b201fc2108fa3024a0152003c003074607cc0d886811e3e05f400a831100ee00441758023074e1bac1168017130a260c6608145179233443678561000e1d4c280402380ea0302003c003001606c43a08006802f002c001800f03621a043a080090826358c1048447038e063c478800712ee33040a282d716b23072003c0030016003c0d880070dbd0046001801500ee0c440be83a31e3e07cc00b83a70042004413440218006002c00781b10dd60024116841306de17240cc88bb19961d4c5e489850e861d043828d6308b9005e00a8027018a03a200ac00b004200540f780b70152005c07c8031215203dc02c80e08043000c00a80bd0152171c01880178ebe011200ac015000606c42b6801701060dc200bc73700150056001800b015206c407485c70126016a007c003072d002e0718003800600540768003002e002c00a8153001e02fa00bc003002a03b402e8002801f000c08a802e800707c400b8003001601ac00a808701b5000e007802100161b9c625800f00fa002c37380230d82125c2ad8003012a026c09180e520d20d8c61e82fb0a9e3a2a011c00b0dce000c047808b06c5008600b80cc803b1a6401e4017801e008c005400f801e002c01486e901b5003e0058f390dce000c04a80e7016603a4088855706960232005c1f100160054007801d0042022400b8dbc80430074007800b06ce00540688003012a01fc06180971b7a031c1a8401d801e0d9c0058003012a01fc04b80fd1a11003e005801501da003a00bc00300fe005405b80c7020e03440108be8801f1ebc00580030186005c00785b30039003e007800a802f002c00180c3001e005c38380a4803b257c5d189671692005400183a514c229640d78a5a801f00540018e1f0182010c0554005800a023c00740139032042403f806d00ad003e04a813502de0012005c00b002a0354009800f007e00aa007c1f1000601fc01a800b019e003c00a8095015a00ac0238051009205e449b892d0ad603bc033801d05fa122c24a81a503ee026c15f828d0119011e03080028057002c01540358016003c14180ad0322000c067809d002a00d4042804700aa2e8411680f4806b000c03f800f012a01b4059809701760232007c003012a0324007402b802a0a12007c00b01320214067800300aa03d41168015008e00ac0f880ad013a04641d288b512c2259c4af800912022d245d18cf30382) (q (ReplayFast.packedGroup 4 0x2c0078003000206c478f81f3074617943158007000a0e9404a807f00220bac2af82f9120a25c448d87410f6e1d0c025817302ea05b406086630b1a05244b586ad12020c440048983023e0a02008c003074618ac0d8868100220c4408983a70dd600643a480168033330c08b40178ad6044c03f810900be1a8c09380fb00f22e7c00d811d0e61001600181b100020e8c78f862b000e0014175855f0082091c0394005800605f478f8001074607cc00283a7002e0c4403b802104d2035c01b80cb0a320a7200bc003074e3c7c1d181f3002e027c13440178006002c00781b10dd605f431585e50d02006408b8ceb0e861d044c2898307c23304480812b1eea2cdc36582a7057a005a00cc003001605f431585e50ea61d5400bc0030016003c0d887430e82005c4c189891792248438280810205005e005800f0e821d0c6b181010502037c144897b037e230a002c00b001e000c0be81b100020e8c78f862b000e07cc12b8005062201dc02084131822159c2b289851306332c5e487410e0a1d0c01680eb118a092c1178dcd06ae048405340078006016c0054005815203a4037806d05fe171c018875f09d21cc44f080628003000c00380050006001c78f817d002e0c4403b8001074e000c0f9800d000606c437584130d02028c13485c9117e) (ReplayFast.packedGroup 3 0x10066000c05e8e6f000307c4001800d000202c400080050d2e1c1c692801d01fe03cc06980c0800b005470f80018002002c00280070012000c03f804d00a2003401d855b00fe206408480910736006c33d8053096a073403885191b59002e002800700060a5400640098006004c0064007800600241d38001000e0bac2af817d000a07cc0d886811e3e002c1888413045a079c1b3836f02c5002e05b80648013007c002400780060014085826902fa07cc0d886811e3e012418880770826001c1d386eb0b9222fc5a48d2919a20dc43a481d2800f01240368024800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h96 h100 h107 h120 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z3297 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z860,Z3969,Z860,Z860⟩,(R u96 Z1520 96),Z2359⟩,⟨⟨(R u7 Z296 7),Z3483,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z4054,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1676 65),(R u57 Z2490 57)⟩,⟨⟨(R Z500 u43 43),Z3701,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1216,(R u6 Z1909 6),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z668 70),Z3881,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1402 96),(R u44 Z2121 44),(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3320,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3987,Z895,Z895⟩,(R u96 Z1561 96),Z2379⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3522,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1063 6),Z4075,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1731 100),(R u121 Z2529 121)⟩,⟨⟨(R u44 Z537 44),Z3762,(R u44 Z537 44),(R u44 Z537 44)⟩,(R u121 Z1260 121),(R u7 Z1967 7),Z2712⟩,⟨⟨(R u7 Z706 7),Z3905,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1420 96),(R u107 Z2214 107),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3372,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z4011,Z931,Z931⟩,Z1586,(R u107 Z2413 107)⟩,⟨⟨(R u65 Z399 65),Z3579,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z4120,Z1110,Z1110⟩,(R u100 Z1826 100),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z580,Z3803,Z580,Z580⟩,(R Z1319 u122 122),(R u71 Z2004 71),(R u54 Z2770 54)⟩,⟨⟨(R Z760 u32 32),Z3927,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1460,Z2299,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3417,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z975,Z4031,Z975,Z975⟩,(R u96 Z1634 96),(R u44 Z2448 44)⟩,⟨⟨Z450,Z3613,Z450,Z450⟩,⟨(R u71 Z1152 71),Z4147,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),(R Z2644 u123 123)⟩,⟨⟨Z625,Z3859,Z625,Z625⟩,(R Z1372 u123 123),(R u57 Z2072 57),(R u120 Z2836 120)⟩,⟨⟨Z814,Z3946,Z814,Z814⟩,Z1491,Z2329,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z3301 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z872,Z3975,Z872,Z872⟩,Z1526,Z2363⟩,⟨⟨(R u71 Z302 71),Z3500,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z4058,Z1032,Z1032⟩,Z1687,(R u57 Z2499 57)⟩,⟨⟨Z506,Z3712,Z506,Z506⟩,(R u57 Z1226 57),(R u54 (R u6 Z1921 6) 54),(R u120 Z2686 120)⟩,⟨⟨(R u70 Z676 70),Z3885,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1406 96),(R u44 Z2130 44),(R u120 Z2904 120)⟩⟩,⟨⟨⟨Z35,Z3325,Z35,Z35⟩,⟨Z902,Z3997,Z902,Z902⟩,(R u96 Z1565 96),Z2384⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3547,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1071 6),Z4082,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1746,(R u54 Z2542 54)⟩,⟨⟨Z548,Z3774,Z548,Z548⟩,Z1274,(R u7 Z1976 7),Z2742⟩,⟨⟨(R u71 Z721 71),Z3909,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1431,(R (R (R u107 Z2220 107) u108 108) u123 123),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3378,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z4015,Z939,Z939⟩,(R u96 Z1617 96),Z2418⟩,⟨⟨(R u65 Z411 65),Z3589,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),Z4133,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1837 100),Z2607⟩,⟨⟨Z596,Z3820,Z596,Z596⟩,Z1333,(R (R Z2034 u36 36) u56 56),Z2806⟩,⟨⟨(R u96 Z775 96),Z3933,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1468,Z2303,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3437,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z980,Z4037,Z980,Z980⟩,(R u96 Z1638 96),Z2465⟩,⟨⟨Z457,Z3641,Z457,Z457⟩,⟨Z1158,Z4152,Z1158,Z1158⟩,Z1881,Z2649⟩,⟨⟨Z633,Z3863,Z633,Z633⟩,Z1377,(R Z2086 u43 43),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z828 65),Z3950,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1505 u32 32),Z2335,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u96 Z3306 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3979,Z878,Z878⟩,Z1546,Z2368⟩,⟨⟨(R u71 Z310 71),Z3508,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z4063,Z1039,Z1039⟩,(R Z1715 u36 36),(R u57 Z2506 57)⟩,⟨⟨(R u107 Z513 107),Z3737,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 Z1235 57),(R u70 Z1938 70),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z686,Z3897,Z686,Z686⟩,Z1411,Z2161,(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3333,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z4001,Z916,Z916⟩,(R u96 Z1570 96),Z2392⟩,⟨⟨(R u1 Z373 1),Z3566,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4087,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u107 (R u100 Z1774 100) 107),(R u54 Z2560 54)⟩,⟨⟨Z558,Z3780,Z558,Z558⟩,(R Z1292 u58 58),(R u71 Z1991 71),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u71 Z729 71),Z3917,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1450,(R u44 Z2236 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨Z188,Z3385,Z188,Z188⟩,⟨Z948,Z4021,Z948,Z948⟩,(R u96 Z1622 96),Z2422⟩,⟨⟨Z427,Z3596,Z427,Z427⟩,⟨(R u7 Z1129 7),Z4138,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1848 100),(R Z2619 u59 59)⟩,⟨⟨Z609,Z3830,Z609,Z609⟩,(R Z1345 u59 59),(R u120 (R u100 Z2043 100) 120),Z2821⟩,⟨⟨Z787,Z3937,Z787,Z787⟩,(R Z1478 u125 125),Z2311,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3446,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z4042,Z999,Z999⟩,(R u1 Z1647 1),Z2476⟩,⟨⟨Z466,Z3651,Z466,Z466⟩,⟨(R u120 Z1193 120),Z4157,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1889,(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R u6 Z644 6),Z3873,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1384,(R u121 Z2100 121),Z2846⟩,⟨⟨(R u65 Z835 65),Z3961,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1511 96),Z2343,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 (R u96 Z3310 96) 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z3983,Z886,Z886⟩,Z1552,Z2374⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3515,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z4070,Z1048,Z1048⟩,Z1724,(R u121 Z2522 121)⟩,⟨⟨Z527,Z3757,Z527,Z527⟩,(R u121 Z1252 121),(R u70 Z1949 70),(R u54 Z2703 54)⟩,⟨⟨(R u7 Z700 7),Z3901,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,(R (R Z2167 u108 108) u122 122),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3351,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z4005,Z925,Z925⟩,Z1575,(R u107 Z2409 107)⟩,⟨⟨(R u1 Z385 1),Z3572,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1095 70),Z4115,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u107 (R u100 Z1780 100) 107),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R Z576 u108 108),Z3787,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1307,(R u71 Z1999 71),(R u54 Z2759 54)⟩,⟨⟨Z739,Z3923,Z739,Z739⟩,Z1454,Z2276,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3410,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z953,Z4026,Z953,Z953⟩,(R u96 Z1626 96),Z2432⟩,⟨⟨Z440,Z3608,Z440,Z440⟩,⟨(R u71 Z1144 71),Z4142,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2632⟩,⟨⟨Z616,Z3839,Z616,Z616⟩,Z1351,(R u120 Z2051 120),(R Z2830 u56 56)⟩,⟨⟨(R u1 Z802 1),Z3942,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,(R Z2325 u125 125),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3470,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1003,Z4047,Z1003,Z1003⟩,(R u1 Z1658 1),Z2485⟩,⟨⟨Z474,Z3686,Z474,Z474⟩,⟨(R u96 Z1200 96),Z4165,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R Z1900 u69 69),Z2677⟩,⟨⟨Z656,Z3877,Z656,Z656⟩,Z1391,(R u121 Z2107 121),Z2858⟩,⟨⟨Z847,Z3965,Z847,Z847⟩,Z1516,Z2351,(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z3298 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,Z3970,Z863,Z863⟩,(R u96 Z1522 96),Z2360⟩,⟨⟨(R u7 Z297 7),Z3486,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z4055,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1679 65),(R u57 Z2493 57)⟩,⟨⟨Z501,Z3703,Z501,Z501⟩,(R u57 Z1220 57),(R u6 Z1912 6),(R u100 Z2683 100)⟩,⟨⟨(R u70 Z670 70),Z3882,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,Z2124,(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3988,Z896,Z896⟩,(R u96 Z1562 96),Z2380⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3524,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1065 6),Z4076,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1733 100),(R u121 Z2531 121)⟩,⟨⟨(R u44 Z540 44),Z3763,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u121 Z1261 121),(R u7 Z1968 7),Z2713⟩,⟨⟨(R u71 Z714 71),Z3906,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1425,(R (R (R u107 Z2217 107) u108 108) u123 123),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3373,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z4012,Z933,Z933⟩,(R u96 Z1614 96),(R u107 Z2414 107)⟩,⟨⟨(R u65 Z402 65),Z3581,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1116 7),Z4121,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1828 100),Z2594⟩,⟨⟨Z583,Z3806,Z583,Z583⟩,(R Z1320 u122 122),Z2005,(R u54 Z2771 54)⟩,⟨⟨(R u96 Z768 96),Z3928,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1462,Z2300,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3424,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z976,Z4032,Z976,Z976⟩,(R u96 Z1635 96),(R Z2459 u64 64)⟩,⟨⟨Z451,Z3620,Z451,Z451⟩,⟨(R u71 Z1153 71),Z4148,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),(R Z2645 u123 123)⟩,⟨⟨(R Z627 u69 69),Z3860,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1373 u123 123),(R u57 Z2074 57),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z821 65),Z3947,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,Z2330,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u96 Z3303 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,Z3976,Z873,Z873⟩,Z1532,Z2365⟩,⟨⟨(R u71 Z303 71),Z3501,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z4060,Z1034,Z1034⟩,Z1693,(R u57 Z2502 57)⟩,⟨⟨(R u107 Z507 107),Z3725,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1229 57),(R u54 (R u6 Z1924 6) 54),(R u100 Z2687 100)⟩,⟨⟨(R u70 Z677 70),Z3886,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1407 96),(R u44 Z2132 44),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3327,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3998,Z905,Z905⟩,(R u96 Z1566 96),Z2385⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3550,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4083,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1758,(R u54 Z2548 54)⟩,⟨⟨Z554,Z3775,Z554,Z554⟩,Z1275,(R u7 Z1977 7),Z2745⟩,⟨⟨(R u71 Z723 71),Z3910,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1434,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3052⟩⟩,⟨⟨⟨Z141,Z3380,Z141,Z141⟩,⟨Z942,Z4016,Z942,Z942⟩,(R u96 Z1618 96),(R u107 Z2419 107)⟩,⟨⟨Z417,Z3591,Z417,Z417⟩,⟨(R u7 Z1124 7),Z4134,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1841 100),(R Z2615 u59 59)⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,Z1334,(R u100 Z2038 100),Z2817⟩,⟨⟨(R u96 Z777 96),Z3934,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1471,Z2304,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3441,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z4039,Z981,Z981⟩,(R u96 Z1639 96),Z2469⟩,⟨⟨Z459,Z3642,Z459,Z459⟩,⟨Z1163,Z4153,Z1163,Z1163⟩,Z1883,Z2651⟩,⟨⟨(R u6 Z638 6),Z3864,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1378,(R u121 (R u107 Z2093 107) 121),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z830 65),Z3951,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1508 96),Z2337,Z3246⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z3307 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3980,Z880,Z880⟩,Z1547,Z2369⟩,⟨⟨(R u71 Z311 71),Z3509,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4066,Z1041,Z1041⟩,(R u100 Z1720 100),Z2511⟩,⟨⟨(R u107 Z516 107),Z3739,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u121 Z1246 121),(R u70 Z1940 70),(R u100 Z2693 100)⟩,⟨⟨(R u7 Z694 7),Z3898,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1412 96),(R (R Z2164 u108 108) u122 122),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3335,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z4002,Z919,Z919⟩,Z1571,Z2396⟩,⟨⟨(R u1 Z377 1),Z3568,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1086 70),Z4088,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1775 100),(R Z2565 u58 58)⟩,⟨⟨Z564,Z3783,Z564,Z564⟩,(R Z1293 u58 58),(R u71 Z1993 71),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3918,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1451,(R u44 Z2239 44),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3386,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z949,Z4023,Z949,Z949⟩,(R u96 Z1623 96),Z2424⟩,⟨⟨Z431,Z3598,Z431,Z431⟩,⟨(R u7 Z1130 7),Z4139,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R u100 Z1849 100) u108 108),(R Z2620 u59 59)⟩,⟨⟨Z610,Z3833,Z610,Z610⟩,(R Z1346 u59 59),(R u120 Z2045 120),Z2823⟩,⟨⟨Z792,Z3938,Z792,Z792⟩,(R Z1479 u125 125),Z2317,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3454,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z4043,Z1000,Z1000⟩,(R u1 Z1649 1),(R Z2482 u108 108)⟩,⟨⟨Z468,Z3661,Z468,Z468⟩,⟨(R u96 Z1194 96),Z4159,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1890,(R u120 Z2674 120)⟩,⟨⟨(R u6 Z647 6),Z3874,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1385,(R u121 (R u107 Z2102 107) 121),Z2847⟩,⟨⟨(R u65 Z837 65),Z3962,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1512,Z2345,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3984,Z889,Z889⟩,Z1553,Z2376⟩,⟨⟨Z315,Z3517,Z315,Z315⟩,⟨(R Z1051 u69 69),Z4071,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,(R u121 Z2523 121)⟩,⟨⟨(R u44 Z531 44),Z3758,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u121 Z1255 121),(R Z1952 u118 118),(R u54 Z2704 54)⟩,⟨⟨(R u7 Z701 7),Z3902,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1417,(R Z2168 u122 122),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3352,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z4006,Z926,Z926⟩,Z1576,Z2410⟩,⟨⟨(R u1 Z386 1),Z3574,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z4116,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u107 Z1783 107),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R Z577 u108 108),Z3789,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1312,(R u71 Z2000 71),(R u54 Z2760 54)⟩,⟨⟨Z743,Z3924,Z743,Z743⟩,Z1455,Z2280,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3412,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z966,Z4027,Z966,Z966⟩,(R u96 Z1627 96),Z2435⟩,⟨⟨Z442,Z3609,Z442,Z442⟩,⟨(R u71 Z1146 71),Z4144,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,Z2639⟩,⟨⟨Z618,Z3841,Z618,Z618⟩,Z1365,(R u120 (R u100 Z2054 100) 120),(R u120 Z2833 120)⟩,⟨⟨(R u1 Z804 1),Z3943,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1487,(R Z2326 u125 125),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3472,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1004,Z4048,Z1004,Z1004⟩,(R u1 Z1659 1),(R Z2486 u108 108)⟩,⟨⟨Z477,Z3689,Z477,Z477⟩,⟨(R u120 Z1202 120),Z4166,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1901 u69 69),(R u120 Z2678 120)⟩,⟨⟨(R u70 Z661 70),Z3878,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1395,(R u121 Z2109 121),(R u120 Z2890 120)⟩,⟨⟨Z849,Z3966,Z849,Z849⟩,Z1517,Z2356,(R u120 Z3292 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 (R u96 Z3299 96) 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z866,Z3973,Z866,Z866⟩,(R u96 Z1523 96),Z2361⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3489,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1028 u5 5),Z4056,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1682 65),(R u57 Z2496 57)⟩,⟨⟨Z503,Z3707,Z503,Z503⟩,(R u57 Z1223 57),(R u6 Z1914 6),(R u120 Z2684 120)⟩,⟨⟨(R u70 Z673 70),Z3883,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1404,Z2126,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3322,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3993,Z898,Z898⟩,(R u96 Z1563 96),Z2381⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3545,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4079,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1736,(R u121 Z2532 121)⟩,⟨⟨(R u44 Z543 44),Z3767,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1263,(R u7 Z1971 7),Z2726⟩,⟨⟨(R u71 Z717 71),Z3907,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R (R u107 Z2218 107) u108 108),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3375,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z4013,Z935,Z935⟩,(R u96 Z1615 96),(R u107 Z2415 107)⟩,⟨⟨(R u65 Z405 65),Z3582,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4122,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1832 100),Z2595⟩,⟨⟨Z584,Z3816,Z584,Z584⟩,(R Z1321 u122 122),Z2011,(R (R u54 Z2776 54) u56 56)⟩,⟨⟨(R u96 Z771 96),Z3929,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1465,Z2301,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3425,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z977,Z4033,Z977,Z977⟩,(R u96 Z1636 96),Z2463⟩,⟨⟨Z453,Z3633,Z453,Z453⟩,⟨(R u71 Z1155 71),Z4150,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1879,(R Z2646 u123 123)⟩,⟨⟨(R Z628 u69 69),Z3861,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1374 u123 123),(R u57 Z2081 57),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z824 65),Z3948,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2332,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z3304 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z3977,Z875,Z875⟩,Z1534,Z2366⟩,⟨⟨(R u71 Z308 71),Z3505,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z4061,Z1035,Z1035⟩,Z1701,(R u57 Z2503 57)⟩,⟨⟨(R u107 Z510 107),Z3733,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u57 Z1231 57),(R u54 (R u6 Z1925 6) 54),(R u100 Z2689 100)⟩,⟨⟨(R u70 Z679 70),Z3895,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1408 96),(R Z2142 u58 58),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3328,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z3999,Z907,Z907⟩,(R u96 Z1567 96),Z2386⟩,⟨⟨Z368,Z3563,Z368,Z368⟩,⟨(R u6 Z1074 6),Z4084,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1768 u36 36) u43 43),(R u54 Z2553 54)⟩,⟨⟨Z555,Z3776,Z555,Z555⟩,Z1277,(R u7 Z1978 7),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3911,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,(R (R u107 Z2222 107) u123 123),(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3382,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z945,Z4017,Z945,Z945⟩,(R u96 Z1620 96),(R u107 Z2420 107)⟩,⟨⟨Z421,Z3593,Z421,Z421⟩,⟨(R u7 Z1126 7),Z4135,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R u100 Z1846 100) u108 108),(R Z2616 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3824,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1339,(R u120 Z2040 120),Z2819⟩,⟨⟨(R u96 Z781 96),Z3935,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1476 u125 125),Z2306,Z3158⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3443,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z985,Z4040,Z985,Z985⟩,Z1640,Z2470⟩,⟨⟨Z460,Z3644,Z460,Z460⟩,⟨(R (R Z1187 u32 32) u56 56),Z4155,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1884,Z2656⟩,⟨⟨(R u6 Z641 6),Z3866,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1379,(R u121 Z2096 121),Z2844⟩,⟨⟨(R u65 Z832 65),Z3957,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1509 96),Z2339,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 (R u96 Z3308 96) 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3981,Z882,Z882⟩,Z1549,Z2371⟩,⟨⟨(R u71 Z312 71),Z3510,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4068,Z1043,Z1043⟩,(R u100 Z1721 100),(R u121 Z2516 121)⟩,⟨⟨(R u107 Z519 107),Z3746,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u121 Z1249 121),(R u70 Z1944 70),Z2700⟩,⟨⟨(R u7 Z695 7),Z3899,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1413 96),(R Z2165 u108 108),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3339,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z4003,Z921,Z921⟩,Z1572,Z2398⟩,⟨⟨(R u1 Z379 1),Z3569,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),Z4089,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u107 (R u100 Z1777 100) 107),Z2570⟩,⟨⟨Z574,Z3784,Z574,Z574⟩,(R Z1294 u58 58),(R u71 Z1994 71),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1452,(R u44 Z2242 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3388,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z950,Z4024,Z950,Z950⟩,(R u96 Z1624 96),(R u107 Z2425 107)⟩,⟨⟨Z433,Z3602,Z433,Z433⟩,⟨(R u71 Z1139 71),Z4140,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R u100 Z1850 100) u108 108),Z2623⟩,⟨⟨Z612,Z3835,Z612,Z612⟩,(R Z1347 u59 59),(R u100 Z2048 100),Z2824⟩,⟨⟨(R u1 Z795 1),Z3939,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1480 u125 125),Z2320,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3458,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z4045,Z1001,Z1001⟩,(R u1 Z1653 1),(R Z2483 u108 108)⟩,⟨⟨Z469,Z3663,Z469,Z469⟩,⟨(R u120 Z1196 120),Z4160,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1892,Z2675⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,(R u121 (R u107 Z2104 107) 121),Z2849⟩,⟨⟨Z840,Z3963,Z840,Z840⟩,Z1513,Z2346,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3985,Z892,Z892⟩,(R Z1555 u32 32),Z2377⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3519,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z4072,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1727,(R u121 Z2525 121)⟩,⟨⟨(R u44 Z534 44),Z3759,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u121 Z1257 121),Z1958,(R u54 Z2706 54)⟩,⟨⟨(R u7 Z703 7),Z3903,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1418 96),(R (R Z2169 u108 108) u122 122),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3353,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z4009,Z928,Z928⟩,Z1578,Z2411⟩,⟨⟨Z391,Z3575,Z391,Z391⟩,⟨(R u70 Z1100 70),Z4117,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u107 Z1786 107),(R Z2591 u122 122)⟩,⟨⟨(R Z578 u108 108),Z3792,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1317 u122 122),(R u71 Z2002 71),(R u54 Z2761 54)⟩,⟨⟨Z746,Z3925,Z746,Z746⟩,Z1457,Z2283,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3413,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z972,Z4029,Z972,Z972⟩,(R u96 Z1629 96),(R u44 Z2436 44)⟩,⟨⟨Z443,Z3610,Z443,Z443⟩,⟨(R u71 Z1148 71),Z4145,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,(R Z2641 u123 123)⟩,⟨⟨Z619,Z3854,Z619,Z619⟩,(R Z1370 u123 123),Z2064,(R u120 Z2834 120)⟩,⟨⟨(R u1 Z808 1),Z3944,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1488,(R Z2327 u125 125),Z3211⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3477,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1019,Z4049,Z1019,Z1019⟩,(R u65 Z1670 65),(R Z2487 u108 108)⟩,⟨⟨Z480,Z3690,Z480,Z480⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4167,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R Z1904 u69 69),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u70 Z664 70),Z3879,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1400 u32 32),Z2117,(R u120 Z2892 120)⟩,⟨⟨Z854,Z3967,Z854,Z854⟩,(R u96 Z1518 96),Z2357,(R u96 Z3294 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z3300 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z868,Z3974,Z868,Z868⟩,Z1525,Z2362⟩,⟨⟨(R u71 Z301 71),Z3491,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1031,Z4057,Z1031,Z1031⟩,(R u65 Z1685 65),(R u57 Z2497 57)⟩,⟨⟨(R u107 Z504 107),Z3710,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 Z1225 57),(R u54 (R u6 Z1915 6) 54),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u70 Z674 70),Z3884,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1405,(R u44 Z2128 44),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3323,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z3994,Z900,Z900⟩,(R u96 Z1564 96),Z2382⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3546,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1069 6),Z4081,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1744,Z2541⟩,⟨⟨(R u44 Z545 44),Z3773,(R u44 Z545 44),(R u44 Z545 44)⟩,Z1269,(R u7 Z1974 7),Z2738⟩,⟨⟨(R u71 Z720 71),Z3908,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,(R (R (R u107 Z2219 107) u108 108) u123 123),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3376,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z4014,Z937,Z937⟩,(R u96 Z1616 96),Z2416⟩,⟨⟨(R u65 Z408 65),Z3585,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1120 7),Z4132,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1835 100),Z2601⟩,⟨⟨Z590,Z3817,Z590,Z590⟩,Z1322,Z2013,(R (R u54 Z2777 54) u56 56)⟩,⟨⟨Z772,Z3930,Z772,Z772⟩,Z1466,Z2302,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3427,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z979,Z4034,Z979,Z979⟩,(R u96 Z1637 96),Z2464⟩,⟨⟨Z454,Z3635,Z454,Z454⟩,⟨(R u71 Z1156 71),Z4151,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,Z2647⟩,⟨⟨(R Z631 u69 69),Z3862,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1375,(R u57 Z2083 57),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z826 65),Z3949,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1502 u32 32),Z2333,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 (R u96 Z3305 96) 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z3978,Z876,Z876⟩,Z1545,Z2367⟩,⟨⟨(R u71 Z309 71),Z3506,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z4062,Z1037,Z1037⟩,Z1710,(R u57 Z2505 57)⟩,⟨⟨Z512,Z3735,Z512,Z512⟩,(R u57 Z1232 57),(R u70 Z1935 70),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z682,Z3896,Z682,Z682⟩,Z1409,Z2148,(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3331,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z4000,Z913,Z913⟩,(R u96 Z1569 96),Z2390⟩,⟨⟨(R u1 Z370 1),Z3564,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4085,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R (R Z1770 u36 36) u43 43),(R u54 Z2554 54)⟩,⟨⟨Z556,Z3778,Z556,Z556⟩,(R Z1291 u58 58),Z1979,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3912,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1440,(R u44 Z2235 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3384,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z947,Z4018,Z947,Z947⟩,(R u96 Z1621 96),(R u107 Z2421 107)⟩,⟨⟨Z424,Z3595,Z424,Z424⟩,⟨(R u7 Z1127 7),Z4137,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R u100 Z1847 100) u108 108),(R Z2618 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3825,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1344 u59 59),(R u100 Z2042 100),Z2820⟩,⟨⟨(R u96 Z784 96),Z3936,(R u96 Z784 96),(R u96 Z784 96)⟩,(R Z1477 u125 125),Z2309,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3445,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z4041,Z998,Z998⟩,(R u1 Z1644 1),Z2471⟩,⟨⟨Z463,Z3645,Z463,Z463⟩,⟨(R u96 Z1191 96),Z4156,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1886,Z2662⟩,⟨⟨(R u6 Z642 6),Z3868,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1383,(R u121 Z2098 121),Z2845⟩,⟨⟨(R u65 Z834 65),Z3958,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1510 96),Z2341,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u96 Z3309 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3982,Z884,Z884⟩,Z1550,Z2372⟩,⟨⟨(R u71 Z313 71),Z3512,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z4069,Z1045,Z1045⟩,(R u100 Z1722 100),(R u121 Z2519 121)⟩,⟨⟨Z521,Z3756,Z521,Z521⟩,(R u121 Z1251 121),(R u70 Z1946 70),(R u54 Z2701 54)⟩,⟨⟨(R u7 Z697 7),Z3900,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1414 96),(R (R Z2166 u108 108) u122 122),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3341,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z924,Z4004,Z924,Z924⟩,Z1573,(R Z2404 u43 43)⟩,⟨⟨(R u1 Z383 1),Z3570,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1091 70),Z4114,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1778 100),Z2583⟩,⟨⟨(R Z575 u108 108),Z3786,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1295 u58 58),(R u71 Z1997 71),(R u54 Z2758 54)⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,Z1453,(R u44 (R (R Z2247 u36 36) u43 43) 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3390,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z4025,Z951,Z951⟩,(R u96 Z1625 96),(R u107 Z2427 107)⟩,⟨⟨Z437,Z3606,Z437,Z437⟩,⟨(R u71 Z1142 71),Z4141,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R u100 Z1851 100) u108 108),Z2627⟩,⟨⟨Z613,Z3837,Z613,Z613⟩,(R Z1348 u59 59),(R u120 (R u100 Z2049 100) 120),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z798 1),Z3940,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,(R Z2323 u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3469,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z4046,Z1002,Z1002⟩,(R u1 Z1655 1),(R Z2484 u108 108)⟩,⟨⟨Z472,Z3670,Z472,Z472⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4161,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,Z1895,(R u100 Z2676 100)⟩,⟨⟨(R u6 Z651 6),Z3876,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1390,(R u121 (R u107 Z2106 107) 121),Z2850⟩,⟨⟨Z845,Z3964,Z845,Z845⟩,Z1514,Z2348,(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3986,Z894,Z894⟩,(R Z1558 u32 32),Z2378⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3521,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z4074,Z1057,Z1057⟩,(R u100 Z1730 100),(R u121 Z2528 121)⟩,⟨⟨(R u44 Z536 44),Z3760,(R u44 Z536 44),(R u44 Z536 44)⟩,(R u121 Z1258 121),(R u7 Z1962 7),(R u54 Z2707 54)⟩,⟨⟨(R u7 Z704 7),Z3904,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1419 96),(R u107 Z2211 107),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3357,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z4010,Z929,Z929⟩,Z1579,Z2412⟩,⟨⟨(R u65 Z396 65),Z3577,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1105 u118 118),Z4118,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u107 Z1789 107),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R Z579 u108 108),Z3795,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1318 u122 122),(R u71 Z2003 71),(R u54 Z2762 54)⟩,⟨⟨Z752,Z3926,Z752,Z752⟩,Z1459,Z2297,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3415,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z973,Z4030,Z973,Z973⟩,(R u96 Z1630 96),(R u44 Z2446 44)⟩,⟨⟨Z448,Z3611,Z448,Z448⟩,⟨(R u71 Z1150 71),Z4146,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,(R Z2642 u123 123)⟩,⟨⟨Z622,Z3858,Z622,Z622⟩,(R Z1371 u123 123),(R u57 Z2070 57),(R u120 Z2835 120)⟩,⟨⟨(R u1 Z811 1),Z3945,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,(R Z2328 u125 125),Z3231⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3479,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z4052,Z1022,Z1022⟩,(R u65 Z1673 65),Z2488⟩,⟨⟨(R Z496 u43 43),Z3697,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u120 (R u96 Z1207 96) 120),Z1905,(R u120 Z2680 120)⟩,⟨⟨(R u70 Z667 70),Z3880,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1401 u32 32),(R u44 Z2119 44),(R u120 Z2893 120)⟩,⟨⟨Z856,Z3968,Z856,Z856⟩,(R u96 Z1519 96),Z2358,(R u120 Z3295 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
