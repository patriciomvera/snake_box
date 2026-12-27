import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 115457101795695841518534718) (lf 155653) (lf 155653)) (node (lf 56628003266595) (lf 14362484822) (lf 56628003266595) (lf 56628003266595)) (lf 8523341879) (lf 8523604055)) (node (node (lf 1695879) (lf 3375401) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 139650460008506) (lf 7315267629) (lf 7315267629)) (lf 127008023109831) (lf 1892455)) (node (node (lf 7895918115861830975622) (lf 3539291) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824099) (lf 7449731147) (lf 7584194667)) (node (node (lf 4228128799) (lf 11274616837) (lf 4228128799) (lf 4228128799)) (lf 101717107875993) (lf 122610110881991) (lf 111225898279995991999184944))) (node (node (node (lf 172037) (lf 3293443) (lf 172037) (lf 172037)) (node (lf 8486285992611741450374) (lf 98966247473176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1144019321196232862) (lf 140202699579599)) (node (node (lf 1812111379) (lf 3473717) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 16644882534) (lf 3288719399) (lf 3288719399)) (lf 12101532535098593296452) (lf 127008828350631)) (node (node (lf 119307280490633) (lf 3359079) (lf 119307280490633) (lf 119307280490633)) (lf 103916265447589) (lf 663631) (lf 1135037413930401964)) (node (node (lf 8191210140627843104918) (lf 16107044869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576050203) (lf 14564384921) (lf 958563))) (node (node (node (lf 1122313) (lf 3162383) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 126455112319016) (lf 128104447402121) (lf 128104447402121)) (lf 5570601027) (lf 12987084340327049003040)) (node (node (lf 29139004497941) (lf 3350935) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 120410416439491) (lf 860201)) (node (node (lf 102814874558611) (lf 3457393) (lf 102814874558611) (lf 102814874558611)) (lf 93696104730989123407757334) (lf 1794259) (lf 69826438324271)) (node (node (lf 87650737709102135901454371) (lf 12080701492) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844221082) (lf 104576584825608357357895706) (lf 1728691))) (node (node (node (lf 1679493) (lf 3424537) (lf 1679493) (lf 1679493)) (node (lf 102816082665643) (lf 102266795671606) (lf 102816082665643) (lf 102816082665643)) (lf 630853) (lf 15772442819)) (node (node (lf 47832447000599) (lf 3195211) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 100344827939109294114947140) (lf 109412288176133265261609002)) (node (node (lf 6241394717) (lf 3383707) (lf 6241394717) (lf 6241394717)) (lf 855784546461073558) (lf 14832672917) (lf 140203773485263)) (node (node (lf 3020234789) (lf 2031751) (lf 3020234789) (lf 3020234789)) (lf 139100906021037) (lf 6241869853) (lf 8523833403)))) (node (node (node (node (lf 1204357) (lf 17114579134) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 15436226662) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705583) (lf 52232909938767)) (node (node (lf 927837191354318982) (lf 3506473) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 131955757547606) (lf 11611234469) (lf 11611234469)) (lf 1035945575865442438) (lf 108203214782563847118798886)) (node (node (lf 1253401) (lf 3408225) (lf 1253401) (lf 1253401)) (lf 29140480991253) (lf 100949364644900102929465414) (lf 7584194605)) (node (node (lf 6375858207) (lf 12214255621) (lf 6375858207) (lf 6375858207)) (lf 136901614280873) (lf 122609976533143) (lf 111225898279994892218925104))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 119856968712216) (lf 26940786663461) (lf 26940786663461)) (lf 4228259873) (lf 1144036915530088606)) (node (node (lf 82814444134824463330082835) (lf 3408183) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468971) (lf 16644915306) (lf 7449468971) (lf 7449468971)) (lf 1663051) (lf 1044962122311188646)) (node (node (lf 7969822190145161576596) (lf 3506535) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163571364) (lf 7583965261) (lf 69826572574827)) (node (node (lf 270367) (lf 2064389) (lf 270367) (lf 270367)) (lf 94905178124558541550600218) (lf 1794139) (lf 974947))) (node (node (node (lf 756683911430455428) (lf 3293455) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560081976655523119240) (lf 16912810024) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624713411) (lf 1859683)) (node (node (lf 10537312403) (lf 3473729) (lf 10537312403) (lf 10537312403)) (lf 7583703087) (lf 981897982156300482) (lf 136904835915945)) (node (node (lf 120409073868947) (lf 3359091) (lf 120409073868947) (lf 120409073868947)) (lf 101717107957911) (lf 14430134467) (lf 132507192090855)) (node (node (lf 15235063971) (lf 12483354682) (lf 15235063971) (lf 15235063971)) (lf 1548349) (lf 122610379350171) (lf 8523800663))) (node (node (node (lf 918828892453732484) (lf 3162395) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167038635) (lf 128655075131446) (lf 129205167038635) (lf 129205167038635)) (lf 5302181955) (lf 7315677221)) (node (node (lf 84022336846697872777953286) (lf 3457357) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959873587) (lf 15906480331) (lf 131407546245323)) (node (node (lf 10537361557) (lf 3506559) (lf 10537361557) (lf 10537361557)) (lf 31339772813337) (lf 120960373522580) (lf 9372026984762366017742)) (node (node (lf 99517413499043) (lf 17046757502) (lf 99517413499043) (lf 99517413499043)) (lf 851282596235411612) (lf 14832853149) (lf 139104127525053)))) (node (node (node (node (lf 1335431) (lf 1056895) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 16107315312) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866551) (lf 69825364451359)) (node (node (lf 401425) (lf 3260715) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 126458467762266) (lf 12685025453) (lf 12685025453)) (lf 5973352519) (lf 108203214782563297027211302)) (node (node (lf 48929945329673) (lf 3514795) (lf 48929945329673) (lf 48929945329673)) (lf 93091568025198314593337364) (lf 13893198023) (lf 132507057873069)) (node (node (lf 12819112095) (lf 14362001413) (lf 12819112095) (lf 12819112095)) (lf 1116994424628740264) (lf 999917878962077846) (lf 1085498367919587536))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 57727649128457) (lf 16644243480) (lf 57727649128457) (lf 57727649128457)) (lf 11806195463340117327904) (lf 8657821789)) (node (node (lf 10403111059) (lf 3522871) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 16913399920) (lf 11879702695) (lf 11879702695)) (lf 58829979607107) (lf 7584161895)) (node (node (lf 1269787) (lf 3441003) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 131955422757008) (lf 62129856897103)) (node (node (lf 270361) (lf 1187847) (lf 270361) (lf 270361)) (lf 105016045559963) (lf 51133398278219) (lf 1007699))) (node (node (node (lf 237573) (lf 3195157) (lf 237573) (lf 237573)) (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (lf 14161600707) (lf 811043)) (node (node (lf 12147957909) (lf 3424579) (lf 12147957909) (lf 12147957909)) (lf 91882494582086001678942224) (lf 5167996997) (lf 136355080093864)) (node (node (lf 981886983818403986) (lf 3506547) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015642841255) (lf 14832836819) (lf 140203907735783)) (node (node (lf 12013887651) (lf 14630838362) (lf 12013887651) (lf 12013887651)) (lf 33539064504365) (lf 122610245001371) (lf 7986667575))) (node (node (node (lf 385055) (lf 3359007) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 139650191573046) (lf 837765199746654370) (lf 837765199746654370)) (lf 6912860231) (lf 7315431461)) (node (node (lf 100615582834835) (lf 3424599) (lf 100615582834835) (lf 100615582834835)) (lf 3959840787) (lf 14832738501) (lf 131407411962059)) (node (node (lf 12684894365) (lf 1089543) (lf 12684894365) (lf 12684894365)) (lf 3825639465) (lf 103367511432038939215151174) (lf 9372026984762097385646)) (node (node (lf 810742502000967812) (lf 11275477032) (lf 810742502000967812) (lf 810742502000967812)) (lf 1135011022027194524) (lf 16980353181) (lf 139104060407996)))) (node (node (node (node (lf 1597603) (lf 3195139) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 2064529) (lf 127005338427555) (lf 127005338427555)) (lf 140200551833759) (lf 140202699612375)) (node (node (lf 1450129) (lf 3309873) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 16913219674) (lf 15906349229) (lf 15906349229)) (lf 5436383241) (lf 131407277777095)) (node (node (lf 84628054252200188107210760) (lf 3424613) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103916265447603) (lf 16040714439) (lf 139104396091565)) (node (node (lf 14966579355) (lf 15435874309) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 5973401625) (lf 1085498367650955440))) (node (node (node (lf 1122439) (lf 3244301) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678565896) (lf 100066832859176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806492702015035408416) (lf 8657805393)) (node (node (lf 14161240211) (lf 3440955) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 17047715966) (lf 12819226795) (lf 12819226795)) (lf 129206509478091) (lf 62129454243881)) (node (node (lf 50031738707987) (lf 3342703) (lf 50031738707987) (lf 50031738707987)) (lf 93694038668630720082395158) (lf 5839151123) (lf 69826438324327)) (node (node (lf 2885984291) (lf 10201653272) (lf 2885984291) (lf 2885984291)) (lf 105015911276699) (lf 52232909905947) (lf 679987))) (node (node (node (lf 1417361) (lf 3211543) (lf 1417361) (lf 1417361)) (node (lf 58827831894059) (lf 131953475846196) (lf 58827831894059) (lf 58827831894059)) (lf 8338874188302428700867) (lf 7181459491)) (node (node (lf 30238247673875) (lf 3424585) (lf 30238247673875) (lf 30238247673875)) (lf 797232803100295312) (lf 7315529805) (lf 61030211084331)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 855785096552530086) (lf 14161584277) (lf 140203907735727)) (node (node (lf 24741763391523) (lf 15704580202) (lf 24741763391523) (lf 24741763391523)) (lf 11658617006051033448476) (lf 990912328639266970) (lf 16711876792))) (node (node (node (lf 1433745) (lf 3522851) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 128655343566906) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 13134568226422138634276)) (node (node (lf 118209782161559) (lf 3359067) (lf 118209782161559) (lf 118209782161559)) (lf 12148170899) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 14832607389) (lf 1089553) (lf 14832607389) (lf 14832607389)) (lf 11511025036863824265240) (lf 103367511432038939215052822) (lf 62129856946257)) (node (node (lf 56627600613411) (lf 12215001142) (lf 56627600613411) (lf 56627600613411)) (lf 4228341791) (lf 6376087631) (lf 115457138711704186634747966))))) (node (node (node (node (node (lf 286725) (lf 140203773386943) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 14630469649) (lf 56628540137507) (lf 56628540137507)) (lf 8523341871) (lf 6376054815)) (node (node (lf 1433759) (lf 3408169) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 119861129461846) (lf 7315365933) (lf 7315365933)) (lf 963883583311200390) (lf 61029942616135)) (node (node (lf 7896026202252887867526) (lf 3277149) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12550824083) (lf 6375989319) (lf 7315742797)) (node (node (lf 2080595991) (lf 11275378728) (lf 2080595991) (lf 2080595991)) (lf 136901614297257) (lf 122610110881943) (lf 111225344864161882050265136))) (node (node (node (lf 303109) (lf 3326211) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 100065759117336) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1144019320927797406) (lf 140202699579551)) (node (node (lf 3422724115) (lf 3506485) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 16913317990) (lf 4228259887) (lf 4228259887)) (lf 12101532535097922191368) (lf 131407143297191)) (node (node (lf 119309428007061) (lf 3408231) (lf 119309428007061) (lf 119309428007061)) (lf 103916265447573) (lf 7583965263) (lf 1135039063399170220)) (node (node (lf 1318945) (lf 16107217008) (lf 1318945) (lf 1318945)) (lf 32439015923739) (lf 136903762043033) (lf 958547))) (node (node (node (lf 2751668233) (lf 3211535) (lf 2751668233) (lf 2751668233)) (node (lf 128105521160357) (lf 128654135607336) (lf 128105521160357) (lf 128105521160357)) (lf 5033746499) (lf 12987084340327048937504)) (node (node (lf 10182728842672787832836) (lf 3375425) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8781505959783715651750) (lf 129206509461699) (lf 7584161833)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (lf 93696104730988573316399126) (lf 1728707) (lf 69826438291535)) (node (node (lf 11208532131) (lf 12214255623) (lf 11208532131) (lf 11208532131)) (lf 855787295844155546) (lf 104576584825607806998102042) (lf 15168323762))) (node (node (node (lf 1417373) (lf 3473689) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 117659958689846) (lf 129204361732267) (lf 129204361732267)) (lf 13758931139) (lf 15772442787)) (node (node (lf 47830836371475) (lf 3244363) (lf 47830836371475) (lf 47830836371475)) (lf 3959857203) (lf 14027432139) (lf 109412288167125515646877738)) (node (node (lf 4093878293) (lf 3408255) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 120960776290500) (lf 140203773485231)) (node (node (lf 3557105701) (lf 2064391) (lf 3557105701) (lf 3557105701)) (lf 139100906021021) (lf 1567303803656044572) (lf 8255266907)))) (node (node (node (node (lf 1335429) (lf 140203706269886) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 15704342545) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705567) (lf 69825364451415)) (node (node (lf 1187857) (lf 3522857) (lf 1187857) (lf 1187857)) (node (lf 12684992683) (lf 16644751446) (lf 12684992683) (lf 12684992683)) (lf 5436399685) (lf 108202919607636519910162470)) (node (node (lf 18143619768341) (lf 3440993) (lf 18143619768341) (lf 18143619768341)) (lf 33538661720085) (lf 14027448519) (lf 13429734148749316948012)) (node (node (lf 86441664369572614550798358) (lf 12214902838) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614280857) (lf 999917878962176198) (lf 132507192107241))) (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 26940786663433) (lf 126454038577176) (lf 26940786663433) (lf 26940786663433)) (lf 8657559601) (lf 1144036915530023070)) (node (node (lf 10134659219) (lf 3424567) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 16913350762) (lf 4228243495) (lf 4228243495)) (lf 50033081294923) (lf 1071984270166769830)) (node (node (lf 7969822186296669536392) (lf 3539303) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846777897163571348) (lf 925777) (lf 62129856929871)) (node (node (lf 2214830105) (lf 2064517) (lf 2214830105) (lf 2214830105)) (lf 94905178124557991190806554) (lf 52233044189259) (lf 974931))) (node (node (node (lf 237585) (lf 3326223) (lf 237585) (lf 237585)) (node (lf 8560118005452542083208) (lf 139649252048936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161584323) (lf 843875)) (node (node (lf 12147925139) (lf 3506497) (lf 12147925139) (lf 12147925139)) (lf 3288703017) (lf 1053955576194228418) (lf 136905372803241)) (node (node (lf 837756402579759250) (lf 3391859) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091751) (lf 14430134419) (lf 140203907735787)) (node (node (lf 11476983971) (lf 14362001415) (lf 11476983971) (lf 11476983971)) (lf 4094124085) (lf 121510733439179) (lf 8523800631))) (node (node (node (lf 253969) (lf 3195163) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 131953610063926) (lf 102816082649251) (lf 102816082649251)) (lf 5839052867) (lf 6644342821)) (node (node (lf 84023517438318590189256710) (lf 3440975) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405347) (lf 14027432133) (lf 131407546245291)) (node (node (lf 12684861595) (lf 3539327) (lf 12684861595) (lf 12684861595)) (lf 3825655849) (lf 120960776175764) (lf 9372026984762366017710)) (node (node (lf 99517413531813) (lf 10200743953) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429913260) (lf 139103053766861) (lf 16980476124)))) (node (node (node (node (lf 1597575) (lf 1056881) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 2031633) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866543) (lf 69825364418639)) (node (node (lf 663569) (lf 3309867) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 128657491050586) (lf 15906250925) (lf 15906250925)) (lf 7047094343) (lf 131407277777123)) (node (node (lf 84626873552489231146975240) (lf 3539297) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 93091568007182266614972436) (lf 14966972619) (lf 139104127639757)) (node (node (lf 14966595743) (lf 14362386518) (lf 14966595743) (lf 14966595743)) (lf 1116994424628740248) (lf 999917328870719638) (lf 1085498367919587504))) (node (node (node (lf 188423) (lf 3227913) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582308) (lf 16912678936) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806492702015303909424) (lf 6376103969)) (node (node (lf 12013723795) (lf 3178809) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 139654083887216) (lf 12819243183) (lf 12819243183)) (lf 12175256455500821782594) (lf 860263)) (node (node (lf 50029859676187) (lf 3457387) (lf 50029859676187) (lf 50029859676187)) (lf 1499191) (lf 1728595) (lf 62129856897071)) (node (node (lf 88521290514576) (lf 1105937) (lf 88521290514576) (lf 88521290514576)) (lf 103916399648939) (lf 51133398278171) (lf 1007667))) (node (node (node (lf 630789) (lf 3227925) (lf 630789) (lf 630789)) (node (lf 58826892337187) (lf 119858847760436) (lf 58826892337187) (lf 58826892337187)) (lf 15235342531) (lf 7181492323)) (node (node (lf 12147990677) (lf 3342663) (lf 12147990677) (lf 12147990677)) (lf 97318524526761) (lf 7315497035) (lf 136355549880488)) (node (node (lf 981886983952621714) (lf 3539315) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015642841239) (lf 14564352197) (lf 132507192058063)) (node (node (lf 15235113123) (lf 15435874311) (lf 15235113123) (lf 15235113123)) (lf 33539064504349) (lf 999920078253867210) (lf 136904835801273))) (node (node (node (lf 647199) (lf 3408159) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 117660227125306) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6912925767) (lf 7852302373)) (node (node (lf 118207768879251) (lf 3473751) (lf 118207768879251) (lf 118207768879251)) (lf 12282405043) (lf 15906480325) (lf 129207851638955)) (node (node (lf 14832378013) (lf 1106053) (lf 14832378013) (lf 14832378013)) (lf 3825639449) (lf 103366625961301253300994070) (lf 9372022478413690945710)) (node (node (lf 810742502202318980) (lf 12080021521) (lf 810742502202318980) (lf 810742502202318980)) (lf 1564735) (lf 1135028616763637916) (lf 2089087)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 17046683665) (lf 127005875298467) (lf 127005875298467)) (lf 860289795624386718) (lf 122610245099679)) (node (node (lf 1712273) (lf 3375413) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 139652607492186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5973254153) (lf 131407277777063)) (node (node (lf 84628054252200188107194376) (lf 3457381) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 101716973740181) (lf 16040845519) (lf 1135039063399416012)) (node (node (lf 12819095703) (lf 15436128358) (lf 12819095703) (lf 12819095703)) (lf 34638710399019) (lf 5973401625) (lf 1085497268139327664))) (node (node (node (lf 1237127) (lf 3260685) (lf 1237127) (lf 1237127)) (node (lf 101716168335525) (lf 102265856147496) (lf 101716168335525) (lf 101716168335525)) (lf 11806492700915523780640) (lf 6241787937)) (node (node (lf 7748434236364146507923) (lf 3506491) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452267) (lf 120410282221763) (lf 7047274537)) (node (node (lf 10404224882845128286226) (lf 3375473) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 93696104730989123407855654) (lf 6107586627) (lf 61030076833871)) (node (node (lf 2886000675) (lf 11274616839) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 50033349713947) (lf 111830139851395718072385586))) (node (node (node (lf 1679505) (lf 3277079) (lf 1679505) (lf 1679505)) (node (lf 58827831861283) (lf 16644472884) (lf 58827831861283) (lf 58827831861283)) (lf 1613893) (lf 15772475619)) (node (node (lf 47830433718291) (lf 3457353) (lf 47830433718291) (lf 47830433718291)) (lf 1080961229026328720) (lf 6241755205) (lf 59930564976683)) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (lf 855785096552530070) (lf 14832836805) (lf 140203773485287)) (node (node (lf 2751766563) (lf 16107044871) (lf 2751766563) (lf 2751766563)) (lf 103916399665325) (lf 999919527894007962) (lf 136904768684216))) (node (node (node (lf 1695889) (lf 3211559) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 131953878499386) (lf 3288703019) (lf 3288703019)) (lf 98531217821735768159698950) (lf 13134604255219157598244)) (node (node (lf 118209782145171) (lf 3391835) (lf 118209782145171) (lf 118209782145171)) (lf 12550856883) (lf 5436465223) (lf 1062978719843958954)) (node (node (lf 8117414157133615939732) (lf 1187973) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974313) (lf 103367511432038389123694614) (lf 62129856946225)) (node (node (lf 30239724216359) (lf 12482723857) (lf 30239724216359) (lf 30239724216359)) (lf 8523341883) (lf 8523604059) (lf 115457138711704186634616894))))) (node (node (node (node (node (lf 286739) (lf 17114710238) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 14630920282) (lf 56628540203047) (lf 56628540203047)) (lf 8523341855) (lf 8523604047)) (node (node (lf 1695903) (lf 3424553) (lf 1695903) (lf 1695903)) (node (lf 90673421238059478307651620) (lf 126458199326806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1035941177349128326) (lf 61029808136231)) (node (node (lf 7896026205551489900678) (lf 3318163) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 6863008549520194945170) (lf 7449731143) (lf 7315742765)) (node (node (lf 6375596059) (lf 12080021509) (lf 6375596059) (lf 6375596059)) (lf 136901614297241) (lf 122609976631495) (lf 111225898279995991998988336))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 102264782405656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4228358193) (lf 1144036915530088654)) (node (node (lf 1812127763) (lf 3522869) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 139653412798566) (lf 7449485359) (lf 7449485359)) (lf 12101532535098593296392) (lf 1071984270166999238)) (node (node (lf 6789122479188201341064) (lf 3424615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 663629) (lf 1957999)) (node (node (lf 2214846489) (lf 2031621) (lf 2214846489) (lf 2214846489)) (lf 94905178124558541550665770) (lf 16711884953) (lf 958515))) (node (node (node (lf 79790579942186610048679940) (lf 3244303) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6789194545579406164104) (lf 131952670539816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97322144410151951708749891) (lf 12987084340326780502048)) (node (node (lf 10182836931262867980292) (lf 3408193) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1450033) (lf 129207314800843) (lf 136905372803303)) (node (node (lf 102815008776339) (lf 3506545) (lf 102815008776339) (lf 102815008776339)) (lf 105015777091763) (lf 1728659) (lf 69826438291503)) (node (node (lf 11476967587) (lf 12214919222) (lf 11476967587) (lf 11476967587)) (lf 846779546229620890) (lf 122610379350227) (lf 958517))) (node (node (node (lf 1679517) (lf 3490073) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 119858981978166) (lf 102815948431523) (lf 102815948431523)) (lf 112163408068740) (lf 1053968771877191842)) (node (node (lf 47832446984211) (lf 3342667) (lf 47832446984211) (lf 47832446984211)) (lf 3557187619) (lf 13758980293) (lf 109412288176132714901618730)) (node (node (lf 6241361941) (lf 3441023) (lf 6241361941) (lf 6241361941)) (lf 3825655861) (lf 120960776290452) (lf 140203773452495)) (node (node (lf 3557138469) (lf 2064519) (lf 3557138469) (lf 3557138469)) (lf 139100905971885) (lf 14832853197) (lf 8255266875)))) (node (node (node (node (lf 1597573) (lf 8658083953) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 15704662122) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309487) (lf 52232909938719)) (node (node (lf 139273) (lf 3195179) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 16913186902) (lf 15906218155) (lf 15906218155)) (lf 5973270597) (lf 108203214755541699262988326)) (node (node (lf 13745439023113) (lf 3473761) (lf 13745439023113) (lf 13745439023113)) (lf 93089501971846011145191444) (lf 14966989007) (lf 139104396091627)) (node (node (lf 10805829787) (lf 12482723845) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 999917878962176150) (lf 132507192107185))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 31338833174537) (lf 128653061865496) (lf 31338833174537) (lf 31338833174537)) (lf 8657543225) (lf 1144036915261587614)) (node (node (lf 10403094675) (lf 3473719) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 139653681234026) (lf 7449468967) (lf 7449468967)) (lf 58829979623499) (lf 1071983720075411622)) (node (node (lf 7969822190145161576584) (lf 3359083) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 828761849185206420) (lf 114912791199888) (lf 62129856929839)) (node (node (lf 2214830105) (lf 17046683653) (lf 2214830105) (lf 2214830105)) (lf 105016045559987) (lf 67626341212251) (lf 974899))) (node (node (node (lf 368657) (lf 3490067) (lf 368657) (lf 368657)) (node (lf 8560118009301034123400) (lf 100067638165556) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235326147) (lf 876643)) (node (node (lf 99516339658901) (lf 3522881) (lf 99516339658901) (lf 99516339658901)) (lf 7583703085) (lf 1679437) (lf 136355549880550)) (node (node (lf 981871590655615122) (lf 3424627) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091735) (lf 14698569923) (lf 132507192090831)) (node (node (lf 12013854883) (lf 14362402902) (lf 12013854883) (lf 12013854883)) (lf 4094124077) (lf 121510733373595) (lf 7986798679))) (node (node (node (lf 385041) (lf 3244315) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 16644489270) (lf 129205167055019) (lf 129205167055019)) (lf 6912794691) (lf 7046996005)) (node (node (lf 84023517546404981246148614) (lf 3359063) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 3691405331) (lf 14832771277) (lf 130307900334283)) (node (node (lf 14832345243) (lf 57349) (lf 14832345243) (lf 14832345243)) (lf 3825655833) (lf 1761367) (lf 8855513644349823500462)) (node (node (lf 774711505958748292) (lf 10201735192) (lf 774711505958748292) (lf 774711505958748292)) (lf 1135011022429913244) (lf 139103053766813) (lf 16980476092)))) (node (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 2031761) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866527) (lf 69825364418591)) (node (node (lf 1187977) (lf 3457325) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 131956025983066) (lf 12684992677) (lf 12684992677)) (lf 5436399625) (lf 128108608643271)) (node (node (lf 84628054252200188107210772) (lf 3375461) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93091568025196665124454420) (lf 16040714443) (lf 139104127639725)) (node (node (lf 10671579287) (lf 14630469637) (lf 10671579287) (lf 10671579287)) (lf 1116994424628641944) (lf 1777753) (lf 8892402629997261095088))) (node (node (node (lf 319495) (lf 3178765) (lf 319495) (lf 319495)) (node (lf 89464347826474012186542088) (lf 139648178307096) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806492702015303909408) (lf 6241853521)) (node (node (lf 14161207443) (lf 3359035) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 2064632) (lf 16040468655) (lf 16040468655)) (lf 12175328513094859710530) (lf 7047274537)) (node (node (lf 50031738724379) (lf 3178861) (lf 50031738724379) (lf 50031738724379)) (lf 34638441930775) (lf 6107619411) (lf 69826572574799)) (node (node (lf 1335331) (lf 1187975) (lf 1335331) (lf 1335331)) (lf 103916399648923) (lf 51133398212635) (lf 811091))) (node (node (node (lf 9887797121271134814212) (lf 3277077) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831877675) (lf 126455917625396) (lf 58827831877675) (lf 58827831877675)) (lf 14161633475) (lf 6913024067)) (node (node (lf 6641530511650192507012) (lf 3375433) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849705) (lf 5436448837) (lf 1925227)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (lf 100617327796375) (lf 14564352149) (lf 132507192058031)) (node (node (lf 8338730055520019054755) (lf 15436144742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4094074925) (lf 999920078253867162) (lf 16712007896))) (node (node (node (lf 9961593105864873607174) (lf 3522847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064430763) (lf 119859250413626) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 47834057990211) (lf 13134604257418583752772)) (node (node (lf 100615985504407) (lf 3490135) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 15906611405) (lf 1071986469458690250)) (node (node (lf 12684861589) (lf 139269) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 103367511432038939215151126) (lf 1974385)) (node (node (lf 1368103) (lf 12080783412) (lf 1368103) (lf 1368103)) (lf 4228341815) (lf 1826911) (lf 69826975227999)))) (node (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 17046839422) (lf 127005875364007) (lf 127005875364007)) (lf 1144019321196298414) (lf 140202699612367)) (node (node (lf 1204243) (lf 3391797) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 128658296356966) (lf 1433647) (lf 1433647)) (lf 7047159889) (lf 128108608413863)) (node (node (lf 101715094462613) (lf 3506533) (lf 101715094462613) (lf 101715094462613)) (lf 103915996995749) (lf 8781650092566125297862) (lf 1135039063399415980)) (node (node (lf 14966579351) (lf 15704342533) (lf 14966579351) (lf 14966579351)) (lf 34638710399003) (lf 729113) (lf 974965))) (node (node (node (lf 1368199) (lf 3293453) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 117659019165736) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 12987084340327049003088)) (node (node (lf 1220629) (lf 3195197) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 129206375243971) (lf 925801)) (node (node (lf 10404368998033204142098) (lf 3408241) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 93696104730989123407855638) (lf 6107586579) (lf 61030076833839)) (node (node (lf 3422871587) (lf 11275395112) (lf 3422871587) (lf 3422871587)) (lf 102816351084699) (lf 104576584825608357357961290) (lf 1859795))) (node (node (node (lf 1286277) (lf 3375385) (lf 1286277) (lf 1286277)) (node (lf 10994520702001000833058) (lf 16912908340) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 565315) (lf 15504007363)) (node (node (lf 30238650343447) (lf 3490121) (lf 30238650343447) (lf 30238650343447)) (lf 1080961229026295952) (lf 7315497029) (lf 61030076604459)) (node (node (lf 2214830101) (lf 3416479) (lf 2214830101) (lf 2214830101)) (lf 828762948696850582) (lf 14832836757) (lf 131407411994831)) (node (node (lf 3557072931) (lf 16107233392) (lf 3557072931) (lf 3557072931)) (lf 103916399665309) (lf 1810525) (lf 8523833451))) (node (node (node (lf 1302663) (lf 3227943) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 16644522042) (lf 3020251173) (lf 3020251173)) (lf 118211393151171) (lf 13134604257418180853796)) (node (node (lf 118209782210711) (lf 3440987) (lf 118209782210711) (lf 118209782210711)) (lf 12282388643) (lf 5302214727) (lf 1071985919098699946)) (node (node (lf 1302559) (lf 10200743941) (lf 1302559) (lf 1302559)) (lf 101717107974297) (lf 122610110882003) (lf 62129856913457)) (node (node (lf 56628003282983) (lf 12483436602) (lf 56628003282983) (lf 56628003282983)) (lf 4228309039) (lf 6376087583) (lf 115457138711704186097745982))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17114710206) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 15435874321) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705591) (lf 8523603999)) (node (node (lf 1695919) (lf 3457321) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 128657222615126) (lf 11879686315) (lf 11879686315)) (lf 1035945575395639430) (lf 108203214782563847118798918)) (node (node (lf 7896026205551422750854) (lf 3375457) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1482805) (lf 7449862223) (lf 7584194637)) (node (node (lf 4228112407) (lf 12080685108) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 122609976631447) (lf 111225898279995991730552880))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 117657945423896) (lf 1384489) (lf 1384489)) (lf 4228358177) (lf 1004422578034032798)) (node (node (lf 5570224147) (lf 3359031) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 131957099724906) (lf 3154468903) (lf 3154468903)) (lf 12101532535098593280008) (lf 1071984270166999206)) (node (node (lf 7969714099905612644488) (lf 3457383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 7583965261) (lf 62129856929895)) (node (node (lf 2214846489) (lf 2031749) (lf 2214846489) (lf 2214846489)) (lf 94905178124558541550665754) (lf 136354006220952) (lf 1007735))) (node (node (node (lf 684626317392527492) (lf 3260687) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8560118009301034123428) (lf 16644374568) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13356277955) (lf 12987084339227268874272)) (node (node (lf 10268876947) (lf 3440961) (lf 10268876947) (lf 10268876947)) (lf 3288719401) (lf 129207314768067) (lf 132506789404841)) (node (node (lf 120409073901723) (lf 3539313) (lf 120409073901723) (lf 120409073901723)) (lf 101717107957927) (lf 14698602707) (lf 110621361574202983892762670)) (node (node (lf 12013838499) (lf 12482723847) (lf 12013838499) (lf 12013838499)) (lf 855786745484361882) (lf 122610379350219) (lf 8523800679))) (node (node (node (lf 1679533) (lf 3522841) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 126456051843126) (lf 129204227498147) (lf 129204227498147)) (lf 1630279) (lf 7315677253)) (node (node (lf 47832447049751) (lf 3391821) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 14832738507) (lf 131407546245347)) (node (node (lf 6241624093) (lf 3473791) (lf 6241624093) (lf 6241624093)) (lf 31339772813353) (lf 118761350267028) (lf 140203773452463)) (node (node (lf 99517145063587) (lf 17046683655) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 16980353243) (lf 8255135803)))) (node (node (node (node (lf 1204359) (lf 8658083953) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 16107044881) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309471) (lf 69825364451407)) (node (node (lf 270353) (lf 3244331) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 139652339056726) (lf 11879686309) (lf 11879686309)) (lf 4765294601) (lf 108203214782563847118569510)) (node (node (lf 48932092846103) (lf 3490145) (lf 48932092846103) (lf 48932092846103)) (lf 93091568025198314593337380) (lf 16040730831) (lf 132507057873101)) (node (node (lf 10805829783) (lf 12483338298) (lf 10805829783) (lf 10805829783)) (lf 833265998702641304) (lf 972895731106496662) (lf 132507057856721))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 131951596797976) (lf 26940786647049) (lf 26940786647049)) (lf 3825606689) (lf 6376104025)) (node (node (lf 12013707411) (lf 3506487) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 16644964464) (lf 7449600047) (lf 7449600047)) (lf 58829979639883) (lf 1908841)) (node (node (lf 7969822190145161560200) (lf 3391851) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846776247694688404) (lf 131955422773392) (lf 69826572574823)) (node (node (lf 270365) (lf 17046741118) (lf 270365) (lf 270365)) (lf 105016045559979) (lf 52233044189211) (lf 1007715))) (node (node (node (lf 630801) (lf 3178773) (lf 630801) (lf 630801)) (node (lf 8560118009301034107016) (lf 102266661453876) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 811075)) (node (node (lf 10537345173) (lf 3547567) (lf 10537345173) (lf 10537345173)) (lf 7583703081) (lf 5436448843) (lf 131957033582760)) (node (node (lf 981886983952629915) (lf 3473779) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107859607) (lf 14698569875) (lf 132507192090799)) (node (node (lf 15235080355) (lf 14630469639) (lf 15235080355) (lf 15235080355)) (lf 4094124061) (lf 122610245066955) (lf 7986798647))) (node (node (node (lf 647185) (lf 3277083) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 16912924726) (lf 129205167022243) (lf 129205167022243)) (lf 5839118407) (lf 7852630053)) (node (node (lf 84023517546408279781031942) (lf 3408215) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959840803) (lf 15906513101) (lf 130307900334251)) (node (node (lf 10805813397) (lf 1105925) (lf 10805813397) (lf 10805813397)) (lf 31339772715033) (lf 52232641470535) (lf 9372026984762365821102)) (node (node (lf 810740302977712260) (lf 11274616849) (lf 810740302977712260) (lf 810740302977712260)) (lf 1135011022429847708) (lf 16980353229) (lf 16980345020)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 100617059360931) (lf 2064401) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833775) (lf 122610245099727)) (node (node (lf 1319057) (lf 3178801) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 16644784218) (lf 15906218149) (lf 15906218149)) (lf 5973352517) (lf 128108608643239)) (node (node (lf 84628054252196339615170568) (lf 3391845) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93091568025198314593222676) (lf 14966972615) (lf 139104396091597)) (node (node (lf 12819095707) (lf 14630821978) (lf 12819095707) (lf 12819095707)) (lf 1116994424494424216) (lf 729175) (lf 1085498367919390896))) (node (node (node (lf 581639) (lf 3195149) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582280) (lf 98967321215016) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806492702015303843872) (lf 6241853473)) (node (node (lf 12013756563) (lf 3391803) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 17047683198) (lf 11745452199) (lf 11745452199)) (lf 120410416455883) (lf 7584161895)) (node (node (lf 50031738740763) (lf 3285391) (lf 50031738740763) (lf 50031738740763)) (lf 34638307581975) (lf 5839151171) (lf 69826572574767)) (node (node (lf 2617548835) (lf 10200743943) (lf 2617548835) (lf 2617548835)) (lf 105015911276715) (lf 52232909905995) (lf 811059))) (node (node (node (lf 1286289) (lf 3162391) (lf 1286289) (lf 1286289)) (node (lf 58827026554915) (lf 128654940913716) (lf 58827026554915) (lf 58827026554915)) (lf 15235375299) (lf 6913024035)) (node (node (lf 1237015) (lf 3408201) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 6241787981) (lf 61030211084363)) (node (node (lf 2214830107) (lf 3449251) (lf 2214830107) (lf 2214830107)) (lf 105015642742935) (lf 14832787605) (lf 140203907735759)) (node (node (lf 1351717) (lf 15704342535) (lf 1351717) (lf 1351717)) (lf 4094074909) (lf 999920078253801626) (lf 16712007864))) (node (node (node (lf 1302673) (lf 3457315) (lf 1302673) (lf 1302673)) (node (lf 1053944579064422562) (lf 126456320278586) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687883331) (lf 13134604257418583752740)) (node (node (lf 118208171548823) (lf 3539287) (lf 118208171548823) (lf 118208171548823)) (lf 12148170915) (lf 8707854109071898132676) (lf 1071986469458690218)) (node (node (lf 14832345237) (lf 1187845) (lf 14832345237) (lf 14832345237)) (lf 3825541145) (lf 103367511405016791359471638) (lf 70926084202605)) (node (node (lf 30239321546787) (lf 12214255633) (lf 30239321546787) (lf 30239321546787)) (lf 4228341807) (lf 6376087639) (lf 115457138711704186634747998)))) (node (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 6715398561535624495238) (lf 92369177608216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1144019321196298398) (lf 140202699612319)) (node (node (lf 1543675923) (lf 3424565) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 131956831289446) (lf 3288719403) (lf 3288719403)) (lf 7047094281) (lf 131407143526567)) (node (node (lf 119309428007063) (lf 3539301) (lf 119309428007063) (lf 119309428007063)) (lf 103915996995733) (lf 1712209) (lf 1080994218401956012)) (node (node (lf 14966841503) (lf 15704563818) (lf 14966841503) (lf 14966841503)) (lf 33539064422427) (lf 16711885015) (lf 1007733))) (node (node (node (lf 1630343) (lf 3326221) (lf 1630343) (lf 1630343)) (node (lf 128105521160359) (lf 119858042454056) (lf 128105521160359) (lf 128105521160359)) (lf 4765294659) (lf 12986931216839938277408)) (node (node (lf 29138736029715) (lf 3277117) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 129207314784459) (lf 7584161833)) (node (node (lf 120407194837147) (lf 3441009) (lf 120407194837147) (lf 120407194837147)) (lf 93696104703966975552176150) (lf 1761491) (lf 69826438324303)) (node (node (lf 6644097059) (lf 12080021511) (lf 6644097059) (lf 6644097059)) (lf 855787295844221098) (lf 104576584825608357357961242) (lf 1859763))) (node (node (node (lf 1417349) (lf 3408153) (lf 1417349) (lf 1417349)) (node (lf 10994736874783114616866) (lf 139650057355316) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5167947843) (lf 15504007331)) (node (node (lf 47830836387863) (lf 3539273) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 7315628109) (lf 109412288176133265261609034)) (node (node (lf 4093911069) (lf 3359103) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 14564237461) (lf 131407411994799)) (node (node (lf 29140078370853) (lf 2031623) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 6241869901) (lf 8523833435))) (node (node (node (lf 1433735) (lf 3309863) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 16912957498) (lf 3288703013) (lf 3288703013)) (lf 127008023044291) (lf 13134604257418583506980)) (node (node (lf 6715326495144419672198) (lf 3490139) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388627) (lf 6375989323) (lf 1941613)) (node (node (lf 2214846487) (lf 10201636888) (lf 2214846487) (lf 2214846487)) (lf 136901614297269) (lf 119311441748119) (lf 111225898279995991999184976)) (node (node (lf 56628540153895) (lf 14362001425) (lf 56628540153895) (lf 56628540153895)) (lf 4228309023) (lf 6376054863) (lf 115457138711701987074490430))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16f409a8139096212b456a4beb966e19da1f6c80f07f61ff21f5c3ed00c60faa5f4c5410ba92f9e3f787ed0be20e725f2c64b0c9a2a843a48aa8816702cc07f4be3842a09325f0cb0d09912f5e35e8bd697bf1ac45424bdd9422203450e4bdb86ea010c08d4bd98b3e2a3a5ebc6c114892f5635986c114812b9e2f68ae6969b16845a64bd38fbe2f025e8c20d06b92f3e4a188da979b086c1ae4bcb880e01425e4c38b0fad2e9e32d86a496d726945b5800112fa16945d34bb786c61f5a5b5c9a5176e26143e2800112fa2edc4c28bb3004600841c2838d131226041708313113a209c4418b6b178f16943ea4bc58e9620125b5c023003e1abc5b54bc38c022f063e584010ff52efe3008051177b2cb42b84bbb92ae23c25dcc96111d92ede000897d176b0e2c5d9c5a50fb12ec61c587d896d72dac11a4baf87161f6a5d4c5a30fb12e96167823897432c8448a400180022692347c1f50d1d22f64ad88bc965f11cc3434975866e10e2425c075104a212a000c59d01ae2e840708989000225d44c28373131225d44c287b30f3e008c010801f06262ea444e4975965e008400f8ba5110e236c4ba4001974203844c4859d01ae2cbc0004bad8a5619125d5c0ef0fed21ae490896111a900062ce80d7174203844c480010362008400f811b10ba218c418882b11f2221c46d8975130a21ac1e489a90fde17742f389950a6a17dc2df4ba9904e217c5d14ba193222e842cf8ba786c61f625d0c9910b3e26442ce80d70042007c5d08ba59056218c5d1c1b102352e863ea86af0a7e163c2338025003e236c2514b9f888e12125cec7c70e861fda5cdc37f0fb52e660a483c6911720bc4454b9792ae2212077cb351229000606b81b1000203bc0708989172e269459787b30f3e008c010801f0236217c43188271056227444388db062625d44c24b978b3603ba5cac5950fa92dde30287fe800300044d2439d8e2e2dda000c1b101de166c070898901ae00041f98b63130a0fcc098837310d60f241ce898d171f0bec1e0400181de03844c481b10b36060c06b8001165f0d8c012801f06e60ddc4c28981165208543eb89990d5e1f345c78473165e24a25c9c72f1723192c3434b8f8d5e07d410a899912db11cc33fc64b0d1919e633c87a10cfd0006010801f0236218c415888711b625d44c2886b000225b44d64b65842a1a9a4bac0250046007c594837f03ea1f5c3578b6492db04c41e48843131a0f2c4d4898505e60dfc5ab87ef0aba0caa421c2fb08220f02000c01f0042046c42e883112be218441488c71022000421c40518c021f243fd400180a225d4000896d0f921fec3fc86130c160a944214b8d96f2220a5c5c62117131d944024b858c822d463fb8b31966a241a435c0230042007c08d830d10372dec42f40ef934a01440c1800112da2d4419980ef10b2206c435813b132206c42ce8b8516612e1e15e8088970b0dcc5c24b318042007c08d885f104e22745988b85930a2e0e2cf8b5697031aec33d4b7f96f623125bec1f516512dee4ae889c96f3257448b4b778e3201a25bacad311012196488886496e7229c5b8c96111852d464c8859d16a121a64ac886896a326241b681b101ae008400f811b10c620ac46d8025003e26942cf8b508a0f1fec28387f896df17741e487ee908701d409e884316db256c4354b6b8d5e008c00f81ff0472266416786c513412da62b885050fed2d9e1ef83c096cb08d4251898108e608544cc4b6385e60dfc1ad4b619056221a5afc7bb113625844a44b5d88c6158a5adc751100d2d6659a889a96af0dfc3ec4b558b3e1f525a9c6af0fad2d4629f858f08ce1f5435784a2969f167c5a6c53f0b1d2d2e3648b4696932b4c44d4b4787121f5a5a2c82712452d0e2fa858c96831c943534b3f87061f5a452c82f11492cf62cf87d896770e243ec4b3987121f6a59bcaef11412cd64b0895e9667255c49f487d8c32164a18bc95510f90c3618687a5062d22d641888b496630b8c011802107960c32597c4a311bb20b446e4b2d91e2255c4b246098f9a14d430484790ae12cae3a8879896530bcc1bf835c964f1b143ea4891926e2242592c2e106ce07fc189868d1647226c590c96112412c7e3258676961b139c5864b1d8a7e167c2c6410b85c2257c4b288311052226c46188ab062210d4085833c853f0a7c12e4b138a322c4a58dc7670a32022258cc26f0df92c5e32687010dc12c5610786c90d5124b64b0892c96270b040444b1186ca1ac43d787a7059e07fc0f18689161f08cc490896111012c3627487ea961709841e14b09882a104c0444b07851a1fb2582c65f0f852c0e3ab88049603039c0728af895ff0cec3448afd915a2bee4a1892695f3080c1028ac99592001a57bc4150c46202a57ac0bd06252bce0a485d495e317743f74aef9056246a576c0e106792bae0ff833a8ddf1bbc3e14ae98cb61f0a573c5eb00d12b961f18ace95c70c04181801a95c31bdc37e829909d201a256fcacf0fd92b76421883780aa206c41b4adb8e4e1a2256cc815000d2b5e33084c70df52b560038055102a256441a4ad392c2229a568c9210d0d2b3e38a871300d12b363e584070ff12b2e3e68686959301d440c895b10852b1e4218074958b113422486f4958703e42c74ac18d420d8255fc0d10acd2af655086b1155d2aee0a5800900d1) (q (ReplayFast.packedGroup 6 0x11060848a19123615b405e8077136a015c22087c513ea0c9c06583df0aba052c080888696a725ac21a882f905e2332443c1b10f8a27d43d1879d045216545a989f1110e17d42fb8be914092d4e02d805917f630c2443c6c100860ddc08d885d10c620c441588ed110e15d411a80e103ea2ca44fc491b941a01ec02d805712f61f943f189fd140a0f7c06a855d0aaa005c05684cb0bb111061148a0d0c9a11044af8831113624543368b530ced11061e48a19017a08a4506864d0b2a016c02c84410d5e19dc48a891b106220ac4768921114215746108a090d8a30c638f87ea98431abc3e684730d1a1a1c0fa87250e721c9c50e8a11100a1b2c2fa89f10ae215e40ff87b901ae27e418a8b2913e911061148a0d0c9a110433b891b1056228433687d6983b11cc60ac7390d0d19b61e480bd06c60c8c18689f48883026c04c86bd0d6628445048c090f322cac3928a1d045f204430087f68453283432681d70882209c42f88a9118a248c50a8c1d186230844f881e313ea08a417a866d065108a632681d7184227c40f189f5045216944f6422993e227f411480bd186628040eb859506ee30dc60a80d701c20ca44fc83c906b60fcc0d88377023608bc2184c338b2a168c4f681b100860ddc08d422983ae025c04a832d06620b7c17983c913f20dac1fa833d0676035c1148125086206c44f64c31983a2854220882711520d8c61989f506fe0e2c4fc89ed186a27f41fa82e918620cf261aca150882209c4548c1d186627d41c589ed06fe27e41c489f106c6217c0eb82f5186a28040708c37017a19b41974c378b2a010c08b4c358b3e2852619c7d306c6075c04c809503c627c41c1838d049227e44f681f505c20cfc618c0e117dd30b63808729184d30ae174833c9843026404a8245049e07d435786cb0d92284456d8a08983b307450a8441104e24f40eb8a0d184228443808c2b185a30944f84c2f86fe0bcc1944c2d983e27e43e88bee98571c0461289f10d9228243938c299026309e295877e984b0b3c611c8130a561e22610ca1518122fba60fc099012a0e0c1274c1d942a075c04c80950d5e1af450886c10d6627c4504824f16560e0c50e87cb13f1306e39c86888ce719cc2514c1988c219d260bc45d08d6128a60ac2df05e627e40708bf587ea0cf2220c4411429236e2ee867388b615a2259c6ff0fe1110622089f103c627d44a5891703ae12cc3398bef0b2a16944f686c100862fd43ce87a51432304405e83770362046c431882b11b6128c25384730a5628245088c138d8a1f5a608c331065a0f7c17989fd13f20ddc0d883f501c20cf408c8c0f914e258442e4bf5941a193433a86ff0e02286450887eb1812179c2ae8a05065a14d46074673941a19343e988170ce61b0433a46738f4619cc5f7c59f1401205e04d80990dfe1c045f74673871627b41bf89f90fa60d8c2ca87d101c21b0402181b1023221744318831105623b446d85750aee129c30084730a5628745048b2b142119b61ef8a188967167c50086710ce6116c22089f103c627d40ed894b125e075c506864d0b2a26c44bb809b0132118422e85a513da010c3368a111812205c1b187d306fe1e644fc872501c206c408c885d1062229c4768bf50f661ee417686df0aea001c27f85f70966208a5fac33f067a07fc2008a091656287240bca0100f601dc02d805900ae205c299853517ea281439085e70fde15a41ef831f0196052c2ec84cb08ae1f0a40bca0118121694506864d00f201dc4da805b00b2205c6078721065a0ca42aa80cb07be04044fe87e50f760ba44fc835d0fae1f0c3628c0d839e0882604c7c90f9a28745048c078d8a2caa40bca0d181e3022336c44113e216944f680430b3e2804338866d0ce6078c4fa894b03ae2834326859500b601643ba852b0e3e301c60689f90fa2303c40b832914320f7c4fe87e505d21eea40bc1b1102d303e16f82f50f761f944fe4c0d86fe0bcc604c32d0aba2cca603ca0117eb14d46064b338fd6286240bc36306fe27e407082cf102604643c4881596662182220c94b03ae28343268595136225dc04c80950116016c02c8bf5141228543648249049e07d410a836307120e344fc89f513da1f140ee81e505c2301c508871f0e0230242cf8a0101c21f44607833f088214e445380071062205442e88170356118441a4c0f8fa21eec3f18c0d94322814605c5e70fd530263e289170d7a19d2603ca0d013602645958799143a1c943ee87cb08020cec455882912ca20443fc41ab8356030408a481992b62062602c1b108752b760d7882595ba01d2259c4b3104a2392600c0e1067d2fd6506864d00f601e402d80590d022fd4508871f0eda1c043938c01142a01ec03b859f17ba286440287eb1807179c3134c01942a1ac42cf8a0115a311cc295877f127625843e68ad097ff0b8419e4bfd83520ffc21c4bfb813202543e28a1513ea1b2c1c4824e97eb1acc5fa4bf981820c425fac1d7141a19345fa8a1497ef0f2c21a4bf58136026404a859f0b4a1b2c50089ed0f32092412784730f9a1c940fa836307060e2434589f913ea249c17080e1105622b419f4b2b813602645954835906a01525f9c64d0136026437f870114221e6c3a886af0d0e282256cc81715b12fc6239857097df1e6c50844558f8611545f085cb0fd52fb612a825b0b7e) (ReplayFast.packedGroup 6 0x165402c805b0eb61b24349871f13e21f0c39087ed00860b7c3ce87c513ea0c74608463f86c614ac1f9859f140216540d888130c7e32cc48789f9122210441bf88cb13fa2fdc4fa4cc18b3e28042ca86af0d861f5c4f8838313f2204c6594cbf8e4a1d4464b8a090f9a11cc2b888f31286249c359868696632cc43204cbd9222243a65dc077136a034406580fe9973005c0a48886996f1c0433b4cb5812e02541c585a5193d32ce2d289ed196306c46258caf8c8232b65dc890699571ecc19d449b8936286264bc7510e9628243298a0c8937126c03d80771805126e24d8c97143132a603b89b5023a02ac07f4ca78efe32964af8ca392c224ea650c2f50781327e068812e993b025c04a80f919370e140964c9780f601dc2f3862a8cdb1b244f8449b8cda015c02d86190be6177464b849b142932463938c8d8ca61a1a24dc53f00f626d402b897b0b3e1f643ea849b13e20e341c483830d9232342c78b9f090a159c00b80d4991b01dc4da805b12f603fc00b80ab191711942b34c6d8d9e1f5248bc2e1061d227609885be90570f2437f87ec90530fcc403449b8b3e284429f85f50935209e05e8c8c893714ac3ea86af0fb2204c1678c91127a24fc4a08827105220ac44e8917110a2434321863d093606c4636449b859e089c3ea86af0fb20d8c4fc8c8b13da2ec44fa81e305c20c3c11c83c909361fb437f867899231e243c386ff0e021c946484c8b902614ac08481b10b3a0e3c3238c8b121a1fb464cc82b0dfe25046114c978cda284402b805b0c3217cc29f85dd142a167c3ec87d50d5e1f144fa8389176227c44f681b110260b3c645852b0b3a1fb432386ff105b20b44874c9587e6323c3c04c9381ae163a648cc3b1419229e453892106761a241f98c8f8e4a201a642c0cb065d320e07c8b4c90630e4406883948cdb015c02d86190be619b44188a150b3e1f6429f859f0faa1e2c36288071412320c3e789f890632cac30c853f0136026403c807700b2015c3f6879710061d4450487cf13f228542cf8b5707d20bec3e18c5d191d19b602b805b0c3217cc5958a0d0a7e01e403b8059142a167c3ec87d50d5e1b2c36289f11412194c642872510061e2c3f68c8b13ea0fa43e281e30cda20c449086890d0e07fc23389f90b1e0bec07d87c3191f05341e381d304e519b644d89150cf619b4646c45b0acd322e02d897b06320c8c3e18567089a1192642ca0d0faa1b1450486530d9627c435787d906c6026c04c807900ee26d43cb88070dfe0fcc64189f9083607fc642858f01ae0d044538831122a321c4fa8bb105ea03fc644cc5d0f85321e3e281e3163d3216504807b136a119c242868d08a6249c3e1882b05be22b419d4c8380f626d41a683450b1e1f0c22984849903168c5d84c7f813602643cd4b8f93fa2e3c4fc4c7d813602643cc4c7b813602643628798988f1f746234c7980f2016400c86610dfa1f0c17d827098ef0bf41384c758dfe19d2639c1b10c8131c60ff868898df14ac31e4c6d870a27b25a2c1ff0f761a245a2894a98d7203c2008bc118d30cec633c9651157255c4554c6592ca318e4ab89248ee71c343b94c618cb61bd2416cc23105a251262fc8f5122222ba62ec015002e199262dc8ef12ba252a390c6af0e4131660ff89f098af078c1864c558086078c5d24c4b8fa2312a629c2cf046d31461c5812e989f0dfc4fc4c4d80ee015c05c814c989703842ba4c3d80ee26d405a8100987701ec03c8059100e20143f687eb18760ebc13881d103a6115437a4c3b80f6016c37c86f70b8e115c2644bab80f201dc1ef8b5708352cae04d80990e961c343cb4817941a19341148721102e19dc48a883112422eac04d809918122cac3cc8a090e4a2cba61cc2cf0f012eae506864d04521c8450e87c90fba18045d58a11102e19dc48a883112be026c04c879917431c9461c4721845228343268721143a1f743e486011756284461e8677174230725f9c5dd0fd51c8650c8229141a193461d86770dfe1c043f58a1118122fcc2a887209877165448a8831189630243628a09187614cc390c5350e422812625c05900b61c7c3f585dd1422245c41389090b2a16942f389ed140a14ac2fb81b10c7d312604c809507062f8a623c7290fed31162a7814a978720445e14c438bce174a5d5c64d0e021ca44068bab0ced310607786768e4316944f684410b2a283403b805b00b2015c4bd8c410e42179c2b487ef08ca112422680170bb21f0c1da814a9883193404d80990f361e5c36586c50e4a27c4504804308e61a1c490883111aa128c22d8569187f179c50c4bf3845228343268c09045e2fcc50e8c3d0cee24544188921183a1f5a61eca0d0136026403d80790dfe205c36287730f2d2fce1178c0904521654506809b01321f5c3628a0908e630ec4188915163e1bfc3cb8a190e4a1fac5f985e7124e281441585f711e615c261dc4731812283432688ed124215c434385f518431c94402422f981208a4506864d013602643e988170f3219dc3928915106224844af822f143a2cac610422f8fba08ba61cc8110fed30de1c1835c8883110461989ec986b258444d4c338b4a2852618c3c90fe111062208a1898432cbc5044c1d8d5e1b1460e8a0897f7086c3564441888215743f7491b83622eb2443c4cb0bb5110650a8bef1432110437f855d0fd5))) (q (ReplayFast.packedGroup 6 0x3841b4833f18be15e269acbcf0949206640c80069a670a8c150833a9a631ee46254d2f838a07c2696c63b0f1134ae2ee86409a530a241df4d278f9e080c32b86889a4b1ce43fb4d2384de0efa690c45b0cf5347e30c880a9947151c3e14ae195c21a1a644c77f1243328c49044c389861162570c7b50aed1c761e383bf02d62b8238dc71b00ce1c7205cc0b91911347632587c70e5e1a2268dc21506b124964ab89250d11346635f8c389a2f0ba420383a69a2b34543e587d1151d345653187c914e1344e55287c91509344610d83609a1f0194031871e9a1b15042f387ef1a172fa42e9829902d62c340344b718bba179c32085f714a51c863d287a30f3a03843908d06883f066c0cf8b1c883b107c041841c91db0db40d88c4b086a2dc44764d098c2a1fea683c0e10b3615da655ccc70ff1249e492892712ae250c4b288ad19561fe2682c40f1625340e2f885ef00d134062ff864509f615c267fc06500ce0fa267ec4ef0a5933ee1b58cf985d20fd419d4b878d962d1a4a5c94b0f752d3e2cf8cf09613194c57f457d807a2e1a276ccf30afa167c2768cf7169e2c2267bc75919eb104c4034cf38c422c0a276c4ed0afa33c629f8be719db00a4016856689db15f427687570eb22d3c04486231012066c58e4c0d85220fa2276cb550afa201c40286210c4613b4606841701122d3e01d803f169d303620d82b30f2e1fa466e878e97570b8c1708a608f1f14fc2cf856489db1e3c29684ed0fd515f602b80590132026c08887eb0fde33b46788805100e31ec3cc86cb07d204443f7807900ee26d45d5841b0fa6160c2be82f306ba30343e14ced82221fbc1e487eb0dfe0f7c4fa8ced19e31e2c5aa4ced8f8a026c04c880718f61e642088a090d5e1b2c4fc89f105c20d946704b0981122c246764cef883233b6311880899c3078c6708c8699d727840444ce98336164a673c01700321dca672c64b0c9a2a72671c16b0bb121064ac884099c32cdc1874cdf8892132a66ec02902ea0e7262dc7bb18b615c266dc029005a15a266cc7511421211e03a80e9108e24dc42d4cd785c60c3a66ac41106c1229e3e688a699a70b845764cd183ea1a32667c2cf0f1130fe17d87c29233255c48c4111987e0442430c95710c1331e663896691b3255c46c4ccd81960caa458c8cf1161331e57d8686992f1f743fc46f38de60f1a645c72f0e52282432d8a0c98fb01dc02b8c59816e052a61ac75b10092e3e17987c28223044450a495f8ea22012453c5710d0e221657d88f28ee70c143e144558136026439287390f2e1c34506422f87be106a088ca19045e126c02c80570bba044450e88090fb21f5440283630d5e11543a88c970d961e2c50489f10fda0f245d583e913ea10443e281e313f20b843e781ff061e30d445344559422204c03c807b100a20243ec87d50ee61db4508872506c60fcc02c805712f6016c4af86ff0fda11541e48bab0f7a19841f489f5110a10443e288c713f2255c170889f062202f4645495f8faa1f6450886af0d9e14ac1c6877f13da25040d8859d12862434323477394221c9435783f300b2016c3ad8a0d0e3e14ac38087ed0792204c442877f0ddf31e44644111943228142fd87df0fe608bc2ee811114221bbc5938a090c961f1c40887f712ca257c4ab8961124a241c3b98c5913f22e3c3ec47738136026403c807b18fa1dcc3cd4c598d5e1b2c62c4b8f870a27b4466c1b10b3a1902377c09b01321c943cb8c7b0e1a282439c8a0c8223203450285fb0fbe1bbc1e4811113f210045e0895f12c2230c3ec888586c610d421981b1059e27b41c689f082232d5c3ec87d513ea0d8c1c283830d5e27b44f881b1059e078c21d88c7119a255c4678885113e244c11c830d02221902377c775140a17ec3ef805900b61fb437f871f198e0fcc20083fb171e27e44fe8c4d05f61bbc1df4cc7901a331c50486b10f8e1cbc3fd8ccb92ce33264a18941184d331e40687d90faa0d8c35786c913e20b3c611893b128225844a1895f119201445e08439140227e40d88c9d13d933162cb8c6e998731943fb4cc1996a27d265fc20f0d4d2e3e1f9840107f62e3a653c729194e311a659c4670ae131e64a1894098b331643444c778d6e165c619c4730a56128260ec2f50f85115602c805700f61fb44048bab07d20ebc1d684550df5304629f858a97bb0fec3fc4ba18e020e82571c95d04a222dc1d2490f8e5e11cc478cbbd0fed2116070836d18961004390cc5f067918fe61e8b628743193433b431d908a01d2117ca0500ae016c2f9855d186615442ca849b0bba27b450a859f140214d42fb831d143a1f7c31f822f143a1f242ca809b01322824239857111e623d44a18911124e25a41d08c7d0f2e1c34506864b18390e865d08a1c845f1f243ef85f70a6a165404d80990bba31ec36287250e921f5c3cd8a0d0dfe1fa4326822f13f2312c47788f512ba244447d892f12d216fc3708801026209441d083f3078627f2117c6c518920dfc4f889f50d821f14117463f943a1f243ef85f70a6a01e402c897b136a28445ee852b0c7a242c484890f12ae257448888f111f625a462585710b7a1fdc62389f908e612a43928a0d1412196c63c87c30dfa2b8c63b431d8b3e28042ca880510121c9465f8a11198218fc18e8a090f9a11cc2b888f31286249c5c8431d8fae) (q (ReplayFast.packedGroup 6 0xb3c4ad4a05940a004c007801111e9372e167895c9b930b8c4734dc7951e28f46d58a509b8b2a6c51f8dab14a5370e467892d17da1b826e0c17f014a055c09d4dbf8e0a0a126dec3850fad36ee3f087e71535134e27e84b50d82118426986789b73258c6bd4db79ae236d647389629b671bfc3f54db18f76234e45289aa800f001c4694daf903a238a6d6ca530bee29426d5c3fb13562d643fd4da9958e238425a4da78a6a15d26d2cda31ae926ae1e589aa9b471f843ef8a749b431f846ba4d9d9b3a367e2fd86011505367654785f71535366e174833a9aeb35ec6ba426384c61be26ccc567088e163a6cbc6210c46004a38ec26f0e39365629485231049364e1fa83a6980b301450f4d9181c215e26c7c1990299086610c86ac9b1b09bc6a286f69b17351437a4d89810e144c6c3c6fd12de09c26c2c07d0102189a6c1c03f0076163a6c0c1b10c8535fe5178ccf143d306e32987c7183535f66ba8d7b1ae21f1c5334d7b87f61fea6bcc7270dbd35de0cc814a9aeb2f045304d738c9a19d26b8c7cb080e1fea6b7c52b008612926b6c51b0ee235ae041862c9ad300ac014832c8c53198c17b87c28c4b18a404286249acf020403e862c9acb150c33087c29ac706740804d618f621ecc2ba8d5f98be0cfa6aec59d1461356e0ce81069ab319743524d2f85ee1f0c0e4832899fb0cac19882f703d9012604a804883830ba432681f703b6096c19f81c1115933865c98a3906da287a5c9c37706d6288a4f4c00900160c124f2ca2901c229924f0c56702ee158a4e0c2f90a8a1f0a24dc49b0bca27024eec0fb06b527662248463139126f600a82f91379275654585991461274601580290661273601f803d0d59272637a896f0e4527165108385149927062e385e912de01a24dec0cb13730cb419589b5852a07b24d9c4650ac526ae171899786e2078c187498387ea0dac2194973898e11624b7c6f5051a1bf24aec7cf12b925860d883770875257617483f506d607fc19d8b730865256e462893d1a5a10ea4acc64312821e224abc6b519c125563588b9292a704443f5401b9346006a4a7c993129d25364c5894c929726ac4a54949934e25224a1c9af128524de4cf89369223261c488490592fe241247fc99b11fd23ee4c188fa91f3263c47c48f5932e23d2044c97b011123ae4bd88ea91d325e44744039804e00e2017c971005d230600e88c092a300ac67e4049804e0122023c027008d01160468031008902264b980888027004c044401180220222007c00f0111006e4ee801a929f273400d494d938a006a4a5c9e5003525264f0801a928727a400d493793b2006a488c9c1003524164dc801a91ff275400d48fb937a006a47cc9c9003523d64e8801a91d726d400d48e99366006a03fc07f003501f603e801a807f00fc00d403d807a006a01cc039003500be017801a918325bc00d40818102006a01dc03b003501564608054800f23040034075920a01d2410c9051041208e49b8822903f24dc40f481d92aa2072429c95510a520ce4aa883291c3256c470488d92b62232428c95b10a1215e4ac885690eb255c43a444592ae1112473c95d129521364ae884c91a3257447d48b792ba22da439c96110e520fe4b0883e919f258447c4849919e21220c5c8cf0315219e4678866815324440544895922223fa43cc91111e913864a184e0850b250c14241c1928607023ddc9530f7521de4a887ba90eb25343dd487392921eea438c94f0f751426475850889c323a4270484d91ce1382222c8d108890a1644a8284838321dc0e0484990f207020c5c875031520fe438818a907721cc0c540a9909a02a203ac84900e9015641f8054907320e402a482390760152003c823000d20864108006903f207c003481d903a001a58cc66316312fb63f28bec964b1f3c592410b86d2042a570c7cd15c121163e8884498d71f2c6354ce18f8a3382580c03316012be601a8af8817302dc05c4cb98a9e32e2683c7d11a0d2e4e3e38b9283570dcc0d543ed8fc20fb25e5c7e1179534763588d1c9a0b00fc6824d1185fa34425b3c2f516cd321e35a8c86963700fc58d40eb806603aa076c03301d90b4604882d08187008406140c580420312566c7e1159903a601980e8841300d41044207806a081a105c035041511ee01b847a962b197c58a4045803e011267ec2891a5d327604d8cfc9893168c64e4b9f807e2e7a298c6c9189102ce01d80b28a5f026c2974483807e120a243c03f090d122601f8488890b00fc242404980720122296c09b0a610b7604d852c81ab00a406a42d981320b6214fc09905b9011e01c804684f709ec14f4b13807e2c4a07fc03b01fd040601d8100820b00ec08241038076040a111c03d0445087e01e821e820f00ec08342db81320b6a0f9c02b03e506ce04b81b2844b00f41124221807a0882232c02d08c907c601581f083db00ac0f641ef805607ba66fc4e519bd355e2fb8cc49aab0bec68d4d5383620dcc21a4d5180ce0fc26a7cca50ff1353628d850d0f31352e3c9850f0f3535262a3858a9267250c499489f92ae227a497c95d125d351e0cc83c09a8b1c3c38880689a8709a41df4841908201d26a0c28d04e532362398c8c9a7f181c3fd483d80aa241441e4d3d8c1634ee29a857089df1e4c27787989a7319144a0c9411286243269bc2e10fa2) (ReplayFast.packedGroup 6 0x2ae470085f50c022a342cf8b1d01ae1f641b882e307f626ac1e5889b16f62b4c462833d1aa629bc1c28a329c0336ac5244d0b8fde342c3f54ce38732338c6534cf18a26337a671c5e70fde1fac14c839900ae0fa2653c5e70fde1fac14c854119b63434653817500d22c342ec80ad1aed329e14c85410bce336c2b484f308ca01a42248ce2985b05d41f44b4f8e921a924adc72f159922462958d8089bb17d406b8b1c85e30bc46dd84dd112228dc52e8a530bf60fec3fd896512ce25ac4558c79105e296c2cf87d916aa0d8c357895b036227146cd81ff14aa2c9c52c82cf13060f243f686ff1845256e2cf87d906c627d421c8435059e0f246788a5891a714f440e489189ba0bc444888d305c617d42fd8a970b3e1f6458e836301ae0fec4d583cb11362dec56988c5067a354c5328385145111ee21f847a9123256c17184dd05e236ec51f85fb07f60f2c3fd896512c625ac44f88ab116e20bc1d383a51aa604d409c8a1f0b42291c50f83cb05c61f641b183850866335c1888a3904fe34cc0ee80c304be224442a495b89ba0bc46dd8b4f147e256c3578b55148d256e2fd8a470b3e1f644ad8a41164e2914602c7010a56329a4adc3630b3e19344dd898105c614fc39c895b0fee14f429d896512c625ac4558c631bfe20bc60d868703ba119c40c858f10f6035c69683631472081c1c282a1079630125a7c4dd05e20b8c29f88d30bea17ec54b864d03c6167c5aa858b0fb21abc23383631bfe248c49e8c1515222c9c6168a94926b281c4e9882491a736ec6d544dd85e236ec5258a9b14be0b8c26e85f51356226c4518ad310ca2adc2cf8b1d01ae1f641b18a4b11a62fd453848d386c60e1451a859d0e17010c0d8811889bb297c1718ab9149628744f389ad07322adc2cf87d911a626ac1e588a11136228c5bd8aef15f632f4462870b059e2acc59384dd15491c2e4b08983146a0e1453844dd8b3e1f641b187d50d5e078c340864b12ae1b3c439867b0dfe13743ba8b4f0a7a14ec3f5817907d2177413c8e010e161a3449a81f915b1234e29f81e305c6167c3ea86af0fb20d8c3268dff127a234c55286c515661c04701c52b199d234e3ea86af0fb20d8c50d89e7135a380c469891e9c07078c171864d1bfe248c48486770cf6116c2b38563017a1774189889b119e21cc70086870d1a1cf436b81f90b821cec6f14e01891a122c31e4dff96f22dec33d8827062537f629f85a11bf703e42c64df98a76239a6fbc1fd03f22b226fac51f0f2d37ce2d085629be320d46f7c5df0a4a18f26f6c2cf086537ae07c835a9bd308e411b81b70415379e16789609bcb07fc60d4de38a7a14ec09b8ac89bc314ac5534ddf8042008c1894ddd997a18f26edcaaf0e522aa26ecc8b911fa375e5f683a49bab32b46624dd3965a1fda6e3c0511aa63716417896a9b7f11cc4534db9859e0dc42194d2d880e0cf24adc6530e72239c4b187f691c714642414505819e15aa178c2f10a09207e33b8ac70e0620da282ca5b1b3a36ec55b8dab148d0bc66ce8dbb1b8e36ec1788dc489a7030c40f885485e3165c6dd84d305e229746e98a4885e30fcc29a895b14be28dc4c289bf13e60144282896512c6259c4b4896b177621d44688cbd105e15c417782f108d620744718d2d0b7a18f42df84fd099e04d441c8db1096934b64c289bf08d6207463c89f30bc2177c41c8db11a5a295a6d8c1e1079a0b2c12a8dbe9a5b17743f787eb07921bfc3868a590d7e0b3c696843692b70fcc29a82e312b621cc473889b12c61fec4d58a4a92b736c44ad8a4a9b631934328864f05c60fcc6d589ad13ce26ac1b883cb11362dec45a88c5074e0e942198139058e0b2c40e888f04bd34062d28b71870a1f62269c5351b76134c52f8a37130a26fc4f98a5d0a0a0fec028896512d225ac5dd8875197a20bc2ba82df05d2035c526835b06c6271406f81b10c8a340421a8439079a0b1c420864109ae059c41a450593e626fc4fa8985130e14d43db864f0ca2193452b83fb00a225944b1896712d22eec45b88d118f232f42b885050bba2dc468185bd0c7a16fc0d78279099e36be09c8ad48a0b27cc4df89850fde1fac1e486ff0e1a0e9c1d28a59026e04e468c881d0a0a0aa418e44d38a6a36ec17184d31496256c4738db892b726ec4c082e30c9e19441fd83cb00a225944b1896b113e22dc41783a71aa604d409c8a1f15b2169442787d901860d8c18844d385c614d46dd81e312b6375c6d78ab900a2259426988749b5f0b8c29a8db103c614d4324864d1baa17c408884d30ff626bc5568d0313562b3c44d87ed119e0a2c2de84a90df5134e32686510c9e14d44b2896312322eec46885710aea16fc2de803716d604e46d784d29baf0b8c29a8db10bba374c6eac64d1baa2ab44d5837107962dec3f588c50e1a10cc1678ab29bab194432781e305c614d4028896512c6227c5dd88b70ae215d401b8b6b0fde0f2418a8cd7074e027c1b38375026e206442c80e892b70b8c29a8dbb12b636c2429c8531071256e6dd895b1ba736ac55c495b92b62dec4d54dd18a5612924adc6510c9e14d46dd88ef121215c42ba803716d6061c6e6895b0c7a13ec4d583f711362b1c4678819014a16fa4adcdbb12b5373e1fa8a709b9b024c047864492b7177432686c11b562ab43f587ef0dfe1c341e483711566)))) (q (q (ReplayFast.packedGroup 6 0xbcc29a87e719da24442ca83cb17e22eec6ec46e9833e1efc37480870a2e106c1a8c3510d591ba63df800d01120af424186ac885b017c030880510120b0455d842d0eb61d943a8808908320c6618c871f0fd910b655d898f1012201416083f312f6177416f87c112f225c4006800b003a002447f86e90f9a23d429a87e719da16542d2890508e62fc40d88bbb12163bd432089a30e961d5c4cf80890ca6376420c8c5b085a1c844c54abb90122014160805f00c210541d680890fda1d5c3b0871e92f71f04006800b001217d430085f7135e23d440288091e160b04374841507723c3404446e9900a202416087c112f6017c02e80610dd210640448abb1e1b14542ed46e9901220141608f0d0f82106c18c8085032e1fb43b686e90bb53c4e69b898a9e171f0400680610bea18044d7880510121d6c3b287671e153c463468f0f81be37da786c7c1001a01844028bc510121d643ab8f0b899602240cb85da9e130b3c47d4f078ca6229a77cc5130bb1336e3e08cda86330174006800b001227a418c8ef913a22412782c7c10b3e33b24e8c98f13160b7c006800b00121f642ca83f506da27442fa8f030b3e253a781c97b001a002c00487d101c20cf44578879189614d465388f49e0339ec21a49d1931627a44e8898f07ea0f243eb82df0f8200340058009100a2024160841b010a066c77f894f0b261a642424eff83622014392836d0d5e003400580090fa2038419e88ad11562bec46384351026268c4af8bc511fe32344cf4efd8322202277cc7d90052009c0048ef90b46356c0928efb832606ca77cc80510120b0420d819b0322049277bc8110c02368277ac81319892fc63e68bf095971c9c56543a183ca0e82779c0d106553bc63e685771ddf22143464eed90d61292775c1ff01c21f3423986bb0086341c47988f716c2219c4588237023210a41a04ee988ee11e45644ee787ca0f9c0344ee387c20f8c7714ee591621eea771cd0300d213cc3f54ee1994e179c3f787eb07c20f8c27980689dbf16642ff8d909dbb0f0414583c69db732841e282b91a813b663e180af060200fa76bc6bf0c9a1ca433a8ed59a323b4e5bc893c9d471f143268ea317413b4648c889f0cee3b3e3db830e9d9b10441df4ecb9d4619d2764c65105ca21d2763c56d0f9a1a340fa835906ba10640804b4f8cb62d3a762c65105ca239a761c37f06b1062601b883703113b06310876510153afe0ca80fe9d7b197432f89368313140c0c48ac69d770cf4155833e9d7314dc23585769d6f08541c1824a9d6b02fc173831095b7194c56d4d878f7e361a759c011002600ea718c58f0a2e2e7a6efc093011a129a307c60f0fed097e0dc827d04bd23c639a846f11e12dae010801f16d6377c718897c9d63046443388f69d5f0b242194ead85320fa2755c44708c93aa635f8ba09d4f113c28884829d330dc474c4e9598c62eec2cd8e949743078c5d04ea58fee311c3978a9c9d472bbc4384ea1806200d40f182349d3f024c04887869d3b078c70c4e9b8ca6239a74cc7e107f63a646e287fa9d330f2c6f64e978b2e3a562398e938d0e1ed42b84e918d8a1f6a23dc59d08f53a3e2ee8c309d1b0ddc0d884389d1707fc6cd4e898cae07e43444e878ac63a162248e8389ca1192740ce470ad139fe1fd8e429cfb20cc41c4e7b905e244a734ce69094139ae2358e6a9cf306bc0b286409cef02f42b44e75813e03aa739c1d715e939c62d085649cdf15042f385649cdb13942ec4cc78a7e15046ce4b9d8e8611c46638b9c9cd714dc2b84d9581263652734cbb911a9326e07c85a31935399e467890687a30dd41e983d1106d39961fd8db9879636e20d3c6451bde069c4124e638f1e391c5f44e4d9c9a174a730c54f1cbf0bfc3e14e538bc2394a72ec3fb1cb70f2c6a94e598a2e18aa0b0c5970a5633140b086449caf0bf472ac6630f85394e09a85be9ca3010c2514e4f9c8e1762726c1990bb1135e32284d70c81392e10e86ac9c93116c7034e4782d202b406a4dd1916e231223dc043094a11ec2534bf9806e00c46e843d385c60f4c5fc440b808a1292204c40b08122b1a722c52108de1292696c2e91a59138e27182dc9c8706c421a4e4193ea003c0098011122138fe29f85669c7b060c052813c830f061c0c081189703192c5c0481b9036046a71dc01111f538e6008894890a7214c0614e378e722a8271ac5210c8938ce2cf85a5144d0006010801f0002045a718c8a310ca045a671c5470b4637ea5b4c61316d12ef63098bbd17390bc61cc82f119c627d46538a5c9c5f196c3564e2d8c9a295a715ca590e5e2952714ca570e5229626a5cd4b05b9389e328864f103138960e58270968722a44b1833d0ff6035c5a14e23910608ca710c2cb1069387e43989150ced38762d18b709c37086c2408e089c33023404882389c2f193455442a5854a0ab41194e1593f227b46248a009c27228457786c10ced38463268a8687a30f440ef8cd69c1f2dfc1884e0d8cc6099c37b4e0b879606a421a4d0d81c2287a671c2f10732338c3f08a1d194e2ae2671c2f119c6343455a4e098026003c01e4e078086129a686cd0d156d380638385290efd207e3268741103d34365238371148e179c3f5854119b638046bd85f5142a3432702c1e30cf138062f387ef0792259444f81e319ad338e1788ce31492) (q (ReplayFast.packedGroup 6 0x17d41748f029ea30fcc5ad4f4f801a00240058f2f89da252a565c98b1596003400580090fa23cba565c6eb130e262c006800b00122b2c7a6c2e91e9723e44a58319005200ac77fc3df065d2b2e375898713160c64014800d001600240158acb07ea23e419783df12952b2e006800b0012252c006800900160c64014802b0dd6261c79e8acb065a269c1c58905065e0f244c583df1022204c4d789a309da1f544c98eff0bea3c0a79ec6eb130e0c641b18d6895971bac4c3831900520034005800900563cf445688ab15f6231c4d3832d065e0e241e488fb08660b3c4d18acb0d822c9c47f864b0d1a0034004800b164e23fc78c847313253cf6006800b001225244c5833d0dd6261c18c8029001a002c004802b065a0e2c48280e11e5f33b44a74acb8dd6261c4c5831900520034005800900560cb41978389079223ec21981ff059e266c59389a28dd7262c56589af102210043758f4d1e7a25ac4178f2e9e7b262c79e8993159626bc006800b00123d2a7a4cf4912953d3679e8993159626bc4c5800d0016002445589651e97252c5e187df1e933c7c47a46eb801a002c00489490dd616944bf4f47859e3d1629587869e5f262c79e89930fa21bac4bf82e106ca01740148027067a035c79781269e870f540ef830e84ff0f54187827f08653cbe0d181b3032206347974acb8dd625fc006800b00122b2c2d2894895973cf4375897f00ba00a401380091596049c0838d5b03362022797c98b06ca0c64006800b001210d45fb83c91e5d38fe2d08e3e9e7b1bac79e897e9e8309b41e34f3f89da252273ec813134613b44d340459cfa011279ec5a119d93cee16084229e7309b420983c69e6f0034005800912913cd63e882e106ca0ffc073833c9e67184c237857097ef0d941fa8bf69e631ca464b4f2f878223e2796c18f020d3cae36487da8dd7003400580091292003400580090dd6252a794c5ff1c691bae006800b00121bac6c7cf19129d1bae0d8898b05c20d9418c805f00ba003400580090ada1f442cc80e11e3e23d429a85f7108a15d44d788f7177622c4485833d07e60fd4404880711f2146c6c78627078e020c139874b0dd6006c3f588131a553c9e006800b0012252a792cad3120d3c8e10f86ac9e431cfc4204f1f805a00a478ec5e71e3715042b448bf904622fa78cc59f19db14fc6764f178c96316a78ac98f080e0ba43008f0295ff194c57f4f1391620cfa781c5991e053c3607385749d471afc7514aff8f9e07fc57f831906c60d9c6b4898686330034005800906322522705c3f91c152dde39a8b769e171cd430987fe82bf10e40af843298631bfc6184f0583ba207277ec3b304e136a62fb8ef499b709b437b4c0388020cea5eec7e117b930060d686469743067c0cc83c295973bec77e81b281131d643ab80889577193c3288ad886333c1418c49e98b4627461c687d892f70b3c11948f1859e260a390c4730ca62b2a374c1e30d7e0b3c76888c708650d1e3e88aec86330d1c18c87d8885b04bc095818f03650c662ca8347063226bc4c98009001600344a5897b19b617742f385a511ea24143ef8535085a23fc2398bf111de23cc5dd88d115f6242c4b285bd09521c8440689a30fae1f243df800d00160024357864b114e305439286e88e431f243df800d0016002466287f713461c9439c86e9926e1c3437a442d8a6a1f7c3e4897b12f225c4006800b00121f5c35786c50d92006c47d880d0a56331447880431216242448388d91776234459a8e07182e15d42de80510fee311c23080df055e36a21a3c993063226bc3e48009001600344a5897b19b60b7c3e087bf0bce33b42d288f50b2a1f4c48287df0a6a10b448887c50dd223bc47b88e71162192c326899b126e1c8423384830eba1a9c0fa83471e251c863e9836305be1efc354872103ea30044c546e98b2a0034005800918962fc42b8894d1336119c390442d85be0bcc422898a86331ba41b1899306320bec4c587d119b60024005800d129610b44bd82df0f821efc2f38ced0b4a23d42ca87d3120a14d40708c4b11ee22c419f833d03ea0fcc40387250a36120c35488ff08e6192c35988a68dd3264c18c82fb13161f4466d8009001600344a582f5122225ec16f87d70fb21abc2ca86e911fe179c2d288f5120a14d42398bf106d2038447b88b1067a0fcc403864b0e4a229a374c009001600344a587d90fae1abc4c98cdb06320bec4c582f5122225ec16f86c50d92006c47d83670f8a16543e8800d001600242f385a511ea241429a80e1189623bc47b8b7911622e8419e893707e61a3e3ad88068633264c66d8009001600344a5842d0f821ba4403851b0d1e1d6c3b3875101120674676848306321c843eb869b06bd1c863df83470fa61aa218cc05f00c20c62347c009001600344a586e9100e1c944c98cdb085a25ec16f87c111fe1f34390861f033a23d429a8ced0b2a16944828bf111ee22c4347898b13d22744070836307120cfc0ff88fa8d1f16545f888f315f611cc3e68abb0fae0d7c357868e957711cc2ca800d001600241c188fb0d82192c453472193260034004800b19b6252c21686e9100e146c60146e99326336c004800b001a252c216897b1006067c37488ff1806067c40183f3131e177416f87c10f7e25e44b8800d0016007400480870c3a362420d88f5133e) (ReplayFast.packedGroup 6 0xbc47488c107920f8414588f90df61f9c49b82a5128618ac40885fb07f6164c4a7853500a2258c45b88d11bad0a9600480810bde179c26487bf11d6340c14586fb126e3b9c1f088f912220f242ee8f3f001223d43f382df005e23a4460894f1b0a14d42fb880912be0fcc47f8dd90ca61f343e28874854323fc39286ac81130024044418782da0532044c7250e5e273447f406186560cbc1c481ec80bf00244758acf07ce17c43f7402b8aee140c2ba402783fa0a94344401d83c2076c56a400d83ba0b94189400b81c20452004cf27030e009c00e80890632003400580091e3e23d429a89a71a021bac48885f710221f144d7802b11fe192c23986b317e2229c47788f30e4a2dec57d88071d8e10441c1898f135623ea015c01d1026268c40889af00c2257c015850d05b900ae00e89a7102226bc40989a30112017c362802b0ea2201c3cc841705b1061e006800b0012252c004800d0016253c00e88111cfa26ba00ec01d004f16546768993134e1654044859912fe0e14013401d811200340058009055600747ab897e8053196c3af8cda803b0224155800d001600244c38029133600340058009003a061c46383d5129200340058009005623ec1658960830f2eec44f8b97003a0794004800d00161f14014899b1e960f547a6894b061e3c7c3d688f5134e00ac78c88fb13260b2c7a8810d0d8208e200ec009001a002c014899b1e96061c48c8861172e23644a48009001a002c01588fb003a006c35f8c54803b06c4006800b001200ac47d81e31e32264c3e2897912e200743628b270e161b0406f804317b6147c72282350472030423082a11049061e004800d0016252c78f88f51216267c0c386ff1e6e3c644c981b10bee2fcc320499f918e022418c899f1ebe3d641b083f31aa53d66004800b001a04244a583070052266c155808900be085410e839705b23d644d1870d0e921b143c94f5f8012003400583190052266c084894b0cb61f0c29f8f1f00c2040404284c9134e3d644d1870d0e921bd24cfc009001a002c4a5890b0792267a578c1950201267e004800d00160c64014899b0cb61f0c29f89931e3e267c47a418792160024006800b12963c7c47a818707923cdc78c8993133f17dc0d88af10c81061e4cf864d030d3d66006800b001200ac6f388fa830f242c4638009001a002c4a58f1f11ea1f14014899b1e9625e44b8801d1e6e00ac78c88fb1326078c0d88d5312c217dc36082a31bde19040218f290cee178448e883510ca061c420402985560224006800b001200a41c189489e9b0f540f2830c805b14d42fb857080530024006800b0052150447a85331eb2264c2fb8bf10012003400580290a8223d47ac89930bee02241558f37070a24140d8837f122223ec4778bbb16f2242c64386410dfe3d32014cf5913261f34006800b00120aac044802d00523cdc1c289050ad206c42ee847312963c7c47a85350bee32bc2b84f5d826e0fe40c54f5b859607841194f599e32269a7abc38512913d5624285929e930f2c1718956930f3d244c34f4d97e6252a7a4c37f129135a607e8360969f14d46b4451f83c6003400580091c0a19ec5c086ff0c9219344cd89370e922d3c353846703ea1284119851f058a1e52787c45d0c9e19ea6b4c60b0ae901761e48d52804f0174014802708590aae79b82ab135e0034004800b1e9a241478c89931ad224447a587d703621804787801b0a5619144858f550a6a3d22787cf19132618040d886af1e9625e44b8800d0016007400486cb0d8a23ec47f81e3008611cc7ab8641121621845cb88d91eaa046411a8c171c8a029c7874f578c9618040168029001a002c00485dd0ad2252c29988a70fd61ce4386893685570034004800b1e6e3d344828f19132635a44888f4b0362252c78f87d711ea14d42fb8f55118e242c32086450bba14ac3f587ef13460aac3c588069eab1abc006800b00122e5c5dd8bf1133600ac36288fb18aa006a7a9c7df0c161fea7a8c5350bee15d27a5c00d001600244a48363001a002c0048d6912223d347a54f4f95f63b1a7a6cd0101113d2e1b989049e7b11cc7784f2f8f920bc278ac5f5101135a618c8d6880570224013802b1d6f1b2475b4f038ba6390e28d86f49b1f1d8430e880a95ff0acc16d4acb8f8e0bc24c5c2bd04411c2e2ca870a8dd7022418c802900560dfc19645cf8b9e1322155c3c907e6390a118c2ab046110c60de81b7061d08c6150843281130034005800912921bac4c3898b001a002c004808907ea3d2a044c00d001600246c7800d001600243758987063200a4015832d071223ec044801b059e0e2c482832f07923cf44c587d101c23d3419e88ab118e06c42184089801a002400586eb130e0c64014802b065a0e2c482832f1e7a262c04489af12960f7c78c8f151325022618c898b00be0034005800904620fcc1fa88f9100e33dc40480890e9609cc0cc83c684630034004800b04623cbc4a74231801a00240058f4f11fe262c3e786eb130e0c64014802b065a0e2447d81ff1e7a0e2c48280e106823d3445588c7115e219419783c9159616540d88431023208c44a583df1e0617d45e28805133e1c9457f4f4d801a002400586eb130e3d344c54f4f93163cf418c802900561bac4c3832d1e9e264c006800900160e2c4828f51065e252c1ef895f131e))) (q (ReplayFast.packedGroup 6 0x111c2c78ca919761f6c0f88f858d9208941224f838a6a182c5f84f8180f6016c2a085450a86132458c88ea95c311cc5704f7f8ee21bda573c2c915cd3df6239874311a93de62a687c28c2b037c30a857496d32ee459a8b6895e7153c5794f778d862e960218377174931f602f85d50f860bd463e4f75816e31f418088ea9ee710045764f6d898e174a64ac2cf192a10ca7b1c2cf087534de2ca805f00f201dc03d86c90a622f9c35289f9045e07d42338d371c81322e35b86531d8d31fe35686a5047e1b4a604cb3515a61fec3d98aec80bf017c50a442f885e308a592c4530909254e37f877b0fe20f2421946ed83ea0922373c14907891a7e06385a680bf3db408887bf0c9201e403b807b00b6017c508869f0dce28242cf8f75140202f422084730cc6198447580cb015639043e286ed18fe1f4c36589f11316078c59289f88ddb01ec03c807700b604447b68f750882198c33088eb0196390405686e71412167c50084730f9a3dac34f85950f7a1bb47bb85d9122a28145dc802c8dcf3db4088805b0cb611047ba469f8d3e1acc504469f80be28447b6865f18f61a7c3608f6313e1017e35e8a191ee6254c4fa877502221ef403b805900f6016c3f5871f0dda1b9c331866100be302450e88050c4e17640568f749813254c4fa81110fde0f7c4fe8f7314023de450487cd1812322c5ee896518c611cc4aa4f7b92ca2eec6318e969ef31dd4088805900b6196c599c71f16653dce2cf8f6c996f04447bc49539eda19243e28f73196e196c2cf89529ef31bfc5994cb7941a08a465b495394023dcc02d8f6b1eee254c50c4f77941211cc331866111d6016418381f10f9a3db40888c090f7e1ef4324807900ee01ec37f86ed190e27c45f385a50ad207d41128e4701561a3460f838306b6176457d85cf07e628144b38f5314393dce02d81111ee63dd63de8f6b0ad13dce48e88dd122a2c841838f6d0b2a192402c84410cb6198c50481f10b3e169450089ed0f9a11cc295868d094a07d40218be713e13dc60d88b309edf05242ec4f6d82221ef402d85631ed711342324f6987121b3a604cc09143204443f5870d10262842604ca1902221fac02c805b18121c7a7b3c6b71d8d3d9631388049813286450a81110fd61ef4604878b0faa11047a785689813286408887eb0f7a30242b18f4f889a1baa604ca151432204450e84ed1402301c504809901361e6423986af100a17d44038c5d181204443f787bf0c9201e403b85950fa6205c3d187c50ae227d44798cb51e9e08ba7b1c059170e07c45f34f6191ce22a45764f5f8a6a36d47a94f59816a041a7abc5410f853d2e04b809500ee3c9a79fcbb9166a3ccc39a8f378f621fda793c12f025a02ac0834f1f8bba331278cc0d10ac93c5e33d87b706252fae36081e317d626aa788c6cb167d3c261ef82f5077d3bf638086de9df32b14741498b86ba262c1ad4ee78f8e325a4c1c3f505d2260c6e883a49dc709bc37d4ed9865a0ca40ba8ed89dc30bd419483dd87b60f740344ed9853201a249cc84b12713b3e180830312992ce63648b388e872c845dc8e930ae215e43a187b50a6e14e47884e9396422ee47494ec78b3636fa759c53f0b3e158a745c4f502f201a2469c53b11a539f617a8ef29c371fbc3f583e30739382638583e70fdd375e10986a69b871f8c6e14d8d93f2004400780131299340e01280230cf119a63348d029b17150477c8be89b0b02d46b14d8393da0044009800f1209359e17087d10f8a3c5a6a2c2e106ca0cea685c17501a9340e3d08ece99db296452886b708e6229c66dc72714ad31565f787d106760cf40ff80e114552fce51b8a55149a2964527895d859e204c4ae4bef950a29cc3e78e8a8b9f07d43648a090d9628443578bef02221b2c02c805b0e3e1c8c3f7823d0d921f4c03c807b100a201c5f98c29044a00640e6866303961bf42e787c29853016402b841107d12fce03c8077045e0834179832d17e6198406588ea97e715543e14bef8dfe192c3928bef17e61a225f7c7cd17dd2fce631893f18512f9e04c809504921f4c1224ae7859a2092572c07900ee01ec29985410ae217dc502400980123b8256fc0091dc52b3e0048ee6939b002475949af80122b7a4d3c0091db1268e0048d0a933f002470d499b801238224c9c0091b191c76004871c80ff002403f498f8012359a4c3c0091b15126e004849a80fb002403e403b801200ea040c009010100f6004803c92ff00246c1403f801200fa4bcc009139925c60048d0291d300246a248c180122f9a1cec00907391fa60048ae680d30024034470b80122b3a281c00915c90a863f78a18805f1c2c150802f0f8225242d286eb0fde15a40ba85028e170a8401787c10ac61bae27984648a3f1f7c30587f68a070c7c06a42a1801200bc47587e917ce006c2f388f50bba1bfc35e8503129e14d42fb88130012165c29587bf007a00fc31e890b121a2eec63c8bf105421dfa281c2ab129100be4a4802f00360aac4098503129d0aae00487c10555140e00487eb0bce23d42fb85350bba00bc00d87bf007a00fc2cb852b198a242c4868bbb18f22fc447f86a90d5a1abc36487251e121e1a18cc28b1df90aae2cf8d82805f00bc3f542a582d6052a017c00911d62f9c00480810bde179c26488f511d6340c2ee82df0f821efc03e803b007e) (q (ReplayFast.packedGroup 6 0x1fac3f78ae507921bfc11d8a090d621dd403c807707be27f42bf89f9045e0fd440384350e4a3324464457f8136287411d810900be0bcc1bf8b570f861f5c2bf8b290b9e1b3a572c10900be0d8c3eb87d906e60ddc1b689f513e227e42e78b2905e61f0c2bfc57f187919b6170833e847708ec50c42838ac611042b4423b942a19b45728b3314220a0c4f886c90222026c50e805f00b2016c3f787d50fae1fac38f875b0d1e201435386a50bea160411d8d3714010a0e40981b10a561674045897706ee010c1678c1f046e22245b08b9710ca2374464893f0236381c25289611d1a1e243c3816308c20a0c15781889667026c50e8c0714292b9604d8a1d0d7a28546038a108cdb026c50e805f03ea19b435786bd19b21a9a336c1f500be31ec353866d0d8a285249cc53f15ca2802336c66d142906de32881b70ced1d1e49c87468cdb2844336893f18f604445998c3b102631f261dc09b143a1bfc61d8a1898fb07d402f86a70d92380c4f84b3380b2016c599466d8a5607d402f8c7b0d5a119c353859d11b21294021866d142931ee04d8a1d0222016402d87510eb62cca624c7350f0d2dd62b585650a861192506c33f16ea08d24d9cc6319a114c600b85451365115600b80d48137285422a809b14023124088805f00ae14fc3c78531171e0352298c53f00be397a04dca0d142a026c2988454941b285450689ed0c02115404d8e150e4a20444f88c1f142231ec6544c1f8d82010c1bb81b1059e14ac322890b121a2e5c46c8c790472381c3388c228a6314c46544a0d8fe6204422a809b0e4a28543e48cc11c6a28242988c7d18f628443948c1f14193dee43d820a983f017c65a82f1183e27f271acf8b013538562cb83330b3a3852654cf8b1411328e14082830875313626f84d90c8d31063028e34983f3e043e1409b942a115404d8c4108aa026c357805914121ad435889f114220e0c60f8f87170e07c2620c5310d8227c204dc4550fe601e403b809b0f3a1ea43d687c70f92285450481111402328c6208c4d0841328e624805705fe0bcc06a878e988311541998e151402167429889f100860ddc0d8881100b23dec06b811910c2231c6548ca313fa310472e8e7f069e086c4fa83c903da0ca27bdc04300f201dc03d8b6306c239040fa81e3046a220c29f859f1bfd026e04d8a1491d7192c344409b81360fec4fe83f311d53dd60f981d4995314fc50048eb88aa23ac626c53f194523ae22a82fb00be1f0c45ec2fb00ee15042a28543189a23ac1e381cb06b20d841c281008137204404d8a09117a28043008f7b0ffd22f650a809b1412192c22a83330ada385445e896512d6318c417868903ea14fc6208ca380be30fa620c8110fe601e403b89fd084239744fa8b7785e63b0a45ec81100be01e403b807b0ff22f743ef89fd117a281204dc455013627c42988a148137026c50c463f838607b204dc81108aa089c5bb8a150fe631f44b5882f0222017c03c807700f61f0c31f89fd0fde0f241ef8e410f8a026c1b88ded142118fe22a807700f21fcc1cc84211022089c6208a15196a14fc31f4c4180f201dc03d8c4098fb01e403b807b05f60bcc4fe8c419c8230263e282f096ef204402f807900ee01ec3fc87ff17ba1f7c30089fd140a280445ec2fb1945115640889f9181227c422a8927141222f450a4aed8e1220d2493c36b0f96100432586b503fe249c34448bd88aa27e460489f106d61f2c20088110d8222f43cf87a519821fe44f6896512d606c4455882f15da10e450082cf0b3e2c9c50848bd88aa27e43e584011022026c45e8a108137026c04c8c7b0d8a2c9c3a4879b0452283437f864d1882325a45ec455181227c440882cf117a232463c8f44917b30244f882cf08aa286408889f906d61f2c20088111362022c0af8439086606a41e487f10dfe1e04654893f12761ebc3d987e1123222ac59a867718062ddc0f081e303f60f6445e8ac688ab286460489f10e4a285422a8a0918f6284435f8c7c99831f146604c7d943220444fc8c0913e20dac63e8a1512d620bc4b38c790e4a04442008c7b14220b3c4a98c2298fb04444fc807900ee204402f807b17a6281463e87af0c9a2f0c5e08a0d140217d42a385d30baa131c7ba87c298fb3e2c504807700f201ec4fc8bd3140a286439281110fe6108c02f8a1518f628443948a0d1f1e31f43f089fd1e120bd41378f889f1f286408889f9181227c43e580790fe601dc408805f00f639043e282f103c627f47c786f70fe209bc1d98f899f121f0a7c7c9f118f6284435f82cf0dfe19dc7c6cb79127a308a63ec07700f201ec5e98a0510222f0c5e08a010bea31f27c5ca1908ab1cbc22a8a109a9f1ca4654cd4f1a3131f62a38c7c9813026c04c8c09142232a43928a150d961e627c4c54f0a9a23aa7c3c099012a093c0e1824c97a720442fd8bd29e97113c2424ca9942a302450889f90f96100440881111952325c5068a191ce71c343f54ca99812284436589f90f9610044b28ca9170e27d2654c8ab113e044404c80950f8a0d941708d45195207d450082491ce61e3a654c099012a0d941708d4515da07d44f6838d0499302650a89f90a5632a45008597181227b42d2838d1e95302630087cb080220440d8836d181232ee48386449953044404c809500f2016402d8eb30a7e167c3c784650032) (ReplayFast.packedGroup 6 0x258c4004ecd8e72249a764ca4f05d22932265c4e709952fd61b28bf49d8b078c51d4ebf86ca0dc451c4ebd8336106a754c5db0ba605b40a54e978162052a74ac0571012380c40249cd80ae003c4e64e938c963a4a66dca5919b62952749c6871cff1ad43588a449cbb08441ac4e5382ea0fc2724c383078e072c1104e45882e38ba71ac6210ec22012717c763100d3896160876c9c2b015c0088013001e252a701c19b162537fe15f891780ae245a68bc2271a2d36663e28d989af7166c6bd4d618e0235826fbc3071a2d33461b68cd08137203404d4c3d86d230f21d0c705074136ae3e28ea895cb1f1c57249dd85fe27723b5c05702d201a23b4c769010e1daa6d0c7c51bfd254e3bb89529b331f846d548ed8b3223b26c8c7c51e2d0076011801c9b131f3474b4d7b86d63baa6b8c0371dd135864078ed69a6f1f2477b4d178fe60bc266cc0351bed322e3938c8a99a71f347494b698f922da2668c7c91ee533063e28ed0996f1f3474a4cb5902239fa4ecc44d13b132a63e88d60992b150c6cc4935933224d263ec3991b41026e3e4809a98f7193477e46158f921852627c7e11af5300e3e58c02987b1f446694c3b86e23d22615c5971e5130a63e48f0a982b1f247994c0786e23d0a5f3c7c51d912ebe3e88ede87431f141d04b718f8a3b125a7c8111cb92d063f38e529667165c7224b2b8a363622578c7d11b212b963298c148e431adc3904add8e723b9a50ec7c91ea528663e48b4e801b1f1400642198cbe086250ac7e11ae126ae3e289aa94231f8468b4a098cc63b8a500c75b1c5d27f617d8ecc93f30adc71249f58a223d2a18cc1d1063127c60588ebe93db196c75e49b180ae0044007801311fd266e0588af092ef015c0078013002225e24abca47042a2a8249cc3850702291a2bec0570af9245e008899a917f0b3c5bd88c512c122f63d787f690fb02f45ed481786ca245a374c40103fe35122e7c3010f8511060d48adc854314fc3e142298b462eba088c04306ee08e204dc601188d025e17d841106b102562bc8b2d00a1022e00a80d480f7005c0a5407981a20e1c19640778802351202fc1f51681016e789892a80b323647248eb280af286450a808b13da32d450a809b143a01642768a01180e2824595805700be1f0c114808b13da025c04a807700b6173c4f886b5102e2dc47ac812680b7285404d8a1d00b213b459581110fd6015c02f87c300ee01ec22087d50a821e2c7b24059942a026c50e81110fde0f2402b805f0f8632dc114808b13da01e403b807b14220a8472080590aaa150429f87d90c4e0d8c1c68809102627c41f986e880b301ec03c807714220a84720809b143a04443f783c9196e08a42e789f103c61afc02c83631da2231c49f88131929016615085cf00b2026c50e8a1502221fac02d871f00ae017c3e187ef011627b404b809500ee1f643eb81250b4602d4367810718521a3a2e7c09b143a285408887eb00ae017c3e187ef011627b404b809500ee0e343ec87d7024a168c2e780b5020e30a41ac405780ae0a8604589ed196a285204cc44f1b0d015e50c8a150222026c50e87ef07921fac37f807b00f201dc72082a113f20b7c02c805700b60d941f48301075a07c404c89f112ae2824603868f0e3d026650a808b13da026404a8079071a3e1412742a18222016402b82f305f60fa41504673838a07b22bfc3df0fe10f6645f83d885470344197423f8a8e21f211dc20d06b108be1fa8c2a8453022c4f68cc11429022e04d8a1d0476282411f8915123a2ee446e808b0f3a1f1450c8a1513ea04443f7822f14222cac2768b87140230ec4f886b30b3211cc0218441127219ca045ca19142a022c04d8a1d022208fc48f88a50476282403c807700b2015c03d87eb0fde1bfc1e48ae51026284459582a31c820fa42bf89f905c20c3c4ab822913e21b2c3ea457f80f601e403b8e410792026c50e823f123e22947888c2913e2078c2bf42a3813628740458813142213b45008b2b02221fac3f78ae5047e2454569823b141204241ef8b8713fa27c435a881716ae27e41fa82e918a9022e04d8a1d022208fc48f882f142a1fac3f783c915ca06c421a83f3100e022c11783df142227f43c583f5189e1f5a045c09b143a08fc50a891f105e06c408887eb0fde2b941e4843507e620242fa843b0546229403c807700b2015c03d8e4107d215fc0f1808b13e115fe02f830f05be0b843e189f90a7e22f2045c23f123e229475a8915177208ec504809b143a26c4045897703ae07742bf838313f21f3c17083ff062202f43c78a010b323ba46c8423f847e2862141c43508760a8c168423f847e284411d8a090c96026c50e807900ee01ec0888b2b0fd61fbc37f86b317ce08a461d867508b60a0c299853f166530ee02d87c5142a27d45ba83230fb12f9e11d8a09047e2844359809b143a04443f586ff1656192c03c807700f619dc33c87a308b6285414184ed166715045008a050c4e17dc298c8050e4a3b1a11fca19047628243588111142a1fac11786ff04762824084809b143a01e403b807b1c821f146438b1f13e2075c2bf8531070608fa298c05700b62f9c5ba853101a908fe4fc823b1412192c02f807903ea089411f81cd0faa1f0c2ca859f0a6628040708f3c8aff026404a87d70fb2173c122422f902606c404d8a1d0222))))) (q (q (q (ReplayFast.packedGroup 6 0x52c0328464a0eb104c20a8010a0e719d4838caab0e022ac2837cc651bc941b63f08a7ea0d71fec3fc904d0e5e413a834c2c105721bda81bd0371571419e3e387cb14cd41964178cc2a0c7106420b8010a0c329fc604cc0914b9417e0b4814aa0bb165c545505b85fa1f0a25bc085096e006400a846500ca052c6c5505995722aac60d8aa2839b1ab40e687c2a0af29dc52a8e5b145540fe54587cd154112de25b8019207e119403384e509d615042e9851b0d96021c16c8796a087410c6898a8ea06f1f745554e379c6e2aa225bc3010a822c146c583b10fe240dc25b86170a262824824505583fe306a829c3891f8d41268248ab0896f150400c85d3096e11927c0caa3149229bc52e82e11f01414655c86011519413e3008a84a09b2acc3008a88a0973714661504995722a345558aa31dfa1c82783ca8915662a7c55390450e723c1a823cab3153e306c553504588e62a7a689c7c71a25410e3e68d12a0831804545503fa076362a077c0ef0ce940f63f58ab4a0770ec43f88ab4a07315fc55a50378c3a0c042a085d30f8612dc7b55035905e247a819d0330fa21f3c542503394c61f3453348ff94da1f44545408981121cbc39489ed11fd40c657c833a9c73003c71c502f833606541e34107832a02c4083502d8bd21e3a815c1e306e208d27b6c54d1ed9250e0088942a0530f9438c87ec9dff0bd477f50278a82362c66f85d8a04b1d6c40550238f860bdc17c803ea043168478c501f8b424064068856509e225c4567901d83d60cc280dc58b0b1a120407b89cc808b06bc0d88044a033034471f4ed79dae10e26d7c1351b5d253632f865d129940563d4879d2029405e17f82fd005d40560f18676a02736ac3808ed49a8f066417d83c71a8e0a2c1395011949228cc6b78ab09cef177473b50078c461884808821d200e1efc17e90090d59401e10e8361200e162410c501185fe003c10e8ee6a01f1d64403500d882e106400940d58ace278406a500b84220d7a804c47f007d3f8e07e8fe2a00f35a41b08ee71fc63fa4802803a9ad310646b44ff1870201240934d0589023414206840f1fe1401623f86aca00703ec7f4500185661e5a7ffc4a90b79250e007801312853ff63af875d13993fee3a9875513991e463cc879105260b62351c62301fa10640418d110d46365c2c9854b00f93fe6179837b1a353fde23f8481001e00fa7fac013001e00444a74ff385e60dec7ee4ff19f5225dc34a87bd0b253fbe10e899f0b253fb6126824b051e0b6a7f5c2f306f639727f4c65f0cba00ea7f3c6eb0ad1142e28584829fcb087420b83589fc71d943b389cc9b2f365c2a485929fc32d443214f218e823c827efccf7100e1d5c4e64fdd842a0d72598cb3100a13f6e3c78eb302ea3f6627980689faf15047eacbe90ba6050c25f80689fa710cc5bf830e9fa3167c6084d4387c2350a76cc37b05e63b627e7c7e50fc629d27e1c8c11f863f363f687eb0bde2b3a7e4c28b04e9330e4098fc898371ce46618c1a9f971c045434fc9859e3a327e3c1e706513f163f787eb1f871c5c5674fc193561f143258b5e91c71a9c47186a89f7f1f040f483e5065d3ef63b388069f770f140cb814c9f731f04069832e9f6f0f8c7dac3e100d13ece25688249f630f844b84831865220c41974faf86d60bac0fb8c029f5b258c45b8a109f570534034819707c23a2e13283be80af015c7454ed980ae3b62770c0571dc1386e02b8e1a8013015c0044adf80ae2b7a567c057159d26be02b89ae9347015c4d14ca780ae329a4cfc057133d264e02b89928e3b015c38e498780ae261a008c0570021003e02b800e8027015c0094d9780ae365a4b8c05712e1341602b8d0491d3015c4744cdd80ae3372460c05711810e7602b839c8fd3015c3f44b1b80ae2c6a023c057008d2c4e02b8b1280d3015c034470b80ae1c2a281c0570a05061e1e283bf032e061a7d4c057122e003c0098011007e1aaa7d3c70d0df13e9602b85e90bca01a27d1c5350bee2fc27d0c0d102e205cc77987c10ac9265e3d6879d132d3e7e1b8830e9f3b0dcc75a4f9b80ae2b3c3f68297065d38e602b80131c7133ae02b861d0c3e33aa4a4c0571292188c310800e9293015c31186210022365c4a44f99900e37fc1b04f978f7a13cc27a85689f2b10045594cab8f421e743cf872f0d6e32aa7c9c7cf19222bf419e43dd80ae0f727c8c299052e0cc27c7c65d0cbe23ea7c5c0570e161bda71dc057002638ea701c05706ba1aa470186a6847f14542a385db047e174c7c4c16d1d2d3e1e05580fe9a8f067c6a34f8588e214842524f8186ce07fc3e786b50c961f140f1867b122a247c569888b114a0cec1198425061d3dce3df86a91ab20afe15f821e9cd339a42bb4f6585fe0054594837f015626e27acc59717e13d4e2f285d89e97203c20087fe908b1ecc3d8860110893d2655c8f438fbe2a6279bc6fb0dea0aec1384f339762289278bc6f51e2e1be2794c85110b13c4e02b8e091e260f944b84f178cc60ae41384f1380ae38242f889ae9e1729ec3f38a949c13015c70487ea9dfb2bec4b3892910f21cbc3e48597101a180479b8bf09def07fc35d868c9dd711cc2cd87cd0e42221644285789dd3144422784c89dcf03ec1b04ee3802e040276fc76710153a5e0ca8e968a4f149c23084a09daf06a46ca4ed191ce) (q (ReplayFast.packedGroup 6 0x44de1748a6ca26b198c899c0ab007544c61ca89b8a25f1bd415d86faa25b1be4043827084c71d8c131512b81061dc2706ce0d00d144a63b382130d59449e8498a5aa24b0cac121832ea2474274813910f0ac9448684e90270aca187c82f511f8f8a296a88ec40114c141068208ab6a237198c13386faa233163c3e180fb0cc600ea88bc5d3221e176288aca8d17e22a8a764c3f514dd2eae5d58ec8842f0d6c1ac803b042e2732889cdc5196944468138e6f221f066482f510d88ee15c2881caa3151a440c597910b98ca2002881ca7f080e29ba796c12f137a3cb409550d994fe2a8c5558a6f0e722b32868ce8508ca13c42e9509787f629fa843c3fb14f141fe0f18a5c8a1f18741ddc61f1c290ee6007814a876f1994807801086a70d4c397872915390d4e54f8739154d02de1a990d10776153483f844d088e112400c90d9016e13c422d85610ab6179c7d283b7212e143c00990ff209230fc79187c30a360ee2287d089187e0b0415e86ad0d9e143c12187d88a1f0fcc25b90dd210e0ec42fa85da876f0d4c86c90d10a9a113405b8c3f1f4a0eec83f84470892143c21186cb05661f0c87d83b68a1f104c8819107100a143c00950978a9a441c84b50ff8a823f4487f858e87730ee42ed50fb85ea43ea86ec2b905660a6a1ddc44d0892153437d9069158a0eec2ed819f21b9442633a8b79127a1e045585107882618740095097a12e176a882c2690df5440e2098415002618743ab851ca203180454350ff8c2e273283fc19f20fd43f63e18303060225fa87dc30103dd427e3df8663213d43e65468a5d14de30f45194d498c32352225bc2f5096d43de0cd89cc876f0edc1d6829aa1df297c52c8a5521de2942736c54d1cd943d63e1862905f201f2736c017098e39b2879c81110262aca878cab7101a2aba877c473195543b61598244a1d705dc0bc832ea1d30dec85750e794e6038451250e595562a3455187211561438e1608804a1c3204c55750df86fa42ba86ec51b0025434e0cd819700fa0bfc05d495d94fe29741e5895ca13f02ec03e4f6989e2427a1a9cf6921a6067c1a9862d21b7021c2104353816e13c475585410ab6163c7b48f6b1eae0d4c20e50018582400284fc5411d0a427c23250d9816e435e2f38ab4a13f005c7364f69816e179c2ad854109e2434c0cf88030c321874853857d213e2ad470a87d90566105c3cb8465002e006422687c30d5a3da4182495d94fe29bc5518ab112ba292286ac6490d5a3392869c541016e434400b84491cd9434605b90cf89e21192736ce6d0bb541fe042819719be176a77ccb7920e539b60b68197029512de1ee832e816f3be42a080b70fe20f841f183b11cda01a205bcef9096e434405b907f1d0a433c28d8e14a1a33be405b82c11d0a433a25bd07f1df202dc25b8f6d15e62fa403f808107621fc470a50cf8dea1be43de83bb0bb143360cb807d0a9e175277cd0cf016e41fc84e90cd002e003c28d8ef8a19b12dc05b907f0a823a142ec814b00ca018c7b58f369df33be48668464a19f02dc1608ef9219543360338f16a1970b041318f16a19305244a550b595e642d42e94f6f8a9e3dba642c2f9190942f65218a9d150e42f45164de5955629bc5518de51491431e83d8ab6a18b29fc6fb8a5c9c5338a452f50c394ee1cbc53d4bef94c62fbc51e50c18c3a385285fca7d14b60b8c1d350bd88e63942000c00112f942ee20b8e14a16f0b8c1e583a6a1232ae43e38aa2a11f021c20d40b78a8202dc25b9027029242d42e983b10fe20ee483f90b7211e424421150b98e722002847c413211d42de2088541156a1f0c226898f0b3e25fa85accdf0892020205bc7eb016d42ce3d68a7d14620e9c6e88cb4a1631b2482450af85e60cb2762cec5149d42a655c87c91519428e65b89649ac31f1452e40b7816e41fc210841d2152428c043862d1ac21b3436790ad8b3e42ae1c187d89ac3116c55a859f16ae1b245558ab914ba292455887c51ac1428e83f80b708420acc1608087214542a62a0808719be174a853c4470905429655587391545428e84f8796816f150425b9027032e42742fa861d100618642be909f1c2a065c82f82b3082e1e5c05b844708c6113435686cd16ea169477540b780fe02dc55a87c30aca02e432487d30d9226e453f8aab14ba292455887c50e022faa850c3870655427e27582dca13b150484dce850ba5426659a8bb90ff61ec43ee8a9d1eb22a1a791c6c91e45425e1dc87c2a11f423c70a509583fe2b6a848d09100fd424e1b28a6ca12311343e1508f8c3a174c2a6854f0101423684687e10fba29e2846ca810fca2ab2841d083156d422e55087c7156d417e056905ea1071f24545507990262ac283bca7f0fca2aaa829c965123241ca81dc2f114fd0fbe032806707dd12de25b907f002241e483b84b720fe0044209902707621fc42a08cdf0ba617d4180840d05660b0400c83f308b640ec5829053210e420c844cab9101e2ac2843d08519ca40dc3578f810d962ae45558ab114ba1fec38087c501dd42168338a710f9e2a92829cb050032420c82986cea1071e5c2758464a07741dc81d9026a0ef12dc83f907700213bae5558aa3151a2ac45198a6f01c23baa840c581090541fe0cf819717d141f63e2867aa0f71f2c5365077a0ee41e63319068a0ef020c00c8015204e) (ReplayFast.packedGroup 6 0x2b1437c82691815263e60582c31dba0c0c4c74c5185a6085c2e284f1016e116c36586c508ca3dac02480170ab617a42b085e72312428c30d8c950f8645f48c2915b01fe3bec62850a3842e0b4c27885e71f4a1b2c7b586c50b9217142fa80b708b61abc8519181187e45ec76e50a3842e0b4c27885e71f4a15842ad86cb00923dac23286c50b8a17d42ee86af158a2b5c721872504d20a2c144862d033a064c09390a322b60cc41b18ab918b3410c8a3896512d222ac5dd8c63197a2fbc2cb8d8918b21902851d04315723584178914714e629dc8518a24a07b0aec15b86ac9d17187430f8fbd00252c2e1f08b0a85a7435c10b42c3860209941e34217842e005c2a68449089a0b4c16185d285a71fc42ec8e4d0f860ed415242c3a2fe085c224844d1d16153405b82c305a6187430f80130c32116c35791210b2a3ef443542d3858645fc10b8449089a3a2c169903ca2db1f644e8838301fd0b4e224854d002e0b4a797cd6114fe2ae47978a8ca1ff186c858c59f21fd40b628d876e85a717647269117224635dc152902d0fa6018c8589089157233f48548d6122d90b0e8bf9079042e11242a685d9028639348bf844d1d1640f4161861d0c32004c226844708b61abc23187c300d20ed41de918b05a61b2414d82430fb216544354e839d0645bc82c518d889a111c00c8c3f23190b0e10b84490a9a17640a18e4d22fe17d42268e8b207a111c00c80b7058630fc009851b0c2e46367919048a30f410c8b44e83a0e2259448c8769a30e35cc52b42c3889a111c22d86af08c601a48c586c905a61da416183dd1d05462e13086cf0f860ed487d829b056a0ac435651879ae63814521517f8fd602dc10b8449207a1134745917f0d8a17d435791870b3e46048c4c61d0c3e201c3ac8012a30f085c2a68449089a3a2c8bf9122a30b358453f909105e1460655c90771a2646028bfc7eb22fd460e4088ab8a3032aac5518a8d212e1ce48858c8ca2ff085c81e854d0d8a1b2c226845b0f8645f661f917b85ea3e028bcc64d155545668ac87f6a2e7204455b4fb58fe2118c7da514987ba0efa82cc7fb1e06311c6945053880229b2161c26105860a6a7bfc50d0a361e5a781cbc114d13a2e2a68e4d1e0644bc00942178a8243443f582169d07358481b8ce515720d4c82990910fed354681b9058842f3a0c60582170a823a2c67885d9028635442324e8b9d06150460580b70fe23dfc85a914906023a2a7bfcf7f06020efc8b8c1d30f853dfe67891709d0715047bf8e830ba53dfe3f580b718163dfc8b951778df60ef43e151758e96201a8b9ce8522e33dbc4a54f7f941217441db46f38f7e17443794d238602348a1d9c303076601fc7bf43b786020eda8b5cb79170145a61a987f6a293174c2ea84e5028601a2896c40114d142f61f087f0a0ff0c0c3e150558a2e146c35645cf8cbe173a81dc2e114d636ac51c486b986621ac87242c3847a0b0a81cd07f14913df600d88fb126e1c948094ecd85c23a8a734cab10e522ae2694cf9514d5347e2008a6698b306c451543b784de0f1a10bcc0b016e0bd410b84f10ac23e941ee8d29096d085e2a08c0b05ea15fc62c82170abe1f4c742832d0f863dbc0e4894a842f302c2a0857f05ea15940658ecd0a8215940658f191816316417a80b71d0a11948688f53076e085c68f898e842f185c242821713e2163a68fcc5908b6302c2bf85411e3202dc2b290d10bea3a141db8a091a3e1b2c81b80cb0d5e410c8b48b63157220447348f7d14922a8c82a8a6e9efb28b42ce8a0b13ae2a744ce8a2d14863df485e4d1f96761b3a1dbc5f50a8239342b280cb1e3215fc17a8d1f0c3a1f0c10b894b0afe28241db8eea9d9b2c144a54e69950a28f45438ecd14c5352629584731cd1085e5b1837f2292085a3b8c6f5225e1dc262cd0391817302c7178d49225a1b143648e8508ca13c48b591670b3e1f4c6b0908920763584742806509e231640339089016e0d6434b869b13f21bdc55c90a922d940ee68a903aa2df1f2c537516d85e245448a98a3b149e1ca4809516b9d0a119403284f118b21b242a091670abe1f4c58289b8a2d34524080512d9a921504717912d08ca3a14032806709e2459c2cf85d30bb239346bb862d002a02e4043874d22d135ae0438d6a9bcb20446f2512d9a9238bc742846500ca019c278854122ce167c2e985d91c9a35b46bb862d002a44b405c516984e21be28b3c541222e15928b2cda112c50d0e6338342a2c7021482f5161823a1f628afc5f51dd538be05b8e2f1d0a119403284f10a8231643e18693100d38be05b8e2e8de31bc43e14e2f8a823a1423290d100ca3d4c30f861d1aee0ee471780b8a2bb29044d58a54a2b70bcc1bf90af0f8607244dc50d987ea299a62cc7c10bb2393462c4d49a1ae40f267dc1ff19f5347e6a48d1f0a321212619caa3151a30cc5585017a02e1f0a6f2cde518ca43628acc7fb210e1ce48a651578b1a455628b8484a2a729ec6fb8a58a2a329e46fb8a56a29f02c401d4dcf9b9e2a028a6c3fb14ed45260ce9148a2972f3c7035149832a175a8a3cbdd14fd4516314894a9e0713147814e43898a390a8a1c2f306f60ca28a0c0470726091289fca85189628aa140c78705021dfa7b1cf6314810e461c8812497df29cc53183f517dd44f6403913b8ec6385289cc3f514d5))) (q (ReplayFast.packedGroup 6 0x34046698885114e2bec519889b11aa035c3d18967008620042518b3307e610242308b6307a22972572cab90b3e2c747e887d901ae119c1b18ae5125622c46968a6f16ae460c60451c5802e03fa8e1c58b13ea3e227b4cf69228d1e2e8de86cb1012462c6b588050eb21e2c05b8541228e17942f48887083247068198aa3151a33948cdca7f1492466c53751bf90e22bec59751bd93462ad211fc23f10093e262e98f890bb508fe11f8e251011172e3f485cb0e2a446a8ddc92d127546e645c83a6a36f29ec61c8a3aa36b2a745348cfb148546ce5438347145946c60d88a2ca35f2a2463d8a850e4e2a228d6cd0f0fe1423e042908e8983105c405414b810a005c260814b0bb546ae0b58068a3530fd41a34f2f89b63cba8a1c1eb2285469e1e58a58a34b0214041876ca3470a64197423f8a3208fa6bcc6531af1468640482c12309467e0c8819b025946465508771232146768548ab4a33711cc8ccccfb15fa3bda8cbc41518a201f28cac4e70bb5451e5f48f1b032e417a84ec4c5228d3da67b4909ca32714e43018af8a32333ec5364fdf85f63f7a830d061140d3f7e2088fdf1f31098e2e48262a31f3c6c4dc832d03d23e928c6c7250eb226c41e18ff4910f0ee40098886a317151c30c917f1ad620243ac87390779462620b8806a30b106470a47398c32066c0cb87390bb54606209871d00fd31660318c58a2ff186440247458a9a1d128bec5e70a821fbc3f583df159e13cc27491171e3545ee5a98adc8bdb1c2c2f691778a061fba2f5c5eb1f6e1fb28b7c149010137263f08dc8a2db131c03f5149925e31ea8a3c96f1fad44867c88fa4a21309bc0ea51018cc607523cbc16f02e20caa271c79709c61be287fc4670cfd43ee18083c4a1cb19ec59b8816a1930ae41e04c458ba631142eb426184c20efa854c5e7118239cc3f5839d19ba05ac8138f1aa0ff317483f49a38bce15044d150a38a82158a692c7dd1a4908ee17e823aa133313c5275061812602344ff84730949414e1ed81eb05ea0ca2827cacf0fdd1c7633183010e3931461818c50a05b103c2068e389faf3e947eb4f81811e024421c4e3b801e38ea27dc4fb0d0d3d5656787f092e7035c08a47458cc225ca0fec1fd0e8a23aa797c4df0ce931d601b80350d1913de25f84f685871abc22d8c75058519ce14486729df3032c78d4bf5954e37843bf40a585d242dc5fa8183014a2be2566ca7b159a29aa767c93312cd00ee078803a957f195434348338a822afa205c83308153a0e6f28fa51d0131662a080d318b1390e3fd87f71a521cbc68f4e2fa0a62ada6f2cfa517d135ae30e8b029ab711cc5464cc5881e10340084c95966a42648278add22011b9e18186e698b33e942b44c518292098c5794ac585f63b3a39cc9f50b250ef600989cd1ea90ed6165893485a7158c2b480d10b4d098e76e8fa4842f1ce445340b784c602dc40482c305a61b24024821709e217a42a08e8504c6176c1da8e970ac2156c2328017029606340938083010a3dac00c8eab1fa2179c36285dd21120ef4562872518a23cbc68a4c51a112414466243bd8d8a4224364876f21523c8c8ad9060876b0b0c169821709e215047b587c31d0a098c2ed84650032179c7d285611d561b2436280b708b61abc8bb8c3f2316173487d83b5077a41c47918c0b1ac20a6c3928765058a4224555864d2211302e2a68013028e176a56bc3fb1b9d0e4602483908ee32a843e78a6c8587098c16180b710110ece0f5832c85870b4c131821709e23aac7e883b30bce17a42a082c31816005c224844d0bb6052c042877120910b0e1698263042e13c47558fd1076643cc2f38fa50ac202dc22d86af0b9a35841618ce5206e2ae477c896320a2461a161cfa5058609a456b43b385a6098c10b84f11d563f4482186cb1ed63a142f38fa50ac217a42a080b708b61abc2ed83b318a23a5c8c18ab91bca2d8c8304c51987e3e042e6c4b705ea0a248a443b385a63a142a082630bb6085c2788eab1fa21b2c0248f6b08ca179c7d285610bd2156c2ee86af158a2b5c89791050e4a1d34145828900263a5c0c6812707662d5c198836323062a3455c860118b10f0e3258b2e8767460c8c242c38bce3e9416187bf0cc6432476e42c3a20a09a42e684c505863b741d983c2910b1f344424263842e179c13184f1016e314483c918908c9314610b85e72306098a4c7c28b0df517168428a45153e29ac0ff904684c7085c2f3855b05a6098c30d861918a2171c2e285f509e2116c3578eab08ca3dac87f858f002e1f0c897898f0d9240dc3ec834901fe0e2c6b08e831571263e8b686ce84c7085c2f38262910b3234239888484c7263c05b821709e2098c745846484c731444c782171f4a15842f4855b05a6187c30e80b70b92171c22d86af192a38bc00986cf04c62cec6728d611df2248c8724c959dba1efc8828edd06060bec6ad85f50d9e3bec775838d0251263e10b85e71ad6085c2788eab18a20b4c2e285611f4a263c00c844d192a1b24721902d1e464634797d15b1e5d390e10b8fa5131e0b4c64a86c9009211342b0855b18a217d42ee8ac515ae390c39282690c5a06740c981271e5e2d5c68a8cc5998a2acc5478a4b146a165c60f4cc5a28e25a465e8a8d198a2ac264ac2171f4a31446b68c952091263e10b85c9016e263a64ac2170b8e) (q (ReplayFast.packedGroup 6 0x14ac909521585f60d62909cae70f0d2afe3e68477157d35be2398d6e991b323455552118c3e483e20a8808a41b1e04377843a81c7038c40e41ad835a1902904c965127e242c9048644a41706a432252098ffe10a43c34ed585f630da644ced5190d1c86393852b0e421adc6445207927e309a2f5c5eb0fd5441e883830302923ce28cbc147076e020c30f91971817131c60551078ec609b48838661098e1bf2724c2fb06b639241b0520586b60d841c18220a4071fec3fb83f30e4a1c727bcc6611ef136de3f082e91b6d303e0d8836d228a303c0055201998628828ffcc4b18be45128fec8af23f721e47ac51f9882e403a82cd059151947de3588d19124231c2805c381201547d635b8b2e993b1ed43d78ab9121e2ac23cccc5f18791e4e3cc8c9d0f2547ce05c82a4969326ac5a48cfaa3e30dcc51144d386ca205c18881dd09a547be5bf89aaa3db20445474df5858a37d28f5c6cb239947a665e8d2aa3bb005c00c8304a37f0fe485b519b8e12079458f4045902601126c9c7e51b25448e2a09122a0d71fcc8354d4f8e02353a0a8c01502a1184e3e486129ebf1f7c7af4c1f8b3a307a5dec7cd177944462f39110a00f105c8034d47833e351a60dc7dd183539964078e6487871acc1e141fd8f8e07f284ac6b92129427e330909ea03f0e1c80f4ec38eea3b0a7edc0571fb53b9e17f8ee6a0d31d6c8bf865b0d1e2e2c40286230afa1ab44bb82b90dfa41a42748ee8a0631f3419e80e701ca40c240fc73f103d011600f8044814b1f3c05247438f9a1d0a6ecc7e31bb1364e1748d9296871f2c5a15123a246158a859c7a72165461e3e691bea0b31f348cd4d138fe6416264acd13192941ae821906a921f1f244874d4f8fba353a872c7c521c922162cb88849f571fcc8c341519f56054279fc2f71609184e3098f3e9ebf1f247af4c1f9026307a5dec47917792e763e38b9ca3331f3c8cc5111a2224202803c767200d073632f81cc9a8f020c6a34c1b8f8e306a7cdc0671f352fae3e28bea9db70bd476d4d17860e345a100c657040146063e491dc991b1f3464643c38f9a0f0a638c7cf18e107f635a81fc8b9b019c2e650958f9e4252866c19f2199427e3de909e965f1f345974ff19fe204a280fc53f203d149e35e85269def1f3c77b4f7380323dca7a5c7cb1e9521162cc88449a6f0e6469b4d258f8e3492883c76323013b0e3408ec29cdb39b47b64cfb8f9e33ea851c19f220d3f6e14c8fda97f7197c5fd4fa38b2e3e8a7a9c5411ea534b63e58d2c933f08744cf49938cc6264a56bc39915ad42062f390a29b0b145c8404d138fe6344a2c3c5871b09015e14c8056a3cf20dc41a8ac704022b628f2c08f012210ea8f1c23b041a105c7f651e18c0606a432042018e66080434451df8e622b1a8eec6011a49221e20c8886a3b70b4421b513fa27e299a8ecc4e90e3d2b365598a9f06a62b326a5c2910f37352c3cd51d79022297a8eac81314b1474e72d8b73187947461b2836d1441473e37f877e808b333c1668044a39b0e343eb51cb969e371402851c9a11e202a8e3c3f51445470e5b99144a3530dfc3eb514585d20db48d4512b85d23b9467d5103949634b451c423f994e08fa7b4cb7f22b92c8e59188169cef294451e9013150d30ce3808a569597346451b4739852e1fb2296c8111b3113de6e28b4e890f13dc7aa43d192322c7a11fc23f15450b0e5278acb14bd08fe8de878b047e35841e886af14fe2ac45468a5d0f9a165c29582c314de41e41e584870786248c4948c6316f6237449f8817186619c43bf44879842440a161c3d1156214ac546859714fe08fc52e82e30f9a11cc3258a1713521b3c11385411ac21abc83c83cb090e0f0c39c89231252318c5bc8b7b11ba32f449f82c31866149c3bf82810ce2011418a8e770c8d121e1e88ab122061c94393880b1556105c20c8f691c2a179473684c50a5a121c28e40a587ea0292881c3d120df2ac455c8a8d209311cc77e89549f132ac43978ab89ddb02148954c0989ea1c8a1d9d147101108fe1e88c09220641248de8389076608fc7764c5980fa020403f8886876715048a2423fa37a15043148389047e31641d98f89129541268de910307a241bc3c59048a0df46f41c4854107a241bc8a2ce8521a202dc2e984630e4615847c8506fa37a1e2c1c4854118b23e248a283b39df20be406583b31f493e263a2814b09113bb64048805211e3892761c3530e4e2ab2604c2f3237a0dfc2a083d11dda08fc3e18c090e36317405b8c591f1219940e781c916523b0c857841901a204027c4c2f30f86052c22b900d1f122d8a604c809100a39143b08c089ddb3bb45c190489ddb0bcc1bf85410c5210246b290d112963be40658fa503d642ba566caa7148a29ac8378acc8e733bb4343423f8a8e0f44404823f100a1ce471a82c10779440e1e886cea0ef44cc4dc4c09883237fc4e68b289003075c05e90ae87a32a8c1e88bc515720f448de8bc50d9629fc2a0878b151a460c239864b14921f1c6048409100229ba796c0d107161694796478b8b3e1e2a5dfcda112452b9643c8876910b1f1c2398bbe90032f2c6328ef68f17151c8e1858c88130dfc31482f322b61f0c4c5866122650f46551878b237a339483b86cb0d5e29fc55c8aab1352278c50b9091149242945729051151a440c2398597165e) (ReplayFast.packedGroup 6 0x3c6c18013036216747fa801b0d6e14ac65b890b0c890ef63b985411caa441c2f59211068a461438883f30f1620147eb87250ec2257456289b1001e360c00983bd1c82253c00d80e10d6e166c61e88ad115e2bec43c8ae08f1717d430c861d21462b144d8800f1b063fd483c801b0b3206c4239852b15e21bc6656864487770d148c28711194e1e2c1dd86f11012171e1f990790b8d1bc665387730c3a187c89e8345230a0fcc653871120f20eec3c585c794fe29bc5198a5d23a62a321ddc78b194e0d143b98389168e1f6411f861d0c3e12242e3913c868b1dcc6b183331c8a0d1490884111b1e2b121a2c5410ee6358c7228ca7068a20246c783ba868b391420c8ed5100a08fc3b087d7001e0d143788ea89dab10648604d638ee6358c90885eb220e48ac3b98d630bd63b5477c88049dab187476a4ef98ec23b526b1cd630e224af26b1cca70f161dcc6b18ef88f1718643c54ef99012201c6c7861f2275358e84784890e221dcc2a086cf0faa171c4028e6d0ec6434420d8ebd228e43d40cb855d213d171e2a086290c3e200c20d82b90b8e358c775ce8521621be26b1c7451df201fa2e3cfa50b8e126c2ae86f90f7e0a5c8d147118ee642a46b5874b178a187c38886cb0f260b5470a47118ee62f1430f8d6b21521c4467b8e148e231dcc3a58807178a187c6b590a921761dcc3a58807231635ac854854120b20ae415984e30e223e9485885630ad2165405e85a51dd6192c6b150b19d0a3d3c37e47738ee60214043861d1ad6202440289a3162642c4838917ea30b16944e8517fa0f2465c546495d8712414a490c9211e8d1dce4ae87730eda2014403861f22fe46142d28d0b1da946160078c5d1da945fe6538e148ee7462c854895d0ee646148bf4773a152257490d8772a2bf016c3dc8d7a8ee742a44ae854120b2457c5c3877322ff0eec40447738836200c0cb85db0996005c00c84570ee5457e85491c0a0b32014403861f083525764ae90a919ee1d648fc900f22fe0acc3c986cb23813bae5158a8514ee303c5334d63a0b22a8a644d15d14ed2e667a780b692bb2e64402880722fe104c20b8ca7191216944e88bb112b932262098417194e457a5cccc891731342e0049080991316949354b9981061c941608dff05762e6462e9079101218646b18d0b16c60d7c1c190711911342e95c8c5d8a82179c8be87ef0012342c2b44b99901218642fa8b99194e31747308eeaa57b329c4ae52bb8c3a2e2295cc8090bea186477552b78e3602da6b7c5990d7235ba02dc4730f9a07fc1b780e100b63bda956c6c52559375e00886648ebf1d7c6eb52b5890649da959c2150706380c68d52b194f61b0c51d52afa4f2113c93b52818d922cfa3b7c75f0df900f601f803d00fe4a04355865b0edd052e2ed85d302da052a956c7511f514aae950800ea5532ac4953ca49254b307c51952a380320044241876704314a863b38cf48f2f1e5c0d9529f88263b7a94ec65d12954a6e4558bfea5332c347b75297810601f4181921ca52b1004537529380ee2972948c5170a361a9290ed21d078d0ac615a82b10d4d4a3e5478a5f14e230f451a528d9cee2a22938cab924e229ba65cc14919722bca945c64d0e52325a944c5150a222fea8cac265078932e68ca8cb8a50f49dc2be8b130d4d325e3ee8c96a50b1ca43ee87010c9a325e36f8ecf192d4a0e32e865f12954a0601e803f0d513b365588a6f14923b3452e5271880249c293fc40118d149f638a87f0a4f70e0c6aa52778d5237fc3524b158d92120c58a9276a4f3145428886a48a331a9c28c86a8a4ef120c01e86a8a3e347448f84ed5882a104c70a4d6788e6359a72ece5d139a3b5272ec3831cb949d61ef87eea4e71ae461c5271a1122ae45588a491a9e2aaa644caa3156229746448a489b6b0b846da4b9986062e62937c1ff0e5e31a2143c2d9050e0a441df526d852e07c2935c9d118d93b5617d83831daa15f41ad52699136205a933ca8d154628cc5248d7b14dd4996931814718a20edc03e526381060214605526198c631c292fc99d13ae282c4124d51a1223542916c0f9070a48b46f5525d957235d44b288ab24b729fc5248cfb14dd49663df8360a19343241e246e99546297452486e914dd495e079858e9e072a8c5198a6f155606c41b6840122f539561808e549a3f3c0c68f87faa463151c2c5858d13ea48c292ac1b114653c0e6928f02924f28ec4938a60a4a7100419e5251996a2882927c4051b29492e9258b28a49b3d1c51d524b8afa2d8a924c9171fd9491e65e88a29cff39fc54f86c31481132e2ed84cb0ba949165558a5d1562404c5245243a3623784322523fa47e2a72920caa7145a307c5214e5d85f6103472e523f953e290491ec7011a3148ee1b2836b146d48e66198a5897ff0d945ff523794d21c04535523592424252919cc79115948c64f885daa45f0a540f94bd1856a09322f6c0f917a117ae2f685eaa45b15f41ae4c6998d21fe2915cd8f1c29489655c90a5244948a6208823aa44f1c9c55542ed85da2072912caa3157229244938a6ea44719cc0f682950dcd465e5518ab10e422aaa7a2c6b71e8933568838d8f232e26c2562c917002627346c68ac519a948861ea8d9488172f3c205831ca43f192443a521d9dba09ca90dd2111c2948661c787d6a42f0ff41648438a427)))) (q (q (ReplayFast.packedGroup 6 0x1c941de90e10d3d1dce30f861d1066375a1edc00907b62ad43b7cadf0fdd0f6e00483db0ba3104c67543db956a045c30c861d091200242a087c31e3a420483f85a7068a033c41984590ba212ec5858068822f002455a81170c32268a08bc1170eb6201408b875b0cb6187430f83db0ede131c2418a010afa1a3a3b7c65b0ede0ae4347471b8d7a2aba34fcaaf1552291c8098a5a8b9300248de45c78ece201224dcab118f62aaa08bc009156a045c4d143eb8012467208bc009233a002486b81168773253c3554117822e002467541178c3a045c32e84830772187c3b386ab0afa201a182c6ef11e1045e1dc80090c3e18741828541022e49dc9578447222e3c7455a43b98012435c0048ceb0c3a187c951830500120ee432e8b99224601fc34f8f1a87730ee4182800922220fac89486d287d715046c28447089e445c78e43db8c3a187c4bb43b980122ad2182c00921ae0024182929f0a8217540a388050eca38e21a2c301005d0c1600492a119d508fe5378a8d149229fc51982cf228a2dcc746417393562cdc6d54009801218640a5cb1d1d2a3f42004c23f0a82052c004865b0eb605cc1a2861d0c3e0c144bb90a7207a42c437b43458eb6196c812895d1cda120c50086a5039a0af47914305801205cc11f854115d21d6c32d861d0c3e126c95189770ad2445c057916c82e708fc2a08ae90eb6196c72a9107060605cc4bc88331815045e30e861f256900260a5823f07b60fac1ed8345022e052c11f854100120ee43b990d1002e006432e87c31ee60e2418243b9868a00241ed8e85029608fc30e861f214e49dc2e38f6b204e459c03283b90ece17221edc23f07b62c9c1a2800907b61f52004c0b700121c6a2e3c5e50bce3dac38d80b724ed0f6e11f8345022e1f4c95d9211001225343b38e14868b052c11f83db068a0fae36287510b921f521a2c3db022e052c11f85410b8e42042b185670e363e9440a8345071a031c1f58b1b160a07440e3829b053e021c04192a296370c1494e87c2902b15042e385630bca159c4f083db022e052c11f881512ba2c6c06a8e47002e132a58dc5410636032c3e18b050cba316240ac5c7210208fc2fa89052551171e1ed8117029608fc2d287d3194e41c483c8ab10b8e172695d8805100e187c20d82bd102a4a1a1edc23f07b635ac3628751242225321edc3db0b9124460d784348b9308fc94f92bb2422268c70a43db8a8208fc2e7811702962c6c840856720f20f6c1a2838d018e1724851894a8b933a2c4038f7d12210f6e2a085630b923e942b3823f0b9e0f6c482c6c90fa90f6e1c7831b01960f6c86489049637187c30e8541047e173c2d287d3129a1d9c4018b1b001e49dc3df890504c648741c48e80929b33d47d4488785ea12dc1ed82890789045e08b823f1826221c3eb8ca7256d221e2a08117047e304c3ec855b0b4a173c85a8bd10a8208fc2e78e850ab63dbc4a64117847e2f4408b45c78e4a29bc5468a7f146614ac35e914524661dfa1d9c6bd184d045e11f8c130b8e045c1d98117047e304c0a588870bce314265cd1bb18f531465588a6f151a292453f8a33137b0fd48e18cc292bb1d948e4494f8cba120a2e3c23f110e2f442fa81170b8e45f495445c7847e187430f92a3029615044a7800f194e171c7de494f920a0c1403f865d0f85045e11f81170c3a187c4a78cf72559253e4438117047e2f4430f861d047e4aac2a0823f0b9e253695089058c3e18742fa88331b063a4c71d48158d5619746c24117847e257c0a5888712ba31442ca8541047e173c5eb8cb9183a26f417a865d13da3e3c4a6918f0036253c48282cf06d602f4409852b008603843808789102a045a443c14b047e15042d288871e56278430f80491df63c9a65cc23f253e150495d92111346202440290751972004c71d8e4120f21c9449b90130035314611f8bd18d921f5a4aec887047e15047488f2b2102257460e89bd250525762a0908101aa31441f98ab114922aac5198a5d198640d46d54887829608fc2a085a5068a3a44795908120f20124443919f10161c94922488782de3c9a0a5c23f0a82363c0a5865b0eb62ba47308c3f12f2131c7228d8682972f4411f8541110e3a144ae814b0c3a187c8538cd500ca3d4c74183b899ab11947b588330ece392a0a5ce8521a2052c806880892bb3a142a0823f1b1e0ccc61f865d1ed643442f2861d0c3e3dbc03f8ac4910f0dfc1c183850a8208fc6c78cd525763a0c44385f50c3e20cc0078d831c764ab47494887847e3a0c95d854112ba20240338063110d3356199823f257648447418ac497a3150411f8d0117a2363c66a87d70c3e18742fa86c90d8a3a0c4198d831c76003c749cc1f00353a0e20b8fbc9b1f0bf45824d63842a3fb266ac23f2576329c8d0880497a3104461f82fb0cbe0d6c7f2899b24392efe1b88a1e92bb150474148338c3a187c009478b8f9e3a4a3b9c44721a105ce2a081728e2302f42ee856482e718743b084c5213a176c330916e82df06cc0b781730ac917ae32582e11dee078c5df450f802e00641828d64877b49246ff8bd08777031c2b343458b4a150478c80d1071644842d2838b106602dc3ed423f8ee60d141de8ca7077639141c187d70a1e08fa1dec345230a1c443b98541242217ac8838e55077a20244038d8f19aa41e42fa86190e4a) (q (ReplayFast.packedGroup 6 0x234c06e83d507ae21b418e88390276177c25585c08dcf14fc3408d6114de2974170836508021f2c70a86e7079210d4463889f11560c445ff80bd01ae38c42b34e15883e186c93246e78a7e321487f8e1504da1b9c06a80ff1c6143fe28b9230a19329bc84e8ab90f964a4c4568afb1a3a3b5c5584c858b16163c30d861713e2273405990c88dd32a8c84e859f146629bc55c87cb149207fc6428a5d071e1ba43ed88ad0d5e2d84021902a990b2a8c5378a4903fe42742cf853f146606c41b69183190a2a8c2cf853f2306489487f82f51caa3594883894b019644462b3902789e21e3a642cab908021f2c3d9903720da409c19d82f511563594463894b086a0f2464250ff94921ad453781ff15721f2c92e925b0bea22b47e88afb21fd441e2cf853f07ba3954642894aa1eb42743628b549fdb2ae48c18a6f14ba0b848368feca13b2a3451985992306427285dc79321761e42878c589033a49da3cbc38b05e6326c6f581910f2d0afe15f86a88e7712bc39d86de8893015c0bc866109e211244c78068a1a7280c0048a1aa1a318042fb8a71001229926eecddd12d143065338a71210a203439785fb0fbe1fda7a2c6cf16a935be7648d6e8d0b0b3c35b852b008606c4323890b121a2e5c46c8c7918a612943428f44a17b1ed448750bb85ba019c16c4c8585ea00540658545190a159c2b2806109e242c603185f2990b488c642494d879e2532853cab90bf62a6204ac7c901292006400811a9e77338479d509d9466427453750a38436238a84fc19b16ed427655c9051108a10fc5e04f3b946629245378a99151a06c476a804301c23ac2698c867023111ee59a8bd2887f25944558bbb1a61001e02181b110c222ac46c81191f5e1294703847b01b210fc0034d319a6233426e7c3c5077e065c79d4ad79b9e2b5c88e507593ca2a0a82cc40114c940f61bf8c12a06b154c2af90d2a04f41b472a90369c1f0b841e58e0e9f133d2455c8f890fed06360b8818d036540365e0840125362592805c5fb14c93fb655c8a3314de297453f8b4f1fcb230c59a88c711561f2c6ba84dd24a53c3629f858f0b1606747864fd79e363e1a707ce0f17ed0d167db834507813ea653d895514ed3c762cf80ab1e3a38c2694cd2914b22ffc5354fa18bba3aca7c7c7dd0fbe2a4a7bec30123293dbe3e283109e4f371472d4e4f9cde179c7274e318b3e14fc7184f238b3e14fc5aa87d9230a1b241c4838301563c74718ce3116393c762cf853f1e1a3c6e042819d173e3f42786cf8701fe159400b8ef98bde119276bc6cb16a902ae29f856701aa02ac00b8b1d22aa163a76ac0e10fa216647a843bb8b4a15141dd4aed8e0e2bb21f5c7cf18c62eec455859b07d53b2646a8bb91f453ab68ff8a709d53070c471434586060d1274ac46d08e22b220d6c5e103593a4e4b680e5103a0c741fe81fb058e3d6c0af88389d232b641eb88349d17196c741c6c925653a0606b8fdc9cdb0674313462d8f7e1f0422c46278c4e00243164e618c42162a56dcaaf15422b6c5544e0d952a3d445444dd7858e0fdc7464d87959e35de4b887ee9ad732b42ba4cf581a60e2c2d28fa1025d2c3e1b581ff161e31c21f5c6b707d517fe104887b10fe206403a85370bfe11d42b84ceb801229d20c0c00921e233aa0bfc18102fe0cf2675caa900122adc55790c70bea1af46024cd58e02309a669c041094d03be326870101de311a62cc36d146113063b184c0926f004c0078011126d20ce4198a8898a3227c40b423f94fe3b2411f444f889e120a605c8790aed2ebe45b90b697331a8c6b44921924231c2265c14709952cde7a38a409637436482b49798e6625e2585c1ff046d00ae41c8835103a00ac0728eba9603197c4dc4ae182be3b5a4d1c28904e525e610288ea8fcb1c043f2872d04b230e48dd8b168057210456c80e5005525de20888088a33197c107851892db180c786495d8eb220124a7cf8115ce20dc1e68432929b0f3441b486b8fca193462d48478066211a3afc65b0d921d7a419c7d114d50ef6295846f18460ef432242a58fde0a943f547458e8a176a40ac9f31d3a27ba3cac57d1d561ab23b9cb9115451d16288844f09951a7e2098260801706c41b6800a89ab136c26a863c8b9319243e140098012172230ec96d151918661e18a728ba311e45d744898a8217547238f1a822f179c38a90bc81731ee41d340098172002408b8ab50bce39cc870411780124674004861920ba045c30e8489207e17d405c89a513be284c6758aa115162abc14e91070ec611cc35b852b0c3e128422d85d11569187e29586b708e623545e78b211772334c4868bf11cd615e439886450f6a14e40bf81b10d1a2c0442345d18bce150478e90810e8a445c2d384bf018e033c03f870b1c190f6e1ed8a9c87d711cc0708d071d722b843da87b90a721cc4346834707fe2be205cc009156a02e44d143db87862a1a1dec1a915cd02e61f580b885af0b5c12782970f2909ae20b900a8173002486b826b0c3e045c00483bd204e02e455a42a59a1e3ab205cc0b9054a46b46bb43bd80122ad413585411e3a445c3f587ef05324762135c00921ae002408b8abd0c3241741de845b10d6002408b85d107b61efc3b983bd089a19941358adf077d0ef608b80090ba2186430f861d0a823c6c2b185a70246048416986cd100e) (ReplayFast.packedGroup 6 0x34b2811c47f204532963618ca49963204c65851479c4a201489ec19f0c4d44ee4078bdc9ee320447b88c4ea24703846afcd5f1da9448617b82f900f944762d78e3a9e8f1b0c7a351178d9e1f5a886c809100e4694883c51b0c4d43fe50288089ff738ec0d885ab0c893fa630080d701293c0662f8ed49a3717dc8ff4ca59e8e32945ee4c979e0238ea605c7a50f461e7c1d385c3112a22ea3a7c79d0f42325a181c30300f9142e28b819d00210b5e605887681e308543638d1b1fba066c7018ffb1fd2197c35580fb01e2142c02382d703e2092a3a6c0190cbe238a062c1190236027c06241918e9a1d3c008418f8322063c1b044fb8d621cc427d877e91f3021447c445f9032117c41b50fb95fa31c287ac2e91dca366a878c7bd0dee145437d44e98dee1bf427484c89b6b36d45e0454b8a96152403e50db8ae215dc2fb89e487bb1ef41ee83230aca13c42b34f41881a3d02864c0cf02f2159285ec2cf0d7e08ca83fcfb70bde386a818c48125223f427fac77521e63d1a7f6c08521b537566ea8fa292f31f3c4bc4423878a0efc0cb84229fab1cbc28f4fc189ce3ba27dec8791ea13eee45488ef221a40c27c9cb8b1f12105420980109f132e2c4048fbd0c4600427b6c77f128218f2792c0dd07ae2b9a781ce3b1e4a0cf271dc8131c753a6e52c8a2123aa38ea720d0f3156638ee29586468193032403e4af39eda2bcc03e4e399f122a8a6fccaa514e2292c67d8a809bef0bcc1bf898b0106066c1108b769ba709bc87d46558caa37e26c6c58f21e2162a6c1ca350e5228b26bdc011043e4152674c29703d92b1632d875b158a28022a7c9410f0901fe80486ad00fe15f22a6c54f0a9a01f2040cda30fed01fe0cf8ce880fb01f4040807f00211d562b585690a7e169a09fc13f0bb11d4e3aa8753002132163058a98975f1f843f38a8f00122a0a4c3c65b130d2cee35f8a3e965f1afc5244b2394e60ba45314853943a2cb450c416383ba1f14002800d061e058c4294b1586f6414c4b8857e958b27e437e4a058c461884008402d8f9a00b24f6c033006a19b44e149cd8fee0abc3fd49b18d9237da4bfc535230d085e30582169297290c1c18a68928710640084937935628fa48bd08f100e146c404490f92e2155c7df48fb88ca159a47cc08708451dae515891b153d13d62b1856509e61daa0c3c3df0fde13d42f3818689eb0f7c3f687ef09ea0bd400a88f9135e01a476d80ad1f3523e6031817700c1061e1ef87ed0fde0bd40c3828d12e11ffe17a83df11f11ff63ff87a70ff923e67dd8f0891eb238c22886a88c8f06c42ce86468a6317ec627402f8e4e49ca00dc7e31d35004e38587f0802338e4007c0130022003c298801b102600ba41dc1ff0ff231a44b287b724c118362398f92834b1f9c09b81a507f2183406f8baf107502a617185350272036c05f8eb50152228a08bc2e31f8102263e48a190c16374a01fc5350fbe182c487403d83c6368201cc5410bce045c7ea402f96463fd4008800f002614c400d8b3b005e26c435b8039128618043978efd165e1ebc85e40398022003c0098531003600bc4d886b70a562c8c3138ff51676002450285f71f4623cc5dd8c79121618f42ee894b100a1fac39291ce805f004400780130a62006c2958b231fea00fc01c89170d7a00bc47d86c9162a00f435589ed00121c943808a050efe492449f8383071a2eec6c68ed51b0500be008800f002614c400d8b231fea02240178943001228142fb8c1e8113360c044802f128502260088013001e00fc11380891c8214c400d8917140223d449b8ac502e623e2017cb231fea180401748f585c22c8c7fa87d100260044007803f0a62006c48b80091402281449b853512fd022659180130022003c01c89cd24963cb2017c0110026003c5918ff50a62006c3e48089190a026c3fb89ed12961f7c0178f5711e93216008800f002614c400d86bd12ce31e47a34b238022003c0098c8490db457c3da8d7a8a63003c0088013190a3fd44368d831646250c2988d8d1676004c008800f01c2252c8548a0514322eec4b28bd290db169459389b10c96003c00880130b4a21b47fa8b27136211cc2988d8d1646250c20087cb230a2ec471d8e4103fe3bdc57e8d44964714c46c680130022003c00492ad140a32144d88ff5206614d4239894b11823f0c1e48e4106ca0b84359864b0f8a3c0c6c191851c763bdc0f18b229e07341c07088f311ee2bec458918d10520cf270ac92910f23e8a298c00f0022004c6428ff51a02360c3138e15178a00249568937140a26c478886530a6a17dc71d86bb0a6138566808d830362003c0088013190a3fd44e689171676250c4088601129600bc8548361140a0fcc21087df00a2386c8f48968990b167c4364b3b8b2a004c008800f10da165c7fa497f8fc63a8a436c53f12fd1ba603182691f151b9e5fe9217244210ea255c8d917762ccc7358ac881ab0e2460940a7a13a29bc05386e921ea1a04524856d14660db455c840113c626a45588cc316aa231c35792a70b3a14ac3028006814f2cec05389051545029e4e8864b0d0235845378a5d06ca460c55c8a33213a06c429f8fed073243241018205014e1b9c781907f07920354642844721fe1212053c2e106ca2ae420087cb142e278c4d48a991e92429c5e98b4311ce403408588d1014e))) (q (ReplayFast.packedGroup 6 0x26545298a29140629d454883711356010c0d888a111462d845e7886517a9235e41381188bd715bc6808d4b0f721ed429990a902061b1436586af0fb20d8c2f585350a6e14e451f899514a628a45018a910b36078c0218da110be220c46b81b117ab04648158f85104f037c66c45eb8f721ed42998a3d14e6289c52881e313563684450859d0362217c5778bdb104e41f22b7cd4b0a6642a408186cb00921b143578bd50b4a3a446438f2d0a6a14b451f8a5314ca2a442b783670bd53a462d28c810fb214b42fa8b1d182204742b285670bde3aaa5eac1030d8a1abc3658d4b21522f546438fc31e3938462c5858f1e1a06747c38566990f298c51e8a8514e633ec5c08fc314a12f563dc87b50a6a28fc5148a6500b62a425a4ca630a6a2992415ca8f0a6a2a6a296c1030d961b145a484ed210a20ac52a8a41154a352c2968a7690572d24276882b190e1f1408186cb0d8a42147088d4b17aa2982708c1030d963afc3628b4909da42147088d4b1bf1384617084ed08022bac08186cb10220bc46a58a3a990f040c3658a37149a33ec6a58a4e90572d2427690a9115625944158a5f14a62f4c526482b9056352c5d5482b91522dec5bc81030d962d2475f8e1114723d344158c869c2322ac4b284ed2152040c36586af170228fc5e98a4a97031f144568afb16c222a45bc864b03fe3bdc0f1902b091e2e025a4cd4b02061b143658e1114e629445318a3d16922a12708cd4b1756040c362903321521b2c7088a5514ee2a4464490d90f8a14d43f383cb113622d44678873074a192467282511ce61c3437d85dd1ffd38466a581030d8a40cc85486cb1c22293451c8a6114ca14d4710c7e7022d384608186cb2152352c70884730c963bdc51f8a3b146e14d43f385971acd38464918b7b1c2214d4709ca53126e29d2708d1fb125136b652f8a8114962a946dd81169a9b29cc5288a3d022e2a126a5d07f11812f565268a390a5a29c23c6cad714e6289c8f68a5114c63c9c5e0471795023ab451a441d9bde3a4a203c7a31b3a1f1451b89f3137e26145298a51149e475c510909922de010c360896512c625a416382cb11b22eec4688cbd166618545a08def10490686469883882e326ac5bf8b4e82071f542ca87d706c6040c6a5839d232e1fbc1e48fc51c36055438686ff2152167c2d281a10fe605c46ce90870c9a0b642038a51147a2fac5394407a10e1f241fd8405149e27ec4e3898d1476289420e8811118e242c4b2851f12c237bc7908e2085b30fec53a41a18206465c7e287d71a961f542d2838f0b3e0d8c38c870d0dfe42a40d08407143e28fc5258a3d0bee14d48fc82d91a9a42ec392875117aa3b1c5204407a1523f142038a5f14a629446d68a2123f214d436082d91a9a42ec39287510a333b1c52a4407a1521fbc1e48e1b0f8a078c2038e1319ad101e5408a7314ea14648fc867705b224546a68bb921763e8c3a88a7683431924672864d155a47e43a8895f252242ea0b8cfcf0fe636740d084070e2e05c45398e1117d505c67e787c902e11c5e3f98a5314a2475c50e441d913e1f140f18cd70a323302203ca3d102201420d0c36312ca258c4b58861116e20bc00084070342107428cc6c1147510763608b4f143d101e9288a4e83432e5c40a889f12323f3c66087c51d8a07740f281e30ed20b8c1d389371376118422e8dae82073c446a591970fde33747e28e1b0e2e040c29991a282e320443fd40bb817601f2081cd4b073a465c3f78e1b1e221e3456b841d0e1a42343ea85950fae0d8c8f58fc5175605c40b58cdd0e2e42a476b91a31d22367431287bd0a86151403e81030f8a068428c8ce5235a101c8de45198a324ad2203cd1510ea1eec43b90f512ca22c443c81f5251e46cc3a68407227d1e363ea85950fae0d8c8f591971f8a386c7888bab1a961fbc66e83c90e2e1c3437f800909da245c7e7895d231e1c943c68751008e339481991a30a6646b48de83f5233946f65278a7314ee29d42fb8d66a35b40cc5268a6714c611cc3e290d118b5468e2b486eb1ed6339a8cecfcf175646743e28a511b5a47fc510519d90ea1eec87a88b91262219c45288b1045e07d401a83a7074a00048d99075049206ec36f825503ae12c42568daf19ae27ca8cbcd4b232b1c644b8518f900e067c402495d8022189c4ae518d94a230ec51e4d4d9a9a2c0a8c5c19f100d3f3e7e78a790fce2a4a85cca6917a62a4a203c407217145fe542860b15213d365268a3903c61f141874d4b8fd61fb40bc85ef1a9601a2748ca5f1442294c5278a51149a182c8ff4ce38e021afc4078c3912762cd42fd87fc938b0bd41ef8eff078a02b40b487fe8a8f1f7435f8701187224f44978b1704a2251c417893b166a404c52d8a4f0a8e0fcc2008a4d05f60b3c1df83c9013625845288a21138a37aa2a3c6bf0e0230e48098a5b0fba24f44978c7b0952251465e893b166a1dd43fe8d4f0bea1f243e58a51149a17ec529854719c6174c2ee8e9a8caf195c47381bd0d1900360068f4d1d220c322abc5570fe10e6e16781b10f421e7c393802f241a24f44a3892f105e1b841cd8cc2857f0afc352516f87f614c46e28e8c905b20b471d4c9783620db464b516d8bee32c26d4cda912823d1a6eecddd189d33be71a8e4519de00428afca511b5a18040048a5ea2ab03841b78c4b18be) (q (ReplayFast.packedGroup 6 0xaec02d823315aa3e4c58885f517123a445498a830eda204c364927b1dde1f545328a290b2a06c429588a29d233f3c76b82bb04662c442fa8f9300b62b543d887e3150e204c7488a2d2362166477b822717a2252c6f088a29def3f3c15d87e31dae3a441198b110bea016c9204e919f9e3b5c15d82331712016c56a87e310263e4c543818714ae201c39287b30f3e3bbc5218e911b5224fc2ee81e3113e1fbc1e48f9e9ddf0e345e84b899f9e3b5c15d82331f26016c56a81870f661ebc3cf83f308222e243f18a5714d2204c1b28ead1bc21af48c28a43059e078c7e983c90fda1bfc7098cce9d5b2a1c5168f0123652e267e78ed7057608cc5888413082a004428b8803082217d47c9805b15aa061c5498a53150629943b6836517a21b241c687d50d5641d42ca81f519512c464048b890b8e105400848a38c8a32b4625476d947e061c529860d8d860b3c3808f8d1b550aee4518aaa84670aec76b8a9d00b63f3c0588a691f9e061c52b8ed706ca26745498a0b00b62b544098233148646147918a2d150e16641f585f71216490a119c2cf03fe1ae41b287b30f4e08ca15dcfcf030e1f8c5298ed700b602c4532836515aa2a443d98ead14ca2a4402d82ba8467078c58882330e4a22044038ad307e62baa15dd1851e4641d4541910d07e61adc30640b185f610444bb88070a3646943b68f99057627f41e383e30162053276bcf8f155a1f8c54d492190262482756c8130fc61c9c51f92351e8d3a464098f471485088e15e82229d071f3c397927e90771f3c3408a3714be38ac200883a9c3b0b84200880f1fa5384e76986768e7307cc91787389beb1f2c9384dbb94ae29646718a529b5b1f043de8e82977f35345df8a209a9b0dcc1bb8a36990f396c6dc8a1e96570e3c88b4ad5952a1f8c55348d7a3a247c452648a38fc62a62413cab11c7628ca3ddc7610ec600422f5d06309022fea296c5fb1a490be617982f920120afa203c4af1f65085e5448a27183e28f20fcc65b0d1e1d6c61a819f0c4e245c595851717f5040e1cc8ca7152228ac0d2805b14560dcc1e5859b153e1af44e98a0713321f14409852b0ed6242c4868913113e236463c882f19ae0f4c72d83f3100e1c943bf8e010ce2484c054c46f0941016e02d80a91706352c02d80a91c3a040c362859f0a7e1f642f580aa8343167451240a99a96016c0d090a902061b1436586af015227ec4c68a3b14ea29dc539864b1a021f34512859b00860ddc7e18a4f1d8a1f140fc8dad190e23044ae83c909f217dc0d88fa309da23bc47b8b7916f6219c7878f9d11ad07e6021859b08e626344e389fb0c16085c763874314f21c9444088d50e1a04446fa84a48153016c0d090a902061b143658d011f8602a451f8a9114a62a0c51489370f9a166c44d8117177236ec7e78bf10bea2f12054cfc300b634040d081030d8a1b2c35780a903f20ed652a87cd14a107e63d4879d076a1f344c889ff139628f4513918d06ee010c4d581e30dfe16740d888a111461fac5778b6110ca25c483e8f0f20562f6c08c827908c207e404f80c115a90ed65208a2b150a457402181e3034a228444d85f715de2d845e788cf20fa04445998b4108c20b1c1da40a98fce3f0c02d8d010666068408186c50d961abc6a684071332274c5208a2b22ba295402181e306ea228445287c507960b8c5b087bb015240ac08886511c4e0b1c7bd440782061b2c36281a10fce3f0c6a6805b1a021abc2038c8712ba13e458185f50a5a2fc447788f311ee21e45bd8bcf15f6219c8308e1308e6192c33f8e21146e261402183770362305c08d8119013e209a710c7c505c621da709ca1f13562882296c59b0a59321e239918f08321c943a5880919ca17d45eac597114d101e08186cb0d8a06843f38fc31a9a016c68090a9080e36b2296ca1f022e2882203c5971f0623bc32584071b92475c17844ed88e63bbc5f8405b82061b2c024805b1d223cb429685f50d8a40cc6a584ed034242a43578c871c260f0c39288051b5a182c5ea4e1382061b2c024805b1d223cb46a590a912462dec70981030d96012402d8e911e5a17dc29644ed82061b146a5805b0d9601247488f2d1c42295455287c509d93a4602d853f1d21388608186c500b642a436580491e5a45fc296405b9f86016a16bc59f1c21016e6a590a902061b1402d8a550f8a3c74296917f09da2a9202dc1a12152040c36286cb1e3a40cc02d8a3914ca29847108a4c80b7040c3628f1d2066192c5d581a121521b2c02d8a3f147a28dc50f8a3b08e6166c07087c50fce0b5a02dc1030d8a3c743258bab1d5a288402d8a509d5b040c3628f1d2066192c5d581a121521abc3e281e306ce3ab45148e2114493ab60ff804300b608d45398baf11161eea276c4ed034242a408186c50d961abc2968bab206617d44028bc50e4a33947e788731a9a226c8c38c889d270fd487a4bd5947e29945488a9b14a60b840ff836b1702300a2b7cdaf216d06862b781a10b3e14cc08186c51a022d5c0558d4b0fb217ae718834911821f0c67f8f6a83433f0c0d04539950a306c54341a18ade34046a587b52152040c36286cb0d5e17ac2ca853913222a0c4ff89cb147a2a145398a2714a20dc402181e3135606c445088a315de2d84432907d2056044408d846103f20b2c06081a08a7314d429b8539147e) (ReplayFast.packedGroup 6 0x2e9673f8ba497e315b45f848a38b32228a741c80f1d0538761b28e1c990f204c64344ed8f9a13b285ac81122dd13ee32584fa9bbb20446ee4c979026325a658c599196142a602d910c9b53204c6d440958c020252342c8130d092b4635b8ad09a3f419c68f4c698f9631a284cc64b23ed421e065911897031b045c04ce38e52338a83bc05b0d9d34a61a48d289c1f0d9470747e58d7e1f926dbc7cb1b6d3f5689090769a9f203c6a74f478f8e3f52562c75b15891cee329873a95d71f3c5754e4f8a82393a298c8110a61002e2cc800a92db1f444b645ed85fa17b27a0c145252d3a464098f469cbf1ac48cd4c0f8b32303a630c54d2169261e2a08e9085ff0bfc72f47498e92261a28fc7c90a3d25e635889788b970bec7a045458eb6318217fc5cb0a9905362a182fe81970bf40a6407d819601f20a0c14100f905160a2807c81f703ec03e40c7818e01f20a4c14900f902be057807c85ff151403e40ad815a01f20a6c2ff00f902d605a807c813b027403e4017802e05320a9c01702a5005600a814ca0fb00540a940ff802a03fa080c01502012e965208a2b174a2a7a4bdc37712f51a161bb8684945f28bc50f8db91449130604380830c4e130271cd091214e38e2831c5f70a5649543224d898d6e362282dcab115722a8c54c8a33151a166c01f504d8fee313c861503781e628ba818ca3f24de2a42806d29515714026502920f001d3ffe2cc916c97e32fc489f4fb3951a17dc54c49c19382359403e4f898c1610045314f65953e29dc5488a4114560b3c8b74f27957229fc5378a8d149245545194efda35242724eec9dd047601f264ec72f211241445468c9d1dfa47d2181c30106051ffe0bb89710bce032c14487fe9c3f15b42fb8e1f20992b1632d896f1589262e3df835d039e262a773c7c511cd3a4606785e90ac903ce8c285a501e631b272fc5430bde25c438a911b04ce43c42644e1f80122a526c6c04919023cb26b3c0d121bd33f607c8e30979b3a145e64c358a6a359a5e6c9d90dd61bd201ec2e10c960d9c35a803c95ab03e41c282fb009204aa4d7c34f07c2140c20ec9710fd50d3e3f785f1135d0aae1f38cfc82570d6c096812b233e033c0d940f39a020aac0798bb306c60e341c58bd71342276c5078349156629ac7ca8a5905c21f145228ab1151243cc82691530b2e2b5454a87df0a6a3d7c50e8f270c9e19444b2896912d62e5c5dd8cbd105e305420e42ab9dde002407982ab1e1608cc347841107750aae0798ab11dde01241a78a451512002454a853505561bfc3f683c91a0220cc53583bb154e19345e68bb514b12f3617081e310e649a2155cd0101e63bbc024834f17ae29145448009152a14d44198a6b07762a9c32682ab16270b840f18e1e8777196c3ad868f186a07e48c784131af6189c2898b18869f1f1468082ab9e5a2962079c34f0d9229142d1853f1e9a1abc0798009152a01fc5358a0f13b626847c98bb120d21f0c7c48a7b1e16296455391dd07e6469c0f1864d135643945f5889b08b6118422e8705116a0eec15590b7036a36ba1a7c5a30fa903ce2d18bb1175214fc2d1834f1d2203cc2c786950fa90d3e03f838d0b462ac429f90f314b21f14559834922a643f456a847f152a162c2c787df0bea035c793407f870a03e403f87c1179a152a03fc3850b4637ec5618481069e067c03f87bf24590d3e4ee8f6480ff168c56184811bf6067c9168b1305fa0bfc03f434995661f2454487c7153e2abc1a48fd10f9629ac29f8d8d1cbe363c804434995661f1c54f8d8d1cbe3a4455787c9151214fc2cf87cb14d60d2482a84810b1e0d3c3ec434995661f2c53587c9151214fc3e38a9f1b1a397c5578ee71eca167c2c78fb306921f627d9cab30f922a243e38a9f1b1a397c29f8e910f853d9680485891a213b9e748853f033e00441608d8f00fd397e55787c7153e1b2452286af0f922a2429f859f0f9629ac3d687a901f60bfc58e858f0a2e1a747b28ee706ba29640cf8363070a078c6d08011145e23147d94d8d95661f24544853f155e167c3e58a6b0f8e2a7c3d687a917361f6c52c836307060e145228a2f1b1a03ec58e858f0a2e397c3508bd71dce078c6d0819f118a00447d9c40d169e29ea72fcab30f922a2429f87cb14d6397c6c64f9f833e4a1a6c6cab30f8e2a7c74887cb14d61f24544853f155e167c8188d8d20b640227ccc0d108593a960d7864487730ee47524f2b96aa4272752cc5d20e231740048ab9212242241198ea51e564142752cab115461ac48528ccb1d493cae62e8ab115461ac40048ab9214a17d47e8846712aa318c90343b98d922d1c1dc4ccd8f7e333474843b99dde3cac023859f0d9231740048f990e9a3dec84e42db8ea61aaa158c2db010e0ad41dc82b09ef71b241c18f7a9f333cac77782150b3e3174004909c9f1f43445314f2b9e560e0c62e8eef0012029a7c6c38d1e553e1636483831b1e011c7bdceb717c60a3c0f842f985ee0be27a6ce910d2a495a793cab314d62e2452c4f1d8b1a3bec0934f0d984a292a780ca7914f6353c51d4ef78bea307a76bc3831e553a4632e865f00f931160328d0f1ea914be29780850a1a31126acc47f1ab1317656a8ca6864f05d414a832707d12e263e5900c846708cc0049037211a2b562f38d0b0fde16947db929918b908ce3d88fcf1dae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29841c1800717a20152003c0071d8a28ec309891314fe016c53d843f144a026c71d461394fe222c21f8a2500b63ddc53d443f9a0210fc53f80551dde28ec0038a4f00b629ec3098a810c1a29e483483ba8c27016c53d861314c2100402a8eef1476016c53d82cf000e293c1b38bab131a27ec4e38ec50f8a38741ea8c5d14ea368c5e985fb12ce25ac6358c79105e07ec570497587920d3a003c055136a001c0d0ceef1b19001e003838906c626d4530917f144a06c421f8a3b01361dd416792b10342010c71d890b122621845cb882f023225d4629452f810229dc2974007944a26d4530809b00aa304c53d81a10fb22f442cf8a3b14e6001c6758a778a6a3ffa003ca8114c20dbc361852b00aa1a044c689c715ae02046618613000e231a4dac05514ee26d42ac8986936b01541bf8d0114ee0bcc19590af1672167c3538b4b13692ce61bf90af05e60cac14a8b3903da0064353902708c929de680805516ae167c53b86a7029a261c2b44abf86fe0bcc1ac8b2903363b8a353c37f05e6086c3534a7786fe0bcc2ae832b215e0a544b88a7e933f0ddc629498785e6363c3afc7c30cba01f2353c3591652123e0cd810087b3267c1b0430b8c5201f204dc09b22fd04b62d28454813704b4540830b0136177c53a8ca714fd0c2e2f08a7f18ba29d2096c5dd001229d453f87eb0fde1bfc7ed8a730a6a17dc09685a5144a165c2958055087e06c432288a3121a298463c812f250228ea097c6c3199d04b602a800914ea29fc2ee87eb0fde3f6c53985f70eea1f543648a3b03f2307c79982a4813720343ba85dd00aa14ac309812d01363bbc51d92b12186333c39287290dfe29e432d812f06161014303859714ee29cc4638eb300fe32044558a61149e2eac91d87cb1fca35146d181f5016e1a9a185c80d131a27ec4e38926825f1dd402a809b1dde203451d82cf120e244c59a882f1a02261a04dc12d0c2614ac406877500aa289402381a1036204bc3648b5514e61804040864514c2241c1c18b351ac6026c3af8a78825f14ac4068775131a27ec4e38a3b2562333c09789130c0e249a097c37700860b3c0d88867111620bc08d8f7712c2328c18583d8825b184c295880d0eea177402a898d13f6271c49f893b128a251c48c8b97113e23645dd8b35197a20bc53b860715ce04b451281b10c8a17d42fd860114ea29cc2cf8eb31cc63f4422d8b3908ce4ac4250412d80aa3bbc2d28a3b00924ac44c3838500fe465c53986450f92068c64f812f025a293c76280bd01ae0dc411c8d91091e15e24c3c0551dde28ec2d287f30bba298456b87cb06d62f4c780843314ea0f244c3801314fd29de40687f300aa068431b85971dde29cc51d807f19020b3c5308ad7247610e2309ca7714761cd4302880d00aa1af48618c1f1276289459a8f4b14c201fc53985970c2529de302852b101a01543648eef16aa28940d08a730362184c65d46078c0e482a493c6bd0a562b9c86f87890e6e210457648e5a2421f0a425c1a31935186607d8e308a4732b47d1405594ee015429186191e2229ec3598383001229d432591850fb228942cf8a730a6a17dc7d18ec7191623dc3928a79105e201c53f83f3069e3c4c1e48a4f087e354a30cc5230c323c8c53f461980aa148c5309185144a29dc3e7800914ea29cc873853508e6166c2bb88f315f618643928805100e211648b913c8a47463429146358bee32bc7d14523947601540048a7514ee29ec36787d516aa16945398d6f144910fe409917e81c7116c0554055a31a29fc02a8ca714e902064228bc30b32180421f4055950229dc53f80810bf61f7c2d48a7b0e5e1ac44c689fb138e461c846896512c6259c63188d118f23ea470084670342467c51d8927236e0b3c0fe8c830e121c043c38a730a4618d429a8abf0b7a16fc25a88e500aa04cc425408195021f7c2fd8a770f8e29ec397880d0fee25946318a7f01c628940408f230c31038e53d8a7714fe2a042fd87df0f8e1cbc40687f712ca318c4b38c7912d232f48d285e11f52119c3588e01177626344fd89c7233e28ec49391b7059e07f47448c830e121e1c5398d9510723d4455f80e2a34b29dc540872f0d622034700898d13f6271c320863d036206bc0d48523144a2b9c8cf878114761c240fe8d94a2ff45fc53f51a38b4a1f6a8cfca771502461c8cf8a7500b642344b28c6314f61cbc791861914ed467e53f919d8b4a179c8408e8522cd42366d185fb0f8e41327e7d08d1f9d14be6758a80890f3d542438065097e14ba040ca7b0e5e1f1c8c38a3b0d7e0b3c4c689c70b5202044b2896712d225ac6318c79197a20bc0fe91b70f0e06b46618709249d466e05e80ba9a13101468451978bea18046fe8a72a11b0024846518d80b629fa8c3ca7f14fa203c8bfc05b14f545be43f82088ceb1f1471386770cea077422f4ae18d7e0b3c5fe815f15c221045768ccea2db197432f9132a2ab06747fe513f8b3e189a88dc697043644660a687c2a22f192c27650f18a562ac2015c7d10055439663a91e68c3f165c30f50df9026484a269c7c509a53eee3e78fba8dcf204c3734fe586663f92570c81315c11db6004876c8f1b1fcc3c650d19022482264ecc9d15712c4e3e28b12816300240584db58f9636d21f5c36d07d52c6e58d8a76a187204c9264e438fe6390a823c349208d) (q (ReplayFast.packedGroup 6 0xb842c288a9187a28ac0c38cdb153a2a7c11991851d4629022c2c17302060b5c53381890e4a0164403918f100a08f4313908f030e336c1708a8518ba2a4429a903304663394773456f8a6a3d6216bc0590e4a06248c78805047a189c0b98103100e0fcc62e908f030e336c15e8727152629a417083651d5a0b5c575918514850b5e0b981890e4a01644038103231e201411e8627211e061c66d8c5d07e60af43938a87152614d42fa91fc857b40dc54a8777151108f60c481731e461b3a10cc8130ed61c9c921417383121c9402c880502e62814081823d19020af410c854b05ad0af623f85850d2a239211ec1890e4a0164403880502e6281415e829d1e9618843648049020617d48c78c5d0d5e08cc5d582a50bba08f429f859f12e217bc3ec827906c60e3c7a686ad0f2a11fc2c485670b0e02f40da856f130a295c51b8a53186627cc4df88130e560b3c295812f12b224f40d781a911a2101c18e88d30b7915be0c482a512e209e40038725100e0fcc62e86af0466204c1e5886b1b7210cc51f877b0add21ae00388c7113e21aa2b7c7c510d6228444d8aef18f22d8445a8d030ed2205422e8461184a26ec2b7486b87963dba11ec0f3071e44fc3ec4173820606243928059100e0fcc8c7880518ba189c11e81730f3340dc54a8a8914b21dde535876d8f323b520b9c0590e4a06248c788050c4e040c11e818900b21c948c7880502061b243138c5d02e62a4c3b6891682e7040c364817314d228e43068a4c8b0f16940b780c7024d05ce357818900b21c94403918f100a17d408186c90c4e13e40b987d10a6a08cc2c3851707e621ac5218a5706ce078c170877721aa07d419d88ad16c242f23bbc7c50fa2040c0c4872500b220142fa86af04662c4c73186ff0eee242c78f87ea90d71f4429a85970e4a201c1f988050bea1cb4380864d10d626044f789bb146e1f14170887710e63b2c43c891508ba25b42ba8677063a0394782486b8e0214ac5d9881306c60b3c0978945128e32f44178ef516de10ca2c3c18900b21c948c788050bea040c364862702e608f4392880707e631742c38a5714862a4c534836705c23ab22c3c725100e0fcc62e82330c9a161c51b8a3f143e28e43e2853506d20b8467b45878c1a21b21a3ca531442293476a8c5f068d08f60c3891682e701245438217147a3cb43068a508207016468087250312463c8c4801109f2201c2088007100a28142fa8c5d0d5e05cc364838319ca1f642ca81031f9a1bfc2c381f5047a3b64266863510d6266450389d31522204c5428a2b0a6a06c43b58909121a244c4688c791682308c5738c8781be3d72435c727152640245434635953e2a548048a888b0f0bcc61b8abf0b0e04043328b8e82071c944038411100a462450280070bea31741528cdb0bba0b8c3e28103154e2a7c54a8a89208a14d43e6886a82071c944038411000e20148c48a050bea317431a8103150918d63938a9310262a1c8d886348c7323cc47b8bbb179e20bc6ec84a50c72396a0b9c1890e4a05ca317c3cb1fa505ce402918f2312004428b88070822001c50283f30bea317435786cf17f605344c382a50bba490431781730e0248e44ed89a1141e2a5454491a713560b8c29a889f1bb118be5228a1f146e38ec73d8c8682e719340b98beb14b105ce0b98a2103c30b3c4164059955a2acc76187010d92292c024818918ba2a6c357852b03c228d42ce862f151e3c34167882d127e177402c462f8bee18ba0f0ccf503c118be5598c1f149507863068a5e8313062400481e0834f16742fb8161034d07867348aaa83132aac6c586c915620624524860d14b906266c586c90d5e1cb4524907920e201244d48a17153214ac097893f128a251c67a8b9711b232f441792a714663ddc4138cc30c5e07842f085df0312404267ac38b0b4a33d47cc50278b3a1a12761cec31549402629a84ec9b172a8c9138ab095e7317455c4987930e456a379c2fb1ef2150461f8e5715e605242e585d91b16004486686f28c1f10fc4208f210c1d3ffe7a38c651a393e166d68f8495e311cc2cd8af09f531ab41b0876512853d2e402880708262812799ca5b10db0e3c4368f33149a28847a580091826294c52c91d50a6a17dc7d0c1b11ec314ac4514f4b944229340408a5e90db293451b838f14aa28844368f33967a2942780cafd15d520ee52a8a370fe6296440786b910753bce34a902291f73e1c8e288fa9beb2ae46fa8a6e90772954526923b10753b1639991de9d13001c15285dd17d9398e48c887520760b845344e0394de2a8c524864b21f633ea6c8c2c121ed34fe5468535153134f68bc8a3306d233de3e88f6099db295c3298cec99d7016c5514cbb80b629ba657c6c916c9282632d82fb187e00a40a68a0904de4a246628011205e344264fc5b5074d322e22d8fa098d7101469f4b3989e23daa53cc68d055a1a1a53bc37d1de529ce67b8cf32011293e2cf87db17360e140554a3b85a210e2512c7c91a79271e5fd80fb06ae197435649b58d8e085435543518f7e0d424c6c21d24b2392a2bec7530afa1aaa309c61b0c2e004226cc47f0195065626c8195002913668a78195002d110631e864109b21102308ce0306b114be0038a7c887f184420287fa813741a40fc4055808e3dea003ca7f000e10fc512809b00b63c8c53d8a730a5e) (ReplayFast.packedGroup 6 0x13dc5324585944628843e882e11dca3512255c5850956244c2c3c8131235161652684f790263e82255c82f102606c46a9852b079219143f687ef121235042ee88d1113a0f1224ac72500b2085c0628493900a201c20b819f0fae00441a585170d5508661bb80430d8606c42ce852b10ca237465e811b1c0e38ec05e88da818b016410c8493235204340628a4b155a18347144493818a43cc02c8a7109262f1c51a4493821a05cc062852b03622bcc21f4219818a05cc086852b21e6085c02c87251dde011c51a81b107b229c421f8c5d043110fe547882b1b3a228a1ecceb7195e08541c18be30f7e0d641478afe86a7145c40242d78f7e197c32e807d16010b2e29f859f0f1e2ce42b34253a19e159a10cc0c51571085e02c8b55021a085c3938a87021a031476182170e4e204c10c91b100122a4c29a8a2d0e4a20142fa80590fae37846b788a31295086602c8bc6842f01643ea85a5018a043476180590faa1654392880707e620142fa87d71456204c10b83891482330c4658cbd0ed5085e51580c5021a3b0c0048a910e4a362c40383f319b6085c0588f4b14ce1db45424217818a0434761872500b2204c3ea8595100e0fcc40285f520ae232c65e8218821b031402c8725154e2acc0868ab083bf225445741d981ae04c405d410d900a463c08681872352245c5aa8626821b1f542ca880707e620142fa87d7231e002454a9037141e26844ed8a5916aa2a2431382bd0a6a145c208834b0706001c3558a4507960b8c54f90451cfe3e8c0218638818b031481b810d14d605cc0408a8882e701645aa410d818a2ac462e81730fe60d2481b835300b21c941198217036217ec0ec8e29047a29ec08681df07e6103420787fb002225a41298cbd0fb619041a585990d56120454441df821a031455890370fe60d2462e817300b20d4c0ec8e29047a29ec2fd81b1042e1c9411982cb15121664320890b12122eec46881de85970bec6ac859f0a7e2c1407d8f4107b2163a0efc2fb0fe60d245448e0d0a6a289406b85bf08ce3444098898d2439043606290370fe60d245588c5d02e60d4c0ec8e29047a29ec1b985fb0362085c1998aa70e7e1d0450789a113b61a0411985dd0bc2177c16b860f087e1fec41a807507e60f5443f927b148a0b2c0ef8961118e232c5cb889f177632f418680bd0f1e2a242cc8a251432191408684931bd10b5e06290370b3a03141a982531dae29144b28bbb10c224643f98ab118ba05cc2ef85e10bba0764714903703620b5c544887d0f1d0b5e0628ab118ba05cc553873f0e8240dc50789a113b614d430a8841106a2f5c1d0425392d232f44b28bbb0fe6076471480c5156231740b985fb206e06c410b8aa70e820d2450789a113b608cc2ca859f0c8a2a247068535144a185406d8493092a2f9c255423d89ee14c20ecc0c5156231740b987f306a601642fd8217154e1cfc3a08349206e283c4d089db0466061c5cd80070b2a167c1fd85311ee22a244b2896b0bc2177c29a88531776062406b80db1cd621045638ff31652206441a8a4503ea196412982ef03b2212210bc7f321e5076e03e89b8818b1ca40628aaa83131f246848b2d0c29040e32e865f00f9031639483530fe6016439280c51b06040c0c48383195e085402387bf0cbe092c12683591ef607ac57f418998ba03140b985fb0e524902081ca6901022d5454340c598ba1fcc1a980590e6a1cdc39491a31dde0e141c58a430b0e38a202cc05906a61b240818729148a40dc1bb80430fe60d24079818918ba05cc11990f30bf616740d880c51a2629ac4b289690102218465e8217023619042cf853f0e21031602c81030e5240dc3f981b106a616740c48c5d02e617ec87986c9148a0ddc0218349141e26844ed873f0e8208cc2c28a890b12037c420884f03b622245b08b9710ca32f446482d7035a37bc4b080c507aa20d20edc05902061d0439489db0e7e283c81b818918ba05cc1a986c9148a010c1bb859d0362162406f807510fe036c06b83330bf61fcc1a489a1047a1a0435782331bd20b5c25581db17ce08d45be8e2885af242c4b282d68b133ac450c458580b2040c39483530fe643cc36483490b3e14fc2c28e290f8a454c61f85cf0cba1a5407d858e8b0b14fc4c3410380b20d4c36481030f961fd43e48a69150e01fc920410380b22a9c40787350e6e0d4c3648a43031231740b987f3009217ec0818cf50b4a38a43e291510b0a2a1c2cb8587070a0bec88d812b06b2035c1f988528b0f0dc40f187c5059e203c505899d13ae42e4534912d12ce25ac70e8c79105e0f5457045858b4a08cc29f807f1e9a29a487e8b8908fe324a11ec18918ba01640b987f306a61b2402486af0a661ed43dc8535047a290c543859f020633d403f8e2921723afc0f19164847b01640c48c5d02e614d43dc87ab0f6a14cc1a987f30d921abc11987290e82276c4d08a0f206e291454480430b3e08f471481e306ea3684441890912c608e416bc5fb0b3a2044165860f035a37c211ec059031231740b983530a6a2a242fd90370b3a1b245228a0f13b614ec29e87ab0f6a1e8c3578187000e3dc429885dd0bc2177c4b28eb3003a24646904173952a1ca45494103952617ec9204059831231743928059100a201c8c783f3020605cc11e862720660b5c5488a8514ce14d4847818719b6))) (q (ReplayFast.packedGroup 6 0xfd43bb47e98b161c4450786bf0cb6089c048809313e620544418b61172e2dec464893f135647943c48e9f13f60f2437f87250dd21fc435286f50fd23f02388c05b1425162e509858b044e012441589f306ee1c42415c3710b151dde61789f68e2333d44f5458b8d5e089c2c589f3102a220c5bd8a17135626bc4fd458b9e26285a21fc65b08fe1ab42c591550b1d102e32d86ad1ffa0d7215aca95144a2a220d3cab9214a1dca01cc4870072241415a8aa50e22069c5598039090e089c32586b11572102c47d854121023a142e985d922ce35b40a18b190eee0522205ca8f08e62acc295859713ce286c54d882b1b3a27047d188a7035206c447987330e62102a15ac2b5090d00e638885a5146a06c43bd859f090e2acc0d3852b00720e0c538843f15721c5e4d78ca6807300e45e884868073121c2d28a35133a297c01c8f11034e16542cf8bd9154a06c44e088fb0de62a042a0877b20861c5c244c5f52136122238bc64b0f8a0f2c55986b706e606c423989ad14361c5c48589131232227c46c8bbb18c632dc4178e5f07a63ad42938e6b0e62382c87249c1953636747d18cad0e2d267655c805b1e26069a01cd085154a28d45388595135a286c2cf8bd90ba2241c461877b03622fdc55c8a8100b6069c38b85f5007236722e8c47301c20da45698bb90cda341c75c8af10ba2464a4acc9df134a2b224a5c6f904a220a41d246e384b61b8a490d2911f3d23ee00485e7157123960a483c48a9b15346308cf10bb111262b285670892119246dd1770fd504fe2a6817902ea04fc26380ba90ff28fc5298d1714e921f6063856690db0064331861490d7179c3f8484f81961f0a251c7f709461fe2282c5fb1529128e7c49058805b0c0c3e140278b32192c35a8b971776318c0168f5108ee036c10b801d004d121e55c884f14be141451a84a31496016c0c38ab3034e307c6ce8a4b1566307c2fa86c3198e179c43585d30dfe3a14243484f9496141451a81e3109e2ae2435ca4b06723c32427c05b15663ddc60f884991121fd666382188a0b1c446808a711b1a297c52585a509462a3c2cb8ab30d860b3c2828aa503fe00f43258533198e13b2282c1a7156634046c68a5f14961dec2d284a31a2a2a3c32d87c503c62ae4178800718ba2a6c3fa879506061f0c0a6826f10923bac2828f8a90931b0c53887251b9e3fd41e48c51127d1fd62ee89711b521c9437447958a8615942b180cf0eef1c2c7da44a389461dec68087768ef7460c02d90f28eef128c3bb8ab8807b07fc1b381e3007a388a3bbca4b00b62acc16781a71902297c53882e106ce1f140f189af000e2b5c3174729819e1c2a08ec11d1c61128e5258a35008616742cf853f0946163c7e880d70bea06c43b6886112161c4438bcab321e62eb2251ca4b146a010c2ce84670e52116c38b8aa51c621aec06b84a311be219c3b6c1b106ee046238bc7170e52111c29f876c8e531c5c29f872908fe1db6065871115d2069a394c717149e1c4436747178a7e167c38b87291fa2163c0ce8f8722211ca638b8a4b0d8228d4538836f00861ca475985ef15711ca62338a350b3a116c27884a30f1e237c05e886717451c5e38e87170bba3aac759471d8a7e167c7e8858f033a23ea38bca4b0d8228d4021859d08ce1c44559852b094a2f3c4868e408e23016c55c4695818e159232cc28b0df1088e17a8d650cb22704137871d0446075200ac1970029196617a866307ba01f4197463985f63d5a30ac6f70df614542644585990a2a3224ac3bf07b3103c2068010856b3c8c55c41a795722ab4559805918ba069c5528653056a0f645258f23151e20ac6ce86b709290f665568aa50ca6317455980590d720f64547882b1b3a12562398bd487b32a943298ab30a7e2a9435c82270b4a01244908a7119fa37f464d89e11df50ad655681a7154a194c62e8ab300b228d415a8a4b07b2161454743d980b22acc62e8aad0ca628d415a8a4b1ade2a6a15acf23151e20ac6ce8f66842f037c06d8ac8834f2acc10b852b0d92012452586af18ba2a6c50d89ad13ce2ab402c823321e63fd4306893d128a297c4978cbd030e33d458b8c7b000e28d412a8259095e18540d38a8e842f317402c821716aa20aa10bd0f31566085c5aa8eef008e2a3c6ce8a350a5606c44518a7107060f645f182b51ac5085e5598a4b042e36f451a8615092a1ef42a190a3029912566de84951469185655985858a7e12563618ff5067308644a2421796aa1f543eb8a8f1b3a16542d28717030e0e3a0b9c3c91bcd043604380830c4e4a7a062c8051f3e201a02cc72500b2043410b8173018a125419c8a8d0b0a1c9402c810d042e05cc0628495067208cc30a8aab179229bc3e88eef1d9918562c2872500b2043410b8173018a125419c90790012183e5378fb3146649547b045878b2e418a2c2c72500b2043410b8173018a125419c80091a7d0ce60048233100a1f5440385f50b2a0fcc0cf87d70c4e0d8c04384f90a2e4a4448b86ab0c921efc32f818703ea087c77783390f561ee45a4833b115e32f427b85350b0e289a27bc5950b0e28a219cc3390f4a12ac3e2834689571f1452843398b2a12ac54389ff1322272c5138a6314a21c0429586bd05c2204c0d88645121624344898919115631e44178d7306721e246a984611e4912ae2ca85850956) (q (ReplayFast.packedGroup 6 0x210203ac031007a01d2407c03d10451fa601e883c8f0b00f441c4783807a20da3bbc03d10691a4601e8cd88bdb00c401e8bec8b4700f457c44bd8102288224acbf50d6e2a72247cc650785121e2ca8f1913a9108e0cb907c846f08dc550441986ba123c1ac4353a06e346c544434196522ddc20c8100867f204c175ccbb14d508de53e8a47225629b20b7c77110e6056e89b8a7c81272cd45698da51bf100de0498a7e806b07ec1028a4080670e941d5815b1c7900c64ef80311396165c0b789e70062272c30080370062272c0b789e70f9200cc2bc88f3179e00d4175416f85d600c44e58033006e00244e785350bee165c2b988f3179e00d635e8bf8806308dc4db833f13760ddc0b789d30d8200d4018859f0a7e2c9c4ed8c530432222219fc16f13a60bb63648b54846f05bc4e985a31f1a32044df816f13a601fc4e1836505c200d4018803313761b0475081e3110628345bd87cb1356121c7c9800682df277c11b89cb02de1f3c4e187ad0f520bb44dd86b506820d8c1bf89bf03c63a84441859f0a7e3682176c9df02de08dc4e587cf215a270a0b7c9df05da192c01a803118ea24ac445833f02de0cfc63a892b1162277c1a08363070627b21a0c23713962cf44ef433f846e272c4ef89bf067e0e2459e433f93be26fc63a892b046e272c4dd833f1706270a19fc2371396277c64089b71162222c01a803100660dbc19f834105d2001c629840113b629cc4f34343870217b211bc9df046e0bb635882ea846f277c17689cf0a6a08dc01a8033006e192c5ca8ef085db277c00489e70f9a180417688f317762bec4b282eb006a00dc397880d117a1a42176c00913ce180411b87cd006600dc2bd85790f621ee42cc89b71b7a270c4f3803500661dec5e08401068508de4ef823705d7276c02d89e2846f00dc01a86af0f9a19fc49488dd0b2e2fe20b7d02b1375031617582ec81271f9c54c4091897a01a2047c083010a1254211406f952a016c54b406d9dd22722035c6c9009f1d6c32d86a506a60312026ca052035012e17d8e8a803f00f400f8031104900f650b8a13007a3174501403d812227fc3bb806b00da0134037804b009e023c49a803d13d616642918236807b284c2d2803d13a227ba048ca13007a27bc7918a16811f285c04780931426016c4078a0e811f285c01e89ef14262f44049803d13de284c048808f06c60e241c6838313e627ac4fb840105c210e446388ab19a23c8c4ff4093807a27bc50986c9011e024c86987771dde1f5c4f5838313ee2d544ff816f0a6a228a3bbc7e914251c4632f887c8b171ef447a42378bee37320b7c5f70c02434a089c7dd0ff5026604c80ca81c701e40f3814c807b00f4509405f81ae044a01eca1700b6283c01e90d3101a1c4201ec06b00da0134037804b009e017c49a8a1700b6283c35c82270122024c01e808d13d635bc1bb89ff0a7e204c81382190bba2514465878f0f0e08dc069801300b102362d28b571b1900f64f9803d13d60dd4071403d844e0124035806d009a01bc025804f00be24d450b805b141e1ae404885a5011a165c4ff853f02de00f44fb416f8a7e16946fe8c9b032605ba046c06b00da0134037804b009e017c49a8a1700b6283c35c808d13fe3b24830408d8b4a01ac036804d00de012c027805f126a285c02d8a0f0d720234049853f1026162c6ef84a508b6119c71f91610b1d162e047809311be2f3c445890d0b1619144fb85f51bf9038e035806d009a01bc025804f00be24d450b805b141e1ae4046808f13d616746b789ff0b3e02ac0718e3111be035c698471180d601b4026806f0096013c02f8935142e016c507872f0d723a7c49d8b35127e318c5cb87c7044e192c68e8c7103ea27dc38889f306e22052388c18716ee27ec1f987e10ff1038e6ef80e320c1162e035806d009a01bc025804f00be24d4048808d06ce2c2a02fc05f1425071e0e381ee80bf162c4f98777009a01bc027806d009601ac02f925f133a1c444158a0e8b17162c11382f30f063634509478394261e14026806f009e01b4025806b00be497c04880930eea016438088fb0d861e0a47dc58b05ea27ec17989f707ea27ac83289468eef162c3bb89f305e60dac4fb477794260d8c026806f009e01b4025806b00be497c3eb8c13141e016438087768b17284c02f858b03ae23ec482899d8d7e1e12482c04d00de013c036804b00d6497c04880931c322e5c49f8a1700b6283c02c87010f0523ee026806f009e01b4025806b00be497c2c581d70122024c1b18bb70d5e1b1450780590e021e0c49f8b97176604444f5458b8b16284a415ce9d171a36aa2c5ca1700b6283c409858a8eef0134037804f00da012c035805f24be024404986af10561e0a2c5ca1700b6283c02f877713e60134037804f00da012c035925f0b1620ae7698daa8eef284c415832d07161dda415c0d10eef27ac50b8a130fd2017c02d8187141e27ec2c58377128e20bc7c082370eed1fa63888813141d1e16507871180b6285a2c5c04d00de013c036804b00d6497c3ba80590122024c3808784846f0f248f2405f942e1c4450788130b16284c5db8a130e22283c35f87e900be47941e4882a80bf162c32d8091011a231c4648b9718f208dc02f8e9e9057061c4fd8091011e024c3f686ff0f1224fc4a38b97105e386421c81d70eef) (ReplayFast.packedGroup 6 0x2a5c25884af0b7e077c0fb4141959e3e5c7e6411f87ea1ef44f18a8b0cb62aa432f865d00fa1efc25489a50f4a1e8c3ce879f0176035c08f83c9159e17bc7a98487152e15d44778bbb116e327c41a411f81ae196c554865f0cba01f43df87bd134a1e8c3ce879f199a0cbc8508363023e291c0f6822f0aca39bc0e082791152177454b88d1096212b447d85be820b196c32f865d00fa1efc3de8141017604140cd8f410e9a29f20a0c65f0cba01f43a68a7d07be050477f8ccd072a07ac4b880691f2e1fc23a6ca3114da2a2c3d19145115e21e44f189d518950cc6198865f0cba01f43de8ab50e9a15a47a78fcc8e9b197c32e807d0f7e15667cd897086df3e6c0f64331956a0dbc2aa83310ab22a2c17c81eb1b0d15662b68ab506de0bcc2aa89e3066229b4890843d05ea29f425487a30f3a0fd482785e712e22a5c144829703d61bec5238f7315520dac82e8467095e15c462f81f68aab44843e084a90bde118c2b485630c5a034423f85a686630dbc8908ab506621aa4233844708fe2a2c3e089e305a641742ee87a30f3a15c45dd890b1dea2522198cab5159e0dbc17991210f8212a42aa83310ab22a2c23f82f90c5a0e1c708855b209d15661b781f50ada278c1b182f314da0bd453e91210f461e7467c88af115621e44b28d37156e002454b8ed514620e1c82e8cb31ee515561b782f314da0bd453e912109522ad405e80d1146215546078a8a8aab1f0423f862d0abe38421b7cab50f8605343a6836f159e0cbc7dc855700d20a340ea820f043620c21b7c74d0ab21f0c29f8a8b0a822a5c0a68ab50f4a1e7426685ef11ea07d410781cb0436291c4e28a6d14fa15542b580d1146203841b78d5e8aab29b4523853f1516150454b814d036a26942c887a50f3a1e7c2ca8555065e0cb41e4836319f20fd445488ad115e278c45b8b6110f20e9c7ad8e6b11f523d63e1853f11e91d363e1853f0a863aa40a645598f8614fc2a1814d1d5215642a08a97029a06d429f84a9156a26943d2879d0f3e0cbc77f832d07922b3c53e8363099a13cc38c874d0c1e29b40fa81cb148e0fd467c83b7115222b455488b71b6212c447d83a684c3437413044bd949a12f452849ed8c4e0044871880893d7296489c82bc8a9f153c3224745800e0fec5a78a2e8b2316443a2911f00b61f1435e8a5880f301e40ecc7c101c501e606883fb0bde1fcc54587a50f461e743cf84870ad245cc4f1846300a244844b2896300f22eec45b81e70aea07641d347458b221d1435e89499f862aba4a1c5f50bf6310c54b47458d5e016c5a38bd68e33053429f821b0b1507de3d2879d06760cf40fb81fb01ca039c4ac4613a1d617ca307c5010299176e35d8a848b2316443598aa28b232ad46b086c10d7a292406a8ab08a9b15b43074501841e1d3220bc4171285132e3d187a10a0213f445343c1835224121dbc6630df5098e0a4854c830301646ed413f85f6098c00841278a8200240418147027e00641db812705ea48740cf819b081e2fa46f287450bce1794443855d01a2164484e4127876e04fc00c81470a82049c2f38c5d1c9a2fa42a684bb1a8e06044a48fb70e321fc2093c3b7027e00640a380830a82002455a83c10bb6067c0c9819d1a8e487416f8613024e15342b14127a13a132c2b0812702520e340244613827e00641db81470106176c0048ab50782351c2d2909c8bb7020c0a383b7156a0f04004813f003202142a085db19be115c61f911905be132e68a803923063584555905114ba42748068a6f02260d942d289650ace227c05e831313a240e21e0c5410c261d147e843b7827e150493184c70cc239347d28269220a0a645d04263881e487209fc147027e2fa486b8147027e2fa42f38de500120c0c76e83b7081e066c2a08e550176157406380a6827f0edc1818541033e0674131813f1c990ede2a08303010a132c0cf8147078e45c47a0413f828e0f0476e84bf076e04fc03449498032020c2a08fa504e639342b48ba109763edc72940c58f8e0d741ad81f5018909ae07c826b1291279e137910093c72a2c82085f700122a5a4efc5c30b8221042f0878493b7349c41e8b9091231cbc5a8889093af1694515491187ae24424e9ca510a6a294a4e7c05b0c962a7a4e5c64b150903161f980c4939320943bb4925902a1dda2e8c9650f6e2492062d10b11d500c601880c4807b00f42e84959807a25624e1c03d00623a2210bc031007a085a013c031007a009a220c031007a11024e0c031007a3b12203c03d0062101a493c031007a249a33ac03d006219d24dfc03d00622b824a6c03d129926ee01e8aec88bf00f4018845e82c700f40b149b7807a3eea006c03d006200324d6c031007a3a523a3c03d00621d1a373c0310dcd17fe018803d0bfd0fae01e83ea805700c401e802a929f00c44a743bd807a00c41de461f806200f430f4045807a0112423c03d108d2676018803d21bd134e01884d2920b00c401e8ae6814b00f405248fb806200f46d748df80622aea469c031007a3c8245ec031007a370a420c03111a51d0e01e80310e850076018803d003920f601e8d70903f00f4018881e907300c4713483780623652410c031104120660188818906b00f40188dd8905700c401e8de2903b00c440e482580622b62411c031007a2b1a18ec031007a0c7240ac03d0062)))) (q (q (ReplayFast.packedGroup 6 0xb5c362818f05ea061c7ab90790aba2ac20c7c59f031e41e45588559001215720c7cce122fa3c4c7e686ff090d038e0a080550952038c29f8ef3031e44843168ab50ab6118c827418f81c614fc79f814100aa3bcc03c8a310b2a1f0c55a865d0d26040c0f4818f146206c4536913106da1b1c55790e10a561914489882f224a0f241ef843507ea29f20f4c53f09521e943ce85f51286164c55b80d701f600247e1880b14da2a5c55783f306da16ac781418f8a7e1f0c32e8ab51e7e03ec7f9818e8383079c8744105959e15a42798fcc81c701e42d3814080f305042d28ab500aa05042d285a1095207040c786c701a201e408280e30f820bd489085550ad2111c5678f55158a05ec38f40e381c61f0a082c1410b42169408f810480f32adc82787ef07920f7c03c8a7c838303440f4415385e629da0a0c0550382166c0a080d102a63c640f4c5ef12e22b3c0bd818f9f861b4a0bdc3872039054e2cd814101a205342a18fbf12e215ac3758fcc8283070402a8141151614fc779858f02a60bcc80187c282a701540e08141151614fc7798e110b3505060e0856d13aa07dc2cd81c102820bd41ef815304c62a5c3f783df05ea15b43d1879d0f3e17742f7897113c63d4447788d10b7e04c41e28265110d054e2cd814107be0bd42b681c114621e8c3cf8a6d02a617742f785e712e22a5c4f18ed511de23442df81311efa221c0a6875e82a7166c93a81418ada070451887a314fa050453689e323fd05060e084a90b36108c54b81f70ada28c43ce81410bba278c7a88bbb121606c43208fc321c105060a08ff91fe6066c1a641418b3612a421182f300aa446c0a0815306c20d641a68083031e09d42ab87bd029a0754192832103d215ac3f8817b1fb1155e3e1916d0ac90d360808ee304ef053403e856482a7166c254842305e6015488d814102a60d340cd82d7020244620a9c2f300aa446c2cd835d04ee054a0a0c2f313363fcc0a083608847179c8b341f7838228c42cd805501ae038453682f322363fcc1b0835d04ee07dc0a981970282417c737415382a61ef40a681d5064207a46bb41538f86197c32e807d017505060cb8423029e054c032814083ef0fcc0e08a4705e612a42cd902d08222adc1318a971f862abc6718aa90cb607da131c5410bce420461f8ae90cbe197413142778b3619cc15c827507be3bfc6bb826587be0a34132855700fa197461f42758ce60bcc337832f01a609d4034828d0aae2ba43e1865f04ed09d603385ef002609d2337cf131f91166e55a81c183821f622acca8d0f4628cc828859b1e4d0e2e4c386a70299070602a86c50d920d8c1bf838b0382061c8be8f131f9a1bfc243853f1c2215648114487800e1e8c1b784870aa216743a64551902640da243c36f00b21644243897d238e40dc5148a1f144e28b42cb852b184e17dc6d482cf095a12bc3f289470a9e178441781a9129e208a243c7a3090e2a2448d859723fd121e2c88487150628f42a6cc1f0b560782243c4872289070602a86c520f22ac41c586c90b2228cc52481c10a7e15420e0c05506fe0e2c362907915621e8c54681c10a8215320e0c38b146601543648a490d8a2ac42c8855080ab070402a87d48aa343c410c89451112333c3378f7680ab070402a85510fae16942cf859506fe0e2484e80091e751bb61bf859f0b4a2ac483c855d00123bf22aec59f151a16943d1854c8aa301546b041f78eba1bf202ac1c100aa07dc2ae824885631f1452c42938f8a28da124cb5509561f5c02387db06c6162c02d838f0a0249b414987ef053209240fa85510e2e0ee2124c2b104910a4e2c585e712e2154414986ec8fb70d8c2c587eb0fda179c4b88551052a0a44376838e8abb2f1c0e044ff8f8a2b2a17cc7f1053625c217bc7c514a507de0e08bc911ca07dc2ac87c305f207dc0e088e50ab21f0c890805505ee0afc22384ff0ad20c6c3eb44ff83ee07042ac87c309fe0c6c2ae87da89ff07040fb8c5d11ca15643e1912100aa0bdc15f844708ce159c2ca8187000e1e8c7898fcd0dfe13fc19f874d80b621aa27fc05b00b225c413c85dd19c2001c2c887a30e9a13fc7c7891b138a289c0f08a3c938b0fd43d1879d21b617dc47988f7147e2a4c4ca8c79105e1f944df491b9c3e2a223a6c00700b60dbc3a688f58a563db22acc7bf0cbe197403e85590ad21bac3f548e5968e0702457c91b144d01560fb81c100aa2d1c4c3405583822d5402a45cd94b2288451b8a530bf6307a02ac1c11b7a07dc6c7805500b61f1452c915f1442307c51b41f78e3207da2c5c7c5149915463d2879d0f8a294c8918a2083ef14fc0e081f70c1e169490c853f038207dc30785a50b1607d42a885950a82016c3d18187000e3c4c3f586ff06de1734435c8130e99173602d8059000e16942ca853f0a821e8c1b785cd0e9b0d4c03745cd99c216443ce8cf9090f3324456436f94d60cc65118a391f1e307a0fbc7d50381077e29f860e83830cc488f414180fa2b3c1b7832e823f197432f87bf06fa00ec7ee82d6820b2a2c32d8aa90cbe197403e87bf0f461e7c536810513c6047c53e83df1cfa3bfc8508363148e07b43398ce90b9a0f1447287f107e604c40e0411f93c629b4545865b1552197c32e807d0f7e1e8c3cf83f5023e04c40a08ccd065e42841b18a4719d21fc443581c18bba) (q (ReplayFast.packedGroup 6 0xc848c784231fb61c2c38a805713da05d4043908f04e21bf43de86611fcd09c61e480070f4a1e7c128831913f209c41d28101116e30dc46282930f8a4802211c6591e2d0c86392880302960d320f4c02700be016c01584a90f461bfc3e28a21135e0d3c3f590cb0bba25c414586f900f21d8440184170296162c255915f196101e6776842080bf009c02d802b00be0c8485483f3084601e437f8fcd05621c040f444238f4a16945d8918501e62ecc68081e905260d8c2c583371e02425203cc02b004e017c19082ff2152317402d80590b221e8c3d0834d030e423c5ab8079206e2a2448d8ec7153d01e6013859500b200ac2c883db00f2108c2fb8a9088471e841cdc81315a101e62c8807907350f6e2ca8a831c66204c613894103b50e6e40983958ed60e1e4a08c2680f3164403c434d85ee12ac2fb87c50f461e84192c51914410c86013805b00563c8c7a2422b9f621faa046c8bd1275017e01383211e460c94046802700b60c8419290f3030e001c29f8f230072317402c802b0b221e743cf8f65069a40dc553806f159a141452281b1216a0ddc60d8bdd06fe0bcc8ad822b12ca031405e886100bd0d36879803900b21e743cf834d15f6259c3fb87f90bf60b621a6c03921e61e747b280070b3e14fc02c87a10d0e1a2423381f51822163c2fa819d01ae313c31589651fda22ac5bb91b515ae33846a79102864b009c1908f230072317402d805900560ac417b85fb06490cde3e28a54864b20340f4879d0f3e45a44b38c790e0213fa190c02718ba367401c805b00b200ac2c887a30f3e43cc7d5896518c60c14190870107b50c862c8879f1b3a332c7d54305a06e167478342ffa152016c8a34027804e447a14bc1af0352101a13ac3f7080d098e1fc840680ab332c2964027956a252455a80271f9900be310858c804f1bfc0178027156a015454b802b154226942c887a10f3a098c80f8a8b13c64174295847315a23e8c39988f31776187c63c890b094a149c61180450c8909960a6856884c728c437f802f156a015454b802b154216446ae852b03b6243463c83050efd076e2958ffa805f1dd48704027956a3f0c8708ab51f862abc017853f15161ef402a8a9700562a84254802703b638541e14027948e2ad47e18aaf059e00bc0b9853f151605340da87c100aa2a5c0158aa1134a1644254879d159e3d5437f89e304c609d43c08a77127e251451889d5197a0ddc0d884cb035a135c013426382e63d5456787bd0e4a1c9c55486fd0e1619cc7dc41db8e4a1c9c55487130de905ce487814c805f2ad414b802f0fde2adc55a8055152e269425487a50f461e743cf83c907be29f41fd89430a62258c45b88d1074e0e942da85ed05fd00be55a8fc3155e0a5c13287bf148e00ac55085910f3e43840ed826315521c04393802f127e24f44a38919125e20bc58b825102e6034451883771bce0e6c1e489fd14f905ce2c8856908b619e40eb8d67065e05cc51842638f7e291c55a8e570cc201f44dc837d1462098c1e48de70432232a131c7f119d20cba0edc29704ca1efc523802b154229b413a81ff0e4e098c55483950cc619840ed429784ca1efc5238ab500562a842c884a90f4217bc4b88acf1f862abc167832114da20c40eb8673052e2c3c39287270df22aa2190cab51f862abc2f78acf0bba09943df8a4700562a8453b9027146109965c78ab512922ad4132897100562a845238275060b1c9c17fcf13155109d65368ab500562a842c887a118e224ac458919124ea29f2132ca4704ca00ac5508ab514da07fc1b58fc3155e09d4495888b116242f48c881d71dfe29f213ac02b154207fc2c884a90f421e7413a426580562a8455a8a4714da019c0ff859109521e843ce80d114623f0c557839504ca24ac13acc7115b61c944b74265954229b40ff888b116225ec8c881d71dc229f2131c5910f461e8478c85950b422a2c4f184ec83ef14fc73840e380ce42c202ac055156901e63d187a11b7d01568be911e805701e488f80791ac2317417b807900aa1b1401585a50d9235842d480e3135e026c01c87c50b9900ae01587d8831f033c5ba41418cb630fa015c07900aa12a46b0802b0f7e1f0436486c502820e3c0c781e900b2162c68582f705260ac42c887a30f421e7c0fb87ef0fda25c437f828d102630e449f893d12762464468892f166a340c3708bd30072098c4e185f50bee3c542e384ab083e106a131c7bf06023e4c588810d174235ea0fbcd61079207dc0038adf1f6e17bc2b141f785261f143808813060a2b2a0c7c34f135e4324385898f07d105063e08d611a160bdc1c280cb05f6038c1a78cff089205d422a402b80aa01e46b08d0b05ee1b14364802b070a446c071865b069e26bc5749119245e33fc0ea826705fe30b45ba40e3856207a438082930b221f142a68a208057015403c8d611a160bdc1b186c905261b1415885910f4a1e8c3ce858b071e038c2558141029a150c0da818f0fd61fbc37f86eb07920a642b581750e1601a402c84cd0bee14ac2cb81e909621f144c28813159623d4167893f128e17842a78b9711562eec41781a91ea210cc01583371eb507a63e28a56831f053425582f705260ac46b085dd05fe01646d441418f862c1432e8711018e3dac2f7856481c714fc7a687c280f3038c02a86c900f205042cf838b0fa6) (ReplayFast.packedGroup 6 0x16943f880130e26063a0d5c7cb18d637145fe4119999e3b4c702403d807a4614514405d9d661e3c7188bcd13b244d201ec05d0bba04241128a91007a0e245c38b3d0fb22a0c0d5811900b23c4c54c4119952a192c1e18ad1125218c465e84f6807b0894548864b021201742ee8a5305ee00f41c18f11167a1f6454a8a83209200e408c8c8f078624a465e81ab15a218c427b41ab8dfe1fac54c411988e61f3429586b30c96167408483f3082e104427c800706e6204c72d88c71196246444f88d918c632f472f8f2f07a6129453c839b09ed00f617b8a53044a2a44084805d0bba106454a81b71506204c0d8852b14ca1f3c1b486b30c961674084899513ca00f448a89071186217472f8f2f1856191490b81ab02320e6e301801e844b042402e8b4b0d922f447c28a5305ee2d541b18a65150641d4040803900d61064549864d0fa20b840d8859d152a016435e88130e02309c49f8945123221844558cbd07423cbc0d581191e6a3aec615801e836f3acc112878e80bb4614514859d036e1b245488419152a0e6c52983731c7606c4485886107d62a0c824805d00710fae36491850b3e2cf4055826d07060c6202eca951c76244c417890b18c6204c1e1872500b22a64403834f07e601720dbc419152a1af48c28a2907360bdc5298227132a2d543ea87d7150616541b1838314ca41d40408e3b05c21f4401c890b123221844558bbb07d6002c61e8f351d7619b454880bf07e61a3c2ff8a930e0206da25bc783138112d629f859f1d6627842f9439b87122cf45e88b8715062a4454a864b15323c4c54980590e020e6a04ac4670129121e548872f147e1ae43e38a6520b207fc81885d10ff111266318bbb1b11110e20888070a3647e47ef819d0332392220cc05b153101e64bb8bc500f101be0378a9887df0f2c4098a3f117e24da03cce45100a01e440443dd8de23d621dbc70b0e2a25c4287814d01923f9a1a6c7eb0fda05e467f83e90516143c30a43418c5a0c0a043c0870106189a19bc4e71e2e201a197caa11026016c54f4207863a0c5c10341ad9682399c0d6432184b2095420342a78bea175c6ce423f8b2e2fc2112cfd71c61040650a84dd1a59015e0428083090a006411240538b3a381c46a8b351c7100ae3ce8293194a0ac2013c5910056009c02982a700ae3584537837f047e2cf4519859d1ac20dfc55187a30f422a34080905109da07d45948abf05fa2e1c7ea4101946616746b080091e220c8408081f50682053211fc053054e28cc6b0805714de009c1bf802b15462ac411f800915320cbc5468fa31776242c83c8586865f014c0138d6100ae2e0c537423f9562167411f8aa2864b148c6ab407980f21d8420b42fd85fa1062190c7a30f422a8c5468fb309d90406179837f0f86456c4c5810100fa37dc77141018202073c84f40ff9e3638c202bc0531ac2009c029805714920e2402982a7146600ac55180ff1562009c83c83330b3a08fc004855d0fb10c6627882879d561c72136c78f1d6602f44b98e30847f1f642cf8c9c81ff015c02980271ac22e1c524405780a600ac551859100a6015c07f802720f201643d08ab118e2318c49f82cf21e21e1a07fc057054e0ccc5c98053004e00ac2c8823f15460ccc11387a301fe24ac4588cfb000e29cc93340ff954607fc19982271ac21e8c3d0879d18e21a343928467100a201c0cf926700c314fc2cf871d14e6163c03383ef01fe3e1c0598060847f2a8c0ff87a50f4200e485290fb1805088e40290bb0a1a1e4202bc057054e0ccc5c9822700a6009c015859109521e943d0879d1ac22a8c0ff823f115222b445b8afb18e21a34392846704461c3c19987a30e3a499a111c3330f4a1e7c37a86f90f7e198433182510ce601f419789b907920c6401c8401074a001c1368223096e0ebc14387d309dd0c661e486f90f4a1e7c4a58807075e001a11fc1ff15d6300c1f991750071015e15383331726014c013802b0b2212a43d287a10f3e41e46b08ab1059e08fc55181ff1d0600e4004855d00ae1bec1db86f90f7a1efc330807d0e4a15942b38b0f09e2075c309405786661e943cf8b9303fe3a0c01c80090aba358411386ff21321c9437e87bd0f7e1984331807d19d20cbc02b8564847f014c5588d61004e41e41138333054e0c9418c8321051a1c8c60484f31d6608fa192c2270ce6094455882cf1ac241e43cf87bf0cc2198c03e832f13720f244c1800707ba1f4c376432180a635840138227066600ac2c884a90dea0c643928e03000d0c6617a826f22310a9e013805300bf2ed46b040538056009c02f8053176a0a9c02d89af069e34041e487c517e50a9e013918500a7009c02f805b00a63c4c1584053804e017c01585910f461e8402983f31e260a9c01c880710121c943b185f5140a12ac3e28324854f009c02f89af03d30fec003405380be3c4c02941bb8b3a22ba029c02b066e009c0f4827100be1b54015859118ba26bc1a782f7000e0f2402981bb0072201c4048763140a0d320ddc79d0f3e20343fc40538b221e943d0879d0f3e25944b18c63116e1a2434383a5074e13f422182a7037604e409b882311c2206402984b484e31c943978807007107a60f4802700b600ac2c8879d0f3e3174138803921e61cbc3fc834d12ce3c8c63c84fe84e3009c02f834f135e317401585910952))) (q (ReplayFast.packedGroup 6 0x1abc01b8ab913522de45bd88d11b420c4c3d787b5017a15942b385dd08b62764702869b0dfe26ec21f80b711be00a42c280a10b7d014e36180531916224202ecbf716e608ba01bc05f151a165c004803d0a6a3ecc02e803701fe2e1c1118aa3222a356c359864b0fae3c4447b88a7071a22c4392882921f1088e02e80ff170e29746b08009007a017c546853516b601ac1f982331e223bbc53782e11a7903fe524803700be2a342cb8009007a14d47d9805d01fe2a8c88a86bb11e62bec5e3926723f2088c392874b191903fe3a8895f010e088a01bc05f151a165c004803d0a6a3ecc02e86af0d961b145248aa3222a192c6ad87cd222e23dc45381f503fe219c3928a6f100a110c0038037022e29741bf8b2901ae01845d98a3280c3010c3b6405f80ba017c03087250eae1d640088a051012468420a800716aa1abc3658e0280c3017402f8aa3100a33cc4038f4b0c46281420b8007056629bc3c986cb1492496c5c0864b14ba4664640846700c1017e3628751164e2d6c4028cf30c4616042be405d84ce017c519859d21e2002401e907924aa0174546853504f90176004805f24aa41e415d82670d022ac435e8a330b3a43c401e853f096a01743bf893d128a24bc65e8e3b0c8a076c2ee85f5093606dc7598fd11cae111c30c405d8a7e167c00486ff20e201743b087630022281407f8fd11d6602ac4fa8b2501c618a460e8f3680bb41c437f800900ba0dd429f859f096d12d602c87250012167c29f805d01c6302425a84b789e2139c05585670dea18a4330807c896b0164392800906eb12d47b58bcc8577017c1338a330b3a43c400487b1006e41e492a827d05761c947a542bb801243c402f8a330b3a099c3d88ab10d7a41e492a827d0d0213f452487a7007a0aec2fa85ad104e242c6318fd108ce2e4215dc009006e0aec3d386bd0b3a1914485859f0a7e318c5c884671fa239842c78623140a39744f880b31e7109f67d983dd1519099e004827d04ce0aea13ecab100be1af4519859d21e2002401e907904ce2aac02c90710efe24f44a2892f197a076c63d426784ce1774551805f1562002432d806b0eb64a9c5e68eb31f65099e5518ab10d7a099c02c907104fa31e483c8c2684fb017c13e42978ece2d5450286991fa1099e02f8a3304ce09f6486882684cf01ac524804315621af42ce90f116c22f3c2528467140207d44cf406d9492297481c83750469017e558806d15461adc004803d00be2aac02c865304ce3ecc5468d5b0a6a2f52133c06d1546017c55886b721e22aac329805904662ac44098009007a26a4838877f127e24f44a2891918c624bc65e849b162e009c8398b1f08b609f475985dd04ce17d45028643053a0a5a133c53f0b4a3f446fd846714de1f3c648405f80da017c07bc0f70596198433180c681ef03dc5e680ff0f7503de00484b51d66019c2738c090dea44bc3b08a05002203dc58e405f956201b455186b7102643c4004803d1f662a346ad85350b2e1f341ee8fa3035e06a447788f317762de45e78afb121612946f7804119ea297455189a900be1dcc72f84b680db2ac440990f1001200f477785a51492012435e8cf514ba40e46b0860d1556196c3ad8bcd09fe333c37f85450dee01b4759826680db1d6c32d800909ce17cc03689e10d5a072c0a642678cb6158c2b5814d0a86033c0e5826700d21ab425c848289ff2ac43068aab0cb60dc440990f1127e25145cb889f177632f485e89ab03ea29fc356846709fe3ecc54685350b2e18f42b885dd0f5a2bd42b544ff8a7e401487e44fd86ee167455886c321e2002401e8aa30d0a35bc2ee8a8d04da3acc431845b229513de0418415243913be68a82f089bb0fcc1d244cb8a821022261c3ef1509121e1f78a3c88fb009c3a74419904245ba1f7c6010bee00e4004803c87d72c446ce439ba18e422c23f8ac286d311f426142f98bde3daa17bc28912e105462f789710bce3edc0a88f7c85b317bc4b885e704ce21b2147c8c1156908963de8564812b0fec7af406f84960a3c126403d953202545498419152a00f451f881300b2404c5298187000e01bc38082cf0f02251c417818f14ca0fd46618d8d1451063e5ab91a91a02167c1c586ce812b106454a803d147e0b3c4098a991e2626bc1a78a5305ee001c1e481e306e20fbc1718fd314520fd46808a6480df00f43608a3e805300e40148f491b4626bc119402980de2a6401e8b3b147e00a4532818f030e294c0f18095025628a20e3c2fb030e196c50491190e2a086c1378f7482570b3c60f88490221025617d8039101a1dd401e8a3f0b4a36f41c28ad515060124367860d0b2e04ac88d8a9301ae03d490a840b07e602520c7c02914ca00e416c803d147e34045148cc311961fd460f40298072203401e8a3f06660dac20080290f4a0bdc0c38d8d000e28a44de8cc31fca2a0a014c03d007220341998a3f06d6121c3e584011a9e2a4c32d82cf0eea063c4b88715044a330c2198a290792363443f86e904d200a46e7829f038e0be2112c401007a28fc1b587cb118e230c4558b3517861fe4541872502021ba4003418f807a00e44068333147e0dac24387cb0802353c549865b031e231c46188ab166a2f0c3fd8a830bea331c759878f02023f4422389a7000d063e01e8a3f0072353c54982cf101a330c2198a290792) (q (ReplayFast.packedGroup 6 0x1774847823500223af40cf895f00ae447c55086530ee2449c5368a5b14fa0b8c0048a970fce269487a823710ea07d441a914113c6168429f858c80af002454b85330a6a2a2c2c9858d0b420e4c3cd804700ae0914368423585ba4002111c415082600443ab870d1606144c37c83af0fd9085e4af875116b626d428b84168417003455a4205840a0ff419d415d8a56377208ccceb153e204c08c852b153d046654f82271cfe177411c8223042e2a7c16782271cfe078c1b887c50bba26640ae8789023224fc22d84db1232330433b816707aa1edc328864f15421e14189881d017a02fc4eb856a82bb078c1b882270f8a177437f84df0e122a8c105893f172e42f43f883c904620572105c5dd1b66333a0aec9991ec60c34218815d04160c5c3c24223953e089c73f85dd046a232210bca9f044e39fc40982170bba088c11cc8a1046b31e466786ff0fd62a8a111c1e30f8a177440b83c90fde2a8a10bc999059e0dc410b88c918f2231c44f85dd03c61f1411188171a320f242598aa284471de40f18371059e24645cb8e05093208e210bc63b0876059c37341fb85c23aea0f8c2e70275069e5968a24827b49e4227412b813e0cf2093c6c11ae5005600a83c481ff245c8c5895c81bf1f4486d40dba00e281206ac7650ece3f8c20b80111a221a8c2a58d6909b2164a060c417016f17ac240854b138e164a053c13d16da208a037c6cf01360a92036c6af167e2f5a029c4b1095a09544e440378e4a2e9c02c402d841a279a014c73703f631a2006c02d0052167c01b800d014d00b60068029006e4272006c037157200b40298029146616740064053846641b47a182fb0de6049c2a08f790bd23e940c88e5711d209a40a486f90b961314008400d806e460c0068aa3005228cc0298a8d0b3e49548558a490d6a0ddc037804303ea02dc494892b10ca222c08d806d046a02f41bf81d7215d02de0148a330b3e00dc8558a490086003455186b50a7e424455c867f11d6119c852858f01ae01844318b61081201b2037c053151a167c01b90ab149200a4519804300de17d48538fd1163a035c3b68863179e2bec233800d1546292435a859f006e42440148a331ca2069c22d84cb015501be0148a3300a62a342cf8037215629241bb9255001a2a8c8488ab9016e34943fd806f155502de4b2896910c232f4695826c80df167c29f800d005200dc55c83f3212e2ddc17d8e550156359430c4053801a2a8c3598037157218043258b9d0ada356c0148047212200b451989a90362007452486cb00de07d430e805323d224a2037c3830ada0bf4037824b03e22ca45bb83f31fd1014e0068aa30d6600dc55c86010ada192c8488d510c3a13b457d853512ce2a6402886f3212d00760d886b30c020ddc0218743120e220442e88d509ae018408d8c1701b6037c73c8691003a08d2006c05314921b0400640779e820042029c02d005203547c28052801b00b40148a33006e2ae44d4822700ee29bc81e925514ba35846a6903902e229fc05b859f0a7e088c2ce80c11e1e19ec22d84610ace278405e845501162f6c04e885f16f60032060c029146600b403b8a6f016e167c36282270b3a010c29f903d14ba00dc55c817114fe0bec92a891d123e2194445806117b601b406b80bd03ea1634165892106c102de0148a33005a2a342cc803715721f24828807714de40f452e86c502e229fc11390391a9a358492a881113521c6405b80db044603fc3d987b905ca030448a8b3517722da44e68e6b042d03060148a33008600b403b8a6f207a297401b8ab902e229fc11390391a9a358492a89a91e1e19ec33b881d08c21bfc5048aab07421e14060881b001903fe03b8a6f005a40f452e8029146600dc55c86c502e229fc38c8223151a204492a8d61044e353481c9051016e037c4d4812b01fd088e3248c3e8257010c2cc891d123e219446e8cbd111622945ed8b3309ae39e40888c070f060b1c41140ff805228cc546802d00ee29bc36280371572204492a903d1ac2089c6a6903914ba05c453f9051016e037c38c85990f9226a433d867708b61bfc504823315560e8407f8bdb017a03042b4881f0bba2e1207fc85f10c621745bd8b61166a0c3c088842500a102de0218599006e2ae43e4876d0b12217c42e886115322de45dc890b0c7215e43228649091619ea03bc33300a700b43628029006e3caa016c037211200b402982ed00a6167c0148037014e2ac45978a490b3e00a4519803702562d5c81c405f9e7e01f2029c02d00a629243648029006e2cfc84e4053806e41445588029254900b602f8a49006e00b47a48aa321222ac40148a331572416c87890a700a5017e0168029006e416c2cf90ab014d00b6551803720de167c01690ad18d900b601b8aa320de167c0148a330b3a2ac42958ab9036e17742f2871d08ce25544948cbd0c7a17d49184029a30a34040148d8d149229bc55181ff006e2ae43e58a5d170201da014cbc7006e2ae453787cb149236343628a5d1ac240e455880290f7a14cc3e08541029a150c7a48ecd155641e416790c51c3a09bc1e48dcf1a4623e4274402994de363452e82e114920d9c5e386c5156240e46b0803715721f2c2d289a9201a41e46fa82cf218a196c70e802d07aa0f5c0148883118a24f44b190bd03ea07ec21f8a8d185226fa014c6c51562) (ReplayFast.packedGroup 6 0x5440c387f1002a1c5433181f304dd09b617d83e3076206541b041d3a40645a20e5c119001a061c0e586631ba648bc13741cb801a1dec0c3805b007a00e43ef82fb00b245a44b1896712d624bc63c882f002a0f240e583c707e636ec6a983711bda40da0e5c2fb03a60a8400e401599ca0bec0a8805b0fe2343c00a4119801a1dec0c3805b007a00e43ef82fb03ea086c0e781cb041a1f0c2998cc70a7e410c19d833d240609b44b1850311a2348c6e98357069604c42df85c309521bf439280c514aa0464520433d8676003402d80390fbe01647d590470a72259c7ff8c79247d0cee006805b1cfd0cc63d180270b790c5e2cb859d144d0c3628e801080c31674030408b80b2332c04542b5810a020c09f41a7834e2872156c53f187e395433080fb22ae421a13dc8db016109961718137038f21d48dc40238352101421a40218042008c186401580b601641198c5d05f61fc437f801504a21b8424a8aa6802b00541df412d8032150c88c844d0ac604b42b4401d8162317417d801d12e217c40a883e122321fb4332828d078a023c00b401d98ba02c46ce904300b608cc17f90f322d201b4312803d00b2061c19987eb0dfe332c00e40b180b602c20a5c14b0061062649f83bc803b0bfc3ef805b21e616a428289a114b20d2481b859d139e2a7c5ce81c715120ad431a85351d8e007447782ad16e2062410341c788ce41147e88a888097012c0e3408b8b52367402c82ff0fbe43cc28f8fab1cee3bbc02c82ff21e636747d58f851ced00c617f87df00b6177487985a9030e0e6446d87eb0fde1dbc02c86ff1a1e0f247ed8d9d006207e417d8d0100da09ec1f98305011639dc665851e81173e141c1808b04760992182c5a91b3a016417f90f314b22a2481b85350a3e0dcc182896519823e140f18a4484f7016417f90f30ffa09ec52c8a891b8e40da13dc05921e6332a018c5a91b3a016417f87df21e60ccc3e584a312ca258c4b38919125e31e418b87990d7a340c5fa878108fa1f2c3ef864d25162c5c33b85b1096206e4768827b0062223a18bd0f307663e520a5c5a900b617740c3880511b61fac4bb87ef162220246108e250dfe343c0fc83c91f6e0eb467283f309f213cc0a590330f320c5c198918511ae022c2b4856b0a660cf4358833a867b0cbc51588ed15090cee2ca82330b5233b417087c51d5a21d44738b6b126226dc1ed8c7a8117022c22a866522310cc602d8b2b00b61694636431780b617740c385f50c6618c41f78c5d007a17842ef85fb0bfa17e417f87eb12ee1fbc5888c210dfe07e41e48fb709e63acc544915f132224145ef836524190c4e1fa8bf71ba242da17fc039156d0bb625884ad1391059626b86410eee05941eb831085d718f47528f2f0eed04ae17d8c3f15d2197c32e8f4101f63fbc1b040a3814604aa111c74b0446201a16ec48105b505462f881508583066427b403d807a2a5a15dc7bd029a150c10786ad20aa120a154c2c1033e146c008428f829a2d7413b418581ca20f2053c3ff104502861e582e3118e231444f88b706220e9485b82a9030a02840ac80a684fb2024581841684eb2a940048a9084df0c04884426d8df61bdc77685151bfd099e0fc8a6c8433192c33f8a79040d07e60fc8a6e83fb245c17f41f980b629ac0fe8a710012299410c8a6704da28e40fc8a230d9e35bc5aa8a6283fb0864533826d147229bc02d8a6b0fe6099c53290c112ca318c0fe896b105e25a465e900b101a419c0fc8a23131209bc2ee897104f209f46618de71b02061c202883707ae2932137c21914de016c53587f304ce2994860896b105e259c63c8a670e5e20341368a390d6a07e45118c391862379a133ca6f0bce29bc02d8a6b043207e40db8274843309b451c8cbb14d61b0c19f828f04de07e4511859f0a7e107c10c8267183e29bc46592370bea3844661865b204a11fc87e8ad6851f09b40fc833105d509f6538826d147207e45118a6115ae412c63e42758eea09b40fc836e84df0cfc65d8a6b04da28e435f81f914460dbc60f859f0a7e17d4133858d246e02cc574426d85d609b4364826f0a0229bc5a58c5d04ea196c4d783b7069909d635e826f1f1e07e45118a630b320cfc29581b10c8a243463c877500b248dc613426d83f2288c1378a630b3240cc7c781b1067e299c537805b14d614ac1ee826d0c8a1ec4004890714e22cd4721426f9e4629ba136cf8f14c62d241ee41f9867e16945d88a4d230a28e43ec83630faa29bc02d8d0b14d60b3c83b858b03c6183453489af0cb60d3c1a6826d1fb607e2136ca4d14c22b5c5d5862e84cf14ac10c8945199d092e3f18875106908de55a90e122e6002454b8fc3051e296c83f8a7d19fe015c3f58e730dfe337470b824b04ce278c11b895f033e021c20d821717d6291a133c53f19e615a420b84651ed64774150424b9f86002454b8b5b1e2a08dc80790fe846f296c55087e7151640fc29a8e2110f215ba02bcfc320fe29f467f919512e20a4402b8b5b154245d45548653046d08e652d82e30fce269488f8e2110ea225441a8b4104ea16f211bcfc316b62a8452d82e300122a5c3f388070e4a1d643cd86af223e25fc87f8a8a80af25c414a828b052246542f88fc320fe33fc1e48009046e423c02b874b08463e2c22b8be0846f105c11acf7f1605015e55483f3232a))))) (q (q (q (ReplayFast.packedGroup 6 0x40038015003a036454488131b9625d454640d98b3e31b400ec001178a1d2c07f8e35100e14fc2cf8a0505720acc77584e313c223a200ac333000200340fe822700b63d12005c1c51345000600e8001011641e40c391d48003022c00e877b0012052c0058015000244341f988130579007604580d9002a04641dc803d00b200740058ce50002052c819823303f2055c35881b3150e00340c384ab14a20b84613893f127a24ec43a892f02fe16dc8d7417f800207e40a581b3001a061c528836505c212ac4c88015150e007408c83b902ae1ac406c803d00b2002c672903304662c844968ad310e623ac39d91af0a7614f42dd83db0b4627440bf83ff107e037451341b3802a04641dc815701b2016400e800b19ca2b420abc14b0016005400081f9151240dc040800d05fe061c85483f30f31036600a8119077200f40058ce50002052c819823303f241c40c3923905c21f140ab8a89123640dc2cc80d882af0054838818724721f1400081f905c204641dc803d00b200740058ce5029608cc38086b112fe2a1a08cc01500b200740058ce50002052c819823303f239fc0ab907118ba061c01e928d247214d417087c5168a04645224157801639fc00a8059003a3394000814b206608cc0fc81571512246c52290370b8a31c42cc80e1001200f47de892882af00540058ce5003a052c00081f921322b4451e401d8016005454e808b00b22a7c0ab8a412026007452a41578296002c542815704ea14d400a8a9d01162a7c38086bd0016052c2618a9f002a01645428001184e24fc5dd9185047d055e005814b0986005454e808b153e1c0402c8a85000240cc11981f908023eac0408d4f12ce28ac5208c79239a1abc613414b811604b40058f44825b3c8c006400b825a002c37f87ed001904b600586ff0456003208cc7011485002e045800a81b3038408c400b803a002c00a8233000207e402c81bf01b2003462e803d02964a345eb81cb0b2e1f4429a81b3127e251c47a8919113e2eec41785dd0bc2340c76a8e6b0aea15c44b687ef0fd61dbc072846708de0f241f183e123b20d0409681571e66074e17084d282af2ecc0ab8363036a207418e82c907fa10ca0e5c03d17ae309c0d940d981b2003c01e40d99f2600040fc80390f9606fc00a8059003a002c1198bd70bf61fdc4b2896b19962464455882f154e268481b82b11f2a29645228769074234a47d7836d12221174230878501b220720dfc1cb037e3e4c87941cb8012317484441bf80162f5c00a801d046600040df81f8836706cc52c41bf807a475440981b3954e2a244198a450a6a1934589400b803a002a0cac59f0a7e012c14385668017002c006416d977614d476a88750c9a28b2005c01518ba00f402d80591e463bbc00088d70d9207e43ea82490b2a052c05f85350016475452c8fa1144102fe5438a89102622bc38086bd070d002e777800103f20b845b58f230d92183c00a8c5d007a016c113868104661f4429a816d01c23b5408c88f70b92219c458830303f619b421e81bf041221ec40c80bf001505b602c82330aa240dc516864d0e021af46648870829717d41f540eb9e5203aa08cc53515ca15d2058ce91146d022e02d800c8097167c888401d830e003200ac9af00190006000800f98ba0032000c00d00021044007927b135e02c2007c00108220bec00a804b003a201c4bb8971135e146c16083e10d3e003a00ec04b029a0054000841105f6038c0458179003a2ddc5b18195078e0adc1108ae92439022e20882fb13fa210c0b6819506c20adc1108ae904e5012e00a82fb02a2003200ec17907e10056000800d0822201c4bb827b135e0a5c3b291071cda34446a34001801a005417d9119003a19740c38119000200f402d804b0ef6052c0ab8bd70fde1fac1e486ff01160c120abc14d0b4a1a5208cceef1f09000600685f10bba052c6ce805b003a012c02c82fb002a446432e877b030e00f401c87df251a14d428f896311a216fc09882b5036600041c2803b018e16940944001801a016c0c3877b003a012c02c814b251a25c413c85dd007200f41cc8119177e00020a5c00d05f6005488c801d0cba012c0a6859f029504661cc8039001a016c0c3877b003a012c02c8f8502320bec00a91190cba05342ca8599251a052e07d8b1d0b1e351c72c4119943e40dc2a38a2c800317ec29a87df0a3e25a444a85bd0b7e32f44b2886101120004320863d02ae3704267805590d21dda00ec00d00aa167c4d7801c80ab42ac0068015029a1dec0c3805b007a00e43ef82fb03de1b3c6de8bbf0232359402a82ad12e218942b2814b017a391c06491330b96004c90283c907e641ac4b28969113e32f474d8c57147a371c50f411985f644640c38665089a02ac00e405587c21c54134829b04c20a7a018ca3d1d222a2200ac2fb001a05443bd818700b600f401c87df002a012c2e78059198e14fc6d68055069240dc54487f7036216644b48cbd0062190202ac05b17ae36cc04540158232003400a8f230706340417e401582320bec00681510ef6061c01c803d0732072c2fd801500aa29020e5c26f245e49f40f94055801a016c54f80590a8e2a7200ac119001a061c3bd8039007a1f7c02d87c703a60054917826f04da0cec0e58a450e5e290c380805484df198c137401592ce31e44b1892f05f6) (q (ReplayFast.packedGroup 6 0x272c1b983cb0362242c489889f18c620bc7ce830f1cb6382c21d81d703ba0fcc1fb82c5048a09c44d681f50d15024e29a87cd0fce3e8c43c864b1c4101e600e83830fae1abc3ec80092502022c2fa83ef00f23f2c0c7406f80da0074940808b001e00040038039208600343f0806f007a179c2a0848902cd01be000800700721f84821808b0bf6059a036c01d2502022c0078a9f14aa204c000800705c60074045800f230a0c5c940899909862a14515876b00de0f2c29583730362242c486891305fe09d4643889f11b231e44178535035a415c03683f30f8a323c1878c271c0219c4054899c80df000400387e1150a28ac8a691ca803b340400e402b91f6052a00ec01d0116003c0008007005629548ea806f00720b0c1fd90ee80df003c00e8116805700ac1f7800f003a045c0458001000e00e43bd9043189e37143a2402b803a022c0078001000e2a145288a3d151204bc08b82fe803b0004003801d00721f843bd808b001e2f5c02780f300de0fbc3e482f1052607a40158e99059e1fec39a852b0b2e26144b3896918f232f43c481610c0e1c1c493406f94a2035451e404f8002003c01c8007009e294451381711479013e000800700721f843bd808b001e0fbc3e482f1052607a41588e990ff6412c510401d9a02013c045800f000200743de87c1029a446c006806f0e7225c40ea828b160d0076027800101360c5c004803d0116003c000800d00de177404983ef0039024e5288a3d150e1834544404f801e36f438c8009007a022c000804f0faa01642ca800d09261d9420b8f15054a02fc2ee801d8a6a022c02c800f003a024c000800707960b8c0458bd70aa2204c4d08aa7148a26ac0f188a1113e2d8441a842b0221024e0008007011601640709037148a06c44d592470c81007651b8a2114b20ce4058400f976a0074096800e806346ec0bf400f8116024c0b68031030e410c000823300720074007915912d232f44b28bbb00b20ee401e8317017e3e0c3b5400f801e367a0c3c00d02da00745c380590062002401e809307122d1c3ec86af0b2a3f3437f818f07de061c1ca8a9e831f01641198a8715120f6c65c8c26830f33941f785351b7d024e00e816d00621dec5c38b47001200f4672805920f21544357832f10262a2448d85351d8d016e004803c803b00340b68031030e07e400e81190ada0054071401d8002001c0c381f905d233840b68c5d007a00c402d8e7f00b208cc01c877b15ae421456685fb18d23d9400e809303fe06dc4838a1f0bba38ea0c3c05b031d059e397904d12ca25a42248cbd0376289a00ec03900022b5c670801d18ce35f2066c1af0781018e03180cd0555052e4ef85df0b810386019894118dd00ce5eb8c270e024902018c031029614fc2cf8b3d16ae059a018c00d00b60384000800715122d2c51e803305fe026c02c814b031e289c01881f9128e0fd4832417f8dc20c8436f403381c22d2c51e800d00b62a2400080070fe60fec01982f30296289c3538c5d198636744618b3507da016432d9118806703840068b4b147a00cc0a58a268067016c54488130002001c5d781f906d60fec5918029059e06ac3f98d15198642d446388c511862e5c45588b7166a34b4798850710462db4446803304be3dda070c00f01c205b6789800c81c3052c07087d103f2052c2b686a7029a4a044c3414b9a020682070c5970ada05fc06b80e11fe60e2a070c17f007a14d42b68001000e07e40708a2d01160d4c5a58a1f0002001c17487e70eea204c38080591a3224fc49e814b02d905fe5a5856d071600f47a888f71162000400381f919c208ba06ad1ef1cc9030606d80d50182202a0bbd06900b1059e0ca831b02af040c3e1414b804e4522097c7c71cca1cbc6e2913a822f045c2618a411456307c0458a9e822f00040038117147a294451385db0796022c5448813151a0b3c8138de70bba232464c87ea822f04bc004803d0f9a14d400080070fce003402d8a45022e2962097c00d0eea39fc004803d10261dd42fb85350b2e3e8c2958dd511e60f742ee8c7903621fac37f8d7e81ef022c7a240e381160124000800714822a7c409852b059e038c0a5815714aa1e5c07b8a2b121624fc1bb8cc30362167432389611bae04bc1fc83fb194631343b5816704ea17e449a415790262904000800707960dc46f38f63109628aa0a5c001118e227c64480f7972e21840718a41011601243cb837f14562e941bb81b10b3a010c40040e381162a7c4098a411cfe000400390d901c60bfc36780f7118e232444f8c7922ba2cdc114872514563bdc40240f7859e00040038db91d1a29541148a2a81c729040fc836b0002001c86c808b153e0b3c40980d91cca3a3452a8a2b0d9e08a206cc001000e1f841748fe4815711cc0d3401d8002001c0fc82e918aa34b46868bee802b0ccc0a5801d0666052c0558015147a1f3c4e591851512204c000800707ea002401e87e705d2289c0d8836d001a0d3c78983c914a212ac64b84350626231c2d9887481570024000853f0b3e007406c8f2301ee06dc0718195181205dc2b085f30156139c314830b0cc23cda07bcf2301ed052e0ab814a823b167c59e89e90712047418c80aa82af022c2cf800d1e4631b208ec59f0a7e1594759811d036d052e199800d023300040fe40ff8f9e2c2200ac2270666) (ReplayFast.packedGroup 6 0xfd40198a271aa606c44658313197a0c5c88e88ae801b007401c8bbb00420bfc004803d07de14d40068031047d00360148eef00420bfc01486c90002001c00e81f907ea00d41b2803911561f446cd81f5001200f429a8bbb001e2eac019800d0faa165406f84670d52092490f40398116003c00a8001000e007401082ff001227ac409803d03f200d41b283cb07ea00a45d580331172231c47e83a51cb6382c4888bf708660b341648917006e27b41f78535231e1c9401c806b1dde46c44be85ed080e096c41b85df0056241423a85088073008417f8001006a001c1e58009007a022c0078015003a27ac409891713da463c39281f907ea231c72d80370a6a1f441b28433059200cc45c90b70272382c5d5803112fa2c6c3e2864b0d62239c49189da806f00545138031a30a00a2010c01d03f200d4000800707960fd400a800f1756022c01988110f961f1401088b912ca0e948358bdd04a226c43928059006e196c09e86fc804300d43e2801d03f21f2c40883650002001c1e583f5002a00cc01c80210bf618140208a271aa6042c0184041802a008400687f31b3a00048ce4021802a022c01c8a89003a07e401a8365001e00045d588ab180607d40038d2d01ae1f141e5889f19ae07740f281d707ea1f2c7b780a3017a008446c8811005200cc50a878d12d6042c1c6882f1c1624445fb8433046239d441b81a3058a21640948125048e117c2ca80410d5e129a01cc035003a07e41b287c50002001c1e5889f07ea22ac3e5800f17563dbc0518021102201e45e5896312d620bc48884d30a6e193c6e44035806a012a019c001000e1f9c3f08032806b00740fc800f002a29440458a590052474402780350071013e0078029002a013a025c00f002a294400e81f90002001c1fa80291756012c17f8009068e013e77780a914a9012e00e800f002a29440458a59005212f401ad0491dde2952014c015001e000400e8bab03f2022c003803500721dec56b8d1500961f8402784ab052603cc1f78bcb06d60b3c0148e9912ce25ac0d5898518f220bc35f88f102be0f3441b8c49137d00d601a808b001e00540008007003a00244f5803d102601744c2915f13a628dc00683bb00b20a9471685dd00d90176045800f002a0004003801d001227ac40981f907ea0f2c02e88f1001a002401e8015147a14d400e81f90fa226040078293090e00d40008bab0116001c1dd82a514861774326824a80bb00d400080070012022c0078015003a27ac4658cbd001a0eec02c928d054a0fbc78f4035806a022c00780150002001c00e800913d6295486c8a4110263da46dc4035801a01bc00e81f90f9e1a040008007001200f43f3808b001e00544f58bab0232245c1a789ed079205f48c78bf30e4a0fd491d8dcb147a121c14989810a6a23b4325805d11ce3a4c0728923040600d441e878a80df007400080070012022c0078015102627aa025c015003a003c00080070ef613ba018c0a117b9005600e80310d0204740008007003a07e4018856d0d02005401c87e10ef61f3c1fa853f0b3e003c5d5808b24760bc441d80d916860f2c3a28b7b116e03cc010895b1d06259465588ab08e211b40524031801e01fc52a812d001e022c52c91d5003a07e4000800707ea14fc91d8f33146e0b3c006806f11e22ff40af83c918ba00f4018865b0f86143c02580cf0e16004c16c80ae8063000400387e7001e022c52c898500b2295c91c8e2d00623a42037c01d03f2022c0008007118e232446188ab18f22cd4748810100dd01fe0078001003a2eac0fc808b000e0f2c1b2807f011a04b40718bd701623dbc05e804a8163204c00e81f90116000400388a1113631e459a8ad302020bfc834805919aa290a025c53f0b3e007400780010596012c2b384650032477488c408d803a07e40458001000e03cc81b8a45032a06c479187c5017a41e4707407f803a022c007822700fe03cc1c78b3c80ff00740fc8001000e0fd440991ef1b7101be0bb82fe80bb192c1e587cf07ea1f9c5ff805d115206bc5bd88e70caa14f42694033807a002417f401d803a00cc06080bf00de003c000800714aa204c1e5807f145606c41b980b11ec62dfc644407f803a022c6de808d0d9d00ce05f806f003a00cc0068f2301c500ce006801d011601fc940877b0072167c000800701aa038402c803d0bf600cc49d8b3507d9038629f859f0cb62ba4427847f087e0d542c740d5801e393c7429080817f01bc045800f0002001c54f903714b24a0452280bf02e200e205fc0c1003901be03780b1825a0072046c383175101be34080f7003901b652b9239011a48f200ec08b001e0074940806d00de0ed45288a5922be165c35b852b015200e4715844921a102a6007808b14b214ac528859722be475400489d307ba06c48c28a2080df01b400e92810116000400382e300de41e48c28c5d007a0c5c40980a8812711cc04940a98002001c3f3808b001e2a2448d9045139e0ac43e680938a6a316a037c06d003a4a041c182270666022c0078001000e01bc0799037234e2a2448d9045062e06c43e6807905fe002401e8f0b034a14d47d183dd11de23cc3eb852115f61abc1588657043101e63f083fb1b8d01be00e91850002001c171806d003a4a041c1800f008e0c5c0378009007a1f5c35780790126289c4c884ab115e))) (q (ReplayFast.packedGroup 6 0x19ec0eb80ed02230f7c17a82a281db01b408881e3147500a62fd80a50bba17843f8857f0f060f24411817d080a06a43a987fd02222d4a00fc20b005614bc14f82ff0bf606b405087dd05361c1438180a50dfe1c9439f80010e821b5c00f811501da00a42e087ab0bba17843fd87f10afe1e0c4b583c90222208c417802281db17ec0d680a50dfe2404468882f1212258c50e8bd300de099c29f8c3f0cba197c04e8159101e1e0c42d88230352062c076859d088217743f8857f0792044421a415981f614fc0aa85e10882165405f81bf018e012478e41158dae0bfc3a0873f0bf606b43ee80a507e6101409488d305f61ddc2f085c111a224242208595009602fc030c53f158603e45608c3e803f028436b829f05fe1d04000873f0e4a082c015852f0bf606b43ee829b0e0a1c0c38080a50262007c1f9840502522d9c469831d00da044444b87770bc206bc1eb815900c216f447e8901113e20bc62b828280c30bec05285330a6a210461f806f036a06cc90e401f82620bfc2fd81ad014a1bfc00f87fb12ca258c4b4896b10c2227c4688cbd105e01842bf85dd12e2110403380d1017d0186052806d0222244408a87e90f0606c444c88230872060c03082d0822301b41b1811106e206ec05441158bf6000c48887830f0a208c42081150045007e09882ff0bf606b43d587ad01ee045c29f82fb187e197432f80fb017602f408180c700da01ac05f8373003e2dec4688f6f022b3a3c2de401f83620dcc42f88c5022a046c4888183003d00ae14f82ff0bf606b405087dd0e0a1c0c05283fb0056258c29887fd0f561eb439f87410db21b5c15680db874a0eac4a682aa80570a7c17f83fb073217ec10580a10fba1c14381864d014a1bfc45b88d1055e00ac36d82b104b616fc06d83a507920ada12dc5dd0b6a1fc41e483a880570a7c17f83fb0bf606b405280a10e061c1415787fd12ca24bc46888b70fba1934372802b04b617840a583a3073e0aa2157c8d1116e17ec3ee873f0e821b6436b82af0bc21e0c411813700521ee41d542b7804e06b417f85fb01421f741fd88b7056236dc13387fd12d232f446883990b7e036c1d283cb00da054c15ac06b017e31ca158c7b90b760eaa015c6e50b7a096c29d802a855f1f7439f87410dae170409b813512490ab645d8895168200a43c182ab826e208a05cc8d1116e2d0409a80b885531c0c38287850f0619341d283a70db6096412d813711f62104411845d08d21112152c48104d50a7e14d820b0dfe230402b87ea81b714bc1778020816f105c3b280db016d0a6e0508701011502d617e80b506b90a5e06d8ec110163b7c5cc80108517177c1454293877a26743a382af12a5057e0af89bb18450a4613e91f914090a2e2f08904850f14ac3228def019909ee133836b015109d6070806f04ce14bc0b3853521e909c632f821b0c2109be363821505b909b64aa8c651e8d000e172800283b7204c0ed41a5834a03da135c5a90c55005e2d4801684c316a4264414f8b52053a12fc5a90c4900f62ec803c84a7174c01e424b8baa00f20a4c1490079050e0a1803c828f051c01e42498bce00f2123c4bb007908fe30d803c8473185c01e4237898e00f211ac4bf007908ce2a0803c8463197400c847f057d05fe408892682c71f8c0bf40038006058a0edc59d03b508ae2cb83dc845320446e342239a0619d2110cfcf22b10616073818481e3032c0784209823235d2011c811004508163e7820483ff053443e41fd804e302a012c02508bd02263ef808880cf019c44341fb8a7e0aea016c301005907e63308368834b15240d241f38cba40120f7c7e30e7507a63e28e5e837f0e040df41cf8f3e0cc20a8c30102a1072e49c80e0838b1d4c0dd41bf81f20d0c2a582151fba0d7c3df80cb08fe4014154859283771b1c4da8b6508a61efc07841b781f20e041ae41b38f7e197c10e865d01f60d82000c0011c6d06b600082368357000411c40578002015a0d2c001073506860009126832b000488f418f8002278a0c3c001128505be000816e82f300043aa4177800209aa0adc00102b505b6000895882cf000470b413d80021c6a09dc00121c104be0008770825b00041c84129800238ba08ec00105a50466000907a822f000486341118002424a080c001211503de000908281e7000485f40e3800242ca070c00111fd037e000903e81b300044ab40d5800231fa05fc0011ab902c60008be4815f00041cb40a98002291a052c001134902860008aa8811b00041c9408b80022aba03fc0010b4d01be0008a8a80db000452d406b800228c202ec0010d99016600086d280ab000455e404f939a211a025c00120b901060a6807d04a609da01cc055027500260008ab50e1a1fb473980390e1a088c3a5800902f20fa4148828b046a3e2c3308be11f4d00e638682230e9640a43f68e09066e2b3a01bc001154100d60008c5914d900ce0008a8b186a296a018c2e705d900a63ef85c2804300044d28a7d155204e409a82ec803b00042fd87df021245cc3df87bd0ff61ff43d6908b0cb6197c32e818101f626d46828a7d169e0f2c46390b3113e04c48cd8310802b0bec0e78cc506c1003e1748ee5045d00363599116800f384c6134001801a0004084803680030034045800f002a0004003801d00420bfc00489eb102600f401a83cb03f2) (q (ReplayFast.packedGroup 6 0x1bda0c5d1211f8e01f20c3c143030e264c0a44187846e198437a41838cbe32fa0bbc80d180904fe037818f009635ac32241338a56022a091c6450b5e0e9a090c1771bf9024e0c7806f0096024a05bc0b7052d03162258ce6811f14fc6f940838792020a027c7ad0f721ecc037818f009e15d2041c7f10415002e041800b011d01ee11f8239002101e603581bf0151001610580a1053e0a6c38287030dfe001411982490fe2021402f80790ad23a14129803d033247ca03cc2ff0a5e0fec0d680a1006e2b744b5882f12c622dc00083c904661f7408980f50ac601e412585f500f616842c1806b196a2d3c3598363006a01b418f80c480f70bfc018806e80f305d429783c90fba04c482f8e9714220e9c079819704ce0b7c191835a80bf0bfc29783fb04921fc41e48233035a02843ee807b02ea044c07a85630242092c098905f1d2e065c02f806f00a2258c4b588b7105e03cc068807880bf16842c98e4708fe017a090c52f079206b417f85f50a2604843a98627002216842c1858100d6048c10480352225048e4c6821d1c9626d41a8835d020602ba090c175017a0bfc29783fb079206b411f819d033e01bc07b805112ca25ac44f882f00f203440908123032a303417880390d8e2f8a03cc3c900d601e465a806d06c600d418f835a8227094c887803c81eb33c466f9163049501ee17f852f07f609243f883c9046606b405085690aca3a14129803d026206640b587531d2e01ec07a80f7022e16842c0806b01c626d41bb80a881eb0924119803d0262061c29783fb0fba021c089826712c625ac80b88b7105e03cc7f9811f05ae01ac1b18cb4810f0924119803d030e04c47d68112810b09243f883c9046606b417f80a10afe3edc1f1801f00d600ac037818f01ee00c403a85690aca3a142318253007a3bec6c2814702921d4c5fd8107025a1b1c10782da80eb0bfc05e8073187e04a401c8b59022501ce32f865d018d00e6036826703420b847b74031814200dc000848f230100ae1248233035a0bfc3ee864d014a16840fb85631d0a118c1298187018e08e411f8011053a00a401b8b9f1a4a1acc641896b173a04a40d0882f01da10d2014c65f21f9007e03681ad05fe042401583f3080a100c094802912ca227c01c80f7003e0402014c249046602840398031006e00a4692407385f60284037918100ea00da01cc2fb00da0dcc0ca82490466227c6318f9d007201bc0398075987e197c32e8149243a021c1254073806e00041e1403984660294018803700021acc4758b91086226b2018cc3f0256197c0d9865d0472052409f402b80da0dcc0d88109049208cc05082ff0fba08a46a9917b00de231c4618037113e2cd400f87fb005317d40c3824b09ca391c0bc401f822e01dc4cb808504de02a2002c1ad0416028414f82ff05361c1438186ff0bf600ac297801f000a100c3fe896912d632f4417803900e600c4466829d00220bfc2fd84030ffa258c4688039039e25ac417892f12ca227c29780a10fba19340358029022a15fc1ef82f5054625c4144808e805301ac14e8011039e14bc05080a505f60f640ac80f500da00a41b183711bd60d7c054806f041a14d444e813e80630bfc2fd81ad08061ff44b188d1039e25ac4178969197a24bc4b28c63113e14bc3ee864d014a021403a806b02660bec0ac806d00520d8c1b880a9038a00dc1e186b300de23ac0fa81b68053227c32680031222203c3c2886f108200c4014415985f60f7c53b413380d60bfc47c81150afe0f7c17a82a305ee3c2208ac2670bf6029403681a11b6a000c48888410f0901d60d688cc80e70bfc20180f70202045c03b8085090209bc64180a900d60b1c746403985fe17ec20187fd12d620bc4b1892f11a2259429780a10fba02942ee85e10fe215fc4078785079201b40ca886f1aa601ac01c80f70202045c03b853f0b42120456140398bc2193401485b117ce00c60188874805301c437282571082052c0f88874800b007c105802b0a5e0a7c17f85fb035a02843ee87050e06193405286ff005213e425780770fee25944b1889f125e1b9401c85dd0bc21fc42bf880f0fd20f24036819510aa224c12e800505ca06e4187831506e6030a01cc0a10fba17ec3fb896311a212bc03980a50b7a170403a853d035e00e203bc0f70202045c29f8c3f07b2197432f81b300ed01d605085fb0fba14847f04029803e00ac297829f05fe17ec0d6820b01421c143818701014a1bfc0148037020234944b4896b197a20bc03084410fba17ec69280a501da3f844b28c6300e903b60d781a9124901d635984911721018605285dd0bc21fc42bf87e90f060f240368899104610140d48023086e0dc41684029841600ac297829f05fe17ec0d680a10fba0a6c38287030e02193405286ff005203b403a83f302520bec03084411212241c4688b350fee1eac07b85bf0a7e04c461f83c71dba197c0d9827280c3165402580bf05f6018203ac1af05fe17ec0d680a50ffa25944b1896912d624644688cbd105e073c22086430b2a045403a8899092e127405f867b03ae044403683d703c6476a08ac2ff0bf605f4099818b0b7e035c299853500de1634152858e81db1bfc01485fb014a1fa43c18899104605f420281a90ea61ff44b2896312d225ac48c88d1197a20bc0e784410c86167424b849d00d6) (ReplayFast.packedGroup 6 0x1cac02e83c907be2b3c0ad852f099a0fd403381fd038d019e09b8135104624144a786ef0f11017600980d11f861fc402e87bd0f8205340ec82a30032070c02c88e280bb15a402e84f30dd6111c03480d51f21009e29a87e3014a309c47a893f127a178448c8bbb125e25b463d8163004e14bc33b81d70221008e00b82ff1f86022c02d826700d606c4011806f031e14d47b0402380d606c400b82ff1f86022c050805b0fc6099c005802300ce0f241ef843502b614bc46288cb017e22dc65e852b0246325a033c53f002e0bfc0358fc30116028402d87e3000a1fc409e819d00921c9402e87c305ea44846ac847f00ce44a402c4067940a365c75e880a80bb3d3c081856880931f8c613893d128a24bc65e81db18f500d6045813d017e14ac69c8c26804714fc00b82ff1f863114050805b0fc6099c1f983f50a5e0f7c17a857f077e1f0c14680691f2e04f4081819c802f005c0c0808b0142099c20081191e62258c497896b105e25a465e8d4f01524a14254800502ce002c01187ef049225c40ed806b01a205ea011c401014a0f241ef8435004614bc0d78163010d005e05087dd04ce10040b38fc50bba09244b88bd30bf6258c46881cf002e01bc04085351ebe01ac2df815b01a204c403340179f8a09242fd85dd04ce2f4c4b188d1039e259448c80050142005c80c901f08b6049c054401784ce3f141248bd312d232f42fd85dd0569004e29f9020801706b401a82f306c6004c06b800b1ace054c14a80170c7e0d7200bc00b01a200d40a98d67052a25c40fb806f07ce2b3c0ac81090026035c179833306c60c1c113806303ce0de42b488b308c6215c04e80bb01d205f40a7810480170d8c01a806b06ee02a403180fd12e20bcc00b832b0aca0f7c297800b00b6047403f4017802e00d40358377015203f46bb4017802e0f7c1938363006a01ac1bb80a90026035c7f980fd05e6337406b835b15fe011c02e824e802f00d40358377015203f420e401185e6018c3e1400b86ee02a417f83fb002e01bc0058010802f0bfc01a801301ae0ddc0548ff3006e043c0558104802700d417983630026016c7e1813d0116005c05480fd12e2018c3e1804901a2407c08f856900de012c06f803708b614d46a44049806a004c00b80a91f8604f402d82f306c6011c02480b7023a01748f1807d1aca02843f1819c809300d41798363002e02a403187c30c923f0c09e805b00de0c5c29a804903ea3cf406c404986c600d402482f301fa25c41ae835903363b8c03f827680c714fc0a681d90093083417e40179f86022c09e805b006a0bcc1b1822706ee012402c806b1ace03440a98063052a07b408e8971039209c403787c301be00dc29a84730c96005c2b585951de215dc11688f30a5634d200bc5530859004e01a82f306c60224037853f00161f0c00880a905ae262c1bb80f900d50046124853f006a0bcc1b1901f008e1fbc1ef8acf002215a40e08e8508c603ec129835d042201ea008c2f3064e044c0b4824700f9002e29f803505e60d8c08e80d301a201ac0238377015203f44b8801107be2c5469783290026062c76d800b002d03f61f2914280230bfc29783fb006a0474068806b06ee02a406982f306c6004419480130316075c05080050bf6071407e81bb06b23fb42108d91056607cc1268101006e088400086af12ca11f41e841bb83ea06ec06c41c585e63fcc1ae803703ea06ee3598c1a802300d408e80d100d60ddc054853f05fe0bcc1b18acf064e06ec2fd816900fa00447f9835d006e07d43598c1b1aca0282008c0a905fe0bcc07e81c506b23fac0fa80d900221acc60d81f9014107161ab90ed084105a61068169047506ee179855f08c60a3c4ee820d02d30d74122819b0566108208ec53f05e60d8c857832b052a0f7c56783e712e207dc2b2856900d6118c1bb80a90382277407d9035029e02ea044c2ff006a0d8c2b68105009615b4179808910a60fcc1fd852f07be05646508f0906560ca44cd81690ce61ffc7f98013000104162b68363020a0344035837701520344119824900fe04747428113007a414c27a857e820b08cc124803505e60d8c082832a806b0d8c01a80d104f6407c0ec81bb0096095c4b885691d0a04ec133806f0a5e07c41fa823705fe07144298107007908de0f8803504f6407c03781d90276034412b89710ad2116c070804b031e016c7e18da7011604f44798bbb18f22f3c4858c77047e00da09dcfc3027507c601a827b03b2034412b89710ad207c456784632242035c1b1832d03ce02ec09883c9203e012c0c781bb04ce01bc0ad852f035a0cd40e282ff00b63f0c3f3808b027a0e9c11b88ba83e300d413d80d103e1095e1f2817a847f14ac02d8d570c8a177421785690dfe00147428544846f14ac46e8cbd1aae19142ee81a30ad2049422d8cd2838b0d8c01a81bb0a5e1f841b18035037609ec0ec901f01a2099c0c78bc112c622dc29781c503e305ec6bb41c587922b3c50885ef026215a42319121065a079c05d41bb87be39f20dcc0a3018506de2fe8822814f0ff4053419d81160284002803700d61c9c613893d128a24bc65e81db1af103fe174808b014200dc1fa872701fd014e3f186d5000a029436f80530dc1065e12482330bea065a0ccc5e3101e240a0cbc7eb0fde0a64129824b161a46aa058c6490162)))) (q (q (ReplayFast.packedGroup 6 0xfec03683cb0fbe045c1048267004608f44b2896312d62e2445580b9105e027c0dc8e0b01d5009e10a80148027395c04c87c280230004006800b032a092400885f5002602fc03580a500da14bc1b981b107962d3c46388cb113e32f41e98cd703ca009a00ac65b03e6405a009c24903ee023c742811280030bfc4d78001001a002c0ca80050142059c00981090b4200ac61f8dfd158603e428b845304d600541ec8f40805701b43ef81a104ce04a45e982e112ca259c4b5889f105e09fc08a8461095a14942ef84e0802700042fd816701420014005806d001a065405f806b06e606c401a8775007230fc015896512d225ac48c8861197a20bc6f786410c8a31042ee8013023602f42b4845b1e9e19f404181e51aa6100c030402b987e0bec2fd80a1000a1f7c29680370cba197c01580fb1a8e09ac018826f006500e60d883730bf602943ef811704ce04a45e982e117120374085896512d225ac1ea889f115632f44178c4102ca10e46998814806b00140c08034806701ac03680af01520d743608043202a07d448f888b205500c63fd87f707e606041ad826f015d00ae61f812b0cba103420780fb1fee164a000c2ff001a002c124801100f626bc11c85f5032a02940368077000a02840b3800112ca25a448c8861197a00ac05f803100d500ae005806d0492023c22d87ef0cfa0f247db81e5099a00aa018c37303621914009811b017a39e42b4802708b6079433e4013893e12646b9400181421f743fb87fb00020fcc0098128804f190426b8198802706cc61f40118082092c12985a11c8e3a140bc400d85fe0044006805d01ee002c0ca87df00261c34036806f0a5e063c17183cb07f6313c7af896315c602c2009c011001a002c01f40118026004417f4013849239cc02e40118492003402e80f700163f3c009807f00da01bc297818f07960fec627803112c6017c45b839d01e6033c0988026801b0174006801105fe25c413491950492002c0ca87df00da01bc0c780b10a6a36d413382fb15d2350c00fc03707e62212008c2ff001a05442f785f10492177402580f7001606543ef806d00de059c0c78535006236d413382fb187e19747b5809d0022159c03f8109007602ec09885bf11fa23445dd88751212258c60a91e1009d0046031806b002206c41f98b308023391c22a8344801b017402580f700160654008870d0fe20f247db83e3003e0bfc036806f031e1f7c29a8039017a15a422d8e850e9200dc7d188850066192c5de800d012623bc2028403037a081c184916a807301bc29a87df031e002c036804b00460ccc17d8ae9006e3e8c442864b177a003404988ef080a100c0de820716f60dc462b40238072099c23d889a803f08d401e8187028e0642008c05d0016065417f806d00de02840b3818f00621f74008825f0a6a36d413382fb187e197432f801f0aca15a403f8e851ed63d3c01d84eb0fe202ec1d881450ea601a200fcc3f0cbe197417d80a10fba018c8b680c9015a01ac1ce808304520fcc1b0821d2439004617f806f0062063c0b380a1001601b402e800501ee0654033839d0fde020c7db84cd003e021403581e500ea15942b4845b1d0a008c7da867d04a606340a381491b0a24548838bfb002101a617d8c3f0cbe3d0401d8361043a1a841864011966a041c0968069192a004468f40698d8e083c35540678286008c2b48563019e01fa02ec04b01ee0bfc039805d0bba01a202ec073027a0bfc02580f700ce0d3c3f586ff0e16055402e817502d615a474282a7014a022c037852f07f6313c29581a712ce25a46ee8c79197a177c1de407385fe03dc4d78067827a019a034c08b0a5e063c0ae4067811602840c78176807f065417f806d00de14bc0b382e3012900b6119806f01160654016803f006e11cc136403f827a08cc0a6803f12ca2eec30587c10a66022c38c821b00b20e046aa8fdd081e035c50c857b08ce123420580ef014100fe30587df0a3e480c0c0402d829a006403782330c161f7c3e087bd01160c5c01f80370e32086c02c80b5048600b40ea80050142059c0c082510dc23b3c623406380e630fa02ec17502d615a4742803c808308cc7438252804f008c2b4400b8276002a009c23300261592011c03d19e2092a009c233022603d42b140118fba44b2005cf130026001400585dd12e20f948a18153015201ac7e1808b17ae0782005c0050142004c179800b01a20df40fb806f1f86022c3908037023e1f0c00880590e31002e7e1808b00d6004c179800b0fde0f7c5678fcf00460bfc02d813d033a02dc0c7807f183e0a3c0548f3f06f6018a011c52f0792022c0c08cb511862cd41f685fb032d005e29f8fe680273c4c00b82ff1f86001405080130bba25c40b9802301a2095c04580a9059e2f5c02d826700b2308c49f894518c632f484a8d57006e01bc79f85a104620102011c06b002625c413c81730bba005c17f8fc30116028402d87e3000a099c052800b027a06742958e3b009220b44858909121a1cb439582cf123222dc46880a903d6008c0ad852f07ea325c01383cf0bfa101c482846109c1009e395872d0fc6073c6b9846101b6019c36e85c080470bd40ab8efe8027005c17f8fc302ce0014050800b188a008c02d801300de14d40c780e11f86022c3f18267014a04f4025852b0e4200dc01387250e5a) (q (ReplayFast.packedGroup 6 0x54450889b15de24cc45a816301e61cac3be81390446208a00ac6810a5e0f2c171819506220c3c05e81dd005207dc71f80150bde00ae7b580c480530284297826707ea1f9c052819500de063c07082750a6a06ac05186370bfd007e340800b000201b4001852f07960b8c0ca8b7916f622dc468892f13560c3c05481d703ca077400f80c101b2085c01381670049009e060805b0fce1d6c32d84c11402004c3e0814d03f60754812825109b9009602d806f0a6a063c5a0808b014a001405080230d7a0082011c0710e5a058a010c0a116821f9c0528021027242dc131814a8043028400287e7014a014c17682230e560aac2e1401f801600040368195000614bc17183cb16f60c3c0ee81e5135602a445b805b0fce029413383f501e60e9412880210116007c32481670c9e19a4335875b11f61bf42ef852909522132010c95f0ea200343638b8b140a0b543c9401f916e002c000806d000614bc1e5805b0fce0b8c13383f5074a03cc04d852f026a04e409b892f014a0014050802104b2014c41b872b104600943c185df1099007609a813907ea0f2c29d85b90b6623ec0e985291cb639ec6c040199056364a00ace3f1df207da008cae90cb61d6c02d81d1039a3e2c37e80650a220982006cb5b108a257a001c003029a14fc3de80011a96002c036805b027a012c00680a500de022c0c78015006e1d6c0088ea716310046500875b041e0164352400d800614fc02580011a9604f4005806d00b60034052806f0116063c00a8036801b000c29f804b0002352c09e814d001601b402d8195021a0294037808b031e001405081670a561f8c30680a9041e003403580110032242c49f8def0c8a308c613872b019900663e085330f7a016c5dd88751ea234ec17080d708ce3ea4133401181c2072c914400d8a5614fc037853300b606c4451804904ce1c9420881fb1015000e4d78002800f25e457e8204800700046a5813d011602940018399001601b402d8195000a02840b387e30c1a02a40068037033a1c9c0908c27000e0684133812f127e24f463c81e503ba0b8443888ab125e210410286e1111e0972006c0011a96022c005806d014218340548167000a04f40018195002202fc00640118b4201343b3821303e600a487e80c703fe0be4112400d802201b430680a90a56029402d804700d602340d880490e4a1cac57b800d123a2de465e893d1c76191461185fd0515003602d80490e561cb40d8852b001a19dc1d081d70032243463c8c23058a091412782130d3a1a5c502859301660a8200cc0190c8a1e0c0db40198bc23002008c2fb016d000e0008d4b001601b402d87f3032a04f402580a500de022c0c7852b0a6a005401b810d003200443d387af0fc6028457481410606099c21e801d0c8a04fc451890b121a244c07280e71232227c5dd8c79105e00342b8921708de05b43a382810005007602d87e30142196c3ad86e912e205041338ae9060639540378d4b034606c40358795003a3a9c22386f50e5215a200ec65b0eb6280406a86a503ea087c1208ca901ae04942af80cf0122116200cc06d06c606841b880d9012d005629a852b1f4611cc3258325045623bc45385df16f21ccc39881e901d900460c78d4b01161a04086801105f6050461f84110142197c32e860d243a453c06c83608023016c03785351a96022c05280e104ce0b84008890b121a244c4558bbb10ea2f9c63c882f1e6a369c2b88e6b01ca11bc41c882502da029c699815e80230b84340805b0a6a352c045852b014a1fcc6f78d5702c219142ee81a90362004436a8ae9060610f400c846f002a22b44558c79118e0a4a00cc5350a5634ec62d88f318f22f3c25084a50cce0114611401585c2016c29a846708de28040fa8d450cda029c21380e510722d7c0e9401182c20294002816710ea062462d400d8e0e3062000c00b0002003417f853f009603dc66382330a6606543ef80a500da01bc29783fb05e20f2c29881a7110a258c4b3896908de00dc45b80b918f232f40ef90b71bde1b1c09b817f0115003617f8001029a006429f80f7046614cc00587df00da01bc006836303420dc401680a9047603c400f400d800214fc037800b00da05340a881b5009603dc6638233032a003470d802c801b02943ef812904ce014442981a705c203944b2896912d611ac44f8cbd105e207413f8def12221e12000c2ff000200340058195002201b4297801506c606841b88373015201ac0df85a1158603e46fd8101006e119c28b826b0a621acc325819f12ca26cc1af4015801601b429782e3079615b401180150b2a02fc56180f91bf6145c1358193033e3fc405e831111362cd42988101034a34440634015801615b4011852f00da00ac080801512ca25ac44f882f13562d3c03c4015801614bc2b68023005604043d485fb07f601b43fe8725002a0014050803117d606ec35780a903e62d940c186ab037e032c07d848100d60d8400e819f04d500562978027002a196c054821d02e2004c641806a80631ea42fd852f07f60b8c1e580a5000a02845f580a9037e01ac07181b1169e04dc46388cb11a6246444f8cbd07420592015c3330bf60fec03682e30fbe366411e853105e201ac4b2896912d6168456181bf113e318c65e882f08ce00dc13f8def1c161acc3258b9d00060862011c5fb0a5e) (ReplayFast.packedGroup 5 0xdc325800b000201b4001852f00b61f9c0ca8005014230ec39380a9001e04840ce400f806e0b8c3f380a500de063c06f8535003621dc43a88c5112a24c47058b4102c5001e00680370016000403680030a5e0f2c02d81950342099c09783f5002601540458011000e01bc29f850f001e22a4462822f1aa6035c0358b4d0b4200bc242400f8a5e0fd432583cb05c61f9c0528b7916f622dc47381e9061e03cc0ee801c800f00dc133852f05c6001c1fa812f0c960f2c3f380a50a6a33dc0b790f511ce003c13288c31136080c491818501ca24441888b91018621444e040138016192c036852f05c6016c0ca88c100ae33fc3f58cdd002614fc00b802b0ad1004e3f380928023028400283f5006e192c1e582e3014a015404580ff000e1c9c1018011118a248c49e8e0b0866244427d8e01120900463f388b7125e239c0f78018801b002c000806d000614bc1e5805b032a1a04006836303420dc406080a901b201bc0c782170a6a022c09e804b00221d6c32d84c1004e280445c846700262eec2b987c11d010046295800502ce0044484893d085e1912008c0a1000a02945bc88b711a224bc33b83a11682008c0ee8020801b0004001852f001601b400f888311522314477800d0c921ea40b386510c9e00243ad808b00220304260801503c636e485e83f303ea4094500850b006500560c7806f0d02016c06c8a0108ce012c69d40118a5e01b41e58009011600b434080a504ce143c478822f19f21064072809d00de14fc008400d803e2314000800b00da000c29783cb002a00245ad88c1000a0fcc02b8d530fd601ac66e81f7001a085c5f580a8802b002c000806d000614bc00f88c51c1624f44848883079606540458015018200b401488a1113622d446780250eb6196c2608031004e02a46dc90bd07e607d48128a0120aa39b4019c0130f820d82013c65b0eb6030403682e3042a009c50089511d4e1bf2018c6810a5e0b8c0eb81e301520364013402592662bbc04583cb000a028401281e5059a095414240258142001402d806f0a6a063c5a087e7014a009420386e2805314bc1e5808b005a03040c78e0b0d020b8c052805b13560c3c05480d903ae079409980290eb6196c01384c114022d9445c80130d5e2464228804b09060bac27c8814805b0fdc757402985c60f2c18781e50116382c09986bd014200140c7808b014a00a43c4877f08521cac145864280530284002818f011602942198911106e1dfc025872b050d0056005800100da000c297801f118a382c47788a90796016c13383f511e22fdc6a98433122201ac04d82c9059a14bc13383f507961f9c05280050142))) (q (ReplayFast.packedGroup 3 0xe8426a8782801f001c00680370c96002c000806d000614bc1e582e300b61f9c052819500aa022c007837106e602a4035812100de063c06f853511ce21dc43a8871124624f444a88b915de2d0400a81e900220fdc53c8733040203cc23b8e0111f50046325853511ce248c008400f8116003402a80070016000403680030a5e016c0ca800f19de004a00ac7e7026e46fa009c0370c960f2c17187e7014a01bc0c780df0a6a239c43b8871118a248c44a8aef1c1600b45a081e9002320dc008870713761e0c40a89c108f22e42008c64b10ee2254473893d12463b2c27d87890516241426885bc801f022c0068055000e) (q (ReplayFast.packedGroup 1 0x3c004827d0522230400280a10bea01bc06f80570a6a1fac473887510e20e7402588ef121222e44988aef02aa34ec304801502c61cf434188231d96) (ReplayFast.packedGroup 0 0x82c0d6800b032a000402d806d0006029429787e705c6003401b864b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1600 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h36 h48 h50 h60 h62 h100 h106 h114 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u42 := (R u106 Z2117 106)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3237,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z911,Z3996,Z911,Z911⟩,(R u32 Z1541 32),(R u48 Z2388 48)⟩,⟨⟨(R u71 Z310 71),Z3508,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4089,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1789,Z2594⟩,⟨⟨Z522,Z3741,Z522,Z522⟩,(R u121 Z1260 121),(R u7 Z1974 7),(R u50 Z2754 50)⟩,⟨⟨(R u7 Z694 7),Z3905,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1409,Z2201,Z2881⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3325,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z947,Z4016,Z947,Z947⟩,(R Z1584 u96 96),Z2425⟩,⟨⟨(R u1 Z373 1),Z3568,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),(R Z4155 u60 60),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u36 Z1820 36),Z2636⟩,⟨⟨Z568,Z3784,Z568,Z568⟩,Z1306,(R u48 (R u36 Z2016 36) 48),(R Z2804 u114 114)⟩,⟨⟨Z735,Z3931,Z735,Z735⟩,Z1442,(R u106 Z2253 106),(R u57 Z2916 57)⟩⟩,⟨⟨⟨Z141,Z3382,Z141,Z141⟩,⟨Z987,Z4042,Z987,Z987⟩,(R u1 Z1649 1),(R u48 Z2458 48)⟩,⟨⟨Z433,Z3613,Z433,Z433⟩,(R u71 Z1156 71),Z1889,(R u50 (R u36 Z2663 36) 50)⟩,⟨⟨Z612,Z3829,Z612,Z612⟩,Z1347,(R u121 (R u106 Z2096 106) 121),Z2821⟩,⟨⟨Z814,Z3948,Z814,Z814⟩,(R Z1477 u125 125),Z2300,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3434,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1032,Z4063,Z1032,Z1032⟩,(R u50 (R u36 Z1705 36) 50),(R u121 Z2531 121)⟩,⟨⟨Z484,Z3663,Z484,Z484⟩,(R u57 Z1220 57),Z1926,Z2722⟩,⟨⟨(R u6 Z648 6),Z3881,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1374 u123 123),(R u106 Z2161 106),Z2846⟩,⟨⟨(R u50 Z858 50),(R Z3974 u60 60),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1516,(R u48 Z2333 48),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z4004,Z921,Z921⟩,Z1549,Z2393⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3514,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z4128,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1797 u100 100),Z2616⟩,⟨⟨Z527,Z3759,Z527,Z527⟩,Z1277,Z1979,(R u50 Z2766 50)⟩,⟨⟨(R u7 Z706 7),Z3909,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1416,Z2214,Z2885⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3333,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z4023,Z952,Z952⟩,(R u32 Z1595 32),(R Z2431 u112 112)⟩,⟨⟨Z391,Z3574,Z391,Z391⟩,⟨(R u7 Z1126 7),(R Z4159 u60 60),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1852,(R Z2644 u123 123)⟩,⟨⟨Z576,Z3791,Z576,Z576⟩,(R Z1317 u122 122),(R u48 Z2025 48),Z2808⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z3935 u62 62),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1452,Z2276,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3388,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1000,(R Z4046 u62 62),Z1000,Z1000⟩,(R u65 Z1673 65),Z2488⟩,⟨⟨(R u106 Z454 106),Z3617,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u32 Z1172 32),(R Z1900 u69 69),Z2682⟩,⟨⟨Z625,Z3833,Z625,Z625⟩,Z1351,(R u121 Z2104 121),Z2833⟩,⟨⟨(R u65 Z828 65),Z3952,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1481,Z2306,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3441,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1039,Z4072,Z1039,Z1039⟩,(R u36 Z1747 36),(R u50 Z2548 50)⟩,⟨⟨Z495,Z3675,Z495,Z495⟩,(R u57 Z1229 57),(R u70 Z1941 70),Z2729⟩,⟨⟨(R u70 Z664 70),Z3885,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1378,(R (R u106 Z2168 106) u122 122),Z2853⟩,⟨⟨Z876,Z3978,Z876,Z876⟩,(R Z1528 u96 96),(R u106 Z2362 106),Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u48 (R u32 Z3274 32) 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z929,Z4008,Z929,Z929⟩,Z1573,Z2398⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3522,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z4134,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u36 Z1804 36),Z2620⟩,⟨⟨Z542,Z3763,Z542,Z542⟩,Z1292,(R u71 Z1997 71),Z2783⟩,⟨⟨(R u71 Z720 71),Z3919,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1423 u96 96),(R Z2221 u123 123),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3341,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z970,(R Z4029 u60 60),Z970,Z970⟩,(R u32 Z1608 32),(R u48 Z2438 48)⟩,⟨⟨(R u65 Z405 65),Z3579,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),(R Z4163 u62 62),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1869,(R u50 Z2648 50)⟩,⟨⟨Z580,Z3805,Z580,Z580⟩,(R Z1321 u122 122),(R (R Z2063 u100 100) u112 112),Z2812⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3940,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1457,Z2281,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3413,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1004,Z4053,Z1004,Z1004⟩,(R u65 Z1681 65),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u106 Z463 106),Z3625,(R u106 Z463 106),(R u106 Z463 106)⟩,Z1186,(R u6 Z1912 6),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨(R Z631 u69 69),Z3840,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1359,(R u106 Z2144 106),Z2837⟩,⟨⟨(R u65 Z835 65),Z3962,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1486,Z2317,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3460,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4076,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u36 Z1752 36),(R u50 Z2560 50)⟩,⟨⟨Z503,Z3719,Z503,Z503⟩,(R u57 Z1235 57),(R u70 Z1949 70),Z2738⟩,⟨⟨(R u70 Z673 70),Z3897,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1386 32),Z2191,Z2857⟩,⟨⟨(R Z896 u114 114),Z3982,(R Z896 u114 114),(R Z896 u114 114)⟩,(R Z1533 u96 96),(R u106 Z2374 106),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3319,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,(R Z4012 u62 62),Z937,Z937⟩,Z1579,Z2420⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3550,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),(R Z4138 u62 62),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u36 Z1812 36),Z2626⟩,⟨⟨Z552,Z3778,Z552,Z552⟩,Z1296,(R u71 Z2003 71),Z2794⟩,⟨⟨(R u71 Z727 71),Z3927,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,(R u48 Z2230 48),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z4033,Z977,Z977⟩,(R u32 Z1612 32),(R u48 Z2449 48)⟩,⟨⟨(R u65 Z412 65),Z3593,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1150 71),(R Z4167 u62 62),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1881,Z2654⟩,⟨⟨Z599,Z3825,Z599,Z599⟩,Z1343,(R u57 Z2080 57),Z2817⟩,⟨⟨(R u1 Z798 1),Z3944,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1466,Z2289,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3424,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1019,Z4059,Z1019,Z1019⟩,Z1687,(R u57 Z2506 57)⟩,⟨⟨Z477,Z3654,Z477,Z477⟩,(R Z1210 u96 96),(R u6 Z1921 6),Z2704⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1370 u123 123),(R u106 Z2152 106),Z2841⟩,⟨⟨Z846,Z3970,Z846,Z846⟩,(R Z1506 u62 62),(R Z2327 u125 125),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3486,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z4085,Z1057,Z1057⟩,Z1763,(R u50 Z2564 50)⟩,⟨⟨Z510,Z3733,Z510,Z510⟩,(R u121 Z1252 121),Z1958,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3901,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1399 u60 60),Z2195,Z2862⟩,⟨⟨Z902,Z3986,Z902,Z902⟩,(R u32 Z1537 32),(R u48 Z2384 48),Z3233⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3257,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,Z3997,Z913,Z913⟩,(R u32 Z1543 32),(R u48 Z2389 48)⟩,⟨⟨(R u71 Z311 71),Z3509,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z4123,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1794 u100 100),Z2600⟩,⟨⟨Z524,Z3746,Z524,Z524⟩,(R u121 Z1261 121),(R u7 Z1976 7),(R u50 Z2759 50)⟩,⟨⟨(R u7 Z697 7),Z3906,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1410,Z2203,Z2882⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3327,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z949,Z4017,Z949,Z949⟩,(R Z1585 u96 96),Z2427⟩,⟨⟨(R u1 Z376 1),Z3569,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1118 7),(R Z4156 u62 62),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u36 Z1823 36),Z2639⟩,⟨⟨Z569,Z3786,Z569,Z569⟩,Z1307,(R u48 Z2019 48),(R Z2805 u114 114)⟩,⟨⟨Z739,Z3932,Z739,Z739⟩,Z1445,Z2259,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3384,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z992,Z4043,Z992,Z992⟩,(R u1 Z1653 1),(R u48 Z2459 48)⟩,⟨⟨(R Z443 u42 42),Z3614,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1158,Z1890,(R u36 Z2666 36)⟩,⟨⟨Z616,Z3830,Z616,Z616⟩,Z1348,(R u121 (R u106 Z2098 106) 121),Z2823⟩,⟨⟨(R u65 Z821 65),Z3949,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1478 u125 125),Z2302,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3436,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z4067,Z1034,Z1034⟩,(R u106 Z1724 106),(R u121 Z2532 121)⟩,⟨⟨Z487,Z3665,Z487,Z487⟩,(R u57 Z1223 57),(R u70 Z1935 70),Z2725⟩,⟨⟨(R u6 Z650 6),Z3882,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R (R u106 Z2164 106) u122 122),Z2847⟩,⟨⟨(R u50 Z860 50),(R Z3975 u62 62),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1517,(R (R Z2354 u42 42) u62 62),(R u57 Z3122 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3263 u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,Z4005,Z924,Z924⟩,Z1550,Z2394⟩,⟨⟨Z315,Z3515,Z315,Z315⟩,⟨(R u70 Z1091 70),(R Z4129 u60 60),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u36 Z1800 36),Z2617⟩,⟨⟨Z528,Z3760,Z528,Z528⟩,Z1286,(R u71 Z1991 71),(R Z2777 u62 62)⟩,⟨⟨Z709,Z3910,Z709,Z709⟩,Z1417,(R Z2217 u123 123),Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3335,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z957,Z4026,Z957,Z957⟩,(R u32 Z1596 32),(R Z2432 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3575,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),(R Z4160 u62 62),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1854,(R Z2645 u123 123)⟩,⟨⟨Z577,Z3792,Z577,Z577⟩,(R Z1318 u122 122),(R u48 (R u36 Z2028 36) 48),Z2809⟩,⟨⟨(R u32 Z751 32),(R Z3936 u62 62),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1454,Z2278,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3390,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1001,Z4047,Z1001,Z1001⟩,(R u65 Z1675 65),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u106 Z457 106),Z3618,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u32 Z1174 32),(R Z1901 u69 69),Z2691⟩,⟨⟨(R Z627 u69 69),Z3835,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1353,(R u121 Z2106 121),Z2834⟩,⟨⟨(R u65 Z830 65),Z3959,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1482 32),Z2307,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3443,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,Z4073,Z1041,Z1041⟩,(R u36 Z1748 36),(R u50 Z2551 50)⟩,⟨⟨Z496,Z3683,Z496,Z496⟩,(R u57 Z1231 57),(R u70 Z1944 70),Z2730⟩,⟨⟨(R u70 Z667 70),Z3886,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1380 32),(R (R u106 Z2169 106) u122 122),Z2854⟩,⟨⟨Z882,Z3979,Z882,Z882⟩,(R Z1529 u96 96),Z2363,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u48 (R u32 Z3284 32) 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z931,(R Z4009 u60 60),Z931,Z931⟩,Z1575,Z2399⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3524,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z4135,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u36 Z1805 36),Z2621⟩,⟨⟨Z548,Z3764,Z548,Z548⟩,Z1293,(R u71 Z1999 71),Z2787⟩,⟨⟨(R u71 Z721 71),Z3920,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1424 u96 96),(R Z2222 u123 123),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3353,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R Z4030 u62 62),Z973,Z973⟩,(R u32 Z1609 32),(R u48 Z2439 48)⟩,⟨⟨(R u65 Z408 65),Z3581,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1144 71),Z4164,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1874 u5 5),(R u50 (R u36 Z2650 36) 50)⟩,⟨⟨Z584,Z3806,Z584,Z584⟩,Z1322,Z2064,Z2813⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3941,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1459,Z2283,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3415,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1011,Z4054,Z1011,Z1011⟩,(R u65 Z1682 65),(R u57 Z2499 57)⟩,⟨⟨(R u106 Z466 106),Z3651,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1190,(R u6 Z1915 6),(R (R Z2699 u100 100) u114 114)⟩,⟨⟨(R Z632 u69 69),Z3841,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1360,(R u106 Z2145 106),Z2838⟩,⟨⟨(R u65 Z837 65),Z3967,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1487,(R Z2323 u125 125),Z3098⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3462,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1053 u69 69),Z4080,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u36 Z1754 36),(R u50 Z2561 50)⟩,⟨⟨Z504,Z3721,Z504,Z504⟩,(R u121 Z1246 121),(R u70 Z1950 70),Z2745⟩,⟨⟨(R u70 Z674 70),Z3898,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1387 32),Z2192,Z2858⟩,⟨⟨(R Z897 u114 114),Z3983,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1534,(R Z2379 u112 112),Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3320,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z939,Z4013,Z939,Z939⟩,(R Z1581 u96 96),Z2421⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3563,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z4139,Z1105,Z1105⟩,(R u36 Z1814 36),Z2627⟩,⟨⟨Z553,Z3780,Z553,Z553⟩,Z1298,(R u71 Z2004 71),(R Z2800 u114 114)⟩,⟨⟨(R u71 Z729 71),Z3928,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1430,(R u36 Z2232 36),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,Z4034,Z979,Z979⟩,(R u32 Z1613 32),(R u48 Z2450 48)⟩,⟨⟨Z417,Z3595,Z417,Z417⟩,(R u71 Z1152 71),Z1883,(R u36 Z2657 36)⟩,⟨⟨(R Z601 u5 5),Z3826,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1344,(R u57 Z2081 57),Z2818⟩,⟨⟨(R u1 Z804 1),Z3945,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,Z2294,(R u57 Z2929 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3427,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1022,(R Z4060 u60 60),Z1022,Z1022⟩,Z1693,(R u121 Z2525 121)⟩,⟨⟨Z478,Z3656,Z478,Z478⟩,(R Z1213 u96 96),(R u6 Z1923 6),Z2710⟩,⟨⟨(R u6 Z641 6),Z3868,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1371 u123 123),(R u106 Z2154 106),Z2843⟩,⟨⟨(R u50 Z849 50),Z3971,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1512,(R Z2328 u125 125),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3500,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1060 6),Z4086,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1772,(R u50 Z2565 50)⟩,⟨⟨Z516,Z3735,Z516,Z516⟩,(R u121 Z1255 121),(R u7 Z1965 7),(R Z2751 u125 125)⟩,⟨⟨Z682,Z3902,Z682,Z682⟩,Z1403,Z2196,Z2863⟩,⟨⟨Z903,Z3987,Z903,Z903⟩,(R u32 Z1538 32),(R u48 Z2385 48),Z3234⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z3998,Z916,Z916⟩,(R u32 Z1544 32),(R u48 Z2390 48)⟩,⟨⟨(R u71 Z312 71),Z3510,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1079,Z4126,Z1079,Z1079⟩,(R Z1795 u100 100),Z2613⟩,⟨⟨Z525,Z3756,Z525,Z525⟩,Z1263,(R u7 Z1977 7),(R u50 Z2760 50)⟩,⟨⟨(R u7 Z701 7),Z3907,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1411,Z2207,Z2883⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3328,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,Z4018,Z950,Z950⟩,(R u32 Z1589 32),(R Z2429 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3570,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4157,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u36 Z1824 36),(R Z2641 u123 123)⟩,⟨⟨Z574,Z3787,Z574,Z574⟩,Z1309,(R u48 (R u36 Z2022 36) 48),Z2806⟩,⟨⟨(R u32 Z745 32),(R Z3933 u60 60),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1450,(R u106 Z2265 106),(R u57 Z2918 57)⟩⟩,⟨⟨⟨Z162,Z3385,Z162,Z162⟩,⟨Z998,Z4044,Z998,Z998⟩,Z1661,(R u48 Z2460 48)⟩,⟨⟨(R Z446 u42 42),Z3615,(R Z446 u42 42),(R Z446 u42 42)⟩,Z1163,Z1892,Z2678⟩,⟨⟨Z618,Z3831,Z618,Z618⟩,Z1349,(R u121 (R u106 Z2100 106) 121),Z2824⟩,⟨⟨(R u65 Z824 65),Z3950,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1479 u125 125),Z2303,(R u57 (R u50 Z2955 50) 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3437,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z4068,Z1035,Z1035⟩,(R (R Z1742 u100 100) u114 114),(R Z2537 u114 114)⟩,⟨⟨Z490,Z3670,Z490,Z490⟩,(R u57 Z1225 57),(R u70 Z1938 70),Z2726⟩,⟨⟨(R u6 Z651 6),Z3883,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1376 32),(R (R u106 Z2166 106) u122 122),Z2849⟩,⟨⟨(R u50 Z863 50),(R Z3976 u62 62),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1525,(R u106 Z2360 106),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u48 Z3272 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z4006,Z926,Z926⟩,Z1571,Z2395⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3519,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),(R Z4130 u62 62),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u36 Z1801 36),Z2618⟩,⟨⟨Z529,Z3761,Z529,Z529⟩,Z1290,(R u71 Z1993 71),Z2781⟩,⟨⟨(R u71 Z714 71),Z3911,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R Z2219 u123 123),Z2889⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3337,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z959,Z4027,Z959,Z959⟩,(R u32 Z1600 32),(R Z2433 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3577,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z4161,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1860,(R Z2646 u123 123)⟩,⟨⟨Z578,Z3801,Z578,Z578⟩,(R Z1319 u122 122),(R (R Z2059 u100 100) u112 112),Z2810⟩,⟨⟨(R u48 Z752 48),Z3937,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1455,Z2279,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3408,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1002,Z4048,Z1002,Z1002⟩,(R u65 Z1676 65),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z459,Z3619,Z459,Z459⟩,(R u32 Z1178 32),Z1905,(R (R Z2694 u100 100) u114 114)⟩,⟨⟨(R Z628 u69 69),Z3837,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1354,(R u121 Z2107 121),Z2835⟩,⟨⟨(R u65 Z832 65),Z3960,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1483 32),Z2311,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3445,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,(R Z4074 u60 60),Z1045,Z1045⟩,(R u36 Z1749 36),(R u50 Z2557 50)⟩,⟨⟨Z498,Z3716,Z498,Z498⟩,(R u57 Z1232 57),(R u70 Z1946 70),Z2732⟩,⟨⟨(R u70 Z668 70),Z3895,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1381 32),Z2170,Z2855⟩,⟨⟨(R Z894 u114 114),Z3980,(R Z894 u114 114),(R Z894 u114 114)⟩,(R Z1530 u96 96),Z2365,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z933,(R Z4010 u60 60),Z933,Z933⟩,Z1576,Z2401⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3531,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z4136,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u36 Z1806 36),Z2623⟩,⟨⟨Z550,Z3775,Z550,Z550⟩,Z1294,(R u71 Z2000 71),Z2788⟩,⟨⟨(R u71 Z723 71),Z3921,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1426 u96 96),Z2223,Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3372,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z975,Z4031,Z975,Z975⟩,(R u32 Z1610 32),(R u48 Z2446 48)⟩,⟨⟨(R u65 Z409 65),Z3589,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1146 71),(R (R Z4165 u60 60) u62 62),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1875 u5 5),(R u50 Z2651 50)⟩,⟨⟨Z590,Z3810,Z590,Z590⟩,Z1328,(R u57 Z2076 57),Z2814⟩,⟨⟨Z792,Z3942,Z792,Z792⟩,Z1460,Z2285,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3417,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1013,Z4057,Z1013,Z1013⟩,(R u65 Z1684 65),(R u57 Z2502 57)⟩,⟨⟨Z468,Z3652,Z468,Z468⟩,Z1196,(R u6 Z1918 6),Z2700⟩,⟨⟨Z633,Z3854,Z633,Z633⟩,Z1362,(R u106 Z2147 106),Z2839⟩,⟨⟨Z840,Z3968,Z840,Z840⟩,(R u32 Z1492 32),(R Z2325 u125 125),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3467,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1054 u69 69),Z4081,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1757,(R u50 Z2562 50)⟩,⟨⟨Z506,Z3722,Z506,Z506⟩,(R u121 Z1249 121),(R u70 Z1951 70),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3899,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,Z2193,Z2859⟩,⟨⟨Z898,Z3984,Z898,Z898⟩,(R u32 Z1535 32),Z2382,Z3228⟩⟩⟩,⟨⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨Z942,Z4014,Z942,Z942⟩,(R Z1582 u96 96),Z2422⟩,⟨⟨Z368,Z3564,Z368,Z368⟩,⟨Z1110,Z4153,Z1110,Z1110⟩,(R u36 Z1816 36),Z2630⟩,⟨⟨Z556,Z3782,Z556,Z556⟩,Z1300,Z2005,(R Z2801 u114 114)⟩,⟨⟨(R u71 Z730 71),Z3929,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1431,(R u48 (R u36 Z2241 36) 48),(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3378,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,Z4038,Z981,Z981⟩,Z1640,(R u48 Z2456 48)⟩,⟨⟨Z421,Z3599,Z421,Z421⟩,(R u71 Z1153 71),Z1884,(R u50 (R u36 Z2659 36) 50)⟩,⟨⟨(R Z602 u5 5),Z3827,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1345,(R u57 Z2083 57),Z2819⟩,⟨⟨(R u1 Z806 1),Z3946,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1471,Z2297,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3432,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1025 u5 5),(R Z4061 u62 62),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u50 (R u36 Z1696 36) 50),(R u121 Z2528 121)⟩,⟨⟨Z480,Z3658,Z480,Z480⟩,(R Z1214 u96 96),(R u6 Z1924 6),Z2716⟩,⟨⟨(R u6 Z644 6),Z3875,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1372 u123 123),(R u106 Z2156 106),Z2844⟩,⟨⟨(R u50 Z854 50),Z3972,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1513,Z2329,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3501,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1063 6),(R Z4087 u60 60),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1783,(R u50 Z2566 50)⟩,⟨⟨Z519,Z3737,Z519,Z519⟩,(R u121 Z1257 121),(R u7 Z1971 7),(R Z2752 u125 125)⟩,⟨⟨Z686,Z3903,Z686,Z686⟩,Z1404,Z2197,Z2866⟩,⟨⟨Z905,Z3988,Z905,Z905⟩,(R u32 Z1539 32),(R u48 Z2386 48),Z3235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,Z4003,Z919,Z919⟩,Z1547,(R u48 Z2392 48)⟩,⟨⟨(R u71 Z313 71),Z3512,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z4127,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1796 u100 100),Z2615⟩,⟨⟨Z526,Z3758,Z526,Z526⟩,Z1269,(R u7 Z1978 7),(R u50 Z2765 50)⟩,⟨⟨(R u7 Z703 7),Z3908,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,Z2209,Z2884⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3331,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z4022,Z951,Z951⟩,(R u32 Z1590 32),(R Z2430 u112 112)⟩,⟨⟨(R u1 Z383 1),Z3572,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1122 7),Z4158,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u36 Z1825 36),(R Z2642 u123 123)⟩,⟨⟨Z575,Z3789,Z575,Z575⟩,Z1312,(R u36 Z2023 36),Z2807⟩,⟨⟨(R u48 Z746 48),(R Z3934 u60 60),(R u48 Z746 48),(R u48 Z746 48)⟩,Z1451,(R (R Z2274 u100 100) u112 112),(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3386,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z999,(R Z4045 u60 60),Z999,Z999⟩,(R u65 Z1670 65),(R u48 Z2461 48)⟩,⟨⟨(R u106 Z451 106),Z3616,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u32 Z1168 32),Z1895,Z2680⟩,⟨⟨Z622,Z3832,Z622,Z622⟩,Z1350,(R u121 Z2102 121),Z2832⟩,⟨⟨(R u65 Z826 65),Z3951,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1480 u125 125),Z2304,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3439,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,Z4071,Z1037,Z1037⟩,Z1746,(R u50 Z2547 50)⟩,⟨⟨Z493,Z3672,Z493,Z493⟩,(R u57 Z1226 57),(R u70 Z1940 70),Z2727⟩,⟨⟨(R u6 Z653 6),Z3884,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1377,(R (R u106 Z2167 106) u122 122),Z2850⟩,⟨⟨Z873,Z3977,Z873,Z873⟩,Z1526,(R u106 Z2361 106),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z3273 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z4007,Z928,Z928⟩,Z1572,Z2396⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3521,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z4131,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u36 Z1803 36),Z2619⟩,⟨⟨Z537,Z3762,Z537,Z537⟩,Z1291,(R u71 Z1994 71),Z2782⟩,⟨⟨(R u71 Z717 71),Z3912,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1422 u96 96),(R Z2220 u123 123),Z2897⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨Z963,Z4028,Z963,Z963⟩,(R u32 Z1604 32),(R u48 Z2436 48)⟩,⟨⟨(R u65 Z402 65),Z3578,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1130 7),(R Z4162 u60 60),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1866,Z2647⟩,⟨⟨Z579,Z3803,Z579,Z579⟩,(R Z1320 u122 122),(R (R Z2062 u100 100) u112 112),Z2811⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3938,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1456,Z2280,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3412,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1003,Z4049,Z1003,Z1003⟩,(R u65 Z1679 65),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u106 Z460 106),Z3620,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u32 Z1181 32),(R u6 Z1909 6),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨(R Z630 u69 69),Z3839,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1356,(R u121 Z2109 121),Z2836⟩,⟨⟨(R u65 Z834 65),Z3961,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1484 32),Z2313,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3446,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,(R Z4075 u62 62),Z1048,Z1048⟩,(R u36 Z1751 36),(R u50 Z2559 50)⟩,⟨⟨Z500,Z3718,Z500,Z500⟩,(R u57 Z1234 57),(R u70 Z1947 70),Z2733⟩,⟨⟨(R u70 Z670 70),Z3896,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1383,Z2181,Z2856⟩,⟨⟨(R Z895 u114 114),Z3981,(R Z895 u114 114),(R Z895 u114 114)⟩,(R Z1531 u96 96),(R u106 Z2372 106),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z4011 u62 62),Z935,Z935⟩,Z1578,Z2419⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3545,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),(R Z4137 u60 60),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u36 Z1810 36),Z2624⟩,⟨⟨Z551,Z3776,Z551,Z551⟩,Z1295,(R u71 Z2002 71),Z2793⟩,⟨⟨(R u71 Z726 71),Z3922,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1427 u96 96),(R u48 (R u36 Z2228 36) 48),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z4032,Z976,Z976⟩,(R u32 Z1611 32),(R u48 Z2448 48)⟩,⟨⟨(R u65 Z411 65),Z3591,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1148 71),(R Z4166 u60 60),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1880,(R u36 Z2653 36)⟩,⟨⟨Z596,Z3823,Z596,Z596⟩,Z1339,(R u57 Z2078 57),Z2815⟩,⟨⟨(R u1 Z795 1),Z3943,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1465,Z2287,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3422,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1017,Z4058,Z1017,Z1017⟩,(R u65 Z1685 65),(R u57 Z2503 57)⟩,⟨⟨Z474,Z3653,Z474,Z474⟩,Z1202,(R u6 Z1920 6),Z2703⟩,⟨⟨(R u6 Z635 6),Z3861,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1365,(R u106 Z2150 106),Z2840⟩,⟨⟨Z845,Z3969,Z845,Z845⟩,(R u32 Z1493 32),(R Z2326 u125 125),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3483,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1056 u69 69),Z4084,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1760,(R u50 Z2563 50)⟩,⟨⟨Z507,Z3724,Z507,Z507⟩,(R u121 Z1251 121),Z1952,(R Z2748 u125 125)⟩,⟨⟨(R u70 Z677 70),Z3900,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1392 32),Z2194,Z2861⟩,⟨⟨Z900,Z3985,Z900,Z900⟩,(R u32 Z1536 32),(R u48 Z2383 48),Z3232⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3323,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z945,Z4015,Z945,Z945⟩,(R Z1583 u96 96),Z2424⟩,⟨⟨(R u1 Z370 1),Z3566,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1113 7),Z4154,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u36 Z1818 36),Z2633⟩,⟨⟨Z563,Z3783,Z563,Z563⟩,Z1301,Z2011,(R Z2802 u114 114)⟩,⟨⟨(R u71 Z732 71),Z3930,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1436,(R u106 Z2252 106),(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,Z4039,Z986,Z986⟩,(R u1 Z1644 1),(R u48 Z2457 48)⟩,⟨⟨Z424,Z3602,Z424,Z424⟩,(R u71 Z1155 71),Z1886,(R u50 Z2660 50)⟩,⟨⟨Z610,Z3828,Z610,Z610⟩,Z1346,(R u121 (R u106 Z2093 106) 121),Z2820⟩,⟨⟨(R u1 Z808 1),Z3947,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1476 u125 125),Z2299,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3433,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1027 u5 5),Z4062,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u50 Z1699 50),(R u121 Z2529 121)⟩,⟨⟨Z481,Z3660,Z481,Z481⟩,Z1216,(R u6 Z1925 6),Z2721⟩,⟨⟨(R u6 Z647 6),Z3880,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1373 u123 123),(R u106 Z2158 106),Z2845⟩,⟨⟨Z856,(R Z3973 u60 60),Z856,Z856⟩,Z1514,(R u48 Z2331 48),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3505,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),(R Z4088 u62 62),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1786,(R u50 Z2567 50)⟩,⟨⟨Z521,Z3739,Z521,Z521⟩,(R u121 Z1258 121),(R u7 Z1973 7),Z2753⟩,⟨⟨(R u7 Z691 7),Z3904,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1405,Z2200,Z2880⟩,⟨⟨Z907,Z3995,Z907,Z907⟩,(R u32 Z1540 32),(R u48 Z2387 48),Z3236⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
