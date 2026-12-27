import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 62129856946225) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 3506535) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 14967070923)) (node (node (lf 99516339658901) (lf 1720444884026638398) (lf 99516339658901) (lf 99516339658901)) (node (lf 3020251173) (lf 98967321215016) (lf 3020251173) (lf 3020251173)) (lf 44535120453641) (lf 105785658228184424664121374)) (node (node (lf 50031738724379) (lf 3211543) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840787) (lf 2080894) (lf 3959840787) (lf 3959840787)) (lf 15906480331) (lf 1603340847750594596)) (node (node (lf 8191210140627843104918) (lf 3547567) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 833265998702641304) (lf 1794195) (lf 68726792478765))) (node (node (node (lf 13423149193) (lf 141303419347121) (lf 13423149193) (lf 13423149193)) (node (lf 10920724719606218145828) (lf 3482023) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 13624713411) (lf 68725987057749)) (node (node (lf 10256632915856673923090) (lf 141304224751857) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 15906250925) (lf 102266661453876) (lf 15906250925) (lf 15906250925)) (lf 119310502109321) (lf 9371954918371161194702)) (node (node (lf 837756402579759250) (lf 3277089) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 131955623329876) (lf 103915996881045) (lf 103915996881045)) (lf 6375989319) (lf 196819964149798)) (node (node (lf 2885984291) (lf 3244363) (lf 2885984291) (lf 2885984291)) (lf 11584834533905444192282) (lf 1761367) (lf 130307900350669))) (node (node (node (lf 13825851550) (lf 141303956185305) (lf 13825851550) (lf 13825851550)) (node (lf 101716705222793) (lf 3187075) (lf 101716705222793) (lf 101716705222793)) (lf 112713432342723) (lf 139103053766813)) (node (node (lf 13745439023113) (lf 3326211) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702699) (lf 116560447045686) (lf 11879702699) (lf 11879702699)) (lf 58829979639883) (lf 141302345490653)) (node (node (lf 10805813403) (lf 3244331) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835849238) (lf 136354072559706) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 62127843434569) (lf 1080992018976014504)) (node (node (lf 55528357404707) (lf 3424599) (lf 55528357404707) (lf 55528357404707)) (lf 68723570810925) (lf 136904298930391) (lf 9298240007367613317292))) (node (node (node (lf 29138736029715) (lf 1711436585126035516) (lf 29138736029715) (lf 29138736029715)) (node (lf 10994736874783114616866) (lf 92369177608216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4899528771) (lf 53332690034767)) (node (node (lf 88520954912905) (lf 3293453) (lf 88520954912905) (lf 88520954912905)) (node (lf 1369155862660497452) (lf 125356808634426) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 1053962173263995074) (lf 9445746397716005126304)) (node (node (lf 2080595991) (lf 3424567) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136297) (lf 138554169589866) (lf 66524279136297) (lf 66524279136297)) (lf 132505178579145) (lf 130307900137643)) (node (node (lf 125906229469349) (lf 3375457) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 8265118743802991411352) (lf 8523735087)))) (node (node (node (node (lf 1335443) (lf 1657386792661942320) (lf 1335443) (lf 1335443)) (node (lf 100066833784994) (lf 3441003) (lf 100066833784994) (lf 100066833784994)) (lf 1144019321196298398) (lf 999920078253801626)) (node (node (lf 954848893111279762) (lf 140203773386943) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4094042157) (lf 109962437656616) (lf 4094042157) (lf 4094042157)) (lf 1477224663142137864) (lf 123710025195679)) (node (node (lf 10404224882845128286226) (lf 3375385) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638579221) (lf 123158724870216) (lf 31339638579221) (lf 31339638579221)) (lf 14832738501) (lf 130307766132933)) (node (node (lf 1297054836638056472) (lf 3227973) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1531963) (lf 186923151433796) (lf 68727060930637))) (node (node (node (lf 147339658756124) (lf 8892402629997261095088) (lf 147339658756124) (lf 147339658756124)) (node (lf 97318121824421) (lf 3424627) (lf 97318121824421) (lf 97318121824421)) (lf 1663171) (lf 68725718556749)) (node (node (lf 100615985504407) (lf 1157564759124410608) (lf 100615985504407) (lf 100615985504407)) (node (lf 8707709976289488486564) (lf 117659824472116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107132035209) (lf 9371954918370892693662)) (node (node (lf 1286173) (lf 3227941) (lf 1286173) (lf 1286173)) (node (lf 103366241058964) (lf 119861129461846) (lf 103366241058964) (lf 103366241058964)) (lf 14027448519) (lf 136905372803301)) (node (node (lf 3422871587) (lf 3178833) (lf 3422871587) (lf 3422871587)) (lf 105015911211163) (lf 188022327394326) (lf 139104396091621))) (node (node (node (lf 3422724115) (lf 140754200363224) (lf 3422724115) (lf 3422724115)) (node (lf 8560081976655523119240) (lf 3416479) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377182403) (lf 139103322218701)) (node (node (lf 10330428900450345598984) (lf 3482023) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11745452199) (lf 125356540198966) (lf 11745452199) (lf 11745452199)) (lf 12175328519692063703115) (lf 141302345490641)) (node (node (lf 10805813397) (lf 3211569) (lf 10805813397) (lf 10805813397)) (node (lf 101717107859607) (lf 128657893703776) (lf 101717107859607) (lf 101717107859607)) (lf 62128917192781) (lf 61030211084387)) (node (node (lf 55528894308389) (lf 3359067) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 136903762043033) (lf 62129856929839))) (node (node (node (lf 29139004497941) (lf 139104127525053) (lf 29139004497941) (lf 29139004497941)) (node (lf 102815948431523) (lf 1245208) (lf 102815948431523) (lf 102815948431523)) (lf 5839052867) (lf 69825498701911)) (node (node (lf 119307280490633) (lf 3244303) (lf 119307280490633) (lf 119307280490633)) (node (lf 97318457409704) (lf 138550948364346) (lf 97318457409704) (lf 97318457409704)) (lf 5167996997) (lf 7181475939)) (node (node (lf 6375596055) (lf 3359035) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119897) (lf 139654083887216) (lf 66524279119897) (lf 66524279119897)) (lf 1080978823360118984) (lf 1071986469458493610)) (node (node (lf 1026919682631049378) (lf 3490145) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823216705583) (lf 52233044189259) (lf 132507192090799)))) (node (node (node (node (lf 1122313) (lf 132507192107217) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 3309933) (lf 26940786663461) (lf 26940786663461)) (lf 4765294659) (lf 68725987057755)) (node (node (lf 30238247673875) (lf 1153061708313116862) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315365933) (lf 123156577386536) (lf 7315365933) (lf 7315365933)) (lf 114912455614601) (lf 140202833862863)) (node (node (lf 120407194837147) (lf 3522841) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782372) (lf 136352864600136) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1695823) (lf 129757943210180)) (node (node (lf 123705863954585) (lf 3342663) (lf 123705863954585) (lf 123705863954585)) (lf 33539064487979) (lf 1531274456545656852) (lf 110016382146554406048989228))) (node (node (node (lf 13691617436) (lf 811059) (lf 13691617436) (lf 13691617436)) (node (lf 101716705222823) (lf 3252619) (lf 101716705222823) (lf 101716705222823)) (lf 46734412128323) (lf 123709890978005)) (node (node (lf 118209782145171) (lf 1157563659344281824) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228259887) (lf 128654940913716) (lf 4228259887) (lf 4228259887)) (lf 8560262138234951729288) (lf 53332555735073)) (node (node (lf 6241361947) (lf 3326247) (lf 6241361947) (lf 6241361947)) (node (lf 31339772698647) (lf 131955757547606) (lf 31339772698647) (lf 31339772698647)) (lf 14966972619) (lf 136904835899561)) (node (node (lf 11208532131) (lf 3375445) (lf 11208532131) (lf 11208532131)) (lf 103366643761306) (lf 14564384967) (lf 139104396091565))) (node (node (node (lf 10109040946669330530323) (lf 1153058409375531192) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 1400875) (lf 3539325) (lf 1400875) (lf 1400875)) (lf 125908377247941) (lf 9298167940976811344076)) (node (node (lf 101715094462613) (lf 3178761) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040452263) (lf 138550679928886) (lf 16040452263) (lf 16040452263)) (lf 129206375243971) (lf 141302345474257)) (node (node (lf 14832345237) (lf 3375413) (lf 14832345237) (lf 14832345237)) (node (lf 101167352037526) (lf 139653010145376) (lf 101167352037526) (lf 101167352037526)) (lf 12396716473473078771788) (lf 61030076801099)) (node (node (lf 95119098552483) (lf 3195229) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 136903762026697) (lf 69826572574799))) (node (node (node (lf 10182836931263069331474) (lf 139104060407996) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 129204361715875) (lf 119856968712216) (lf 129204361715875) (lf 129204361715875)) (lf 118210990497987) (lf 52232909938767)) (node (node (lf 7969714099905612644488) (lf 3391763) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691421747) (lf 1753174) (lf 3691421747) (lf 3691421747)) (lf 6241787981) (lf 811075)) (node (node (lf 12819112095) (lf 3178813) (lf 12819112095) (lf 12819112095)) (lf 136901614297269) (lf 1761493) (lf 62129722712165)) (node (node (lf 30239724216359) (lf 3424613) (lf 30239724216359) (lf 30239724216359)) (lf 11732412989545260630046) (lf 12765570287955624935450) (lf 140203773485231)))) (node (node (node (node (lf 145140367032329) (lf 132507192074417) (lf 145140367032329) (lf 145140367032329)) (node (lf 31338833174537) (lf 3375473) (lf 31338833174537) (lf 31338833174537)) (lf 6644359235) (lf 51133398294557)) (node (node (lf 47832447000599) (lf 141304359002337) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992683) (lf 136350717116456) (lf 12684992683) (lf 12684992683)) (lf 119311039013061) (lf 140202699612367)) (node (node (lf 102815008776339) (lf 3277083) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608667668) (lf 119860995244116) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449747535) (lf 1062977070777794724)) (node (node (lf 123156108132504) (lf 3457353) (lf 123156108132504) (lf 123156108132504)) (lf 11584834534455804051498) (lf 14832803989) (lf 139104396091627))) (node (node (node (lf 148439304618014) (lf 25233924152) (lf 148439304618014) (lf 148439304618014)) (node (lf 128104984289445) (lf 3449251) (lf 128104984289445) (lf 128104984289445)) (lf 55531042054213) (lf 121510733455565)) (node (node (lf 963870386017198226) (lf 3219847) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 7449468971) (lf 139650057355316) (lf 7449468971) (lf 7449468971)) (lf 50032947060803) (lf 1585320401457250336)) (node (node (lf 4093878293) (lf 3457321) (lf 4093878293) (lf 4093878293)) (node (lf 34638307581975) (lf 123159932829786) (lf 34638307581975) (lf 34638307581975)) (lf 16040845519) (lf 132506789159081)) (node (node (lf 1351717) (lf 3490133) (lf 1351717) (lf 1351717)) (lf 33539064504349) (lf 999917878962077846) (lf 9298240007368016167084))) (node (node (node (lf 10403111059) (lf 208915598770236) (lf 10403111059) (lf 10403111059)) (node (lf 58827026554915) (lf 3441023) (lf 58827026554915) (lf 58827026554915)) (lf 1026937276964839618) (lf 9298154428528259072156)) (node (node (lf 119307817394327) (lf 3178765) (lf 119307817394327) (lf 119307817394327)) (node (lf 26941189365801) (lf 116560715481146) (lf 26941189365801) (lf 26941189365801)) (lf 129207314800843) (lf 141302345375905)) (node (node (lf 2214846491) (lf 3506485) (lf 2214846491) (lf 2214846491)) (node (lf 31339772813353) (lf 138553766936676) (lf 31339772813353) (lf 31339772813353)) (lf 123709085573321) (lf 13355929156955920744490)) (node (node (lf 125905692565667) (lf 3211615) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022429913260) (lf 123709622395033) (lf 7449960495))) (node (node (node (lf 99516071190675) (lf 210015244632158) (lf 99516071190675) (lf 99516071190675)) (node (lf 1053937981860438178) (lf 131951596797976) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117661570228418) (lf 69825364451359)) (node (node (lf 7969822190145161560200) (lf 3195157) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959873587) (lf 1917034) (lf 3959873587) (lf 3959873587)) (lf 7315628109) (lf 1876069)) (node (node (lf 14966579355) (lf 3211583) (lf 14966579355) (lf 14966579355)) (lf 101716973658265) (lf 1794263) (lf 68726792478821)) (node (node (lf 3691307043) (lf 3359079) (lf 3691307043) (lf 3691307043)) (lf 105015911309471) (lf 122610379350171) (lf 1144046262788145326))))) (node (node (node (node (node (lf 548883) (lf 1657386792662171728) (lf 548883) (lf 548883)) (node (lf 100617059377319) (lf 3539303) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 14967070875)) (node (node (lf 117108525703317) (lf 141304358887647) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094009387) (lf 100066832859176) (lf 4094009387) (lf 4094009387)) (lf 1477224663142154308) (lf 123710025195735)) (node (node (lf 32437673615379) (lf 3227927) (lf 32437673615379) (lf 32437673615379)) (node (lf 92484965266054652776169490) (lf 116561655005256) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14027432133) (lf 1603336999258325028)) (node (node (lf 1318945) (lf 3490115) (lf 1318945) (lf 1318945)) (lf 1116994424628740264) (lf 981902380739608722) (lf 68727060930661))) (node (node (node (lf 368669) (lf 141303419314385) (lf 368669) (lf 368669)) (node (lf 10920724715757726105608) (lf 3506545) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1614019) (lf 53332555767837)) (node (node (lf 10256777031044749778962) (lf 141304224751841) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12684992677) (lf 1474612) (lf 12684992677) (lf 12684992677)) (lf 128106595131529) (lf 8265145767599913156766)) (node (node (lf 981871590655615122) (lf 3457315) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103366442524836) (lf 136353669906516) (lf 103366442524836) (lf 103366442524836)) (lf 7449731143) (lf 1612349146315407398)) (node (node (lf 3422855203) (lf 3260747) (lf 3422855203) (lf 3422855203)) (lf 105016045559979) (lf 52232641372183) (lf 130307900350637))) (node (node (node (lf 1204243) (lf 141303956185273) (lf 1204243) (lf 1204243)) (node (lf 128105521225897) (lf 3219847) (lf 128105521225897) (lf 128105521225897)) (lf 117111478853827) (lf 123709890928845)) (node (node (lf 31337759301653) (lf 3350935) (lf 31337759301653) (lf 31337759301653)) (node (lf 11879702695) (lf 117659958689846) (lf 11879702695) (lf 11879702695)) (lf 58829979607107) (lf 123710025179345)) (node (node (lf 10537361557) (lf 3309867) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579116744491030) (lf 138553095848026) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 62128917192783) (lf 1117020815994978472)) (node (node (lf 55528894275619) (lf 3473751) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 123709622509721) (lf 1957999))) (node (node (node (lf 46730922074131) (lf 141304224653533) (lf 46730922074131) (lf 46730922074131)) (node (lf 96218878664867) (lf 98966247473176) (lf 96218878664867) (lf 96218878664867)) (lf 47834058006599) (lf 69825498701915)) (node (node (lf 101715631349909) (lf 3326221) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030849709) (lf 128655343566906) (lf 132503030849709) (lf 132503030849709)) (lf 1053962173398212802) (lf 9445746397715736690848)) (node (node (lf 4228112411) (lf 3473719) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136281) (lf 139653681234026) (lf 66524279136281) (lf 66524279136281)) (lf 132506252353741) (lf 131407411765419)) (node (node (lf 125906229502117) (lf 3408225) (lf 125906229502117) (lf 125906229502117)) (lf 34638576148527) (lf 9150593986187843240088) (lf 110621361578709332567638062)))) (node (node (node (node (lf 1597587) (lf 1657386792527724592) (lf 1597587) (lf 1597587)) (node (lf 100067236446375) (lf 3457387) (lf 100067236446375) (lf 100067236446375)) (lf 1144019321196232862) (lf 1810525)) (node (node (lf 954862087250813074) (lf 140754603065566) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7315267629) (lf 116559507521576) (lf 7315267629) (lf 7315267629)) (lf 128106595147973) (lf 123710025162959)) (node (node (lf 10404368998033204142098) (lf 3408153) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834789) (lf 125357748158536) (lf 33538661834789) (lf 33538661834789)) (lf 15906480325) (lf 130307766132901)) (node (node (lf 1297089471455674396) (lf 3342661) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 34638710399027) (lf 186923151433748) (lf 68727060930605))) (node (node (node (lf 1417373) (lf 9445818464107209818288) (lf 1417373) (lf 1417373)) (node (lf 101716168335525) (lf 3473779) (lf 101716168335525) (lf 101716168335525)) (lf 1613893) (lf 68725718556701)) (node (node (lf 118208171548823) (lf 1157564759124410592) (lf 118208171548823) (lf 118208171548823)) (node (lf 1433647) (lf 119858847760436) (lf 1433647) (lf 1433647)) (lf 8560262142083443769540) (lf 9371950412022486253726)) (node (node (lf 2214830107) (lf 3309861) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 123159664394326) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966989007) (lf 132506789388489)) (node (node (lf 3422904355) (lf 3211601) (lf 3422904355) (lf 3422904355)) (lf 104466222637226) (lf 1540282755446259734) (lf 132507057823949))) (node (node (node (lf 1812127763) (lf 140754200363192) (lf 1812127763) (lf 1812127763)) (node (lf 8560118005452542083208) (lf 3441021) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747322053) (lf 139103322218653)) (node (node (lf 10330428900450345582600) (lf 3514795) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12819226795) (lf 128655075131446) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 141302345490593)) (node (node (lf 12684894365) (lf 3309873) (lf 12684894365) (lf 12684894365)) (node (lf 105015642742935) (lf 131956428636256) (lf 105015642742935) (lf 105015642742935)) (lf 62128917192777) (lf 61030211084363)) (node (node (lf 55528894341157) (lf 3391835) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 123709622493385) (lf 8523751535))) (node (node (node (lf 46731190542357) (lf 140754468831452) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204227498147) (lf 109961363914776) (lf 129204227498147) (lf 129204227498147)) (lf 5839118407) (lf 53332690001951)) (node (node (lf 119309428007061) (lf 3260687) (lf 119309428007061) (lf 119309428007061)) (node (lf 131953275027628) (lf 139650460008506) (lf 131953275027628) (lf 131953275027628)) (lf 6241755211) (lf 6778806339)) (node (node (lf 6375858207) (lf 3391803) (lf 6375858207) (lf 6375858207)) (node (lf 66524279021593) (lf 138555109113976) (lf 66524279021593) (lf 66524279021593)) (lf 1080987069898670284) (lf 129758144315562)) (node (node (lf 1026919682631073957) (lf 3514795) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823216705567) (lf 52233044189211) (lf 140203907735759)))) (node (node (node (node (lf 40134926082057) (lf 132507192107185) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 3342701) (lf 31338833174565) (lf 31338833174565)) (lf 5033730115) (lf 53332555816989)) (node (node (lf 47830433718291) (lf 140203706269886) (lf 47830433718291) (lf 47830433718291)) (node (lf 90673421238059478307651620) (lf 125355600674856) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107668906183) (lf 140202833862815)) (node (node (lf 102814874558611) (lf 3162395) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782356) (lf 138551887888456) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465227) (lf 129757943210148)) (node (node (lf 123705863938201) (lf 3375433) (lf 123705863938201) (lf 123705863938201)) (lf 33539064487963) (lf 14564368581) (lf 110016824881924623630434348))) (node (node (node (lf 385055) (lf 24831082546) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 3375481) (lf 128105521160359) (lf 128105521160359)) (lf 55531042021443) (lf 123709890977997)) (node (node (lf 118209782210711) (lf 3162371) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449485359) (lf 131953475846196) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443769480) (lf 1585320401457348688)) (node (node (lf 2214830101) (lf 3375401) (lf 2214830101) (lf 2214830101)) (node (lf 34638307680295) (lf 136353804124246) (lf 34638307680295) (lf 34638307680295)) (lf 16040714443) (lf 128108474212521)) (node (node (lf 11476967587) (lf 3391829) (lf 11476967587) (lf 11476967587)) (lf 104466155389082) (lf 14564384919) (lf 139104127590605))) (node (node (node (lf 10134659219) (lf 2072701) (lf 10134659219) (lf 10134659219)) (node (lf 58827026571307) (lf 3359103) (lf 58827026571307) (lf 58827026571307)) (lf 954875284611965122) (lf 8265136760400524181660)) (node (node (lf 119307280507029) (lf 3211529) (lf 119307280507029) (lf 119307280507029)) (node (lf 16040583343) (lf 139650191573046) (lf 16040583343) (lf 16040583343)) (lf 129207314784459) (lf 141302345474209)) (node (node (lf 14832607389) (lf 3391797) (lf 14832607389) (lf 14832607389)) (node (lf 855785096552431766) (lf 128658162139236) (lf 855785096552431766) (lf 855785096552431766)) (lf 114912858317001) (lf 61030076801067)) (node (node (lf 99517145063587) (lf 3277149) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 119311307448473) (lf 69826572574767))) (node (node (node (lf 10182981046451145187346) (lf 1153060608667254972) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 129205167055019) (lf 123155503644696) (lf 129205167055019) (lf 129205167055019)) (lf 118211393167559) (lf 69825364451415)) (node (node (lf 7969822190145161576596) (lf 3490067) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959857203) (lf 1785946) (lf 3959857203) (lf 3959857203)) (lf 7315529805) (lf 811043)) (node (node (lf 14966595743) (lf 3277117) (lf 14966595743) (lf 14966595743)) (lf 101717107875993) (lf 1794261) (lf 68727060930667)) (node (node (lf 3154452519) (lf 3457381) (lf 3154452519) (lf 3154452519)) (lf 11732696719070832476190) (lf 1558296054712582170) (lf 1144046262788374734)))) (node (node (node (node (lf 110512261243017) (lf 141303419347177) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061861) (lf 3408241) (lf 31339370061861) (lf 31339370061861)) (lf 6644392003) (lf 68725718605901)) (node (node (lf 47830836371475) (lf 141304358969585) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906218155) (lf 138549740404776) (lf 15906218155) (lf 15906218155)) (lf 128107132035269) (lf 140202699612319)) (node (node (lf 120407194820755) (lf 3490077) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447589) (lf 123159530176596) (lf 103916265447589) (lf 103916265447589)) (lf 5302214727) (lf 7449894983)) (node (node (lf 123156108116120) (lf 3490121) (lf 123156108116120) (lf 123156108116120)) (lf 11584834534455804051482) (lf 14295802005) (lf 132507057873101))) (node (node (node (lf 1433759) (lf 25233924152) (lf 1433759) (lf 1433759)) (node (lf 101716168319113) (lf 3473785) (lf 101716168319113) (lf 101716168319113)) (lf 55531042086981) (lf 139103053766869)) (node (node (lf 963870386419851410) (lf 3227907) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228243495) (lf 102266795671606) (lf 4228243495) (lf 4228243495)) (lf 58829040083011) (lf 1585320401323032608)) (node (node (lf 6241361941) (lf 3522857) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579666835947558) (lf 125358956118106) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 8781650092566125297862) (lf 136904835670185)) (node (node (lf 29139809902627) (lf 3539285) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860085) (lf 123709622509781) (lf 8855504637150434525356))) (node (node (node (lf 1237139) (lf 208915598639164) (lf 1237139) (lf 1237139)) (node (lf 58827831894059) (lf 3473791) (lf 58827831894059) (lf 58827831894059)) (lf 1026937276964864197) (lf 9298167940976408625308)) (node (node (lf 101715094462601) (lf 3195149) (lf 101715094462601) (lf 101715094462601)) (node (lf 62125695688745) (lf 117660227125306) (lf 62125695688745) (lf 62125695688745)) (lf 129207314768067) (lf 9445746397716005191888)) (node (node (lf 2214846487) (lf 3522869) (lf 2214846487) (lf 2214846487)) (node (lf 31339772813337) (lf 139653278580836) (lf 31339772813337) (lf 31339772813337)) (lf 132505178595529) (lf 13355938164155175485482)) (node (node (lf 125906229436579) (lf 3277151) (lf 125906229436579) (lf 125906229436579)) (lf 1135011022429913244) (lf 136904298930329) (lf 69826438324303))) (node (node (node (lf 117108257235091) (lf 210015244632126) (lf 117108257235091) (lf 117108257235091)) (node (lf 1053944579064430763) (lf 136349643374616) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1646665) (lf 69825364418639)) (node (node (lf 1269787) (lf 3227925) (lf 1269787) (lf 1269787)) (node (lf 3691405347) (lf 1966192) (lf 3691405347) (lf 3691405347)) (lf 14027432139) (lf 59930162520133)) (node (node (lf 12819095703) (lf 3277119) (lf 12819095703) (lf 12819095703)) (lf 136901614280873) (lf 1761475) (lf 59930565189709)) (node (node (lf 3691372583) (lf 3408231) (lf 3691372583) (lf 3691372583)) (lf 140200551866551) (lf 14832853195) (lf 1144045712696787118))))) (node (node (node (node (node (lf 548899) (lf 1657386792662171696) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 3359083) (lf 100617059360931) (lf 100617059360931)) (lf 860289795624386718) (lf 122610245001371)) (node (node (lf 117110136316053) (lf 141304358887615) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315234859) (lf 102265856147496) (lf 7315234859) (lf 7315234859)) (lf 1477220814650114056) (lf 123710025195727)) (node (node (lf 50031738740763) (lf 3277079) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 117661166649416) (lf 1482805) (lf 1482805)) (lf 14832771277) (lf 13134568224772871192612)) (node (node (lf 53328528793625) (lf 3178821) (lf 53328528793625) (lf 53328528793625)) (lf 1116994424628641944) (lf 1744981) (lf 62129722662989))) (node (node (node (lf 630813) (lf 9445818464107210014928) (lf 630813) (lf 630813)) (node (lf 10920724719606218145800) (lf 3359091) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 13624729795) (lf 68725987057741)) (node (node (lf 100615582834835) (lf 141304224686305) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906218149) (lf 109963242962996) (lf 15906218149) (lf 15906218149)) (lf 128107668971721) (lf 9371954918371161194654)) (node (node (lf 981886983818403986) (lf 3178789) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103366442524820) (lf 138552693194836) (lf 103366442524820) (lf 103366442524820)) (lf 7449862223) (lf 196819158614054)) (node (node (lf 6644080675) (lf 3293515) (lf 6644080675) (lf 6644080675)) (lf 105016045559963) (lf 188022797295686) (lf 139104127639757))) (node (node (node (lf 1543675923) (lf 141303956054201) (lf 1543675923) (lf 1543675923)) (node (lf 6789194545579406164104) (lf 3375485) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907571876035) (lf 139103322218709)) (node (node (lf 10330428900450345598996) (lf 3416479) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819243183) (lf 119858981978166) (lf 12819243183) (lf 12819243183)) (lf 12175256455500821782594) (lf 141302345490649)) (node (node (lf 12684861595) (lf 3522861) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091751) (lf 139652607492186) (lf 105015777091751) (lf 105015777091751)) (lf 53331750395977) (lf 1117024664621220008)) (node (node (lf 29140078370853) (lf 3490135) (lf 29140078370853) (lf 29140078370853)) (lf 11658617006051033448476) (lf 136903762043081) (lf 7584211051))) (node (node (node (lf 46731190509587) (lf 141304224653501) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816082665643) (lf 100065759117336) (lf 102816082665643) (lf 102816082665643)) (lf 5302198343) (lf 53332690034719)) (node (node (lf 119307817394325) (lf 3162383) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030849705) (lf 131953878499386) (lf 132503030849705) (lf 132503030849705)) (lf 1679437) (lf 9445746396616225063072)) (node (node (lf 6375596059) (lf 3506487) (lf 6375596059) (lf 6375596059)) (node (lf 31339638497305) (lf 136355548954736) (lf 31339638497305) (lf 31339638497305)) (lf 132506252353737) (lf 130857723322570)) (node (node (lf 810742502202319010) (lf 3440993) (lf 810742502202319010) (lf 810742502202319010)) (lf 34638576148511) (lf 9150562459341049888920) (lf 140203907735787)))) (node (node (node (node (lf 1597603) (lf 132507192107241) (lf 1597603) (lf 1597603)) (node (lf 100067236438178) (lf 3178861) (lf 100067236438178) (lf 100067236438178)) (lf 1144019320927797406) (lf 53332555817045)) (node (node (lf 954862087519248530) (lf 140754603065534) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094009381) (lf 117659019165736) (lf 4094009381) (lf 4094009381)) (lf 110514274869385) (lf 140202833862871)) (node (node (lf 10404369013426501156891) (lf 3424537) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33538661834773) (lf 128656283091016) (lf 33538661834773) (lf 33538661834773)) (lf 15906611405) (lf 128108474179749)) (node (node (lf 88521357631641) (lf 3211591) (lf 88521357631641) (lf 88521357631641)) (lf 34638710399019) (lf 186922681532436) (lf 68726792429645))) (node (node (node (lf 1679517) (lf 9445818464106941382832) (lf 1679517) (lf 1679517)) (node (lf 92919941079177) (lf 3506547) (lf 92919941079177) (lf 92919941079177)) (lf 46734143692867) (lf 105180088500219139439820828)) (node (node (lf 118209782161559) (lf 1157564759124345056) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288719403) (lf 123157382692916) (lf 3288719403) (lf 3288719403)) (lf 7969930299079227113608) (lf 1843297)) (node (node (lf 1946378261) (lf 3227943) (lf 1946378261) (lf 1946378261)) (node (lf 1499191) (lf 125358687682646) (lf 1499191) (lf 1499191)) (lf 16040730831) (lf 132506789388457)) (node (node (lf 6644129827) (lf 3244369) (lf 6644129827) (lf 6644129827)) (lf 104466222637210) (lf 1540282755446259734) (lf 132507057823917))) (node (node (node (lf 3422740499) (lf 140754200232120) (lf 3422740499) (lf 3422740499)) (node (lf 8560118009301034123400) (lf 3473789) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840344261) (lf 139103053717709)) (node (node (lf 88520954929301) (lf 3547567) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040452267) (lf 131953610063926) (lf 16040452267) (lf 16040452267)) (lf 129206509478091) (lf 123709890961617)) (node (node (lf 14832378013) (lf 3326257) (lf 14832378013) (lf 14832378013)) (node (lf 104465954168998) (lf 136354475212896) (lf 104465954168998) (lf 104465954168998)) (lf 12396644407632502292552) (lf 59930565173323)) (node (node (lf 10773132750418941878306) (lf 3440987) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100906021045) (lf 136904298930389) (lf 7584211023))) (node (node (node (lf 46732801155093) (lf 140754468831420) (lf 46732801155093) (lf 46732801155093)) (node (lf 129205167038635) (lf 116558433779736) (lf 129205167038635) (lf 129205167038635)) (lf 12027664488512367419458) (lf 69825498701903)) (node (node (lf 101715631349897) (lf 3293455) (lf 101715631349897) (lf 101715631349897)) (node (lf 131953275027624) (lf 1638472) (lf 131953275027624) (lf 131953275027624)) (lf 7315497035) (lf 6778806307)) (node (node (lf 10805829787) (lf 3440955) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974313) (lf 139654620758136) (lf 101717107974313) (lf 101717107974313)) (lf 1080987069898670280) (lf 130857655943338)) (node (node (lf 1368103) (lf 3375461) (lf 1368103) (lf 1368103)) (lf 69823216672815) (lf 1558297154291458122) (lf 140203907735727)))) (node (node (node (node (lf 145138219417609) (lf 141303419363561) (lf 145138219417609) (lf 145138219417609)) (node (lf 22542605918217) (lf 3162479) (lf 22542605918217) (lf 22542605918217)) (lf 6644342851) (lf 51133398294605)) (node (node (lf 30238650343447) (lf 141304359002361) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686315) (lf 128654135607336) (lf 11879686315) (lf 11879686315)) (lf 119310502125705) (lf 122610245099727)) (node (node (lf 120407060603027) (lf 3195163) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363446580124630417428) (lf 139651399532616) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465223) (lf 127558718357668)) (node (node (lf 88521290514584) (lf 3408201) (lf 88521290514584) (lf 88521290514584)) (lf 34638576115755) (lf 14564368533) (lf 110016824868412175078228012))) (node (node (node (lf 647199) (lf 2039929) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 3408249) (lf 128104447402121) (lf 128104447402121)) (lf 46734412161093) (lf 139103322218715)) (node (node (lf 819742003801809042) (lf 3187075) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3154468903) (lf 136351522422836) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443753096) (lf 1585320401457348640)) (node (node (lf 4093911069) (lf 3408169) (lf 4093911069) (lf 4093911069)) (node (lf 34638307680279) (lf 138552827412566) (lf 34638307680279) (lf 34638307680279)) (lf 14966972615) (lf 136905372803273)) (node (node (lf 11476983971) (lf 3424597) (lf 11476983971) (lf 11476983971)) (lf 1548349) (lf 14967038103) (lf 139104127590573))) (node (node (node (lf 10403094675) (lf 68726792364093) (lf 10403094675) (lf 10403094675)) (node (lf 58827831877675) (lf 3383707) (lf 58827831877675) (lf 58827831877675)) (lf 1026932878649893058) (lf 9298167940976811344028)) (node (node (lf 88520954929289) (lf 3227913) (lf 88520954929289) (lf 88520954929289)) (node (lf 8781505959783715651750) (lf 1523770) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416439491) (lf 123709622460577)) (node (node (lf 8117414157133615939732) (lf 3424565) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104465886920854) (lf 131956697071716) (lf 104465886920854) (lf 104465886920854)) (lf 123709085573325) (lf 13355938164705535475786)) (node (node (lf 125905424130211) (lf 3342685) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 136903762026649) (lf 8523735147))) (node (node (node (lf 10182981059645553156114) (lf 2089087) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 129205167022243) (lf 125354526933016) (lf 129205167022243) (lf 129205167022243)) (lf 113263121064130) (lf 52232909938719)) (node (node (lf 7969822186296669536392) (lf 3522835) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3557187619) (lf 1835104) (lf 3557187619) (lf 3557187619)) (lf 6241755205) (lf 7181459523)) (node (node (lf 10671579287) (lf 3309885) (lf 10671579287) (lf 10671579287)) (lf 136901614297257) (lf 1745091) (lf 62129722712141)) (node (node (lf 3691323431) (lf 3506533) (lf 3691323431) (lf 3691323431)) (lf 11732696719070564040734) (lf 1558297154224209946) (lf 1144046262788374702)))) (node (node (node (node (lf 11275534473) (lf 132507057856721) (lf 11275534473) (lf 11275534473)) (node (lf 31339370061833) (lf 3441009) (lf 31339370061833) (lf 31339370061833)) (lf 11880144576919061954627) (lf 68725718605853)) (node (node (lf 47832446984211) (lf 141304358969569) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686309) (lf 139649252048936) (lf 11879686309) (lf 11879686309)) (lf 114912455598217) (lf 140202699579599)) (node (node (lf 120409073901723) (lf 3178785) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447573) (lf 125358553464916) (lf 103916265447573) (lf 103916265447573)) (lf 6375989323) (lf 6644359207)) (node (node (lf 1335331) (lf 3162443) (lf 1335331) (lf 1335331)) (lf 11584834534455803985946) (lf 121510330671253) (lf 132507057873069))) (node (node (node (lf 1695903) (lf 25233924152) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 3506553) (lf 128105521160357) (lf 128105521160357)) (lf 11953868503918762827842) (lf 121510733455517)) (node (node (lf 1253401) (lf 3260675) (lf 1253401) (lf 1253401)) (node (lf 7449468967) (lf 1490998) (lf 7449468967) (lf 7449468967)) (lf 58829979623499) (lf 123710025212121)) (node (node (lf 6241624093) (lf 3162411) (lf 6241624093) (lf 6241624093)) (node (lf 11437260579666835947542) (lf 128657491050586) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1712209) (lf 1117024664621449416)) (node (node (lf 55528088969251) (lf 3359063) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860077) (lf 136903762043093) (lf 9298240007368015970476))) (node (node (node (lf 1269907) (lf 1711436585126035516) (lf 1269907) (lf 1269907)) (node (lf 58827831861283) (lf 3506559) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 1826911)) (node (node (lf 119307280507017) (lf 3244301) (lf 119307280507017) (lf 119307280507017)) (node (lf 62125695672361) (lf 119859250413626) (lf 62125695672361) (lf 62125695672361)) (lf 981897982156300482) (lf 8302034753247350751392)) (node (node (lf 4228128799) (lf 3359031) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136309) (lf 131957099724906) (lf 66524279136309) (lf 66524279136309)) (lf 132506252353743) (lf 131407546245323)) (node (node (lf 99517413531813) (lf 3318163) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429847708) (lf 136903761928345) (lf 69826438324271))) (node (node (node (lf 99516339626131) (lf 210015244501054) (lf 99516339626131) (lf 99516339626131)) (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (lf 44535120453701) (lf 69825364418591)) (node (node (lf 50029859676187) (lf 3277077) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691405331) (lf 2031736) (lf 3691405331) (lf 3691405331)) (lf 13758980293) (lf 59930162520101)) (node (node (lf 14966579351) (lf 3309887) (lf 14966579351) (lf 14966579351)) (lf 136901614280857) (lf 1761427) (lf 59930565189677)) (node (node (lf 10846928735012546469922) (lf 3424615) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 140200551866543) (lf 14832853147) (lf 1974385))))) (node (node (node (node (node (lf 141841429446674) (lf 13577312605488510795824) (lf 141841429446674) (lf 141841429446674)) (node (lf 95668787273890) (lf 3391851) (lf 95668787273890) (lf 95668787273890)) (lf 1144019321196298414) (lf 14698504347)) (node (node (lf 117110136348821) (lf 141304358756543) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288703013) (lf 1376296) (lf 3288703013) (lf 3288703013)) (lf 1477224663142154248) (lf 140202833862875)) (node (node (lf 50031738707987) (lf 3326231) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638579237) (lf 119860189937736) (lf 31339638579237) (lf 31339638579237)) (lf 15906513101) (lf 1603340847750348836)) (node (node (lf 53328528777241) (lf 3195205) (lf 53328528777241) (lf 53328528777241)) (lf 1116994424494424216) (lf 51132995510293) (lf 62129722662957))) (node (node (node (lf 630829) (lf 9445818464107210014896) (lf 630829) (lf 630829)) (node (lf 10920724719606218129416) (lf 3391859) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1630403) (lf 68725987057693)) (node (node (lf 118207768879251) (lf 141303956250849) (lf 118207768879251) (lf 118207768879251)) (node (lf 15906349229) (lf 116560312827956) (lf 15906349229) (lf 15906349229)) (lf 119311039013001) (lf 9371954918371161129118)) (node (node (lf 981886983952621714) (lf 3195173) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101167217803412) (lf 139652204838996) (lf 101167217803412) (lf 101167217803412)) (lf 14027448523) (lf 196819963920422)) (node (node (lf 2886000675) (lf 3342667) (lf 2886000675) (lf 2886000675)) (lf 103916399583387) (lf 188022797295638) (lf 139104127639725))) (node (node (node (lf 1812111379) (lf 136904835801273) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034123428) (lf 3391869) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125907840311491) (lf 123709890928797)) (node (node (lf 10330428896601853558792) (lf 3449251) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16040468655) (lf 123157516910646) (lf 16040468655) (lf 16040468655)) (lf 12175328513094859710530) (lf 123710025179297)) (node (node (lf 14832345243) (lf 3178801) (lf 14832345243) (lf 14832345243)) (node (lf 105015777091735) (lf 125359358771296) (lf 105015777091735) (lf 105015777091735)) (lf 62127843418185) (lf 1925227)) (node (node (lf 55528357437477) (lf 3539287) (lf 55528357437477) (lf 55528357437477)) (lf 11658900734477227884572) (lf 119311441666201) (lf 69826572574827))) (node (node (node (lf 46732801122323) (lf 141304224522429) (lf 46732801122323) (lf 46732801122323)) (node (lf 129204361732267) (lf 102264782405656) (lf 129204361732267) (lf 129204361732267)) (lf 5839069255) (lf 53332690001999)) (node (node (lf 101715094446217) (lf 3211535) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030833321) (lf 136351925076026) (lf 132503030833321) (lf 132503030833321)) (lf 5436448843) (lf 827491)) (node (node (lf 4228112407) (lf 3522871) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119913) (lf 138554572243056) (lf 66524279119913) (lf 66524279119913)) (lf 1008921229322191048) (lf 130857723322538)) (node (node (lf 1026915284316102818) (lf 3473761) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 69823216705591) (lf 1794139) (lf 132507192090831)))) (node (node (node (node (lf 13020446866) (lf 141303419363565) (lf 13020446866) (lf 13020446866)) (node (lf 1384489) (lf 3195245) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 53332555817037)) (node (node (lf 1237015) (lf 140754602934462) (lf 1237015) (lf 1237015)) (node (lf 7315234853) (lf 119858042454056) (lf 7315234853) (lf 7315234853)) (lf 128107132035271) (lf 123710025162911)) (node (node (lf 102815008792731) (lf 3490073) (lf 102815008792731) (lf 102815008792731)) (node (lf 29140480991253) (lf 131954818023496) (lf 29140480991253) (lf 29140480991253)) (lf 8707854109071898132676) (lf 130307497435301)) (node (node (lf 123705863954589) (lf 3227975) (lf 123705863954589) (lf 123705863954589)) (lf 34638710399003) (lf 1531274456545656852) (lf 68726792429613))) (node (node (node (lf 1679533) (lf 9445818463007429755056) (lf 1679533) (lf 1679533)) (node (lf 128104447402149) (lf 3539315) (lf 128104447402149) (lf 128104447402149)) (lf 55530236715075) (lf 105181121531399715726917660)) (node (node (lf 100615985488019) (lf 1157564758855909600) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719399) (lf 125356405981236) (lf 3288719399) (lf 3288719399)) (lf 8560226109437932765320) (lf 53332690051153)) (node (node (lf 4093878299) (lf 3309863) (lf 4093878299) (lf 4093878299)) (node (lf 34638441930791) (lf 128657222615126) (lf 34638441930791) (lf 34638441930791)) (lf 13893198023) (lf 136904835899593)) (node (node (lf 87650737709102135901454371) (lf 3342673) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844155546) (lf 14967054551) (lf 139104396091597))) (node (node (node (lf 3422773267) (lf 136904768684216) (lf 3422773267) (lf 3422773267)) (node (lf 8560118009301034107016) (lf 3506557) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377215173) (lf 139103053717661)) (node (node (lf 84122774184073) (lf 3383707) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226791) (lf 136351656640566) (lf 12819226791) (lf 12819226791)) (lf 120410282221763) (lf 123709890961569)) (node (node (lf 12684861589) (lf 3309875) (lf 12684861589) (lf 12684861589)) (node (lf 104465954168982) (lf 138553498501216) (lf 104465954168982) (lf 104465954168982)) (lf 12396716465226540220488) (lf 59930565173291)) (node (node (lf 10773348923201055662114) (lf 3490139) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139100906021037) (lf 123709622493337) (lf 7584210991))) (node (node (node (lf 46732801187861) (lf 140754468700348) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816082649251) (lf 117657945423896) (lf 102816082649251) (lf 102816082649251)) (lf 113812943986883) (lf 69825498701855)) (node (node (lf 6789122479188201341064) (lf 3326223) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 131953275011240) (lf 1736788) (lf 131953275011240) (lf 131953275011240)) (lf 5436448837) (lf 876643)) (node (node (lf 10805829783) (lf 3522875) (lf 10805829783) (lf 10805829783)) (node (lf 101717107974297) (lf 139654889193596) (lf 101717107974297) (lf 101717107974297)) (lf 1080987069898653896) (lf 1941613)) (node (node (lf 2751782947) (lf 3391845) (lf 2751782947) (lf 2751782947)) (lf 69823216672799) (lf 1558297154291458074) (lf 140203773485263)))) (node (node (node (node (lf 145140366901257) (lf 132507192074449) (lf 145140366901257) (lf 145140366901257)) (node (lf 31339370061863) (lf 3285391) (lf 31339370061863) (lf 31339370061863)) (lf 5033746499) (lf 68725718605909)) (node (node (lf 47830836387863) (lf 141304359002353) (lf 47830836387863) (lf 47830836387863)) (node (lf 11611234469) (lf 131952670539816) (lf 11611234469) (lf 11611234469)) (lf 128106595147913) (lf 140202699612375)) (node (node (lf 120409073885339) (lf 3244315) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464594523139899412) (lf 117661971955796) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6376005711) (lf 129757741613220)) (node (node (lf 123156108132508) (lf 3424585) (lf 123156108132508) (lf 123156108132508)) (lf 34638576115739) (lf 14832804037) (lf 132507057873125))) (node (node (node (lf 647215) (lf 3080313) (lf 647215) (lf 647215)) (node (lf 101716705222821) (lf 3424633) (lf 101716705222821) (lf 101716705222821)) (lf 55530505183301) (lf 123709890977949)) (node (node (lf 963857191877664914) (lf 3195139) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228243499) (lf 138550545711156) (lf 4228243499) (lf 4228243499)) (lf 1663051) (lf 12986944728738600452128)) (node (node (lf 6241394717) (lf 3424553) (lf 6241394717) (lf 6241394717)) (node (lf 30239992635415) (lf 139652339056726) (lf 30239992635415) (lf 30239992635415)) (lf 16040714439) (lf 136905372803241)) (node (node (lf 93469629776035) (lf 3473749) (lf 93469629776035) (lf 93469629776035)) (lf 33539064504365) (lf 14430036119) (lf 9298240007368016167116))) (node (node (node (lf 1220755) (lf 208915598770268) (lf 1220755) (lf 1220755)) (node (lf 32438747488291) (lf 3408255) (lf 32438747488291) (lf 32438747488291)) (lf 1026937276696404162) (lf 9298167940976811278492)) (node (node (lf 101715631349911) (lf 3326217) (lf 101715631349911) (lf 101715631349911)) (node (lf 1450033) (lf 109963645616186) (lf 1450033) (lf 1450033)) (lf 129206509461699) (lf 141302345441441)) (node (node (lf 1302559) (lf 3473717) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 136354743648356) (lf 1515577) (lf 1515577)) (lf 132505178595533) (lf 13355938164705535475754)) (node (node (lf 99517413499043) (lf 3162463) (lf 99517413499043) (lf 99517413499043)) (lf 851282596235411612) (lf 136904298930377) (lf 7449960527))) (node (node (node (lf 86321931657363) (lf 69826438225983) (lf 86321931657363) (lf 86321931657363)) (node (lf 837765199746654370) (lf 128653061865496) (lf 837765199746654370) (lf 837765199746654370)) (lf 117661167575234) (lf 69825364451407)) (node (node (lf 7969822190145161576584) (lf 3178773) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187603) (lf 1867876) (lf 3557187603) (lf 3557187603)) (lf 7315497029) (lf 7181459491)) (node (node (lf 12819095707) (lf 3162431) (lf 12819095707) (lf 12819095707)) (lf 136901614297241) (lf 1745043) (lf 62129722712109)) (node (node (lf 3154436131) (lf 3539301) (lf 3154436131) (lf 3154436131)) (lf 105015911309487) (lf 122610379350219) (lf 1080995317913600174)))) (node (node (node (node (lf 13423018121) (lf 141303419347153) (lf 13423018121) (lf 13423018121)) (node (lf 89462576903014139050622984) (lf 3457393) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13356277955) (lf 53332555767885)) (node (node (lf 47832447049751) (lf 141304358904033) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685025453) (lf 100067638165556) (lf 12685025453) (lf 12685025453)) (lf 128107668906181) (lf 140202699579551)) (node (node (lf 120409073868947) (lf 3211553) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716973625493) (lf 128657088397396) (lf 101716973625493) (lf 101716973625493)) (lf 7449731147) (lf 196819964149830)) (node (node (lf 2617548835) (lf 3195211) (lf 2617548835) (lf 2617548835)) (lf 11584825526706189451290) (lf 990910679573102740) (lf 139104127639781))) (node (node (node (lf 1695919) (lf 25233924152) (lf 1695919) (lf 1695919)) (node (lf 128104447385737) (lf 3539321) (lf 128104447385737) (lf 128104447385737)) (lf 11953940561512800755778) (lf 139103053766861)) (node (node (lf 18143619768341) (lf 3293443) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449600047) (lf 109963377180726) (lf 7449600047) (lf 7449600047)) (lf 50033081278531) (lf 123710025212113)) (node (node (lf 85837127663781805736280084) (lf 3195179) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437233557518980268054) (lf 131956025983066) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 53331750412361) (lf 1117024664621449384)) (node (node (lf 29140078338083) (lf 3408215) (lf 29140078338083) (lf 29140078338083)) (lf 68723570860061) (lf 123709622509769) (lf 9298226494919463764140))) (node (node (node (lf 1220629) (lf 1711436585126035516) (lf 1220629) (lf 1220629)) (node (lf 10994520702001000833058) (lf 3539327) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 47833655337027) (lf 53332690034775)) (node (node (lf 119309428007063) (lf 3260685) (lf 119309428007063) (lf 119309428007063)) (node (lf 1369121227842879528) (lf 123157785346106) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1053955576194228418) (lf 9445746397716005191840)) (node (node (lf 6375612447) (lf 3408183) (lf 6375612447) (lf 6375612447)) (node (lf 31339772715033) (lf 136355146301546) (lf 31339772715033) (lf 31339772715033)) (lf 123709085556937) (lf 131407546245291)) (node (node (lf 125905692598437) (lf 3342687) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022027194524) (lf 9150593986187843240136) (lf 8523735119))) (node (node (node (lf 117110136283283) (lf 1720444884026638398) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288703019) (lf 139648178307096) (lf 3288703019) (lf 3288703019)) (lf 40136939708425) (lf 105784551419033653416149022)) (node (node (lf 32437539397651) (lf 3162391) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840803) (lf 2064508) (lf 3959840803) (lf 3959840803)) (lf 14832738507) (lf 1603340847750594628)) (node (node (lf 14966841503) (lf 3350935) (lf 14966841503) (lf 14966841503)) (lf 136901614182553) (lf 1794243) (lf 68726792478797)) (node (node (lf 96218610196643) (lf 3457383) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 121510733373595) (lf 62129856946257))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x36563b98d9390ae35766ae8a469b2310e46c7c6ff18d216226c6c25504ba17bc2f68101020e362e26184bd17492676520899c87b7108427e845887b30f6c01583d89b1306c41a483269b0f21bc436864f1999361642d8a45119e294c5c94cf78ac633da6c1c5070a061c426c0c5790ae219626bfcbe909b935f628680310c961efa6bdc50908a535e65a385c1165935de6bb8b090b822c126bbc5c50bae2caa6bac50908b135ce1b2801301952ee63208bb89ae314cc293882c9adf217c6b6ca451ad7233c51288329a6b176437149539a6a254a6b4c0830c8e167a6b3cbdf106d35964178d63858e20926b0c20106a1357e2c689b3936635764628d5b946a20da6acccc3106d266651089989aaf28ec41b4d558ede1c426a9c65f0d6935463228d4f889e167a6a6c3e719cd352e62e8a349a930a8c0184d4786fa21326a2c37d1095350e1ab884c9a8307b41a84d3f90ca1c4a69ec8571a7731245224c7f8f9631fa69cc7e517f134de52588569a6b292449a4d3394aa27b2698c66919ce34be61485a49a5b28e44e04d2b94aa26f2694ccdb10f1349e60b89ec9a4b00e41f8897b91d6285c4bd4d2383c21cb43894d1987aa0f4c68c4d218dde347e233871e9a3b078439687970e25346e47f8a411239335628b8cd49a331ebc01849d79482275a477c9df118700e446188ee9a2f0eec1cd4d158a961ae2689c9f914aa264a688c65f0bdd343e3348cb08d631ac42444d0d8a961222685c371109d342608f83b292771eac01848cd919a24ea49bca39126d341e62489ec9a0b1f7c43c4d0382fe0b3c2054d0199ea216a67fcc6b182533f64ae8933919e24cc1114cfb8ede216267cc44f0e2133de3d5882e999b1ebc6664cf5970e2552679cb87136933c63e58cef8dce1c7a676c6e70e4933ae37387cb0e4133a61fd83ac99cf19a443e4ce590f6338e5cd8a5299c331244f0490b99a6242a63cc88d18f2223a66fc2cf0081337646389e499b72ef45294cd986e2213266bc66d0d72335628c887892e325c41e34cd39492254a668cc7110f1333e52489ee999b1ec40184ccb947a243e4f5890e9993309c43d4cc78e6a2122662c9ed1875330e4638a36922729044894cc18f9621ea65fc8c7146e20e265ec73b18b532ee0bf840c9973182c1da886e996f00e408588e7122b290c48a4cb58f063042659c8cf14a632c63e58878995f312c43e4cad8b4a148c43c4cab8fa221e2654c8cf14a621f2653c3cd0759329652988cf14322012651c7eb0aba20aa650c6ef193f28ec5ea8720993b1144018493986e20d3a464c8c91271326e4198c9992a229545124c978f6a00c264ac83d10b6324e51a8c919492291a647c8c5148e216a646c5bd1099322e4a988c5126a088a644c5c1113a1a3437185b90af614a4424848f08e9321e2e28848990b23144fd4c838cc621f2619cc330445320660f831098ff233c529887a98fb239c3f0803898f723344ad4c798d3e31de3f6804098eb26cc4628c73946a20ea638cc4b107531be1b6835098db1634465c8cb137131ae2c68c6993e628844db4c678b1a319618a8c63937231864f5895898bf265462eca491365316e1bd884e98b32f2c4ab4c578fbe21ea62ac8a518a71ea44364c5183c2091a627c7cb107e313643d8c4b9466312652a8a52988f20fc622c71f1887305c5194c41946e28e450e4c3f8c22216a61ec4650e3d30ee3738702925b28c44964c39873225a64678968986f233c519883c986724e44648c32986b1cac22784b4986728ec41e4c31947a12144cdc8cb133530be3cf886c985b17444244c2b88d61694292871e98532704613ca3914b13096474898f9462263a611c6ef106519c6338846b0b49308622e871e983f20f45eecbdd12a530761b883509837229c4244c1985e60eec1884c1794aa27e260ac5090061304e21c870298231b9c3804c0f82a6195c27f850d0ed5303644e85db10992fa627f8be898170ab412f4c098e2a1c4c28587ad0061301e38a87130a16114a602c53717f5300e13a876c98031ba43b8875697ff1ba43bc875497fb2914502ca5514092fee169804097f3226c4454bf78dd21d6a5fac501053600c25f9c1ed036d2fc613783b297df27e45f6ca5512652fae2d38a7301322b1a5f4c50110d52f9e13283ae97cb0ffc1fe804097c71fac5f0c89711152f7e4f78bdd949228d25edc09f013a2e3a5ecca7300da2ab25ebc96317ab28844ff4bd380be162a5e8c1b90e2d2f3e22e853a979b1bfc5e5c8c913e52f2604c833c978f07d419d4bc58b4e162c5e1cbbd13792f0634d869900812efe462895306252ef646789b097771c5c388873103c92e8e00381cb17452ee631f8030976f0f445ca4bb58ece1db4153850100612ece0dc81b69763239c5d7c029117322e446d4bad8f8a1c82459c8b3000d2eae26d876a9753019c5d3c06f174b001c5d1c0291166290446c4ba1907a0cec5198b9f94aa25725cbcb9711c92e764de8b9b919e28cc41b4b99933a2e5e52089a8972b1e9c3d2803097270f9c43d4b9188722c225c7c1f903f62e360038039116e290c4734b8b91ce00e25c4c857170f231c5254b85906620e45128a5514652e0e210876497030dcc07b4b7f8af62df62be800e96f7074c1934b7996ea2af45bb836103c22a1a5bbc35706462dd655e8b7386ba2a8a5b8c1430061) (ReplayFast.packedGroup 6 0x27cc4ff89510dfe1c7c3908313085e11946e547058fca3c9437387ed0fd61f0c3828b1f0082385c0ab876f0f5e333409483d1028a2b641798f351e662c6279acbc11e5f182421484de8e0b1b9c2b987c30fca1fac70b8f290fda1c142cf85750aee3cba72bcde51cae391a797cf390b9a1744153876f199a0f4413d8f3515ba3cbc79bc2f3190b119c4198c850e3d3cd679d8f3708ce3b1432f8f3515bd3cee5158a2113e627fc39081ed001e2ecc6084f398ede2d7c5a08041199a055c09483d115ce0bcc799c8331456289c5108a49141626fc3aa87570ce212f412a8f3a8e0b1f0c3f287eb1c2e20343b78f230fda10ac666812907a23ccc79c884916be2d04573804105e6055c4198a2b144227cc50587050eaa1d5c0e584c1097a3cee12d8bb091cb29044724f3988563ce45e6cbcd14553ce679b85d11e6a2b9a79bcad71e6b0bcc4194c5998b20c42799c4671e593cc621084de9e5f2d042e88b069e5b1c7c795cd270dfd3ca60a78ccc9e4b3c8c3f28b5716a62c743778e17101a333442483d10b7a17442e68ae1165a2c2c5a382f308ce3c94793c8331cae1692792c65f0ae62cea791c89711362daa790c8b1111528565208a149e3f00e405088eb142e24124f7ca4913dd3c7617983109e37162463487029e333bc42d24f178872120c62f85889e2b06e46084f138f0e1c02788c0bf0b153c3e44a888a9e1b226c4244f0b8ede215a784c31f0e293c1e1da885e9e0b1e0c781c4391e03215c77fccf30b1126d651c89b493e328e44f8490d94722432761cec314b53ba63c18ee8932f28e44cb4efd826a1ad277dc6ef0faa39da77cc9610679259e4c089669def1b9c3c18db89deb1f0c3b34ef387c221ea778cbd5138530de61b89f89ddf312c43c4c27906621e46138a289ddb198c6584eeb8f06364a774c857149628e44fe8cf09dcf0f841a64ee598fe2912771ca5b1012287e5108a1e9dc3119c76fc54b0905352e41b8d4b0b113b763958cf89db7198c7424c61937231841894ed991161f0c76bc46719dd3b563b88e1a9da71f2c2338ed19a5e21e22c1c009001a160a767cb9f13610ce619c87269d9b0cf45ed833a91d323a401c4ecb813237a2622cc45106d3b264f289c1947227046d44ec788ce3b162d289c31d8728844ff871e9d831ea470c4ebf807223ac50b892103113af63e1882a9d77338435a4eb98faa3a1275bc3e705f221f4735833c93d327ac4f44eb58ee6215a5fecbfd0ead3ace64988609d63023c2d549bd83721c02467c9bd119e291442d4eaf8776216a756c3571b7923164628a4710ad2fb6419822317da2892755ce670e4d3aa660b8a4494a7200c5298ea794aa2862752c08501f13a8e69d885a9d43215c74fcd3b10f13a765c488389d3732cc5224e998f963a1274bc6b510b63a5664889e29d270ddc07b49ef93de3042748c7c50dde1c7a51bca371ce93a3e07d85ee9d1b1dbc436495d92ba27e419d872107c21f0c4464e8b870602141c24e8983923042699cd3312b93a1e2e48d469d0b338c43c48c793fa231c741ca5910f13a0673a8cb313c139fe3fc87649cfb1dbc37f4c2588da309401c4a37946e20da73dc5c5109d39e603683149cef07d43904e758a961aca739c1f5106639c63908c85990a289a737cd290b1539b619d8e6b94b2258651c89609cd31c84733ca591ccb28e44fe4e6383920c4462c8c129cc301b47244e5f88ce39762a585a5137a233c4f086b29cb727144f589649cb3379419d8a271492257a72bc9bf1492289a72ac467087233762d28bc30b1128de66e8a369ca70ed442d4e51839230ea727c9bd119e278435a4e4d86d620f2725cd2b1465392663a858a9c8f02642d34e41919e023c7204e4593620264721c8cf1c8326f42d34e379c6e0c4a71fc4390b1138f61da83109c77152c71cc65f0d6538de69589509c6b1f1c43c4e3388ba12ba718c7c3111538be1ba83509c5b359c6094e2b8cd23872714c37b1095389e0c286b89c4b1f0c68f48d9805213144ce88d89c47359c3804e21907e2f7c3804e1f8c6a21ba70ec7d510f1386e37487009c33225c4364e17912e21aa70acdb9087231aa709ca53119e27b43804e118faa1c7a707c7c71c1b19a443c4e0b8c42162c679885e9c130be45e34e07970e379a5decbbd144938161088804970f2e1c4f84e0386e20c8a700c54b100537fe2a5880a9bfb119c3924dfb8faa1c826fcc4370dfd37de217845f090937d6452886a9be7188442b4873914a21ca6f8c60b10e137be3b788709bdb07d43924deb8dd21dec21d86fe9213257452a89089bd3119c2d44de78ef221626f2c2f91065378e1da83229bc322544354ddf90ca0eaa6eec6e91bb71dc437f4dd98b5211fc06348b7948622da5d8cbb10071375e04c85a89bab344c2414dd38eb61d5c27684c49ba301a41894dcf80da16326e6c72117372e6c4fc4dcb80c22e3a6e4c1ed0e41371e0dc876f1821371646c80289b8719743704dc1876a36fe6ae885a9b7b324c41d4b89971228da6ddc06d0b1536e621c86fe9b6f359c37f4db586d220ea6d9c2f7116536c663586fe916b10ac25748b3916a22ca6d7c8371b5b28cc6d5c8cf137a36a623385a49b4f1de442b4da5971226d26d0c83700da368451e4da3949e3686465858a9b3f01b41894d9d8dd21de46cdc4391b331bfc6cbcb8913e1)) (q (ReplayFast.packedGroup 6 0x3f161f78fc38cde21f27e0c06907860c4a7dfc13b0625238601489dd11c13ef633985a49f771dbc38b4fb98ee621627dbc61116313ed641385071059294e2a58a531c193ece2e0884c9ed73dac4014fb1811e0cfa7d7c7cb16413eb63738b1c916f22dc0034fab8c223ad245cc2df005222e44a44fa9946a3e9e5248a270dce20ca4c4ca311311261e52189869f4b1cec7d1c5dd10a13e8639d884a9f3f1dc458f4f9d836607a27cdc01b01dd3e660da83aa9f2f006c2ee80f69f2b184442b49ff83da20dc51d8a2113fe33aa7c9cc291c8d3e4669d88589f1f0ed4523ca49148e21627c6c5dd109d3e2e14b83aa9f130b241d94f8783f21bcc390497b8abe1b721f9c7cd0f9e00e44bd83f29f0b198c70e4f838a9e2e5e5cb80389f0309d41d54f7f888a1c427bec69711253dee16b81ed04893de60c186b89eef10ac29e84ac9eeb1cc44254ea7900627e675389f89ee71cec73d4f718e76213a7b7c6ef163d3db64028f6b90b2324450d4f69889a1c427b3c3b3075605145da493b8f3e1d9a3dcc7ad12751ede3db802f0f713d9675487209ec70be41f3839a9ec32e4c55e4f5f805a00ac3dd440997d200c2203c4090076101a7aec467106e392c2d54efd949627943138efd10b53d6e1f7867d10f93d665298b92999320c4761887a93fb33244fe4f5787f230127aac2cd04f13d4e327864d00613d2e324864b006108ee11e823b09693d26016802f07ad3d061bb80ad1e8203dc24b8f3910993d060a4819702e20d3a79cc5b9069e0d444438d029e6b05fc2054f2b8a961f143b988029e4b0c9c191814f011139c6283856698f31b9c6c849338e6e38a2382cf4b113631e47a5889b1cc624cc3f682c511161a347a087371136398c7a587050af22f9449987ed058a1004445868d1e822574795882b1ce22a7c66683d510de361c3058f49158139c644d8e631e961c142bc8be512661fb4162840111161a347a0895d1e5620ac7388aa1199a0f544378d870c163d2456c4e719136398c7a589330fda0b14445868d1e822574795882b05f239c43b785711e6939c644d8e7106ae0d7c42685c914d139c60fa86e707c20cec6f2c95f19132924513883293e711f435949339e962f9444d8e6300821a7c201817102f6222c6448f250af611d42dc85c913e624cc4aec72915ed24ce44d87051bca082c7a580410d3e34e4731884b06ae0e047a987a90f622b245858b5315c229d4549827b16fe0be40fa80130dde06dc4ae81b91265379639b884b06f62abc5bf87a9177b075438949f39e9601040bd889b1cc615c40b88c8908062f942bc87050dce27cc39b884b06f62a945508a9f15562ab455384390c1a16245de8de493e73d2c020869f02f6226c731857b08ea16e42e4857102e232242018be515de226c73185791e96010434f888b1a7227cc79c820b0dce3c943e18f55101a38640a98653005e2dfc13d81b703723c6c21c8ad715122afc0fa8e711bc93d5644d884b07023d247a9ce19105e0f4c1744f498dce1dbc43487af0ca6054419481b91e361c0421c89ed15ae2afc512ca55144a37924f9c89b13e53ce644d860b13e7385c437880d109634641c047059e96226c63c8f391e923d2c44d8e6317ca27cc38285bd0b9221bc70c860b0f522d4c5708b1d14ea1bbc7a8c2f31e9f01b44dc858a9e733d2c44d87990fca38644468be51e713d267a5889b1e9216f47a789f29e933d2c44d8e631e921dbc70c8f4f0e0926e64dc883313d628b27a4cf4b11363d247a7cd771e9b1fb41fe888c9e93226c731870510de182c7a44f4b8d3a2f8a7a4caef1b1f1b9c6c78f4788722bb27a2c2e50fda20b27a1c69f0d3a01024f9c89b1cc61c1470c87a90ede21bc30588490e6e2034445888d0d3a1a7c6c3804108023cec57b86e71e6a072438089f3144226dc5778e3f15d93cfe56c8e3f15ad398e2e28cc68e0b15e4382815311363ce43f587ed1cc600bc020869f111e05c40bd8c890ae2194a731c70502a60c141eb495b839210e478d470591363ce43f587ed12b6168470b87a9101a212c42483570b921c1264cc403111d256e17982f11cc51c1641a88530e0a1f941da895b14ea2d4c03686ef106632641894f2590223c9279cc89b11162234346869d0d3e3ce442588490b92171479f8375080a0b147a0c827105a1ebc2b34f3f860a3cf41c04f3991362234445869d0d3e1a3439487350e6e3cac79c8f3d8802010279cc3b5080a0b14415876f0ae23ce479dc2f305e22aea79ccaf71e6a31641ac8abc9e6b1b9c5448a8b1e6710e45e6cbcd10653cae40e8f258ace14144354f239e561c82731ce631aef01045f28d769cc72aec6e5c041080635de34f888e92b7225c70b880d10960d5c42488130ede1b9c1da895b0872398c37f89ed13e62954510895706260c4403681b914c2007c1ba824914ca07b44ae495b9c2e1ebc1da87ed0fd61f946bb8a6b199a01b40a283131e6a256c58389810c1a26ec2c547058fd61fb479187051e4a3ccc70b8f39101a21242de8ccd07a22b6c179804102ae174458285d514de212c1ab876f0dce0ed43e18c59151a0dd46e58ac298b3072462c8e889e7315c45994f338dce0ed43f687eb0f862c5c59180411c2e055c34f876f101a3334447884b10920f4420183570b92171456c8ac114da2c0c1798dcb9bca28ac5128a2114aa) (q (ReplayFast.packedGroup 6 0x19c27481f10b4a34ac4f086b30a26412212cc43f000e262a0f8c60d0b1213a42c580670836146c82441af85e618344df89e30b4a169c35986b50a2a056c20c8d6b11e623b44d8891b0b1616242f6806d00ce104423e84ef087e261447f899d11ca22cc05084c703e206ec12c81ae8833183435985150832421c4d889450bde17b408384e720931bcc3779048a10f10642c5858900ce11f42779070a1032bbc1f09081151a2ca45548b2b05e6420e306905712be420c4d890858dce35aa841c58b0b1201b421c8a6f160a1774426835706ee2f1c561508195e60f8457a8aa30c1a0bcc82f86e7191223cc793895f13c6232c35985150b16162403684390866298454485dd109a0d5c1bb8ecd150541fe2c38316a0e725ac306858b0bda162435a8133008a105c27490730dce2a0483ec2f3191141ee8308a589e7f223c79f5065928a28146c687569e7f40bc8328adf15b22bac5708aa115ba2b6c3068f3f18ba25ac2c4858b0bde17b4219806f00ce41e447a8d2b14ba278443e88790d6a057428f82bf206f40dc08450798b4e1b9c0b08c890212245e17a88bb122d3cfe56c8adf15ba18344df89e314ae16942d386b30d6a21f443c851502b60afc46188df135e246483b85ef139a26d479f858908f610ec3e5854ea0ef056c025812b021141d61bb884aa0cb41945515073999e146c3738c8905fe22ec4d088dd098e1df44e2506595de419457b5071887e2614837c6f3116541b61f49038a0d7240c474506595e6419454350699ff2419e6448a56a0cb40bc578905f15e9418e3b7886aa0bf0bcc3069057137e278c2d386b30d6a056c82f835906ca346c2f789cd20c31b9c4784d1b82b6040408381891a36028282fc6e703920bcc47888f3106627344658c7b0bde17b42c58f1d0202139c03683b720bb062482dc8c11241267e0c484c7133e248282cc0071321415e1798fa6a0ab182c435505385e631746698c89062a3c7437586ed00de019c1db88b31b8a414630f904f88761622826c6e71ce5412e1b382f31f51412626388bb13413ea67d4883aa08f3ea441b5045955a410e555865f1551410681a8838a07f2c6c58c865f162d40f6539903914e140ee48e8188a073183435986b519aa237c4908189025604cc2f7858b136a273281bc9151715335e35a8cd70c3e2ec281aca8706ce2a8a819c839206340c41b08367153d40c6540835d150540be8179031167219cc59550318cc619a4594502f96a22cdc32f8b44a05b0be419d502b969a18445a050298a5614d4259502784ea3d9a812c5490a862ec2811c499093e20a2810c0990b55407e80f8a8306d6299280fc36306c2298280ecacb0ef22b2280dc179024540662288716a02f0b3416881b6a02b09d47ec8766a0273f643b25011807e14c43b689cb04ed403e29a84789bf71bbc6fd500da0122b52805c3e7157940267fc8abc9fff3ffc803cb630ef22d6a802cff9159a38d4565500396c62da4800c7c50ea93ffe5b18ffb16b53ff637387790dfd3fee37486fe945f28bc5ae877916a93fe61f3887c9fef152c00984868d4f14e43538fef80761fe27d9c5390ff21a9601d86a88d431a9401e86a094ab205440d8764949305f405b4a439cb60cfa520c44b095928e60be80ba94631f145a44a2f8ee61e0c5a94a2d94e202645624a2b852a1d9a4f5c00913d528a667a885894431d944e587c0942f1d9c38b89c983662722507c1c9183127ae03f89dd864e0c9415181e693a317444e7c72f109d272e3b2829b0ed9272614b81e4938b071c60849a5913a3eca4bfc2c11fdd00a64bf8028800f25fc003494d92fe2532483c97f120d24c64bf893091af25fc46b403993ba00e245fc9dd117d268e4ee89a491bf285c46f48c1942e230245eca171179267e50b89a2917728c445d4929946224a2481ca31120523ee51888fa91ab28c446a49839486283a4c0ca4313a125de521899e927f290c49f49279486249a47cca4311f125be5208976927b290449e48ff948223fa478ca3911e10146524805092d729244e5494f949225aa4a2ca5513910a4e4c0829291d726044754923930225ba488c981122110764f5841c827f27ac09f48e393d6238a48dc9eb139d23d64f589c4835f28840d74833945e20ca479ca2d106523c6514883291db28ac419441d93061072181c94f06050a4e4a28292835f248c0d7413f923604fa028c8f100a123ae47a805091c723cc028403991da00e246fc8eb007100a6471802891bb237401448c191be00a2003c8c1000d22fe45f8006917b22f400348bb9176001a7fac6e91e650fce3e583f29e5b1b9c7964ff38f8a34827d2c37f1f493e5e1bf8f969f3b1cbc73d4c0b852e3e7213fc27f18153cc627e8f309fe31cc44274fef852a0baa7f6c1530cb6308e01783de944f29245138c229fd713643b24fe98a7214ac4164fe7904e14b44174fe588fa200a7f1c01b09653f8626c853a9f930d6c5e44a0b9442282a523ca471075281e00d80f892ab28e44aa48e79492281a46dcfcd0fb600e44738a4311b63f243c0877f00513f7e22687189fbb1e843b284fd0e21291e5238a349fb705e41d64fd98f361e740184fd7972a21b27eac26d0755239647280389fa70a6c13c4fd18d1a223a7e7c4fd0e2d3f363138fcb8786216a7e4c85910ae0f0c1e0862500513f1e15f82bd0675) (ReplayFast.packedGroup 6 0xbcc1c48aef0c1a43fc1c790fb0b9229d481e90c313ca278c53b88f112d61d442f6438f8c1a0bcc1b2806d1b7626c44dd894518f617bc1c78312a1ff072487f85c90b8a440481e8a6b220b279421c9103936a1622880c36518c943fe426835718ca423c8064c6580da31946dd4e8d94ba27a452b896b14b226d417983891d1a2c8c5a0860d0cc623c46dd85ef0bda04040838105096e43f45ab829316be430c3cf886d10d61dac0a98299059a194c13b850905b306cc38b42938836295c4b58a5f1b1a1bdc25e84c10e9a22dc4598dc517160edc0e282d9052543f620d86e90dda22dc003891f134e062435b84e70a26131a746d0ef1d1a2bca87cc61f21ad3a3652e89e914b226d474690f915de18346dd90fb0b9217143598a7714ea29ac2a590b10e5229e287dd08f216f42dc55e50f985e6309a746ca59136a3a341ab8365109a17242e28a6d14d6183471f4e8d839229644aa8f1d076a1b9c52c89f11d1a1c0287bc7d510f543d657c90f390da21bc3278b94a1e31e4c0148a12a1df198c57950ed8b7a2122875c73516d143a61b390e79072438451a50e58dea3222871c1890d7543861798a26a1bf07cc0f78b8ca1bb183c86b50db94b2330c86cc83715f9435e2a286b2a1ab1c5438882a503c9434e3d48824a1a3360c2b350cf815a0d3a866c3b7038a0c42865c571035d432657990c78cc62bd2839c79f20e643167a9886aa1831acc576854b15f542065ae854b161941ce3da886d05460a6438b87670ed611242998d7ea0db131c79fc99d1b8939768558878835f06bc79f8e5d15fd417e52c8a5d136a34b483988f09cbb1be48178e5d20be2db45a88a9d166e2c9c5a290811571417e72e902f20be2c5c5998a8d16522aa4595860d06ce20ec51a8a33147a31744b58c4913d2162c2f7887d00da0414836505fa05e397482f8aad156a2aac8528edb15621f0c861505f85e6431482f90c1169943165a090c1906e28d45198c891a5631242d2871b10f1417e17986f920be21f443c83eb07d21f0c61390c3218243145af505f94b229744da8d2d198623c44f485a5106e2c8c306905ea18b20dc3068a3d1b4227a481c50c38f3e1d94435905590da2fa484b4e5da05e39745a88b37164e2d1455c860d05e641548588b630dde3c9c6448d6b08ba119c4df89e313622c542d386b30d6a162c2c4853d017e10ac25585dd14fd42fe4b689cd1b1a0e6272ed02f1cba2c5c5948aa916560bcc30690bf2162309c59750bf8e521cbc5988e81160939768178e5d217e2a8a860cc27163d42fe17990b1205e42f66138af8a1631e7c435886d0e22142484bc1530ca5241645e89049cbb1ca43979097154e2ab455590b115662a943068e5ca12f1cbc3949097160e3b4c59f50b9985221e284bc72f0e52425c5a58ed31611425e179872f0e521be484b90b90b49425e4df88f518ba297443c87cb212e2c8485dc06d0c1a162a85cc46716062c3c30687cb10f2296452e89b511e227a482f509791ea34ac52e89e110fa21e41f583e90f9640e45904f3f835e425c79f8afea16f3fe41f38359216b07d48594f3f9e7e2c0282ac7290e5e2da458a84670b4a3c9c69586ef13c22d8c73a879f20a93cfe79f8aa2a16739ac81650b18e5e119c55250af8dde3b1a79fcaf5205e2bc479f8af2a15b0f9c19e4f3f9e7e2a1a613c6ef0faa309a854ca5710f13cfe85486ef1e7d42a68568afb0e521ea4388842b2152119c2d289c311ea266452e848310f214f43e18824a15b32c452c8d2d0b4a119c854caed15f2113c397879f0e213cfe17985851e4e32246b588f3137e278c52b89511236169c43e88791e7e06e485490ab8f962bea854c7a9214f1ca43895097a12e2a8a852c7d51db5425e580909715e1428e3ea8b2ea12f425c54350998ba612aa84bd02f2132428c52c8cc3212d428e57e836710f220ec5198d2b0e361692850cc891ab5427e3ea8b3c835f06bc57b509d8dde2d4a822c7d516a506be3508389208a06ba84dc3eb07d22ec284cc2f31ad628cc84c8837153142661798d6b1466425e57e909586ce20e2822d02f208a2bc2849c0bf0d6941168228af2a1230be4833508f909a0ddc5345045a08a2bd2846c5d521170ddc4265045a08a2a8a841c10717494116543904505e61b9c6448a5710fa2c02824c901014141160e482f30b0a1b9c6b588f319123c9c4f0895111ea246c52b85a716023cfe0b383e910f2148c46f88e511fa248482285ef0d6a040479f504585e6184c3078dc5076e0c5c78e804506ca01ca79fc38f03120d9478e41af9e7e06bc56a41f192d641e42f741af835e40fc8449083208a07c48298b3883e307c432f8b3320922a32844cb47165a197c59d5083a08a0bcc1f09089151a2ca48418b2aa1132bd420cc65f15e506be0d78419163a2d5c5498b47155e2cb459d908186ce0bcc306883b146a28cc51e8c5d191234ac839c9e90b4a417e84386b2883310645458aa720962c8a20cc41916662a345549049165510660f88419156a2aac41b8a35146628f462e8d2b13d2169483985a688331064829ca8f168241260e483671076414c51a441985e6183482f8a990dce35ac47989e1146623d448d86b5107236d42d385ef06ba346a0f8ca91169a412c55641afa1022c745498b47155e2cb459d860d05e606bc62e896b1912162c2c485ed0836)))) (q (q (ReplayFast.packedGroup 6 0x19b4337887b07760bcc4b4839905720e6c52589b50bce461c46f8919231a042a8c8c06f062d463e17991290626019c085518d80de162a8c3c0670b1546060d79181230e2bd28c5cbd511d932b633d8caca313148c2d24d2f8cf634bc6825187950e18847578a4f13d229146248a4b12aa0fa41f582f3077645f41b2900b14d246240e4831700ce44f48c35189a26a41d4578914f1c19461e5c5917111e146068c08a91153218846ae8eaea3030fa41f585e723022d348c2c3671072460e1b382f3077628d45198c9119a6253c7578859213e3c74894831309f206ec0338dc511ba22ec6b58913127a1bd40858261073d4606889917ca2ff07b422e8726a2fb18847578a4f13d229146248a4b12aa26d41f483eb05e60eec78e912920a60c4c0dd8067086244f6336913c886323942188b8a835f06bc551517b8dd22ac28bcc7cb156545de437886d0f6a2ee28bac8e51716430c7248589087610cc6e28065116d45ce4728b8b2186392403580630863371421888b6a2e31bb437588b6a2df19a42d341af835e2bd28b6c7d5169106be0d78afea2d7430c6dd46b192b2243c4658957133201b400984391c7e1ac46b9515d88561c52859c1f5216621ea884c1b504ed390641d8a3519a6414c8948a3d13d228cc62481bb18fa45741f583e910ee335a0d7d1091c8206ba8b4c06f00ce371446e88b311aa459e0f78017044539067208b00a2c717748a251358b92422a720ce41226a458c81a8a98a2cb338c43e5163a26a3904889513f8dce304a66bd13f0312335a10fc2f3107628d4669831500da019c8299129147a27a45198c49147623244a7887b10fa19bc336916122b223945c588d1123a251c6e289152186062408586bb074215142a481a7002e0b8410f516185660af41105159907628d462e915898fb20ec5198c4910fa19b4337887b146a334c894894f18ba06ec1799161038a430c63e5161a2ae45842c484151911458645e88bb123223a408582b90741457641d8a3519a644a45198c4918ba21e443d866f0cda0fa48acc8e511d22e2c6e290c30862455c45d51359c822a1c8a09134a2af019c7244431886216228a8ccc312d941ae19e8fc720d6028a89ad10d05e621f41f583e915fa20ec51a8a3d199e334c4f4912920a6335c89f818900da454489a8312a27f247448f88e5218644f666a86b2a27320ec57e4e41950e44e41ab835906ca2af4534913d211e17744258af100422bb433489c114b221e48a781c908723954305886f10d61dbc8ae8707029e052c4f68e4101dd44e689c9141227d45568428af6a27f2a1c89f915722b229648ae864122c2455457b516190de0ed4543876f05e631628afc4390e0d45766668b95229545664f889551e3a44d61da913510dd455e3e1838910da21ac1da860b0c823c741eb895112b209f414f8c49119627a4806887d07d60fa48ab8a69211e0ddc2ee884b15da162421c914ea2af1ad435981870a7a40944158afaa27f44fc0e491570cd245648ad879f0f5215e459887c7165d456e2bc8b2ca2b307243e1838910da21ac32083d7053e2bdc8558729104d455e1798389201a2bdc8a7884b06ee29a48a891558f3e1ea48a9caf91c6a2bea8a8c86d10d60ed4305914ca29f2bdc39490aaa29b01b41898959119636ea89fd14103922bdc89f879f0f52452e57c87c715f544fe0e482f3227e42da8a4c6e9165d451e03684390b2145163978848a28707b46fd5139a2724506334913b8af22bc289cca8710f229644f8895520a644ec89c83eb10f206ec0e48a5912aa414c89482f314ba27a452b894f13e22bdc8a091350f3e1ea44378af915f60ed489883130736019c0ac88bb11ba187c2a486b6a283295c4a78a5912c20bcc436913f076a2af41cd8161067944ee543913b07d221e452c8955225227c4179900b228244e678e83b52271450652d8a1f03922bdc89f876f0f522bec8128802a27f29644aa886d10d60ed4305831320be01b4578913d94d21724847513b8bce21e452c8a57129e255489482f322760ed4189839b00ce01b40858919122624740c48a5d13d2230430f86b4a2772a1c43c8a5913e244e6437913510d944de402880305b6409289ac76f0c822ee45ca87b515f22bdc37481c90e0144ce394884aa2631bd4478512f943e26da896c26b0ecd44ae04c8a60a2530bcc1dc806f0625449e189812d073544963798c88a2471d5c276875aa243245449f8261073e447e023810aa23b24fc5c5511b8f461c5a88cc0130911445e3c28549100544560c486b6a2270d9c57e51118392307c78e510f83921c1a886ca59221732fc57e5109a1f606ba883c7cb16cd43ee2b98aee996f0ae465b50e39c362c7a0d7c1af1545433637890cb8de62e320d7c1af15e940f63778b48a0731bbc6b54e8d8f8e2e4a0d7cb01219606bc5438e8d06ce40e4331866f0cda2c645a1903d167620ec51a8a33147a31746698c4913d243ec5c588e5123a427c8618dbb0b12162c0378baf09de438a861c6230c3e2eba84fc36720a70bcc8665039950e0d9c577883b146628f462489e910f240e481e8b3b16861f0c861909ea07b20d4829503990fa0fa41f5838f20713a3657f8e8d21de40f2880c7cb172543fe2e48849109a1ca41bb8b3f0f963d8287dc3e910f61f0c3ee90c3167940f65798afd10f21f0c43e83e907d6) (ReplayFast.packedGroup 6 0x17d28c7c7d516c144560098484843f087c5434cbfa04a445210fc21f231e32fc43e836707d20fac84a8a35147a330c66989e92396465c68288df124206248e8c6b909e21ad265fc36710fa36d48c08a35147a334c4b589e91ba215cc5798d05224e2ebc3078cbf0d65442e009910aa39f10ac88c51cd840a0d328e5c87d07d20fac17983b91f7e40ec18951c58ae62bca8dccb9510e1463e892821ea2e719a47204fbf85e63efa892c5730ae240ba720c57115e1087e10f8af499af449c8dc84f1175d0e3e1f483eb18ba4494218421f843e43bc5438e4115de21f41c791731681087e8c7821f150e335c8e28aeea3931e7c43851c595fa45ce43e83e907d634148b94cd799ae2bba7dfc3b91f7d335e3118afd10fa0fa41f5918119ad087e10f8a8698fb430c5c5421f98fa087a8dcc877224e200c27c8bae843f087c57751b7971624fc130421f8bce2bf4336821ea35310942978474843f46048619127043d468e41c8a33173e38228c7d18f23462a1c577887d07d20fac57e8db522e628f44f4913ca34731f454351998f3e1c5a63ecc7d15dd374617983b91ba131f62f3919915fa01b41b282f31b6a28d46698c7d062946661f4866d0cde2bf48b9c06d06ca0bcc6da9181146a31746698315037645ca8c7ca87228239065778afd10fa0fa41f59181231e335e84a8a3d13d2335a10fc3671c82087a8c7c36710762f74894518186ce46628bec3bd10b20a141cc512787d60fa45c5510b99aa148c24350ad85f242b20d7c1af154543fe43e83e907d6216c42b86b3227a0ef42798bb0974307d45d0499f89f6159a3a8c1c70f1e304225dd0df0e4106be0d78b00897312e42f641af950e12ec8c081af06b20d9c1b2875122162ce45638b4d14e6423487f8b1b10fa185c4cf510ba38e2b145a08a71221643fc7db91c4933f34ec757475195ea12ec1b29181035e1d448db899ea2172b148468a70933f444c25d47519f6e3abc5258a45149e251462489e915e6198c43c8aef0cc626d41f582f311e217b42f7851f0ea2106c08085890d6a1acc277899ea1ff44d48174fb78c423eda25dca8709762bd265bc6f11175242e4a7890a8fbb185c8cd44bba30206bc25d9127238e46e441c8b41196e254463d8c4914a21f7443e4cb7a38e449c8be8585141e2cec87f8a71196e30e643e8a57192230e287fd1c7221629146248ce721fe2ca2885d1c70b0a30e225dc4bb18f629447578c1f8c222bca25dd17d183e0fa41f582f30776414c18984bb0c22198c7578a45149e251462489e9231e3abc52789e9148a312481dd13d0d6a2394099903a89770f9c56291a9211a12ec5384c1f983e18448858eaea31f46ec6dec663227a1acc5c58baf197f139c2f64c1f968236f460f8cbf234545f617983bb22fa471c58c86211d5e29144b48c49073221ec43e8c57057219bc8c751c78c22198c8e2ceaf1a7621f28bed17d15dd470e0b0804b0215466e6de8eae9f830aec158822493a7059c0ae80c892a7058c8cd490b808e0e7c64482b72359089e17983bb1d5e216427c82270c5a04dc09d8fc11216032a316c62d1182274a113c1c520a60a2c4a98226a38304ec8dfcc1f062546f627c862d13aa46640145181a30243ea61ccc39224f0bcc1dd912698730bcc1dd8eaf10b2189461c87dd10fa296452b8a5d121a25544a789e91e3a0c4c1cd8399175e371446081bb008e466c4d5893d11fa00cc01a816102b201cc13087730d720324009854ea24f3f345258a4512aa25a489351bb9f9a33d47e04cb78cda19bc17983bb0fba292c522895512d23124189839b073221ec0308cb68fbb19b433782f307763abc42c862518722ebc4708b8b14221f7443d8a5914ae25544a7919b07351f7617983bb0fba0ae43e983990f2225b44aa8a0e98730bcc61c51b985e60eec51a8a331922334c4a78c491d5e3f341cd887d0c4a19bc8cd50d78c4a435a8dbd00b211e175453451b5808a169a8d7cbaf235e2e2a8d9c7d516bd46c60e2831691b7247c5c581890a7e1ae23edc0a9008112ee1dd82f312aa0c4c0308fc11e3a06ec82983e907d6236c5268a45149e282c4b48c4913d212ec43c91b1233637141cf893d0fb623928d8c87907d20fac17983bb0c4a44f45c587d5224112ee1f483eb05e60eec336887711d22e2c45d8baf224212ec3bf86f50ea9236e1dd82f312aa3f0450790531e3a0fa41f58eaf10b218948cd8dc511c22394508866d23620e7c4918a5f10f2236c3e88790a36325547e086251b8a24f40dd91ad11e146be336913d19aa189482e86b8a35b1d3c13051ab8af22c5a8d4ca4b2345442e8858a4aa34f113c38c47db8fb609828d2c5731645468e52c896d1d5e18947e683e907d60bcc1dd8f1d20a6466c0dd8baf11c20e7c5c589430cda098446d8878a32f0fa41f59196a3433c74829919f83762e928cec04b0b4d465e41d8a3519a6414c5d78b8b0cda465a8cdc2f320a60c4c46080471232042a8cbca5913ca247c8cb8b8aa333307c84f519799aa062435c5181a3022c028c9c15d0d6946060d7918123262bd23a9c2f3149629144aa88f112d20e6c1cc81ad0ea6098401181c50216019c18b518f85e60eec46f88e51232463c75788590c5218ac6e28c39a0a60a1461c8950a31f0bcc5258a4512aa25a48c7839aa32b1d4c13051938c423abc5228c4910fa)) (q (ReplayFast.packedGroup 6 0xe3443d512f83920bcc8299129062a2ebc033910f22e23ce65e588ec93b72e2c82991291e72276c89791d4a42f287c401521587d2484e3e9887a992f1ecc64b5211887237728f8c435090531fe8b98aff222631fc8f848e385e6019c08388e2a41f1914437520d8f8e21ea905c8d1002d48262a69207805226ba8c8c5f50bda041c0808615174945fe17983b92321443e21d8785221d335e38d8c88871f444c8f88afb19ae2bf441c8a35147628cc6698a1f17aa3124829838f1981276e46f8b8b13b619fc5d78435223318542c4438f8cba0f8443b900b14d20e3c57885c322fd335e57d911315fa20e451a8a3b1466334c50f89991892414c6e88cc115da004c88c8cd6a3e3444c57d91f115f9446666a8521090d335e43b909b0a8e200c27b911898ff2bec66b8c7f0cba0f8443b900b15fa29a41b388390bb228d451d8cd317aa427c9038af122ff02b41aa917f0b71481e41c8a3b143e28d41c7c673071e44e687d8af299af2bec1b28cd718ff44e463f8a3299af0d94179887715fa20e451a8a3b146631746698a1f1892427c6e8920715e215c45778c39076a482466b8da0a41319dc66a8af3100618d46f752079ba219ec3398cd715e636ec87d4d518b9635421c7c67b19a63174179912919ae461c1c75205a0822bf2771c7d305b63b8a901d1fd24023714312878910ad480631391ff877e216a4c4c98911b947f61de91fb8f162162788cd2d136a3c442d34e0599d61e0c7028c10a3f3296452e91f7936a34b44f4858b2126169a8fac28f10b13b8e771887aa3e71bcc0f78720a3e320ec8f7ccb3146547b621084fd08a945ce8b98aa2a3d7119c24151e991aa23728e3c5a5237743f4241503985e640e28d6c54909ee200a8b9c1af160141fe22f85a4835f06bc57a4eed835a46b23a9c6290c56476484d42b98bba273a10fc8e112860eec179821e843b0eec4a88c7b1892294443c8eaf10b21f44314862b0f16426a0d7ca87043a0eec17981af1dda471c57786211d5e29144b48c49073621f462b887b02ca0bcc522896907320ae401c88df128624643a9503b8e261c5c397845299eb33d47574eed87760bcc1f583e915de18847578a4b148a293c4da8955189227a461c858b2076198c3348d9fa2762bca61cc3651b3d254e67a8312843f30644a9907e835f0874429821f035e22b48b98c389d871ca46044c3998723b0c8e391c49d870bcc1f583e9201629a42ea8377109e1ca439a8af715da1b9c6de88e51ada3bb26dec7df08ca3b0c6824c398b0a0d946de91c7187136f6179836523760fac1f4857315e618446de8eaea3cb31248f1ce1d15f146c60008047236209828f0c21b1011476616e878b100945ae30891699d5e3a543594dbd949629145278955128a31244f490531b7943f66958992a1bb008c179813302560c5c83fc39f03760982776c3bb1d5e3f3442c86250f1e371210ec21d150d37c607a80f70292065a10ec21f035e37c410e8afe997f172442748db811e169a149d10115a10876450821d15f60bcc5778af30cc618347768a5914ae29744da88f112d627a46dd91cb0bda17bc73a84b7020e0414576829321fa2be457b879f0e5e47643b5421da2d6437457d8aef228229a452e89e914b6287c52c8e65132e255449b89f114ae0bcc65f88db0f9645a4576854b1cea2024401860b043a086c3b7887109120ed483f516986ae478a46dca5d13d2296c50f8a57129e29644aa82f320a644a43e5916915da152c73a86b91012200c30590c305b61dbc46d887102b20ed41cd516994b225548298a5b143e399449b89f105e645a485b4e93815a17247494cbf94d20bcc1f583e920160ddc65f87cb23c2152c57691e38bba47a442751e194d2478c5768e751012188c16e91e0a3c71774427872f10122bdc10b8cea997f402c1f483eb05e6414c8948cbf0fa245a45768e7523c3430c46d516994d20ddc23d85dd109e1cbc57b81c90dce445c67883150e0610448b44cbf9716237c8618921197d437686e8afaa2d70bcc1b28afb21ba296452d89b512aa287c8298dd115de01b418a81b9039216348b58af70856478c337866d17161f4c16d91e115da152c40451e18e5e478438c51e380da0d944aa89b5062a072457b8313076a36ec30591c9217943768a08cb09be315cc6f88afe9ef3119c59a4f3986ca37448298bae9be3087c0d790dd23c6228452c8afb14ba27a452d8a1f05e60e245798a690cc642dc2ea86631cca25541bb87cb23ca0084576854b1012200c7bc876f00be3ce418b83b51be239d279cc37704221c9c233845d15e202b479c51e58baa0ddc427872f20c3418457b4f799ef203e28f1c1af23ca087a86ec1af043e228405e91e515f600743e58af30cc62bec1b28a5912aa414c6e88a5d13d2296c50f899723c62bb4009854b0d72437424388090ae206145d782db15e2118c5c551e394ae0bcc2e891e323d31cbc8f351e395f6296c50f8a5913e2295c17991e30ede33e48f3cfa715ed478e401853d096a10ac22791e2a3cb22845798eed15f5478e8878af6a3c31dbc89b51b185e60edc8d851df8f2e1c428cdc6212335477638b91db93921daa8ecc9c90e25475e311918ca397184c8e550db8d6a1acc0ad81890a92416a10fd0db043e2bd28eac5470eea200a8e9c2510731472e08085ee843f087c57e519792d6) (q (ReplayFast.packedGroup 6 0x113c067860b0c8e3abc3dc8a4b0e3225540dc8c18819f113c2cf80e7019e0d3a113c3bb22222bdc57786ad017a007452f8aed002620e451a8a3b146646041134e9b89f2238410e8a1110f21d243c84c538ce636a2113d1551922266462488791d5e089c8858ef897bb242c8b98bdd18a62bfa660c67b1a09314e1798c53076a330482585db0bae29a4576806d18722564465858d085610e457b87a90e521c42660cc531dca3a6c1da88a705e6402c847884906ca1ca457b906318b1314e1798cc12096176c2eb8a6915da0d940368c5318ce2bda629c8a718a5412e45382f32016423c424836500da1ca439a8af715da319e0e48c669dcb17345774ee38f5221aa768c67710f13a6e3228aee9aff1dbc3cc90e2998322946c38aee996719cc5964bdd921645cc57e8bdd15fe0d9c1da911115ee2294179836707121ea462a863502a60f5c14c82a3107228d45138af922361dac3b38533084235fa62ac7a91be930d65138c7297bb2bfc8258c5515ed297e2b28c34921b2294437490b806a2a1a3a9c06d1b6a2f7418945eb83420a04130421f8fa2118c768413fa42e293209bc1a5039d00d609b9173006a2bec09f8ee5043e0eec17986ad1d5e47f42f586290c5600a45d789af1b3e19f433d8b8b0fa60b6c90a8a5914ae296c732894f143e0e6415a88090e4e119c2a6421f8d5a087c52b8cc0843f0eec1798c91129e3abc42c91fd0bd60e6c3c481310c5904fe01a8afb12160eec52f8a4b12aa29146248969149a287c527821f07d23a6c3c4878b0ee61d4c4868677224e426c49f806f21ba040409f490d843e297c5258a4d143e29144b48c491d361e2c3c4895510ee367c33d8cb323c11d4e43b8617121a1d4a74dc3bb12aa26d443b880319aa449c3a98e9b1eda476410d917f175d3a6e277858899670fac1f488e905e60eec43b8753224e26d44788e9b09de32cc2c791310dee019c45d4e9b8ea647649134cb3804e489210fc87707d20eec1798a5f149629345228955143e25a4624912918320c4c82981bb00ce32cc74d88030f121dcc84d8677043d3a6e4da83e907d633542184cb385e60eec4aa831300ce414c89486170c52087c89891a094bf3abc8978617121b19ec6cf490b806a2bbc2b98af3097319cc720421d8c5a19dc84d41ad9222271a01ac3bb05e61ab457d821d10fa296452b89b512aa3994648894f1d5e21648fe839907361e243b98131118223845d78919128626ac25c8617006a06b413080330fa60ad408580670e4e3b8c2a6847d0b1906b60d688f0806b00d401b91b1021512e60988dc51cca0bcc356862d0f9647cc25c421d95f63a6c1f483bb05e63abc42c91fd0f121dcc10e861d1df223846e287d1128621e452c8a571cca253c8f98261073e12e6083890d116508761dd88590ee61e248fe8eaf09720fa41f58a5f0c5642d410e88c111c224644a187d110f2296c50f8a57129e296473282f323e609841cf810b00ce0c5c109821b1215297e17986ad0c5a04ec09887cb10f2296452b89551cca253c18b91f3073e46dc10d82130fa221e452c8a5b1cca287c485c8090a2a1c9a25cc3e907d60eec179890b149629144aa8969128a312460c831320a621e471a81bb0fa22e2c49f8261073e04b40238baf224222dc30d84b892170eec42c87891d5e47f41798a5f2136237447087d1128621e452c8a5712aa306418981bb1216243445d4a5f9f7e32cc4a845eb8cf219dc1dd82f31d5e47f42f5861b0c3a0e6c5d789231716297c90a51e1a13647848bf5227a31a426a912c91505e60094277858f00ce448408581ad073d48863c18802a307151c4015155946a324475783bb10b213e466983671f7e0fac1f4909b0cee460c8de512f9d5e47f485ac62b0c52426a77cc61b0c3a426a6a1ca45128a17b2490c92314a1243637888f0826f04dc543438f914619142cf86e50dbe14ac2818849093615a209bc38f22e6243457f865d0712228c09b85c10bae24844edd22315e1248631a886b10de3d2415383d7028a052c30486e10a4e15a209bcafb1146197417983892442350c4ed895122aa228c1c4865d2442488c6a189db12a2312490a8959121e232c3568af315e219dc33c87cb11be21247b089210e5e423c576857115de01b46b981370b15276e91188a315e619dc33c89db1c822bbc1798af7039244bc18a89011716449c0368067014648548478a591df22af24edc6790cee228c3568e4115de1f2c424872f15da276c847900b157a42d47b049db8f960bcc61c83b5185e2be437789db11e2296490a52238ce62bca910c6350dbe21ac437921f829642de15383d69dc72e2c8938ee2826f04dc0c549c191de19fa486c38f22e62bfc57d89c10bb617342e085d714d22bbc5788aed121a2964658490d802601b41b282f3136a24344aa88f10b1a031c18a8dd120a610d420a8093233d270657d88a30712270457b81c9216e423c8068abd14b20d644f889551daa3c7457c83b521c33f5c325886ea16f2bec4e08af70392228c1798365196229644f889551daa3c7418a83b500da43d457749c1a16e228c8a286f9243e295c52c895505e6423c57689c115e215c45778c39076a30bc8708af8a43f21e48a7884898cf10e46334ed583923b521c7c38f150d48764d4854ca4371a3c345804098ff37746838e34871f45cc63f838ea433) (ReplayFast.packedGroup 6 0x1b4633533781660d3a99ac737183533d667a8c18a667225c446533182ea02da997c17502454cb63398e34a65720443704c67887231ac63353298bae2122993c467264b197c2d25323811e0d52990c0970cea169a98fc4670872445298ec61d10b53e267c48206a63719e443e531981660d5298bc1f31a4901a61e1806906314b2e10382d12595319e0e48c671062304a98ac53d095d4c4e33985a6a623234400a530f9cca33aa986c3fb11194c2e3738720a61319cc43e5307912e223a982c65f0b4d4c0e3108588a603175c25852ff8de21bcc45d52fd8fde1a6444952fb82ba057c43e52f99126205444752f79de216a297ac2cf040d4bce17b8c88a5e32014977cd5914394bb60b58d24a5d706a40cf8310a5d30bf464452e78dce1bfa972c5150aa14b8e2168ba49b87060c6e152e1879a0ca296fc60b0db54b7630b885aa5b7185c2c552d987fa0eaa96bc06711d54b563108eaea5a71f9445852d184e60eca967c929039d4b36290871ea5970b243b352c985a61032963c27307fa0eca962c27907614b0e04f833ca33f07148cf52c18cf6118c2d252bf830603c295ec16f01754aee21988baa57322dc77252b78dde23ca6ecc65f1c8d25660368c61062625444ac8d2b121e376295ac73707014ace42688490e620e02722cdbb0ce63912358c06d0d6124260638909067d48960fa9224a56333542a652af87de0cf40b4887ca55b13d442b52ab808e04228fdc3c123f54aa641d8e4b9c9616a2953c66310fa17bc1f092a581f60eb24b9c3c7118225ca951c6e71e4d4a866d589b0a53f10e4630529d8c52215a94dc51f2533104c262529792ce0cfa8c9c66b23254a5604f85a69dd718847755293918225cc1e2529180da318a947cd6b14654a361da8a46a51707d41b08c9f993e20e2944cbd720594a1e3e28e738dde39ca7e1c3eb1f851d4e1b48752a50b2264445528389de13c42c45281827a04e42c5527f8fa219b443c527d8f9621fa93dc7c310fd087e33d821ea4f31a1c44752779aba216293ac3ed1f8e21ea939c2730ecd49c6648885718ba322437d8588a4df0d9c0e486e91c4149b60e48e20a4d71a445f14ebd8dce07d4816895f12c6333c464899917aa1bfc11284890e421dbc16b853d1d791bae37586ed11651ac60e486b1062949a62e4926786fe21320d6c1ad018d35ce233801300da255c4a88959133234ac465890f090e36a42c58d730a7a1974305818324cb1b8442086dc945328a418952638c522e92930c8f311ea375a71bc06d1c6e391a92fc0f901ea49760b78196a4b736a47d389bea4b3461c0e581c300de495e21d843317492f0e7238bc31b7549563778ec4a4a7026419e896511ea3b2a363c19b032a1b1c0b8888ea4a305cc0cb524f8396386a926c7a30f4200c2925c1f50de20cfc04e88baa4930df4923c08506494916016802b0f7d490e2d492419de21c9291fcd13090d48f639a84b4a1fb119c0098dd721fa121a91dc4270a5211e291cc46908d62e3291bc3d307aa00c260ac86d10d60f4c1ea8c149a9321b4435871302a6352291ac9fb0e4948ce1e783d11ea600c4285886aa46316a4917cc89137d489e1519226a45b292c42c4c6180da31842c6522b883e11e2914c5650dc9489e0a283dea44b27ec3904f399e723a2290bc14707612efe5df895ea3c30eb414c83b287e70bc43738e8903ea27b460b8b9f0e420cfc19d816707e531064018c41107146f615a81a704bd46de1d683b105963f4a8d8c1e10e2546866678a1aa30b1ba479c8ed4a30320c4188438f8c8a21ac43782a7071e00c4283917f8db61b940b98194871f052c0a7838ea2ab0dc460e834d00a60fe405b513187f60eaa897c4e9087944860f091118f461e841918327029e00c2885c6ed05ea23c25d1c1c3174542561e08ee98f1e2162702c6ed05ea32222a3c7830dce1f2c702887b10f205ac84a85470e3e3cb477489fb1cca13d46678c91143a304442c8803027a0a346e28cd511c9151e3e58e0510f6425443c86e70f06151c50e8a1b13e2324460886ff10ae2164871c4f5027a0a3486e4fe586e20d322a3c7cb1c0a21e4290854710f642540b586e70f06200c47288c3135226447f286ff1796293442b84f10d5e15327f2c521082213bc23686690a9938163e586e70f06296452b8a5b13e239946488a1f18221bfc6758e0510ae2164402828d09ea0abc09e88b88a8f1f2c37387830a8e21e452c8a5b13e2287c7f286fe8a8f151c3e586e70f06287450d8a1913e232446248c110dfe215c42c887b051a10dc09e909521bb2ebc77245478f961b9c3c18803100a151c23e86ff13da2f2c6248a4d10f6215c42c90951dca04f41448baea12b1f2c3c182bb056233ac4fc8804a0c72e7c6b5833d06761bc40488095171d318e1dd86170626318c2c5504b82ea02d2772c5211d3705ac5c54dd1867a0aec19f4bdd88be16a25d6c06105ee0c4a52fc733003612c23eec6ef1759089e3798d6a843b19dc68240cf819e2bf41b38bdd07d20fac3ee9184819f2f748b980cf0d5a2bf457785cf14d20d941dd9095230228d45198c9119a6312475788591ba213e484d821d1a09033e5ee83bb07c2242c3fe91730d5a444c8058afd15de444457b822714d2033c5768839146a28cc6488cd318923abc42c90531f7e46f477c8e9b22aa36f2067c72b14be))))) (q (q (q (ReplayFast.packedGroup 6 0x1004a5d54bf8d3a52f63f7888aa9771fc444651c788ce10e42a591c6a9730b4c3fb4dc385e20264036835b1792257c4b28c5d121e23d42c5860b1b852efe5df8bc8a96f12c4259850308b152d6162824ca967006c126540985a20102927cfb710ad033e18280ce806b083c01a46b186ca1ac2485c875121506be18281ae9c6f15c4a0447f585e238da3f9c77d249d19563f9803f0fe91946328802d0ca941e68ce907892df0f0c4b740cf841e033a01ac8750069318e1798c6292170c1448541af90ea06ba948c2f3252149b61b3926c9c6f0d6c71b53bb8dd24eea808c539202138463778e10a25f104c8974eed850a3bb2884c2c922114d560d99354a097016482554b1896214a425a533180b24cc2a57c1e50e2d52b648889baa9570ddc15c54a99466312470754a785f2289aa52c0b12671528e02f8324a94300240ed8f24a93f108c2b88452a93b19a423391c6a937198c43c8a5d13d25252a4cd2012135525e42d86b505224bec29f54958cc61844359549380c20c523e9c2b10fa552469778802a91f35142f04ea78a961f147538ff2a91b10a426e548b87f60d32a44c5ab1852339aa43c0ad06de0d42645c013191639e263ec7cf18f9521679293fd00124ce28fbca4b23ee293aa41cbaf1d3552067cc834c94530eec514547f80da0d6c189547d810a51ee1bc8326a8f3197c2f6547787762162501d2971405366e3738d9aa8eb17743a054738366079aa38c3cd10e1308661084aca8df09d43b3546d876a49daa35c085065151a662e8588a8cf08041a65465801202321f9c78307e5518e2138478a8c30024a30494d929a0b7aa30c1b11e49517e178833ea8bb10e43108d98a8b71bb40cf8700a8b31ba43b88e22a8af19b468254558fc221ec15d930a9dd30ef47745453837227baa28c1b91c4527be41b89ef14694d7e9af883699fb33f419f4fc985e23f22a27ce6710fd5136751887aa89721141a75449a47a48ac259544783d606daa22c377016d510e3bc86e91bce1c04a20c3b503720c8aa1fc1b103cd50f63c38dc493fb27f4390543b94b621eaa1ccd2d0b4d50de127824d036207a2a1ac79910d51f4e3e98808a8671dbc5e854318c3a186c5d7542f90fa059c2d348c5918a26faa16c62b10b550ae31484350b1150a61bb884ea84f1c4438b823d0e895096938843ea847023c49c5421836a0ecaa0fc7d307da21eaa0ec0970cfa169aa0dc78b10b20a2440251898a4a4622656cd2b189232b2a0cc1db0651505e3f0887aa3df20dc33991eea82b10ac388541394b2295c4da8c910b12504642b8d5588563552a07ccf325b5503630b8588a817357496e53e1a7c228d2a04c57d01120ca2a03c5170a4a200aa02c6e71b71500e12894018dde1d5a9ffc7cb19c937be1e68deea7fb0c9c0298f24a7f7061435a53f9913221ba9fbc35504660d3a9fac7711e594fce41b8bdf0e054fc63cc8df4a7df047c1d853ed9366162a9f5c7790e014fa63c68856a7cf186c42b4b898c422e22903d2070a9d4f9630b8eb49b331e0c6cc53e38c423c063b98f00a7c332449efc61710ad4f7632e8ec6a7b719a446353d98c423ad29ebcf2b0c42286c9eacc911d6946862a584391006468437f4d9b8c42366a9e9c2f923154f46644895f17914f3e8339308a79b312465553cb81f203dc02980baa7931dbc41453c78fc21c9c15d887aa78b12cc91584b4a78700e449781fca7831cdc9dfc37510954ef61e683aaa7771dc43aa53b995762bac77d8ae2a6734ce41a853b7801602229dac2750ed54eb61938323029e4eb29d9c32327630f241e58030a75f0c9c19187130e2a053c28593ad854e00c29d5c27307560b4c3b353a982fe0102909c11d00810ac61589212a74f215c42d8789077e37129d2cd2b0b494e8e1bd837d00394e862f0939f803a12ba9cec581273715fc00753998a1a054c01853978282048a9cac96b0bda17bc43e851f02c6011c09682bf11be23a45c58919117645c408482ff19114e4e3318837146a28cc51e8edb1a9625ac62489e9087610e42f7887d227a1acc0b182bf1f054e469c6864b1e9633349c7c3cf10d940de2fa85ed02c604c481b538d90de21ac1e88ccca7172e541ea886ea71327c44aa91810e05435e2b285cb0db537e63c68df892df0eec1e083f112de371229fd0d70d661ad429f813517614e1e0148a130f214e1641c8bdf1bb94e0e02d8a48a5470bc495153818a92187c9a4537f8c461ad29bec34d06a205ec05b523b896a48ec258537b80ae022a9bccaa515662aa42338ec526ef1f145585375911e29241aa53739c122b6a9b8c32700ae3c929b7c4110b494db60a98147075d0fce1ac83f2a4b349642c5536b97363fca9b4c50b08a94d9e3e290aea6cb20dc5138a34a6c719cc43c53618dd242829afca35199e4b9a9aec4fd09b94d6e14f82eaa6b3051409053578c8a37d29aac29704ed4d4e21c8d4aa6a31ec4436534f828e048a9a6c35d05e2320274dc5171d354d2e192832906f6079a9a4c6690d654d1e44c886a974710ec2198ba2a68b0aec95c5343832a1b828b0c6e7038e06f40af9160a68316a429085a6837b30444e281bca2c3437c5c5822105162eba0afc1f322c21c82062c0970b4e057c0624dc38b4e370c06241c7838e06f60de8ba4a67f19cc658533d8132031299dc73526514ce697a834e98cf) (ReplayFast.packedGroup 6 0x2eab0dc4670906266c4794c3781f23fc401043e5986e4c2a1f1c3e307ca2e2ab0cc75711ce27eab0bc1850d6a05a4064561583e61f6439054c98dde5322b09c43928d14d461e99350a1d71dbc5ad83db08b21d942818b6309661dc487556119056209416082950e5a0ba2b07c03b007a1fdab06c5790afa051c6c081250a1a13fc9da4d358aca34d2b05c72d2a9158261808d6aa10707546034d55943e26644018d5509050fd60b59407007225f41fa41018202420ab03c3db095d581644b95a8ac07100c3498892ac0302a41c355ff82f20ecc291829904f124861dd947712420e6aafec91302114cce3f69332abf70eec7dc55f988060102afbc20306a557c61b995f0abeb1a4494255f3880602bc1aa55f1880602a41a94c6380da2b546318afea633100c98c55ef86e6008407855ed8dca1a2c2b455eb858a20aa5fdc53902fe2fea5d9c251176557a6416882505420ba2af3c92911b9579626d9530a9e753cc1d555e382960652af0c8b1111d4b963f695c4891312149728488abbf0934125829d05d557763f78892abb70db4a6355d9805a05242b486dcabaf2c2c5898de71619575679280890056079aae9cc911f29332e1b58013107e332c06355d186d6004c61955cf83b60c9aae6c4010699572e0f193ad0e2d572623985b88daf008407a80ef0dae177a941c3fb112547c694191f0a15f1f548574e4b9c9620daae3cf4d111a57163f58040ab8321a4ae055c381020c92ae0c32501023332adfc6170be556f63068e48ab77020c01855b992c223c43788eccab6f0f3c436829b269e01741d855b58eda272c88454759a8a51d46a355b386ee0dd400e4fd5879e3f529fcc64527f156c644c8fd0ab5f1cec2e88375109d56b61b693ac86c729a41b18abcab574df4100800eab53361c68c95a4ab4f174439a8f0cab4b21b4435864d246d568e0db83232b430a6413d559f87420e7417f8301077e0ef45d2559d83aa1c52463c7d5118e37eaacdc1d3064556664378d1910d54dce56193731519565e3b78e00ab2b39d4582559383b61c5aa18ca5914ae239c4788ef987221d5a768ca3514663244624921528623be43e88ed09df30fac8fe8ef911ca4e9aa18ca331892485451a8c9123fa21f462b867911ca2e2ca1893a6ab230074256558f85f230d2138c271008156363229346ab170a6c436558983ae0f4c194558784021d1280cd58707a60f5480c5587865255fc2cc8c9710e1561641186deab070ec40bb8122ab03197470e557f810e0ca2abec7f7112555ee38b84510b2e55e6438957787a20f3c018557590de21ac1e88c96a03300c464b90189fdf00f47f7557398061d9c5db82a70a021f02ab8c8972adf55ac6c383cf1ea555b6215859eaad7225c9c6556987f6522c449835506e62922745c3231d160ca29c8c8a52721559e3748de70ef22ff2ab2c4671e4d558e091803102ee0f3c13483aaaac30d5c1939030aabf1f9c3f48040aabb1d943b582cd0fce0102aadc29125254d3e1d883ab0c7b05dc9a746398c7a18e401855598296491a9f5c6e927d5555e1d99555828a048aaa9c89f1fa1554691b886d2a9f0a94194554d8d360102aa5c88d28120d52aa4c1e123621c5428593acaa8f305c5cf8ded10620cfaaa2c1f5158d550e36f86e30a0a15a2247c68d1fa2222c169840529ba05c42dc848f0dc555063468fd111160ffc60285b92a7f15f405a553d98e24c22a9dc2a32a73054c1ee532b8c42369a7edcb950ecd25c6407932a919b0ff41d582cd1125148e0bf8fda82bf0d640fa86e703921c0c4f689f7182e2e7c4668c7b26161c9419d833f02be088418883150a46059c144813911ca25c28ddd1bb0b5154de37393f2aa6b190c3238030aa6721fc733930aa89f1f2ca278ceaaa631dac3b282cd04ed54be1658276aa5b18fc320952ba46e3f5a9c5d38b10d554a63d48f691a91549e15280309a1f2f5452d8d0eaa4b19a476948eb88ce3fcc2d5cef10b551096297842509b903fe00684d704f101965d788b700ca03fc47540b181620d529c9c00b016d3b6e76d860d0f964e4aa6bc17529ad548e0a48194aa431dcc558551f8872120aa8ec1170761546ea8d8ab2a9671ce4a59551b955e151c55b551998924c22a8bc543100554562018f3caa2707d40fc81ccaa2346f449e8dc4aa1f006c2f152ab8be617b40b292aaaa1b1a44a85c7eb111554260f6930aaa0f0be45c2528f85f24a3a9a4c76f0a7a2092903c6210cd2395452c8a5714ba26d46968c9113d216242c585a510ae216c9a4843b027211ac3c79206a8935124120c241003954161bf8a06aa07149c4cf550194ae2e4aa7fc3e705f20d0aa7ec5690db553ee8b98aa0a9f3209ca7bc29505d153d60278108a9e709443ab54f19912295c4404e9f9d3e369a0d5c1ab04c153be3ea8ab0a9db10e4a75c4671e5953a617c94e0a9cf2a8417c8a9ea9cb2bd457d8af715de538e37386210f0653866b68856a9bf2b840e48a84a9bb05ec20254db8056196aa6ccae50f062b82a6bc059024153563c18af69dbf10e476f54d395662a9c77b8aa4a9a32c843738d98a6ef4ddc5594fb79f6e2c6c30b8b38a99f06e40f682d7048d533633590dea997149c27d856aa993462c74854c784060d32a62c1970332052400d80f4a9870dd41d981b5040d5306793883308d611a44b38ecca977)) (q (ReplayFast.packedGroup 6 0x1bbc39056b396d62d9c5b08a9b15a25ac63e296af8dde4a2aaa2d54515215ab65908ab32d57373c53c56a38d2a00fc01e96a308155aa64638b1ead4f00342299587036e00bc13d56a5906e2d7ab51d69d0e1a1a5401f803d001a002421586992d320484016802b028605140a088712076114c194849f0916126c399872b0dba14ec3e187ef04f606dc0f68aff27c65a868208a3b17aa1c84b4fc6ef15f15a7634a803f007a0034004845907b600b4090969908155a6e37f88572cbb597458e56998d32182234ac5730d295a5e4f88e652d2a5a4e84e9692ad2b2d4c5968b0b08ce3842b49c7031ffa2ac4b48c1c915295a3e8d991651a0d5a2e7fe8af8ad0b59b441f4d0796be2d5c5b590f71a0e3ff2b36ca332c933124a1dd0f715f146ce5b68b6f106e2f7c7ff4cafa13a5a2c82293f3236527f644f86da8d2b1a5400689fd0e6a1ca422b49fd8d2a00341f089fd0e561c343968453005e13f428193b52d1e50ec32e86850a7259b4a388871074606dc0f68b01195e4104b24566d807e5a32b1dcb6d16de2c9cb368b50a8771a544fe968f001a1cac22984fd276a1c341f085790c1258ec1d487c3036e07b4580943b17aa5a12b47c72b0d321fac2bc963a93fb1a5401f800d085611641ed8457005e140c9da87392d2a27f434285392d1e07aca38968cad1f14e401f968f0cba42741f083a3036e07b4b4694712c7232bc41b9649918e2d7ab1cd691157127f6006869507b65a542158459005a115c39c93b5213a0f84b2486092c720ea41d287c313fa06e4b49968b90f629644f88cc30e065a2641b8b5693fb427400483e12d1206dc0f689fd2d162dbab4ac6990fd658e2b49cb6d27e62d6ab48cb6d153a2d6c0e493f2ad1f21c4b46c2e9115620aab45cb6d153a2d6c803926d15715a2601f803d06460ca4044836f08191a562b98694ad0f07d4463559b86f6566ab3fcb132cfe2d9ab3bc37b064559a65ac8a9b15a22adc0afc2f102bd597e0fa9532ac672dbc59a8669169d52a6b2f8b2c87e72a745ad8ab907e62b4a99ecb69166219a45a54695a9524cf400683e1085658cc397870d08a659a427e865d0d2a1a149da967710e20e8c0db81ed2cf659543e5887f14b23994b42cdfb2d071c9c586968188ce2cbab2ad655166d59de32e872f2ced59fe5b78b3516c22d3cb3ecd0f1fe559ee598925596d22d74b3787d524a959e65b488c716b959deb3b8b1316ce2cd49b38b60acef0f84b27965510fa296469696758b4a59ce2338aecacdf119c5875655962a2da49b38b62ac8b082c0db5633a9524cf400683e1085611641ed8457005e140c9da848b0e7659ac32e86950d0a4274b19964528e221c40f583a3036e07b45809655289e59664638b52acab2d745aa87d52a6559165b38b6f166a2d845ac8b4f0ee21bfc6838e0eac671974b19509d8dce4272b19c3e12c8a58cc52b9655196259c2b19d659164152a62b9933d07c210acb1986950a621a149da966529514f8e9f18b64ac674cf41f0842b2c9215e4b34849f0916126cb3584d92c6652a6b378b6716de2dac59a8b61169e52a441b566fac9e59bc9f18837146a28cc62e8c492ce221ec6738a30ace32d449818b26a7c72d7c59193e3169959be5908b65169659b63108d4aacd74ed432a853aacd315e499e800d08a658ec27e93b50ca958ceb1986daaccf2ccc3348b4caccb22bc435566390625392b30c201036d597e3348b46acbb18845a3565b86460ca41bc8088acb32da45aa8b311696481c43e56578dd24fcab2ac9b1136e31245e5887d1ffd58ae5968b311bba2cba99ec03f001a0fec34c9649267a58ac397870d0e62082c2b981b708a60ea427e8608ac5715cc00686992c924cf41fd803f085611641ed84570a064ed43049639093e1cec1d4962b041606dc0dc8aff2ca22bbcb29d63f1e022be2b28cb5516422d2c37386211e35593e5958b1716624f8c5975649ac6e132cabc56378c120e94438533d8ae658dc386869907f600fc99e96490e66082c0db83a90c1214cc44556498e1a0fec00684530e8a13f49da86090af20ea41d281b704660c8cb24964b159e2c445af8b6516660bc4b26c4672991592e5788afb15da4dac57c564995522ad45598ab126d62a926cac6211b294cf6386869907f600fc44288b10af258ec24f848b09361ccc22686dd0a76082c0c184d9036e0e8c13480310292064c1948aa3267a2b3c5af8a9916ca58f61789286a67b40d441c8a3d121e2bbc5788a69157a01b499e563b801a114c27e850308ee14eab1bc6992c760e94b1b8608ac771a641fd803d07c258ec39f873d0946126c2b9849f0db658f40068009085611641ed802d276a15e40cb808d017603c4b1a964715fe59165179644ac8f257c51a8837159e29ec7e48b32ac8b3244b21c8572c832bbcb1fc62115e958d6b1a8ab4ac7b074c1ed860907520c8c11981b6ac771a6400688852c6e58e62b9845908ae140c245853aac6f15cc1ed5635953e2acc5588aaf16e64e12b19c4cb001a58c62b984590e5e55e4454562f87a200c2b16c68902e21b72b15c2d317f61b7436d8171110a010432a84d92769126624c850308a5433608b814f0761418e8318d6b07da4332b14c4f32ab5589e2868764ac4b00c42699012ac471d9c3cd8fd92a3b4ec4a8e562182f605d41d9561f859e1032b0ec17500b2) (q (ReplayFast.packedGroup 6 0x5dc61b683268d2b15cc34a576fa40a2acabb2cb6116262cd47f98b66aea70b4c4454695aea61c34bb28694aedb352c56c576b836e003abb4cad9164e242c553576782a60ca2bb2c50920765d8e305842b2ec531d663a8588aec754dc57e576186de0c9aa9bcd4b15dd537e8b98ae115ce537ca9b575f87762a8abaec7ef008138264b08cc310722b9c54c8e09159d57ae16995eaaeb722b466c56c7995e215cb638a4aaeb303c41c057538ae65d4ababd0d917963ff2baac837146a324442d8afeaea75d2434a5751807e102aba7cb1d1a962d5aba6c9f51796232c51d88370b122c8aba5c2f917995d262bf8d74ae8f2c946a58b6aae8b47241e783d1074600c427e876aae8711140075741a7620ca2b9fd4d515f50fce1f98b68ae7b1cd43fc5739ae4e5ce4229573ba7e62bdab9cc02f2a615cde22396e0ae6b399c87b573396c62c545b4936b166d30c65b68b15153a2ae459b8a7f08ce36d40098c30ae332c3454a8b2f2e3229dab98cb6115a23bec54d572f90b61884b96cb1f1f722c82b95cb6316de2c9c58a8b6927ae2d42b94d7291e76242c5718abb150a4a1c572572995662a8454f8ab12dca2a02490c2f312415c765918b5f2e3a2daa6cacb6f16c62c9c5b68b691b2a2d429dcd3b91509594e5738b6d2ca62a62b90d72115d15c9e27e842108a557ee51a8a331922312443d8aeb16c62da4afd8ab8ae4b2d2c5a48ac72dd62a42b91cae916de5c864858ab6ae3f2b6c4858aa8ae3b2c445a693d716c95c6e8b98ad4ae33119c88a571796da2d7c5888b3321ee119c7338e10ae2b2b8c3b98ae4ae272d8c3b98b689a0f2c7c58b8ac1160629b46838b20ae232bb457c970f95f65c369eb8af4ae1720fcb84ca3b17aa5c12b83cadb1c8e299ab82caf915e22bb47f98afaad0b2c04b428ae716be2ad417986ef20ce43dab81cab3154a2ab455893d7154d5c068b98aeaadff00fc20256fd8faa2202b7dc421001d537ea6f8aa0adf327c473286ff2d295bde569835d15715bd603f800eade7016405b50d994764362937d17315c62b845748ae7150a2a843bc926eade30de419256ef8d0a0102b76c11f001d5bae0fa87dcadd32dd457e56dd96c62da4b6e8b37162a27b460b8ff28d2b1a549ce4ddbadce21f452c89f1198620dc5ab8b5f1bb62d92b73cb6d1ace2d6c5b18ddd16d15b0e02a96c2adcb0be494356e3a13a5a6e9f18837146a333cb4d53e3a7c62daab70c581001d5a6e64896e1145e5a6ab70cb5916c2376c5b356df945e2162b6ecfff16dd5b6e24d850308b55b66016802f07b95b5e245841f08ad5b1e4f886ff15ed1a562b98694ad472c4c5b08b3516ce29f45688d07813223aa657ca2f2d462d6234ac695001a341c657870d17ca5a3c020811d02fe182479884d304ea114c3b3872b0ff15a3e167944784de06da886c3ff008132be6838695001a0f84215845907b6115c016802f276a127c2518caf02fe010466f826f07fa0fdcb47873b0e6a4434a389446a21b197484e910d2d8e21f452c89f10dfe28bcb51cb610ee22d9ab47c17f00820fdc1fe826f19be19749da800907c25a3ca38808d036e06e40f5823d0af202ec07a8b012d465b5657e96cb86c620e2b51d09d146a28cc6678c490e06411443f568fa76a19741f0968eac6f0d5c1914cafa76a0f84b1b8609023a0ea40208cdf07fa0fdc0db81b9195e1cec39a910d2c5b4274b6387032c5a27b4b518b60ad8f2a4c5a98ac921ee591e7338efaac5b1c0c4f68c490a8e43dc5ae510d953a2dbc5b18b6915a63ffc0fa89ed182e1f72683c6952d96126c24584a3093e10ac683870d0e661134397872b2d8e3cc4b6780412c5a05fcb67804102f616e4b2387f90ece06d4203817b07c20d44457835710d658ec88696d390fa21ec3e5933cac8f5b3c020817102f60f84a8a820b036e09ac3b18031111622c44389237076a053c55180f12c8e317466996d31646373c53d56d39e7640d418996d300da2b045d08a8aada729845d08a64ada32b9c56c875314cd5b3e16982cb0ecd594e01a8ab4aca32a745b68ab906ce2a745b68ba115a5341e34a96cb09360034215845907b65b2401696c703720024020812105a618243b2865d2ca242741f08b0110fa29644f8870315ed32be84e8d0727e632ba683cd0716d932be6578b5aaca30024090860900820b141699515110e1a1c415886b03724274b288ae916b22d9c5b087712d9d594684e8a2f2ca2594cb678ad4aca7594c58e56cf979a5b3617c8abcad97003422b84530e1a13f4b63d6c72d9305fc0bb8608ad8f010466f82cb036d5b165758ae10a8e2b92b61c14302415af6015827aacfb1ca4398917315ae2bac56d8ae315be59f457256bb95522ab455c8ab31a1e4812b51cc4921ed37f659b8dfd16291a562b98694ad3b2d64b4e8b669a2f0bcc68b569d9bba2d824fccff313f23caa902caa915623fcc55246958d2a00fc01e800d08565a7438696a30996136429985270a6240ec229849f09461ccc395840b240a1b749a384052d76548c57d96bd15fa5b0641b8a3519222b54b5fcaf92bf62a8ab5ecb6b15d22d8455b903521cd548e191832906de548ab5dc4052b42052c0db819506960d1407a805f15de5ae66af8afca40b3c8443892372b4206dc0f69204ad6f03d407b81490119481657d920514762f543ee8af8ad6b) (ReplayFast.packedGroup 6 0x2bfc5f58ae716be2c445998acf08ce1bbc17c8f2697d720dc5198d2b2eee357c6a5805f2d1218840788beaaeef2c5c6d48b02a3370104bbc97e5040a0d541ab808f23362dac59a8f5d1625466e8cd8b4d16461884bbb519ba08228cc69585a716562b6c58b919b1551610e44792f9116161063ee8b48b07f405c9ce583d80da357ac1dcaff15fa20dc51a8c5d15de60e69818af4ad132cac3108b16ac571fc40204ddbb04a0102693cd270ae60f6c6ed803d007658ac3b296890ff15b46b688aa0ad13376cb44857307b658ac3b58581001e0944be096db08b200b422b849f305a06742728871076a349c34a842b0d36182439f8f4901f65fdc107830515fa20dc51a8ccf3076454441882f915822b345649835307160ee41b8a35199e2b8456f8ad915ca1b9cbb6862330734fcc37f8787306f579c0e658359abe04ec6a5562bad125f042c085732db60f6c22c802d08ae127c6ed982d1a4e599401d803d0d2a1a6cabe4ddb8ae61164017802d07b61604b4497c11bb61d943b598292a61376eb44857307b65f042c08459005a0484304865d10e2349c34a842b2c561a1c3428f490e7e42746ed983386da5f92b15d6892f8221ac69388af2d1215cc1ed97c10b02116401681210c12197422b84a3093e21c42bc8d270d2a10ac34c81971e921cfc84e98332c56022418e97e5279560ce5738b5716be2f045b287712bb62f3417c8aceac571cfc41b8a351466333c695962b0b4e023c07893f72dce427455e983185f23222c17c09d24715c1e57e9707305728ccb655707989234acb739009166e2b4c7238a7eadcf5c1c55d4ddbadce376cc1583e715c22b8c63f8ae4b0572b245658c7f15995a2669386952d1215cc2c08d7508b2115cb6d83db005a00bc24f87650ed66094a989829305660b6344981ab05700f43fc869b2bc160a609082710a721822c13cb1d3017602c59258258eca0b343b558238f962b347fc8ae4b04307fc0db581f964a2adc6e78a7c83a307440db581d97aa4362b4dc3e515ed5a26693842b195e15cc2c08d7508b2115cb6d83db005a127c84e969b303619743439688b037182436e816d0241606602096f384060d341aa83732de5605e0ee8322b02b22a4370816d0329604e56485471599604657b980f95fe60362a38afaad135b9c8a5887914b227c466186ff2d11602e2a38b20b013151c5a558078a663cc2b77c6892ddd537eb6c83289a4f349ca6f97c1300b15cca1a83db14a9600e91b971aa9bf349c21585730b0235d422c845707b600bc39c87650ed62954a9887e50fce06cc13894df30031a24be954df8f86537cb1d8e09805a5b6419497790646017c1ab8e0915ce357c56c4e099ec2402c7048a58afff0eec1cf57fd80a6003abfdc2710ecd5fe6135876aafd7044408d97eaafef05d408d8355036a003abfad17315ce2bacbf9d03519a15fc63348cd0afdf2c04bf6caf11c1a2bd2bf5c031225a003abf4d6c306515f7e59a97579b522c4ab9dc39f2ebe2bfaa73cf3b29cd349e34a842b2eae15cc2bc85811aea116422b96db07b600b4017849f0e72349c4358871114a3d24b9d86090cba2c04bef81ed2fce403452c8cc3106e5fa2bf3c355069a0dbc9c1573b8242535c01d800f04f65f9c580820b2fbe06dc0dc973b2fd32a640fa8aceae774274b9d57e786aa07b458097dfafbe2d7c5a68b330cd2231abefc8372fb728ec5ea926f9bf62be2693c02f005a5f7c32e8d270cba46cc93786890d0a5f6cbf2c34d2fc7003cbf0c205008149be32e909d001e49bcbed834f069a07b46c496a900be357c5ab8b5f16d61de46d857df8c12048401e803b02da1fec36e968cafbb0f9c56057cf83922a0a803c4690b49349e80397cf16ae2d7c54c8b6b159e349c7fe57cfaf9e401e84e8b5b15d62dbc803974b15a55f6e57e835723cb479441c57d9906e47968f28a32af9f20dc51a8a33199e3124be897cf10f95f5e1f38aceafab2ba41f38ad0af9f5f341f397cea57b03e44f592bd01e95f4e24f849b0db55f465748b6115a21f545c957cfaf9e2b82be6d7cd15915f3e7fe8ae2af9b2b2c80e8ffaaf972f546fd57c98c1620dcbe3ca3519225eec57f57c5a2860d32babc695085615cc97c8d750d0e385cbab8afeaf87072455b57c18c7635d2bdfc6311ae95a964f88cc31ffa5a928a8c83722a20e7ababcaf92eae5ef65ab8b1d2cba352abddcaf71b4e2be2bdcce7515d95ede342853aaf6b0fe4bd9c3f700815ec62b98458af5f0b2c16282a8a58b0fdc96257ad915e21b2ba7d74d2e9e2c745908ddd163d5d3eba6974f1a962d7c6ee8b64af5709b43b54d279a4e3beabd4c53b00815926b2489ecaf4f2cbc3348b48a2934524596565195a62ae41789650af4b5e34bb24fe18d321fbc7f057a38fca1d9abd0d6cf04da5e7e3b3876b2f3b13643fc579ba76a003abccc17b00815e5e13a800eaf2b2b2c3b98accaf272ee41e79176af2309b42fd876aaf1f3244bc6caf92f173ad457d578984d2003abc3d71f166d5e163b5826b001d5e0e5738eaf15695e061b08ba0aeff18dc018577b8ee659bab8ad77b2e2a215ab29c8372ca51a562bf8694aefb2c7c87b8b26aef73abc5598eb515615de6194832306de0222bbbcb2315ce2d7c55a85890dde0bcc4dc5775949629146618c49106e21ec5b657739a962c92bb3c1512ecd)))) (q (q (ReplayFast.packedGroup 6 0x18242c08120b10b5b0c41b984596be2c448578b32ad8728d45198c5d189221e43ea94df96c22d249818b1ea1d3349c80f872b08a65c9c176872d02363824386842b29be43a4b938afd206a548c32e91e4aa4718242c09844a1d32bac5b68b63153a43a455c54dfa9be017cb6186090cba4a8432e96d915fa0c8c41b835706de28ec66889990faa5c62950cb27162a2cdc950858ca03f046c70482ed1a4e548c80f58838b423902bebd14b2fad407e2bc901eb1035cbc7dc8b4ab0031dcc40257d794665f4e62497399ec22b52341c8a90d06182436d85c330294016802980115c5407e80f97d6ad73197441b8c4b20195ac65b48b6d16c62a74b588ad2a03f113c399844d0936127c386842b11525ce457e97d30dca2c04c40972906ae407c0c98031064e2c0432e8afd3102407cb9497390d0a017c03c8041001e098c0db81ed2d725aa2a91c5792a45620632e8b012296334457e552385da046c70486952a4615ccb9384530a0600b4c3a914b08ee195457e8e850cba182429d94d730ff1604b9d587d94a62b7ac3dcae512162acabf1cae312162ac2b53c059001d5486a908ab2aa470bb408d8e091a4e1c3434a842b093e126c227873311525ce436d86e50cba1a14580914b10f2296466196532a46052c8bf9761019a0dbc03c97e306a5046e70482ed1a4e1c34b53872b0e5a15cc08d5879953a2b4c0fa985eb0e728ec4cc8bd51bf65c62c2fcb6d16c620dc3778a3b1bfb2f546fe411b807a3cc42298503023561365748adf0c422b6208dc03b005e09ec01e87fb2d1a1a24304811b001e06dc58081ed303b2be4c0e8dfaad4f38241768d270ae65a9abebd8752fae5b9e8a5984d106e28ec5198bd518922e4c5718ad72dce2b92bfac17d30e5599eb338b6cad4f00f4798842b2d4e5fd439984530a06617ac3bce0d15bd5f5e57397d72e2d61d6b998b6cb0bf22a4b6c986f30bd61ce0ba8608b0bf36542bc93e3106e2de4519985f18924cf457c87c72fdd61c6b59857927c620dcb1d964f147628cc8a58bd5189260ee7069724ad4f00ec38697f50e665a9cb7057f5afea1d12c00ce3515c95fd6454842b30025ce6c2e93e29c1315cc693983b0e5a1cac176870d08565c9c22997390eca1dac52a850300121f0c3f3827130de15e4b1d8e0922e661a4bfa586d921661b2c37c6890c1205b4370583b85da60ecc32586d97262a7ac1dcd27089e10acc1d82ed11525f4c34486850c02376ac35c271036d61a656f866915b5619e72e8b00b0cb15ccc30586386da0c8ac30d72708a65ce43b2876b304a00b40049829007a1fe2c2fc83f146631248068b00b0bb20dc51a8c5d30ab2bbcc1c8afeadcf3fcc56d5681961a4204b4084829a1b0e640b1810a8f2b347c58442ed9a4e0bb470b88710e1a1a5421585730af216043ca8d0d26b2412432e869930aa114c3a28f4930665b9c5af8b1116664d9c5b256e7906e28d45198d2b2eee357cc26805f28f65b9c17c8a27165e391c53b5855876a10ac24f84a30e66113491b8afd208228d45198c5d1a56615405d8aa329ce0e0cb5b96ad15de1d4c53b8a65250e2982c2ad73b011e5fde2d38af0ae7701048cd800ea093224cc0386089a1b349c386869525fa34343b2860111253436c1f80408f2b349c17693470af215cc2c088711c2e1c3437c8695085600ec34d9855001e4d6c44987470f86412422987452e4e13947a4876b0c1206d4bfb8afd106e28ec5198a1f133234ac57a879528f60de402f82451abe00445818d0d16411e56182885315e21e5488fca79159a59bc6eb4795a3d61e545818ecb14d91e566a587950516152c3578e4714d51e566af983511821e5447e8e47236a01c2824c5790f861d1c01d857310e2214c38686f90d2a10ac399844d246e616c3b581b70c0e082c57e832d02ae447c05e80a903020634578803104fa2bd457d9041146634ac51d8a1f15de357c6a587952186169c8da9048a23f410451a8c5d070e0d3c0478beb15e241045198d2b1476287c51a8c5d2d5a169c5778d4b0f2a1abc145c8090516200a3cad8351a96187c35780291006284c3ca4beb96362ab46e78a7285db349c38686950856179c5f5803b02ae1a6cc2998550e8e15cc2bc8581111e224c00787c3033a22c4356973b093e126c399844d0dba0bb4c2d818f02de06dc01881ed041609f4154834f076a0d5c57f8afd15e22b5441b8a3b17aa28d44a78c91148e216c27c911f0e421c9c418846b073e0e6c13082b7223909861cf839b056e098288fc1310c5a37146af8913223d5cee693870d0d2a114c3a29727005a5b643b586092cb6094407d97f715fa20dc51a894f29ce5cec56a585b8ec609ac3048111006137565888b4d16662d942a584671baa1c9ac2cc4670e4d615e55393031559615634d957d807600f4abe58538d361a5497c4beb8ae62faac28d75f15a9613e3b98af8b09b2afc5668acb26d62b0a8f5cabf158e2b0c2a591eaad7f5afc57d584b870603bac24c4671bd9611e6d48abea3d747ac55f4beb9a4e1c3434a8beb0d0e1604449983f308a18242998040b08b0484016814108a6127c24d86dc97d7349c34a8beb25fa01043f89843aff64e725f5c5790b021c34c21869917d6003c0209017116222328cdc20506a92fae386842b0e561cb4229802d0042177c34c865d001e5b640cb919b0176) (ReplayFast.packedGroup 6 0x6dc78096faaf630e9c13790492d325532b7dc20b036a405c1d9860311253c0649c83711fca023c19381ed00be3c045b38b3516265bec5a74f01ac9e3c0458d8b2116065bee2a5846723753c062c689b1136e305c69589990b5259bcc2086211e025a02b12c58128e25e6c2bc847705da1954bdb83b52c4a1a2493c81ed288e4e72b12c3b50b0218241d396fb24f32be457d927915fd511ea2380408d07046c34a8e6928e210ac341872b2c5a5894b6385792c766214c2e9666ad8f1604bcd562582361a5473486830b021c343958453005a58b4281802f0e5a10acb1296c70d0a1a245f8800ead8f15e423b85810c121b7436d811d032a2054bdb96c700be0334802987f30f22bf441b8d5f14762a2c560978997aa3beab63c3292ec20e9cc3c8afd15f25b1cb7dc1ed2ed55b1e41b97cb14755896b128a55304a1f9cc378040ac5b614c08d869525434e7497c869917e3180c5f8804093fb1a1c4fe4d958fca5892341c11b28e21c3434a8e690b0210ac5b8874508a600b4281965b076a58b4341979b0af25c746ca967f310a20dc99e8a3518ba32447dc94de8d0722a434186db22fe1974342947b00be4a84b3e914b10f2296452b8e6519225d949dc8fb9200959f63b298250ff158b608d86951cd21604a388b710e8a1c34229802d2cb60ed4281802f085615e4b16979b2e3a20dc51a8a3b18ba32444cc94df31023b82b16c6951cd216043a2870d2cb60ed4a38842b0d0e182436e811d074e0654449876b06f251ecc1f805f01c20bac12281ed200a4ee4a6bd27916d6357c59253b996ca357c59052799f72292c73287dca00b2d7c6af8b1e96e31c3422693b12e820eac1d6978916e139a627e83db27621c341d583ad2e82047c5b882692df5046eb3e962d2f8221c408d8f492f61046e2b9962d2cfa5f0408d887107aa48dc27e83d310d6228c4508843108249e434a84572dae128c39d8e690e762c042bc96c7213a43ac8028a591cca23c4b6693b8a1d760a457a4e6992723f94a6b81ed287e1824c4683270cba3ecc02f95b5213a59e4875914b1cd232c2875c45708562d6c59390eb1b6160b6bfa80b6b05319a457846a5807e1a92c0dc90b155d58b62b9962cad8f60943b295310ed61604b9e803d305158b6b16811b2cfa115c39d8735312558b608d967d08ae1cec39a849f08b249e4c0d842b07b600bc01696d9115a3364c1981b903ce06cc3b5909d16023824b1696c720166132c0dc11b2cfa115c39d8735093e5b6c93c86951aea0f6c22c802f005a5b64177983303ce06cc0d880090ed660b4c0d86550d0a0b54020567d8ae659f408d872f0e621ca438692790d2a10ac81d8d7b2e4e00b4017986110d621c442188a307ae15e4193805f312e2c04c4e8adf15ca4ee46878adab13b452c7b0989b94b262664cb8e652e4a5a047088dfb313259bc59858999cca265c8f594d103ea119c546589792723f94a6b81ed0c121974b2a914b2d5221e452c89b50b195e3ebc78a56b12b2a0473b8a9eb12749e4a91589192162c02b3ec57302361cbc394870d24f21a5481d8d7b30c259f2c47cd73077630e2b3ec5030e5e5c9c6bd870d005a5b64c1987290caa1cbc39885790b0259f423b97b73122624cc0d982d311d624e420884730de5f92c48d7291bf9623ebf2973b06ee4e0ac19c5810c6149e693c811b112a15cc435886d0a1235d45dc9641854640eaa68cb0d2dd62a2293cc5730d2a046c215983308b2115c1ed87350e76590493c988f163a5344592588fb1162d6454d8ab70dce072478d588b9dfe5db293cd641005e160493c81b903ce06cc3b5909d2d8e2d6478d8b24b1132bd4c32c62115fd60ce215869502360bb4394872f0e1a40ec2bc858124f260ccc2a89b7136a2664525976d1dc160ce34a811b2c830bb4b205689ad122cd2b20d64115fd600e5b38621169549e601696d90c630ca4191837d01110bb644e92788237046c318842b15fa18ec17657d188ea16e2693c837146a3244623d76d15fd196e5848b2b16922a4455686ef188d18c608d8d270c6215cc32d5773966a2c4c6908b609dc32cd45b38b4f1dc22c4abb6d85110b5196e284860b0e1a10ac32d976d16d62c8c2c489b514965d9cbc1576d8c165db441b9773146a31746488eaf2ece615a318c11b15fa18c430596e7885654dab5ccd5d2f190bb6305953682372bf417697d11a4e046c43896e72d722c042bc8af915ea5cce578988b15d95b9e17697d11a4e046c43588712d721a5445287450ae61954b9384530a063d242bc84772f6e5cccb73836d0b0260cc9fb80a92b555f4669382ed023621c4b5c97d10e5a6192be8c86b10e25ae43a288a514aa13f4c0156b98e66113439592372a472c04874cad5203f242c551411b8ae6046a704d7311cce5f4208dc57905da3824c448e091a4e407c39682ed21d21cac6fe811b2a455a168198a3b17aa4ee4818900b2d09548e5738b5f15322b3c17c8efb0dde462a08dc2ed1c12349c80f872b0e5a43a46fe811b2e4e5ae4a914dfd95d62d8c54e8ad305f207d43778dfd11d943a62bc90e8b11b433ca4250e98ae643a2c44cafd31122c02c45c669215d622641b8a3318925fbe57c87d52fdd311e1b38467188d03461a680d106a9310e3ea8c431a3d43a61768d27203e1cac08d8e0908565c9c229802d21d258ecc42865d310f)) (q (ReplayFast.packedGroup 6 0x5b5c1ed96db08565b84ac0909d2f7a5d345f8969313da27d46b588cb29be615c1858e0697e35f0c54d46c58ae6036422b84a3093e5b5c1ed96db0b0203ac08d869508561cfc362800f2f361954b718f232f6e0104780826f03fe08e416a46c58ae60f6c2c0979b0ae61164017802d08564124b70909d0ae61b14780803f0d322bf46578bf11b6e5ef25f8c6dd032a0f7c1758f99048a0d5c1b988392c6a28d457f8ccf19120bc4be646c598160f7c1d540d98b02003c08d80eb0e1a2fc424f857309325c9c2bc85df1f1611dc7918453005e00b434a93b529ae1cb436285790ae6177c8028f230bca0f7c7cc94472f6e1f0c40a86e101b20d54c3c8afd106e28d451d8a3317aa312443d8af92d6a289cabc8333158555e66908aeca9af15ccb93811b276a03ac2bc847708a600bc01694d69f1715e423b8f230b024e449a38f8aa15f593c59a4c31b0062c825f8c70d0b022fc461890af001e046c2b9972708a6140c017802d0af211dc07586952af256061ef8f23075a3e6430194470db62054bdb55798ae65c9c08d93b51e4603ac2298503005e00b42bc847729af1a543a28f012f6e1f0c1ef83ab04a2535c5b58b1116662d945af86ef1fe61dccb0c555d91ce1d5aa6bc837146a28ec4738bd52eca2be437794d70eae1dcc59854d78dde1c7cbbd8756a15f160400785790ae603ac6188bf12e4e046c21593b5215e1cb4b16963b310a599c41b8a351466317462494df0faa196c7068b172d12352a857d71d106e28d451d8c5d1332537c770964f215e2c849b58b02a15f20dc51a8c5d1a964c0cc01936b161130c62b98bf108a6140c2bc84772e4e1c342c0811b18624e449a38f231f171d14bcd86552f6e3756780800e9863160400785790ae6046c43580eb0b022fc4229802d011a140cb93870d08564ed46ea8e170e5a20540108f8b0cba494461880f1011e4f8c519904116222ccc5b690af16bd4f8e32e8c491a56169c5979581166d30c66188afd208228d451d8c5d13322facb999718a4f3611c5614f8b804215e42b98581011a11dc304853b023a511cc30819703da02ec078857918622bf4c3990409bab15ccb93811b276a15e443880eb0b02114c016808d0d2a10ac3a2966520925ec40cb83b3036e180c0f68233046a224c07c87c31baa20dc51a8a3b18ba26645ea8beb2d6a5a025f8c57302361134abc870d02361a54245849b0e661cac5f88581001e10ac93c963b1f164ed4c3893e3277220dc32e96c2a7731824b35811d30c13e2e215963b096e181c7c583b3204e09449f1914b106e28d457c88e725431bbc3ad5279abc2180430193b5075a5ec41d94bf18b02003c395844d0e661c34075811b0d2a49e495086850d122fc2950c49b023658c436d52798d0e224c3e18f8b276a182408b803104d206dc0f696a115f93e2ec0386071cd309d41d94ddba7623e2cba040eb8ae603aa5b8caf70d071de457c40eb82361a5407585091aea35ec9d883ad023e2dc2075c11b0d2a39a4341849f08ae15e42c08453005a1c34a38842b01d6177c2f087290e62211c31896c7064e0ed4069939d127249e4bd896fb036d03ae341849f08ae1c342c080eb108e176c79240eb8d2a046c73485810d06127c22b8453005a1c3424c842b1bb65b1c802800f0af217940758f230d8a4a82075c32901d60c8a621cb6b16de2cd45b08b13106e1bbc62146c58d0a1b14b5252a18af218241d381b703da6074c2f50058d0e4be26edc5790bca51c423b85810e8a596ca3d805f2f36003c7919625076a1a1c30483a7200a4ee40db81ed29ad1a0e08d86951cd21604a38842b0d06116422b802d1bb61cd400793b525420ed484e8caf15ee1bfc5e58a4d2dbe2bfa950c3ab036618c28d9c621163d412608e869b20913d6e64896de9bb71a0c08d96db08ae1a547348ddb2aba1ce495085791eb5381e7038ffc9eb751c4215858108b2139400793b5005e00b4c2e9471276a614c455842b2f7a46cc2c096a52d1a5de47ad56a58082511c80b82c310555a361da93b5236600fcb4687c315fe5a94be58a5916923834597586180820814a235853807a00ec3fd968ca5431a5408d955d30a64a82ba6d7bd0e064fccba68b2316d618845a657cbad4a292c6f357bdaf7a2d62aaecddb0d06046ca3886951cd21604215800f276a5b8a6edc68308b21394017811b28e25b6c22b86951cd210ac2bc8f231bb61ce44fe955d2f9661760f3943f03660eac18d8af716020d347ad57cb8856046c34a8e6928e21a0c22c84e51e46376c22b87392db6557401696d713fa2c042c0857915ee3d6cbbc97cb001d3d6e84e8afd15de2bc441b8a35147628ccc1a8ccf17aa312465697310dfe5f343c78f5b2fc351545d857cb8af25f2c30194212fcd5f2e79186090db60e9c40a81b72f6e5f826edc11b0d2a39a4791868308ae128c22c802f005a5b5cb6d858108561cfc6ed800f276a074cb12c6552f6e3c02791c11d0d121822780d44703fe01026edd4710d0e182436e811d112606546ed8f0103a64e72780d09d195e0de43e1983f28f60bac02f824503da3c8c5ab8d5f1639376e7f08dda8d07046c34a8e690b0251c4215870d0d061ca4398872f207600b42818631076a5894780979b115a336493cc5792cfe593cb3f972b229649e4aa28e0d1a765cba780d471085615e4b63939d2f62) (q (ReplayFast.packedGroup 6 0x60a645d8940b03b2c8c54c8b11156a2b3c53d97bd86b20bc40fa8c8aa7132a5456581f5271155e6bde85810e561cb42bc957901b2601e38b98058afe5b5e0ed800eaaf35f2c1f096d72af22bf2b6bd87930be07b4c025579a08228cc6248a3b17aa50ecabc980503da37ec5978eef10ee5b5ac02c34d06aa0e1c06f80d7215d55e68208a33189240d4a1d8a3b17aa479443b971d2af22be2be1d7c310715fce15183deaf7b0364396872b0c6618dc01885792f7a5fa60f18716af7b2bc4bf48a5915f25ef4ba657e999865fa4820846716215ef61f097bcafd3399466190412e322db2be6c2a3075d5f2eb8b90412f872be45198c492f7b43dc58057199c222d7a06cc0d90a1215ccb8c857f08b15ec601e816f2a855eae14c886caf53402c580577b8042612ab8eca8d165e2b0c0fa96b4ae331c342b980d90a125c64b8e576397725d362fe91e0ae672c6c2a58b02ae3b15ccbb180d8ae3315fc81d570f95222d249438ac6adf74ec431856f9ac9e292ab71ca8b03ea2b02b6dcb5f1a962c7ab6bd6b50e4e119c58656c38aba5edab5dc9fb2e095ab632a84772f5117fe2ff97aaac6b20dcb1a8a348bff17fc8f056a9955a318453956a585321daab50ca8b158207d4b545693952e2b340fa96788b57348423385aaad232c3472f8b48ad1b5954b40d14b10f259ae52c964f9cca5c125f3c3cf17cd58ee3ea8e9eac733574bb6563599225eea06cc57f01b158c6453986eac5b5cbc5a4978d1f7230c2b12c08913b9586684e96f8aba35a243108794ab0b2b1c3108ac0a36746cc5a4558196422cc456687f514f155165868a9515622c7c6338a76a9af2a3477d8ac2a93b2c2cab28b2ca90729648f153e385620a24a4148ef8cfe0aec47753b9a6b25fa29c4cb0d152a574453b50afab0a1b72824c7710dd21f1c8d05005954e0724545499b933620da6f0cde116193e2e10182d49ddf2c345ce8de19b522cba6e6cabd1a270d845434cfd8a5614e44154ca5afe621e45af8b11166629643778e651a3d32865968b5516b65a546878b4698bf2d8c5868b2f16922d748a58d0f1a3d2fc644d8f4c93eb2b2c59787f514ed266e8a58eee8d8b08041a6823d036d1a56650883684730d64009809919f9046e71a87c7194903ae13481b681b3046c2b985810d8a0f6cbcd86c50ae6116401780eb01b2115c39d81eb0e6a128c24f802d07b616042bc811b07121a54215823913ea214c435884311465b845f897f5069e5adc4cd4bf1811a065c07c80b7069e266e5f88af713362ac454a815f1595266e57b914b213a317c0f69545036e60a4128887914b2295c4da88e71335317e4638721305227ec62e8bea97e32d6c54e8ab902be2b4a4fac57301b208e43628459005e03ac22b873b03d61cd401696d707b65b6c2c0811b0d2a003c1ef83ad023a317a11cc0d90ae61b1422b873b0e6a128c24f8459005e00b408d80eb0d2a10ac8248de105da42740f585730b020234657800f0472210c1ef8af7032e0eac1d686ff01f2094430189ed13ea224c50288cb0f86537c4cdcc012d591b162b980d90b02046c39797272f3603642b9870d2076140c01685790e5e11dcb9387310e52160408d80eb0d2a10ac362886b112a210442188a32dc2266c5868b2f16c62d24840949c93375aec046899b023a5fd4304834f0cba2c04b3d989b1c69266e0cb8c37016e0d3c580914b0dde626452c887915f61974b35944703da1f745008bd5133647ac17888ec8d8b03642b9870d2076140c017802d0af21cbc23b97270e621ca408d80eb0d2a10acb7086c50caa15e42b98bf12e5659fc857914b1b6e1bbc689811d075a18241d983b50cba09445fe967a9b6f2c345ae95251691344e62f83b50ae615e4b3f972b22961bbc689865d0c0659ec1d9825117f9344eb3593b9288e62640f68a4b118e3ee499e4c5f875a3e64301966b288d2fc679197b7288e0f7c7cc46c58ae61604046872f0e621ca4386857908560bb482482391082210c0cb8c3717e21b14b8c8c5f29bd2ff63b98bfd1f712fc67708d132ec91b16397872915da5c3c5774239911e223434c90170fed03662c085790ae6046c07586950856036422c84572db60f6cb6b802d005e139424f84a30d8a21ac43883b50472385cc0287392722205484e81eb001e06746db8837146a28cc6678d2b17e20474304865d15ee2bbc57893f30dfe60d46af85a50b4e0a3c022846917492fc62b985791b6e1604046819717e136de84e963915322d5c55a8b5f2cce072488987d527123a0a5f8d09d0af258e441b8a3318922fc45568aa929de38325f8c5730af220dc51d8bd5146a3174519909d17e214ec30183b3036a4f8c047835501e22bdc5778dcd1b9e07245304bf1a13a511cc3081ed15ee37346fd96908473046c2b980d907b61604bcd80d90e7e046c36285732dae0f6cb6d858101d61a540078bf12cca195479197b71e0201046058239045e0b525f8c42b01d6160406c811b0d8a003c84e873f10e20ed42b98459005a023422b849f07b61a549a397b12092065c1d9860311261f0c5f881b7037208f4a458a072c6a5ba46db8dcda7e64d345644bf18e7e07b41198201140e58d4b748bf11b6f2c8c53d8acf05e231825f8d09d1b991b162b980d907b6160408d979b0d2a046c06c86c50ae6116401780eb08ae1ce40f5849f005a) (ReplayFast.packedGroup 6 0x216427c878113be11a4a4b49df87d6230c84d89df0c4e19fab56c38b144d59b654283611575525e86f8301144d4e2638480d8988728ec5ea8ad715c61f54690857915b5196e156865b18864932972cafd208228d46488dd590b22bfa621cafd15fe045c3b7946d188532a69d88c42994b215c57f4c438b0215fcbcb83b0933718243b083b08cb7196c156870b0ede329462185791baa4b9401685010a1a141c57e85810ae65de41da8b012712266c6548608a71320dc51a8a331922312442c963322a54b963de93b12e824ecc015829b06de4b926eac5790caa1dbc3a298752b5a618c280850d0a0e0ed46ea4f8f8d8a003a6eacdd50cba454c52c8a571cca324442c97649887329432d82ad0e124e243998afd0ede525c3de802d0a02143428385732d665ac48a58c430cba454c6688a571f1e2de2621d6b1229618246548579106e28ec5198c4317aa3124c1d9688a92f00bcae583c905360d5c1d583e12d62312e41c8c4b23c94e26652865b055a1c2c384874527121ef4280850d0a0e2bf4a4b865513363752a4bc57930e937562c08609023a15fc2bc84770a7637529c4c02f0056572c1e4829b2e820de4972d3ef0ae602228f2d14b10f5433647387549ddf2f543ee4ca58cb60ab465287331dde15e4c3a91e50f7a00b4280850d0a0e0f7c86692e50cba5a02972c609023a15fc1d496f32d59479614d82a721993bbe156865b194a1ccc77750cd8af20eacc3a83e122963394b8b4eef95fa5ba441c85792e1132963b787451602452c65287bd005a140428685070ae62bf481a8cd10cba18242bc8ca9206a20e46688a351922590cb194ca991521b6c2ec9814994b2c04b36829b054e0eaa32dc2ad0e161e5c396872b0f5a1eac32d87b8988728d451d8c9117aa215cb98465b822e196c32e8c4327625d04c2583ad0a460ec4043826f07c201042bc86852e2e525c5804c438cba2bf48f28b008cb7045c40e881b0ede15cc32d93b12e825d9c1d6814907c21b842bc9717188620dc6ae8a3310ae3124654977d0c422d4232dc65b07c215e4be5465b822e207440d8579075a4e640a586e10cb51b5e2ab8b128c7320dc7778a331a5628d46488639194a1694b4446399de62bc442d84670aaf2c0c3108b088707036438b987301b21c5c0dc86390e561cb415689c925ca079400485572d8e5fcc08b90cd07660fec1ff8573070615e405d86d7303a4e2441b8af1146a28ec5ea86ef144e2af41788aa530922a02b63c9c92b8a0ff41d28be505d25a643f5852710555716c4683b28aaf03642ab83b11046045c01886070a1d4b960ec939c9ef32f941d54ca38d32542a31cc2ad01b21c5c65198730c713bce7bc8b12994b28ec5ea8a351922216c54d8ad10dde37b231cc89f0e5a272465286391fda17f41d84ca5913e15cca6d4ca381b21c5c39682ad1946078c0ed8ef32762141465292e507fa0ffc17495c510554b961d985f9023a4b944484ef38bfa612a651c72d055a27246518ef30c723fb42abc3b10756045c1fe8be500620ba43f5855710553bce39689c905460764a6d93ef0aea003a651c72d13925dfc14e82a307560ff41ff8ca300810ab606c82ad1de61c5cc4f92132af215fc2ff8bb923920f4401884d32d8d17fe15197a10bfe4722abcc72d102a27243b35213af2621aa779cb0115fa036438b9899055a036438b989f2af2452c32a8745139262840ec81b11772599443883d1206a0bbc01888390abe28cc2878c4909963bcc90958a18e2e627c0f282a32f4f21c48bb8635115d479681a91e49953312465490f72f4d484e1d982d52425627ea3881e3177162760f282a32ca327241d542ad855a59442bf85812f361364303939d04ea39a43b39885ad9e1fe2801d3b504ea06dc26c876705a21fe2156d651310a2dbc1c48b6d055a2ae406c871703c22a7441b8b6316d21f143779713146a28ec64888e7143e2f5475a8fb920061d5c8ec8721313704f42759510855b2d8c5b487c50dde5c4c6ad8c9111ce3ad47dc91fb20061d5c09e84eb11c2250c4a591bd0fba2f547328a3b143a20e44028367055a0b7a69ecd3d10f56216c2b9884933719744cd5885b10a61c4c4cc1d52739625e3058dbeb127077c38b588d822e5fcac42d66d30e227241d59227a44e0ecac40c93f1dc961e6bbf84a4b0e3036438b577b99223ee2252c6e1094a1b7ab28c0d90e5a55e4bbd9807308a49cc020811d2ca239a4c38565187c20fe4b2858718e2e5f364e497cd03c95deeabc872b0e5a0364c389807308a49cc0208717023a06e44e4876b30f2134c0f280311cd243342b9962107f205c4bbd981cb0f30a8c1d8587181b2601cc38587383b64e72c38d57924e6611439680d9106e1c5c4e487670f8631341f08041023a0eca939c7e924e55dfe319977eb08b13643f38764aaf32c042bc95790cba1cacc22865d106e28cc6248d2b10f21f546f0585f8782216aa4bc837146a28cc51e8c91189227a443c87d510fa21e415f8b61161a2c7c5a48621292e37ca170c8e5128e0b82c2ec7d51d89135626a8040a9b700bca6d55798e5a1cacabc85790cb6615e06c98078b02601a652cf552c21196e58097cb0cb62d7cb3387d51949196e8208a3318922bc432d88770faa3bba32dce0d0cb5447688e825eacdb0f8457e966d2081614e46189a6b0970eb41d882cb04f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2be4377825f0ede325c3d9870b0c820f549d6832906ae050c304883f096e433451a425f95ce479457c91e30e8a355c8a5821327125e9c91b863f10d622bc2af850f096e20dc3778a351476239c5ea87550eb638446fd8285056e069c64483953102097a7c7cb5d169242044014d57abf64504573914b1ab2282452c91e51aae0f8457c876f0dde1d5c128857f0b023e3a6abd5fb15ce479457c86ef0e662bb48f1914b04264e246ab88af10d6624c5dc4d578bce1ab46ab816b17aa347c38f872108ca23baafdcae7055a43a28a0cafd15ce0ab48a0557999c65ce298bcabd1a2620e2958cae517262b32945cc712e714506beb883697a300f43448f2e855b084c1568c9707a2045c573879f15fa338c5e891e4a243282c52d4bd187c20eb2573c21327121ea41568ae717a21c5c0f181db177254c48e484d3246d2f465e88afca1d743ac8f14bd184262f4441b8a331892478c888d14115e92b9e1098bd10f520ab4395872d271244448b98ae715422a1456b8ae315be40d482087d50dde28ec5198cd117aa19bc3368e1123e658545c58461116e0bdc6b551118f521c5cabc886b22ee0a8c5dc4bd18f5218d46fa421384262c024efcd591411196e31586291b890e361f589c085273244473838d1f71084e57e89df0526084c9c4865b06da2f44640c1e122421c5a32dcc8113be084c3a2865b106d3136bce8766984b0294007465b88f62bfc8558a3318924e2443d887907d20fac57d865b0ede601a32dca35192228ec50f8a331892215c401940709e21abc5cb92b08527277c32d82132712313423d8733184a0a4c41b50b58e164442704c08106550a4e7048a33189242d41498b66a16b28cc62490b5304621dc94587cb15994a2e17c87cb2f022a5a85aca33189228ec5ea8a1f146a32445c9887b10f22a0c56683e923b247cc85a885910ae200ca0383bf09e2426a85acacd0ede1e242bf871703c6076ca98800f09a6010c018812911ba437445d90338de21c7a612cae5150a2aecb3687cb251620e44188a3b14662f546248b9f184938268a58e09206642d441b5107a80e148450e8e651c2142d68a58a35147628cc64888e7143e31248a991e517262b2c56697950dde3ee4a03838ca0672a1457196af157531364ef865b04264e242f3874503c21c5c3b78573189a20dc5198c4921563d82626cae915ae2b9455d8ad90f9620dc51a8a3b1466324450f8bd5189234ac6f9880310f621e4a0f854107de0ce44e049df8cb6084c4ef8c4d0e665c8c81985730af25da4b91987b2ca65c7c51a8a33220e32441f483eb195a47f447290b5274d40ce399987b27122a1455087cb06ce334441c8a33189221ec0b59032a2f34b2cb7982052f3d40cec3d87cb150a2a841b388391466312443d8a3b143e28d4648847b20660cb42bc971f198215ccbb491790ede216442b88050c520b6c4b751798e2e27243b3876b09b21fe41558d24a06761eca739031206628ec5198bd518922e7c612890b22f261b2612ca8515761f2c94581f5283e4abc43c86f1067e1c9c2d185211849313641b865b04261d1498b95fb065a083c9c48a35192215e4626857f0b02003c0ea87170ede5a16a3b8aa2989b28cc6248b1316ce2cd43e58cc11899441e5198c4910f6441c1799178a867334c648947728663062afdc20f15ae20dc57287cb065a28ec5198bd5189221ec43c816b0af22b6c2338d1f0cf61c9c37982bb2785525e3058f0aa62f084c4ef865b1902539c41b900b220f28cc624887b22f2441c77aca351922330c1dd94770ede3bd219cc467067237a2640c65b15a9277e32d821313be2f462bc88370e665c224efd14b30f65c8cbf19685065a277cb919653146a57ec5138c9107163ee24efd7e330f61dcc8a58a8515421bbc1b388391882334451a8a3b2bf632445ea816b1f723ad4b0a84f112dd084e32d938913be1e5c1098c810e2e078c0ed8bd099032dbc575872d0f2e4e2455c82f307761c5c5b68a9d15720d9c0dc8c8084274e2410989df0f2e601a5e8d5311743136cb7042138cb6277c3cb872b0e5a1ff49c48ba116d6084c5884a17918626bca4b4213956a2b9c17983bb15321d1c37c80cf1dea255473285791666119c5e88a17156a2b9c17983bb10f61c9c52b82131922253c18b978322fa216409d84f9270d2f464aa8bd118313bd64b68a59073221ec1288ef49743196c4ef87970e561cb49c4857917424c5c41b8a33189228d44a78c91065a179cb568a9b15122a0454683bb1d5e0bcc6608c4d0f861d9c12896c7073e21dc89381311eba24548e14c4d88ce28ec5ea8c4d1a3e1c9c1f483eb2e2f1bcc9e156ad906e285cb5656f3836a4b2ab63c3bb05e60e62b56cc4d019e2a8a98bd03314663124b564ba195ae2a145508adb06ce20e451d8a3317aa31245cf8ba1065a285c1b38839146631246608d2b14762f542338de910f633443938169262d2e86660846715420d9ca738abb17424abc6f683ed11d2492e379924aad630d9c1b58a62ad5b285c43d8b931506033c54f4a178f86285aa4bc485090e13bc2a84c438cfa22024efcb0115fe196c4ef8afc871b0ef41df838d2246426a4efc8370e561cb451d8bd513be2a5454487d51a4215e454649df8e56310c5198c4914762f5451a8af91922179c3ea86ef1c2237ec87b961510f214841f596ad10b6) (ReplayFast.packedGroup 6 0x629410980050e7215cc094865d08b6542441b8a35199e324484298af10ae51dcc265085906e28d46678a33189228ec5ea8c91210a62ec42c8857077a1b5cb98940516355cc6336866f0c4a5f82a84d77f0db61b840c985790bc93bd6b8f950901b2001439c85731dea4212878c2f31ad542165928b130dce38b441b8a35199e62bc1478c5d08721d1c3fe9085169e4144c1a90f0a10b2c9458986e71c5a0a3c3a387fd2f4e62c401884f9025243c277ac837314a5424af280050e72083c51a8a3b146632445ea8c4931724214b98984d0b0228cc6248a3b17aa28d4648800f316a055c77a866d240218843128aa728aa2394bced0951b893bd651a8c910bce2c6cc6082f3212a5e7477a573190b6215c14898a6a10b579406c97a70062160409486ad1466312451d8bd5146a62f42bc973105e64212b98cc9118ba333c5528aa72e622aa2c5eca33189228ec5ea8a351922179c56c8aa1001e42549569455316a3714bce815718ae2392c5cd509314a0014c5c85810e720c14c5d8a352bca083cc60866d0cde62f43108aeeb17b28d4648820f0e72579418298c12402216c42b82910f1a62f2c5ad845316963066678b091636003c37392ad087206746dc8c130f1e0734495983511c162ee51a8c9115ae2b6456f984d1b3662ec42d58bf82a25d9c11e8324abcb0034af258bd9466312451d8bd52fc162ee3c68a3518ba2b5c56c84390b2204e4aad58b98b021974bbf857f01b25e9c01887390af2003cc5c8815102e1b6c37081930bc962e6c2281d30e725fec0c790af0bca0204a3d58b788722bbab98c4390dce4ab4a2a867b27e64b9c1479730b16b01043f497faaa13084ca848af6b14f216c42b878d316a19b433798a7077e5f82c5acadf1d5e2ab2c53d8a715415426002883714762f542bf8581001e09aca8458b196264d4c59258a58cba084c0028739314a1dbc7ec8573022e20dc51a8ccf192262c4c59d8af16b162c63b7885710b2182c1da899ab15f2c4ca028b24b15b045cbbf899b3157052c37058a989a64ed2c53cfcd2fc1629641b8a33189215fcc5187670ed61f0c303887b07c20ecac51c2752dc16286a8e84d30ed55476a8e8030aa1344b40e887c32a115e9e2b197a6ae330f24173826d03ba0aa2871cb5f0faa438c43c8e672e31389e0148baf135e389ac49c7df08d61c7a713cb8b0a9e389a002c00515f92e1e0f6834c873b1d443c78b871be506ae667894f0ea223845d78943171605941ce81ab073500162b9800497ef4ec41f08bf680f701ec0075881a2e62b82c36c5150e3d612635a86b325f623944d4854f087613cc37f563389a61584287562f97ee3f54b1751ffa46e21c2002c21315ee001454351af877e426a8d5cadf1207426c19ac62b23fd0016002833506c20dac3738837146a28ec5198bd5189234acc1d8d0510fa15e457885a702ce3224474804d1206028219ac005107228ec5ea983b0dce28cc6958c491a0a21f42bc833515e145d69d88bf7875a0eac08b97d6800b2fdc00293f1222144ee3cd80d92f4d0016543883722765c7c10987430ffa00141b591ab22ea15e4b19517594762f54c1d8a35199e1d448ba51ab963619a48d55175946a4ab451e89e9146631246488c5d08f6179c8ba979d0af2315cb988b2aa2eb19b4337862111ca46bc42d89a9026a153c35d40058ffa2bfc51a8ccf0ea24ab451d8bd5307628f44f48c9108f6001458d866d0cde2e2c4728baf1352189c2a7885b026a1aea002ca35199e1d4423d8af514762f54c1d86e7146a3174334866d0cde45d400288e8a27720dcb8f913b15fd60ee0f987e126156076592843b2e8e605627c86fea2772bbc51a92ad1466312451d8bd528aa333c3a88c9118ba1ab42f3979d18ae5cc489d57d784da00c2be5cbab001d5e9e3cd84d32f3f18cc28752ad9922333c3c692ad25cd5e763738a35199e510c5198c4914762f54a2a8c9118ba21dc0b5871f0a425cc44e053f18c6a4fc2bcac4d30a1d5e4e27b8856a85b0f0ca164005931e00129f4c62527d139f62158e7d01b125f614b9472866b169c5c28167009a169419a8039247225f417f83f0af0737cc3108efd21fe5deeaad885a97ef2fdc57c57318cfa5c8e5c581ef175d45d6337917483df18ac940885a800b00140f7846d0e49510e21d878d0dfd2fde109971f17ee2a1a871c87914ae239c6488a5913e23a7c9f58ffd1bce2ffc27a828d027a146c79f92989d7328d451d8a33199e32445ea8c4927d63ff46d38de71c22515487190f697ef3ae46ad909d106e28ec5198bd518922fdc6fd50df999e3244a214bf79c2243dc3ea816b0a42239c0fa81f3007225f41f88c8906020e5486f841717ed5c7e1098af6ade7142c06c56ad82da59b60a08194a25338442908dfb107228d45198ccf19a631243f98deb21ee05ac15d90dd007244a44be83f105e23222b29c1c927d557ee6448ef91f7150c652b94312ef5572e6fd8b5ca28300bcae550cdab5a5b64c314d578faa2b8a109c21316010ab66ab914084bf10b4a664213a712084c12f879f0e2e15fc1568ae783aa5b82156d3890426097c3cf871715ce0ab4866514183c62ee48e450cd8f3e5e9c8748d5785461e7c0ed923709a654c212fcafd2282084c9c48d5704be0784c3183d5192e1c5a840cbb910e1097e6718d5715ce452c10991e30cba)) (q (ReplayFast.packedGroup 6 0x55dc436410d859206d4106405188760bc43738c21199e30440e58ba311820274028891922de0434696816314b221fa610d07d215127fe57e80051cfa084c39f873d13fe2bec00d98b90ede2bd457c88371466308462485c7317562e60028e7d115e084c39f873d28a227fc57d801b2e622be43b898b910d539f600289ff15f639f4c5ec77115f162ee7078af0b173182c31d98bb15de2be441b9459317228d2c5dcaad156220dc5198c211892171c7078aa8b17351a462e9258a8a7080412249ff93fe2bf27bdc63f10d527feb9898bb317a27fc3b78bb70426001439e873f28a620dc3e5801b1476287c5ea880519d663047bd49ff800a62e445789ff10d65cc2c61c2a3053e0912c60c7cb318562e6c5e98b90426001439e85d9317a62ec4ff873f00365144b9880d9314e55dc3e598c107ae064c0a780f931870d5c1b9928ab18320dc3e5829f054628ec5198bd5189233ac0f6824506e65ce2c5ec00515f562ee4ff9731000a62ec457886eb17727fcb98800515f621c4c5cc76f1cfb084c002873d0bb21cfc00d883718431f2c51a8a3b199e287c5ea88030a7a1b9c3e58e7d184127feb988213000a1cf439f8bb9317262ec1e7829f13fe0d5c1b9883914663124855973893ff006c4ff8244a61f4c3c52c49ff93fe2beac5dc0052e6218d445786411fad62e600297310c6a22bc5dc864105463f5aa28cafd2e6200142bc9451115e54b4c55c8372e0f28ccb17cc4921d551462b997310c6a15e410980050e7a1cfca28883714663124b17914b2e0e0f34b9c836d2b555c1e8a5909d106e28cc62488710ede3d7c71181b930c65ce4b2d8009023e46dab17c2130af2001439f873d2e62514441b8a35199e18d4c55802d23fe1dbcb178f1507aa618cb83865d316315fc01691ff07aa0c8c194823300fa050cb79c00f0c121d840db562f8c6a00b48ff83d50056045cb17951d13360b2cb77545186f2281cc55909d28a248dcb7992370abe006c2ec8635095a62bc28788652c1215fc80758af8996133c23c54518c6a21c43b79451064562ae31a8b9501b262ac4384a078bb20de40408193140d62ae31a938b246e2194c53c55f2f29629643896f101022e52a96d52d27154dfe648885910ae0a34315929326fe3712b98d7311601275601489d50c5d56ae2bf85812b55603e43d8c89057606a49e157d984ea06dabd5c83714665e0e6248e5cae63084c57b8005301d5c660a4814b06495826319855f0db554265988547166936b66d6883c933f20ac4cf8768a933582445954058f3662a29f8c1e7036662829bfc43319120c0417f88b2a37b46f4437535380be5d828dec81b10e146ae4528e1ea2b751c440d938c800b0014580513b83da0f9287cc81d31563332810c2f10dce462c77d4a1185960eb23c9c0d90a1d1d6e6348e888683259c1a0445b84a21d6a140c0090111001657e821315ee116c1098005213a083c50887930bce20dc3ea8a3318920a0470e479395f2116e57e879308b600141098af70e7215cc41b8a331a56312451a86e720421e6443c87c30af21d9443897771912134c57692371b5210e47168aa921c70c3c6af5085a04e003a810c60b15da4d4c577479395fa084c22d8af70af21b9c9f88837146a1e643c9886b10e2322440a8a550ece134c14c91ff00620f4475c86691deb2b6c1798aa89d732b7c1798aac9acf2c143348b088f271e645dc85fb14aa5eac3b5445b8426179c22d87931ace2d5c8718b6a9acf1e4c22d97d897ef333c6488df91acd1e4e2b987929207119c810479395fa116c10980050f261ce44818b0b106e28cc6958da922b5240e39c8837146a28cc5768aef18ba1b9c21c8e2d154635ac187858c8f272bfc1098af70f260c1422d86e7142236f44818837146a28cc51e8cc319224ab462489e910fa2fdc58d8ad91acf3ba4a4c4bf790fa4ab46488ccf0dce36e43c797832355240e508879308b6283448180310252338c3738dbd10fa2bbc3738837146a333c9568db90f1e426c56a490399c609f43738dbd10fa2b545778837146a324495689029423001439c8aec941b158c89d47938426001439c8eb916262c9441b8a3d13d228cc6248b591ace1b9c716828f0e8e116c3fe8dbd10f22fdc3f08b4f21f21e4c5068a1111ca238497d937e9d73116c1098eb9060a2c7441b8a35146628f46618c91189227a443e83e122ea13943cd80d92f4e5e0c5a34eb988b63ae45774bf7906e28d45198ccf189239f443e97a717ed3ae63738305106e28d45198a3d1986333c64892ad189227a473e887d07c245d4bc197a715e9116e22d8afc927f1e74b8c445b8426001439c820f0bce116c84e8eb9208a2c2c5a98b59106e28d451d8a3311ce2f546248dfb1c2243dc15d85211dca11840b588e9127e25dc4968dd3034e07f41f3832f237a1e041418a469d73116c109909d000a1ce410785e71d722d84589918f106e0a0651a8a3b1466333c4738bd5189237ec70890f705761484772846102d623a449f8977125a374c0d381fd07ce46f43be82810e013ae622d88371d722be26b3cd67315d2e266fd8e1121ee0aec290816b138112263bc878d161a2c7c21c862b1b9e2ebc46989ab002a122222dc65d000a1ce41098ef50ede206c40e879d1fb2116c2b98b59163a542441b8b89168d116e77a879b1fb21e7440e881b0ede) (q (ReplayFast.packedGroup 6 0x1d0c3438267213a5eec305927f234618242bf888b1946137c40b96d913fa1b842f280e52de1468e002908520b21a1c8d1527f946635ac65192f92a2a539a8d1cca311164be43f68177008141661339058a25b100444650e791164be43f695f8a10b099c0028897113e41662b98837146a324457f9025af7659748d9858795de4cac57a4267800a099c40d85871fb2045c96387e51782222a7aec3fd2109161e13387990ede161c6cac83715fe2e8651a8c9110475a1456a42678ae6099a302cbb90c7e0b9c2b3882a84cf00143f2882317421ce46ca8db50d321a6c02082e51056267c2b382670c0936d63f2888a9b2b00143f288230d0e222a411cba10e72001441b8a331a562bb441192f90cba1a5c49fcda915e1208e2c38ba10e72001444f8837146a334c62e893f112e0f6441180d90fca3d74bca857f273a62d489697eb02e2100c6ca81552dd2539c02f8db5164a2a9c56c975f06253d763f28f5c9efb0ff482c4ba1800a2e847be8bb91c2d3df62c3893f206a00143f28f7d1946222c446869b07c2010420091289efb00142c3893f208228d46488ba12bca253c3f2889f0b02003cc5a869b0ece4be412883e108062bfca73976d309a5d7c1cc4f5d8bf61d9249fcba1000a365408b939d316a0ffc7344605805a36522fbc26d0ecd161e2b9800521ce40943f28587103624fc41b8a351922333c3cd879d1fb220743b78f7d0e72177c8d185f715da62cc42c83b50c0a00340e984771fc22234445869b19be61aa302d2b9127e2bc4446888b2a5e197434d8f5d011e49fc0cc81550c0a1db293fc37924fe03d295cc07d273517de3ce881b0fca22344458ca30d3617dc3b682712a5d49fe11f832aa347045c8ba92c720b30ffc95c4f7d800a439c81287e50b0e206c49f8837146a32443cd879d1fb220743b78743273a003422c8aff10b20ed47be801d0bc612b4807888a9efb020419494730eda1804445493f8d2e222a2c3d025000a439c49f8739273a074c5778837146a31746da805f06520ed4baa858730a936d62c5858d0dae10e4b2e8b58927f00143f28767308a24fc6da802b2bca0364812947320b23df400498b50d3649fc7924f7d803a1d0c015952f1ef941666da802b000a1f943b39473127e02049ce98b50d365d84ab092f907c244a25d0cba100093df600292f9111a3df48078823234536d60028d9517431f948968ba10ec924fe00287e5127e00b4015951d0eca09d45d0493f800a365449f905901b21d0cb198031000a1f94896826d079236d282cc00520b2439e44b952ca0b3409400290e70e8641640a998bea573328c02040a7814e003a93fc3852a2a4be28d1c5e30959439e39c902521ce0012894cabd15aa468c54350e7a9b61f9482c815102a61d9ca398328a1b701e40075059a9b63652812c0050fca1a1c44f888a935f1b9c41b8a35199e26ba772cbd5143e1f3c98582af10093a1686d85a69b6b42a4be549ff80ce2e8a002c005160126be9798050800b0014b8f49a3a0b211b24a5c9a3129524be52c89b51b7501463738050878f2e543208213976e21ba028cc1117461bfa002cafd0426001439f873d08f651444ff8e850ede179c1e3914b125e36d48128573106e452c1078a3b146601444d78a1f1892200c77286230d5e387458f5025a29624bc37391289b6b0014109873d28a21cfc23d8e85078e452c497876f041e1ab457d8837135f28ec93f8a1f17aa008c0128805100633c467582af0a2a15344a6c94d135d24be37390e6878f084c002873f0e7a11ecb9894511d0a1dbc10785e7172a04a455183c7106e01463e58a35147649fc6678a1f17aa30449738805100646b46788ceb0386072c15785430052238446e8411204a262c4c8892f117619bc21e846d03fa019c02843c7800a5cc4a2889ff1d0a1dbc55186e714f236d451a8ccf25ce15cc3b78a791c46072c6da8a3519a60da45ca812910a62c84c64843b17460e244708bad12ea0f1a93fc7cb146a28ec6678a1f17aa3044973880319e2072c277851524113b96c07914b15662ab45588aa7106e28d451d8a33199e239ca348a1f17aa31246f593bb100a33c48a990f724fe4a6415889771dc93a164ff94512e62084c0029665213a3a1495c5129a29629e489483690ae24cf466852b9a29615cc8738871076a4ae48948a35147628cc62e8cd317aa31246788ceb14d20da49758bad15de373c2198cb1268a479295cc83906d229a2894d14b22522c82873cab315621dc47118837037228d451d88e717aa15fc2c08c0119d6003c5f9c25117e53a160029665042642744ff94512e621cfc305863b0c7e18d48a5820f2f5a632474292b914da2c7c56c836921cd3a1641b8a35147628cc5ea8c4919e23a1467557adaaee5eb295cc837146a28ec5198ccf18ba239c5ea8c4919e233ac6d08a770ee237746008e1d21ee461ca2d8433056a4ae2894ca7916ba0da46da8a3b19a22f54894580f94d2368457756658426001439e973128a227fc06c98c12cc93a16c078e84accb6314c539664b18b15cc43883b52aee29a45518ad505e66312c64cab314f22b941b498c785e62e12c60c9ff28a25cc441b8a350c76182c53498c1154563163a98aeeb1832bbc62e8dbab177532c2b5852d0ec9603e2908aad154219bc5c9980eb1732a841b48a66a15309b49f74e7d8c7e) (ReplayFast.packedGroup 6 0xcb40fe893125315fae447975585a657e2b1acaff0ec60394002888f11160b4c2b98837146a58d43f795f926fd58d66489024a46b5d5441b515b88d62f3e2348bda8ec72bfc00292350ae62f3c072873f0ec632bc41b909d146a3244b1a978d096e182c2bc860926fe456ca5c87f7007660628add6031e7a224a3b1c005246a15cc5e780e50e7e456c4428763106d5f2e02080a927ed1d8e51d8bd526fe1d8c57b57c9a6821a023b1c7f10f864c2c0f6857f00820d349fb95f3047a003c0db876304d65dfcbfa57c7976a0a641ee537f95ee28d46488ccf0dce4dfcb98515b800a15cc5e780e522b620dabd6c17102f603da8adc893146a2bdc6488ccf0dce5cc48ad804108024dfe56a929b0f0632d4973947709ea4dfc577515b99225cc4373840319123cecb668c91199e2b94a6c8cb510b2456c9735755946a3244ba3caf72e63215cb13c78315f5252e4a582deac271e1c711828710094a6ec188acca0b3134cb134bcf81ca1cfc10785e70a22416484e8caf0ae62f3c3e18837146a28ec5198ccf11ce2f5494d8b6716b22d84512969d0fba3004772981d27760cb494c81a703fa24c649889a6a537039439f9059000a2f3c41b8a3511ce324429988850f8632bc84e803f007a584cbc68859273a621c57c802b19121d5c13d83910d8a2b8479d929a979f0014072873d246a156482c8caf213a2f3cb0997310927156401e853b2d32621c24981410db92f3e5b38b5916c220dc3e28a351476239c5ea93bb1d2212dc5e75731896e20dc51a963591ce2be43aa87c515f5584e3059634a46b03944584a2595d228945685059800a13643f780e5007a41645109213805a1434c43505989b200143f787648c732c946dd8ab6870707d43778a272469039657e80e50e5a1cac002961324265cc432e86990d361a5c343857320b25d1c1c187b9022e181402083fd075a0ed431c5059a0b20102ba3c0052e8e484e3d49212ae630394b0980052e625d54ba38383101a2f944485755800a0394b09973119465d1e40d8382ae631f943cb857f31461d9a909c8972425584e002961301ca1cac34b865d106e28cc695971f927e2bb2b09c0e527120014b0987a91c2e38645dc96db85461c5ab09c0052c264be2b32c31515454a3e377928eac73205c3f686e102e21012b09c0052c2603949c496390af21cac5768af1106e28ec5ea8af91c623482894cb79225158e63f2879728e5584e57f85732c26039440d9856ac671604b6b561381ca001444f8837146a1cb49c490352c7250cec269433154e18845565473ad9e46f63b393550e2d42165dc87b1271d41669398fd9022e4b1a3accccf1922239c3ac4c77912e36d22f2cfd9308903960728afc8b0f20dc571928f159512261f0889084cf0d9c50740e595ee161c00280e520b242142448c7704ce51cc3a185e50c1646f441b54738b0e416435680e5210a122463b8573060a0e24133909d0bce1ce441b8a35192251cc667929b164a5c7c589529b9922333c6f393eb1ffa456e27a828d027a4a4a63bd3511772456a5d3cb1716564cac59a460587f6571a2c3c26715f11226002857901ca099c2b984890c0a11ec39c8af70ffa4274343865d15f2161c5d3860b2ad52e9e5789035106e28f44f48a331a5628ec5ea88c9146a31746678aef1bd6169c2c58d4b185646d42198c77155a38143f98ba698ef1ad4359813302b6153c8b089ab15021fcc5d74605800a42142b984890d0e1a6c34c865d0af2039413387432cca31dc302956a8913001484280e504ce122439c929b20b217943058af92c660fec97c505981ca416494dd2f3000912262b980050af20394133909d0ffa179c3a1820f25361ab42449731106e5b6c51d8a3316162cb45ea8d212c261f0c94157318c6a55aab6dcaed106e28d46489473199e5b6c592971fb166607421c877d306a2752b6dcdf91ffa379c9f58439027a38b6146862c891342745a98ab1163e2c3459788371c5a10e42338a351476072cb6d9835199e31744cc8db923e212244ea529b800a039494d92f3aad62ee43d883cf1c314a6e2b98837146a15e413392f30dae5a2451d8bd5210a001476c8af69b4f333c64888e715f22bfc57b87599b4e3ff46f3877927d613d41da813d051a0eac6e28251133a1d5c94d8758a8a35144585458795fe20dc51a8c910b0e2bdab32c837146634ac51a92f30dae36a4b445633a08228d457b8c911b4e2adc56882f11f4d584e6958b0b165a2b242338de92ac31c9419b8d6aa9b746cc5b054739b4e2c9458984392e8d4bce57b8af91922369c5929613162546f651a8c911b4e2bfa8d1d7c710710396002908501ca468c343863521cd468e002908501ca099c8d18739213a51cc8de92f2a8e742745dc935125e740d456a98c71545468e002908501ca15cc41b8a331a56099c84e87430af2468c32e86990d3631dc30292eb237a4d1497994519b522cb29a2d0f1154946f670b8d1923794bce5768837146634ac51a8ccf1c2e1dbc6dc9776a5d72b6c6d48ad68c0b2ee43d88604a347001484280e5106e099c84e91a2a5732c2c68f8b2ca4ff2c5c76b8b02a347439c5dc935124fd439e445880d1c2d03968428267000a416407297c90bc927f665190e68bcb159434384a513fa176465186c7005a050479740e595fe15cc002908520b215e441b8a351922)))) (q (q (ReplayFast.packedGroup 6 0x2beca2c8af68243454402e935902423d7c4384bab95f62bdc5778bab15f1474e2008892a37b2abc558937727762aca2c3d09d0b0d45462018892a2832b845728ad915c62a845d5d25928b109ee06880e5000a09ec39f879f175618d49a34bab81a2039413d873f0f3e00149c48717055a27243b584d30ece1fc45d59035037236543a294cb0ae615e430385fb08f24724435904128660ed41518885146a00c466980410296060405494e722530c44551427b81a209ec9c4879f31461c5caf28ae6a0631d749a3427b800a09ec3f887ef01a215fc2b985790b0220dc51a8a3b17aa44a4818952d110a45048de800f03a662c45ca965b23fe0ed426986090ed603ec12896cd22a146f63e18ae10dce010456d800f15764c2c38f8157033a07ec9749238a28315e41b697cb2b5540c600280d104f61fbc3f88579225216042bf86c52dd20104007914110e240c45ca5141a9ce20dc51a8cd30f860ed47a4985b1912272c8c081b9036e07b4b4d46c58fde1b145ca875d0c1204440a29819110a21ba362c7f10fde21ac43888851e920104007985b0d8944a62c0857f177217ec3d39784935f1b9c57b48db95822a7c6dd8a6484f7001406885730afe1604449873d04f6236c5ca800f03a662c246dd1ff09a61d9213dc73d106e28d44a783e111b6539cb74827b135e21c43b383b523a53ea627a981491b71cf4200840311b626be3b78b95025226bc57b49cb8dce2aba4d7caef135e2a8a46dc8710ece3654138829904ed1cf65dc85fb1395124e55781cd182109ee7d48ae084672ee443381dd30c5034657f873d01ca08cc068827b11b62b548948837146a4a3c2498c9115f23ee41da838b16f230d2894c5810af215fcb078837146a3244bc6860b174252e4bf2987f1fd70dbc05b4ba18b0214cc9ce860903b64ee246dc0e50466034456a9041146a3244b5f427b8e7a236c07282330e8a03440028ad511260f8413d8837092728d49478c9115f23ee41da912884f7224cb018837080228d464888e72f1a182c57c8afb0ee6010480084b7092508ce39e80e501a21ccc1198b6716262d849b58579166908ce07280d104f6583c39e873311b64e242c0823303c22e84756d3b9307e182429987f6846715e411985790afe5b847f581d51f7509ee13d8afe9743182cbbf981d1d5a450213dc73d0e66034446d938901ca0014449857304f62e840bb857f0af21604119800f03aa1c5c3b78feb237a5b242808f2ea37b5dfc31b82a72cb53faeb278a4b2d092e8639e827b19be0104165939d03aa06da13dc73d2712034401e803f080a4e740ea82010e2e06dc14d827a84672b9456b8adb26d62b8a068c00517421fc446d873d01ca08cc3a28feb0ae64e24020857f0b02003c411871703b60342411d24d0eba18dc41140d18afe160400787f10e2e06e49aa81d903621dacbbf84d30c0e00c40c79879110a40d482083d9146a0554669805f26f60344a7396649743001446d873d046646f45d08afea37b4e2401d91bd0e16493431b81110afe18242c087612c0659140074ba1800a236c39e80e504661d147f59389112651cc3b18cdf0ede1c2c31b857f174216049dc96f297432e848204feb8fde1364498977f092536563f78fea84672bfc00288db0e7a4e24c51977f0afe36542c082330fe2010400781d50e2e4934818c75d1047044430442338b02001446d873d2712628cbbf857f1b2a224c1f094730ede1c2c41b8a35146632445cf88232c065b240078761036e07b411990b52d0a539cb74833b1575208ea3987a119be208cad6840505965daa411c837146a3244a39876f104536569c4803d007e1fbc26c91bd0b0218243b7870b2772365246dd03126fe039400295e101ca5e943a2903126fe1f0c39e93890a5a14dc2bc8573286620dc51a8a3b14662f54695971516ce2ba45a78a9b16c22cd4b598e912d6a1bbcb0a91f303da32248788301156e48e41b7866b11b60d42b8ac8e719221f0c9c4939d2e2a30c4c2694db1f721bbc51387731df15c5642b876f0e2e076cb8a55e1a9725782bd2c73d0e6640c407285790ae620dc51a8a3b19222f54bd254338bc65642818caff0ae61cf4c35873326fe00143f887ef2712039441b8a3519220104c5998a70e2e4d545d58581001e076c81894332ed962ce20195e0b0d7001439e80e50e8a15cc41b8a331a56083c9bf87f10fde15e4c598b3530d601045898ad11bd2100c04793f6b1674e2400287ef0fe203943a2857f106e28d46488041314e2b9c38b58a78ede49343ae88570222182c30458a383be446ac35cb13166a119c5b38b4f0a962c9441b8e4b147628cc04f8099013a26645ea8d2b1dc2121c6d4842d002a199c5c788d120de1c92bd2d7a530af30c436b96891fe6536ac0ec8570ede1c5c0f09714adff37cc57a5635807e1364498876d0eca09dc3d0800d0ade3f842bc8476a6ff00140728f20a0031bbc800528f96ba4a3c566493189b2272a3b1d24d28e51cf607280050e7e083c3b185730e7a2d64373888b106e28d451d8a33199e239cc0e89312fd6289239ec00501ca1cf43b196352dfe615c41b85732fd64dfac2bc03d0fde14cc6578837146a324442b860b094a5a64c07c141310d5bfe002876311155a7601e96fe92632d643738bd50f864c2c5b385e70a221fbc6578b612d3a2894772945b0eaa) (ReplayFast.packedGroup 6 0x3034ad5969cab231d04a3a85d72b215b765938b1508725b72c0ccaf7257a03440d586e730321cec1bd981505da2274606888b0f861fc43f795f9303a61ac577587795b653b456b586b95da1e0c21c94eb15e160765728b312cde29e45668dd7253626fa5c3c939011e2e1aba5c4392e95606695e81ab01a21d042eb981505da227466c888b0f861fc42028171094a1b8c305853d15aa1b9c9128783027f04fc42b58158356602e57d97f98a8e2c02bf4d179183a3f940bd8ee1ad9e102a63ecb4f166a1b9c5b38b130872119c2a591c71dc23c5c333866b132a264c6678c1718261bfc76b828f18f94af695e8afeafbb0dc4a8a89391fca5f940d880a92909366e6cd97a502415c565908e0b1695489654b8acd2536489295ec1ab01a24af439d8af706f65c52bd2c2f9157d5c5657797152f0b2c3c61884391dfe5cc295ecad515ee06ac95e976bad9a539295ec0d103560dc4577857f0b024af4b8acaf525bf1884b988a4b13e226d465a8ffd0b154af63738a9718622d2c0079731033a292c52289f1136a1d44a2193030b1610cc02f9499064e0c946e281d72db204a40184ffd8372017c19349fd90ea22b443b89fd15ed21de1b8947510ed27f643a95093016151c5a5933d1ffa2b320d5c0d113fa34e45808aff0ae606aa75ec08506fa175495e4d7385e6623a0d5c0d10e5206ac57b43419ae630e211ccdd701320d7c1a089c6835703444fe8ebd0af25dac56a873515da2bbc37388a70e8e10e457881ab29ce08e4478961b0bb6292c29e92df2ed906ae37388a70e8e1cdc2338d2f2ee25c540d58a86aee3176c845576b95aa034439b8ebd114e1cd42bc931f15da2bc437388a708ce2bbcb5f974f15062984930c2f924c15d3e21c8a691d3e2af2b5fc5db1a8d4c7e66c83710bb621de2c0857f2d7e521211cc6e70e6e119c11c84391a5e5c546b581ab1362373c540423995162b04b718aa7200a08e453641ab88721b9c98f89951326333c62e8c171a5637e437f85891dae60ec6d4862b10aa21dc0d5571594c6298417981c91ad627b46094cff88720c94191805f037233fab5fd37d2b1706c40074ebd81a21cd475e857915da3ffc57a4d3188ce34c27ffcaef15e21884b384ffda40e3fe2796ca9116562b1c233958a9d7b257406849fd8ae627f25fbcadb1a3e2f5452d987693fb3cb457f80d10e5227f439a857917ed3a7e00983e706be3af25fbcbf71ffa2c3458a8b0b0aae5acc6b38e9e9ffb42747fe8b5b165a5a6ca548ec69ffb10e47fe8fff165e2d24a6d96718cd239527ffc7790faa5864a758a4b2d12215a7fed67118d23ffa5fbd09d16362c5c56c8b03163a2c9cb3286691c1a36f452b8bf72d7d3cb62b980d10e5227f439a85e70af21ab484e8aef1ffa2cd45b78b6116262d64233918f08723cb438f877b0efa27ec4eacc5d13aa16227fecaed1ffa2bdab79ccc919113ff65778af915e210e47fe89ed182e119c7088b00970f2e1c92153d3afba2b624eac9d50b193bee5448b0d15ae2afc9e98efaa147428c59b56bfa13a347c4fd8bd5199e296c43d977d08723ffab59cb0d0faa2c52b4dd04516b5599658f87d5164d27f62b989fcac8b292cbdd56399cca59124fed63901a2226c44585790e6e1ca439a89fd0f865a6cb449664ad374274b27901d15c62b645748ad715c261346ce56398ae6034444d888b0af2223c4fe87290f86226c84e87370e6a58e430596652c9e2b5480ecaef05f22b445648abf203a53b2b32c7c3160a2c5c596971d0872596ea3489faac9f23b45ea96459a3e2bb2af2c2f90dce23b44198bcd17aa10ec219871f0e423e1c23581fb17b601945c54f7b8f663dea4eac13b13a9562e17c918b1bd950ce17994c8a37b1d7c0db50599cca1c9a5d5c20103a25684ac54ba1977217ec3d397f893ff01bc4ff4a21940a286213dc5fb20b22882090c62129c1034657e80e501a209ec09093891756583c9ce91bd177257945d081db307e1fda8dec7b503b21c5a5d5c5790ae6034400280e504f6124c090938911165794b228bab0e8a601c64b870b0f6621948de83290c123cbc04094cb0a5e50ca5d5c88b2c8a224c2c0857f17560784b4e87170f6621948de8f2eac8b2ee443197e8abcb09ec41b95e1946656b656a8af90dde568e8788aa2a0732d7481c8ab2a6ff2bbc5518e7914d14dde29984dea37b21c464b870b23794d6664b88710e2e0a8c1eb528f85e62a8a8dec143065145065978bc914ed3ab60f0977097e72bec5d9ca87157a5bac57c4493913218d4942960f0b02387c447935917e652e2090c0e50e7e09ec06880050b0215cc2bf849302421f0cb078bb3273a074c7564bf38a6618225d9c837146a42745d994e719112ece41b8a3511ce28cc84e8ad515f243c49478aaf001e3004a2c8201176504862b98581092620dc51d8bd5146a239c2bf909d02422eac56a85872536322417c8ac9273a1f143ee8c0103a62fca5d5d1d3001e0db40e982012b45048684e812129ce5ba45c24121906e28d4473812115aa182425b91bd106e2496519909d21e1124e107860b1772190413e849303ba0f4cb2d4493ae9e20dc51a8c5d146642748a0849321e24dda249c83714762f5451a8ccf1466427456a8af9251e2eac5578aa7261610cca2c8771033e124ca4c8924975720dc51a8c5d17554a3e8788ab2a2a3)) (q (ReplayFast.packedGroup 6 0x3440d58d190af254b442188a31ae63bc656a8af51ccf2c0457b8af1157a2a1c855900b0cd2597a6b9d52d1a3216042bf97e9001e1e945ca8865275a0c940d8808126f934664509351177256621a0cd1910dd0a4e398890a835715cc0d5425fadf25db20d5c1ab01a25fe439798770af21cc4149825f05da22741f0888b0f860d046b98ae916262a6c59a8ab715a2119c1ac81f525121c9a6b9c1ab01a25fe439798770af20a4c398825f0682227477d80d10e5e15e4176889d11160b4c3e1873127121fbc6b98ad700823bc40b885db2a8535ce39882ed113a222c3f78aa305a60f843978405104605c438b9543037227242ed876b09a615a4370860b15de35cc5468a831b8629826b9ccf50fb70d641b28a6486832274bb88aff113a222c3e18d730fb62a8c56a8aef05e60d045448a8d30f62a521a0c3bb05e62bc4576834108ce532453b47db913a2fda12fcaff03560344bfc872f30ee097c14994e70e622bec5518ad5077615e40688af515de18847578a4b149e26d44aa8d2d1cca27a4576854b0d76060c5438c3914d200843ed884310822f4c07c47db91161f0c7338abc84bf2bfc56a81ab01a25fe439787310af2097c54380d103560a4cbfc98770af22a8c1dd8afb27122fdc3ed88432c6a1f0c3f888850fde0d3c0208157015e15fc9be800f03621c5c3b7924d314e3db40948a4d15ea0b7450f91368fb703441bb96350fe222143f787db069d58d6068872f112658d4a8a587783560a4c06898772ff161ee3778c849ae735cc559587795462b5439898909ae72b945988b21152e2c3c6b98a78b0af2f5c5e3581b9d122a1a4acc09912b15fe614981ab2ff15f56baf87830dce5a147b68a4b13e239944788cb50e420bcc1088a80a8631f0ca18840308025f545aa8ae116162abc596846705e65324bae8b52afab1f0c577981b0f065f54c3b581b8dce2b945988b0f15663b5c179918aaff32bfc57b8afb15aa1e0cb428a4b0dce4a3c47857d58f061b9cb428a4b148a27c477b9344ae4361ec5b4570d96422d5463c8b0eadbb5b745ad563996ce2d645898b352c722752b79cb0130f65c84b6285473035591e167820cac732d9c3e58b6ea9a72d543e58b5aa8632d9c5ac8b251626275459a52bd95fe48fe57d97f915ed4896a698aae8c7318e453e52198a1a1f028a6cb27229a29fa149c573052546be73296392e393bee8d7888e9bfb452c3e28b6297ef223c44594bb0fde57e2149caff0526034495e81ab17ee37f42bc8efb05da22748d7c88b2d3a52e277dc0d10e621cbc0d5825e93f32c7c4fc8b029bfb2fdc14980d1257a4e246fe82ed113a222c3f8857f080a208c77d514388ce07d411c4dfd852606ac95e8dfd0f8603449c48afb0e5e2bbc57a914315d937f6068888b108637f28a1c57f0a96188409f876f1df758cc38b4e6795e2119c72f964f0cce1bc42d48bdb0e4d37f69c48893216a51ca5fbc29301a24af4398872f03560dc42bc8bf704be3034690d4a12739097e12f8af915da5c344fccb1b13f22c5a12fcae516622d745908a97161e30c4b378b4b0dde5e3452589b51a5a399447893031b5230ac392830104bd2fde9c4988e8a832d7454b8acd2c8e4ac2149c57905250e3691f871e85272bfc2a080d1257a1cc439793890356179c1498bf71bfa0e3458686ef1df50e3656a914b1a421ab4c279143165e5c74733838ca287486457c4d2195ca2d74377922497ef5cac7ac914b24aa1bbc3b998b517ee3cb490c93d7162d0a4e580914b1a4246bc56b8b05161a1bbc3b9943110f633041f082931fca27ec8a151af8b5634848a583712de61ab48d78adb165e1bbca18838d90f221ec90a9107071946be1b88467235e2b8c37794c9170e0f8466451af88ce5f5404791af24331bbc7f989fb17aa32444738a5b1f7248643ab51af963e087c2d489bf138634b462e8c91133229648f891fd10b246bc43d57d5ab722be2b79d14b0ede1e2c3b987890e2e2b8c54a8b1f165e076c233821f2672023c2d489c3138e34b45ea8a5923e6347c43d88310de201948934d21a2960dc45988b5d161e59bc69086ef170e27ec1f096f28b575cac8a58f5924aa1dccadc808f316a1bbc8a585ab17ed56e660e893903da0f84b9a87dc8b571dcc8a585ab1d6a04fc525854b1a5a37a459545ab8dde452cb4498570b5627ec5ea867b0526296c87b52559b6e2cba7accb31267a49522a0c0d1257a1cc439793890356628c2bc8541300e2d9c59a8b1315362dbc568924d0f96119c0fa97d50e4e08e46878a7d186e2d3a2a0c1ab257a61f458080d10e5e1cc4c519389300e493461b98b10ede2bb43e5872f186e1cc42a08ef195b62a1455d8a6708ce07d46eb8ef10e4d15063e5872f186e1cc455e83e705f23d645c9854114b22bc45438a6906be56e2c58cae516622a5cb378acd14f207d41f38238986f0df42ed8081032630dac3ed2bd03562c04068872f314662c43e59389300e1dbcc5a98b330fa2b6ac5acd670aae3a82c59d8a315e2402c6988af4b1632b945988b0f159a2d2c1f38d30b1474e241b8988fa16a601a95ec57925796066bfe89dcb02b10e458a5591853a0a7c19452bda57a2bfa4eac4391dae53ac4fd87870f0a275295ed2bd035660643db80d92b22605457b58798bae3362ac8c0d105da2274445960f29723014296959106f6) (q (ReplayFast.packedGroup 6 0x213c362945d0bba2bbc96f9784a8bb2b543738aef0d8a0344a728e7b15f6517457654e58d8a2bbc3109731149626d44f8966329ca0be42c5805f064e06e465a961b1599539636294e4acc72bd436296630d8a2bbc310976d149626d44f897e9251e2b945708aa1196a0c3c2c557e98c423ffa362caff0d8a226c5fc80d110961f0c69c97e906e20dec84e9025149629147328d6b2d9a2aec73b8a84afd31b1444d888f19462fe43f68d39213a4094afc94e71ad91b1636292bc97df2d3c5a3980916a11b162bc86c50ffa2fba362c6c515e95d6621c8e068d8b1b1457f56dba0fa295a362c6c515de188457b86e7243e2b52362c5790d8921a65768d9d15f11b1657f87fd01a2213c36288692c3716042bf937d2b163c92362c5dd0d894d2637388ed179610e476b961b0dfe1f0c9a4567180aa050c044565b86fe213ab1acaf927d62bda5e9cbd30649487e55182f3243d451e576914714d1487e7ff8afea1f3539c7ffcd6d2ed92fbe5f783711e5b0dd4b8d4f178dce5fa25f7caf510d32b545778aff1602402c5788ce7240e2bda362caf716023ffc57644a595a62afc5619671159106ae5a38adf16121b9c79640d18ae606ac06884a50d8a1ca443488951ef645dc4478f0f10d615fc3cf8c9726ee52e40a2969890d3034436284a5035622548bb9389177221a4b6d46c581a206ac25288952c6a1b1431a8e1f268e0a9c87c83d709260514be046c5ac6a06ac06884a51e1e225444782d30f86214c2f38bef0e761cdc2bc86c51df610140bb97c10c163c5c57b8aef243e2eae5768bab15e13c5e5988b0f16422d5421c965b1dad2eae233854b1e2d1b1606887370af206ac44a8f0f175621ac43785810afe3d2415386c50f752eae06881ab112a223c2018f0f05a62ee4bac8bab27395fa621c9110a1cf2a9c5578c7915492fbeb1a81ab01a212947878895111e0b4c87387412fd2539c77d840502ee5f043058bef1546177457b8abd15de2a1c53481c906b231925f7c1ab01a2129487388952fd23bec4478f0f05a610140bb8bef2f832254787886b0eba18225f7c0d10356129444a884d06ae58d487397e91e1e1d042bc888f2d3a1f0c31f857f0ad611e4be084ad00222a8c57b8abd150e1b9c0fa81c904462fbc73b57e9894a06ac0688f0f112a439c3a0888f080646ac602801d2fd252e4299852d251215fcbe097f930df211c256586985e62bdc8c28a86aff312940d580d1112a439c78796350e8246acbf48581213a15e43e197f915a9601e557877115615fe69be81ed0e4227ec83e8aa2afd3223cbaec4032eb30b4cbae50e7ac6a06ac06884a51e1e225444782d30e6a1c145f1802121ce1904a8a840529ba05c42c0808d2fd2211cbac57e9909a03bc2f05635894a06ac0688895111e3c3c68c952d297214cc944863f24aa48dcb1a98631df558d60d580d1094a225468c952d1e1e223ca5c853325124954a3a8efb06e25212944c895111e21ac7af9288a4ab18fc5dc9237054a21b2252c0d10356129492a88a30c6a387c7bd886b0f3e325cb04c14502963cbc30485270dc149560d580d1094a15e48f5c7312e361cbc39487312712317c8f58b01235f452c92a86ef235e29648a98f6130d147ae3cf98069aaf45dc7bd923698bf4e241b885810afe003c0ed94a12b9e1c5c0408c96894b03440d58c5f1aae228c31a8e1f10d643e41538f4907ae1eec0a2814b0c121b8426c84a50ad1456e5aa86e722b5355e2bc8af701a247ac39d8d5718be1b9cb2f8aeb15722cdc58a8b2716a20bcc21c854b2c35487e58489d5165547ae6ab87fd18be03440d587412e36228c31a8e1f094a487c43551ab8bba422a6abc0d11aae1cdc57d515b96624cf4b378f269aaf15e46ab5111937216226abc0d11aae1cd457d4d57835603443a088a11aae46ac31a90f910d5355e06881ab0e82228462f98810dce5c0488891730c162b6c56b8adf286a119c3348d571d89256e55c8b1512b62a72888d70122e62b6c56c8ad72ce22b7a62fc1ab01a2328462f915b22221cec2bc89979a32359c4cb515b98be03440d58d1915ca2d5488886e70e7615e4b048b0e9943228c31a8e1f10d648dc280850730de484a4cbc9971941359ebf4952d1146265c5858b5b29523b4c596499796021f2c4cb8adb15ae58d456f49978f961b9c7b08a591a5a399493f871f0e42265c6b38b05157e456c2d34997932e10e48f582f911e15fa668c8ae516aa2c3c37396099a322b3417c8b6925362cc44df8c851b52452c99e88a32a59317e068911106f61cec0d58d190af25824bf48c5f11465dc4ad54c5f9bfa42746508c5f0ee2597c58a8b2723422d42bf4d609222215e457b81ab01a254b4119837b0e765fa4bfc58778cd2471abfcc6e72a5a228c59b8b15164e2d4421c84670a9646ec67f808f246e0f5449c84d325115fa6a9688a32cbd5e56bca91feacbf1f2c5768af115ea58d66878ed6ac1344442bc80d106f61cec0d58d1916aa1b9c06881ab1a322c845878b312cde33fc5c3923707aa18fc94484d317d2228c7ac5289ad92621a888c0d1035634643a09111251215e477852899146175c70f9609246d44de15283228a832da48a58540a22344dc06881ab1a321d04a1c857922224a22a1cc8a330f144465808af115f2444487595b914b2023ca1c528981a206ac68c8afaa26f) (ReplayFast.packedGroup 6 0x34846aa905b04be2bbc57a80d10c42504cbf78b00a0b71e5c38887132e4e078c0ed95309aab097c69080d11aaa45cc82d88ad277e097c6908d550d8a03445778d4d15e9416e690825f243e355656f984d15b62bacbb68669149634b49754905944e295a2fdc7970e221c4cb9381df03aa54c212fcd210d8a034412f85810afe5b5c603425f95aa2bd406886c51a4217ec82d8aef0c4243f405e86212eda293c4f48a4b1a5a26d45228a4d2ebe0cb406885e704be2bc43a386210df24c0c21587110ede4934094890522ba119c6aa8da8a2bb25a43108aa5268a0bcc8c386f10de622f400388bf1232262c4a1843f004e13bc130916902ca042a482d3030c422acc587966f05e6461c6d4842d0b52048433580a10de6241212fc62104bd43f606886c51a422bbc2f0884f06ae4574551505b9e1a226c83a85e08bf717ec56a4eff9e1a226ca4745fb8bf62bbc6908eff21fa2bd405e8af10c422bec5768abd08ce397c2a582f90cce19acb1689e514961aec42b920123fa06243c4905aac5b26d46968e6511e2162c2d486f10de601145ed88b70e4e1f3c5c550fd95ea03442fd8d210bc2316c77f8afb15e229a45768abd150e152c87e54d995f24f5c5764eff81a2226c6a28efe8bf72b545778d210d8a03442fd80bd29b258b457a8af10c425db452589b5149e27a4526930308561c44926812915f62bb473a84671aab152c333866b0d7635543e78ebeac5b5d7cb7c962ca9b35d7ca7380d11a722fe444d87ed0fd6223c425840506fe05dc2c0857f21a2003c60381d905d220bc3b787ab1e5e182ca6c885e8bf72bbc69086c51dfe17842fd92b2ae9f076c60356bdae4e58fec129633a6aa1daa930c37f1095348656a80d124c23484abec5dd06fa213a690d2611a4251261b8961a9a9b18845788abd1602504c6a64d2181a21b14690926115de5124580963f2016504cb69544995ea51243cb87110e261114b19544994d22bc457c8abd16021bbc3348e56a4c3348456a9173243e22b47d28aef14d22bd4310976d149626d46dd8aa2a43f1b14068921395de2bd431092130f2e1c44215988aa4271884b4f921e9b070df415c4d2195aa498436280d11a42360cbaf8aef295616042bf92132892562c9be95b317ee211491d844d0e1e62ec6ca84790965512638a871308561dbcc4588590c42292c4da8beaa4270344b168a4b136a512421587150e220a943de85010a1a484cb64957ca8934c0c5f54d8386e20ae4b0d4d21a4c21b140688aef1a42273c1ab8d8328924e8c551963f22bb33d4c459103837245726c1cd830ad614b48815449896612d4915853722075a744494d218d8a498457791030bba211469085fb81a25d7c2c0857f01725af42fd83e114d2224c97e87f10082003ca248713249a1d740888609029a0602a24d4e7037207545518af50c4231943ed8a868bf75d7cb5e937b0b025124a7383d907320e6c12880fb0bf6224c97e87f10082539ca24975f073603ec05c80d10302066c0a686090eba1c442158af50c424c0c679976c8bf722143b687670bf64934b62c15502e20662b5ed4e72c5a5366525945dad3e23c2a24c92314a258fcbb653499b7629a28dec37f0571440e93086c501a2212c447888b22c63bec1698aef080a05c40bb910306f6082c2c0857f001e076c8de8712a2070f641c085810afe4dec00781d50e261c5492698a708560554525860b220549860688f0d0bba2b5477fc89b111e2fe43f587ed2bf2226c44786c501a2212c5fc87ed080a05c40bb8aef1dfe462e44d80d117f21fb469c8933041616042bf800f03b63024b5e81b69dff0f64baf83810b0215fc9bd800f03aa3024389871502aa1dbc215860b1dfe217a362c6c515fd4076373918a8d8b2bdc362901d2892498436285c1269149869308af6a863258417c8f6311e20e648e18eed03f653fa930caef203a1b14068926129b25b1456d889d11161f0ca768ad70bae598cb625261a8ba407436292612862227491f5431a03a48fc06896f30d8a1ab42f382ed2862222ab79c3711095498680e86c528925174577901d0d8a034493085db2de54986373981d0a8e498444587c330d55bce428837f06fa2becb79888b0f865f52b31c89d1091517636285d7203a4d24a24c89d30154d260688848a53f117429e84aaa03b1b1445380d1203a494e2e08848a03b1b14a2e8aef114e034480e837106ea0ddc9298ae115422a145338c6726522b5a929caf70d8a229c068884928ba407436285d706e20ddc5778357253e2a8a80ecad5203a2bda91ec5d70bb62c2c9298a74a03b1b14a2e901d15e21b9c57788a701a251241be94e7191227ec91e934915d948f645385651a6a1b6c076923d0966107cbdf54498dce0d5c45380d11e1a5124ba79662a893229c2b286e30db60534bbf8195007a00eca24882f105a1e743fd501d8d8a517457780d115e2229c2eb85db2cc61b9c1ab901d2e9f4984805973129ce0be41bd8abf2e9e2a0a80ec357114e0bb469c8bf907c21f0c80e97318dce32244af89fb17924d2455f4c6786ca319ab31ca6505f25392930cb15166e29fc569846724c153963738a6b14de462e8c59348a53f0bccbaf8a69253e2bb2a2ec6c501a2229c42552df86b629a2362c6c515fd31f62e485dd18f91b16362966325be0dc4bb58ad4a5bf2bdc57a966301a2))))) (q (q (q (ReplayFast.packedGroup 6 0x5c12796d09d19112566411895906fa3cb415c8f2d01a2097c5d582410a82228c4ac8b01256207848d752b18afe301a796c0d104be09045d585411146208c4ac8b0122964ac41be8f2ca5632b945ae92b10dde4a2694d8a5692b3097c2a088a31756539c580895917560904580914b1ec22964a73945c904715e4411944925122b5298ac45d26294a262a0825f11464534b4f90eb2db62a8a8a6cbab1601208e12f8541114609045d58823229a2baa411caf11756090412f854111465ea458096d314b234b455e82f91046468604c916f15e93f7e4328fdf246d456e5568a63153e02648b7514d95be2b6c5728a6715762b8c3348f931c1d256656f895915b508ce1be8867177208cc4278323064a075c06993389e5b3e344cb4efb83c61c4a778d65f165935c657282f322b51ebe57a8af918c22bb22a0cbab04be03443d785412de63cb442547af8c6a328470f886b054e3d24b0483d68a832eac120825f01a21504435886f0af20ed442587af1ef6355c64b81451e5e00fc9ce95a11ae20dfcb9497009ae30674a73835707022b540ea97a915de1c540db8af1085607b4b548b0122963d843348a5914ae2584696894f067645bc2d2839b07322994565809302c2096c91c47af84be0344424884b10d621bc153857f0af209047af87bb17d2142c2839887007a11e47a4837d06f64e822a0c25f01a218fc3208541192e35222a0cbab01a215046a292612e35150612f863f0c1609045d580d10f5e495491b9677246e21b43b7909d15de3bc442485c515ee1504580914b1ae23d8457691a115bd35c652b8f4728d11ebe305909d175609042bc87ae98c31dc48d047afa9ce2b5457797a9191235ac52b89b12da6162c53f806d157109065d5825f01a2228468c8241286a18d422c93c12e35116645094350c6a35c422c85dd1091116645094350f3221b45dc8d190c6a35c414f88270fd220bc151884b10920e04253824917420832120c25f1a32228412086351c3e21ac7a48ccd02960514370855d1e5d090612f80d108b215e4120445991425412120cbab04be2284068845920ea09043208bb9199a21b414f88271fce1fec2c0803b05a60b4405b835488b3097c68c88a11756034422c87af1ae2318456a47af914221ac4378ccd0f5e15fc0a2884b0c123cbc1bf9377007e149caf44d718c7e19045dc8ccd10da0a7c2b34c619f4a45ca22cc57908b1159e4178fe70acd116612f8d1929ce2eac45080d115aa5ea4a828d1911420904630917284832284435886f199a1ebc2bf81451096212422c86091e5e17846b8852f0a4e09042574c61a13a182c3208bb9199a0b9c43688271fce0ed415187c30ff60b44123835715464534833887a9757097c068889510964dcc5d5952d06e23bea5d5c25f112a2eac5fb825f112a223c7878bab08063014068884b2b6641d442493730af2124ca5c85e10a5a12bc215928922ee0ed456a889510960d5c5778aa305e6318453452899e1e14ccba492889757097c068889510924dcc2bc8f0f111e0b4c1f09529080a05dcbe0860b0c7e190431a8fd7172a0ed46a495ab0bba2bec5778af717562bd2ad5d4e715e22bbc55e8aa3177e29a2a94c25f112a3bec9b9c25f1e1e225444782d3194657e4202937302e218d44b88e16a86343c44a8537384be346463b870501a22254424884b1e1e223c1f087c32a0a50c41ab837f0bba4dcaa82cf7b0f5235229b9d09d29ce20cc4b3964f26e550c6a7385e12a5242745788a6915462af46f28fc884bf15e412f4bd797ae1c9a9d7d4d915f54d16280871084732c5c5938a6d15824f4c5818a8b2dc6119c11c4e539ca62f4a975c1e130c5480e0ed93aea317188462e8c911912162c90186f10de6018c459482394e6208c53b4bbf80da0d6c5df50fd8c4219a4a0998231c1935562ee950492b32b8c411c669184d097e12f8afe8bf717ec87e46c58bb6416a12fc25f01a225643628371243e586a362cad501a21b1412f8959104635543568afb15de2bc455e8b0121560be45c98a5914b6258473288f1143e1bc4379915d150e07d4a7f8727013e0274233846b247222dca0982db135618a42a688089aab208c06888a71aaa361456a900bade64574580900b22872bc455e8a6915da450c543515d83c20dec9d74d858bb60df4428482381a22274b79918b104525664ac8ad4863301b44da89551b9e440c18c4959a2ba034412f8d85243e25645518b0112160dd4ad5521f8bb650a26c2c95922ba2b542f3975f15f62bbc55e8aa3160242ac8058f611b0a296452b862b0c5232444a791fb28ee3714489893d286145764ac825f0d8a0344176889d1116212416985d71046100c56a8afb15e22bb4551804108ce0bcc3f794c915f13486370966d0c11208e068889d1092175c176888b05a63bec20288230e221c4cb93963292b3097c36280d1114e34846aa8959278243f45788ad515da2a8c5808af905e61bbc3ea8c84a1fb1e5c38887132e4e476a4acc0d11aaa2564578505b86fe21424acd4e7114e212c42483570bb62b545778a6915da2af4551975f12b1355645393289a43229c06882ed17f23c344258ca30fda175c2ed95f9070216042bf9083001d097e57f8d2104be416c6aa8adf309a2b6c5758ad715ca19a472f4d5595ea0344362825f1aaa416c45696f31a9a2bba82dc0d10d8a) (ReplayFast.packedGroup 6 0x5b34a2e46cb955a010455b8d0f0c42545487c46c1a77637ac26245fb86e657da22ccafd022b208c22c8c2115aa1a1c32e81150c6a228c43586cb0dce1bbc18c86c115e235943cf85fb16b9359637391af16a91b2ea82943521391b0645185d7228a2bda18ccb5b0f3e2d8a08ac65d0d0e1a1418286e70dde045418c8b011cba242c57b8a590e6234b4bef8e5d14ae324418296850ede1c44b93967d16ba2cbc2fdced316190c6657b87290bf62be208ac6e70cba1a1c577830507b220c434286891aca2c0472e890b14b2295c39d895519220c6436586c1135e2bfc18283bb2d0a1dbc3888713089a11140dc81df03aa0c5c018800f00be04540aa43198e76175c4288fa506ae2bdc57f83bb063229a26b2c6ef135e35943cb8af89acb35940204d558e6e416a610cad510461164343865d1de2228c31a886b10de0a9c1da830507ae052c0a7915b1aaa30845784d5591461dbc2eb82f31ad632244f68a571aaa2124397981b15ed35566aa93bf16025ea493e9580a2b7228c31a886f060a21ac15383d702960bcc8ad974515e1456e2eb92289de3208c22c86870d0a1a2432e8ef098430bcc79384672cde308458a4ef195e20bcc1828aff11e635ac47a8a451b525a14020876f15da50c46b2c8a70e6a15946b2480185ca59b222cc82310022b5422c8af09b6f1e7c5d593550ecd1166be5830508b245cc37786e70cba484c8ad965f1de21cc48d08db716c53bc65ad8ef116a9456e182917316022bdc57d87311da62bb48ad8af8a4272bbc373865d2f822bfa22cd7cb0dce0c14909950511424274c4093c10e6e1162909c30522e61cdc1828af724262bfabe5c69b0d325f2c44a86ef0dce010457c8af70f3e1fc4b67888caf972bbc32e8ad515e22bfc37397c195ea0c14310976d22d2292c4da8d2d210e1692738c82d1ce2209ab6dd7291a1d419e6dd8a7e9a1f226c3f6888c90032b5483388011a1d50c6a188b00acbf177400d873b20521aa40be81731f2d50c6b6d8e5c9a1f2c0457d87cb1a1d2006411906715de597c32e86990d3650c44008af0af7f1f14630480195fe2bd457d8041112a20048b18aed08ce397c762860b0f8a21ac3cf8af890032bdc8e38aed0bba46ac7d2884d157a2a1cc348357039207d457c87f1111a0f84816895f12c6333c4648bd51d120884400930aa863208cb2f869b0d32419c577865d15fe2254bdf9177076a2bc444a82f314d232e455e974928622a1abdfcaf1112a29a457d804119722af4ba494bb30d22be265cc7f519722f0abcac37f1ee95e163e28b1eae930dd49df85e110994efe39d93bea0cf419c56a57298f2e5b3a833c8232cbe1974b9482f3060a2bfc8b988a127822c04833900cae53208cb2f97292dae2bc432e82f32e8b559457657298d361a6432e8aff15e20104534933308025c0672b8abca86350c461c550591421ca4a82526191421cdc93056d78e6a177478656d3a30e0142b5ec5070ad55aa602095152335597e56a965f15dd59b639b8826acbf35cc57a564f88d23c9ab19c5d903221b7a7f1c5d90aca3f8a610c7cb184158b6828961b175e430c8c6561b8f0e072c60855d190a657429d3d1fd274d585643a96d2ac13576cbe555ff8f3e5d12ab1c0092ac50e3e451838e977f0bc45df55ef8af2586aa52c009294906be35681aeaafb05fcabe52d785ee4b5a6fec7fd1bf941ce2b99072abb322949a88f4b2b3157462c295d0891f16fc2474f418bba3d02ad5c02b3159558eab1812499170d9464553cd8cf64f32067c875019d0e3e2e6838e9a5f11ac697557384ea55caabec03b2bfd55460a895d8aa8f00bcaa8552983ea551a01ac305006907de37981f69bb700bc6ed54a98afe61faa24c6ef2c294e86af780f29c73183471c4a2985e628a2858d07321613d763f88f5ca7330bccbff53978d0e4a129c1c3052dd103fe01f80fea53313a494c537782da4e5a9b9c5b527054d76210935ca2b30a9c9cc514d975e37145c581f7116535ce17986211ada3aba6b8cdbb0d661aec33581889acf37148ac88b30cd6401a650d1ad087d2eae3cf8712904708cc57e41f78f9e07dc39044c98f9a2e2a20ec8f5083a169433384c88adb1f640fd96b48a831e5cc22425f808e0982120cb8515f908ce120825f0a8203442b68579046515b645186351942387c4358f49172a05140a588490c121b842eb84d90ad108ce120825f0a822eac8a6882315f603448d08d712a5a4dcc9bb837d1ace08cc6b9857f314a115c432923707aa5e542699887007a15b29bbc24104be15045d5914d10462bec06891a11ae251247b0537395b22b7c56d8ad730ee2b826b8cd711de33bc4b2f94a9235f3b4c5854d719ae22aca8d0c79f0e225af4389482381a2208cabe8823229a090457d944915aa3d8657887cb1ec229646968a6923422af2411d14d1756097c2a0824101a246bc411915b8f3e1c4422698bb15f62b543e5879f0e2211346a48713088a10ac8ad85812b164df4ad98375108a2724259893b0a6e48aa8adcaef1ec2296457889b51a5a456c6e78a689047208cb8d51afa29a090457d8af715aa1f2c3738aa31a1f2bd45788669184125663cf82ad0e25208e1bf8f8c8a832eac12f80d10a82228c4118959197e0dfc1be971a92b3208c12f8541114609045d580d112b20ddc42785dd16022bec57a8af11a1e)) (q (ReplayFast.packedGroup 6 0x27a46b8527da06646f41bf8aed08ce36a46f487270cce07b45ed948b157949661bf801b0bba3e5c52f84b3298a113401e856aa06711a48194ff788ce3fda909c76f0ee62d2487c8d95238d47ae37c825923e63e1c54494ab1505462e39491dea2ef187c12c510f8e52226c65187150e2227243dc8be51ef7045c1d94edf8d360ffc4474e8385e223c26d8c89522ee265e7bd957680232a8c57b8aef132e00445788b0115ea2bec85586691b622a1c74186690dce3b14234846b13e226d46968e652c36443cb1691d722de60ec8f988dd1716026c45d4db195e2265c57d8af500222c0485586690dce3b14234846b1b623a0a0c3c1870d6936c66968e6522de33ac0478bdb03da38bc55e496588ce3b7a063cccf18ba58b2008caf71546462c41a81ab112a39f41e3909d0ede265c5778af115f62be43e294ed15da00445438ed513da305c98589d503da0fec8d5858126e9004657d8af90f8a53b457688950e764efc7d2884b157a29a41ab82f1013201b465c8db10cba10ac787888f2c1e30141f094b9067a14b44b284af121e00440634e7d9cfa21aa8c5caa323162bfa8e3c04107fe464a8c5d18b15ed46be5f29193008243e687c811f258d464e08e8e692739462e4cb8aef15f61e0c8c58a4b2c85462e3c186e713e226d465a86ff15ea188492c515b8bba43f639d965aa1f31fc41398f5d09b61db2842c4d90fde35b6601939c99cf0bc46b64997906a06ac4cb88a1210a4e324cbcaa315fe2bc487c8b0115de2bdc3fe883503560e2457a862121fa481c673919302ce265c4f25145869e530c1aa50fd8c4234bc9038ce71c1a0afc87e8d24a21b21f443c83e10f86409a87ecce70cd2395469786e705e223c46b583ed13ca27b4c244f8d8e6a3e3287cc8350356402e5f8889b1946553480550bd85e25382834c4db2f2d402e44d8bf11ec344344474f3daa122cb26cdd81315a1359604f982e9843609c59345ad95aa2a8c61085ad1146355a2d6c2330cba366c6b286ef1ec2397452c8d2d0b5a0dc46a68aed1b523cf459745ad9aca3d841198d9b15de2bc43438aff2f52197472e8a57129e324452c8d2d12c220c48be86f30de22af457d85ad013a22cc45d93a70c5218ac46e45ad8b5a1c74a7f4d659b3608cc32e8f611cba29646968d6506e23534b8f4d65846619746b28d9a9ec308cc3438685114e1ca46c2900b114e175c2b2885127464f1279ed8a3243e57ba6a6c5d7139d308655182330d0e19746a68d190c6a228c9c5909d1602452c61088a31de30dc4bb895ee98435ea461088809a9b26bc6a698111b35399ec068af69b3708cc3438b009a9b08cc343865d114e366c9e0931e970f0be48344a438c4231746489411260506ae0d58afc933f0784901895c92b31e7c156987112b12576127824b058608322d5c89726a22ee41a0c3411c2d08a60fa835f0132290a0d5cad503561bbc37388310466197422c822912ba2a8c2d58af723d6256485e8b628b571b9c4568aef15e22bdc2d597a915ea2c0457f8d3121fa1cbc57645abade61cbcc5185ab2cfd25761148aa312ba2254a968d5721392576119869b0d3219745788831135e2bbc7788af515fe2bec55e86211cbe2bb46c18a691c8e462c4df42298dce08cc11486a51e6a2a8c68c8aef15ee1ca44ae83711fca480caa4820692bb1b9c57b872915ea353457f422984661a6434d86ef135e2be4b6d804083572b5422c8aef12ba2bc40d5822904661a9479a8aa31272023c32e85a71a5a2964c3349979a5a45ba4aecaf5132e11641198aef035608a4551895d0cba267c8f5895915f62c0472e8a5913fb39945d949d5950e5bac55e499f932e116457781ab0452399a4cbc45915de06ac1148aa312ba265c1bd82330d4a47ac0f09203041a091c9ad8322932f11641198aef035608a4551895d0cba267c4cb965f1ec22c024cfcb69251239724aec1ab045208cc32e88ad154625744cf837d2cbe177458088510e5e27f457f4229835608cc114865d0d321a6c44a89d515462e1c6ab837128ea57ba5c3c8952de65d2479e960893ab2bc442985e7170e2ab45638b4b2a5a355c17c8a31168e2754b878b091f430dec7d04b87954654b46ab8b8720b72bec77fca87157a5b9457c4b8786f6212c39d8afb15da471c57b422984661a6c34c81ab0cba08a45c38ab71de301041b884011ca747349ce4b87846619740d5822915e208cc34d86990cba2a8c57a83710c4201042008939011e169c4df86cb98ba3244729422995fe08a4578974505f22b1c56695851cbe2afa114caa315e208a41be82b92ed508a655e8e5714d106ae11981ab0d961a9479a865d15463bc449c817d008214ac29c8aff12723f941b88af104522bb42338b868453023c39a884f0bba169c9fe89bf0362324410396ff04524f22778c65d1b372c046b2d0091843308452c499f95e25b34ba2495d94d25c0457841ab83561b2e68c8aa28357226c119869b0d3219743658933133e06ac6b2895d1dfd3596119873515fe1a6434d899f1136359468780409acb2fec20282c51aca1dbc413499f8082208e2008d0e8357226c4118aff0df206ac31088690fca223420282c50596267c3b78d9a9047226c39a884b06ae208c3f2888d07c2101416288270ede359459a8ad105f253026b2d6ff14963086b6688f090472bfc37c90251496) (q (ReplayFast.packedGroup 6 0x1dbc43294f2a8230fdca635405ae6a38429f8cabd20432a8c543902115f14aee84e92bb15954f56438850f2aed4aee5648ac7159a5efc55f5289b00e2aca92acac915961dc4566521996022af48f5ca872d0e2be2008c5790021400e15181ea9d473a8c72e4f6d858e0932792c2a707bd35860568d609ddf1714753c73b10910f1e1e38e7c9cdb39b443d495392a6216a68cc97d075527e65ad94d31c1926f61f095328f271e4c9ce4877822e49323c9c7a1315100460088af08d070784b3b45ff936a23c42c482fd05f64aea008caef0bfe20d40d5900b137a27e400885ff1a3221dc57f909d15ea1e4c1be8af70c421a0c0908857149629144f889b518924c0c828858b086601247538a9d14fe01ac0de4ea79c562be24dec0110bfe384c4de8aee9c27226c49949bd802217fc68c887706f627e457a8793a13a1e4c7098aff0c42215c52589f1136a162c02f89bd064d384e3c9868315fd1e4e5a38b5b16b25a6c94445ff95de17fc43b89f9106a06ac0088e131e4a1e4c57a8afb15fe61946c4caf91d6a292c5e2ce6513a91e4e2ff887713f220d40d580111c263c943db837107f6522c49c8bc5001200340da81b11b125f741d993b3290a1a6426585fd01a64a0c427852d0f252f1600888350356384c1fd8939011e0dc4a4581ed0bfe21dc4fc8f25195e2774103805f05a20b2494191310cba0ed45e2971516cd2f162d38bc513863bbca6d45ff9c26004441a81ab06f62bbc9ce959b0bfe21a61fd94668bff21dc4fc8835035600447098f25195e42741c483b515ee62242ff8b4b14622d245638b4f29c23664ab38f6d05fa0bec219982904fd17fe41a81ab002221dc4fc8e131e4a32bc1da8af731122bec1bd88690e7617fc57f8861149629344f88e65143e32d498594cf100921a64348ea69e4b0f3444a886d10de3d7c5dc925505364fbc3184e1390ee27e4801939d106a06ac00883cd1e4a384c5804f25801219045dc81d70c61384e4fc939d002220d40d583cd15ea21dc57b8009213a51c43b78f5f0c6206e40d993bd07c2384c7925003995e2fbc6108aff0c42215c5228c4916023ece3348e5c9e4b19a48a5887e90ef20d40d5801110ee382e9ce8d5784ea31f4b1187e7008204741d89405276131f63f482732c4521de41a81ab23d627e441a81ab00224e7400482751aae22b47d99003036e31f443b820b059e0b447b34c7d98421dbcb3b837b076a0c9c792805f1a8e2fbc7058c7d16b13ece41a81ab002227e49ce8d57115a2fbc13a81b903a6075c43b93f12a3a1dbc90c850118061f0c7d98609023a4b247c083b515fe21645258a4513e231247068c1116b5355e13a8009079a4ef4acd83b1022e2e5431897a127e127e641a81ab1aae402c4fc4c5f8f563da24fcc835035600446ab91eb18be16049ce81db27921cbc9c487170ede27e47d1863115ea4f547534fa3805a3e8a9eac621076a5be44304ea796ce2c4c7538b60a7931c4c38a850b2df63e8e01587bc93f32c844fc8b249eb33a9c5764db183b65f626abc835035600446ab8db10e523d649ba8fa3001a076c604802d2ece0f2c08b951d075a09bc206803d09be5b227d1d3751f464c7a9bac02b03c6302298fd3b10062045cc254fa38f565cdc3884f598e520dc4901939c9b63355c41a81ab0022317c4568f5916022bd4334915314b234b47d186691b624b1e7238a689f4722b41be8fa32cfe5cac96389f916414b1e57a914b2513383431086cb14ad3d6666c96f30e5e1604b3f8f592e5617842bf914b258e4a244fc52c786e22d2400795b901a6573a944ce0d0cd2188452b93d52d21355e0088d570e521e5c93ed8730e25355e00888350356355c9ce527386fa49628aec73122b949669d893b3064a078c04080309f471cbc7d14db195a22b045638ad3159a18843348ed31cba2afc39794129aaf076c13a90030f461e84a8e4c5f9aae0f346d8914f18be49644318641313e60ca92cc3cd28e2325c3d987b5022e547465391b704de10340bf803d1e5d317e8a783cd06e2317c9018323313e325c08b91b6a29f1e7cc4f8d718e2e0364389401180222bc22a0d36f06330bd412c401195ea20d40d580111ae20c645778aff1546150480591eb21032bec2ffc7c515f115063e186f9160219a43f087d52156453c57c87970a82462c93987650ece290c020842b137e055c83493030b4a010c4d8871b24720bd46b543198f8654146d8831916d2452c3cf85fe863336c4a8287c30df21f143e58dfd063217fe2ff87650ece5c9c1368275177535c65778011106a06ac6b88a4b14b22bd48408aff0c42383458091eb15f2402cbc551eba3d642145f24d6d89b235b28f5d0f922ef4bf48c98040a1032bd46d88e0d160117fe3cf8db10e5e2eac388844d0bfe55dc840510fa3c209e26b8caef002220d40d589b512c234b47328af515461be48198d71160219a48b78da90b4a2bb422e910f150e47cc8bb8a6929562af41788359013e07d404e833b07da48e28bbcdbb1b9e024c8bb510f95da1cbc0478af50df2443c53492590bba541452f842b30a9443e04790331b76373c04c80930c3e2af412c8e2f0de637226b8d03315ea2a8c6d88aff30aa18842158dbb230e29a493e8a87221e47cc57d88b3123a26146b884671b521c9c33394cc9ae3461c81991d70df247ac65085491446) (ReplayFast.packedGroup 6 0x48f4b9894e499ef2b0c5608abf15922994b9b97308f5b047401e88a70e6e1b149e08581232602e43fd818110921b3c36a963117a2140441245558022063c45387292dba1554342868926864d1402097d51ac64b2416282cb19ee209c3d6951c9ac75ecc08b96710f72376c01885631ac633dabd9c3ad07664ec41608cf6a68b0044be0818ea687063c00896dd0aaa1a2434288a70e521b1400f804105ca4d0cb0f989904914d0e0c780110aaa229c39486c5003e1a24342804105ca33dcbd98117114e010417288490d8620b416683b28aab5b740c787290022229c9a29343007e157420685812fde5f04bee86330c6e5dfc2aa97caafdf157439488a70d8a5f7431b977f0f720b9c7f357dd8dc25ab40ca970f82960eb29a1c011031e4d14b6e970f2f825f7402093432cdb18cc31b977f0b0215529a1c8a70b024d0cc02966cafd31604137939aa6874ec41e5856326855f76be097d58e52229cbe5c38110955f0639497bf914e176c424570f80225c3c39488a70d8a007c02082e519ee5ecc31b81171e5d5ece17287290f7200c440081df28120922b87c8a723165c9c2bf8d7b08a6158c36d85db1a414d163948011114e00f401d88492e1e4d143fd86370d9a1ee4412570fa31615fc8c997271af65b22b6ec18f0022229cbb896dd0d0a1a2402083f726e652a2b6ec011031e229ca6197710e524e44b9a96dd007e1574af485331a4218dcbbf87b9105e0a7460456dd8022063c9c89735114e5dc4bd985810b5b02dca54418f802220d40c78115822a16b2912cd2d244958e6136924d0ed555ce2ed92670e822122a3fc8a3078d48966d48b0c977f2efc53f418f831e1974912968c932f228c4cb886ea44b00440c78689244a15fc2c086030c02003c60192c91cd14896008818f0d0a16042bf8603244925be7e0896e97770bc4a3f487794f2151c53a46078afe1604bcd88770c1115560f196fa831f063c0088e7d0d5a179c5dd8c212c7215543038e672db9181e2f386ad184258e42bf8581001e09d4b8792c9081a1db4ab9860714215c3e2c0857f1cd2409c30387c32f361dbcb8756f9948a59ae62490ab10f515562f380110d5a39f45dd8c212c72063cb7c8655195e5b742bf8581001e59ac2c094450c0e17f42aa5445876609bc0da9145288a0d322aac57f08ee16048a58609022e5544bdb853d0aaa00c413483ab076a0a8cb6f80eb149629340f68e65143e200cae5566b87c259aab7cc5e700221ab473e8bbb184258e42bf8581001e09d4b7c97b509b25e6c3b6876f0f865c3e7338b37162a53b45ad56f98b02003c0088e691f02045c303979b1e4a3f941b882012bde1d0490f4bbb80225be43058bbb1cfa2c0457f970f2ed759cc578570f95f62be4b878eb4adf32eecb7c83e1160259ae8a5966b10f55cde2338cc8adf315fc23b8581177619540c780111cfa003cb9b81170c0e5be41d5826904de00c402085552f6d5be61da8aff15f62be4b7c8fb8ae6f18248f083b32e4e09bc0d980410e2e132c3de5551afca5cec1bb9330977700445dd86372efe4934bc84bbb8b0215fc5dd81170c0e4934bcd4bbb80221e4c2bf84530b02063c30484d90ad248945dd83e12c3e103413996cf273a28440db924d03aa052c36e92b18bb6450a5ddce6922ea47841d9876117754896bda973684f71c541528710831f004473e9735023a1ab42f3818f18420b64b1c827b145e4274b6e914b2df25b7c42b83b50c1616047918bd1099e00b400783ad076206cc1f0863110f629644f888f105e248926cdc11d2ed63c8a13dc18f007a00ec3fc80111cfa464c13d857f023a1604b6496e120d255cc1d84ae795da2bec7828af685b3366c569418f802239f4b9a9551031e2b9c16c83e12562450a16cc11d0b0202e40c086cf1e462f44b9384cf0a02003c16c83b295cf004473e97352aa22b9c7e79192ae6f39a40074ae78afe1cc45738c06831f004473e97352aa25cdc958818f1f9f0f848a1418f9cfa5cd408e8581017206040c7857f07664784007977f006206cc79185011f9d4ac639893452efe077c9585345823a3c8c5e8972726895cde01e803b0ff21e4cb9b818f249a17dc0185551807a00442ed81912e6e5d2401097bf2f5a05ec1be80f12aa2160404657bf8022176cbcbc191023a06048f0977f2fea5dae36e84fb17a15d261bf8ff0ae6f00f401d87f90f2615a436e86372efe49342fb5735823a00ec1fc9145076647842c083ad01525dfc2bf982d001e41a40da8bd11fca00b41ef4e7d914618d470f8e7d07a255dc2838be90dc21b6c79185db0329546ea8d8ab8ae5700b401587c0ae2b0b443b6570f9d523842b6dc50d0f795a463e58e6cad0f0b94101824cacff39ac806513fa27e2d62b3bc7372a1159b63188117142328441d8565f905e209416382e88d632bd455e8aed14d22a1c57b8aa305e21ac2b2dcb2516b22c4c21c9668ac772bdcb1d8af8ac5b2be4b11d32b15ed451e8a38af6ac1322849e055858052262c21f558188ba5012281c4b30962140c2b5554da7a62c74b71944eaa670df465f552d8e7654261bf8cbeaa0b1cc41bd899ea9ff1cc48d054f3968e2d2c58492111691536660e8cdf1271533e1ba8f70a99b2bd45778afb29b22bfaa61c3751ee91ebe84e8af715de1ebc57d52bba5762b02a60ce6519dd51764638af8a863)))) (q (q (ReplayFast.packedGroup 6 0xb34169909d07560ed49d885630c66361432e86d4846f00440c788a70aaa08dc1718457272209941f082c505961efc63e88190ac620749d8951d2f5e06e4580909d15ee2bb45779649182520660c780112722115c1718555046e229c1328c7d2bd61dbc92288190cba2c0457b8aed15de10e4b0c948290330b2c40093ef142218c4152977f0db61b842ed96ac90034ec41d291590a0218223dfcfb5104e4ec4a8e93ef00562fd2132c0110b5a0ed49d8856304ca19743df909d0dab1b544008b27162a2d6cbac8b6290032bdc5768aef08722bc48f18e07244a296236acb3516de2c4c8c78ec68b5b0eb41d58117023e25f431842e388ae08dc0c78011272215541c488a705c61f0c3f482cd05a60b4436a965b15da2bbc57b8af116e253b2171c5ad0cba0b8c1f08b0110fa2964696971e8ff73e4443e47bf84e61d9c7bd8fd88dab5dc41aa86cfa6620eca2d6c457046e063c0088555114e1b3c17183f705962c042d6881d157a1d9c40c45ad87ee2c04af586d50b590b8e11b85550b021fec1718b010b5b4fc457b42e3831e00442c08457007600fc45397710b59099601d88a71b0a5dfc13282e3105645641d546cf88ae08dc0c780110aaa229c3678b010f7e0b141678827157a20642c088009033408457b4801807600fc2bf879d001e07aca2347bf80221efc2b186cf2722229cbf48d63022e00c4171882705aa3c947cc82088ff7409c9cd47bf8076229c41682c505c65dfc6c246cf80764e44453977107ee160405b835505920b0c1d583b3104e17de08b8f2488af08dc2aa818f0022229cb7787bf0bee1b3c400881708ae10342c08d850c6618dc9d88d192df5115e40b803d08ae1fec0b88d57141a15fc93293b1001e42a4bbf48018022063c4538555046e17dc36796ef0f7e20042b1855d103a01049d8811d1c160ec431b897d306520064538819081a16044008d85105618cc31b977f17eb0a94b7d4819914e20640b892650dc618cc31b977f0bb6211c2c096fb03ae589240cc11d10020eb48f083b310560f2cbbf8bf51e451b3e77880108bef00440c796ef0f7e1b3c2fb8817101a2064206803d02e21fec93297912efd2066008818f2722155411b96ef0f7e17dc4068819102e1f0c36783e1114e5dc4b9a923d008214cc3f38d21213a182c31b977f0b02065405b86e3108e0d4499c81b1036a0aa41da944d164e256c5ad45f78d9e0f84008818f0aaa08dcb7787bf114e33dc20681710bee4ac437145f7871208dc2aa818f00224e44b7787bf19ee596c58086cf081a0f842b1881d1c165dfc2fb8aed15de2bdc21c969714b250ea705c11d0b023c8c5e890690ecd33de0089391114e5dc4b9a80410aba33dc41582e9053e00ac14a8e0a99ef15749c89735114e5dc436a924519ee3c94705c195076217f493246cf8022063cb7787bf114e1b3c40b84571b0a5d34bbf46cf8022063c9c88555046e1b3c4008e0a8d9f08dc08e86cf05d20a7c14a83ae9c170044705855d0081382e00896ef114e20ac36a92451e4a33dc1d54d85afba176c36d4cf79fa62fd4006804108ee5b0a36ad5ab1fb11b3e11b818f00225bbc67b85810f7e229c08e91931b0a0e0405c8181109a1b543679631105614045e84d85802204742ed8191215e4784bbf4cf780224e442c088a72ee25cd44008041016e15741aa97dd1056081c8ac8f988f7f08dc2aa818f00224e444538cf72de63614206803d023a1efc70587fa8f7f57a42b193b1076253e414d977f13361efa6c2c011031e229c67b8d85046e15549c885811002539422b80410aba3f9c3f397dd248a5dfc0448ddaa9cb3ed441393b122ea1efc92282a50c6133de11b818f0022229c67b97cb031e00449c88555046e33dc91e88a72e6a212c1ab80410aba57a43e187e715ee55143bc901ca47b2c945ac8b13156e2a6c6338a7ca03b2bbc5788aed29da2bda67bc18f2f7e0042400c2e9052a0a7c1d54457807a464c3fd4237831e004445387370d8a007c11b86850d120104172845706f6214412686c305a220b222bc18f0022229c9e087370d8a08dc342868900820b9400f855508ae4b24416853d15de2af4578923d15da407457b445785ca1cdc9c888a710921b0c67b882c846f00440c788a70e6e1b1400f823705ca115c1bd824d03fe4e7222bc18f046e0b9401d8011114e1cdc362801f2782155440083e12592587c416824d0a7a0d5c22b88489003063c11b80112722358c08b88011e4a5fa41d55345813229a2400c2e50022229c39b86c5003e20029a1cd6b12a24dfa6b1d7e9076520064008cf7807600fc166940907660eacc468248846f00440c788a7126600440c788a70e6e1b149e09391046e1034020855d2fba18dcbbf82e71fce0a6c3d6cf25075508de0c787370022229c01e811d0f5a05c411b87fb266a33dc3708825105a0a84bbf4cf78ac61b345e842378022063c3d6817107c2229c39b86c52782155411b879d1fb25dfcad586df0a7a212c1ab84579ac62af211bc011031e1eb42bf8011031e229c39b86c527821554424884b06ae115c173823704625dfc2c08f232dc241a40db4457802215fc22b97a707c204744538827105e1f0c29e86cd2dc2616c1d883b519ee2efe5938b3715a62efc55c4cf7914e33dc6b1caef15e2358c91ec2f114c62a94557809908ce10e48dd4d63914e) (ReplayFast.packedGroup 6 0x15568af8b0c89ab2abc1788ac885db2c9c58a8ab9153a29fc6338b5a84671ba44ad40eb95de2bc457a8b0115462af453486690fe903662269576819b0334008868704660bb41ff889d1116301473e80eb0bae2124426872f0e6a2f942ac87ef0db61b8c3db863701b2065407684ac81d7004406686870466402c00880cd0d0e08cc73e80eb113a0bb42bc868711161f0c5f287ef195e4072075c011019a1a1c11982ed113a13547be80ea89ab0334008868704660bb41ff83fd113a222c0ec80410a6614b4b368d2083b30df460640eb8022033434382331cfa0bb41ff889d111603ac2ed8be50fde14cc2968d212efe15fc9ce85fd1af60764134871710320ec2075c68705da0fec1fe889d11162124398820b17ca14b436d977f273a076407543c788ce4a8a171c11500810996998834e822b0dd4a0840cd8af2004441a80cd0229063e43b8a7c819b00440c785d7019a229c66340d582e21b8a066c01101aa033495e88a30c6a0f3443740cd831e03540668265078e0044a3f84d505c615549d887c1005642a45fa45558c66134c79192c9081a0b2c3b644d58f260b8c3d1977f2a3a09cc3b08f2308190b8eb6797a131421034bbf858120d23c8a132c26501aa0b8c2d683cd25790b8e06a818f05c60f1a22bca5707e7239ca008af8878f1cbc2c080110daa4e740ed93c885c71e4c8ba40cd84ca0354008818f0bae50e41b89735139e0b8c1f083f72f6a1a142ac83c70caa32bc26a8aff16020dc48f28a5719225b7c42b83b50c160c8c19285810dba562c8aa80cd18390f1e008868506e215fc26c85812bde4e74bcd827510020c8c1d88325036217f460e80cd0db90b8e008818f0bae0dc442789cf28720d341a785ad27620f24319855f287e4ff419380a5019a499434280412fca265c22084cf0f6e5e7a132c0d50022063c2eb8cbc841b133c28740d58712063c00880d5041a115c17183c707e6228c31a886f04ca0f3c0f5968f27390b8e1718457841a03541f08011031e175c39786d50bee2bfc58084570c0e47943058a5715f61b14648840d007e0b2cc278859076a4fbc3df800d2d1e11e450881d9022e00c42af844d0955115e1f084572d9e1dbc92681170aaa284222bc79307c2103401e8689023a1fe422b876f0f465dfc4cd8555876a15522fbc0110daa063c10680d507c2175c57f85f71602181c30586c51aae1032362c68902e2366a303d78f23c917de6ab8793002203541f0820d0daa063c1e38aff081a00f4344811d0ff2115c3b787a32efe266c1da8bbf0aab5be442c4457af425dfc70543c78bae006c1bf97ad081a00fc2aa420d8022063c1068457257a00440c7820d08ae175ca67801d01aa0fdc1fc83e10e5e0f1c2fb8b01003a479452b8c910c0e215c30580410d0a156425986dd0a5e5ab4304460794b226d4a9080410ab212d421586070ee65aac5904607963e373c53b45f796de2d8402085592b0212ca1e3c57f0b020f1c3d1977f00821a1426c8606878f1c4cbcd89c9189908360c7801129565dc445192bc81ab083406a82e38022063c22b92bc81ab0b8c01d803f01aa08341c4818f00220f1c1f985558bae1cec00d86c506fe4f1436c93ca878f0354008818f114639f41e38fa50cba4862171c0d5041a0e240c7801105c6115c2aa873b07e51556008818f05c6115c06a820d0bae17dc32a855500821a142ac858109aa003c36983ad07565ab4134977f0db91b4e657909d05b2578c36e860b30222dbc85e8ab889ab156423784d52f6d15562eb803d0d1204742c080b90302212436986d90c122f4479885548bef00440c782e308ae464c02084d90b0215fc0078f811cd217dc9da42e381aa08341c4818f0022099417183f395fe399c1f942e38022175c87e40d5841a00440c780d500760b8c7298581016d394e01d803f2951265e01d803f04e615fc1d9811f2aa1115e2eb88a30c6a21bc1e895770abe45fa171c3771ca503562eb94cf01aa0994b9a80410d0a15642c080b7228a0d5408b96ad040e3e641ef974d0db90996b778e7c81ab175ca679771243e0ddc451834d069e5cd410380411f320294a2286850ab20ed408b85fd1e4a1b748bc80d901aa32bc57b8b01095a452c22e8aff10b25304525420d8022063c39786d5132e0b8c4cb820d00221b540c7872f04ca3bc4105858108ad3bc62c086d52e6a175c05b914529525ab42fe86031b0b156436e426584ca00424cbc9971aaf160401d803f0afe003c0ff81d5288d346672e8cf794b231f66968a0d95e24b1c55e4997831e004436a872f04ca4e7441681d51f46206438a8f99089a03ac018482d977a4e7240ccfa31e491556c5784aa84cb464c02086850aa9083600886d5031e1cbc106826505c70b8c08f8d6285c71efc13783ab07660b8c08b8f250e251efeba190d48f7b09cc7b3426584ca458a36ac635132d0996a55820b0e5e175c451826500821a142c084570aab136430386372c725dfa22bc5550daa1ef4222844d0e1e115c00747bdaca21c5236ad6510e2515562aa87150e223e8cbf94555888a113400782e30e26115e07587bc85c72724ae242658d12464cbcb420da9561cbc00885d700360dfc106803b0b0202ecb5b420dabbe08340ea8f9926b6093a0c7c011106a063c08a423785e232120c7c18f00224e44453855508ae00ec17182370fd2)) (q (ReplayFast.packedGroup 6 0x14540fb8258837706ec5e04515813a11ac234809f171e20dc51d8bd5146a3174373905129f21f3c98541bf855606fc41b82278c4228d45198a3d1986317469589e91dfa162c2d285a70d661ad428a8b96837f2ba40df8ad0841b20dc5198d2b0b4a11a451d8bd51856169ca7c88f8837f0be441b8a351466322469586f30b4a35942d341bba1f6083487c86970ae606ac155865d106e28d45198cd31a56089c19684010eb22f3c57a8af1154616942d3846b05e6023ca088d0918a206ec5c58f1f2472368473c81bf218506ee41b8a331a56169c0478a3518ba475c2d2846b1b5228f44f48a3b1192334c155815b012e474453485fb150e427c5d78d6711a606ec8b34d0986ae57dc81a4c5180864e6a5f3c79f30e22eaa5e7c20d21f22b52113c5730cba083487c8697035620dc5198d2b05562b545e78af1157a169c17c809d013e089c91c4bcf8ae6197434b820d21f206acaa288368eb3100434b97e70b0215fc102800e8c07023c6488f2f27b21bbc3ee860303da0d52301cbcf15a1153e94d8ae4841b15cc066869715e21a5c2b9820d035619743ac854f15de20dc51a8a33147a330caa28d2b13d2169c57c846b18ba0aac3778c8915ea180c31086b51dfa162c5cbc15b017e3afa301c04d011e0aac5748a2505fe100491c834f012e0dbc53e454f8ae61d6434b820d0356180c3f68aef0a9e410441d835716ea382c896454f946a28cc648854f16922b8c55892d516c1153e37791930a9e1884bb647598d2e15cc10681ab0c061fb444b85ab225a2dd441d8af90c0608342d586d794661a6637785f9ab462b522a7caad21e22b7a106cafd0d2e2bc43018be7041a03942f3854f0bf220dc1fe8da68bf31a6c34c8c5f26ea3de498f454f8c061a6c2a7904110760d5c5ba8e0b0c09153e2b9865d0c061ff4577820d08f60aac51a8a33147a317469589e90b4a169c57a85f90c424c0c35986b5234614542a7815b172d17e63018be715fd083634b8af10ae6197434b820d035620dc5198d2b2ce9083657e90fb0dae0ff41c485730c0616ac182869701ca1a6c34c865d0eb2349c41d83572406314468483ab0766003c9d885f921a21eac223820c98a30ff416482c129165b2c62895129a4f28d45198a3d198631746488d2b13d25304bef862126063bf442d8ba790ae468caad4759906e28d45198c911a563784a6097df2656514236bc6970ae619743ac81ab15de2e9c57f8d2715e21b5ca6d862108ce1bbc75c8f26974f180c07287ed0d32225c73882c526651d6657e85810c061a5c3f68759208220ec8108b748eb3180c3ac857317ce197434b8aef01ca28d45198d2b29821a5c32e8a432fbd1d6657e85730c062f9c84e865d0d2e0ff43f685e71b5a16048109041146a28cc6488d2b1bc251443ac9757174d408610195689b5b40845ba86d71b5a5a225f3c3fd17ce55aaaa2ca331a56169457855138042177c9e5819702825c3a301c6970ae6544c0d583fd0c05544e34b951315e15476b448eb51669544e57c951315f523e641b8a3d13d228cc6958e47013e02745c588f9130e01c46af91a3087d544e32e8f7b0dde544a7bdc837146634ac2d3808f14762f542008f7b06a9544e32e8abd106e28cc69585a50b4e28ec5ea8bcf98562f3c3ee54f988d2027c04e914d24721e1c0e08e22a9e7023c3ee846b08d207b45ed835515793cbe047984108d611a40f68bdb06aa2b1a5cccddd086637ac5188c2b0d823cbc5cc854ca9cb2d245a38aad1daa2a4236ccb0f13e61b627add7331641358e4378f5b10d52f9e5dc85f917cd180e3018d62a98f2c5c5908ff3160553065848da9165552d6a798b1aa953162c58d548384e21db2a3fc279226151163dc8edca82310048cd53efad162bda7c5c37300365a1a172c2e51f154f2600d93c4a73f2a6c3c18a96a5b31e0c57f52c7a2b2553a958c7332b3948aeb07817711254896bf492d8a433143c9d84f79a7623de28f0d1ff246e553a8d1c4f509de1aca8c9cae921e22ada8c7cb610dd22d628bcc73f273d369e6d38a34a2eb2ac45598fb9156d446e3e287dd100a0a1ca89510f83c6446a85bcb2b1dae2d1a854c6f12c9d41a60f68ceca0cf0dbc1a742e785ce0774127502196ea468a6d3d09d1b4d402e5978b0d1dae2d4a7f6c02101dd3f9e64b803110e20a8c3894fb5876a5b7a7d1c2e7049e0a944144f79808209bc7bc4f7d86f255227bdc1ed0fb93db65ba970a9eb73d7c85b4f599eb628d2798d23310dd288651088029e5f1dc4a48492195fe248456a4f2396be2d5c3bc8b6a9de3072455a4ea795ea39f67008aec9ccf48ac2814e53a6620d52705c6990d36221ca6380409b371754ba44d5793e232d2690c04128123db2663d69d080a337ca5a4c618ba232f2626c7ef17c930b62ea926697eb2bec5fa8af8984729a45788aed150e280c55e4c0d8ba23a9a5facaf51eb22bc25dfc72f1859280e23381f506be02645018dec9337301c86a81e5005e114a4cbc8a31091256eaea89dc90ef2b6456b8ae11fea2b8a41ac11d07fe00ec36a4801ae32065a3dfc6e918c11e4e282856a8ec325f41d846d98b4a2cc236ad10f07651b262ed97488d871b0c36488488da72cdc55c8ad31f9229fa362cab316422d5453c8a9718ce2c3a303d067164d15569f585548bfb3fb479785f7805a308a2d6c2690761) (q (ReplayFast.packedGroup 6 0x6ec06d862795f64c1c2d1cbe32bf1036e57881bb01b603142b981bf0bce168c2888af521f620dc51a8a3b1466333c4738a1f17aa2be456a86ef0f8a4dac8198d6b06020bfc45d8007116626844c586c11ba6328412a9537306a187c6e245a38ffa1fdc08fd5f91125036e5788573037e03141fd87fd03764a0cb07811f0fee14443e18837147628cc50f8bd51a5640cc06d8aef15f25c149b58e9129e6169c31386f90b461a5ca248a868c4f20dc51d894915ee1dc477240db8ae620dc51d8bd50ffa06fc0dd92830fee14b429b87c307f6179c58d8b490c4e610437781ed0f2a522c1aa85a3070e036c06f84b3271212b208fc3cd277a329c08b811f0d5e5de40da85ab852e09e22d1c733105903160628afc8a9f07841bc8322818b2be457880c50b46199c377883b146a153c2d58a31a9ce2e122d1c0c50b464bcc56645a3818a168c333cb750b562bea2d1caf5107628ec5ea856d107628cc695851514762f543778c3505fa0bec91c85a30b5103160628af8833f11ac33340c58ae603145788aef106e28d40cf8abd124f20dc51d8a1f0f8a1bbc5198d2b17aa30ac81987dd26d628d428a81fb17b62e2c2d389270d2e1dc4a2c80c72235067e3778da6818b2bc45e083cd0ae6067c37c8b79107e28d451d8a33147a287c5ea8d2b121e2bbc5e783cd0ffa2b1c518972530821bbc8198c2b25d207845c792e10646017c1bc80c514e5067e3fe85730bce2bbc41b8e7914762f5455e8af70f8a1f740fd819e97832dd441d8a3b1466287c5ea8d2b17821be487d8f79179f2af49b587c50dde40cc3ee8c2b03f62f6c5e7482d912614ccbb18609105a045c64b4f79958e2ab4797c6ef1df30bc45c24bc18ae62dd441d8a3b17aa179c5778bc1157a3be457b4f2187fe224a77cc7c51dd707ec9854e798c4e2c6a6b8c1b91ae1382e05490669bc30bfca4c4dad8eee0b7440246678cce16926d3cadf30622b1a6b3c66b15f1349e02f92e09a1310e46af4b9196362e445a341bf8ae603340df4cc795fe2af417c812097c32f546764b9987b6532c2fd950f095519ae5768603a4222bda0dfc579037e2bc20e6c3b5237d06fe57e8573039a06ec30180d1037e2bbc33587ed23a62bfc57a8ad5106e28d462e8a25260628de3cb9414944b2be4a538abc8cd706ec0e6866b0fe23c8247cca431ab519ae2b981bb039a180c2d08aef05563c843e18aff11f220dc51a8a3b18ba324450f8a251692537c5719201044e46b48fe866a944b239c64886ef27b21dcc5138fb91df22b7a0dfc1bb0c06073487d81bf0fda474c57f8837146a28dc3108af715aa1d6655e82f924e108361068836837f43ec0dd86030ae607341558837146a28cc6488d2b0eb21fc48e98a25146e18845cc8b5515c22b249d381bf0a2a199c4724b99906e28d43738eeb0a9d28de56f8b47158e1b9cc184a25906e28cc5ac86e714491d6641b8a351922239c84e8caf19121d64b6f88573006536cc26965d0f8a0e44600475985562d843ac8b4e8c0706ec1fe86030fda224a46ccaf9106e28d46488af52c462bfa301c5e70ae6073487c83fd21f6236437c82ab106e28d462e8c91146e180ca6d8b6116ba215c42d82270f121e2c940866b8cd6199c5d84603906e28d46488c5d0712180c5b39803144e216c2c5885725020c345cbc77f2ab5180e41b8a331a5628ec5ea86ef18561f149b58e912066180a51bc8e719222d3c5a59213169228c451b9401076a09441d54603906e28cc6958a3514762f5450f86970c06169a51bcb4f1696484c42c48d98556189c3ac8b6116ba3bac5a94759906e28d4648875916ce4cac5aa4759906e28d451d8bd519221f143ee93d9033e2d62313cb991695188e60481df0061168e19b87248a2b19ac94a441d963e2c8441b87730f8a28d451d8c9111ce287c5ea8eb52e5e400440288032066189431382890a262362106ca3514663244812918f144907362b985a1055606ec87d8b9717c206ac0e686f9146e2b5457a8afb15f220dc37787c526d628d451d8a331912287c5ea8d2b05f240cc6158abd0d2e3dea0e6c1bb172e2bec2b985a121f62f840d581bb106e28cc6958a3518ba2e7c51d8bd5133228f406882ab0076179c0e687470fe2474c56a8af515ee2af4373896520a20be46158aed198e0c1444983e12f022a1c106866b1186269c20e833d06ae1d641b1441d8cd61b9c2d1809d0e4a10745c7420d841a188c28a4cc7957a0be45518b75018e2e2c1f192c2839b2be42d08573035620dc51d8bd50556073457a4c51906e17e45194be183762e5c87d82ab0bce43e41fe8af515fa2bec57c8bc1106e1bbc3e2936b0df228ec5198a1f17aa34ac6158e91206653cc5e7c6970b4d2f065cc8af9129320dc51d8bd5039b1f143ee8af7033f20dc51d8a1f146a317466794590ee237ac0cf880504220a1c16f88b91292475c49381cc973320dc5198d2b14762f5451a88e7199e42745a38b4924222e625cbc7ed17c123e6572883716ba1bbc01d803f146a28cc94d88f9207128de01d803f0fe21e7cc2148f9a3a61004a0488d38b021aba3acc01b198d1076219841c8d5f0d347f583548d2f19ac4618b8b131632846a586af0516430a2fdd4cb2c0d145641b8a37146a28ec5198a3d1a9631745ea8d2b13d24dbc8d1858b0b4e169472391b50d6a027c23581331d7e) (ReplayFast.packedGroup 6 0x8345788ad515de20dc51a8a33192234ac32d89d70d822bb42ac8fe108ba392c34085a48207031444f8afb074a0d0c2bc80c50d0e116444c841d01a215cc57f8af115aa2bbc0209603106e1f0c51a8a3b146632445ea865b2066040c4188de0820715cc5778837146634ac51a8c91018a580c3a386870d5a21d42f38c890dce2bdcc53927d2ebe2a8ca168c9123fa040c32d44598fe2474a20ed0f908390d0e062889f074a2bec2b980c5113246bc2bc806595fe019455e410393ae24f4489894f19121bc437988b304c2470c8ce81032f9101965788ad515de0be441b8a35146628fc6488c89173e34ac8fe865b0d5e1bc437988b3013a392c032934106850e961d28afc86871c741f18342874b207c0628687092611641d2888b1946208430596b8904314b4299803d018a1a1cb4c980f0dc1116657c881f08b2124c0df8ad5157a0be49b241bf837e010240fcaf9074a124c40f882119462bea410c49308b23b7c020481f818a1a1c3ca83890ae61dcc5778abd0f8a20dc51a8c9111ce289c75a8fb90d5e5004178813d05064a4a3cac3fb111d124e2bc8af9074a124c062889f15f62b543b986ef0f8a20dc86c8a3514163244afd473d950e0dac534449389262be2360cda90d0237a2357c7892539124e57883a509261444062889f0ae6179c5778afb0ee61bbc3e28837188a28d42348c9111ce3ad47dc9001280218ac31484c505063cfa340c1690d011a6e3e28c408927031444f84590d0e1fdc7908040874b083457f869b08b2031434383a5092649ac02043a5818a18d49cb83a52ad61fda1d2c0c50d0e223c31a93970a665a641d28e1e8d370314343888f0c6a05dcb648be917a117960ed87128b030314343939705a6223a22cc0c50d0e11642f2858115f918c6ba98fd08b03160431845e5807e5fac8e9458188b2031434383fd111d11662bc8573018a226444f85e50b021a6c357845915691abe57f96c115f51a6e062868723a60b44200803b11a5160606286870bca474c16882cd0802226444f803b0b0244c4a45835507661abc1da8357011e03ec08b83df04fa2bf457f8af10ae62bbc41d92a9146a28fc648917525ae11a457c8c91144e216ca1682f524c5179657e85e50c632af457c8837146a189e51382f915a9179655e80c5113e22642f286870c621a6c1068af916ea20ec51a8a270c4e0bc4a90469ba73a076cc1f4631906e28d46488aff1f6a2332313ca47076a48922f2c3fd018a1a1c449420d818a226457f41bf8d3632620ddc7ed225903162b980cd018906aebb38630823f2bc457c8bc90dd23792062c5790189031e3f588b0818b15cc10681ab041a03142b981bf0376031c31387ef09b2222c2bf86c111621604ada8d95023e1dbc410881f1fc211dc2f2883b146a3244b218afe8bcb0d5c81a94b326f9047e26c87ef007a1db42f293550b025d9c08f46c18c4e0314106969d25f9196e8fe865b274d189e3138573018e08340dd8aef01a22bfc47c8af48c4f06ec0df80c50c4e031cafc866791264b4c4474627841a09022fec7cf1dd5090655e819f95ee044656a82f9208d031e0628111018e1e7c6ca40c7818a0834088857315de2bc441b8a3b146a31746678a3f037606fc0cf87ef11265a7457a862715ee2a8c06391d709b21fbc28889311b2a2ee43b796991dca014407d8b8b01364b5a0cfc4d90fde00f4498876d0b022ee49aa811fa7725a62088caf1018a06ec1068573037e067c068811f04821e7c8d08711089a3524442857312b203445d58aef0f3e4684388844d0b021114ac5842b1a96182c8e48fe7008204440a596e103020d340ea96008483067c0df95f9018a06ec0cf883714762f54106811f01a215fc23c824115ee1f0c63b85731dae4c2c0f695f306aa003c05485e30bfa532c1ed84ab15d917f65d097f4823f06ec0df811e833f03140dd820d0ae603440cf879f12b22eac38894e716ea06e4215883b146a31746698aef0b12182c8e483b52251067e06281bb18ee17f410690fb0f862af441b8a3518ba28cc6958a3b17aa287c51f8af50a2a2b5417c8afb15ee067c7c39033261607ec5ed86e720a22e2cb0980648bfb083406281bf037617f42bf90fb01a211e46db8abd0ae603140dd8c77106e28ec4cc820d01a206fc202866707c22bd457d8af715aa259417c8aed2f022e6454346678e7a5b222fec1bb112510761fd9176841b08340624241837e0102106c1bf041a1fbc8e3420d837606fc7908d6d008103961ae8ef881b7042c1cf40c595fa20dc87d80c501b606ec0688a350ae632448128a4315e903160628afe81b7036c2b980c5037e06ec94183fb0f86223c45888150fd6010441a811d0cce00341d983b50bfa0f2c23c81b3036a382c604948b0bc64274577835706da20ec00e8a35147652dc62e8c9117aa5dccae895d70b1210e495c40db8ae6031406d8afb01ca107457c8aef041a2bfc3778af5157a2b543108cc705f21dbc12091111ffe344c215869783c21c62333c11d07fe0eb220ecabd018a036c57d80e521f623641c48af515fe2be43778621083a2dd41b18f7d1a25107641d8241146a0bc462e8c9110b6215c9408b9681b715cc0628837146a324406d951d165d036e2b980c50ffa179c20e8af901b62bd220ecb1b083a2c9206dc837146a32449ec892715a1031657e80c5037e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x27ac81785910db225f408a8279172a629426887650f8618f41d683e110fd18f631e8e0b024539be1e693bd07620fe409146d9879a0df419280790102491c066832324b21a0c0ed81e3192e51c427f93390152048c1d692c507c249ec3b2459186fa0f3492380cd11460c8c192807913d6225481788a10102017c52c8a5d136a34b44f4807f1b061a0c0ed8c9728e2182ca6097772672164404786d90b4e56524f5c37d1ada521a03fc8a1112a228c1e68af5160201fc1be9247064a0334577805f15e6183433190ab1cdd01fe4508afb112a2c044518af5079a29a495392d315e6198c95c860b28e201fc4f58371157a47ac016802b1ebe021cba081e70ae244347c98af0a3d7225458088a315ea198c5ca91ea93d70f34191832513d625f404392d5ab064ef203fc3cd06f6566cc0b83250e3a01fc04387a5236e048c01d817704f24ef2969c3cd11462bd444a8b0111422bec2b992a6a5730f344518af5112a2c044508afb14d24a9c33192b91cea2bb496a8e4114b234b42e892d3299e376455e52d5912a2c044508e5ca5a7198c52c8a571a5a25ac6ec93130bde2af404780fb183a24e41d881b525e94b0e8148502a54f2bdc0668aef15e6183433192a915da4b0c359853d25a626c46248945254d4b4e2c4858b0856017c19293a31086211425a52c38c1a4ae64f189e112d6312495352a98c1a44168828e74a53b0f34436886f185e325c3da81472ece076cc25529b9596484456452818f063e5211ad5330b923a4ca4380ad046a125c2dc46318d1a18c293ecb0b0ee22c327cfcf9f163949c6314877f10ad25ce18a831102720a444b95263a346162292ec013142d494e0fa920b9a0a1f7c2908726a3bb22649a3881f10d90cee3cf91dc867328cc5cf81f506c228ec5ea872110620cfc19d81670de21c9c8f98d2b11920ce404c809d247222cc9058fc085430a841754de59bca3262924c5f309da215a89ed13d1d7e1ad2912c60d18c9484e2b287390965302e3388da908ce37a433a8c0aa3a719747624de5976e379278ccf190e4d42e69898673217147463e5949a9cb707d41ac80991d96396ca2f51c78c8a50d28dfc2f1230946be9fc8645054e4d1a8c9c55f1481463e3d48e16a2ef00ac1368fdaa197213442787371159302e04e8bdb0e4e1c943e790ca92f7302c4bf82448c87190c4bd5175964e18845b751679ebe2e5a8a4d39510f13a4e1be8e93219e05c4400512983c21c3c88dc01d0969167628483292ece167432950f98db61b8c876c14d032943661ba8ff098ef13043eb8754942745640a987170a121084b5280308deb324462e92dd10ae1624148813909ee3714460802911fa262c50990d921da01c41868c770dea3222876c0030092509286ccc5d0b1213dc4b58439085a1e4463b80710092011c644874d2b7d31de62e858909ee461c63b88b28a3b000c02395bf0bde147426350d18cd2197c56980651589264e4c98ff69da719cc76950c3a7b6347a32bc02b0cad427e6ec8a74a10b06c4029506796562cd43088b2880a72774029895a8683182c032889b0682331a820cb1b172216223b0c8a1271a0f344368ccd2ece051c3b05039965a2b0c58291492e95047e534811f15ed40c61d883ab02ee4b22816c3e107564096bd48ad4a04328b45944fffa5b616347fecb1308722d627f5c5632cbd3f8657f8fb58c2e2bba7bed7a920593dee45392529ef352b40654f3f8e6e316a798c68d0db53c863228f309dd7215c42d84ed025e556a76fc2f1157939e6c0b803095cb2b7c56b8e7515c9387e39b88a121d903e62ea80f901ea167c0a6925c8f0b1e14a1e4de590de1e9c7a54de1815a5ada4c9c9931a564c9a6dbc5cd132d11960f1803088c311842328b8c830f184c0c34db5882211b26d3cc11100a516c1438211306d32c65a58cb116a1365658e8b3b0c1a2d1a6b6c57b2b160c8a663cfb716862d3c3068b24892f125c0104ca38d165722650c8a3193321b443583cf1e951bd637586f50f2131de70282f50f222f4637b8c8897934564ad2423f86ee02142ea947d109e08bc11f834d179203e25e7d249010a219c91b844b0b3d2f26bd68800978318342c44ba19ffa16325ccd1092e29290e0be86a28d5300c464b8f6888831104020846f14851a8e35180650d512e5e2868652800b01940024a2b9456162a521c553095d28fe59f8b4b260a2cc24a4c65f129104863c182f90dce0482515cfb70c1a2d0a4ebcf3d166d259600580ba92b30da417b9492929328d45198a3d18ba34ac4f48589264a1acc2159314926321ac28386e4924f14b429c86e291f3076c46cc5750aee003a469c08706e2342c19383250e1a054c2cf48359b360084416c08706fa1754aac80f89043228c436886b103f192491b471d864a4ecc04395268d8316140664687910622140c046818fde11d22c0d24d0e2e078c0ed953109fe00c2249c8a521ad10760ae815b06790e960328b0082072c9cc0a8b5a80cb15cc0668064818b2af457b8a6905f2047a032cafd074a03143438103297a0e940818065018a1a1c6da8afa868720dc0dc8a35199e08366088af6837f1e74515882680cb0e940818573041a15e40df91af00c906fea5d81be841b03143438581111e01040628635272e40c4b644103818a227c57d83a50206421406285790a2215cc35688750bce) (ReplayFast.packedGroup 6 0x295c4b585ed14ba27a452c8e651cea2c2c3738cf11c0a23c428d841705ee268a65cc0cd0ca22e4444a88a100f2182c65c8b0115462bbc5798af12a5e2964aa7c9b5269154be855936299c33384582440d87620eac0bb840c99c33384ab552a995e22bd481e8afa997303343288b91112a40bc305915b19722bc457a903d9cbe2bb265cc0cd0ca22e444508afa97232bbc066860b0ca201e4a978b911962582465c900795e22a8c55e8bc314d132e6066865124c22e42658caef24d2582457a8aa315e62af453482f1217626c44dd8d6b18f62eec1da886d0f321ea484e4b9199722e441ba8abc97232e440668651200e49a45778eef2a5e01e43058f7515ee32c45878aa52b0629aa658caf325522bea5c8c0cd0ca2401c5778eef197254bc03c860b155a2b1c1ba8b91109a26c4624954f07f632c2803ccb915de54bc3059007158e2cac9df94c3161239545a350079972401c9df8abca00f32e4577952f0c162bb48038e551cbe40f4a618acca00f2b0cab589e5298626d471f8b2c99732bbca9780cd0ca201e43058cb91f4a49a4803837f15da3dd481e84390b1226c462e8d2b13c636a4ab5ce75166140f65968e5f16a9401e5568b4b16562c2417884671caa53245a39007169132e6577952f019a194403c860b19723bbcab58aad16120bc478b8b91168e26c43988d6b258a40f2ab5c32d2ad62a8c1968dbb1376232c63d92a7076a21b43b79583161e54dc63c8c2f16a9560e6dd8c5d2b03278cbdc556b94e6298c53c8a6b1cea27944f489b5256e38fc53a90078e6242c265ccaef2a5e03343288079197229a2766c95f137e401c7665569999e3174b694cb999722bc2aaccf5f10d932e665c8aa2aaa32c0c58c8b1b162e3b267648e3aaa9f16cc1a7552f95de1974066865100f2182c864888b0f2a223c16983e107fe01045f187ef2a9e54bc5568ac716962d2459582f10dde20cc476896717aa3f247f98a731f4a2c22a97d0432a5e5544aac8a710cbe29baaaccfa52f2a42242c48439160e197c58255519362232c60b92b71f4a5c12a97c0bd2a5d553e934952faa5e232c5519547256f299495b8a76aa8f2af457c95458dde549aa9bcacd16ba4ade17892b6aa5f4d2455150c9960203348644b918b1616240368b912f2a29caa93c2f11e9d54765528da91551544e3318ea0835b06b42d3532f805a17dc99783ac945734b44da94c114565ddaa87c37124060784a8693391a1616cc05b540fa81e4f7aa86c371267200ec0bd82071fc9034e90183272672034cbfe93fd08921c52a7cc20b2fb14b8e96d8589285601ac03192e2a9e709d41d854df8fc20fa443d54d18c22350c7ca54bd8de23222a5bc89f2a1952ceaef803b1a4152b62bb8575001e113c95854a7a66202dc0b78154993b1c4c38881e31939526e7a586db271621ac28387ba8d7f35d435f84aca9270a940f3545b854a1f02a1ec663163550965ad8b470cc62cea9edc61716514ee6bd68cdea26f44dc3dd53a79646185c5a04c43a24e310c5c5539b80ca2ca283dc875205e2bdc79d907b20194e5e5378a8d160a2c5c6338b2ca72b213cad99028a7132b6c17c8ac2a6cb0dbc86752138bb2006c90950eda1da1b6a9a7c6111b7d4d0e9848c2926254d06580932b80ca2bca98fc8b70822163298ac74d0bd94bf603292fd0ece1d94a97802f08494bf603287a10f461094a97876c857f21e415f887ca5e71ccc67c52d78a96184409f52d580821a44a5e52d39932325c32583d110dd3c26339985c8da31cbc4e8844f177e4e8c25a86d11e12167a962c79f1a9321ac38885091a914ae62e08996a54f2eec55e527b950e47ae1828af703924d0a7ebd3cf15513e4ebc28b209cff5a744468539111d16667a985992b1139be09385918332055222bca591cca2fca14bc03f081901e603c829680ff10e45354079811201fc0048591114222544518079079a1a0c22b801d1cfe3e4c50883ad1cde47243cf80090d06081c005805700b60c9460e8843108a1034388803d1cce35ea7c9c05d00fd39fe2be807e9cdf0f341d8984b005600bc14d865328e127ae1b8832488af15dc03f40898ae6033203fc59100fe16441e68089064a21147374089811251c43cf83cd13d61dbc2c888a1112a01e4b3883b1075a09441f08b012296115c43d4e6f80f20f34341801d011251c43cf89eb019a1644450889511460c9497083711086076c387800f0af6109c81784b12caa452c8a98abd2cf629646968e6529a236a4b8e49eb811251c42c883cd052e325c3d980870e3a4b84422870f0b3d0a5e03f859083574da42cf40898b22228c03c83cd10c627ac9a780891ea60a5c191859d10861c6403f4089835606cc14b800f0112054431e832510861b6621187108113022401883252696142442187108b230f3443786d90b2227ae31d80cc8db30f34436886f0a1a4a74004863d1fae00c48db80552a8d18f60158151269516461e6886d10de143494e934f05363d4c01881ab02a206cc9a54079879a0df49238323064a033404080790c7a0a5c018859110da14344374591879a0df41928081248e033403c863d064606cc14b88950b221b6401d8279172a003c018803d1142134473f46d98246284420683ac8c7b0f3496a4591912a2c041e6837d064a02041919247019a01e47378297006206cc00788a3112a)) (q (ReplayFast.packedGroup 6 0x283432e888f07c2047a3adc88d02fe222a303c63d1142212c6a485670f321ec46be82330e0a21dc30396d70eb6204602086a30fda2fe23adc7b11ea61e6484e8357199a051c5dc8d7d22b2182c3b7838119d2100c983888d0cba1f0c408875b116a31a456c475b955e1d6c5704c69916a2a845428adf15ba299c7448c69217522d600e8af10eb62ac455590651d8a27b422e88b51ff51d6e179927a8c0f228411988770e0a18f4424884b0ace1ec47a98d490f3235f48ac860b199a1dbc2f083771ce21fb4020860715922b0463c8abe8c0f1c146a48f530c16439c5dc88a105e2181c3ad8b1d0fce2a2a3add09d0c16363c44783ff0eb644447a390889b1f19740bf84a50eb521de7f48be28eb742746448877137e59d481c46079ea60f8444687c3203912960a383ac8467159c3cc8d49213a18f445088490f623d4c5dc8d7d0c161dbc17686072f961724817823321ce2bbc25282f127e25272252c4a5158d181e4508849109617741c042ed8ace1e646a4909d0c7a228442487b11ea633340a38bb91afa4564305876f20ea0bb42e28aa30c0e2bdc543902f1d1227b460b8d2b128a35acc1d82f505ee2bc42d285a7247250740b085ef14e1181e55c8a9d16b61d6c303488196922c247fa8b1a85db0bb47f683ad07620f841288af711022ab45488b092b4629ca440cd8f0cc622026c7cb0718f22c62440cd8f11022c7a890ca69150e319c5764fedb10245cc56b8c7915b13c6e0bf888c815f02bc007423396b62c9c1198b628c7b228442485670f623d4c5dc8d490f324564666860b0c7a1714bb381b9213a2bbc57b8f471e3518f62c1863c91031f544409121280132ce1f396fc905f3fb42f046cd99662cea2b3c8a110d621b40a988492e4a00c414f882f0d9a159c2e88011212d5c964508153005e192432685052cbe2e4449983d69a931ea439488a11a915c7e56c8b1715823dbc72b54fdaa8600b40a694fc98bf1cac62f43af992225ac42d85ef076a03ec1d757158592081ab87c009040d5bee15f8f1e97cf1bcc64481a90e4901fe03f8a6c90e71914439459d8f3e46645f3859c9c130de470456f988b22dfcbf34b9790de2e5c436555987aa5562b77c08f2b715b7e9c590e122b22082b6ed4bf2976372a821caa9208619a40328ab8ac0f581cb044e5f8cbe397ab69c5c12cc55b26427884b0b8222b2b62c5c906fa1cc4056948726ca42d499c81b52f5a574466f56c38c1a2bcaa9fd2c30a0616e401e953ead13160403c96891e1d5b06006974ead735a141ea8c97182a1c5ab55c6631d011b6603e950e814b029436c800ead4b228c41096512d330f5464b5697912a3a1ab45c7311c515a2644782d32d0e0dc473f87f6ad0f52845bf509790d6425c436568590da21bc64b870b2ecd59eeb3d83d307aa325cb36567b91325942b2dc0812cb559b67a59346acb70dbc192459d8b3a21c2b2ac07d0651160694e879f271630bc60a81530b015946436886f0f6a3d2ab27c07d001d59263da8efaac071a44b015631912a5896447888d2c1e588e29c86a2ac3f5dc41b896f3104250e4a42870b0e81586639496f288cb119419154898cd2023ca445613ac2601f408996c50759584e1be95c2a14f1e5c853499f8e62267c7f887150942007ab04c79f185e21ac0a980310546284c81d56078f4a21ac5f4850906751aa639786a8ac071a4c0205601a6ba14cc3b355fb84ea1c44ae8935d2769340e7c080cb828a39a2064c84f109a1cd445640758192032c0228074846b0ddc86794871a0608d2afbc8a32ee157be451886aabaf350c42b48618bae22b2407c7cd30da200a3f4ca79159a2cc404c9342852f00f414b47e786b20bc47448d33178d1d763f287991fb21e5c3ae87e90fce0104407886102ee1d7c1d88406abab0eec62c4e5985f23962430c861183f0fe456a486195fe2c043e1876f07c2218443d8d3b2d0921860b8817f02ee1f0c3b783e11a7a182c0aa96c912e2021c7db480f82e205fc407880d0f861dbc1f083b522b25b244b8886107f20f64b79977510b22dbc6728b6a90c30ed443083cb080d21861f08af515fe307ca26886116b62ae45698a4b1d071b9c74155d18ece14cc3b555a5ab4a00fc13983ab05a657262bd85792b8b1d9c3b6850109b95696ae28323064a25f4ad283b0ab8b0dc4ae2827516fd57161d583b1081a05dc82580410d3a1fbca5f88450b7214bc3b655a58ae259c2ad1cc6716354ea6445888d1e9a4ea2516c5a50b52197c51652d187ee4b42aced577114219349c6559b8baa0df404280f4a98b00f4ba84f978c1a2d124d0c5dd00361cecb5b8f970016531401e84790a05046e37384330876399467587cb19e223c443c81a914ae25ac47385ef0bda013c28d88bb128226842638771023630046c6827e9b4f586c3c38da6a5ef0bdc1808aad00f22b7a40fd38b103e4382932cb55161629d45a98ac908ce3fcc04c92f6a26f20842ed9285111e5d543f7852d1ebe1b1c93291590c9244daacacb0f1626151c5854b91819a194403c8b91154532e67b9801e861f27c44da88f118260c3c2c74b9195ea03343058651172222845778cb9112a2c0487793492ad75e0c4d84cb995de32e4066865117222254450860b06fe54b42e48ff12ad643bc580556b819a2c0457985a11cba29644da956b2b132c3c71f8b54aad7) (q (ReplayFast.packedGroup 6 0x42748e9463da4d657e431e480d9a92031439b89710b462bc423388a1160245cc3229435213a3c2457c470588ce49046d4456783da231a1a0c5670ae20d0457843c7951e19cc54e434181122bcc2b380c50e6e352439a8021068215c475e83c70cba2284339865f16022bd45fc8645101a21aa2b3c11f15dd0d061a088a12b52159a2d1c8a12b51159e1a08079023e031439a87371a922c745818a8b158229b456c96e30dce0d7c17c8a031cb22c5c3828bb88683047c06287350e6e0d042b3887716062a2c5608a6d154e4014b7186e706ca004c1788bec8acf539c1a0811f018a1cd439b86e70b462c0c5458a6d154e4014b7183650acd168e06287350ae20d0437394e70e6e308a2b3c01317d90d0608f80c50e6a1cdc6a48aaf15262c2c58e8ac914ea15c472d8b2c842b3c5c552415f869e0d34b878a48823f16146a488a1023e1c144b8821502be39fc61d95d90682319c4088af70eb610e43e18c1282bf047c06288a10376168c08f88a1037608540af89710e0a161406287350e6e352432e96030bc233642b38812842b057c4b8811f0e0a161406287350e6e352445093910ec217846338813109a0e043ca83fb0cba22343e18ec682bf047c38280c50e6e3524450821527221d840af83c70cba4be45f183ff102108564b8811f0e0a161406287371a9222844ad8c3b2ee2319c10a4cb190da3d2484b4215842a2bc2633c0891a92228484e94350f321f9482a8764842b06ec2338c670f86222c32e8f27042a2abc1798ae098cf3b1c32e85a38b464be261dc7051a920f1ca73865d17f234e43e1909d190a2bc24adc971023e1c142c28d49114207641a0895b1cfe20443ad87c30fca427457b84391827162488893891362305c76b4971818a1cd4576495b91424d44acc837d03b21c1404480c50e6e06ecae082e9212e141441587eb10225d54705415f8f2a0ddc1fd834f02fa571a08fc0c50e6a2bb40448af30b0a047c06287371a922284609815f12e20dc466c9485294a256c0d885b3183925c65808c131142047c4b8843900f2031439b8a87157a2b5474f8a6882bf304c08f897100f230ec2c280c50e6a22840af8cd89827047c4b8807911423a1c6098c3b957a2c045788ad505f21b9c33995649827228408f8e87017a25c4044832d2ee240bc5808c130c1a32c45784c1396561b9c2338e551e12182c9c58b4892e3352457b415fabb2178208fcd4915ee031439b8a870b0a22840af8971226a047a4b8c15f0112031439b8d491142304c4b88b0098272cec5948a8f155610e463381c914e230ecbb889ed205e36aa4b8c0c501121cd439b8d491142304c9c8938d205e182c57b84390b1226c44db8d2b179625c472a8e51155132c621c8589136225142f78d2b18924b04989919d02c25bea609c0c50e6e352457886730acf2bdc10acda913862f544cc89bf199e119c21c86e724b633b42428c13042a159a23fc67315e1057e06287371a92214c57b8a87157a2a8c21c81f506b211fc7be815e98d350f458c4be1918e2cba5dcd3d3164d25c65448da915190f1e6a48af7018a1cdc39a83c70e0a2bb4429897115462a1c55e81f506b23df456a815f10ee62da4b8caa3018a1cdc39a8aed08ff258c5ea88c912be333c3738a87157a07d46f681c906b2088c23f8c3a878f031439a8aed1a922bdc5788abd018a1cdc4b888771772119c3738ded078e2a025dccbd50dce539c4764971818a1cd439b8d4912e22c5c58e8b0315162b04bbb81f508ce2f844e14971818a1cd45768d4915ee22844b8938d0c16031439a83890e6e214c21c8589136234ac93c8da92a3a057c5464971818a1cd46a48aed15ee539c92d8af0916b1b9c6114877914256746c34813a72e2aa23d8caa3150e2b5417991ea8d8749ac31e81bb2bf1159e54282f31501047e5348aa318ce2bba062c8a110960d5c0628567023e21bc1da9599271a1e646a48af715f21ba45518a8715aa072487889511e390bb657a80ebad862bba062c5671142047c9c693c1018a1e64424884b06ae49846a480eb0b82409411940eb9142047c43793c1018a49844249599076a0bb42e285d101d50bb62b388a1023e4e349e087992b321dbc6a482ed213a2bdca738aef1e662bb2176c5671142047c9c693c1018a40943cc884b06ae4984acc94e71a9215cc70f902f213a1ec440988f1106629644b386d319664502062c8a110960d5c930811f2b324e349e094e70ace3334437814b076a1e646a480650e0a1b0c17695a7213a1ec440980c507c229a49838af10cba395a409caa115b62b8456f8add15ae197c1e347b1958e2b0c55f846721a23c9a361c6c312e22fe2361d6030d863d1231ed3332c064c1a176c70529ce352484e883311e631ec47a8aef04660f845349307254e19745548e47153d08ce0628ad4823f159c3d887991a9222846be8f53023e204c1198705111a222c3ad82c50d460ba45c893c11cfd08ce2b387b11ea62ee46a487991afa2284176823317224f0431e88768c0f45ec55742ed914218f42b387b11ea62ee46a487991afa32c445088490b9218f442582ed0701047e2b387b11ea62ee46a487991afa2284425863d0c0e2e441ba811f196221de551907b1601047e2b387990f623d4c6a48d7d0c0e2e4431e88a110960dd4a73926106ae182c382909d191223cc4df88cb11b6) (ReplayFast.packedGroup 6 0x3141f9951507f65b7434e8cb1111614dc2d785a30c7b16e41a3884c8b5f459c6b143f38ae215e45fc80c516fe1ac465983e10b5e2f9434e94bf11161f0c31e8831213a1bbc0588b4907e62b2a31ecbf90ae215e40628b7f0afa1ac465985af17ca52fc34e888b0f8626e41ff80b50a6e16e42d192bb0c7a2acc5568aa5155e1efc558463d85e235ac4f689b1296a16dc31e8b3f160e1efc59d49b9818a15c45908f5b15822a9c7b782f11ad62fb450c80b11f3e200a2d7c5710af22fe4358969d0b5e2bbc4d794e7137116be0628b7f0af215c43588cb311424acca5c85af111526e64dc8af49877212495a884c98271a74a854bf98af215c46638b7f0d6232cc5fc83fb1546304c5258c4697f315c42bc8cc718762fe452594bf15fe2f94bb64cb3912a22744428887198e32cc5258aff2eda4a0c5fc82751e161d9a659c89d112a30ea632ce9525b930ee61d8aa298c729f46dd8b249877331c609c9b510ef4d2457746b18ae215e443b86b10d3a223caee8895113a2fe66638aa315de551c53445b78b6e2d22358c8770ae215e42be857b16fe11d45fc888f1126225444d889d198e1ac42dc80b52096583c7348aff2eda292c4da88db17d2288e5778a691546318c57946b1913a226c44a801f108a210451187f70d6252ccac581b5049e0a84175876b005e1372358ccc715de29a45518a87157a1ac41b282f1180e06e46324a239082211444e88951136007c01d87f11a422bfc663970316fa288c5774bf990ee2dfc2d7869f0082343c5fc888d1092213480b823d07012fe634685710af21a7c32e88951106331c4638bf92e06304c5908b1b16062c7c58c8f930ee64b5a609ca2315e92fe65b38a7d156e2d3cac18b2496fb2b1c5488b492c7a2d2a511caed2a8e29e49eb8a76918f2dfc13895c890ef15f42bd88770d3e1a749b9973a90ef15c44478893112a226c44e887726322bfc46389fd8fde58aa43bc88f113615c444e8895112621dc3f794cc918f5c4457748778af611d4a0480b3289616e2406cd6322ce32c23b0ca7116322c1c5558ac52f7a2a3a31ec60d2176562453a921114d516de43b8b1e87e72fb41f986ef152a29dc59e8ab106ca42ec7678bc687e732246b589fb136239dcc4a8a6121762a3a1a4c63d0f6a325c3d98c1315ea031405888a116fe15c45fc863d0ede1ed464b87b318260fcc3058579069216dc22e89fd144645cc3b088432aea5da43068adc8ec303148a5876f109a0d3c43283e10ec250147c74349818a18f43d987b5192e304c2b785790af62284270870b0ede19545bf857117f202c41a4884310ca0fcc57a89fd144645cc8a5876116fe3e3c56a880d30c214ec32e93731a82231a3b0ca1d143226d462491e507c252043b04a239f2e2c9a4fecaed16fa452c511854b100627f450e43498c7a1ed464b87b318261dbc45080c50692182c1f94a23967e198cb4943f395ea2bb457d85711bfa152c4018a2313d2432473a4349909a18f43da8c970f66304c385876f16fe15c45fc8579114202c4062957525665c84a7d8c3b0cba16e41a481b704a20fcc5a8890b15bd0fce6fe8aed0a96200c1f98a1a987753ecb908dfd18762bb42a58803143a26d43b08af905e6319e6138b0098772d245a88eb9184d304e06288a31e9621bc0a595ed0dbd18f62b8857b0c7a228caf7886d0c9259047a54bf9a942076c42196b897db2c845458b1f250e2b02501c6632b0518f62b88579018a2bb4577863d15e5241630696aa914302c4062879f0ae203344509607112a2dfc2bd857d120a5c9c8cc89c92ba21d9c26e87f9005a13fc01d82d3024639a49ac49058af62dfc3cf833b276a527c6bd8f49239122862b888a10b02210cb4348a1816215c43cf871117564684b93807923b502c62bd88a101621cc45d5857d2b15228645080b10e62280c43a8bed1dde3dcc1158905080e0b3cb2381b51a7e1032482c0b11ee608ac77788a10e622dfc0da89051bbe1c4a5f6c7310ae2420c5bf4a039142292450180b10ae20334398950912e22df444a884b0456301a5becad3164e2d1453f8b6315721834aa248a1816208045bf40b18e622284a8480c506ea3dcc00f824d2bbe0b148e680b1001d22864508b7d120b2924a738571018a1cc40ea8bab180e2be44b8914b120a5ce24dcca6915462bcc4dc90ba97d34b7c5514a498e625424a82837b197122862b887312a124ae45c89575140622845774a038e624ae457a48a18ae2033403c8aa311422bcc85d8a68914315c40668af3018a2284331956a92e33bbc450c895160121de53b8b3d21762ac2409d401163d20360878523075a05ec2dc476195ba2b6453390bb1541168e2de85a3112a223c78785c115ea172453485c515de03143b094b917ca53fcb03476180ca2bcc55190bb13621834a5f8af92a8e1bbc3ca85f88c7b2bd43068afb2d562c022d1c0c50b922254b44438f819a2bca08fc38f018b031408f83418ae22bba062c341023e022406287350e6e352445085a327221d849c6887716362a9c58e8b0316322a2c58b865f264e072437384671d8a26fc3e18ccf1afe425c0178be90a0a20ac17482c110461da4b3245a395aa047c577808915e635244b885a315e222841a0880d037618f4409881117c619746d488f515ee1b9c551895b85e623ca409c4670eb6100c3e187e5260e)))) (q (q (ReplayFast.packedGroup 6 0x1f2c8fe8f4709e252427a3c7cb02521dbc5d78837147628cc50f8c491006485479fc8791d3621ea5dccad916422c9c5dc8ac105f25a4279cc1d5304118061ec81548933126492681170c022d449ce4eb38c163a72654c76f24ed2d467348bfb180515fe3cf8afe893332a4926811700ca1e7c3b78573019a4e7473494f307c20ed40a986090af21364bda849916a22bfa24cd24d022e4e74a7981530c121364032879f0f2e15cc06687a11152052c1da857f19521dbcad586df0ad2126495892e496a33ce45b696f716a220ec8ba8eb29e731fecb338cc516e6291a654d24d022e1e846544ca38b7e328a799c66322a53a7e2d086ad0cbe3a7c99e4f0b862a16349b7919e844f28cc1138c49057d3c2641e8ded86c228ec519833917aa2e7c69595291bda027c418924b23123c067e388e89ddf04d409e86b49d9f0bc478b4ec7815a0ddc01094a51d265ada761c46707053af636f86e50d2215a2751c6ef1e113a7e0328b3e9d2b0084acd837d0baa3a940b785770ae202ea728c0852ec10b863089512844307d449a895f13f6295c11092af3076482c1704e1fa9160fec44e888f111a1a4c34894089bc317bc2f6812d08262e926e3cdc7036d377e87983cf176e43126d5c3d5064936461a780f701ea5eb404181969b1f0bc479c4d878a62300a6bfc5d51099340668083109a9318346c84d41930a262c49e88e5005209fc33291ca9a7f021492f40c98ba20322690d16d16a1343e2de8f3e97d32fa455e4cc5958e43445614cb9960a2cb45958b2f20922cc2659d20d15f131ae0168f5f23fd2dee1bd8b7a988f053c151832107ad2fb68ad95728f6b55d47a987b5271d01661fd8795111a14e4b0787f72a960b3489883b307a2016409142d9943a287c4b08fb105b1280e45192d293cf2a8c1788a0293770b3c10542d9936e279c2c586bb00be4afa131c26305b226ecb3b8afa9433031457d49bb93760b6457a8afb1ef61ca4543857115de2bb45518af705e210e437381c91ad633124e9c7291e1926ee55e881984c62dfc1bb88191ac2008216cc2630ffa26ec16c802110322af216cc5c90ae215ec5bf92670ec20dfc6b08ac71146227416c49bb84c617244dd89d324ce228c57a49d393760cb42b887fd04c6172457a88a32ae6274c96994e714072a1c9438af893a72124b03874093772bd43fe82630b9215c42bd8b7f1376274c426835714061a34447888b17da52e4493853714312fb634694bf0d02550c50cc0d70b71280e5bf87fd0af215f455182f116021f2c4858a8715aa07d49438e6d15f20f847348f8126ee0514b06901b0dbd274e551889d16fe15ec2b882630b9226ec3fe82f116021f2c4858a8715aa07d41ac92871cda2be41f08e691f0205142fb97f31e4a40ecc0849bba4ce1d8444e8b010ffa60424dcc68d111520662e485710afa0ddc6f047618e62420a131caa30ae20fcc3b082630af22c045778a6915e62bec3068a0284c7098c57a476184c60fcc2b8937b16fe15e457a8aef018a2c0457f90ef018a2a8c6638af310ee03143288cc7136231744da894513c6292c2f685ef0d6a5db4b21885b096e03ec0c1876f076a4ed40aa83b12c5a06cc76145a39b76162403f8a74869312dcb1f42638b8215c42bc857d0af6168c9b9868f0d16098c7bd92b9109e0d244dc86b0869315c42bd8b7f210626ea131c5a30d161a3c02085c116fe0d24398873703fe26ec451884d047a06dc780827104c63d2c6b143498b461a2c34793730b8215c42bc857d0af618f41a480c5114e30ecb9d97b514450d262d1868b0d1e17041f9874106920fcc02093730cba15c42bc857d0af62dfc3a086b110321d844dcc3812f6a5cea40cc5790afa2dfc4638bfb1cd255547c047618d6209bc3b081b710325a3c7cc47618d6206e4ac583511602478c3b08a5712d626e41da83b101f63f842f749b995fe2c047f08ea28b4717041f985710af215f42bd8b7f0b5e26e42d18381109a229c45187410d62274c2dc91a908ea14a401e803f0a6e0a5c1058c03143206dc913840c9433272440c83ad26ee048c25286dc903317dc40c49d3816a412c0bd9621075a39a499789c91033206481d45a3937216bc2e0857d0af61cc439b89bb1146168c2dc97b1016926ee1f992bc93730fcc2d785c10ae215ec5bf8f7b2572213c1c09083257918c6318896f924e14b487649118c621efe0b895428b5f17041f9801f0ae22dfc2d788a711461efc1ba820121b225ec0db8c212a3606e40c7806d247e2c4c7fe8c6b227d063e0c78a7e8f7f29a41f9863d065a2bfc2b88aef0af215c4551806d15f62bb45798b01150e42ac7f080130b1626c44db89bb136a31244648911149621ec35792dd13a625ba358ca230c7b29a45518365150d16be2e0857b109a0dd42d1863d0b7202cc2d78631018a15c42e0884d06ea21242bd85a30b7202cc31e85af0c621ca41ab857916fe1ac401581eb30c2288a358c195215e1b8c2b186588c63550ca7e81948b5f170442683570ae215e431886df2d5a578c43785ae8c631704426835710920fcc2b885790c620654371855d0a0a1d041a486588c63192c0a381530b5f0eb451145a388ea14a401e90f887e715c42bc857b16fe1ac465983f30b821a34318888b0b46545429b863c8b471a34aa094dd2d3a5f421f9cb7f0af215c43588cb317f2) (ReplayFast.packedGroup 6 0x9444918dd510b2292c5228d2d12d25b1c6d2932715b9248e5568adf1d72248a20cc3fb110e14ec25b8af530a221645258d2d083253447e7cda9160d3e7e4468843069d3e5e01d8403111a224c421815e9ed71f0c3f887ef2a2a010478c8af530a23dac2a58aec9e33043c7344ae5801e1e5c49f807d093249343d0879f0ede212438a863d15e206e40d881b319ea28a43f887ef110a01041aa962130a22bd45728dd595662aac5408a6313262a92572c8591496255478e8ad494531db426e803d0a62066494183d9024e2b94305815500be37543088aad14522b7a6eacaab14522b7267acb6716862a6c5a78b13132629f2572cae513c632447e74ae595fe2a8c67a8add15be197c5724a51a9561cbc2e8844f003a48ea2b5c93f00fa126492687a10f2e294439789d10ba2113c1c090d50e2a15c42ba80830366167c8ac814729e615ac255842508f214dc3b64a518ae22bc43cf924d093201f449f8dd5010600843b78f1914a2023cb0e8f9f07b23e5c0aa8a4b0c163f3e57f8fb1b0a221727cfd61d0aee15d400780bb02f639a27cbcd2d15ea4c145794f198f3e493424c807d127e37542ea80830ede05340a581410b3e11242bb800f29e62bfcc288859149634b45768af5264e2bca6eacdd515e1396e02d80b89bab2bb45518a69150e396c55e4a5181061754078496d88ce07d478c4923ad8e0eec4b6892312aa2944189885f00be182c2cf4da5954a5b1c56b4da3b08e169c6d4809914d524fe44e8a39127e28b6a5d840325a924fe18f8a39113a126492687a10f2e39fc49f81930bb6458c01094fd1d7a1a34b01869311120544165876d01e2259426e493f80fa28e41f0889d256617042eb9142918b34b449f46878fe21fbc34380408db32bc4663847f95e62bd432f92a884e329a4543835f157901f603e8499249a1e843cf876f22ba11fc36c801d04e24ec418f8a2d118a1cbc7a38b7f11b237543288cc71116584c0078423084e48ec25788450a7a0c9402f8da51b4610647cb4da3966a2ca458b8da31f2936965a78da529513e5e57a86b318fa27927a3c1db1b62409cb47820a9bab1e849d885230e5e1264926879f16fe236435186510a6a14acb099743095d2316138807d0f424ec4516831f09321e7c3b78dd51f02224c5bf88d90cba331c57f8aed15e223146d44dd59baa1e843cb807d04e20c7c2b793b1145a11fc8ae8499249a1e7c4dd83ff07fa221c6d8804111b21944b09800f084e10a429d4dd580fa09c43d093b1145a1b6423f915d111a0f844dd8db116fe450a69bc05f145634da516c7f10fde1d7c02083ff07550c7e44e8a3907fe0ff496a42718db211fc8ae807d249a1e843cb831f0e5e1c2c85a884710865d9c1388ebd0296052419442718f42126473f948d0f3e1dbc7a38f97111a222c3b6817f04e10c7e36c847f093249343cf876f063e37547cb81db2d8255fc2b883b515fe28b49164f9796fe23646638aff10ae292c516cd2d15ea2bb4578846714593d1e24c879f0f2e1dbc3e187f10ebe082c75388d9198e2bec57f88571e8e2932753c1db036d375618f86d908fe01f48ae96d31f9e28e644e888f111a1fc4b01431f80fa0c7c2eb9662863f457436c801d08fe01f424c924d0f421e7c3cb876f0ad60c7cb4e8dd50b8a17442c18aef198e28e43879463095d375600e876f278a12d42b88d198856331c5ccc83511a716245774835998e20be4da8a4b19490c7e3cb87a100fa11fc417856b22ba1b6400e8499249a1e7c3b78835063e211481488d2863f21245df888d0b8a2bbc3288cc72c46160c0bc817314720c6c18f815494731c5421584450b12003c4da965514960ed46ea48d3908a220c9e2869f118d20d68ae86d9003a11fc03e888f2bba224c42287f10ebe4f14894820b036e2dfa417d15d0db2007423f807d0f421e5c9d6884f2406212c3878b7f113a23642f0856b095e109c23c900f105d15ae2b5852b105f5a74aee46d988fe01f48ae8499249a1e7c3cb876f03b2020457d837d1b0642d4b8c884f197e20d44178cc700b62bfc05d8a3910ae05ec5268893143e1f0c753447f80fa45743d187a106e242d49d692032a1a4ce402d950f001e49cc214847f08022e64b7c447f84ee01043f7876c80fb49343d0807d276249cc23f83711c0642d436c832488ff01f43d09273276212643cb88d316fe2c04579847f1a313e4e58087cb10f6295c6488aff15e63d6e9ef8aee9a9b42ac58048d384ea076c7c0968f081901f603e8499249a1e7c3cb8d4d06e2234c85a85cd115a212a6a6cb010ede40946a688ad177e15c4b0a8afb14b61f2c7a3ca1f1d4d35368128b01010e1dbc32385cd0b3e15c457f870f2afe0ed442c8a4518922bcc5dcd30915e11fa65808aff0fd23ed457942399522198c547407d8f3e126492687a10f2e1dbc8ae8bb9216a4eb48ae8bb910965b244568d4d00fa2d9c5b78b3516863b4c589407da2ba2ee442588ad1a9a213c2ed96c9240608e4a87933900fa023c19283b510b2292c6968af316024c4c5784239a04a2c0411c8f470fd12ee61ab8371204a2c0457f87e917723d1e30b8af297735b8c5dc47e9a15634f2278c7e9167d12662b9879715f6022457e879f093249341d28d5d15fe1f2c094876f10b213c456c88370d5e28ec5198e99143e3124401880527c621ea278c76f10ae)) (q (ReplayFast.packedGroup 6 0x126403e808b01f21d1c06581610e62598c44e831f0bb6530c23fcbe9144505865778cc702c20b6442b8a4b136a149c8de847e8a4f162c5ec90431b7629bc8218dbb0cbe29c216ccb43169e197c59a4161998e329457d8cc7149626d40b08ab70e1246f46314161949634b44da8afb198e0b642c58161155a530403691bd14e505861968a4f13d21acc2a18a4b136a162452789e923461ad42c58a45128a34b45798af12bae17bc98291b526de3c4426381610142241c4d342d9949634b436c91bd1419032e3cf8aff01161cc4a84876f0f3e126403e80f912d2022c39880f9093249343cf87970ede5b4c2e090d916022dfc57f852704ea032c16c4527a04a0b620f2ce3b0283184457f40f9811652b4398807d09321e8c926879f0f2e1dbc2b885770aea366c00781d50e2a10ac2c9859b0b2e43647f8835701f2598c57d814115a22c4c5a78a7d166a152c233809923750506551801f02820f64c288e6f10b200ec52582eb12c234b412481ed15ea0794a2f902105b729a46ec8af083cb2afc5618cc51b51050630087ef180612dc5798af50c221c3a07cc08b0e6215dc2ba800f03aa1c542c990d91b3615c4a5684990f2e2c0457892231cba29646968da2811703e416d808b0ae22942045c79f15fe1e5c3d0924d0932022c07c82db0d0205040f2807d0ede15c4bc385270ce62aac4858adc8a4f61447c88e5c8283173432385750ae215dc0078141106a1b742b485270a5a300a41ac275106a051408783ab0d562fec6c348359cd22d4429897b48283052c0a094f28d031e5c3cf808b05b607943b788ad177e15c457d8af121562bb45298af485b71e7c57f807d154603e416d8aef09321dbc34047e9a206163a340d4ab0d0229a216dcaef0f2e079407c849900fa1dbc579861727be29345228a1f18922bec3e582db26c6206454642db8f960cb440282db0e1708744858d3d25da21e2340c06d281e2bca1f9c05f25b507960458b0081f3022c580879f01161dbc3cb849900fa03e40f28afb15e61f2c5438abd15da07d42b88af126c6119c75541e595f607943f442d9a1562bcc7f08d3c83cb0fcc57f8b0115e61f2c5778a87157a2bb47f093df03ea04fc525847d20b103e63cb808b0f3e01f424c924d0ede079407c842b15f60b641f9caff15462c043e58af315de2a1c55e8fe127be0fb417881f506b23a84a70813f14961bcc3788e9b136a258445b858f008a517a16cc7970f3e01f4045924d03ca2bec24c876f1f2503e63cb8afb0f2e1e7c03e808b249a1dbc0f280f90e5e435438a81b305b2032e1f080cb20590b663b7879f09323e4a07cc0f92e41079622789d1177e17441c08d69115903e65808aff30a2216452287cb2fa5022e04581e507e60b6403e884f127e1e7c5518aff30a21dbc24c80f9198e0d5c577883529ce34040dc87150856162220cc03f00761fc446342d983ca0fcc045879f093224fc07c807d249a04a43cb876f29ce0b620f2c08b03ca1c2c340841885b3331c4c98aff15ea2bec39782d88d0315ec34042d980422bcc5518aef150e2af45768f9506b207d42a58a4b29c20b6440589b50de61bc416e942b230e2e924c9caff12d3331c57a8af315463e5467988768833079407c893f09321e7c3cb8cc70e5e11fa0f2c3f301f224fc03e84990f3e1dbc20c81e51a321c52387caff15e2197caeb46818afa2dfc7ae94f883cb12643d1924d0f2e1c3c0f285830c021fbc2398c03299612aa300c009001a3d740208be51e3110663cb807d01160fcc4278afb06ae1e7c24c893f01f2331c3d0876f0832002400685831eba098c5798601084a1a04601460195fe2a8c5438abd15da3d0c7ca82f125ae16e452294e10e36023ca9444199336108c86a43f380fa180420c85c907e5106630084188e132d0c5a78b351cbe2c4a23fc47f15e1180607c85c50e5e1e7c24c893f198e01f43b7858321aa10ac5cc408b8f3e126449f80f90ca201f4926808b0e1252ac39785c50b064354222800f26f6017402d9339108a52ec10383552be60fec0cc86008e1301f440c841981f224fc24c879f0f2e1b62045c79f093224fc07c879701161064a5586d88ad7017c04780f4883324fc0458797093200745788afb08322bcc5348af5150e264c5764419893203e4045858308321cbc49f807d0f461e5c86a8e67007e1fbc808827711261db497e94cb09651066397808b01f224fc03e84990f2e0fec2c190d51cce4e54aee408b81f224fc03e8499249a1e7c3cb881916fe52ac397808b07f6340a045c57d01160074328876f07b239bc01e96bd096a10ac6638aff1f62292c4da88d281f315c42b5893f00fa1264926879f0f2e1dbc52880f90baa15dc2ba8593001e10643848841108e3e5c445888d26fa02dcb54853107f656d2384c00f127e01f424c924d0f421e7c3cb876f0e2a18f457881b9036628a467a441995e22bec7b58cf481f31e5c49f879f0ad6294403e8499249a1dbc2bb8575001e03e438485970b36213c1bb8af115f633d47b5841912470fec813441987b2529c20c84031cdd106644983552b6a14c49ae40f98ad62944010893f249a1064041837701f110662ba85770ad61e843cb893f14a215bc03e8499249a1e7c3b78ae50e1615d423b8577001e18f45788cf515f63dac7cb80b72d523e7c1f083fb30a210644268345036e) (q (ReplayFast.packedGroup 6 0x16a455b942315a11af67f486950ffa28e42e085cd0bae176c44e888f0cba1a4435e886f076a38a46d18d07137e333c4fa96a51acd27d6a738e2519121bbc4fa4e29911e1ff44b4960f26e6552a712cab10dde4de234acad50d2a175c5878065167e17345908a3916ba3fa444e86ef1c4a38a45b38caf0c2e5c32714c969111e1f0c9ee4e2594722d743778fe90bae2c3c2ed8a7900ca2cfc2e68b21113a38945138d8705e62d9cb528ab29c4b2c3c4df89fb1b52197471288909b0f185c62e8c91144e0bfc97183bd0f02217a34aca390d2a2be2611cb5316e231e234ac0c51fd217042e685d70bb622740328c231c521a5254dca7100da2c6234acfe90dde1ab444e85c10b9a176c2eb8a3918461a5410780c515aa019454d87291b0e3d447f6cfe512724214a424f51a47a2aac5538aa5155e2dc430b8c789b0f1bbc107830505e643c491e8c8913da594c59d8a751b0e2c2a54dc89d10951a560628ad50bb6173444e80651c52340c0628a9b1516298434a8f511502212ca428fe512721ca48424e2986ae0dc45114c238dde031456a8065184640144798fed11ea0d5c42390191c5229847658a889c5303147148a22a0332b445328ac515822a0c9488e29153d401656a94e705f2384c5414fed91e623d46d1865d11221f0c4258737190a2a22611cad5041e1bbc55e82f918452fc644e8bf114a13fa62e08af09f97175c39d96629d574274b4d8b0b16b63aac5a34d87802627ec6c34851914e173442842bd8e4a0af438f4fb186de491a6bbc89b17e2304c6bb4f9f85e23e5e0e48c89044101ee03d80f49f270ccc6444f918cbe184451a8a33147a324469589e910b60a444b585a71dde1ad464485ef02b601346e283932bf93df63c08e1d21ee43747084f79aa6a435a64dc61d1f952eee1788c9b17753dae44f8f4d2c06222a7aec3b5254935d66ba86da9e8b185c37a4bd185f62f4278cc67d285d3b1e84494509d57430c5964ea196e22bfa74dd60311213a4e74981750db13a4eb53817502451f7e68287df259939be45291c6992720dc649942c9ccf0d7417892ae9cbf1f7c61e4e4f8dce333c6488c89196a375618588589b4f0dc41a68c1d02f64e4a6d2c17b016d32ae33d8caa9b372f1c4188e769b0f51243524d6d8b923b1a6b4c60d1cbd33e63978cf89a9f28b451c4c1b8e52306a69ed6bd19f134663088d009a07226c9e04d018cbe393c9934bc9a1e62f249c546a588ce26544df85a90ce2025c50b415f8d4a3cd40af4cf586ea432a08dc6630c1a4cfc52c89b502361622679c65f0c2e47dc9404ccb913a55ca652c5d5109d31de3738d8e98eb1ce47a24c63a1c259b414c8766980f182c9c541df83be3d2a47cc8f920312e663158b8180d639225a8c83b146a3244314979318e92b9695697e095bb19bc97d86b4954319bc9fd46f598ba1bd496d4a7d85ee019c18a4a53913228b4a5d8a51ac06223a514d24d193926ce21f858e934b1bdc3ab499ba00217a442b4993936229142c5885f164925a644a888c927f3de42c54027804e369a3d8c63d0f6101660328058920f151c90348e39062492a407c6e7101d20d606296308ec30cb47be470f82f248aa249c00d0ec10496006908282331bbc63b41138c8a124a007c113001d023608c800e80ef01dc007405d80ba003a02bc057001d015602a800e80b7016c00740438086003a005c00b0119048e00581228173002c05c40098012049236cc0090245049e0048126816b002405a40b7801202da05dc00901751a565478617151515f67f08af287b315c42be8b7f0af61a541a8834f28220804ac583fb2a2a3d0c1ec93711ada480c36b80210db2269474946d98db2561c5f196d88daf11cc2e385b887b32dfc34a8351036a0d3ca8a83d91036100c2be83fb040215c4387808d106a065c36b80ef01e6171c01048358afa15ecac58b7f0ae252dc65188348daf2be457e863d0dae20ea40dd24d2ba10f6634a834f080615f403283fb06a22dfca088f432a2a15ecac581b5040207b42b8802d07b20c8c38786d9194611cc2dc85c726f639bc31e865110a62f8c34f8afb15fa20ec51a8a3b18ba2f543ee85b68db3301c22995870e2e206c60943d98d2a0d445bf834f2a2a0fec2be857b2b1606d4100814f064e0f64429869f0db21c3c57e4835ab0e301a387cf9d10311b6681a95e110711a7e2bf95d08d2b2dfc2be806501661a541fd948b036a555c7cc46958d3e2dfc2b880ad29421be434a98b914ce2a8456c806d1c9215c456c806515ba02b49b980b30b66185c3068ae915be1c24a8a95b08d2b02cc2be80ad26e616cc0478b7f033a15c42bd86d911260d34a3397e50f861fbc0f6870f0d2a2ac2387c0650e1e0da41798839186a28d451e8b3d163e2a54a5e88e300da3684c1e8ccb0c2a0962387ca6314c229dc17996b118691b662b8951514d22bbc551806506d21b645118709913225bc94246d980ca2bcc57a89b321751a7e2d98b7f0ae202b4a508afd139e2062340d4c508160b4c463424783aa09141238733003d191e2dc869f0d3a231a300c1db16fd166e30a84351a95165e9778e008aef455c17894bd04b115a601f803b0d461162293c0830c8e353a24cc01b1701058633a9294819712643cf87970ede03e4065807d15fe2bec58087cb15e62bc47f086731d4101f63b787970f3e) (ReplayFast.packedGroup 6 0x227411b80bb19b20764426837b132a25a4b6f83e104652a064c980bb113a08dc426837b19b207644ca8af7116b2b5417c88b4932702ec57b889d132a08dc66c884d06f64cec1ab87f692cb06dc46c47f795aa1fdc1f08afb14723bfa3fbca87157a07d43738e5881772a8c57b80bb113a08dcb3187f7132626544b2873717da224434686e715da2af453488f311ea3b2c578489191225a74488496595ee02ec44e8237109a0d5cb318993132a1b9c3a080c515fe2b546b58951141e2a1a05dc2372cc61fdc4c987351f962bec05d8f2d13f62eca05dc89d046e21347e587f7156e25a43ad838111161a341f083572cc6264c57b90e118c60ed43b78b9522b204a40c9814f0dca126c254859f01e22bbc04789650176010c5408c5915452a065408a83067a34cc0284ab79f9608dcb318735113a21341ab899315ee2bec5518b13273e1b9c55b4b13913a265456a92d92baa2bfa517ccaf213a2c4a3fbc993113a2bdc11b8d4f10424274b31884d2ee20dd43fb8401112219743468a2f0e6a32bc589caa3156f35ac4f6981a945f2bc484e97448fef580c74d8403008243e42ae87f6932722744ca899329cd2656446888b07fa580a4c9c89d12cf222c8969602904357d43ad912d00811fde2ac87408d7b22741fd8e1f0f2a22347e883770d26580c34882cd0d79038eabb859f01c624c234ac079113a08dc66c8e7f10420314b01888b29361e9c3fb423384e208ca1c1c6e7087231b44ad42378b822bc411b8ad50d2a17342eb889d0706353c200960312ce031444587c31326530c1ba884b226e358c3058aed132a4a248734995a13a3cda4c9c69507061004b01889d12ce222c3e180c51a9e08dc56a85cd0bae587c576969f251e32124b3c6950706100420180412c0622746a782370b8217342eb85db2a162b540328aef15fe5aec5768a6915e6361c57c4383957a175c1c18aec89071604b03438388ce176c1c18dd714d10e0e34a83830b82176c1f085d7113a271c4b38a691f92450cb458aa287072bdc2e0823715aa17342eb85db00ca1ab424180c50dce0e0c62e88d513262b045628ad1087250324c9c6ad0b8217342ed85d7046e2b5424183830dce0be44c98a2f1e592356c188abe870703143fe8065132a26fc4fd8da30cba34e48028aed1b461b9c23385a9057a30ac810816911d2285c46a8383158235bc568438388ce0be41c18dd7002928be69c865d1b45120e2e085db0bae173411b8ad50fb622743738a2f09060be4644823715aa22742e085db0bae1f6c5178da30cba27ec76c8aec89071b9c5608abf14ca10e423385a9156e26544fd8483090a3b5c06087ff1c292ade21c86e7199e31746448ef725361624a738c0715a128be37385cd0bae26fc4e18ccf13322f544c98ac1157e10e42338ed709061ffc37f4993937e08dcc188ad48fb72b344fa86e705f248ba11bc31f145e42743ed869507fe0ff4020889d2c06222c3f587c30a5a0fec1f085cd0bae176c4c99265156e01e4650876f1ebe1b1c370860b21ce2c4c581823715812c4ea768a6b1b862afa55bcb25162632bc7fe94ea945f1f6c5018afe932717042eb85cd0d5a2c1458b8b2f15862cd403c8ca114062aa43b78d7905e23fd23edc69507fe0ff4020889d2c06222c3f5831f07f617042e685d70bb601943ed899313f6280464888f513ea28bc5948b1727ca2cba517cc9113ea239c8028773200228bc58193e5160d28be4fa84670b5240842f48eb493eb447c59849938d2a0ffc1fe8041113a580c44587eb063e175c2e0970491d7531c58f47dbae0a341c4fd8a01192223d46d18b29165e4f945984695913a019451c8695111a2fc4447960f2c060b341d983ab028a048c36c805c8d9f223c32e8da313862f544df8c5d11ea341c367976f2eca4adcaba886f1b9e49941da84390fea2afa367cda3137e317447a8d0700ca3894a9b92b71b76185c8108b3d11d62c1a35ec6cf2a951a567f48a390b8217342eb85db113a019456a86950d7a27d43ed8a2f13262ac49028aa714c62adc5524993945e214c17983bb18462c345818a6b0dde1dcc30b806d1ad6264a611ca2f08ce53247ba8f510c2e530c6114a2f95562c1c1798a2e9eeb2c7ca198aa6956f361c4fd47db95aa0194a7387db1fe62adcb269004945f593459e47dba9ce1ff456a806506ae1f6c80c8f75213a28bc9328f2d1ad626fc4fd8a451b46481432e83bb1122217c3e1927f190a185c58350199ea2593454447db8fb6298c1af8a9e9fe72c1c5528b03252229aa7a8cb3d163e29dc5588a9506ca4a426cec3bd10bd35be30b8d9c93eb1af434a87fd15aa3fa451c85cd0bae176c44e806513ea2adc6d1865d11221f0c80286ef0ee63d444fd8ff316062c1c5358abf0c2e4c84b7582f9151235bcb4583bd2bca4992802cb0d14ee3b2c5654f5191ce31743778773144e1d5c17c82ff04aa2b1455f8a65158238a630b92e2956f26fc4e18bd5156e3fccbd28a26956f270c5ea89bf1922317459e8b0d163e29dc30b846717ce4b8c1de878b10bd27d67f486bd0d2a28e42e085cd0bb622740328fe52de60dc449c81ed011e4ff411781b12a1a081c9c982d12ffa2244192865d076a169c57789bf138632445ea87dd25ba2cf235ec6950ffa2b547f48a390b82175c35e976516c22c4c4fd8a01144e119c47a82f305f2))))) (q (q (q (ReplayFast.packedGroup 6 0x9d45da94f294031d9c3b5853309b926562fb899281ab259406a4993af6a0eaa286c02f0a1a597a4b2c8a72675249e4b28585124e0e3a4b7c0cd03b125964b2896f15de27441bf85dd15f652ac55e86d113cd25be4488b1a92cb2c0457d90810d5a22440668b2516322c7c3b982e092530bc4613492795fe185ca558afb0bba43f46c448b581122bcc45a8911a9562bb245ac8b51602198c1079153178a296245ac20f161252ac5be489d86f63fc2448c8ad177d025e04b809317191f465958ac7155a1f44539482d86ee329240dc06d1c29202e44a884885bb0b743c58dfe81c71734451884d0c8a3c8490780e3023d1fde6678c5d17421c0a3f6c60d2b111f6e5488b49168e2b1c8df8aac8fa30d6c17893d08e0b2c3c3828b308f7f376455f414182822bca384c37d0baa20b469f46cf9bfa2da235fc0ad219e4ce413a97b50dae2fec298876c8d7b228c6f2469595e62bec2e2869515da2c042a591d08c63017c31846958b822bd2318c3b513d516be3e393ba8aa30f048fa91808567200c4058287056622e2294c65f0cd24d02060c2f3106e28d46698c910b0a3abca3b8fb923f61dbc3c1878915ee030409d861d062e35c457940c185e620dc5198d2b1476266451a894f19a6371446e893d11f624a42a8825f0a520304850455185e620dc51a8cd306260c5c1b381cf034a428212fc0730002097a294c2f306d22eb418888b3034a2e12060c45f082a2f7406084848a334c3c99f44b1889e1cbc2e884b5096214a469e44c98fa219dc668444988921c5a247c65f21264c121c6c61130bd0c7e01787b3295d0b1e445888d07fa3d0a11bd6031ec108ce9d895a4820715c407685c11a8e228c1be8afb0016040cba48c3700420334119823715fe0764065857b16fe076c19196d9207508de1be80ad1272521ca6293b8846703342e097492a66351c451837d15f6002c11980ad12720fe4a4396c526720f8436c81b507620ed411b8b6f2b722d8211bcb01229615f4a264233819a08cc0ec8afe84672dfc0ed82751e8e405c40d87f883b315f46c44103819a03b42e08d4711462bec0058c2130222dbc5ad8103168a1b9c30b8d9881db1ab413140d5aa46002e356889d046e002cb31872f01aa5afc13180ed15e2002c44e80d52ee25afc11b96630e621cbc5768a87157a2a8c1788ec281db2be4005889d01aa5dc411b96630e5e306c18f8a3900fa39fcb6780ec81ab002c11b96630e5e227460d80d5063e28e46a7807d2d3a5b3cb01891081ab002c11b96630e5e227460d80d50d1a076411988912c1e18c2119c68d001608dcb31872f113a21341b885ae83b308dc44e86bd2a810356b4f800b046e598c398872f113a306c57d8aed15e25c1457c8a69150e1f142338a0100263b1447a838d0cba375c29e8abd21f200ecb0784031d3502ee3e784c88017035444e8237109a0decb318cd903b2002c11980bb15ee1d043f687eb102e580c02086e302e22fc445a8abc81db580c020803d0f7d035605d8237113a598c076888f05a60b1c3f5881701aa0102163c89d046e002c05d8ccb122200f44b740ed801608cc05d865d2c0622243f887ed05a20b341638e25113a08dc426966300161d041ba8ccb213a08cc05d87c315ee154468380ed15aa1a5428c848e8d2b10e43678b048aa3227411b884d2cc6002c3a0823d12c9123e37f8bcd13da305c2a842c7801602ecb0187ed199608cc44e8237109a598c3a08375047a1fc484e82cd058e222432e87c315ee182c2478caf0f6e5a8c80e953505520ed442f8a4b1cca5dbc478855185e22afc76b8ac2891f02ec3f882cd0fda002c1198af7023e3d2c0768ad5079e0eaa076cd07213a0e24a7387db11da2f2c6b3400b81da2a8c247889d046e21341ab8fcb0176002cb0187ed15ee33643fb448f913a08dc42680bb0016580c16688890d221a4c1198065091e15440ec93a307560ecc9d883cb2bc6048c2af86e508f21afa2a8c0ed1545123e07680bb0016580c16682d111122a8c44e8237109a0eac18d896481db03b405d800b2c061fc43f68af7091e2b5457d82f3230a2be2247c0ed113a02ec00596030fe242743f68af70d7a123c28cc76f193232ba247cd8f157903b67e58a86801702ec28c82d3091e08dc44e9663109a4cec7e580ed0d2a15443848d4f080a0e040b896330dc6192c32284a901e2002ca3280568e1308dc44e94b92c1e5a74bb887088aa3146405d80ed046e227499d8065063e52e42ac86db2b6e3d2a076c2371f96227499d884d0a3202ec57b855107120c7c1fd8be507fe42742ac89270a6e1b6c87c80ed0c165afc57d84ad08563664b344551913a08dc42683571f964cec05d851915ee15446a787f68aa32b54a5c855119b25a7228cc89d111d123e05d889d091e14644474551a51e28ba28cc2d32f31123e05d8237113a00f42ac892721f2035c4264233817608dc44e868d109a08cc247803d0ab2328c49380d721f1123e119868d2da622744478be52a2a123a119c89d046e02ecb698233109a1ab43a0837b04c508ce34687ed0fd6205c02086e302e23f4205dc89d13722bdc540889d046e02ec66c823315a22b0c0ec8a6513262afc426837b1506004cb31899515aa1ab43a0888b0ffa1b9c233865d1e4e1694762830105fe26fc4e18ccf133237e46fb8487116e14644d585508467) (ReplayFast.packedGroup 6 0x6842c28c910776030442d947709f247ec6698305034a04c4107836722e63efc356862c826306946108c9128ee1e0c1dd885b23f63ee44a78130834b0e940d08585234a2d020d0cc91074a068406087fd1646196c49e8913285a2db424483bb28ee253c66982f3006a069418b80670066322406d839a8343122464880c10ffa51dc3c191fb07763ee442d894f1842308c59380350263069409893990bd606849678940834b3244a3b83bb034a216a611cc21192251dc3c183bb10b613e48fd8fb9129e334c179942d0cb62384489893d125617ac019831306ce073c00081a11a1900ce648942d28ee253c17980671912042c0b18032984332441dd885b28ee13e48fd8fb9129e334c1798f1d062e0da409d88c111c2237447e894304be019c60cd2ff1911036e1f483eb1dda036a019d6c71a2e00cc776448999220eec1d280c10ffa216ca3b84f923f63ee44a78cd305e6179c96e861d274e2c9c46088e111fa250c01a84891e3a0c5c1b4825e891332441dd885b0c3a51dc0d2c4f905e6301a060cc910776214c032885b0afa122457d8c910776122442d8cd300ca2fc40608fbf28ee13e460c828f11c2250c4a78fb9034a17ae1dd82f307364e6415b85ea834b3244244947719a601945e68bf10182306414783bb10b63efc17984f90b0a1ab43168c89034a1bc408040c18776216ca3b876f10a60c1481a8afb0afa1e0c57b857125e62bc40608aec980f2f146444bf1874a2bf25ebc571274d1bde5139386891332441dd885b28ee13e43b78bcd113e01944a782f315e632245f886f715f21d9c1288bd709120e625ebc2f307762f3464894770ede2fc442d84f900ca2bcc64486f715f2214c2be86910d265fec46c46f78dee1e045eb4bf18fca2fb65138af897bb1b9c5964bd7929e43943a78bd6979b019464883bb10a62f3459c814110b52f5e080839e979b32441dd8c3f15e92f1614795e7026d1bf612881b51dce0e621d2c6fd19220eec4298b01074a216c005814115e92eb65e381f517ad1bf65e286fd175a17346698c9115f651dc3c1876f15ee2f341ab8ff112152f361828c1903721c4c398901e978b1bf45d6905715ee2ece2e68c1a86b70d6c75b40338066042a5d6cc9110a60eec42d86fd15ea15cc0a046fd819a2bcc37e8aee974306e485346fd99220eec96e41378dfa04da5bec61d19292d9ea4392f5219d2d162ba96f496870dcc9984b3d861a162a2a1c5430cc21aca553d41916fd28860c38093229925be648942c924f1bb4469c2ff1ad522d63cf8c2f258a46644358a130e6635ea109c21310d521860068a008e171dfc7be46cd95e2488c506468193b621e231cc6cd14ea2b247238b2c8a8303ac95e44718f1a365ca214457a8c21a047f241d993ae1b343398547168503ae0ec845701d615040ec84711f3a0e04580914b019a2a8c57f832d15f62be45798aef0c2e1dcc75a8a4b148a39946248a8728921c2a2a0c47103b20074075872f16021504066863910c22acc5538aa915565484558932d1a764f7a31ccb4316ce2cd45b0932d14b226d46968639303e3ef4663842b08ba4c02430caf115f615f45798aef14d22be46dd8cdb2659150606681d90a071cbc11cc0cb0471076606685030e5e03ac2a081d910c22bfc4b78b3e83b32bfc0ec8b2090c32bfc30b8d8915f5140e39780eb0a061506b7988611a15140e045872f0e261c440f181db0a8211340188445052e140c9d8800f0759140e23882711602140c56a4541819a4d74b3e4503a04a2a1c55e90ab216511c6075872f124e11c404580cd0e261c44226844524e62804b1f84f1a6aa00fc9ae447181d6249c22bc72f0116033411cc7130e2227242268445140103ae3978b0108ae033423884f116de03ac28194ab1546150411c8a8312522a522a0cafb08f622d457c45038e5e11c45b7914b0b8a3e74354801d15ea0e042a089b51cca16dc57d86ef0e3e117496185b90966140c1a3853d0aa655dc1d589c90e261dbc51094308a83296443c8663167a29647c28af281d72c043978457019a2dbc8a584710df211ec8178b450c7a234c0758b3915222c6c5398b2b155a2f649b190b90c2a186452c8093136a25546968f0b0a82373a5a2c0cd08e21cbc22b8b6f08f62d145be8aef15f618345478b3d116a2aaa5becb7d15f52d16238872f08ae03345b78b0115f6452c23d8b4516fb2d2454888b515592dbe5d5879f13921c44b00876a968b52ac2ee80cd08e240bc3978b0122a6296452e89b51a5a39944f48aef2e3a24be2c4842b0d664a7c2d2431994ba27a452c8d2d136a16249c0936f230e0c6482f48d3a05e00744698b39163629cc5958aad125e4d8a469c87919b621e452c8a5d1a5a27a457886b30b4a14f422e84af0856234a354c72f190d13c622b8ad522e611c639788a32651115e044872f2c921aa41ea84711c0601e45808b132296115cb9c44718e5e360c0ed8b4508e2342c1b8950d267217149c94471ad4a1cbc03c8b131b06007423884f1160111c62e284712a7d2d1603c872f2c922c4c0ed86a907aa360cb2789eb03b62c0403c96a516fe13c681284f1205e33dc6594b1397561e7c55bd63f0e224d742268445007e4d545004a81a502355c52549579e8a26fa352c46712ae334c5ea82bd0d4926562ba88d904ea2804ae88994947305dc36c4a2f91b2)) (q (ReplayFast.packedGroup 6 0xac44024d079a0e0102686c7ab0e3107160e283c12699341e1fc86d499b72dac6f38b5699970bc4be749bd86a20d3c0f689bc9967075c0ee836f184a4ce25c9c7810efe37125a0cb4d1666599c32f806516812ca6aae8a1a91c73e1c91c8cee86c320c45198b9f06c20ce44718f00960f28cc6958a3b17aa2a3eab085a894e327a449749a195e6391c6968af5134233124e3c61113422a8a49bc099126e4c124d0c2f1184e02646ec89a1217226fc37387cb192225ac2bb498793ca261a4d0d3cf191223c41f789bf13c6295c6ec8986927f25ac6488cc71d6a215c42d85ef0bda1e2c3c4812f082e146c8364909960240bc72e8a591a5a2bc42d3808f11e229744f48afb12125ddca608fcf0c1a38ec55286e720bd242648480eb135d24261bf89a0878f214c3738cb281fb42c43988482812307d410780fd078e2ca45828aa914de185c33c82f100da004c484858b0122418c4d849379a5a33121e3c673078e2c1c4e38a70844b07d4009835f136a24dc7328223044a3e1c1438e28826b0d7c50e8a4b14b2476442d8b93151e04d4035893e998b27345258a590bde17b47fc8eea99672d540628b589933395457b496d95f61f2c5788af3150e2bb4339896c990f2bcc642caf118db3b4c5764aab95522aac6298aa4938f119c0fa809906be375c92189c710624a5a428c73706f62142631c6e7279d2cfe5e38a8683b3275c33981d9167d30de57a852915e130ce72e8a5d13d239d457d4c2b8e521ee464e4c2396ae4fac5af4c21a76a13fc4304c15905657ac1744b6d86a22db41a64c0786a236941a64a2d8fca52ec5168e9a97e3119c6898f0897b330747f297711b492f5e44683b302f2588a5bacc1d1fca2db620180b6958b2b145648ac71a922afa5a1c3cd242e2e5a59cd51506992c8e425884d0ba21d0258cc76d0a625712292d5c300610f9e4a782f917263fe41f390ad24ea4abc292906b0072012c4a18c891ec60e8414191949537436c1924a8f90b61abc9494987857e3bf489e494796e2291a49ecb3f0c2e2c8246bc00d2a6122f6a5192da8f7f1e84268963e8ef3223444596cf1e851bf60dd8f428def0dcc6b0462d94920dec1ec45e383c2305438c40cb914e032c8c588250aba4d743b245778c223e5442d85ed0bde0a44276812f270d103e209898712ee10fc3bc84c687770dc4029933884772c5c3068b2a802f0ffc1d5826d075a043c01884e51f02023420785eb02ea01945ca876510da1f0c3f28895113218b437b860b1ea614142848f8116fe20dc51a896b075a03ec00b8b1b1632344458b40179f022dfc41b8a331a5628ec5ea8a3512d631741d5826d075a03ec2c4858b00be15dc9708325002e178c37e83850776078411d90408dfb0d541b692ca8777178c1c281e104763b1c21c807f160e1efc582401780be0c941ab81b916fe02f41dd96f103ce1be4a13847b087e26144c588d7002e2bd437e91f3186622cc0fa804515864c1456246fd951a34445474577906e28d462e8589146634ac51d8bd512d61bf41dd8b75117a2cac5638b4b16722ab46058f870aee22fe37380e4917b2bcc3a7cd1115e11bf641b8a3518ba162c4b58bd90dfa344454d8aaa8dfb2aa46d08a6e8def043c8dc462d87fe0eb40878b9510da225457e45eb84ea09b4046810f09a200c2244c03b007a264c20643bb86aa0d3c1b992ca87372e4c6628878870715f4a6a885686cb03343404317a5022c2a16fc783168d0ace314904e803347a400c42ad96fe06c43894237913e3dac7a687eb046d0a160f0832284cf003c0184261869a2d0c1aa425fa7fa074c5bf421f86da06ae3999548834b51f40e988d88343403c8c9413b80421c22069c37101a6342a09bc89501d504c65d581312c921e7c388963f162613f4b938f5323fd04c68a782ac82170a647a540fd8cf619dc59440db860e20ea067c06d0705030e38981d511b101ce14382b305be251c4ce88e5098e03f433285f0806b1cc4aa4403381822c046488035041e030ca168032806b2fc464883bb10b6334c1829035006a01ca061cc910776216c10780330c3a44e2039cfbf00670bcc0198c910776216ca3b84f9180d00d60198c9128ee0a3c1dd885b09f200d4669826706ce3efc039938680c300340d5403385e600d464883bb10b651dc27c8cd3062e00cc37c813b00c21bda039cc9128ee0e944a782f31912033c3a796c680c3334c17983bb062e324442d813b129e51dc142839f008e45f40b180610c2e042c48a80c10b0a214c580857d0af2449c6978af080c3334c17983bb129e00cc78e8357060a2fc41ae9035157a030c577403399a60bcc1dd83171922216c09d947709f23c741d28c8900660da40308b570dd65e72019c2f319123244a3b8b710e8e334c1dd831710b604ec27c80350182253c0198b5b270e0a148be839f008e1bcc37888bd117e246447e894301b64b74039403399220eec42d813b28ee13e44a782f3212a381446088e1123223f44a1825f04c2185c01940c391b2075437e9660806b03041d2894f19a632441dd82f328ee216c7dc91fb0ede13e43c181a10b0a04c42f3861d006a3c7418b8baf1182238447e894304be0da4061836516da2d5c54c92f317ae2c44599821f224e4d0a01ac13119220eec06087fd23f6216ca3b84f90c3a238449582f3191204dc01a8b008263) (q (ReplayFast.packedGroup 6 0x2bd458085850c4229a455e8aa3019a292461b89a115e11d2637c8af516021614310801115e6198c5348877157a01b44d889b505e2503c624894514963d3c43c87490aed228e182880795ea1884403481ba37a214c57a8621115a1aa47d08807986e401a281c0650a051af63738783136226dc4da8d6b1796292c65a830b10bd1a66a4c89a88c0b18143ca466b98ba32444b5942b0b12216c75a842d027223746e288bb133a1472149cb091da62caa13fc6630c2e1f2c740887914d62a2452c8a5714b626d47328c9112d6287c2c4858b23e61abc8ec80631bc105263318ebb1ff1047e5358a6d14ea29cc3068f1681ab05240cd40cf95fe035413f80cf00f21af46508a0301c61dbc5768a6915462be457b8aef0dd2206a067caff01aa022413f8aed15aa002c45180c515e6033cb6f8af9023e2bdcb45829304e23dd2149c00b160233642e08dd715e109765028d6b0eaa1d5c17f84c3097a0a4a08fc8a32dbe2be4062908100162bcc13f8a6915f62bb458086f90ee21ba408f8aef0cd638544f6806300d628142d78c01098612f412e829384aa2e9208fc8a32dbe2be4374827f14d2002c58085710b9a2bc466c86732e01033e13f8a69018a2bec5768aa3019e2be414986990ee21ba440d811e8d332bdc451965085272b54551827f14d2002c58080c5076a201c57b869915de0a4c6db469995ee2b5455182f31146250434c895092834a9c61c94c3150d201e551827f14d2031457d8aed0ee21ba440d827f023f047c57740cf954629a456a88a321c23d2408f960915de033c57b427f84fe228c2ed800b018a499cb5f8b0125a643a213fc8a3018a55ca06acaff114603142eb89970e5e1cec06a96bf2bee2bec57b800b16022a8c54388a3109a0d5c0e48abd03ea0bc4675918513f62be46698e3d21c1035657f85d7132e1cec5438aff018a2bec06a8f7d04fe2be206ac5d71efa50e44cb873b0d7a035213fc5d72872265c397800b01122bcc23d8b010d5a2a8c7c182f505ee0bcc56a8ca10ede2bdc3e38ed513da333c5028a1b0b5e300426084c3097a22dc45d89ab1282153413f88069f07175c4cb872f230a2bda7bec00b1146175c4268357132e1cec062838100f25b7c56a8f75a04a3dc657c8afb157a2a1c17c8d629ec726fc6968c5d14b216242c58433229129c652c8a7114b93d8652b896b14b226d430c858b025a17ba14ec2012fb1092e6d3981883d30dd42d08c07053a092c0f48c1d1fca0f84a444f5199aa3e0a7a3c5d11ee13cde14b95c49a6717446994f218bba50a2785c9fb143633bc7c3880f13453c2600586050c75140603285011c060c9c77f814f07f6522c49c82071d2639a2280c97d1e023f94442876d0ece1404a2d4f018362081a77fc0651c060c9c0a796d92f8e0f749d687ef053252343b54b6596d62d7c5b286ef0f8a2ff2210c4210e213bde251859e93371dcc5048a4b13353bae0a28e929dcf01f43894ed9a7265ff26e3c8e5172524c684e94e08c77223c44583ff0fd634f2198d23113f60cc4676443d8ada48e204dc837147a27a451d935f1dca468c21e809b13090a9e76b84670f8633b43b381ed1b8d068685b8b0882e7109423a85370ec903864328645029e0a9c01889310a0e1b6c0b985752bc61b6c0a7803101c206822d6c64d1ea618ecabb95630b592f7e9c28b4a8e0f20e45ef87069d972cd45968b3113ae4a049cd4ec782da05d407b4d4182460152221c7c52002500488b88051a8244ba03dc01b06e63b1c01894b108860a741008c2500f50a76125829d04993b1e225855309693b0e8148a430d4605cc07b4eb7a3561d0483a4eaf84da4d2a67fc6e719fd31661b888a71b4a5afca42422183920bc41ac831118b2334c3c782208c6318c442d46958d2a5d6a538c9b51a5a29c2249c37f194903a624981e1113a093c00f80e928f53a7e39880f9018539c6a5585c921b215c46b64e53914e03ac723c72f0ba238ee2b88d888587022c4ca424f83c21cc41bd824b049e0b0c9ad8e0312b9387e05880c50ae203aa6fec2c51ce118161fd88230c0a05f40bc914481fb41cc07e4df9807e00ec3514a8f982e34ac5474df7ad6a5a0a1afc35f178d375e2338ea29b87226cb0c47059d3e1c126d2c5cd114e33626cbd75d1acd363eb7a950d27253626227923a9b0f300c9d8934a9af709d446c4887aa2a2214443853a9af30df46a34d71b0a6131a6b7c7c30f9625a45804d679fde102a6b1d8572dd52f3e63085d1018a2f3ca3a4d618ee2402a699c44f13a21cbc91d859f295a34ca6abc00b106a22540628d3d29721d6a6a7d32111c916662cc88d88caf00bc32b4d4987f6394c6744d47810a34feae788d896772cec84f8ac89a7b1a8c0209753111d34ee042837903c20c9a686c4511a1934ce073801c81e3345ca8240a7814e03c268bc72d06da5522594c2013185277eac988d8925b58fc38b44eb91ca4872197c72b234d085e22792f30675026e472809b116507f62e9859e834f069c37787cb220e21e452c8a571cca239c38f851b2001069e6718e3513be2ca49ff816b11d224b45c587cb200250042758a4b149a39946618a1f1bf620e4402832f034e085c0fe44eb90b2215c09e828309d62eba594c6ef0f96345c52d920d05620adc59498009a2f1f2c50f8bd5100a0abc6fd4d138f9628ec5198a1f1892) (ReplayFast.packedGroup 6 0x4fe37b8b7e81eb00d489a889b15f60ddc65f85c9015a151c8ad813f0d7e3d0407a84970c8e220c2dc413f806a226c57a862121024274bdd8b711496293409f89f11cca287c505853d100a2bdc380889b21022a1c57c8e8904222ffc5518723096e24e422e88868a8f39c42a3803500ca2bcc57a86311f3a0dc41ba8afb14d22a8c28190bb15f226d452593d88c6300d44298bf906e20f62302c58900fa50522a3c03500ca226c6e18729109644d41ab841b0a3f16144298a228837226c302427f90fa21e41f087c329de409c3cb918b0ece2e0c02e827300b6451201ac585071e2bd458086210cc600d41c4827f1892251443e8879057e3f0c2f685ef0a3e041c1cb8b8b1ad6106c37988b684ff022c57a86211362291442d976d076a09fa01acaf51602198c045832d0c42063c4d88a4510b60ed401a8317954609fe1b88bd2806b2bd43108b01148a215c2c2885b052227844d88663006a1ff404590bb10ee3f341bb8f8d15da50ac37a86b514ae4bec82e418f9892251443e818f10f1058e3318c49128a21f415f94570bde058c692418f857e17b42f781630a3e349201acaf50b0a188413f8c37006a03345798631062e151c52b818f192225ac35bc85b1eba17ba2a3c27f186e619a18bc585019a2bcc58088532a36275c18b847b1cba2c043108afb0a8e0c62318cb0104fe00d461b8af510a618841f0961514ba27a457d85471cea18c4a8d831913ad18c657a86211602214c2c2827f186e00d41f0961515f6151c1af808b01d622b4a61435f94ba27a473a8b0506322a920c7c03515ea188456a91730e62504a01ac27f186e2c044298585006a150472e8585019a30dc0458af510a6188452c8a5714563244318403581160dc401a8585019a2bcc580827f186e2bd4310885313ae0c5c8ad818f23f22bd442989d70b0a03345798c3701162c0431096151c1a0f8449c808f22de3d8ca6943178c42214caca83171caa27e213fc08b0b0a09fc06688530d2909fe1af808b10a609fc456913484ff2c04429858504fe03acc08427f8b0a03345798af5160209fc35b8b0e86bf022c57a8b010b0a0dd47b9835f019a2bcc33186b7161e2a9453587cb1a5242ea35bcaf5160216140668af30cc61884619435f8b0a2c0457a862115f6172406685472e922c2ca128e80811716141c78af50c422c041af8a571922215c331896b0bda13b442d82910bde04bc52e89e914b2399404586f90d6e104c014898b087e39d44f98e110aed1ade1af8a59136a60e21afcaf51602198c045862106be162421598672316478a1e2c047025a04221afcb010cc618844d889b5128a292c42b885b05670a442f7812f0bda13b443e8879057e058c28f8bb08117022c57a8b010c421b04579866305662afc564839d0dce3c0c4d889b51dfa36f43c6878f189225145d7887d057e17bc0b18b8a85672bd458086630c420d7c52c8a5714ba32444b589e910ae5eec42d85ed0bde13b43a3812f05220acc47086e712ea23c45c382f107890d7e57a8b010cc6188443c87c306be26c44da8945149617b442b87912f750d7e5808af50cc621e43e186210d6e1d241af89cd149617b442b8791896e1dbc3b247498f961fb21afcaf50c422c0433188790d6e1d1c7e282bf0ffa0d7c585942b28ae16245c5842d12ee260c26385ed29a2246c3c88a4f0522216a1afcfc50cc60afc373945706bd1adeb598e3f20890e7655f8e3f15910c5e3108a5914ae29744da8c9113d21fb473a831685672c2c73a938681172bd45808585019a2bcc33182b301160e748048af1120e2bda1cec08b15ea206c49b87fd160216140668af30cc611ec3108ad5073a292c5228a4f189225144f4887910fa0afc57b85ed0bde147c0b186e7171623c448a804f021200940958f510d6d0e76045881b126e16140668af325ba0e743fe8b0115ee2544551837d1f190e762c280cd15e62bd458092dd076a022c31097bb0566198c4518cf7154621f488683e1205a0eb4136967126950d7e2ff88e8847301b47a2408b85662bd440d89370e6a1ff45808585019a2bcc331862104721d24551835f19ee403443c887d23c61f0c1f0918b01163bec7b3902304e60ba21afc5850e6a2c040668af30cc6273c1af8a7115e10d7e806887d23c644341f0918b214e111418d805d075908e649b8735160216140668af30cc618842ee8d8315e229c411c42b395ea206c49b87350ffa2c042c280cd15e6198c15986f906be54cc1ce82398472478a1cec66314ae32444b58abd154624a42bb435f957a0acc40d8af5126e1ff43a48b010b0a03345798663073a2b54806902505f229645348a8712c20d7a1cec6630c420e241ce8a571922215c96e8a59136a3d842c484f72ab50e768f1910d16fd0ace57b8af51036265c5808585019a2bcc33186210dce25041828abd14d22a1c662839d136a0acc2c585ff00d623724a0c6e715ea25045514997926e1cd43fe8b010b0a0334579953315ee1b9c551895125ba292c76f88f092a31b9c1e08abd150e0bc41ac8f96926f161442985409037206c49b915b1145206e49b881b12a2296455e8e8315ed254657a8b010b0a03345798663126e206c72e8af70dce59dc4a0c62114d2549c55e49378b0a03345518af516022bcc331915b0e76188462d85c514d22af449b8af0903746f440d87fd0e92)))) (q (q (ReplayFast.packedGroup 6 0x519492f431795ea1884b1394e085fb188437382fd14964a045668ecf161d0bf64da88f105e20e72165c047006a01945798af50c422bec37387831502332ca704257842a0424023803515ea188416582571aee3cea165c89b00ca2bcc84e8d390fca19747a182c70ef2223416598510ede1db442f84b71a85095e01a8af50c423d3c6b589b104ae38fc57b4257892e29a210ac1090b42011c01a806515e62bd43108a9f13962abc0ad8ab3113635dc73194e70429056e31092811e0a1e0c5408a4b149a3244a708d990346399450f8ee505fa10cc21d8007116e203c78589a717161f1433284c729a10426023803500ca2bcc57a862110a630dc08480bd062e10043fe854702b62a7c4e58aaf25021e0c5258a4d148a534469685ff1dca2a3c28d851511d1056e31082571496291452789b51a5a25144f4858b2606461c98285ef0d6a4dbc2d1815b11e235cc48b83c484af4a046b482568a8f2b0c5548ecb17ba339a200caf102122bec18b8047186e00d457a86210802326444d8aed1f4a2a1c57b8abd01eb0d6407a4401955e5b5c72a8aa4862f2bc45518af5021202f461b803500ca2bcc18b803508022bec24bd6d715d9100637c80bd006a01945798af504af188412b8c5d192225ac4b7858923f61abc2f684132b09095e31089bf13c6095c2c589b514963bf48fd8e8484af18844f186b5137e4c140ad85a508d201bc0338e8503120f0448e906f04ad0c5e9938d6912ad09964d88d2b1419084659d8b2c82b326fc5064109808e201a07ac2f121521b9c95181c9191223b44198d6b222211ac49a89bf13f62f2c63d89b10876145453e91d722c1011e196803500ca2bcc57a862101ea30dc24b8401113604241088a4b149a291452789b51a5a25144f4858b0bde1ad45788afb0a86011c0ac8f110b4e3c7c53a87831dc908460848401006a226c57a86212e8d04261088401108a125c07a803500ca2bcc2c281092942099496e83b5064a1a0c99c950d1db1099637c8211080200d444d80f5092e16142f0847b186e01945798af50c42292c5228a4f136a25144f4858b0b1217b42f78afb062e011c274841320e2095a084c6f9042210044228841006a03d424b85850bc211ec61b806515e62bd43108265149604244da860484cb4b74bb683b507f609946744401806a03d424b858504221784032885308020d5c1b883750a8e140c51183fb08365892084c6210b0a292c52289b51a5a25142c585890b6e17b42f7804709d2104c21f86ef025a09644c288f112260bd417f8a6315524c84084454786ea0dc41ab8035092e161403288530c62106c5114401806a151c20080f5092e161410885e1277e212c39787350c6252147808b6d0775151e07a84970b0a08442f093bf10961cbc39a8fed0c61125e10885dd15da08442ee80f5186e00d40328af315ea18842a3866b0e46125c46794508e4718846328e748cd7151c10885dd01ea30dc01a806515e62bd4310858510a61c8c57d8e7513ca278c7328a2b1922493c49f829117ce19aa391c7fd092e2bda2a3c0f5186e00d40328af315ea188471f89b1136a251452585ef25022bec20d8ad510b60e4c78b449786ee2bec44d913284af188496e8e971496291452789b5128a27a42c585890bda17bc2a191a31cea011c2098159087e09644c28913133a23941e284c70f92095c5fe4211892e00d407a8211186e01945798af50c420ed42a386b130a22bdc67480fb0bde251457d8a4525011ac61da806515e61c8c7014547876a00d461b806515e62bd431086b113c62bec18b8e75136225142f780fb19d2151cc2846b1876a01945798c9112d6215c2f685ef0ede12dc07d8ce930a25e346858e030e1a24b218bc3b5186e00d40328af315ea188457d8e75062e42ec4888a68892f084401a80f5186e01945798af50c424b745258a45149e26d4696894513d217bc57d8e75092e1ac46b5804f1046151c3a448238df230dc01a806515e62bd485d82f510364c0c9b791a304b11ac624b86f9042200d407a806515e64b7452789e915ea30dc3108afb1cea292c69689b50d621d2485d8791103729bca558b048f2316948438e388e932aa4552872f125d1ac601a806515e62bd431080f5186e084496e8a4f13d22bec73a854786e2273c5764497806a01945798af50422125c55183710c424b7452589b50b16017c3918326892f00d40328af301ea30dc57a862104224b7452789e9149634b44da830515f61ac46b98ad507f6125c2a346b197ba168e2d28e390dce421a2a3c34f011e188496e8e971496291452789f1136a34b4732894513d216248c391d7260a17b42f785432346104c5ee8b2d02b2586c8a6449786ea18c2108c035083600d444d8cd900ca16144298d0321161ac207ac03500ca03d410885471a06226c20d8cd9092d151e01a821101ea151c0328af315ea16142d194cf0c620dc4a42872383721bde57d8a8115ed18c601a806515e62bd457d8af715462a1c0e48a808b47151c28f8af48423151c01a8af50b8a084444d851f8c422b9a24bc63d0a3d084601a82111046304c6e542118a8e00d4b6e8b71213a171407a806515e62bd4310858510a64204108882f0fda162cbdd970300be292c5268371064e27c450f81b91c021c045854211806a019457a86210b0a168c4da8a4b249d03d62c280f51ada) (ReplayFast.packedGroup 6 0x1e0c0ac90810e8e131c4d38121005105663108a45128a17bc08385ed149626d42c484132396056492b8dc50dda267483284c682b3188452289450bde041c2f68a4b136a162420983bd0242269c2638d8d2acd048637c8621148a25142f68a4b136a1624209800703821bda06ac413087e09644c2898b133a239401484c70f92094c3c589a481732bd42a4853d15aa003c0b38109008e188442b92012e8e47f455e8aed0ffe2ebc52482f90b8a1cbc1f1801d04e22a1c259845d175902364f289e3136a32444b5858910ae5e34ba385ed08561dbc25b892c801f2bc40468af5006a0194579804702ce003c57d8ad50172035457b812102b10356084837b011a011c0f0899e8173023405c8af5006a0194579804702ce30dc0078afb15aa035410a872f00fa2adc773408d81722bd401a806515e604240b38c370c420df42ee82b92e8e2bc45258a4f136a34b44f4808c81732bd40b38c3701722bea0f3cabf15125b9458640d581aa05665648cf314c9035617c94e314ea2a4c1148b3a801f059c57d800f186e2bd405cc621207a2bc2007c16702120e2461b8305008e2bd43108585001e02e46c181e70b1228344df8d2d1922279477e8ba72e5d02e60b39081008e30dc084803500ca2bcc57a86212f76292c52789b51a5a39944f482950bba0df487e971d011b4c142c586b5011e017c0c180f2801f02340b38109006a011c61b806515ea18842c28583001e095c06a80b90b16162402f842b064a4d2c19493a3005e09b4152876929961094c3785fa8173059c023803500ca2bcc57a89b1136a34ac525821125022bea007c585006a01940848583011a214c0238c370ca22bd46c1872f00fa3f7406a8efb0eca00c4210948d00ae003c01e8590811b042401a8047186e019457a858502b2160c3f887ef00820ffc05c8d830e5e01f406a8711075a108c04640b9806a05643f887ef00820ffc2c280650212160c0238c3715ea095c06a8523075602e475740d58c420ed4132885a81730354b38818101725ff212bc585006a0194084858302ce177457d837d21fa277402f8109006a0e2461b830500ca2bcc57a86210b0a162c4da8a4b1dfa493c96e86af2ab505660b38853021200d40238c3700ca2bcc2c2865115ea1884b0781590bba360c1be87b72f762dc44278801149653449e589b5096e128c254850f27622f4a0acc167021200d40328af315ea18840f3858b00be05641bd83270372078437b4159806a0194579858515ea188408481e70b16017c2c4842b02ce214c61b8651003a095c4428ddb02b2160c7aa83af137e278c165c6b315e214f471985a4852b1884bdd826598fa292a0acc047186e042457a862110861b2c0ac4257ac1e589469e8c050a5a14cc25784ad0e5e211c3db92190649079e61b804704c9059e08480351136384c0b396d70e6a398c00e82570c763d340f3852302fe4ec41e4888d17ae1584b2f87e504f2142c006900f095d095e01a889b02ce398c61b96d7008e2b5410a8d390fca088e44d8e7f1e36204210acaf1157a29a457c86ef1cad079e44d8f4d0c761cd440896230ab657a20b3c035113604242c2816703ce274c394948e83cf059c0238c37006a0424709806515e62bd410a909d16e22b1411181e715a9088e5b8862120720be479390a91ad623cc23389ed136223d448d8b0b1512510c2c591b5239606f20f3c21502ce00d444d80650b0a18ec7a681e7111a588c0bc85830da9079e0b3803500ca16142c18167006a226c31d8889275214ac0848215186e384c0328af503ce00bc111805f2e825644a49882a844716143108853145659120f3c167006a226c31d8889275214ac0bf83e1021208545b88c371c262bd43108853182a491411181e70212011c193837d2285088e032858510a6017c02b8a2b0246292c783984a842b059c61b80350212226c0328af50c4216144298d390fca22340bf88110a6208543b7879d0f36160c8088d371b0d085669c852b0a62226c3f2888d1c261da467e82951829059e01a81091c26226c0238d771d0e2b540b38d390fca09c47a1888d07c25ca412b8a8703ea26bc72c4167806a35dc56a804700ca2bd43108167213a2dc4a748ac482cf1ca4084803511363a1c6bb8ad51c26011c57a862104ae0be40b381b90e2a10acb4f911082cf09c410a8a8702ce2bb210ac2f917da24d20b3c1f50446004c5344109954608540848047006a01942c2885302ce274c6bb85c908fd059e10a8109006a01945798af505960bf405e85c915f65d2412b816706b22a1a0b3c62105ba3f341c686af15da2a1c5d7854b123e059c2c4858b085a2ea40c4c19d16fd059e0fa82f1136231745cf89e3178e517c35d816703110b761788621149629344da88f1143e1bc43798aed150e50ac16e8ba90b150bf61658215008e00d40328af315ea2fa455e82f1062e0bf452543178b0a18847e6885715da2bec53488770ede1e242a58f4f244a26dc0dc8bc51332473c38b42cb842a0424023803500ca2bcc57a86211f3a0d5c1658381041e2af417882fd14963f3442b8a691e9e489457d878917890bf657a86212a9d0b2e57d91bd0a06279c55e4257808e2af210acaf5006a019457980470212085412b8af70c42161437382cb05fa1cec2e2831705e20bdc5668a810d7a36640dc88db17460dfc00d812912ba)) (q (ReplayFast.packedGroup 6 0x2c5808a8714d22bb455e90ab15f6004c112813480ff1614007800b16020334579861700fe306c39485c128260d943e180cb23c619cc851407f816a003c04688a72d7e24cc2c2807f0b8202e462c83711e0230745ec80528173003c005808d0b8216140668af30c2e229cb5f8933008e2c0442980ed01ee1dbc090815b017240948a1415b805e3faa05cc9330b0a2c049d8840d12fa09b4ba082e900be209c7ff87c3136231241b2407f816a011c046800f114e24ccb5f8cd900fe158c2ae804102ae056c05c89f102ce05bc119909d15ee36e4576416f801e002c2c2808d019a2bcc4538cd900fe158c05a855d0082055c424815b017227c40b393df148a25844da868f103a21341ab86172d7e24cc0238ad5204a2bb40b982f902de24c20b9cac914ca2a0c49387511c5105be17c833d011e15ec0b985b882cf02340078585019a2bcc30b88a72d7e24cc5b8823315aa059c52b875915ed059e007800b204a2c0462b9739001e002c58087e1017223a42c280cd15e6185c57b8abd0dce17fa05cc08d001e002c2c280cd15e6185c45396bf12662c045258a5927be4b74bdd83b50522569456a902515ee5ce41df8c570f1a1f845d8407f816a01fc046800f0016229c66c8585019a2bcc30b96bf1266011c580816701da03dc3b780b880ff0234007800b114e33644248585019a2bccb5f8933008e2c043e1881702ce0d9407b807f14b1059e0b3803d0d1e1b8c0b781bd8af65f420b3c0410d1643e205ac08d001e229c4998585019a2bcc30b96bf00162c0401d80b50f86557c16882d32f763f945258a451cca312443c93630cba5c742e08f7b102e43e205ac585011a003c0668af30c2e229cb5f804700162c040b385c119b22dfc01d803f001a02d423a85b9118e1974b1d4167807600fc007808d114e5afc499858502b60dc4a6c80b700a5056e007800b011a011c4538585019a2bcc30b96bf16022bdc57684390b1226c469586cc8243003c0468047114e16140668af32d7e211c03f8a4b25ba0ed457b8cff15d901fe5798617008e1614007800b160226d4696858b0b1218e403f86fb08721e3c031806b11e22afc17d925681ef185c2c293df281e292c4f889b51a5a162431c807f086610ec21c806300d606f454440ed96e22bb463c8af681731d9ca7b882a8123064405480f6811b023457b8aa30172024400788a7278203b40239120821310e47fd40ed8122023402388530b0a003c0058b012ee2229c57d8103019a2bccaca8ed31e7902462c2800f00162c0405c88a70122003c05c88a70ffa2a8c04680470b0a002c58085db1aaa033457b8af30dce185c4a8885b15da292c21c830e81732a8c046804710a61614007800b16022bec0768103019a0e0c5228c49017103b62c28afb019a011c429858515e60e0c30b8a4b136a451a048cc3b0b8204241c7408d808e003c3568263011a1b045798617008e003c0058b0101da306c2ed80910ce6368c4df8d2d192225ac52c92dd0566215a048c0ed0e52003c453884b06ae306c2ed8047011a1b04579812100162c045548ac3160a2a3453782f103ea02446458ba117c103b60768af08243003c0058b010d920422076c6c115f6011c579800f001631b4580408d801e002c04680ed0e521b04579804702422c02076c04701da003a046c047001e1ab4131800f243e0cb43608af3008e002c580808d2986229c090cc8515f50236360863d15462bcc30b800f00162c040468a6915e219cc6dd818f136102362c288530712288a023c585071e214c00785d70016023460d8585008e03aca678afb1602456c39785e70c2e0424090976d10ae3ad43b7815b15f10486007800b10a61614046872f0bae306c07580470c2e456c55189cf06ae292c4da895502420bc4534937f00da1fa2090c00f0016175c0468c1b0b0a03aca678abc82132a8c534861715e2391455e40b983b23972046c00f00162c0442989653021011e65e8540806b082410589bb05a2409a007c00f02ce2bea007c00f02ce042401a8af5011a011c316851e808f003c01a80b9011a2bd40b38109008e1614429851f00fa04845bf800d03b640ec01696d91c6e0df4191412196fe09d46d8876705a2082a05cc08d15ea059c9d7408d811a2bd400785a102ce0424023803500ca2bcc2e28cbd157a2a1c05c81f515ee360c397801d2a7e048422e908115f21c9c732899a82431804773408d824202f400781c10b8a042465e801d15ea00d404685a102ce011c0328af3157a02e457b872f1f3a54fc2398be504524ec418d844d0e2908a62c283ad042b59c455341c1824202f4084808d006a2bd4007816700ca2bcc2c28aed0a3e4ebc39183b516fe2a9cb3894f282430484534415babf62dfa0acc4b727690486084808d006a003c2d08167008e01945798af5157a02e457b8d8324e62bb49d7802d0e462dfc1da8f8104ea035651c83b081731b9c0ad408d95aa2bd40b38109060a00d40328af30c42161405c80bd011a39d435985430a92048492794d11496293452289f1136a282c4a2858b0b1217bc8e58413020e041403880d511ee23f437588b311820704380412195ea188473a810906fa1e0c57682b915ed02e656a8af502ce00d40328af30c42023473a86b30a86152405c8a4b149a29144da8a0b128a16242f685ef2396104c083810501aa) (q (ReplayFast.packedGroup 6 0x4ce2327d0271ece1e5c254876501fe0eb231dc7cd2a2d18e610783872f8902d67ee872d063d012602480b488cb48dcb2d8e7887cf0dbc91b965b08c9000662b82f907ce00048354631a7fa4fda316d3652a2a02b434e86d68c4b15ecb53460586de0fecb2d8ce91d260d3a300c2bd0fc633ba2ffc0852de117ee43883ab04da3d4a112c7e5112e089444645eb85ee22ea2edd1d71d09175e15d8d248b6f0fb4a0b4045808a22da2d6c6250efe3a722d1c781077a291a2bbcb9b1d2115865bf82752ba11526898928304e63d0a2a3c2f926c1150632785ac8a7f2e54432957e8a473e0473481790a3f051436c450384da3d2a25ec1b903ba1c047a58dee897310ec97344979466312451d8bd5092d12c62b285bf21f112a69d8845113bd125e3e58cab08ce347cb8b8726892723949888a1688eb0dbc6a3444386de329cb3892e0886f264c217ceeb0765109641c8a35199e586c51d8bd5143e239c76a8771270a1d54402880f1dca252c94c4421afae2802133c2f124e903fe139826d0bd6010426680ff04cd1006583883c87fb4854472865a87c70a3494943c58c4236fa1e0cdc106450ebe41b8a35147628cc6488bd5189248047748fc3074b1b9c3ef8ae480f7174c39c807a873b580c458438f82724a4a1c1c3ab07660f447494365859a0b4496883ab1dd60d5219eceeb07550c5e44c8a5300b10a3e4048805051e13cc5d7430fa60e2f8ca8a422187f61facb118a4302f2088217ec83b146632b45a88bb085f71dac3b38fef0a66502216eccc302b6261a12ecc8906020972161d6171b8d0aceb0288972ade539a152ca3512d632443088f95262a3e4214ac6e719da0af49e141d98c36076213dc42b2229099673f8d5684c718448e24257803a391a129c853019e031425841198232110a119c9e51496296477e86b310ae216c87f9628845323c485f422587fe0ff402087eb0f322f8c2988769074621b2110d57d28420d52104d59900ca4a741e68e19172e57045a1976706f225f20ecc9cd149649220e0d3db162d06160f08dc130c505ce3f88f4282df0bc46e841678e56113c2e58565295a446a03dc07b1f1601020b1d5772392077c5d5415d897a18542f6415b947a27a45198c4915b9048688691e28207003c5778e41001e2bbc429808d017201ccad380c906ae2c0439a85d108f61ff457a85a10a52040c0908cf506ee56cc5438a691b122bdc37381c902b6296452b8a5d13e225547328c9113d21d44034983b31264fa4713415b865a14a468282bf10fa34942b98af302822a840b189e0824302340078aef0172174403995a716022bd4294810315aa2af4178812123c604d688688d8824316840078aef14ae32447d38af71a66525c76e41039602214c182838922e60e9467a8a57201902e605c80f715e502e60818b01011a003c57780b90b7a2bc461b85d514d22bb457a8305264e34644e38d311a5e26fc6968185074a296415f8d248207003c57780b90b7a2bc40468c370baa2bb40398af5060a019444d8af3264e04844df8af7179a1ca456a884b1e122af41c082f11d3e2fb205ccaed00e6003c577808d15ea02e4543810300ca226c4e98af3109a2bdc1ab81c9026a58d44f689f71a5631ec9938a0f15e235dc56a413593a62bdc69c865d0ae204863738af108ce4a8c7938abd05e6106c56a410381722a1c57680730ffa023457a8853160203dc57981410cc6040c3a380ed15e24c9c68c8d31137e270c696815d192225ac5ea89e5071a216c2bb983b0a7d040e0468af5001e2bbc57c86ef0faa430c72040f7801e43ea05cc00f15de47140078aef011a214c03987371e1a33d455e8b01092629a457a83050cc6271c7204073811a2bd44298afb01722c040328af30282040c07b8af70dee4a0437387831b3207245268a45150e287c4a2812115da152c96b8dff086e10bc79587cf0f9a01ca090c85315ea0504a6790bd1579040e0078aef15ea17442de8aed186e3b2457840f790a6023457a80b9160201940a08af315f6003c57780ed186e2bc47648aed1a66113c3978cf904f603e4b6d40ed801e0d0205ccafb10a6003c577808d15ea21d4c08889115da5494720408d860a214c0058b01008e173404680b915f6604486c890b15aa15cc57982c315f203a407685712e0903b62e690d9001627445df95b31ca503a65ea8e6514b6266c8a940b9811a002c58080470b9a1ab43fe8bb3114e4f044b28af7109a423c5438aed06ae004c37385710ae623645788af30ce6119c3528ea31f7a4e945078af9138627b456a827517aa0a9a046c00b1602011c55e80b9150e0d6404687fd17662bdc373822107823e7a046cabd01722a1c1ac81f505e2002c5808047060a214cc0890ab121639b456a83e10ae62bcc04680f911b2032e13a8f810bee218205ccabd05e2011c2e6800b1602214c99a98111d3e4714046caf90972309a03fcc291f79011e577800f8b0a0e3c04680b9149626d457b804700fe003c0058b010c2e214c71f95948173185c03f808d2e8d02d6022833c811b02e404680470b0a01fc074800f00162c040668af3016a2bec081896d157e3b4c56140b9808e161403f800f00162c0405c8afb0206033464340b980fe2bec2c280cd15e602341b880472942003c0058b0116fe321205ac585019a2bcc30b808d008e01fc0748305001e) (ReplayFast.packedGroup 6 0xd941c1834d06ee1f2c3624383814a1ef4103436595e60a8485c8879011e29641a783551a5a0ddc0f694510a321b12171c0cd015e160c08a80dd10a6033c06280a50f860bac10382e306760d541a683770bc2202c02d8fef27250cee42980cf018a033457983e107f62c04817887f0542296403f8d2d2cde5144a60811b2eed0b8e06682e305d70fdc1b242e3814a0454790801d015e214c06787c3019a160c03c8af3040e0b8c1f083f907f63d5c0208b01205e14b443f84af14b210ac4da8beb17822bba171c355019a0d9405281151e42007405780c5266239a41d682e32aee016c9b98423088248ec7f788450f290a865988b2b165a2c5c11d9105160901fe03f9308822b031406e80a5019a02bc42980cf15e6160c15093391086084c17583fb022a2c02175c3552596081c5ca827326d90a8606680af0b06031406e80a50e82214c067805b084e108c15082e306ee211cad98843272612b4109803d0f250a8606680af0b06016c06e80c5014a0fe41508eb727250b8e05280cd07060d341398206854303345798895160202bc42980cf018a037408ac11515f50a4e3068af482bb57445db83b0822b2bbc57b8af102362bd206ec0af10a6033c03c80a5019a160c07e8b6f0f3e210c965835100b610a4211833a815f214c0678079014a03340578e7101ba2dbc39788a081bb016405780791c3e2062057c5a110a6033c06280cd15e6125423d80af2102427402c8b0115ea198c5bf819d15de183443c8a5914ae3994478896b0bde17b40278af719de146c20b89a2815f12542e28853019e01e406280a5019a02bc062856116fe09d4a3797b518420d941c087f8815f1e9c5db81eb16fe15ec13a97d91f025ed4898834b08e616e43538b18814b03341ba81150596214c0628079019e2e441c0815d04260a4c42080a501623dcca84801f015e46e4438802b054250da057c3cf26b650da052c2cb10a6033c5c880cd0702057410982931082029406e80af0b0615fc7bf805a815f0b2c052915b01ba4cc40478853019e2e44066838102ba084c149884115de01e4062811506ea2bcc17183e128ce3f541d682eb286e55dc5db84a1094e154c9ea804109a202ba171cb012c2a4d0c52c8a5d16622cac4f486a481bb0b2c052915b10a6033c5c88381019a40bc0ae8213052621045798aef160201e4062811506ea38bc1a781ed07c20fe4b0a82e30332296452b89b51cca25ac06e8553172a2edc2b3858b0bde017c07d81548acf2bcc3068d9519d62d2a2a9c871079e55dc9ad94370aa6133425093d481bb214c06e40a58596214c0678b9107020334817815d04260a4c4208b0100f2031408a83750bc202941a7856701bb15fcaff8710814b214c06e95df04020d2c7ea82eb286e15fc05242938596214c0678b9107022bbc0668b01018a0dd45798ff1299e12548178567011e1aec1498b4a8d77214c06780c515e61aec1f0834d03da1af41e3870516611af63068e810f9642e458246bb8c1a58549a18ce08acf0dd4717834f03da0f84b0a8a591a5a5144a278afa892b01e440c4381912a084c02c42cb808e2bfa0aecaf31602214c0628079019e420432a83810df2436405887310b0640bc350915302ba0b2c58f8b172172023c2b38e2e859729744f48a5712d6296469689b5022a2bcc3068afb0bde17b42c486b306be03ec25b842b0a7a341c16584950a750576062915314ae25ac52c8d2d136a214c0678b4b155a2d2458d82931656289c0ae847b22b6169497b82f517d611a412c438190a6033c57a8aef16022bcc33180c5210201e443c8a5914ba27a457d86a510320e02352cb010c1a198c1ba915b0e7639ec35a8af11e22046c53a46138c1a4d8c52c8a5d136a34b44f4858908560b2a1c0c00f15fe031484080790712033c2c28af3205e32e49b18a5914ae3d844f889b51a5a25aca5a87ed0c1a0d7c2c48e3f0bde10cc83c8aa481ab0314840808910e21dbc06a82510eae2be206ac0d507550166062889500b1039e1c080e71602214c06785e700f215c48178a190f9621e452c8e650342184c3528b0b154a2c143c286e7206623c48858db28d4b21e4341c8c514b10e060738b0110a6033c2f38571143240bc3e5887914b2296c7328a1f1cfa068216bc0c515f6179c0628853019e0b5c341857107011a0e4389577018a42045808853019e296452b8a5b1cca239c50f85711f1e200c817853d213a5a543aa8c7f096e10ac28742d7818a420442980cf0bce01e42b8838114b2295c52d8e6511ce287c7c782d710a6033c2b8902f10ca03147af90811602175484e96950eae50c463f825107f210ac1d8859f147235021c0c5e7205e454c58042d794b6287c840880505ae296473289f11602007c1c08375213a5a5438081b928a623621c0ca5b143e29644f88e7d29c9039e062860b10a6033c03c88951e1e55d4109886b0f2a21bc44794b90a5a1dbc55e83b52aee42741f085110a6e142c352857115f61aec34180e7181a30b45f48e2505e232247668af081cf225406280e707022c8a073c895018a35fc2ea859f1016039c52087408d7742743e88c2d0fb51a9684e85e710a6033c6ca868b155a2c6c17887e711022a445dd8fa514e51a2e3068aee8d07214c067808915e618341a08c368a674eac3b58767081a14cc4c9466b8a961a6a32dc35128c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a8a06ec07d019a19748178f0f112a313444740cb818a2af417880cb112a037457740cb9602032ca5e8a571cb9037607e8af7157a2bc457a80f5150d032e8178b01157a242472e8be914b225846968af106be169c6978bda80ff01f40668059001a09d40658bb7172a3e04a798147021e084c44a807f1e6d032e03e80cd04ea2bcc610886b112a2c04863807d019a2bcc13a8c2110d6225458093b5096e5744a3780c5221a295c4b585f501f66214734407d80fa05dc3e185710ae62bcc46c8f811cd2051407d80e3019609fc5ca8b01224a4ed434084b7232e295a065c07d11b215cc06580e30ae230dc2b98af300fa23647348f8101f60ed429181770f8605b44478b0110f2295c648896b01ba05642fa416d80fa23647c093b101c615c457f8c370ae62bcc73480fb05ae05141da81770f8601640b6876f249a142c105859f06425f6401a8cbd10b2292c5228e65128a068413185ee84172bfc2ca8845064e21640dc8a4b13e208320b6c07d11b2038c2b88aff186e15cc5798e6901f601649da84b70bea2734696816d0ba217546d18af082db01f446c8e6901f615cc57980e30ae230dc9da84b70bea246c52789cd1cca34b47c081450db200f49ae82d7095200ec0bb87c300b2167c18e80850642213cbec8815041632f40d089f525020842071c07d11b239a42b98f81028a1b640b682d70a46173407186dd01964ec428384fb2769032e7348f81028a032a1afc33f268a2bc2171c5390a5a1b720bbc07d204e23620aed22f0b4d01f646c815d075215cc2ba8a39005a28040bb805900fe571458c82971a7209fc03e415d8ae6057446c827529e60b8c430946f2d9e57445f285f7018a1fe2171c8d929e62edc3b783b50ae209d4006815d0ae60f8479282e306be2f943f78b191a7201f603e972a86bf2bfc61b87fb16010b8e46c857304ea003402c800b052e571403f875d1fdd0b5e13a9159184109fe44a8dde83d72bfc0bec103154505762b98af300f22bfc2ba83e100b223642b88d7b29e60ed49d883cb145e1f0c5fd82d300fe00f40b883ff160221ec52c8a571cca32444b580dd18424ed425484b709fa13ec0ae8c370bda184423c81a10ba25cf4255415d8b9a1b7206eccfb15fd01fe4fe92c880b301fc2b9805881ab00ac0a2947e80b3035402c837500fe21a446c405981aa01fc06e88951bbe016206ec15d01ba03541fd800b0cae05f40a9818f1fca24e47498f8882fb0fec8988ce9028e3a4cb8a835482bb037406a841b07f6002c03f85410cae05740be818f19d21c3c0a386d8831f054c1ef417d81aa0fec7f280e7127105767c08275181d037606a83fb0702057406e89231f0239a413a89fd028a588449c80cb9e4a032a0aec07f11b2035420d83fb02ba0d54a088f99228a051438786d882bb035420d83fb00fe039ca45837701f204562b880b681f3583c0be928281cf06d42178f9881bb236403f40d580fe236406e8aff018a033c03f854101aa44942b88d3301ce09d434f81151275039e57f80c52d19035607c807f01ba2bfc2a080c5019e2bcc58080d50ae256bc1ba902f0d420d34603818f2f6a423457d8a5914ae39944b581eb04ea039c747815c83d72bfc0628b0100fe420416b8d612d29035606e80cf16022bcc57a866301f2037457f8079018a2c040c78a5701aa333c80197d915ee2a1c57d8aa31daa2be206aca5711ce01fc2a0807910e203543d381eb2fb1063e886915281ab427403f8541018a21c47af80d481f3037457f80c5019e2bcc580807f03da06d4892857101f204d488682fb14ae2edc4b58f8129e60d2c1a280fb0bea12dc3b687c3137a2bda09acaff018a2c04b2c96790a322f8207cc0dd019e01fc57f85710d4206d40d88541001a0314aba80f91a6655ec32a847710ca1ecc4c9856f09c214ea07cc07f01f2236413a82fa81bb214c580827f302209fc06e807f071204d42b88af3186e2dc4580832d05d629146248879031e348209ac85300fe0b8c4ca807f01ba2bcc3b782eb148a31242b8807f160230dc09a42e380fe0dc4171879b27621c72171c07f1af65744bda8437127109fe429807f04fe03e44ca88d905c6076c853427f90a6037403f827f112202964298365014a0d7a1b2cb0115e62bd4331968084ff037403f836504fe2bd21b2c72913a21744ad98e3a84ff01fc394827f0b7a342c1afc0b9154509fe03f872904fe0dc490188d886772964696930515e109fe5808af30cc602e413f8c291555063e308818e85d73e5457a40dd811a0374551807f0b9a306c5798b0106e235e417188d92b9e15c48aa82eb03da0c66339945c85d72cc403f8d7906e223642b88c07165e06d4adc9621016d0b8e03f80f91af6236417d8ea681bb037457b411585d61fe206ecb0101ba229cc0640dd80fe173466c80af811a2a8a052c69515fd01fe1658853019e2bd457780af00fe28640628853019e420403c80a5019a2bcc3068059160240bc43c8e8115e2046c18c835f01d62aba03fc0cd015e214c06780c5014a2bcc06e81150b060b8c03f8f2106ca25a4580902f15f6007457a8aef0f960cea1b2c0a5003a214c06780cd018a2bcc1fd8b01205e42ac5778af50677184c578407f90a6033c06280cd15e60d941f083fb06762c0481782a100fe1f2cb374365818a029442980cf00f203344b48b01205e) (ReplayFast.packedGroup 6 0x30dcb458e1301d9084e2b882128237002c08d88ad0116046c10941e9803e04ec5348aed15ee240c2338abd20d207a2109caff001630dc580830502760224579861115e22bb49938d2d0465079609d8af314b234b4578932715d905765808059204a09c40ae40c99cd603220bfcb0100b2002c1ab837b06e2022c8128c3702bb59fc064411b8276002c0328af3113615c45768afb15e230dc0f288c513c903b6ba38a4b149e34b44f497b915e236a4587409d80160df4076809d0e1202146bf889502ae046c0104157810a17541be8ca500161c2402c84a3248e0c9ca9d859e813b03b41be809d1f1a0ae48ad947501ef2254165409d80b203b4032813b00160b2c062889515f63a1c07e938b0c1603cc04e865d0a5242245fb8b0517ba10e49c49110813b03b416588952716182c1be800b1d0e019407e80c528ea2bec02c8ad515e604ec1508ec916161b9c1098ec508d611a404e80f712d227f47058abd11aa0be44fd815d17b64c2a04ec6e7112a016456a8bf711162af446a89fd05f227ec0ab815d0bfa027447140f79bf205fc44480f70081084e00580ed00ca225407e80c528ea3a1c57d837d00b21f0c6b78e310eb637e469e80f7880a14c423287a50ec903ce81f955081db03b46bc82cb01da35e4577813b160203b46c18d79019a031457d8af30cc6397452e89e90c1a5ee2076c05915aa2c0409d80ed0112456c579866301e62af48068a5914ba34b44f480f7018a2bec1098b871f5a183473a86e71615084e042811b96f6236207bc13b16020224579866322b60df40058aff2196003c2e485d52eed03ce0448af322b6002c02c8235047e0564005813b1602198c57d8e5d05422964696977702365142076c37d0016016411180f3011203b407b82130b062e54965950d1dc23f92076caff01da011a079c37d01e62bfc007824b1f1a3a54577424b801622b4a3a40f380b2409455e822315aa2c04005837d0276031407b8afb2c2a033452c8a5d15e640bc4da89e9170e55345ee860d1cea4d0c2c586b515da023c02f81830bba03ca111c05915aa2c04005837d02763a1c11a808b115a2af48128afb01ee0be40668af30cc6403452b894f12d6084c5ca954d0c1a17b425b876b04a225f46f18398842702046d5421182762bcc331887914ba27a4577860d21810686c5e8af68277002c57a412b93ba363c99c411f983a2dd412540f7827635e45e740ed905a175400580590e120214728802113d654ec77b40e9912a03f205cc06515e6002c57a8a8715da2a8c57880b9264e2bfc4e180c5112a266457d908d1fee29a2067c00b00b232c2057caef019a2414579408d86e22254646884d0b66196a045c0c501da2bfa005c0cf001e2bbc02c8ad500162c042e6808d114e022c424884d06ae02bc6d2837d204a15c4064896114b2402432e80d113b5032602c8ad5157a0be45e390ad22562bc2057c0af019d023657d857315e60234576800b16023b4c720408d823e173406786d1015d022e2e6933480fb016444a826480f3002c02c8d390fca15c411140598192023402c8abd00f20bc4045807d15e22be40818af5150e2bfc1ac80c515f627546b18bd507c2296c41a8e0f160103260468059157a01e41788305011601f406480cd15e630dc57c810315de03745138aff200e27ec062915b2e09032603c80e901921744046808b00fa031407acaf1186e2be457d936715d903260468059157a01e4178808b00fa032457f8af1186e2be437780f706fe03d453440f780fa022c57c808d186e016455e807905e2213444a8c668193040c03c408d80f202340674079819201e4067800f15de1734551885300162c04428889d3021032603c808b15e2002c580805900fa2af454381f501920c6457940c980f203dc067407980f2031457f800f15de15cc57a8aa300fa2be40458af100f2031457f8c3707122bcc0a080c915da4c9c68089bf192225acae985ef0efe04acbbd40c9818a2bfc0078aef15ea01f457c808b2b4e1cd42e88b0101921f5417093a31b122dc203cc08b00fa016457d8af915462bd403c8aff001e1dcc5778bf518c202244ea81a115e5082e0d985aa8343574c4fd41778ba21cbc6c4416d810e30aa045c5710116056606282ca811715c4045411f801648fc067408b82b215c404540e982062bfa045caef019a2bcc03e808b213a016455e800f15fe033c0628079210203a45a98ab116922d74178860d1e9e32244798a771436232c2e490fd1f1e38fc93e40e9801e2bfc0678b9100f2033403e808b213a016455e80e910ea22544b8926910de0ed45518af305e22eec08f40e980b22af400780cf019a2bcc58080e905e2431c61340e9801e2bfc03c8aa2811715c40668af300fa016455e80b10116002c06785c11602003c60d8b1f1ede2a2c590966501d239da045c0b10ae2033403e805902b203146bb8aff1602022c63496a082b301f402c8abd21020b2c03c8aa305e2279c5ae8e73152d02c62b880b10595043e7d58ea92dd503d604c815c81973764534407f94c23764546407d80fe01f4067407f80fe2bfc03ec00f00fa2bba03fc0cb00fe2dfa071ce1f15ed032e03e80cd05da032a06ec29315dd032e06e807d00f203140658b91042622545808e5d00b229744f48afb15de2bd48038e7522b62bb2065c0dd00fa033403c80590196)) (q (ReplayFast.packedGroup 6 0x2bcc3458053019a2bcc0088afb001601e4a998d4501e6003c57f889500ff3214580407980a60b2c03c87410df2014c0668af3009242040088afb06fa02f409d800b00b22b5403f8b03161a1bbc0f38d6d07ce206c27285291d8a11a40458b01112a20d42c1968507c24ce41da808f0452169c17f8301137e0964a34408bab72023c35e407f80a62bec0668af3002204ec57780af1ad22c04b4b8af080f31cc402480532102002c3d740538022002c38481a50041004603c85710092004403f808900a6002c5798aed15de037457c8af715f61dc463c401180f200440628d0f059501e60088053003e012403c8b0101da478c52c8d2d1cca022c39b80f103d22bc2045c04900f22c0407691e314b23994029970480ff00441bd8053003e1cc4901824e80f3004402980490016384c07a401180160124029807915fe01fc045801100b22b540238c371c82368c51289be8023012403c8aff00fe00446e18b710276019457986110016022c02383710256047c0d88e03076a217c5228945191e278c02c8327010e0f7413e819d186e2b5457b86b315f2381c27785ed0bde104c08040118092014c03c8aff00fe022c580800b02fe046c02c8c3723c6295c52c8e6515f202343ea81e5002237dc86f81ed1d5630747f28da702da034c99894c513d6290ca9d96d909be1822046c72921be5a5203fc07915fe003c024800b00b22b54577807f115a02342de8c8d19b20d5c7ba408d801601e403f88ad00b22bfc024805302360dc405296f302be034203fc07915fe003c0298aef15fe04ec0328af30c223904294822315d901e6024805915aa031482d808915e601fc44a8079018a23e4065407f80f2014c06296f311f21d0203cc049018a42040448053001601fc66c85e1011a01e203fc0c5112a01e61088b0080a7014c397807f00f20dc4b7989d10596031409b407f80a61cbc1bd8c611f420a140f08fdf059501e60298079018a095c1654079803a014c024807904a603ac44a86a900f901e655e813b15fe01e40328af315f62a1c0878af880f3002c44880ea80a7012484e813b00b22b540448af3013a1614007860d15fe0314840807906e201fc32d8053033a51847f28c0707c205ec046840b16020aac3318e5d29e2295c1808cc912d617bc2f68105082e146c5c6407f86e2003c57f80c515e604ec00593bf1ee622548178b011cba296452e89e90d4a2bea03cc04901122bcc04e800f15fe0314840909d0016016456a8abd05f223c452c807906f63e847b9889507362c0203cc08915e602740248abd213a016456a82f911e623d44768bd51ad627b44788a1d001e2bfc06290810276007403c8af915f62bdca64807f0ee2200c37f845d0b8a3dda04ec049213a04ec005805915aa02741b880c915de174466c8d0b0e6a032c44a8aff195e1844358885d149629144f8894515ee1c0437f81b9064e380c04383dd0ae209f446c8c370bde17b40ce841309d20402065c04921020dc484e813b1602198c72e8a591cca1c840f68c1d1fca05ec2b880b70255032604e8371009231849df8f73163e0b2c44a8b17018a2c04b3290b92dde2c8204ec5e70092002c02c809d06f631847b98a6d207e5c7a04eca87157a016456a82f9009202748128aef2b4e420411f409d84e2016456a8abd05f201245e3896317aa01e416580cb01163dc203cd09d018a420473b404980f22bbc03c80cd15e602740ac80c90596084c3a380491f4203341658af30092031402c8ad5157a0be40a4815d0cba38c411fcaf7209a2a1a0aec13b0c1a016456a8abd05f241844e689e50bda17bc3598afb0a86139c0828af70dce23b48888bd5086617f46b8414980b22b5455e82f915e604ec58090250cc621f48308a58809304ec306805915aa2af417c8895160240943318b87029221f41e38a5914ba26d44b089e90b1616243b0841d0a86012420a8b8e813b01e40668159013a03241658213157a002c02c8ad506ae09c47b98fa1112a2c0481789af170d056602c8ad501922af417c8079019a2bcc09d81590c1a08cc04e801f00f2033406482cb00162284a828483112a40bc0ae423395da3c5c57b415980f22bba064c07902b203241b88079013a002c11f823301ee2134b6e85e084670334579800b01ba08ca11fc0c906e201e404e94a122ba196ca8682cb11424e4c02d4233827603345798b010cc62bbc72e8a5914ba26d44f497b90fd903261b8805900f20334579809d0276002c16580c50192084c11993bf112a2c048178e5d0676023c6378939040653146b3937103ba442417d87a5291a1db2119c0cd0b060eea109c0590e5e2c4a064c09d00f20dc416580591ee63e74046865b0166115c0294079813a016403c8c610ba200742b8817701920dc466c8d0b02561cd460381b1036a08141938e03010e2ed46cb8939016e3fbc44a8500819301e404e8c61003a15c40bb80cb013a01e463082710ae2002c02c80c517922254580902501925852065c13b15fe046c0328af32b4e184457880cb14965d1a065cabd027634b4065411b801630dc0ae40798ae201e40628bc9112a2c04005912515da1a0c72e40ed801630da03cc5710236027402c821301da08cc03c83711b8604ac08f81b11dfd08ce57f806515e62bc40058c3715da04ec30882239d922bea076caff0276019457986110016) (q (ReplayFast.packedGroup 6 0x3d0c11080af0d4502c69228fd30f5901b611b83fb069e0d5c027806515e64a0c0368b7105d6292c6618839011901b60368b5880fb002c1fd834f06ae0d540f6804f00ca081c84e81b51f3201f41d983b502f24a0c3e180b116be3d9466d40b1a13a327a04eccaf15fe2bbc04686171d39013e1fd804f06aa02747cc91310592081c02783fb06aa02747cc913105923f4c10593f70e2502be2958828813b0fec0278355013a06d416483a70da9027603283fb013a0ecc387807d014b0514091805c813b0fec1d98145009e0d5457f87b9013a02940578f4325f20ab2057c04f28222dfa052c23707f60d54052820705a237e494140a587f60ecc1aa8065036201f40bc92f90e2502760a287b9046e03ec1da83fb069e0d549fb820104561c642158b7f11b201945798fb710b6292c52289b5128a162481f85ee809f0fec032804f085e0eaa027c04f07f6019404482cd250602747b580a4813b002c03283fb009e0224166930d059202741d683b529164a0c32e825115fe22c4346800b06ae023c03288d916ca20e451a8a33192234ac42d85a7038102962da8df8813b013c03296a701f60fec04482c929160d5c16692830cba2bcc2ba808d107228d44b5857d0bdd02360058afc8117108c38b40898daa09e40158e92809f0fec032807b04de013a03dd62100f9013e128804f046e03e403283fb01ce522c03d836f04a2013cb019283046e06cc1348041016e15c42d9807f2bc64ec417185092db61c5a03fcce92ce2506203dc251009e580c941826900ca0fec073948b00fe02a406b80df00f6010203fc251009e08dcb01928300ca0fec073948b06ae2bfcb07811500161f0c57e883b146a2be44738c9100ca2bccbc58617127a1dcc409404f801601fc9418795009e02cc0638040809f2bfc03f928300ca0fec073948b06ae0674047804f107628d45198c9111ce34ac0458b2f20ce0222045c7c3011e019457985a7260a2d2404485e925410226047806510b63ad41da8a3f19d21fac0ba8040809f002c0328af316be2ccc8158b41169a169c4df8d2d12d6574c2f785ed0f021d346448efd009e362a03fc00b00ca0fec073948b06ae023c32e8f4315fa20ec5198d2b2fed01f61d5851f076501ee171818f094a1b646744079845e08f4a454073801a0ffc2bd8e0b08461c5c0f092cb29160c6c6a4406d80161f0c5b5834f06aa0d5c89d4059801622341ce889280a709cc1fb82e48093006c39c837300ca15942ec960301221b8c36d84b5029a142403d8658808f16242c5806b24ad006600596d48023174c6c4400faf6a0d52005c05915aa002c09d801100f22af40078047041e2a8c5788c3700e62fa4534809900922bb400c8aef181a0d6c580806515e622549828aff006626fa00cc0990fea2f0c036861f076e0ee400c81ac8093012457d813b0a9611ec0078af100e629a403c8abd013200440058c371546016456a835b16020194579808d00a64c144e18d2d1cfe287c4f28d3d2f721d6c30587c32b2e21aa039c00f15e2012457d804700e62c048ad8aed01123b4c5794073808e0dfc0398aed1f4a3d1c07b407380ca2bcc02380110016014c44a8c2d2f2a033c57780dd15ee1dbc63c40538276003c0248afb0a96002c61b80111546016456a8aff028245a2023c053002207ac03c8abd00b20044007800b29ce22540238e7f1a7a1d6c3e1823e808f01940078079001603a403e400f8022002c02c8ad5001e011c8b9400f8162003a023c00f310603340088079157a0124005804715fe225407e89e715f5003e02c9883019a2bcc007801100f2539c0058aef01ba08ca007c57100e601fc0328079157a00445518aef150e003c57f88950d52033c57b876f18ed01ce024807f10ea25c40088aff00e62a8a03fc57100f20164005801115aa45cca9680cd00fe038c23f407f809201640088afb00f22c0481294e70276033457986630f961b9ca7840798022002c02c8ad500f2022c2e294cf22e6022c03f8585019a003c57f8079009200440058059112a1aa4b6e880c811701e4008881880ff2bbc2b8807980f22bbc5788079019a2bcc09d804915f635a403f8aed2356456c045407f80f2002c02c8ad5019a2bcc03f82f3009204ec04e8b01205e2bbc72e860d14b223c4373905f15e1027603c807f013a029407b94c2814b016456a8079019a2bcc03f82f3001629a457780dd15ee1b9c7a7409d80b2004404e8af70dce1ec204ecaef001e2bfc44a805915aa03340058af30276183417980fd14d22be43778f4e80ff0044551407980222a8c0248afb00b22b5403c95af027601fc0328af3013a530c5788aed264e23d457b86e712b501fe03c95af00fe0224579409d8276002c02c8ad500ca2bcc44a8aff186e18440199580811b016456a806515e622548b58afe80f301e4846808b8022002c02c8ad51546040c57f889522e501e6024801100b22b5400e863d15462a1c57d82f302062bfc02980b9112a05dc57b86e7230a072441990f518f638f2029c01100160164b8d4049818a2bfc0be801180220df402480c51f1a2bfc0298046809300441be8079057201245e781568093004403c915b06fa0ae4a3a8049213a04ec005805915aa03345798aef001e2bfc44a8b010cc62e1c55e8235026a454c0f68a59183a34b4047916f15e101e609d8053019a) (ReplayFast.packedGroup 6 0xd5c01e8df10ba604d203bc11f206a043c101804115460da4534813f186e0d5c03b8837146631241a7810f2a2a619a03bd035021e047c1008aa306d229a409f8c3715e22bd403b8aff106e28d40198c1f15fe32444b5803315aa4e7457981410d6d04d65778a351466317469585a508ba12bc215858901ba04ae9ce8af2823f2a8c1b48a6906ae043c81a8351027e046e0478115973a30dcbfb4077821e0da453480a9007a0d5c03b9515069d01de087836914d202a42d08c3715ea00ec81a8357160236bc57680c50ba62bbc03b8af70dce20dc76d8a3514662bcc83e8c4915aa38ac08a8af880ef1614671872d15ea16847158af91756477c0ea80771fba111c3e196e126c62bca03bc72d175607548ef87a90152188c0c68077234203cc9d0957702a221c203bc44500ee3e6a062c7391f16006c08d8af5027e2bc47618c37106e28cc51e8d2b13d2031429e855b0d7201040c180a92f5a3b1c0c040c580361ce406284b3007a11747588df082371ce47c5801b012215947f188a5008214dc29a882521a63e8c36d87991af904563cc984500820fe41a740498e723e2c44f80488017002c31c410f80165ba2082c00b0ccd040e0059178800b002c00240ff80165b4207ec00b1d1503e6005987481ef002cac340f58016444a079c00b0bbd03c6005838481db002c1c340eb801622a2074c00b1531039e00588ae81c7002c5af40df80162b3a06bc00b115503560058b6a81a7002c45840d180162c42067c00b166503360058ab48197002c53d40c980161d1205bc00b0e7d02960058742813b17b42f9816529e9014e779805280f728d47c895d280a72d3c59a8b9d26490066005805300322bf2029c7991c32225ca1a8053044a1f940a983d705323f6a029c799112e1f94436938b246e13fc3b2401980f6019457980a501922bdc57f814100320c14373809d00a62bc485088371b7e0c2c06589ee80a71f9494185491e860ed402990351929027600586e7157a4e0c77c40198192006403d8af7014a1f940328aff0282364c0328af307122bfc0a080b70ede027205bcc37106e28d46618c912ba63bf405b885a81971e347c840c980322bd205bc78d2ab5029603d80190ffa019457a814115fe2bdc0cf86e715aa2bd40328af310ea1d1c05b8aef014a20e464a8e9d146a28ec51983bf077a1e344b58c8917aa249c6e283010726285445985f3082e12fc30040c7946634ac9938e40816f1b9c41b8d4b078a428451a843b08660e441c9838b129e567a052c357157a0294534836906d636fc5518a87076a618c19281d3168902966df83b5248e6142036cad505f2428200cc00b00f61f94036889f1372006411b8e9b15fa2b5457b8abd15e20be43738c89014a28d4576856518ea4c5a00cc00b15fa52dc5f28ad50fca01ec036889f07c252dc5f280b71372159455e82f915ee1b9c644895f146a00642ec80c51b9a2cfa062c739279102e639c801b0bb24f1205bc9b9011a2af456a8af115ee0be457680a58dce2e1423380a48163119c20040a599120cc2044c00b06c62bf203dc089113e1f943cb807b2c2215743b280650ac65232044c0a5016202f4112807b0fca1e5ca37808d01121d9425b806515e61ff405b83fb07462de446c8cc7107628d44b585ed05b21bd481f40b780160294058807b0fca1e5ca37876501fe022405b91df0e2e1cac39680212f9a0eb418d83cb0642497c32785de816f1f943cb876500ca4d7429895dc81631f943cb80a528de23643f287970eca0294112807b28de03fc13980650ca202c444983ff074601040cc84d7099a015c0aa8420816302941128065198e02343f287970eca12dc579865d0bda35644e640af95da2bd49938af0814b1f943cb876500f60194052872b0e2613c48ef40a58fca1e5c3b280892a06023425b807b2c22225c61b806515e620dc51a8a3312d634ac2f6806515e6419cbef86111b522c22044c7970fca022404ed46f16fd02263f2808911265ca43cb876500f64d5438987170e5615c4b9340898f2e1f943bc8897011a1d940328af30e8e197434e935d01121cac8ef4089896e1ff441b8a35147a32444b589e915fe1be403e8dbf10ae17c457a8291025e1acc5768545270d01f63088af480f71e5cbd1406d913e28b202ec3fb00ca017401d806d06aa504416483ab014a0eca036c05d007e0fec032843704de2dfc02e804f00ca00fc1fd8437059a4a0c6fc82370592522c1ab826f15e6236404e405d80160fec05883ad076a0174032806d00f601f412880e7009e02bc5b58b571e462a6404488590f86292c94189f11e86308cbf38ef0815f01941fd805d00da039ca4580b1075a0ed41ab804f015d02c603283fb00ba01b4073948b06ae01ec03e82510366023c0ba8e93288e00b40a1974101624a0c32e8f430b06023441c8e411c8628ca058c00b009e1f0c3f58caf15fa427441c8a3511ce1d5c54a8b5324da2ac203ec065016233a403e8e9281630feca33837326e64a0c3e1835700ca01ec128804f076a0224057c94715fd02260058b6b16be559c5ab407d80160feca33837326e61e54941806501ce01ec0d9817504c25ab40a394470b661fac17188b080db1b54044833c80bb0fec032835500fa080436a806d0e1e017406a812280db0fec027834f06da0d5410080b104624fdc11b806d2afa)))) (q (q (ReplayFast.packedGroup 6 0x2cd4596877b0efa58141878e19162e08ec32e83cd106e352c0d48ada80a72bdc5b8909d2656061c1018b6100ba2d3c0298b250c1a4cac5b88b4f0cbe01745748b610efa1dec41b8d4b035328d421981a880a74cac7d88e51010a0a8c0dc953900a6595c2e9956c84074cac3b79605061e225c70b865d0412182c1018b1f15b22c6c3be8837214228d417f830112d617b48e58d8a84071dbc70b8e19061e054c92888970c1619740dd81a1106d0746234843319b906a64b58c890bde0bfc08041a186de28d45198c5d1a56162c2d3805f011e5d841a880ef045a3c020c3ca6915ea20dc51e89e9146634ac51d8bd5146a1ff49959305264a024c57c877b0efa197c0c38dc5264e11ac2348a271c4e1f6445981a92615066e0d08afa801315c452996dd265607443f789fd110a4c6470580b3069e0db47808207088600340da876b044a00b40cd80090d0d07467a1889325065454ae88b7f0eca4d5413584cd00625d9c8ff41b7ab4206da0e0cc0700b60d420b4c46d131a264445b81f71185059e44b86fd061d055e37787d7187905460b38157288904de5bf856117ca3e0209aca3504ba28ca08dc7110e2e1ccc4e440c5a7c220da060ca330de234ac60b8c0a813f027c1b04049946a0a943bf95d2802b20142798808800f521c1679364800b2a8c087903506d229a408d8077021e40d4551836914d200141ab85a1002a2bb439c801b0bb215949e280c500922c0453492130a5e14dc00340a18326070436e400794d217640038837147628cc5ea8d2b1c2216a457c808f0932064c809401580ee043c81a8aa306d229a4002800701ea0052048c193199a21aa00ac7fd0d5a20dc51d8a3313322f546248d2b002a2c046d48de9258205a49e38492802b006411b95ac800f117409f92132ed50016551836914d240d4087800515da001c233811a800f2a8c1b48a69206a043c08d8357154601dc0878b73206a03d41b4800515da001c1558afb026e20dc5198d2b1b5e37a432e816908b2125c580400795f629a409f8af126d620dc57c8a35147628cc50f899917aa31246958daf1bd2028402080070cf619c49a0400782d2253c534800711a2005424380911a3e1c9c37981ed278657c415d887b160102860478169129e144400388d1002a121c242842b0122347c67787270de62bdc0f693c306a60abc15d880510f61dbc58087ef291651ca048c1690cba1f0c3e587cf0ffe2c041fa8f1f250605040258920800f023c47f88e501421f3c17b804b0e4e07b415a82bb06a60e8443d8ad507f62c02002caa306d229a481a810f00ee0d5c00380050236176400d80910082054421580c1089e2bbc725856b1abd030609a80c1160104d657d8af72c0604d43e187ef27ea2be20a8c5a10ab212b425a853708de403c399813595ee1b9c57d80c116024a0c0a08ad515fe43c43c18a4528ed030657b8afb173633c2003c10f00ee2a8c1b48a690bb20d5c81a801b01222bec22e800702a2092c2568a5f0ab201041018135018225ec58098110c8a23642cf81d12b75092e003844f15ee10ac3738aa327e60c1c8504007821e40d403b8aa306d229a422e813f15e211a42ec801b15f62bbc41b8a351476317450f80070dce1c6c3798af70e66297c259842b0a7a16246af8803051613e45d4400795f64284087903500ee2a8c1b48a6908ba04fc41b8a3518ba333c5788aef08d217641ab801b012211ec17b82f305ea0c1c184800715aa162c6af898b085613d421f84ad196a51642af855915fe2be4abb804104e6264a0bec65f02f9009e011802681c30384ac6423f90622a3a113c669044d08f62338dec846b00bc8f041a78ee6069a015c02b2c7108ce2f386aa8463179c32c422f8bce194a004c5e7001108ae2f386d8824f179c09341238bce048a114c5e70b0508962f384dc8447179c2714213adda2bca108c64115e5045e08b8af2823b047457941eb899e2bca0f4c63f15e5079e3448af283cb1a1457941c18c6e2bca0d6c63515e506ae3198af2833f1364579419989962bca0c7c4db15e506362698af282ff15e4579417d8c1a1e4206acc172ac1014e02980d482f30d7413340e181c24fe20bbc6170a3905b61698d9680cb0194302416589ee103a0afc36f16cd0576282850c82b34e4418b41578ba6149a0aac5cb0c8505462e5919282930de40d541438f463bea0a0c899104104ee44b86c281d340d407440c1821e40d4551807704060d5ca458a5315aa2bfc0608d5a800b043c81a8aa306d229a409f8af10406006c1ab95cd160242ac1a683e1058a332412680050e662bcc6318af6826f15dc57c413595f215dc087903515460da4534813f15e22be4377820305560cb41ab8837146604d4580948b0bf104d6624846b0dde387487b867d21e2349208dc13f15e101de551807715da0da45349035021e04fc08d411f8c122bca08dc837146634ac5788c371b5101de551836914d240d40878357027e006c5788c3700ee001439c873315e62bec57b8837146a28cc51e8ccf18ba34ac4f4961b0b4e023c08d85d31b21046e57a8aef01ba176a03bd035021e2a8c1b48a69027e046c5519035021e0da4534813f186e2bc400d8af506ae01dc01e8df10ba62bbc08f88372f562c040328af301ba252208fc077154640d4087811f0402156c1b48a69027e2bc400d8c37106e) (ReplayFast.packedGroup 6 0x28cc695828b1ca20dbc077808f1c824c1457a40ef869e0d44201943f032e08b4077428b811a03e411a92370c9a23e404d81fd032a5814c4181c1107e28f44f48a331a562e7c51d8a1f146a25ac99580bd09ca0f3456a8af115da2bec57a8c37157a4c942a591cb1a2a0be420e84631d7e41747e3828a83830cec8ee4195846a48dc326808d0136620c0fe8af115da065461b8dae832b023407c8235246e193404d988315e207f447c883f1466312458091c5067637d4a97415596b62b4c575854716c5026e2b88235032a05540e09605265648dc47c84e5079a023407c858515ee29a457a8ad515e230dc57d883b147628cc51e892717aa34ac4f49325260a4c843738671264e11a416587870135070691b864d07aa22648ee81410a0e15c48bf86c70dc21a44349951528125f9a0aac23511f20f3404680f902aa15c48e28af7160229a457a8ad515e230dc41d953d07d60fa451a8a33124e32b44b58d2b17164c949828093012e45c420b8d6b072e17d20aac195046a48dc32683710ae2112c2e5815511b2167c2ba95d90f4a0c740e081b505f50dc6aec823511f20f3404680f90ae220fc5198c491a56471457b8aed160229a457d8ad515e24f3490a93131f7a249c22f809686bb572c5b4432796d24c24598411182222af20cac327032a02342b88370864f0654b028235246e19341ea808d01f222648ee8bc90a0e05548bf85bb2e1506560ca8235079a02348e28b01204a5b2c5198c4919062bd20cac235032a39bc1e6808d01f24094111cafb189e2c020cac0f9011a08d41e6832682ab48dc32683d50896172c2af88d9238a45fc00688650a1e088c298803d032a055211ac59904690b6e55e883f146634ac16d4343802e27f48bb4235846a023443891b923921dbc043834306510bbe0dc870715ed08d6177835d2c0a23e41b98599010a07f443882350f750dce2cc857110e223e41b9832115ee0d74b0293f90ede023407c88f9107e28ec50f8af5146a333c51e89e9146634ac5ea909d26561bfc5348af115f630dc08a8a87264218ec8d1936f138a0b2a190c36d06410dce1ae93f9011a0dc655e982b1a564cac16dc2db15e90dae9b188790cc62caa1aec571011a03e41ae8b012e0e20ea1aec08d01f24714aec835c86cb28cc624835b16010bbe2cc82ee86c70ffc0914327a04a5f0a177c32727f24cac17791c910e21dbc5e4808d01f2620c41f8a35147628cc6678bd51a562364720853f036606e41b089ef06bd0d8658482a7168d0d7e585932716590c9e17791c910e21e643b791b9010e023419481b9238a39044f78b0b16b63b4c5aa42ef864e21c4b0288f927f2023407c876f107e28ec5ea82ef15f22bb43358afa85df0bbc5a48b0916963a4423e869a86bb2c04638835b95f22bc49968afa86770214198c5cf0632167a193c08d01f223e457b8b0115f221bc43886e90ede20e451a8a33199e312438081b90ae22bc419388a515f64cb48e2432781ce55fc66641fd810a07f2004c41900110c66211936881f30d5c18c808d06760c641ab8321064e193404281fd011a03e418c8e5111f200bc1ab943f066258141acce41224a0d440478b9d0b4d07f622581fc86630c6419388f906ae3944017943f12fa03e4c41802d238a39041a8834d011e0f849a18b012a2a0cc45ca95d08663066c5fa40f9864e00bc18c83570c8a576419883cd06b2394404284750b9e0694c4181b9287e39042cf91c5069a10ac27e850b089658fc1f091dd213a2bdc38180f92a3227b21acc08d067b0c641ab833b86421cf2198d5d90c8a0c9c016808d06320d5c7d88323237206e457c873d03c24542193c08d06320d5c91b8fb1064a0c8c043803103ba1cf2190c57111b2069418dc201180d0c6604481a5062f373404640db93e2330c47880db0e010c2e37387cd18790c263318cd0860f19945c542ef96922f7c5a342ed8e5a1a5a172c18d0ed5084eb8c87b8831f045c0c790150425063e0c7876485c700cca8042e1a97a26ca139c2730fe21d9a0fdcf87196e3e1c390871f03f6118216ed41f1e7d0b660cf82d7a76a04aa16ac0370cfd0496092812a85a728cc62486630c220b72168c7cb25e1046641b945926be28d451d81c3039625ac4738a1f1dca0462167c60d27d90b36777829111b90b2e32f8a2080231ccc00d8010858b2b4402e8ae8840b0ecc08e821300824ac410282ef05a90ae62a688bb13590ade305858a856b1ccc5de8b7e855f227c44789670fd65452156cd230aca1cac9ba965e855715944158825053e1ce417442858ede4d5a137cb7f04de466c10291cd015a0a120ddc89f296e06eca8a8a50854b1a3c2d886dc85430dbc92c429391a65262142cea71e7203b213fc12300a909f60d6947084e31bbc233923084d7113491b412d8bda17bc261843f025a2622134c32506520784078426786de480c0af42658e5a2ef2131d57510da07a4abb4261856e4472126c4e5049a448a12bc60b0b11094e47c83cd064a0c8cb38820683ab06c40ea80ed0381093e99583fb11b255ec2a081b1036621c41aa83b307a202a4115424d84a255dc1d5424b86de0f6211dc7770eea3712110c897061e0884986420988925bd2103c3b11422082a101c03b041612220d4c3cd277a329cb38832506520db44be418788d212ea029cb71213a1dbc9958053165e)) (q (ReplayFast.packedGroup 6 0xa063c28805050e457a126c6ad049909c641b966b146509be1b681e10c61093e1e681a92cb646e2126c30b1381085e904880883ab10ec88c419d833a0634abb80310256045ca7941cd83c203220e0c56116fe09bc3fc946e836f334466a85212a3d0676601812a82eb1e7c07082d7031a55da05acaf9016a2c02070c1ad10e102d607080b515f6023457685a10f8e1ab40008aef15aa20dc51a8a3b1466287c5ea8c4923aa483443c97391d1a48541f0816b02ea242c5438aa31b5a4d9439e8a69032e055c4e041978cee426c0c7c619170105d60b5820f0dde397cb5a93c305fe289a05ac08d15f22c0457d80b501c200045778aed02fe001441b8a33189238d433b920d02d628ec5ea87c7071205d41968d2505765ad20bac837146a31745198c491c6a19dc906816b0f8e28ec50f91d5173e334c5518abd05e205e45e890e5171623a447288bb230e019c53e861906260a3c1448dc482ab239c50f8c49013502d657d8155160203bc3e38837146a28cc62e88e7189202d4906947107c21dbca0193bc82ab2bec0778aed106e28d4667860281ef4d940d440ef80022bba076c34d015a03b2070d64b0119035664b8865022e0eb2063c0e104f902d67a582b703c6349a04dce35241a1f1ca03816b01dd023e1409671236d0006046808f0002026c03b80b526562a8c57a80c7089e20e451a8a3b19a625ac5ea80f70f3e41cc10b919925e6046c25b8a870ece1f0c4fe87f1110a47cc7808175157a15c40aa8af1186e2b5481980d482eb0ce472040f78136000403b883914662be437785f90136000403b808f016a031c0ba8afb107228ec50f8af90f8a52b45438dad17aa1f740f689d50dde28d4473838907f6522c12680ed01ee093a063c00115ea026c05a932b00ee2bb4063883a82eb463c76087a91ea60a8c1974155ac420d5207bc76f192e1d5c0949510816b026c0008b0101ee000404787b501ce1ea457a8b01013601dc41b8a33189247141848c831f0a1f0c1f08af9204e17ecabb8451016904760dc8baa82330bd42f5411398a62caa047c08d15ee026c047810195462b54179904681ab17d42f690530c1e0402047c08d011e055446c85710226000408c80d515ed046613a800d2ae2026c1fd8923226239a44fe87ef2aee2edc0ba847908964ed41aa834f2996080407680b72131035608980011c82026c03b883b146634ac9958119264a16a456386e701a9046604d88d90002044c720857100ee20ecab88a3b17aa067457d8115023a2af2047c08d0002026c03b883b146634ac7208113265655c446c8af5260a023c51a815508f62a8c2c28afb031e04645a984d5144d046608c82f126c22be20c7d32b07f60d540da8f9907660f44387822a82ab023446c815504ea00042b8811301364cac03b8e41107228d451d8a33199e2f54695818f06be0a9c576418f84ea0d820aac08d000215c40899571013601dcb85411d8bfa359208ccacb24aa0462089cb010226026c000808d01ef449446c80771c8203dc41d917314663124695887d201a169c1f082012645044e5808001224a0e2404d808d01ef471446c819d00ee390441d8a35146625ac6248d2b195a0afc43e88791e323ef42d38b8b01ee22dc0268cd681ef000c20b903681a3034441d4061831e0474aaf400181361914000806102764fe40ac91af268e050444c8a530ae23d2401887bb029e052c6a888d9001a3d2475e85cf0b26075438a901701ee06da030c57102aa070408981cd00c1044e8e285cf114a191408985650dca064c0c88ccd046621cc01f8539055501860aa81c10b9e191446c8df5032e01820e0c155038207363d49356838302348e288d9033a026c720800514d22c0441d8a331a56312465681c10ce64c4c9b782bf012d070641d8a35199e05547378af715f20a147fd41978c8a2434794935682ab023404d91c51c822c043398e5d14b2330c002883881c72bc433997aa81c3045c64b40dfa6c62bc2068ca331a5659cc7de40cf87f20602065cc4f064d020e1b288368003191400093f9268e22642b88083199a052c06585cb2451032e3228001268e4fe42b880831e52463c737809b01a2033c06580de81a319141989346819f00042b880831cde026c322918f0566043c41d8f2d1469020e00088990c8a4d1c8d793f92656020c2e588d901c2167c006844f089648cc73f80310f7608940a586df0d2627f4a41408381060232065c0cf01a2032c04c80e315460bc413840838c8a00049a3809b27f2043c041879f176e0246a73883923ce28d2041c09b1ed9000632281c10b9e00040cb88a50aca02443724001811a15c40009391204a07047378645010631540aa4083914a1914771809b2722539c8e28e6f0b9e191414580830b3e0c646fa4083a722026ca73810f00be020c66681cd10e50a2e3038fd6800302342b88000846b043c625422d8f864a2a000cb010136043c41c8a33173e312451a8235038202f41169025201a21ec8e293090cf22b0c0008ada845b08b48e242358136043c41c8a3318922c041ad91c4845b390446c8673221907060cb93910ae20234812809b021e20ec5198c49173e1b4c5dc91c4832f02342b8809b238a2c040878195907628cc62480f9aa5e2bc2077c2611801026e07c808d046a48dc1e983d50c9a23e404d808503fa065499581c1107e) (q (ReplayFast.packedGroup 6 0x23400280db16022bc48a58afb15f22b5454388370dde34bc74c8a3b2142311433e8bd50602061a06dc7331d5a0784975814f1fbe325c2f140cd816e007403380db0f3e032c0db80e9206a03d406640db811a02dc013801d000a031e1ab83cd01aa0c94191873d0102081c0ed82031536048c06340b7811a02dc58040cb8f3e1ccc7b48162816f065406d801d01961e7c03381ad01c202dc1da9237107228d46698aa315aa407c78e87330239036e00e80cb0f3e019c0ba81b701b21f0c41c8a331892037a065c0cb22962be457d8af115aa20ec51a8a3b1466239c5ea8c49195a4cb4906912712ee1bbc61a9033072a374a065c027003a019c57c8afb15e220ec5198c49265a195406540d5879a4baa065c1ad25a647941f080d528e203841e795770abe113428781eb0332046c1024027803a019c013810f0112052418b4027804e023205bc55f089a036a013cb0118e202dc2039025003a009c0339739201a1f0c32e80cb0f3e1d9c3b280e1031a067c14c9237006204ac08d814b028a5fec0d981811756396c24d849f014102de05b8b0081b31e7c8bb87671e96046c06c91c8816f009c00e80e302e9009e00e8b0122962be457d8af1157a20ec5198c49265a5ce4013809b9e5e2a8a041cb6315a6563c5754027835a0f34063827d075a28448db87b319760a5c00684df023d007604680670106026c2d0847b00022bec013835715de2c0457b8005016e05fc85586e7003a2b5437388371d3231148508a351476148433c83010fee2f542198168816f00141ab8abd011237345038b95215602dc3738ad521225ce200ec5bf01ee040c1f08f5707ee21ec90d8a590b7227c41a5801c816f0f34a38819d0645009e57d8067013616fc2d086ad000220e451a8a3b1466333c50f8bd518922bbc5808af7016e0cb485586e719e233ac013845d03862b5490a8e5d10f61f7c32e83eb0b72270407280ad004a065c53441c3907228cc624838902fe132443d887902ab05ac2eb40b795ee2c0441c8a33189228ec5ea8a3515f62af46a6887b0dce3e4c675400f815a328c007401d8b7e03dc0aa8103290e0fdc05b801d0ff21564259410381ee040c1fb921a820703dc1fc83f70082328c2ac8473015a0d1c29d825f07b6040a04dc09b160107061498dc4833b07747a54155879a12f4c31409b811a026c8558afb15ee2bc456a8837147628cc5ea8c491a56249c90a8f190dce33bc91c83012141026e04d808c802b005410b40e5971623945d787850971026e1c4808315ee2bc441b8a3b14662f546248d2b21564d8c04d800515461b9c1f2989310f63c6407285d681b70634287409b879a06b413e809b23721d7c08b83b0813709f43d3819c8107019c00080830136023458080db15ee11ec3568aef22962be457d819b000a2a8c56a86e91c42310441c8cd1270a070c28b8a3309de10cc34c854c81b72bdc23d86ad15de452c57c8afb03362b5406d8a5914ae296c4f88cc311ce287c6f58e1b107216bc6008803100a144c12d82550a9a086c4a640db88f61ab4b9c920d242a0f841f5936501b60d5c39e825f069d026e5808083011a452c84e8af10382428456a8c4507d60bfc18083e92471020e580819b01060e2457d808d15f22bdc0028aa3013620e206dcc41270a335421d84ea8107066c033808322962bec046909d0b4211ec356800101b62c7c5a98837146a28ec6678a1f17aa1bfc4018cf1101e10ec6da854d131e26b206dcaf7079a036c9068a5913e2330c3808839037258da06dc3cd00020f849de80f704a2500450489f11986304441c81b916ed020e041819b071202345808af101b62bdc8a58837146631249b1909d15f200142128aa281b7452c84e8b5d16aa2acc697800501b62e144f78cd11412296417a81cb0cfa500413090f6813728d451d8a33199e239c7028a1f18921fcc04d408381060232047c3cd011d020e0aa808304f907ee8f78af082ab0554580408fa5c20c8c1bc808e82ab1dbc84e838915f22bec57b90a1106e45441688a35147628cc0d1828702a907068a58ce480cf019c04641b7879a51c42818532816b2dfc4388f4b0c96075c71b4067960202d40008aef15da20dc5198c49036e09c41f080672342409456a90ab10f207040bf859b019204fc534826f000a2a8c0cb82f3076e1d4a0e0ca3318922b541f58afb242a0cb400091a115da2bc4064820f092d019e05a8aed036e09c41f0879f106e28cc624817521564d8c57881c1016a2bb40db817500022bbc41b8a33189242ac43c867704e205ac3cf8a3b17aa28d46698abd07da23a40fd824d0856352c6af860b00ce51c4551424d8f3e000457791990e2206e406481e1000a29f455141b780022bbc57d88371466312451d8a1f146a317466786ad10a62bdc21c8271036e2b5490a83eb215621e4127824d03aa19dcc1a88e50502426a126cad507d620dc5198c49242a28ec5ea824c849f20dc5198c49242a10e451d8a1f146a31749e6858926c6310cc1a88e5130218bc3c29182808b34ac83f85a71a12249c02241b795ee09c41f0800115de2bec41b8a33189228ec5ea899907120a141968fd51e96093c00290ab10f206dc0b58d25057633aa142c27100022bbc57d8439106e28cc6248a3b17aa287c51a8c5d199e2af41f683ef215621e476b824d03aa19dcc1a88e51b8a) (ReplayFast.packedGroup 6 0x2bdc0128027008a00040018023112e566430580ef02ce4cac57a8af100a620dc4f782cf146628f40dc805f1a5627a4bb0848f14d1008e57b8af926562bbc41b819b0dd22bec56a87c5004501160018001079a0fec03281a8804f2bdc0018027112e01142c386e900da2af2022d599079a029c6669767028e081a013caf7008a2be456a80250002000c9958afb01de20dc51a8ccf1bba10cca2c81b90dd231740ea83cd25c22ddc02f95bd0b162b1c305861925d231aca3881c7011e2a42012c0031132207c0124023946a28cc09a8ccf18ba322449380230c32386c18080470b1606e49a98a68804b000c8ee876f2bb22264356932b000255640138ad5010605043e180bf16aa2c745a98837146a28ec4738a1f17aa427409a8c890eaa200c7488025306a0c0417f84c308fa096205fc7c326562bbc41b8a35147628cc6678c5d11ce287c49381d5017e200c57c9361242237749dd83010866130415c40bfa65631744938b5d0dd2097464480230c320c042c580471c46017c53c81b92ec1020e57b80032bb22264aac802715aa011657c85471579009e8ee889926560f344378f4b05364b1c9de83b107fe08ac13f400f8c1a009a001c08d1602003c0418747000600045778af501ba20dc013c663146a28cc51e815b18ba25ac62489e9017e16242f682bf043a104c6b8400f8002003c0418027008a031c3cc800315aa45cc3968bbd0255031e3cc858102621cac52a818d2e4e47fc88780c6804f009c0464045801e020c3cc80cd0106003c3cc80610195009e0138af7001e2c040018af5000220dc5198c490dce28ec5ea87df147a27a451a8aef065a1ff406c80d5008a367a06cc0031602459406ac17f186d03360c682d6819755dca79812a818f08440184027804e020c00782410f3201841e69471076208440f497d68107020c04640bf8c3e498a041cb01017e020c8528af8817f2c040bf8003315502de41d9789147502d651a8c8914762f54519823f25d22f4421e404598920afc6958c5d1e3245bc2d28c8920a22e2c692830105fe011478f931f1ea202fc35c408380062bd2007c08d001e000c0738b01000202d43cf8581185e21ac03b8153016e1f0c57a8aa30612020c56a83d7035e0a8c45a40b78f3e21ac61781530ece1d9414c8408816b003c00180e7160200045778af515f62bdc8558edb016a01dc5518cd1106e28ec5ea8ceb14663124373866f0cda21ec850833305760bcc69240b5a71608440f4952a801f023441b8003160228cc6248af5001e3ccc0bf40a7879a21b2041d57504c6084464b400f9602452cbf64003811a000c041800f2bb24e440808af6801f1e64452800e813710d421681c08107000c9c88af90dde576462840678232237200ec6192319003e43581ad2bb21e644529391185e21ac00e8f49001e3d2a013caf7157a22fc551401d914a50d408590e0801f0a8cae8876b14260892005cb1f0dd22c72001c08d004e007403388530006003c041800b0afe548c0538b7f016a09acac9400b80ce009c0078083000616fc04d9721160240d48a597e31072313c6688a3b07c219745ea8e911546117448585b9150a02b4005409b8106009c0078067003a11ec3568afb014e1cf4580914b0135029e1f3815f0f661134ac9409b8b4220e46278cd1146a28ec5198af902d6239c5ea8c490dde1f7c6fd8e9103da0aec46189c113222dfc2368ea70986116a041c00f004e0074033800101b6020c3cf82b481071be4580800508f62bec8a585a10d5a313c41c8cd115f205ac51d8a330dde2f54624813f0e421f7c05b88ee801f000c812808329ce003cb90809b15a65e0454e409b821e313a007c083021e000ca738067003a009c007879f0b7e00043998bbd01be2eac9628711076a3d244338c47037211147f3814b013603fc0538abd107228cc9a68c4922022ae2053cb2115661d4c53c409b8036029a041c067003a000c007902502621ccc18b8222801f000c8128083001e08d45804083a04a2c0418b8c4a801f019c00e8003204a05240448c4b0105000e013801d00ce000c3cf81b701b23fbc00796cf0ac21fe2007c0cb02ea003c7c08b7e801f55dc1e8844d063e08ac7344003803a026c0668003018e40d2001c0cd004e019c04d80031602003c41c8c4f14760f845ea926f03da03b41aa400fa2962d7454b8839147628cc5ea8c4906ba21ec0f683e1001e002a001c0cd003a009c033809b02fe11ec58083cd060a0cb41c480010006313c1f09365042a329a001d14b0b422d7454b883919a228d451d86770cf2289c5ea81892892384401c88c306062644001846c819b00740138067013605fc37c847b0002035409f80b7800a02dc5938b630d9e2ae453f86ef307a368461a8c450c2a0bd417b841104b102de2d0914b15f62bbc57c8aa314d21bbc41c8c4f307a30d451d8cd1099205ac62282f717aa10440b4409b80ce009c2df801d0136043c05b83168137033457c809b1579037e43881df0e25033603380270b7e007405b80cd15a62d8c54e86cf2d5d03368a58af9157a5abc54340b7879a0004399814903c209a4b388ca70762284414b8cbb12fe0434020824902f616e424692b1236e1c62013c08d00ce007401380cd016e037c002879f06ae036c39e83e7005a19242af844d2b26143c96584d1184a0d4c0b6876281bf))))) (q (q (q (ReplayFast.packedGroup 6 0x3a82081c0012a7504060008fe081ff000408240f7800217da07ac00117dd03be00094da81db000486640eb800230c2074c0012db1039e0008d8081cb000407540e380022d8206bc00101ad034e00080d281c300041ee40df80021f02034c06915ed036e9828d5320ee3442034caa300d201fc06d8afa80d301a400c80df16e22a8c63986e7199e32446088dd51911037e0348aa300321b9c06ec0c71079036e41c8a350f06393a06cc78f10b20a3438040d5907228cc6248a3b17aa28d406583bf16f9032e6488ee90dce1f7c9568ae521364c6a034cb0100fe2a8c03c857115e21b9c034400980124c22063c001146a28cc64490f105e20b1205fc7890c363a7205ac83b014f28d40198ad481471d9c0df882705820ba204cc8552555025e09e87011f5238b2049c239146900de00092bc802b00dc158801480f301e404640918c5211c2037c3c30c5601bc4a9407980f22bba047c3c323823252034c83714762f545198c4928aa1f7c51a8c91212a34ac66990a11c0a3c6417882f724722b942d482951e3e07241b3806880c3045c7ec8060810720dc51a8c5d285628cc6958de908ce28ec5ea8cd31922324c1b4983d012610b445980971b8a154415e407995ee2a8c03c807f80022bfa03cc837146a38143738837146a324484a8c9321420bdc92b90e327e5015e02b883680db34ac5cf8c4916a232b478c8baf171605e455e40679076015e7a28a3480a30264989401d800e3c04a434009a6423492001c4fd04490006046800300122a8c00280510032000455e8f2f15f1000600e80031d82463c0a9801900124cac000813b02ce08bc1108f4880a300240018aa3000a007437c932b0002015c356883b146a28ec5198c5d19a625ac50f8bd515de037457d95bd23ae455c2c4842b00a22af403f8af90f3e466438881b900ce0c441da806d15aa24b487883b7096e52f43798ba9232222dc8d686650175019e00e879f00060024551932b000220c41798ad507f609cc03c80670452627203fca270f8a3a4417a91ad082222cc12c823b0b2d0146000800900062a8c00280570d5a20ec51a8c5d26562bbc06e8589085628f44f48afb0a86455c85d8a331a562e7c669801d0df20bc45138af90f3e46640dc831100a601fc56a90f1297a05f437988b700a101fe41d8a3526560bc45138af9076a317451e89e9146634ac37c807f026e2bc203fc2f102fa2e12036c3fb00f23e04c4e40578012000c5518005003a00045778af511324b4cb288ad5076a20f41798a351912289c62e8cd323022be40dc805680cf2dfc2b0892300821f0c6e4931880af1e7c8cc93470856095a029c665083a1ad2028c9011716028c0b740478c8e05cc2dc401d811a0144004804700ee000c551932b0002214c41d8a351466333c62e8cd31a5603bc00e8af501ba2bdc82891870b12014c3739569174610cc57d90f11e26019c4b94053800600245518c5d2656007400c8167061e1b9c110865d19120bcc75c82f71dea18340e881f080a3002402380030002214c03b8aa326562bdc41d8a3518ba2bbc00e8cd31466075457a80dd157a56f42c482f10dce55a44ff90f112e5011e0468009000a20f400180091546011c5298159124a2b52023c00900060014023809111323792023d09d0012000c55180052656000402393911461011e84e8005107a28d45198ccf18ba009c00e8d6b09aa0bc417b925500a1009e58f8f2f1581008e3308306802f1a44b0195152bb50026046800326560004011967b002e009c00c879f0b020024114856900864b2c02381310192014c386844d246e1672029c92d221e10a413b805b0ece22141aa4047879a01946a440439d5a07840458056804f20dc0018023008659ec9958a3518ba03bc57a860d0b16009c2c4404586da0f62021c837147a27a45198d2b146a25ac62e80ef0006008c00b8043065a59ec99580450c1a162c0478ad48087000cb3d8001079a0fec032913119d201fc1298443041623341648df90c4a0d5200bc00300464cac0778017008a18341678d4b004f017c215804716fd005e001932b01de008c013879f2cf6005c41b8a3512d62bd43068d4b085624b425b947915e1005e001932b01de008c013879f2cf60c141c483cd28e209cc1a1801716f2167430589fd008220ec0ed8e490eca135c2668a350086017c25b803112d609a409480bd00e223dc48992aa804f20dc0138a3515f2189c55e4027800603bc0138023079a3b045bc883b1c9228ec02f8bd525c207845f94047a8325a64ac940458006008cb3d8af4804b058401240278006008cb3d8026804b1bbc05a402380a60114012800300464cac02380ef106e28d462e858b00be01b4b6e800910ca218c3d38b95064a0ca4b2d836d287e524c98c81270b2101b603680ef00064cac023802300a6009441b8a3518ba162c51e89e9146634ac4b58045065a15a4041808f986e2bc408a86b50bde123c68d4083946a31742c58a3d13d228cc6958adb0cbe354c24781830342299a036c02515e9014e57b811115ee008c00183cd004a4cac0778af5059e017c97081b900a627bc3b7813680a70f34077802515ea000c011801926562bec167805f064a0d5c0238837147a27a42a18a331a5628ec5ea8abd05b630dc57880bd0d6a145409985fd1d7d011e0018025004f4cac00080dc8047) (ReplayFast.packedGroup 6 0x590cbf6876f0f861f5457c8d1d0ece1d9405196110e56540a049c83b1466312451d89990d5a2b54a6f8af1150e29a45768cc1014e119c92e408f800a11443d089de80f35c9c46b845280ef1f2ca0d403380fe2c0457b80330dce20e451a8a3b1466333c6488bd51892036403b8ad515e2029c1d2833515dd01de56a80d5238901be373950680d318ac949404f801e4b741c792da806701fc57b8b0115aa03540bf402b800a0074728401195ee2b5458083af15e9003e1828005811a0014087804f15464cac007807f15f62af441c82f1017e28d40478c9123f62374008809315dd00462b8804f154601fc0078afb000a043c41c8a35192247ec5198b9f14762f546698abd05e2023c99594bd017e01a437c8af1016a027c5768a87012a00445344005811a013c551800500d24cac007807f15f620e405f8a35192200cc8fd8c9b15aa23740158aef02024b74724830d012500ae02e83fb265615d446c89231f0239a43f780f7028a0894015404f811a2c0403c810f00ee1ab40078aa300fe054c0a08abd21562bbc04c883905e20ce45a8806f009d0266087800f157a42ac57782e30236037203ccb0100fe00140a9832d1546032c41c8aa3028201dc3568c4f146a00cc6488c5d00f21be4577809903de031a065c15300ee05040688839001e28d464891fb1466312451d8bd51192287c485832d0d5a2a1c577942d0196038c0bf40d1907205040a98077065a1ab409f8c4f146a32448fd8a33189228ec5ea8a1f00662bbc534942d0196034400a415380fe2a8c00781531216001403486f900ee1ab457d80992389054e2b8800500d252b405991c480ef01dc0464147a83e2af203bc14716022bc403b883b1466312457a800f1f65051e580807715ea051c184817e828f003c8554141801e2bea066c7a1019904ee1f5931a823720e42648a35146632446248b9f0196507c7338b8a82233e5442b86171635030626480bf1761027e0fa8a3514660ce46448b9f0f9a027c19f40b5970a030441e4099907228d46488c9b017e47ec5198c4914762f544648a1f12d6334c0d387cb189e132443c816b175e371447089791716244c4ce892b283e344c0fb82bb016a1c840e788310de20c4418a84c70131031e5198c490f9621e40b58a35192247ec51d8bd5143e00540658baf162e1e246608d131a4900563e5887902d625e406383f10576616400a40e392f202d204ac2f10129013e41c8a35192247ec5198c491476287c02740dd989e1f2c668816b107228d464891fb1466312451d8bd5143e1abca1680dd07da2704929804e81bb031c065d1fb0d5e50b45d740c782d625e44ec82d507e102d63e58c4f19a219e41f887d303e600547e084810e4d013e3e5941f009d029e33e83eb10f9025647088dd175e24ac04a81cf12b222ea04ac1f91f0e0cfc04a80ba80a715b40ab8052805700ac01840938c2e455c60c404f975e22e416e8808801f003c002808c8093032c1df931c804f0804123400f811a003c5518019014e003c5518019265604443fe8049016a013c0498026809301240078237018d033e5788abd15da2fc454340c780920444067800f15460064995985102a2291c063876f04ca2362063c83b148e28d451d8a33192200cc5ea8d2b19362b8c56b8adb150a2e4c23386710b4a512433a88e4814f038c37780dc80db159425880a702e2554a024c00f1546006408887fd019e20ec02480e30dde031a024c83b146a4cac37c811b0092013c03641378c222c6a036c06d1579033e03f800f1546033c9954133965e2b2c5868a95047a20f208dcb49165e184432f883b146a330c648896b2ba63bf41c685ed09da4e1a08ac0130235012651a803315be2b8c56d865f0091034630b8e6080830fe499b400f811a010408a800f160202ce0688af0801f01040078111154601fc3fe81510165045608a8aa2816f29a454380b71c9a0cb451d8a3317aa312405441318ffa02f42b8812580ae2bba05bca87157a02dc57c4115808201fc067c7fd0ae202ce41d8a3501662bba033c0bd0ae2019c57740b398ba08e496d403d807a1a3c05981bc814f1a3c2df86e2810720e474e8c95147628cc1df8bd51892537c3854041811a2c045518041014e0e2441d8a3b1466020c5ea8c49065a02a608a8af8810728d455e8af900db0bc45134041801e0444053817f238a01fc3cb82d900c22bbc036883b146a28ec5198bd5015201045768af114d2119c6568be7010502a6396812480db1e5c16c8aef00c21cac09988390262010641c8041146a3244a168a3315e22a1c55e81c500d90106968804103ce064405480ce82671cac3cb82d9017220ec098ca3518ba29a451b8dce8173159405c41158dde1f7c08a40a7814e0232094c1ed2fb5029e41c8aa3014e01fa093c22715e1030e5c993e71b89024e30b883b01263922007c08d16022bd40618aef00fe20ec5518a351922188442d8c5d167a089c5788bed0e8e003c0bf40c3811a2c04061917315aa15c441d8a33189243ac46c9125221904767c88f94823718441618f9481872c042b8883b1466312408880c321d504662d185ad175d030e39687970185014e7ca861100a6371a08ad0f71c3a05546fd411180d20232086d4bf058e2f940b980fe80030004118405d80020172027c001009d016600080588217000476541058002)) (q (ReplayFast.packedGroup 6 0x5d1c305847b00664cac30e861b0d5a014c57d8ad523fa2ebc5348839146634ac51d8a1f1c8226ac9908671017615349108af680f300141b6831a80a7001446c800d1ca23ec40d281fd19660dbc4be81b1076a037c59c95d11eb220e2023c07f000a00cc995809b15ea1844029883b146a3244b21876f008e0784b738716808f0004019932b15ea18440238053107628d4648978d2c861dbc5198b9f14762f540698a8700f25b743bc8abd0f8605cc6cd83e101fd01e6308883b14d228f44f48a331a562bc4577848f1c91014e0008033265618440298839147a27a457d97b90ae230da033c00525d6236406485e480a70014019932b0136113c41c8a3519223e543b789de808f01fc00280010066026404d8047019220e451a8a33192225ac695807b2d82590c3b7806700a6050ca98871109fa01e203dd32b0ae202ba023c00101a6026c019932b018620e451a8a33147a32444b58d2b13d2590c3b78af515f6184461f80bf2f1a011c5788c371a2201ec166919d25fd011e00285c70ef227f45bf80ab03b6564c023848b0e25019e00296430ede0dbc0338af5000a4cac3088c3f2f1a30dc1da85ed06920c8a061c005089e02142e9859f11b2277c8ac94188163015c590409b800200cc9958839146a324403e4099800a0004019932b107228d462e8c9100fa078469d96430ede02c438b407d80fa5d1a036c2df1695011641c8a35192200967da97468003000403f4023800a0de444f85650e721764909801b18ea12d420f82e72c063de46ba40178c5a0012000c0330032008c02280250002005c0888ae30dde0342000c001004600940198019008a1ab43fe932b107a28cc6958a3b17aa266457c8a8715e22bb4534944908ce19c4990925c804b00cc00c80010046011404c932b02a220f4036801702220092036c033265601b441e8a3518ba28cc6958a3b17aa324457786170b162be45438af114d2289ca248671264201ac03182ff01ed01b641e8a35146634ac51d8bd5192200cc9958ae314ce2b6c06e8a8515b21e04338932128922e64061404580664cac41c8a3519222be457a8af10b5a1bbc08e40238ae200cc000802300da00643fe932b15aa20f451a8c5d1466038c57c8aef02022bb437785a31732026c2c44023800202640198019265620e451a8a3b147a32445ea890f13d2008c029804515aa29a457a920115f22a1c0658aec808b0114002405380664cac41c8a35192228f44f48a33173e28ec5ea8ad515ea480455e8af900a62bb2011c83914762f5451a896b1922317437c80190ffa4cac23d85712c861dbc07180d515aa2bbc30b858b17324b7457a858905222be454384f702325124011812c81ab001499582ed016310aca068aee8003026401980190002046c06a813b026602f4019932b0dde034441e8a3b14662f546958af115da119c3388da9170a02c46f482bd0cea0c0478f413b800a07843968c09236238243b7928c81ab046c05e803300321ff4995857101aa0446088883c8237001401980bd01321ff499584750249030e47280c2822b11d4002410fac160012033c24b00090006002809900660064395814900ce227c0a8810f000200cc995883d004a04465128a34800317642b2889f26561a347988d3502ba0534000410f800a17642b2872b06de0ab462f937504264eb429281030dc9019e04c803300321ff49958839146a28ec5198c9112d62f546958067021e2bd457886111f2a197c9828abd15f2289c2f683370e965ad2087c0050e560dbc62f9375240614941da92dd187e236458d40678066019c99541079e8a2bba07bc8e508622e4c6ce40e380ae29b2012c02515b5032e0ab94490229014e17c8052813300cc00c8b710132032a036c68d113e01b2065c03301964caa06ec0c515b1035602b8ad88197040474e4099907228d40198019013206ec065909d19125b340028c91199e2dc45708ae31822379c0dc83b501f9032e019801916e2427404c80cb0ae2005c06895071579034655d8adb01622b5a00bc005002e0aba065c89f0aca31d4b018eb321ad031e0d28004813300cc9958b7100fa3a72012ca331a562aec0128ae2812b20f4041ca3519220442025c0d9252500ce03f8b010066012c56a8afb1da220e2019cb010096025401980828127328c66f408395aa2be40808082806700cc04a804b15f21f54184809302a22bd204ac7fd009600cc37c8747012a2b540808c951d3a20e41de83bf146a28cc66193871892076410e813b29be041c1c98c1911d1025601987971dba024e02585710165012e0258b00809b2be40d38afa8097012c0bf91c5107228d45198c9118922bbc56a833515f62bc462786af23fa32ac84d404b9602026402591c5006608b400287970eca04ac0ed95930e261cacb93404b800a05fc1968095238a1ff40198839146a28ec5198c5d1922253c4cc8c491a56026468e80a3012602f456a94df15e22bb45778cc1014e119c6f491f103de3c7c01c88e51b8a01340258943077a42841cf8eed148d026641c8a33189228ec5ea8a3511ce324462e80950d5a471404c8af923c633043ea86ef1bf643dc33e8aef20660aec461927103de269c38584c50ea9028e002872b0f2e1c4c0ed812a813320e451d8a3317aa31248f18b8915f102565808033238a035c0bf8005107628d45198c911892) (q (ReplayFast.packedGroup 6 0x6c1738a07006205fc0308039017101d60078b7124ee20dc51a8c912f7604f451d8bd5199e4274b4a80750122388c06c8db9306e2c340d18a26808f009c023404f8256008e0028061004501265b89276808f2dc441b8a35199e3244bdd965d0aae011c077403d800a074c14e4011802220dc51a8c91004e2dc4b7f4027800a0004030812b004709d4a7993b10f360b92008c005034a2bba003cc5d1922013a000c00500020d5c011873d0112001c0f08ead25d603b40a780e1053e009c021400780fe2bdc008803d15f61e0c003403d800a0004011833c800f001c015932a8023001c00c8b7115ee0004003801915f21ba41ab801080470014000807b15f601241ab800700464cac03f8aef0c2e36fc062803d076a1dcc0f181db0a4a2a6c3df8af880f7001c3fe8049265601fc033caef017a015a024c0010092373408a8022809301fc00280231a760784577803d800a001c995861700020d5c6df8837076a28d41958c5d07e500960c280048047001c995807f004a008c57786172469008e0028023004a00046e6807f000e0d5c0428e511f6227740eb943f02060384ae68b392e3200f42e7807b2c06361201ec0072656357403e4025804a2bbc0038019020a01fc062932a804b00140008023000e00640828dcd00fe51b47d8402380fe008c06380248047008c03f80070032031c033402380fe001c995802315f62bdc3c180c7005735747ad4023800e00640118007265601fc5b88d5d05d5009641b8a351922001c012932a803f2dc400bc083106d004600292772882388a003c01115de005c57d807f1602001c57888371d3228d4519867d0cf6324462483fd15a9001e000801f00fe373439e8357000e00aa008c0050002007c39e8357010a34fc0028001003e1cf46e68e511f62040c03f803d00f6004201ec0050002007c6e6873d1f62394415180e10296040c042807f002e03941ab85d31d4a167c24e86e50021007e002800106ae01240448b01011600f40f08ead25d603a40a780e1276e0a7c04c801f08a6091441b8c810251026600280010092022410f803c81170014000804901120d5c01e81e11d5a087c97580ed0892021c00f96f516520382024c0491602005c57d87cb2af1012600280c7007a07840a492eb01da03a438b808b08a500f600b8036807306ac0f28199023d005e0008357002e37340878240802f00041ab809900921cf4580800715e2005c03f8001106e28cc6248cc11a5628ec5ea8999146a253c6488c5d0e7a00f405e86ad065a1ff456a8aef150e537c053805703de00e446f8b8b1286246404d8aed08ce37a4a158a171e3e470c5d7821906020ef439288591dda0e7a04dc0050e5615942ec8c5f01464dd48f180310cba028201ec837146a28cc6248cc11922317456a8af715de3ba4a6f80a7255a5c8a00bc005010a3ec472885cf08ea277407482a3020606c4018807b238a064c2b2834d0dba005c79a4007800a00740039365015a170cbb083232436102c0b897ad0b720204074803d0922039c152404980fe026c0248b0100020d5c41b8a35147628cc5ea8c49021e31746488ad515ee2bc45778ee9014e07bc1d2404980020d5c0878b01009205fa04dc0051602345c8e28049906e28d451d8a3319222f546248ad500922bda04cc07f01322c04015801115e220dc57a822715dd0046000873d022a0042015c00500021cf41ab802b003a05fc01983c08133026403f406780ce356a04cc0051a2e004203cc837146634ac02b8b1718a62c0a03acfad012d01be002808528322362035c61710aa5cb2033cb71199e2be45768af7008f0424577403f86420012019c617026d005e01f803b0465004e002953503fa00c2000c07f000a000400b8839146a324462e804700664cac00986170b12215c215876f0e2e07343884063800a04fc0648266802f000402380332656005c57d883b146a3174648896b0026185c724858925ba1abcbc68a6910ae01ac031842b0ede0a4446088dd125a246460c84b72b7e0e4c04e401380262bba00bc0050002011c0098033265602f40a48017107228d462e8c9100a6019c5788ad5150e2af417c809e80cf0014995836f15de4b741da88bc80a73d145904017800a011c23d80010df2004c019932b002e2bec41c8a3518ba324456a91fd15de185c35792dd066a2af41da802905f22a9c4c5805f05c1011e0098001006601149954013800200cc995806f00262bec2b88ad515da2af457882f90169004e002800100de20e451e890f146634ac51d8999146a324402980470d5a00cc9958475013202fc2b8809b00f2004c000806f00a63a7464a876f076a019a009d1fd0b0a4cac30e8baf11ba247c47d800f14d22bb45438af100264c840c5807480f300140f08ead00f203b4104409b800a2b5c5338adb08ce23640ed807901922a1413d871480df014c000804700664cac2278099107228d4648809b00de2b5204dc0050c1654d4887978c80df00142e5844f0b3e277c043876f249a3a7457c861d0f8a1bbc09a405380de014c019932b000220e451a8c912e8e187430d860b008e01ec04c8ad523fa3714534932b0ae22bdc5198d2b14762f5450f8783101e3b946a78af08133000457d407b800a173c0428fb10b3e03a4211845480a7014c037caf715aa01bc55e4053808e000441c8a351922) (ReplayFast.packedGroup 6 0x1040128005001620dc00b8a35146628f40368c9112d634ac4f48082804b0084020800526562c04012931700722bba012d32b003600145808001009601e406f80cf076a49dc41b812b0ede28cc38b962f09fa4ed2010c041000a002c06980bd000200f45808837146628f462489e915ea009401080b106d61ffca4a402180820084012c837146a324405540218016001402080750002034c01e801b01c60094045802d088e113401080f30192497c05680b8815737cc577408b800a002c00080d3007a006c3b780f7025500f61fd8795261a02a4b1140258082002c00080e70156038c03c8025076a03ac93b876f0ee61c5c8d98447007a02e2020c0050082031c6e691c50116030c0578a9101fa2b1a057c83b146a3244042861110b60ed406888d88117001402080c71b9a20ec51991c5147a27a46958a3512d6324457a8083801600041c4861102163e5468880db10b6197c0978919052217b427688c08083000403a80bb01960ed404580c7238a020ca1f948b0081020e00080cb01060ed400580c3019232a4057404180164d3c07a4005808200146e6857102fe00cc0008389107602545778c95146a0a4462e858b0b12007609c84f7014900162b8817f0066010400e800b000201d41ec90cf01d2001458083e10192024435f83b522965132020c571003a007e00580010096037c03c80d7019e0ed405092771b7e1dbc07587170ee65c9c22391b3276a02e200ec00b01a600042b880110036043400f401b801648fa008c00b265648fa005c07f0016000411b80010016006402e80110036373499587fd017a20ec51a81070022030c000801b0016006402e8dcd008220ec5198d2b2656007407d8a9101fb2cac5f88b0881f7002c99580010032017402080110036373441d8a3512d63244308885b076a038410380fb0e9d007655f8ac7264e2b0a002c01d0009010e021800481ef564c00240ef9a460012076c9df000903a6133800481cf4bac00240e584d20012071c2a1000901ce039800481c351ac00240df8a9e0012032c06500090376254800481af052400240d59a760012068d4190009033e92c800481973ec400240bf9452001205dce51000902e686d8004816b4dc400240af993a0012056d6c10009003e007983681573ab400240a99c160012053cdb1000902960079292814351ec002409fae82001204ec0fd0009026ea5080048133003caad4097a7620012049d3b30009021e0438004810b0214002409186460012038c00f00e1022e1e4800481070f2c002408183c6001203ec1db000901e60f0800480eb0dbc002404b86f20012020c00b02624caa008c00b000208dc03f8005001600645b8800100ba4cac00f80111b9a20e474e8a47146a18441da8ccf168e3c54a354011800a51b42ff400b80fe2c0402580110002002c00d87fd0082373441c8a3b14662f5462480670ae2018409991e30ce6535a030c005006a36c446c4041800a012c00880010016006c3fe80bd06de0a8423a87ab00f2057c00e9487219e01041919861036a0f841da95d100c2295c6488069a5ba2bba030c0572ef9012e008800b003605fc0678049800a20dc5198c4914762f54000832d05420334023c001071202a200dc00506f2043a008c00b0186000400d804f000a1cac62f9375276200c408b80812832612a005c07f008e004400587fd00ce01a2023c0050022012c0058dcd107228d46488ccf008e00040428049000a182ca9a97bb07924b1c1368532809300142e780850002167c46c842b23da108c9b493b527dd002e025804700221ff400580670047001400080850b9e39447d8897d05460ed49d895350b3e47b4285876b0091002e008804b008e008c41b8a351922333c356800100c2013c5b88859027a002c3148af7001e00041c483e30aa9018641b8a35192201d4000404b80221ff405e804b00fa020c030847b1b9a20e40808a351466330c74e8c4915ee373464a896b18ba1e34007829100020e245778abd252616dc10e8cc5027204bc33c858f0be605945c54083802201f40258b011b9a20e45198c49000223647208673024101f602580470ffa0004009806680f700141b79487219e02b40208092802700147288fb105460f2c00940699b9a20ec51a8c91000201d40078dcd107628d46678c9100020e240278af716e242745778fa924ee0364034404ba38a011c41b8a35192200040258075809e5eea025c837146a333c3568001009e2dc493b813d001618a457b800f16e249dc84e8837146a333c64880010712012a023c7fd017a011c092801100ea01ec41b807d153a2c54569823d0ae22cda03ec005002201d4052804700f6373441b8a331a56035c0008aed00fa32541da946b12fa0eac2069031052e37f203ec6113106044a03dc005010a0dbc72889dd03620d62023c075238a011a011c005010a00041b78fb113ba0ed4011804880eb2c04008807500f6373405e883905a62bd203dc7fd00ce00140008fb1076a4ec4c4b81fc80eb471441b8aef02fe00e60938af4802301fc01c801080c3015c5934039800a069400dc7fd00cd004603f8011003600e4580400b963a002c04b4039800a000402781a50d5a083c0bf807480370004008803916022dc484e8739003617642b284b50856484c22e8837146a333c37f9045188900e6002873906f2)))) (q (q (ReplayFast.packedGroup 5 0x2600780050e7a2bdc41e8a35199e324484e8b7100020e2474e927701b23ea409e80a4800f00dc0058011004e00140008389106e001c51d8a3314da2c9c58e8fad162e2f546248d2b3126515402880088023002c009817e801f00449958007001e2bba008c017001e00445774017806e003c0138013800e2bba008d09d16e200041c4883724ee28d46678c9111ce5eec31586290021001e41b8a351922185c00388568023029406c828316b62d4c8229400800f185c0008389106e36fc6a58a35052213dc003400f80160044107803f15ee0014b658a35199e02245198c910dce4cac74e861d0c361c0406c800f034635aa008d4d516e2002c00c8afa801747142b88837147628cc5ea8c491a5600145808a6915e20144002800107122c045348af715e20874a2a8008800b01fc0028aef0016005c062400ba6562c0400580050022008c98b8039150e373451d8a1f003e42ac8ec40118022005c03a9277076a024403e812a80230014011801700160004008801b00260404010401380ea01741fd834f015227f44918059184a4b440328145024500160118017000a000404285cf002604546e68e9d0c1601bc2cf8451012d004e00285cf010a008c00b80130042373430588390b3e28d42158c9110b20ed417780e08047005c063802b002200b400bc0250052008c6e69317146a25ac01e806702021dcc3c4878b192a005c0148aee807b00a40128023262e373499580390f162a1c580801f803e28d462e8a33189232440058e5d007a2bc40f7867d028e0bf201ecac1162e3ebc19c403980162bea011c029004a1dbc00f800100ea008c01c805d291608a496540399602019c00f81fa8047000401180e300164cac06680492e2500a60128023003e000408a80c31b9a00a43b98061026500a600f800b152e2b345988bf1161d0096011876f003e002c000804b01aa01e406b80cf01421c5c02f842b088e5c9c41b80b9146a28ec9da8c5d17aa1634475402380165cfa009c0050002004c011401f8002002c00280250052007c2b880391b9a3a747da817e8073007c012802da8da037a00fc0bd0002002c0028025005205fc2b880b10f121dcc0168dcd107228d44b58101192a0a4400f402d8002002c012876f02fe15c405e804b00f2037c06b80cf01420ed405887170ee6111cb9380b9276a502c58f402980f6018a012c029004a15c401540298ae2009400580bd29aa02c2012c00b265600da010cdcd1d39001600580bd008200840128033000a373498b8095146a32444b5805310b61e243b9878b003f2bbc00bc0bd1c9204e401488dd134e23ec0bb8070800b0014020801e800b) (q (ReplayFast.packedGroup 4 0x2c0048839146631240038001001e03e409580a704ea00d40ff800d012e1032007c00b001205fc2b88afb107228cc6248e5d0cf228ec50f8a351922001457790ab157a29a4a0d941f031e0302006c7a105c9002e580800b001a20e451a8c5d065a002464880010712003c30b92dd27be4b6c2c482910039003e41c8a3518ba28cc6248a3b17aa287c6488001071242ac5788afb10f65fc40f78b5100ee2ebc00a400d96022bbc004800b107228cc6248af115f64cfc8e2400b96020024003804d00070014000857100061e845bf80970136029c1a28f80801300240058b01003620e2005c00f0013003401087fd000e002c00480a2804300343fe800902fd006e5198c4914762f5451a8af928762af43778f931bf50036006801b15dd007e01780810125006e003800100222c040028001071202da008c0790e5a03bc68687b9010e027a007c32d160220e45198c4914762f54023400d95de0d0400387971dba002e0008b010166013a001c17f16fe158400680f700064ed2004c839146a324462e80010712185c96e80571d3a16245cc84f70131001e03f80090016001c995800f000a004439e804480230004003800f106e28d46678c91002221641da80170372083200bc09d00270fec7c088d880232bdcb13800b800e00640044007800e) (ReplayFast.packedGroup 3 0x28d46488011002652b4b844011876a21643b780dc801b00040038011001a004e00080070012017400280f1003e4cac072809d010e01f4009820706c60152009d32b07560eb413c80550076048a006c0070002025c22887ab01d9002e0048007000a0004005801301ca021c04780bf249a00c4040826d003e0aa412180168017023c04b400980fe002c004800d000d003e0198dbe801b001439e835700f202d2005c00906ae001c00280010e7a022403c80e701260ed42288fbb24ed0026004800b009a002c004883914762f5450f8a3511ce324400083892e262d8c5b486cf1d3a21643ee94012002506cc4d400b9602))) (q (ReplayFast.packedGroup 2 0x2c004932b000e001400196cb146a3174006801381ca017c008d2db15dd0036004800500065b2c51a8c9100164cac1da80688007002c004932b000e00140008003045200343d0809701ce3524b8a9130801b0fec00c827300864b2c02c835513fa01cc02d400b80160034000800900ba15c400380052d96) (q (ReplayFast.packedGroup 1 0x1c072805f18ba0042007c85b00d62162006c00500020024001805d0112002c9958007107a28d462e80130012002c00083b5046e0024007932a8007) (ReplayFast.packedGroup 0 0x46807f00020024995800b0006003402e80052d9628d4648800f076a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h44 h51 h52 h58 h59 h61 h64 h96 h105 h115 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z3791,Z926,Z926⟩,Z1578,(R u105 Z2313 105)⟩,⟨⟨Z459,(R (R Z3237 u59 59) u61 61),Z459,Z459⟩,⟨(R u6 Z1063 6),Z4032,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1806,Z2406⟩,⟨⟨Z590,Z3424,Z590,Z590⟩,⟨(R u57 Z1235 57),(R (R Z4101 u32 32) u96 96),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1941 70),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z735,Z3620,Z735,Z735⟩,(R Z1422 u96 96),(R u121 (R u105 Z2109 105) 121),Z2762⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2900,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z973 u52 52),Z3830,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1673 65),Z2341⟩,⟨⟨(R Z495 u3 3),Z3301,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u70 Z1099 70),Z4049,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1840,Z2429⟩,⟨⟨(R Z627 u69 69),Z3472,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,Z4119,Z1312,Z1312⟩,(R u7 Z1976 7),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z798 1),Z3665,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1454 u61 61),Z2170,Z2785⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3095,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z994,Z3866,Z994,Z994⟩,Z1720,Z2365⟩,⟨⟨Z529,Z3327,Z529,Z529⟩,⟨(R u71 Z1139 71),Z4066,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1866,Z2464⟩,⟨⟨(R u70 Z661 70),Z3521,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1347 u59 59),Z4137,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2017,(R Z2696 u115 115)⟩,⟨⟨Z852,Z3719,Z852,Z852⟩,Z1499,Z2255,Z2805⟩⟩,⟨⟨⟨Z424,(R (R Z3184 u58 58) u64 64),Z424,Z424⟩,⟨(R Z1027 u5 5),Z4015,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u51 Z1749 51),Z2384⟩,⟨⟨Z564,Z3378,Z564,Z564⟩,⟨(R (R Z1187 u8 8) u32 32),Z4083,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R Z1903 u69 69),Z2485⟩,⟨⟨(R u7 Z697 7),Z3575,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1384,Z4160,Z1384,Z1384⟩,Z2049,Z2736⟩,⟨⟨Z886,Z3758,Z886,Z886⟩,Z1534,Z2271,(R u51 Z2824 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2884 u52 52) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z948 u67 67) u115 115),Z3805,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,(R Z1583 u96 96),(R Z2326 u125 125)⟩,⟨⟨(R Z469 u66 66),Z3257,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u6 Z1071 6),Z4036,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1825 u44 44) u52 52),Z2412⟩,⟨⟨(R Z601 u5 5),Z3432,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1272,Z4105,Z1272,Z1272⟩,(R u70 Z1949 70),Z2579⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3635,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1428,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2767⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2908,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z978,Z3837,Z978,Z978⟩,(R u105 (R u65 Z1684 65) 105),Z2346⟩,⟨⟨Z506,(R Z3312 u96 96),Z506,Z506⟩,⟨Z1105,Z4053,Z1105,Z1105⟩,Z1844,Z2433⟩,⟨⟨Z633,Z3491,Z633,Z633⟩,⟨(R (R Z1320 u89 89) u122 122),Z4123,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1991 71),Z2684⟩,⟨⟨(R u1 Z806 1),Z3689,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1468,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2790⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z3099 u122 122) u123 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1000,Z3875,Z1000,Z1000⟩,Z1727,Z2369⟩,⟨⟨(R Z552 u44 44),Z3335,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1148 71),Z4070,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1876 u5 5),Z2469⟩,⟨⟨(R u70 Z670 70),Z3546,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1356,Z4142,Z1356,Z1356⟩,Z2025,Z2701⟩,⟨⟨Z860,Z3733,Z860,Z860⟩,Z1512,Z2259,Z2810⟩⟩,⟨⟨⟨Z433,Z3204,Z433,Z433⟩,⟨Z1035,(R (R Z4019 u32 32) u96 96),Z1035,Z1035⟩,(R u51 Z1760 51),Z2388⟩,⟨⟨Z568,Z3385,Z568,Z568⟩,⟨(R (R Z1210 u72 72) u96 96),Z4088,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u6 Z1912 6),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z704 7),Z3589,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1391,Z4164,Z1391,Z1391⟩,(R Z2060 u72 72),(R Z2750 u125 125)⟩,⟨⟨(R Z896 u66 66),Z3762,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1549,Z2278,Z2836⟩⟩⟩,⟨⟨⟨⟨Z141,Z2888,Z141,Z141⟩,⟨Z952,Z3816,Z952,Z952⟩,(R u1 Z1644 1),Z2332⟩,⟨⟨Z477,(R Z3261 u125 125),Z477,Z477⟩,⟨(R u6 Z1077 6),Z4040,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1832,Z2416⟩,⟨⟨Z610,Z3439,Z610,Z610⟩,⟨(R Z1291 u58 58),Z4110,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1958,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z772,Z3651,Z772,Z772⟩,Z1433,(R (R Z2143 u44 44) u58 58),Z2776⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z2927 57),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z982,Z3854,Z982,Z982⟩,Z1698,Z2356⟩,⟨⟨Z516,(R Z3316 u96 96),Z516,Z516⟩,⟨(R u7 Z1118 7),Z4058,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1849,Z2450⟩,⟨⟨(R u6 Z642 6),Z3506,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1330,Z4128,Z1330,Z1330⟩,(R u71 Z1999 71),Z2688⟩,⟨⟨(R u65 Z821 65),Z3707,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1479 u89 89) u125 125),(R u105 Z2198 105),Z2794⟩⟩,⟨⟨⟨(R Z391 u41 41),(R Z3104 u122 122),(R Z391 u41 41),(R Z391 u41 41)⟩,⟨Z1004,Z3879,Z1004,Z1004⟩,Z1736,Z2376⟩,⟨⟨Z556,Z3351,Z556,Z556⟩,⟨(R u71 Z1155 71),Z4075,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1884,Z2475⟩,⟨⟨(R u70 Z677 70),Z3563,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4146,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z2035 u8 8),Z2712⟩,⟨⟨Z872,Z3743,Z872,Z872⟩,Z1517,Z2263,Z2814⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z3209 u122 122) u125 125),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1043,Z4023,Z1043,Z1043⟩,Z1774,Z2393⟩,⟨⟨Z575,Z3403,Z575,Z575⟩,⟨(R u57 Z1220 57),(R (R Z4092 u32 32) u96 96),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1920 6),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 Z720 71),Z3598,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1405,(R u121 (R u105 Z2093 105) 121),Z2754⟩,⟨⟨Z903,Z3778,Z903,Z903⟩,(R Z1555 u32 32),(R Z2300 u61 61),Z2847⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2892,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z959,Z3826,Z959,Z959⟩,(R u1 Z1656 1),Z2336⟩,⟨⟨Z484,Z3293,Z484,Z484⟩,⟨(R u70 Z1091 70),Z4045,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1836,Z2422⟩,⟨⟨Z618,Z3446,Z618,Z618⟩,⟨(R Z1295 u58 58),Z4114,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1968 7),(R Z2593 u122 122)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3656,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R Z1450 u61 61),(R u105 Z2150 105),Z2781⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z990,Z3861,Z990,Z990⟩,Z1707,Z2360⟩,⟨⟨(R Z524 u67 67),Z3320,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u7 Z1126 7),Z4062,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1857,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3512,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1339,Z4132,Z1339,Z1339⟩,(R u71 Z2004 71),Z2692⟩,⟨⟨Z845,Z3713,Z845,Z845⟩,Z1487,(R Z2221 u123 123),Z2801⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1017,Z3883,Z1017,Z1017⟩,(R Z1744 u66 66),Z2380⟩,⟨⟨Z560,Z3372,Z560,Z560⟩,⟨Z1164,Z4079,Z1164,Z1164⟩,Z1892,Z2481⟩,⟨⟨(R u7 Z688 7),Z3569,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1377,Z4151,Z1377,Z1377⟩,Z2042,(R Z2725 u61 61)⟩,⟨⟨Z878,Z3752,Z878,Z878⟩,(R Z1529 u96 96),Z2267,(R u51 Z2819 51)⟩⟩,⟨⟨⟨Z450,(R (R (R Z3232 u59 59) u61 61) u64 64),Z450,Z450⟩,⟨(R Z1053 u69 69),Z4028,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1798 u67 67) u115 115),Z2398⟩,⟨⟨Z579,Z3413,Z579,Z579⟩,⟨(R u57 Z1229 57),(R (R Z4097 u32 32) u96 96),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1925 6),Z2541⟩,⟨⟨(R u71 Z727 71),Z3608,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1415,(R u121 (R u105 Z2102 105) 121),Z2758⟩,⟨⟨(R u51 Z913 51),Z3784,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1572,Z2306,(R Z2857 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2880 u52 52) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z929,Z3792,Z929,Z929⟩,Z1579,(R u105 Z2315 105)⟩,⟨⟨Z460,Z3245,Z460,Z460⟩,⟨(R u6 Z1065 6),Z4033,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1820 u44 44) u52 52),Z2409⟩,⟨⟨Z592,Z3425,Z592,Z592⟩,⟨Z1237,Z4102,Z1237,Z1237⟩,(R u70 Z1944 70),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z739,Z3629,Z739,Z739⟩,(R Z1423 u96 96),(R u105 Z2112 105),Z2764⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2902,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z975 u52 52),Z3831,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u105 (R u65 Z1675 65) 105),Z2342⟩,⟨⟨(R Z496 u3 3),Z3302,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u70 Z1100 70),(R (R Z4050 u32 32) u96 96),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1841,Z2430⟩,⟨⟨(R Z628 u69 69),Z3483,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4120,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1977 7),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u1 Z800 1),Z3666,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1456,Z2188,Z2786⟩⟩,⟨⟨⟨Z368,Z3096,Z368,Z368⟩,⟨Z995,Z3868,Z995,Z995⟩,Z1721,Z2366⟩,⟨⟨Z530,Z3328,Z530,Z530⟩,⟨(R u71 Z1142 71),Z4067,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1869,Z2466⟩,⟨⟨(R u70 Z664 70),Z3524,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1348 u59 59),Z4138,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2019,(R Z2697 u115 115)⟩,⟨⟨Z854,Z3721,Z854,Z854⟩,Z1500,Z2256,Z2806⟩⟩,⟨⟨⟨Z425,Z3198,Z425,Z425⟩,⟨Z1031,Z4016,Z1031,Z1031⟩,Z1751,Z2385⟩,⟨⟨Z565,Z3380,Z565,Z565⟩,⟨Z1193,Z4085,Z1193,Z1193⟩,(R Z1904 u69 69),Z2486⟩,⟨⟨(R u7 Z700 7),Z3577,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1385,Z4161,Z1385,Z1385⟩,Z2051,Z2742⟩,⟨⟨Z889,Z3759,Z889,Z889⟩,Z1545,Z2272,Z2830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2885 u52 52) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z949 u67 67) u115 115),Z3806,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,(R Z1584 u96 96),Z2329⟩,⟨⟨(R Z471 u66 66),(R (R Z3258 u123 123) u125 125),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u6 Z1073 6),Z4037,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1828,Z2413⟩,⟨⟨(R Z602 u5 5),Z3433,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1274,Z4106,Z1274,Z1274⟩,(R u70 Z1950 70),Z2580⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3641,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1429,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2768⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2909,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z979,Z3839,Z979,Z979⟩,Z1693,Z2348⟩,⟨⟨Z507,(R Z3313 u96 96),Z507,Z507⟩,⟨Z1110,Z4054,Z1110,Z1110⟩,Z1846,Z2434⟩,⟨⟨(R u6 Z635 6),Z3495,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1321 u122 122),Z4124,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1993 71),Z2685⟩,⟨⟨(R u1 Z809 1),Z3690,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2195 u44 44) u59 59),Z2791⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3100 u122 122) u123 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1001,Z3876,Z1001,Z1001⟩,Z1730,Z2371⟩,⟨⟨(R Z553 u44 44),Z3337,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1150 71),Z4072,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,Z2471⟩,⟨⟨(R u70 Z673 70),Z3550,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1365,Z4143,Z1365,Z1365⟩,Z2028,Z2703⟩,⟨⟨Z863,Z3735,Z863,Z863⟩,Z1513,Z2260,(R u51 Z2811 51)⟩⟩,⟨⟨⟨Z434,(R (R Z3205 u122 122) u125 125),Z434,Z434⟩,⟨Z1037,Z4020,Z1037,Z1037⟩,(R u51 Z1763 51),Z2389⟩,⟨⟨Z569,Z3386,Z569,Z569⟩,⟨(R (R Z1213 u72 72) u96 96),Z4089,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u6 Z1914 6),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z706 7),Z3591,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1395,Z4165,Z1395,Z1395⟩,(R Z2061 u72 72),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z897 u66 66),Z3763,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1550,Z2280,Z2840⟩⟩⟩,⟨⟨⟨⟨Z161,Z2889,Z161,Z161⟩,⟨Z953,Z3817,Z953,Z953⟩,(R u1 Z1647 1),Z2333⟩,⟨⟨Z478,(R (R Z3263 u123 123) u125 125),Z478,Z478⟩,⟨Z1079,Z4041,Z1079,Z1079⟩,Z1833,Z2418⟩,⟨⟨Z612,Z3441,Z612,Z612⟩,⟨(R Z1292 u58 58),Z4111,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1962 7),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z778,Z3652,Z778,Z778⟩,Z1434,(R u105 Z2145 105),Z2777⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,Z3858,Z986,Z986⟩,Z1701,Z2357⟩,⟨⟨Z519,Z3317,Z519,Z519⟩,⟨(R u7 Z1120 7),Z4059,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1850,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3508,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1333,Z4129,Z1333,Z1333⟩,(R u71 Z2000 71),Z2689⟩,⟨⟨(R u65 Z824 65),Z3708,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2200 105),Z2796⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3158,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1008,Z3880,Z1008,Z1008⟩,(R Z1741 u66 66),Z2377⟩,⟨⟨Z557,Z3352,Z557,Z557⟩,⟨(R u71 Z1156 71),Z4076,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1886,Z2477⟩,⟨⟨(R u70 Z679 70),Z3564,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1373 u123 123),Z4148,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2038,Z2713⟩,⟨⟨Z873,Z3746,Z873,Z873⟩,Z1525,Z2264,Z2815⟩⟩,⟨⟨⟨(R Z443 u2 2),(R Z3210 u122 122),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1045,Z4024,Z1045,Z1045⟩,Z1777,Z2394⟩,⟨⟨Z576,Z3408,Z576,Z576⟩,⟨(R u57 Z1223 57),(R (R Z4093 u32 32) u96 96),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1921 6),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z721 71),Z3602,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1409,(R u121 (R u105 Z2096 105) 121),Z2755⟩,⟨⟨(R u51 Z905 51),Z3780,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1558 u32 32),(R (R Z2301 u41 41) u61 61),(R Z2853 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z187,Z2896,Z187,Z187⟩,⟨Z962,Z3827,Z962,Z962⟩,(R u1 Z1659 1),Z2337⟩,⟨⟨Z487,Z3295,Z487,Z487⟩,⟨(R u70 Z1093 70),Z4046,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1837,Z2424⟩,⟨⟨Z619,Z3456,Z619,Z619⟩,⟨Z1306,Z4115,Z1306,Z1306⟩,(R u7 Z1971 7),(R u51 Z2606 51)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3658,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,(R Z1451 u61 61),(R u105 Z2152 105),Z2782⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z991,Z3862,Z991,Z991⟩,Z1710,Z2361⟩,⟨⟨(R Z526 u67 67),Z3321,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u7 Z1127 7),Z4063,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1858,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3515,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1344 u59 59),Z4133,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2005,Z2693⟩,⟨⟨Z847,Z3715,Z847,Z847⟩,Z1488,Z2250,Z2802⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1019,Z3884,Z1019,Z1019⟩,(R Z1745 u66 66),Z2381⟩,⟨⟨Z561,Z3373,Z561,Z561⟩,⟨Z1170,Z4080,Z1170,Z1170⟩,Z1895,Z2482⟩,⟨⟨(R u7 Z691 7),Z3570,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1378,Z4152,Z1378,Z1378⟩,Z2043,(R Z2726 u61 61)⟩,⟨⟨Z880,Z3754,Z880,Z880⟩,(R Z1530 u96 96),Z2268,Z2820⟩⟩,⟨⟨⟨Z451,(R (R (R Z3233 u59 59) u61 61) u64 64),Z451,Z451⟩,⟨(R Z1054 u69 69),Z4029,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1799,Z2399⟩,⟨⟨Z580,Z3415,Z580,Z580⟩,⟨(R u57 Z1231 57),(R (R Z4098 u32 32) u96 96),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1935 70),Z2547⟩,⟨⟨(R u71 Z729 71),Z3610,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1416,(R u121 (R u105 Z2104 105) 121),Z2759⟩,⟨⟨(R u51 Z916 51),Z3786,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1573,(R u105 Z2307 105),(R Z2858 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2881 u52 52) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z3801,Z935,Z935⟩,(R Z1581 u96 96),Z2317⟩,⟨⟨Z463,Z3246,Z463,Z463⟩,⟨(R u6 Z1067 6),Z4034,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1823 u44 44) u52 52),Z2410⟩,⟨⟨Z596,Z3427,Z596,Z596⟩,⟨Z1269,Z4103,Z1269,Z1269⟩,(R u70 Z1946 70),(R Z2566 u58 58)⟩,⟨⟨Z746,Z3632,Z746,Z746⟩,(R Z1426 u96 96),Z2117,Z2765⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2906,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z976 u52 52),Z3833,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1679 65),Z2343⟩,⟨⟨Z503,Z3304,Z503,Z503⟩,⟨(R u70 Z1102 70),Z4051,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1842,Z2431⟩,⟨⟨(R Z631 u69 69),Z3488,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4121,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1978 7),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z802 1),Z3668,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1457,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2787⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3097,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z998,Z3873,Z998,Z998⟩,Z1722,Z2367⟩,⟨⟨(R Z550 u44 44),Z3331,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1144 71),Z4068,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1874 u5 5),Z2467⟩,⟨⟨(R u70 Z667 70),Z3534,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1353,Z4139,Z1353,Z1353⟩,Z2022,(R Z2698 u115 115)⟩,⟨⟨Z856,Z3722,Z856,Z856⟩,(R Z1502 u32 32),Z2257,(R u51 Z2807 51)⟩⟩,⟨⟨⟨Z428,Z3199,Z428,Z428⟩,⟨Z1032,Z4017,Z1032,Z1032⟩,(R u51 Z1752 51),Z2386⟩,⟨⟨Z566,Z3382,Z566,Z566⟩,⟨Z1196,Z4086,Z1196,Z1196⟩,Z1905,Z2487⟩,⟨⟨(R u7 Z701 7),Z3578,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1389,Z4162,Z1389,Z1389⟩,Z2054,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z892 u66 66),Z3760,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1546,Z2273,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z950 u67 67) u115 115),Z3810,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,(R Z1585 u96 96),Z2330⟩,⟨⟨(R Z472 u66 66),(R (R Z3259 u123 123) u125 125),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u6 Z1074 6),Z4038,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1829,Z2414⟩,⟨⟨(R Z604 u5 5),Z3434,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1275,Z4108,Z1275,Z1275⟩,(R u70 Z1951 70),Z2583⟩,⟨⟨Z766,Z3644,Z766,Z766⟩,Z1430,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2770⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2910,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z980,Z3840,Z980,Z980⟩,Z1695,Z2351⟩,⟨⟨Z510,(R Z3314 u96 96),Z510,Z510⟩,⟨(R u7 Z1113 7),Z4055,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1847,Z2435⟩,⟨⟨(R u6 Z638 6),Z3501,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1322,Z4125,Z1322,Z1322⟩,(R u71 Z1994 71),Z2686⟩,⟨⟨(R u1 Z811 1),Z3691,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2196 u41 41) u59 59),Z2792⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z3101 u122 122) u123 123),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1002,Z3877,Z1002,Z1002⟩,Z1731,Z2372⟩,⟨⟨Z554,Z3339,Z554,Z554⟩,⟨(R u71 Z1152 71),Z4073,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1881,Z2472⟩,⟨⟨(R u70 Z674 70),Z3551,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4144,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R Z2033 u8 8),Z2706⟩,⟨⟨(R Z866 u2 2),Z3737,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1514,Z2261,(R u51 Z2812 51)⟩⟩,⟨⟨⟨Z437,(R (R Z3206 u122 122) u125 125),Z437,Z437⟩,⟨Z1039,Z4021,Z1039,Z1039⟩,(R Z1768 u3 3),Z2390⟩,⟨⟨Z570,Z3388,Z570,Z570⟩,⟨(R (R Z1214 u72 72) u96 96),(R (R Z4090 u32 32) u96 96),(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u6 Z1915 6),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z714 71),Z3593,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1403,Z4166,Z1403,Z1403⟩,(R Z2062 u72 72),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z898,Z3775,Z898,Z898⟩,Z1552,(R (R Z2297 u41 41) u61 61),Z2841⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2890,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z954,Z3818,Z954,Z954⟩,(R u1 Z1650 1),Z2334⟩,⟨⟨Z480,Z3291,Z480,Z480⟩,⟨(R u70 Z1086 70),Z4043,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1834,Z2419⟩,⟨⟨Z613,Z3443,Z613,Z613⟩,⟨(R Z1293 u58 58),Z4112,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1965 7),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3653,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1439,(R u105 Z2147 105),Z2778⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3052,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z987,Z3859,Z987,Z987⟩,Z1704,Z2358⟩,⟨⟨(R Z521 u67 67),Z3318,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u7 Z1122 7),Z4060,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1851,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3509,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1334,Z4130,Z1334,Z1334⟩,(R u71 Z2002 71),Z2690⟩,⟨⟨(R u65 Z830 65),Z3710,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1481,(R u105 Z2209 105),Z2797⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3178,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1013,Z3881,Z1013,Z1013⟩,(R Z1742 u66 66),Z2378⟩,⟨⟨Z558,Z3353,Z558,Z558⟩,⟨Z1158,(R (R Z4077 u32 32) u96 96),Z1158,Z1158⟩,Z1889,Z2479⟩,⟨⟨Z682,Z3566,Z682,Z682⟩,⟨(R (R Z1374 u89 89) u123 123),Z4149,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2039,(R Z2721 u61 61)⟩,⟨⟨Z875,Z3749,Z875,Z875⟩,Z1526,Z2265,(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3211,(R Z446 u2 2),(R Z446 u2 2)⟩,⟨Z1048,Z4025,Z1048,Z1048⟩,(R (R Z1795 u67 67) u115 115),Z2395⟩,⟨⟨Z577,Z3410,Z577,Z577⟩,⟨(R u57 Z1225 57),(R (R Z4094 u32 32) u96 96),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1923 6),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z723 71),Z3603,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1410,(R u121 (R u105 Z2098 105) 121),Z2756⟩,⟨⟨(R u51 Z907 51),Z3782,(R u51 Z907 51),(R u51 Z907 51)⟩,(R Z1559 u32 32),(R (R Z2302 u41 41) u61 61),(R Z2854 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2897,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z968,Z3828,Z968,Z968⟩,(R Z1661 u41 41),Z2339⟩,⟨⟨Z490,Z3296,Z490,Z490⟩,⟨(R u70 Z1095 70),Z4047,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1838,Z2425⟩,⟨⟨Z622,Z3469,Z622,Z622⟩,⟨Z1307,Z4116,Z1307,Z1307⟩,(R u7 Z1973 7),(R u51 Z2610 51)⟩,⟨⟨Z792,Z3661,Z792,Z792⟩,(R Z1452 u61 61),Z2161,Z2783⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z3863,Z992,Z992⟩,(R Z1715 u2 2),Z2362⟩,⟨⟨Z527,Z3323,Z527,Z527⟩,⟨(R u7 Z1129 7),(R (R Z4064 u32 32) u96 96),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1860,Z2462⟩,⟨⟨(R u6 Z653 6),Z3517,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1345 u59 59),Z4135,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2011,(R Z2694 u115 115)⟩,⟨⟨Z849,Z3716,Z849,Z849⟩,Z1490,Z2252,Z2803⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),(R (R Z3182 u61 61) u64 64),(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1022,Z3885,Z1022,Z1022⟩,Z1746,Z2382⟩,⟨⟨Z562,Z3375,Z562,Z562⟩,⟨Z1176,Z4081,Z1176,Z1176⟩,(R Z1900 u69 69),Z2483⟩,⟨⟨(R u7 Z694 7),Z3572,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1379,Z4158,Z1379,Z1379⟩,Z2045,Z2729⟩,⟨⟨Z882,Z3756,Z882,Z882⟩,(R Z1531 u96 96),Z2269,Z2821⟩⟩,⟨⟨⟨Z453,(R (R (R Z3234 u59 59) u61 61) u64 64),Z453,Z453⟩,⟨Z1057,Z4030,Z1057,Z1057⟩,Z1800,Z2401⟩,⟨⟨Z584,Z3417,Z584,Z584⟩,⟨(R u57 Z1232 57),(R (R Z4099 u32 32) u96 96),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1938 70),Z2548⟩,⟨⟨(R u71 Z730 71),Z3611,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1417,(R u121 (R u105 Z2106 105) 121),Z2760⟩,⟨⟨(R Z919 u3 3),Z3787,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1575,(R u105 Z2309 105),Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2882 u52 52),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R (R Z947 u67 67) u115 115),Z3803,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,(R Z1582 u96 96),(R u105 Z2320 105)⟩,⟨⟨Z466,Z3247,Z466,Z466⟩,⟨(R u6 Z1069 6),(R (R Z4035 u32 32) u96 96),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1824 u44 44) u52 52),Z2411⟩,⟨⟨Z599,Z3430,Z599,Z599⟩,⟨Z1271,Z4104,Z1271,Z1271⟩,(R u70 Z1947 70),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z752,Z3633,Z752,Z752⟩,(R Z1427 u96 96),Z2135,Z2766⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2907,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z977 u52 52),Z3835,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u105 (R u65 Z1681 65) 105),Z2345⟩,⟨⟨Z504,Z3307,Z504,Z504⟩,⟨(R u70 Z1103 70),Z4052,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1843,Z2432⟩,⟨⟨(R Z632 u69 69),Z3489,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4122,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1988 71),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z804 1),Z3670,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1462,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2788⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3098,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z999,Z3874,Z999,Z999⟩,Z1725,Z2368⟩,⟨⟨(R Z551 u44 44),Z3333,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1146 71),Z4069,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1875 u5 5),Z2468⟩,⟨⟨(R u70 Z668 70),Z3545,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1354,Z4140,Z1354,Z1354⟩,Z2023,Z2700⟩,⟨⟨Z858,Z3724,Z858,Z858⟩,(R Z1505 u32 32),Z2258,Z2808⟩⟩,⟨⟨⟨Z431,Z3200,Z431,Z431⟩,⟨Z1034,Z4018,Z1034,Z1034⟩,(R u51 Z1754 51),Z2387⟩,⟨⟨Z567,Z3384,Z567,Z567⟩,⟨Z1202,Z4087,Z1202,Z1202⟩,(R u6 Z1909 6),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 Z703 7),Z3579,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1390,Z4163,Z1390,Z1390⟩,(R Z2059 u72 72),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z894 u66 66),Z3761,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1547,Z2276,Z2835⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2887,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z951,Z3811,Z951,Z951⟩,Z1640,Z2331⟩,⟨⟨Z474,(R (R Z3260 u123 123) u125 125),Z474,Z474⟩,⟨(R u6 Z1076 6),Z4039,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1831,Z2415⟩,⟨⟨Z609,Z3437,Z609,Z609⟩,⟨Z1277,Z4109,Z1277,Z1277⟩,Z1952,Z2586⟩,⟨⟨Z769,Z3645,Z769,Z769⟩,Z1431,(R (R Z2142 u41 41) u58 58),Z2771⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2911,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z981,Z3841,Z981,Z981⟩,Z1696,Z2353⟩,⟨⟨Z512,(R Z3315 u96 96),Z512,Z512⟩,⟨(R u7 Z1116 7),Z4056,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1848,Z2437⟩,⟨⟨(R u6 Z641 6),Z3505,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1327,Z4127,Z1327,Z1327⟩,(R u71 Z1997 71),Z2687⟩,⟨⟨Z814,Z3696,Z814,Z814⟩,(R Z1478 u125 125),(R u105 Z2197 105),Z2793⟩⟩,⟨⟨⟨(R u1 Z385 1),(R (R Z3102 u122 122) u123 123),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1003,Z3878,Z1003,Z1003⟩,Z1733,Z2374⟩,⟨⟨Z555,Z3341,Z555,Z555⟩,⟨(R u71 Z1153 71),Z4074,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1883,Z2474⟩,⟨⟨(R u70 Z676 70),Z3560,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4145,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R Z2034 u8 8),Z2707⟩,⟨⟨(R Z868 u2 2),Z3739,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1516,Z2262,(R u51 Z2813 51)⟩⟩,⟨⟨⟨Z440,(R (R Z3207 u122 122) u125 125),Z440,Z440⟩,⟨Z1041,Z4022,Z1041,Z1041⟩,Z1773,Z2392⟩,⟨⟨Z574,Z3390,Z574,Z574⟩,⟨(R (R Z1215 u72 72) u96 96),(R (R Z4091 u32 32) u96 96),(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u6 Z1918 6),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 Z717 71),Z3596,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1404,Z4167,Z1404,Z1404⟩,(R Z2063 u72 72),Z2753⟩,⟨⟨(R u51 Z902 51),Z3776,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1553,(R (R Z2299 u41 41) u61 61),Z2846⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2891,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z956,Z3823,Z956,Z956⟩,(R u1 Z1653 1),Z2335⟩,⟨⟨Z481,Z3292,Z481,Z481⟩,⟨(R u70 Z1089 70),Z4044,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1835,Z2420⟩,⟨⟨Z616,Z3445,Z616,Z616⟩,⟨(R Z1294 u58 58),Z4113,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1967 7),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3654,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1440,(R u105 Z2148 105),Z2780⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z988,Z3860,Z988,Z988⟩,Z1705,Z2359⟩,⟨⟨(R Z522 u67 67),Z3319,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u7 Z1124 7),Z4061,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1852,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z648 6),Z3510,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1336,Z4131,Z1336,Z1336⟩,(R u71 Z2003 71),Z2691⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3712,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1486,(R u105 Z2211 105),Z2800⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨Z1015,Z3882,Z1015,Z1015⟩,(R Z1743 u66 66),Z2379⟩,⟨⟨Z559,Z3359,Z559,Z559⟩,⟨Z1163,Z4078,Z1163,Z1163⟩,Z1890,Z2480⟩,⟨⟨Z686,Z3568,Z686,Z686⟩,⟨Z1375,Z4150,Z1375,Z1375⟩,Z2040,(R Z2722 u61 61)⟩,⟨⟨Z876,Z3750,Z876,Z876⟩,(R Z1528 u96 96),Z2266,(R u51 Z2818 51)⟩⟩,⟨⟨⟨Z448,Z3231,Z448,Z448⟩,⟨(R Z1051 u69 69),Z4027,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1796 u67 67) u115 115),Z2396⟩,⟨⟨Z578,Z3412,Z578,Z578⟩,⟨(R u57 Z1226 57),(R (R Z4095 u32 32) u96 96),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1924 6),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z726 71),Z3606,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1411,(R u121 (R u105 Z2100 105) 121),Z2757⟩,⟨⟨(R u51 Z911 51),Z3783,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1571,Z2304,(R Z2855 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2899,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z972,Z3829,Z972,Z972⟩,(R u65 Z1670 65),Z2340⟩,⟨⟨Z493,Z3298,Z493,Z493⟩,⟨(R u70 Z1097 70),Z4048,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1839,Z2427⟩,⟨⟨Z625,Z3470,Z625,Z625⟩,⟨Z1309,Z4118,Z1309,Z1309⟩,(R u7 Z1974 7),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z795 1),Z3663,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1453 u61 61),(R Z2169 u122 122),Z2784⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z993,Z3864,Z993,Z993⟩,(R Z1716 u2 2),Z2363⟩,⟨⟨Z528,Z3325,Z528,Z528⟩,⟨(R u7 Z1130 7),Z4065,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1863,Z2463⟩,⟨⟨Z656,Z3519,Z656,Z656⟩,⟨(R Z1346 u59 59),Z4136,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2016,(R Z2695 u115 115)⟩,⟨⟨Z850,Z3718,Z850,Z850⟩,Z1491,Z2254,Z2804⟩⟩,⟨⟨⟨Z421,(R (R Z3183 u58 58) u61 61),Z421,Z421⟩,⟨(R Z1025 u5 5),Z3886,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1748,Z2383⟩,⟨⟨Z563,Z3376,Z563,Z563⟩,⟨(R (R Z1184 u8 8) u32 32),Z4082,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R Z1901 u69 69),Z2484⟩,⟨⟨(R u7 Z695 7),Z3574,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1383,Z4159,Z1383,Z1383⟩,Z2048,Z2730⟩,⟨⟨Z884,Z3757,Z884,Z884⟩,(R Z1533 u96 96),Z2270,(R u51 Z2823 51)⟩⟩,⟨⟨⟨Z457,(R (R Z3236 u59 59) u64 64),Z457,Z457⟩,⟨(R u6 Z1060 6),Z4031,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1803,Z2404⟩,⟨⟨Z586,Z3422,Z586,Z586⟩,⟨(R u57 Z1234 57),(R (R Z4100 u32 32) u96 96),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1940 70),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z732 71),Z3613,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1421,(R u121 (R u105 Z2107 105) 121),Z2761⟩,⟨⟨Z925,Z3789,Z925,Z925⟩,Z1576,Z2311,Z2862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
