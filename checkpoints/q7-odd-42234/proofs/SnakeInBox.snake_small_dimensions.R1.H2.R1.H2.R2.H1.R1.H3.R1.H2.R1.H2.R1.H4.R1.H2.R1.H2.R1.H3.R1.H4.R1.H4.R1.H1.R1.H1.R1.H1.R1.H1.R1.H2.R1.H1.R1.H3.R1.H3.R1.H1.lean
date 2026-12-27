import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2438192 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1071986469458690250) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 3227961) (lf 26940786663461) (lf 26940786663461)) (lf 106115557187757) (lf 1777753)) (node (node (lf 117108525670547) (lf 132507192058063) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611234469) (lf 3195235) (lf 11611234469) (lf 11611234469)) (lf 1597507) (lf 123709890977997)) (node (node (lf 981886983818403986) (lf 141303956185305) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11289668610479358230546) (lf 126454038577176) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 972891882010476680) (lf 8302034753247350751392)) (node (node (lf 1008894837821505688) (lf 3227913) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12416622745) (lf 1917034) (lf 12416622745) (lf 12416622745)) (lf 14966972619) (lf 131407277777063))) (node (node (node (lf 147339658756124) (lf 62129722662957) (lf 147339658756124) (lf 147339658756124)) (node (lf 92919941079177) (lf 3473729) (lf 92919941079177) (lf 92919941079177)) (lf 9298023808194401697964) (lf 16711884953)) (node (node (lf 10671562903) (lf 13577312605488510992432) (lf 10671562903) (lf 10671562903)) (node (lf 7449468971) (lf 3457387) (lf 7449468971) (lf 7449468971)) (lf 15235342531) (lf 8265136760400524181660)) (node (node (lf 10805813397) (lf 141304224653501) (lf 10805813397) (lf 10805813397)) (node (lf 29140480991253) (lf 136350717116456) (lf 29140480991253) (lf 29140480991253)) (lf 120410282221763) (lf 15504023779)) (node (node (lf 11476983971) (lf 3195157) (lf 11476983971) (lf 11476983971)) (node (lf 136902151184537) (lf 138553498501216) (lf 136902151184537) (lf 136902151184537)) (lf 16174948559) (lf 66528037642343))) (node (node (node (lf 3422724115) (lf 139104396091621) (lf 3422724115) (lf 3422724115)) (node (lf 32438613270563) (lf 3260747) (lf 32438613270563) (lf 32438613270563)) (lf 12953575583) (lf 121510733439131)) (node (node (lf 119307280507017) (lf 141303419314385) (lf 119307280507017) (lf 119307280507017)) (node (lf 35737416622121) (lf 3391859) (lf 35737416622121) (lf 35737416622121)) (lf 125907840311491) (lf 123160269373598)) (node (node (lf 10805829787) (lf 141304224751857) (lf 10805829787) (lf 10805829787)) (node (lf 12416606375) (lf 1523770) (lf 12416606375) (lf 12416606375)) (lf 6241787981) (lf 57731139018789)) (node (node (lf 99517145063587) (lf 3359011) (lf 99517145063587) (lf 99517145063587)) (lf 103916399648939) (lf 14295916691) (lf 136904835915945))) (node (node (node (lf 1220629) (lf 7584211047) (lf 1220629) (lf 1220629)) (node (lf 1053937981860438178) (lf 3277145) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744817) (lf 51133398294605)) (node (node (lf 50031738740763) (lf 1859795) (lf 50031738740763) (lf 50031738740763)) (node (lf 132504104607919) (lf 3391869) (lf 132504104607919) (lf 132504104607919)) (lf 14564253893) (lf 12986944727638820388896)) (node (node (lf 53328528777241) (lf 3187075) (lf 53328528777241) (lf 53328528777241)) (node (lf 1107989973884518550) (lf 131954281152576) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 8707854109071898132676) (lf 1062977070778040516)) (node (node (lf 56628003282983) (lf 3457325) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311931) (lf 12544200348022960848916) (lf 59930565173291)))) (node (node (node (node (lf 1335443) (lf 1071985919098699946) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 3440955) (lf 57727649128487) (lf 57727649128487)) (lf 103916399665309) (lf 66526963769369)) (node (node (lf 117110136316053) (lf 1080995317913796814) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685025453) (lf 3391845) (lf 12685025453) (lf 12685025453)) (lf 6644342851) (lf 139103053766869)) (node (node (lf 1946378261) (lf 1153058410315186392) (lf 1946378261) (lf 1946378261)) (node (lf 12148170899) (lf 138548666662936) (lf 12148170899) (lf 12148170899)) (lf 1044953874766004360) (lf 9445746396616225063072)) (node (node (lf 1335331) (lf 3244301) (lf 1335331) (lf 1335331)) (node (lf 16711688377) (lf 123159932829786) (lf 16711688377) (lf 16711688377)) (lf 16040845519) (lf 127008828350631))) (node (node (node (lf 13691617436) (lf 68726792429613) (lf 13691617436) (lf 13691617436)) (node (lf 128104984289445) (lf 3391811) (lf 128104984289445) (lf 128104984289445)) (lf 9298023808193998979228) (lf 52233044189211)) (node (node (lf 18143619751945) (lf 13577312604388730732592) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879702699) (lf 3342701) (lf 11879702699) (lf 11879702699)) (lf 1613893) (lf 9298167940976408625308)) (node (node (lf 14832345237) (lf 140754468831420) (lf 14832345237) (lf 14832345237)) (node (lf 11363464596172608782356) (lf 116560312827956) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509461699) (lf 15772475619)) (node (node (lf 8338730055520019054755) (lf 3227927) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638710399019) (lf 136354743648356) (lf 34638710399019) (lf 34638710399019)) (lf 132506252353741) (lf 62129454227497))) (node (node (node (lf 3422773267) (lf 139104396091565) (lf 3422773267) (lf 3422773267)) (node (lf 10994520702001000833058) (lf 3178833) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1581121) (lf 122610245001371)) (node (node (lf 119307817394325) (lf 9445818464107210014896) (lf 119307817394325) (lf 119307817394325)) (node (lf 62125695672361) (lf 3539315) (lf 62125695672361) (lf 62125695672361)) (lf 15369674949) (lf 53332690051161)) (node (node (lf 10671579287) (lf 141304224686273) (lf 10671579287) (lf 10671579287)) (node (lf 12416508055) (lf 126456320278586) (lf 12416508055) (lf 12416508055)) (lf 7315628109) (lf 13134550210374361710628)) (node (node (lf 125906229436579) (lf 3309861) (lf 125906229436579) (lf 125906229436579)) (lf 105015911276699) (lf 1744981) (lf 132506789388457))) (node (node (node (lf 46731190509587) (lf 7584210991) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703019) (lf 3178845) (lf 3288703019) (lf 3288703019)) (lf 141300197728441) (lf 68725718605853)) (node (node (lf 87421711769747) (lf 16712130791) (lf 87421711769747) (lf 87421711769747)) (node (lf 132504104607913) (lf 3506557) (lf 132504104607913) (lf 132504104607913)) (lf 15638077639) (lf 123710025179345)) (node (node (lf 10625756950164884652056) (lf 3260675) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 66524816023605) (lf 119860995244116) (lf 66524816023605) (lf 66524816023605)) (lf 6376005711) (lf 1062977070777794724)) (node (node (lf 96218610196643) (lf 3309873) (lf 96218610196643) (lf 96218610196643)) (lf 68723570860077) (lf 121510330785989) (lf 13355938164705535475786)))) (node (node (node (node (lf 1122313) (lf 62129722712109) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 3162431) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115557138605) (lf 136904298930389)) (node (node (lf 954862087250813074) (lf 1076488969238724782) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 15906349229) (lf 3359079) (lf 15906349229) (lf 15906349229)) (lf 6644392003) (lf 123709890928845)) (node (node (lf 6241394717) (lf 1153058409375531192) (lf 6241394717) (lf 6241394717)) (node (lf 12550824099) (lf 116559507521576) (lf 12550824099) (lf 12550824099)) (lf 58829979623499) (lf 6778806339)) (node (node (lf 6644080675) (lf 3162383) (lf 6644080675) (lf 6644080675)) (node (lf 106115288703145) (lf 131956025983066) (lf 106115288703145) (lf 106115288703145)) (lf 62128917192783) (lf 8781695141208057757862))) (node (node (node (lf 148439304618014) (lf 139104396091627) (lf 148439304618014) (lf 148439304618014)) (node (lf 128105521225897) (lf 3342661) (lf 128105521225897) (lf 128105521225897)) (lf 4362592287) (lf 12765570287955625000986)) (node (node (lf 84628054252196339615170568) (lf 132507192074449) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11745452199) (lf 3342703) (lf 11745452199) (lf 11745452199)) (lf 55531042086981) (lf 6510338127)) (node (node (lf 2214846491) (lf 1153060608667254972) (lf 2214846491) (lf 2214846491)) (node (lf 103916265447589) (lf 125356405981236) (lf 103916265447589) (lf 103916265447589)) (lf 1053955576194228418) (lf 15772442787)) (node (node (lf 55528894275619) (lf 3490073) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576115739) (lf 136354877866086) (lf 34638576115739) (lf 34638576115739)) (lf 6107603027) (lf 132506789404901))) (node (node (node (lf 10403094675) (lf 9298240007368016167084) (lf 10403094675) (lf 10403094675)) (node (lf 102815948431523) (lf 3375445) (lf 102815948431523) (lf 102815948431523)) (lf 35738356162593) (lf 999920078253801626)) (node (node (lf 6789122479188201341064) (lf 9445818463007429755056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11216124826914795126824) (lf 3424633) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 179225630400578) (lf 53332690018337)) (node (node (lf 14966579351) (lf 141303956119745) (lf 14966579351) (lf 14966579351)) (node (lf 12819161239) (lf 138550948364346) (lf 12819161239) (lf 12819161239)) (lf 14832738507) (lf 128108474425541)) (node (node (lf 125906229502117) (lf 3309863) (lf 125906229502117) (lf 125906229502117)) (lf 855787295844221082) (lf 46734814781461) (lf 16712081641))) (node (node (node (lf 46732801155093) (lf 7449960527) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703013) (lf 3318163) (lf 3288703013) (lf 3288703013)) (lf 106115288670369) (lf 68725987057741)) (node (node (lf 120407060603027) (lf 206716307046488) (lf 120407060603027) (lf 120407060603027)) (node (lf 1080969475564880040) (lf 98966247473176) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 14564335813) (lf 123710025113761)) (node (node (lf 106113677910169) (lf 3416479) (lf 106113677910169) (lf 106113677910169)) (node (lf 35737953443865) (lf 128657088397396) (lf 35737953443865) (lf 35737953443865)) (lf 6375989319) (lf 13208364209916567371846)) (node (node (lf 127005338443943) (lf 3375413) (lf 127005338443943) (lf 127005338443943)) (lf 68723839311925) (lf 119311307415701) (lf 13355938164155175485482)))) (node (node (node (node (lf 11275534473) (lf 68726792478797) (lf 11275534473) (lf 11275534473)) (node (lf 89464347826477860678582280) (lf 3350935) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 139101174472861) (lf 136903762026649)) (node (node (lf 1252017190694215698) (lf 62129856946225) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 4228259887) (lf 3309929) (lf 4228259887) (lf 4228259887)) (lf 14161584323) (lf 139103322218653)) (node (node (lf 10805813403) (lf 208915598770236) (lf 10805813403) (lf 10805813403)) (node (lf 31339638579237) (lf 125355600674856) (lf 31339638579237) (lf 31339638579237)) (lf 12175328513094859710530) (lf 6913024035)) (node (node (lf 87650737709102135901454371) (lf 3293455) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 136901614280873) (lf 126458870415456) (lf 136901614280873) (lf 136901614280873)) (lf 14027448525) (lf 1908841))) (node (node (node (lf 13825851550) (lf 130307900350669) (lf 13825851550) (lf 13825851550)) (node (lf 8560118005452542083208) (lf 3342663) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12953575611) (lf 122610379350227)) (node (node (lf 101715094462613) (lf 132507057856721) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040452263) (lf 3457393) (lf 16040452263) (lf 16040452263)) (lf 13758931139) (lf 12913153249393756454942)) (node (node (lf 6375596059) (lf 770110) (lf 6375596059) (lf 6375596059)) (node (lf 846777897163571348) (lf 136351522422836) (lf 846777897163571348) (lf 846777897163571348)) (lf 5167996997) (lf 57731139264549)) (node (node (lf 55528894341157) (lf 3277083) (lf 55528894341157) (lf 55528894341157)) (node (lf 11584834533905444192282) (lf 138554169589866) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6107586579) (lf 136905372803303))) (node (node (node (lf 14161207443) (lf 9298240007367613317292) (lf 14161207443) (lf 14161207443)) (node (lf 129204361715875) (lf 3490133) (lf 129204361715875) (lf 129204361715875)) (lf 11806208974138999439392) (lf 53332555817045)) (node (node (lf 7969822190145161576584) (lf 203416228479026) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106114751783085) (lf 3539321) (lf 106114751783085) (lf 106114751783085)) (lf 15503843527) (lf 12986944728738600517712)) (node (node (lf 35736342749209) (lf 1157563659344150720) (lf 35736342749209) (lf 35736342749209)) (node (lf 1107989974287270054) (lf 123158187999296) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 15906513101) (lf 130307766132933)) (node (node (lf 1026919682631049378) (lf 3195179) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1548349) (lf 51132995510293) (lf 9150666052579048063144))) (node (node (node (lf 86321931657363) (lf 110620845065368920025317422) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234853) (lf 3440993) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595545760) (lf 105180088500219139439820828)) (node (node (lf 120409073901723) (lf 1693419987324829752) (lf 120409073901723) (lf 120409073901723)) (node (lf 3557187619) (lf 1245208) (lf 3557187619) (lf 3557187619)) (lf 15637979273) (lf 123709890961569)) (node (node (lf 123705863938201) (lf 3547567) (lf 123705863938201) (lf 123705863938201)) (node (lf 11511056563710483300376) (lf 1785946) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 14027448519) (lf 13208364209366475784230)) (node (node (lf 15503515811) (lf 3506485) (lf 15503515811) (lf 15503515811)) (lf 68723570810909) (lf 990910679573217428) (lf 130307900137643))))) (node (node (node (node (node (lf 548883) (lf 1071986469458690218) (lf 548883) (lf 548883)) (node (lf 31338833174565) (lf 3277113) (lf 31338833174565) (lf 31338833174565)) (lf 106115557187741) (lf 66526963769429)) (node (node (lf 117110136283283) (lf 132507192058031) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992683) (lf 3260771) (lf 12684992683) (lf 12684992683)) (lf 4765294659) (lf 139103322218715)) (node (node (lf 981886983952621714) (lf 141303956185273) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1482931) (lf 128653061865496) (lf 1482931) (lf 1482931)) (lf 1044949476048404616) (lf 9445746397716005191840)) (node (node (lf 1008911880453079196) (lf 3326217) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 16711622837) (lf 1966192) (lf 16711622837) (lf 16711622837)) (lf 16040714443) (lf 135805324288167))) (node (node (node (lf 1417373) (lf 68727060930637) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 3506497) (lf 128104447402149) (lf 128104447402149)) (lf 9298023808194401697948) (lf 1117015867454554264)) (node (node (lf 10671546515) (lf 111225344864161882050265136) (lf 10671546515) (lf 10671546515)) (node (lf 4228243495) (lf 3178861) (lf 4228243495) (lf 4228243495)) (lf 14161633475) (lf 9298167940976811344028)) (node (node (lf 12684894365) (lf 141304224522429) (lf 12684894365) (lf 12684894365)) (node (lf 33538930286613) (lf 138549740404776) (lf 33538930286613) (lf 33538930286613)) (lf 129206375243971) (lf 15772459235)) (node (node (lf 12013854883) (lf 3227925) (lf 12013854883) (lf 12013854883)) (node (lf 136901614182553) (lf 126459138850916) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353743) (lf 62129454243881))) (node (node (node (lf 5570207763) (lf 132507057823949) (lf 5570207763) (lf 5570207763)) (node (lf 58827831877675) (lf 3293515) (lf 58827831877675) (lf 58827831877675)) (lf 12819325103) (lf 121510733373595)) (node (node (lf 119309428007063) (lf 141303419314353) (lf 119309428007063) (lf 119309428007063)) (node (lf 62125695688745) (lf 3424627) (lf 62125695688745) (lf 62125695688745)) (lf 125908377182403) (lf 123160269275294)) (node (node (lf 10805829783) (lf 141304224751841) (lf 10805829783) (lf 10805829783)) (node (lf 12819308711) (lf 119859250413626) (lf 12819308711) (lf 12819308711)) (lf 7315529805) (lf 59930162274341)) (node (node (lf 125905424130211) (lf 3457315) (lf 125905424130211) (lf 125905424130211)) (lf 103916399648923) (lf 14698569923) (lf 15638257833))) (node (node (node (lf 29138736029715) (lf 62129856897103) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944579064430763) (lf 3359067) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744801) (lf 68725718605909)) (node (node (lf 50031738707987) (lf 1859763) (lf 50031738707987) (lf 50031738707987)) (node (lf 106114751766697) (lf 3416479) (lf 106114751766697) (lf 106114751766697)) (lf 15637995717) (lf 123710025212121)) (node (node (lf 53330676293661) (lf 3195139) (lf 53330676293661) (lf 53330676293661)) (node (lf 1515577) (lf 136352327729216) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 1062977070778040484)) (node (node (lf 56628003266595) (lf 3178801) (lf 56628003266595) (lf 56628003266595)) (lf 33539064504365) (lf 12544200349672429617172) (lf 61030076801099)))) (node (node (node (node (lf 1597587) (lf 1941613) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 3522875) (lf 31339370061861) (lf 31339370061861)) (lf 139100906021045) (lf 1549291054346960920)) (node (node (lf 117110136348821) (lf 1080995317913796782) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906250925) (lf 3424613) (lf 15906250925) (lf 15906250925)) (lf 5033746499) (lf 121510733455517)) (node (node (lf 6241361947) (lf 1153058410315186360) (lf 6241361947) (lf 6241361947)) (node (lf 1532083) (lf 98967321215016) (lf 1532083) (lf 1532083)) (lf 1663051) (lf 1859683)) (node (node (lf 2617548835) (lf 3260685) (lf 2617548835) (lf 2617548835)) (node (lf 12416524441) (lf 125358956118106) (lf 12416524441) (lf 12416524441)) (lf 8781650092566125297862) (lf 131407143297191))) (node (node (node (lf 385055) (lf 110016382146554406048989228) (lf 385055) (lf 385055)) (node (lf 101716168319113) (lf 3178821) (lf 101716168319113) (lf 101716168319113)) (lf 1564735) (lf 51133398278171)) (node (node (lf 48930482233365) (lf 141303419363565) (lf 48930482233365) (lf 48930482233365)) (node (lf 11879702695) (lf 3162479) (lf 11879702695) (lf 11879702695)) (lf 46734412128323) (lf 1826911)) (node (node (lf 14832607389) (lf 140754468700348) (lf 14832607389) (lf 14832607389)) (node (lf 11363446580124630417428) (lf 1474612) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314800843) (lf 15504007363)) (node (node (lf 1351717) (lf 3277079) (lf 1351717) (lf 1351717)) (node (lf 34638710399003) (lf 138553766936676) (lf 34638710399003) (lf 34638710399003)) (lf 16175079633) (lf 66527500738601))) (node (node (node (lf 5570256915) (lf 139104127590605) (lf 5570256915) (lf 5570256915)) (node (lf 10994736874783114616866) (lf 3211601) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356260897) (lf 120410684874907)) (node (node (lf 101715094446217) (lf 8892402629997261095088) (lf 101715094446217) (lf 101715094446217)) (node (lf 62126769446957) (lf 3252619) (lf 62126769446957) (lf 62126769446957)) (lf 125908377247941) (lf 53332690051153)) (node (node (lf 12819095707) (lf 141304224555201) (lf 12819095707) (lf 12819095707)) (node (lf 16577405095) (lf 128655343566906) (lf 16577405095) (lf 16577405095)) (lf 100344827939109294114947140) (lf 13134568224772871192612)) (node (node (lf 99517413531813) (lf 3162407) (lf 99517413531813) (lf 99517413531813)) (lf 105015911211163) (lf 48933972369429) (lf 16712016101))) (node (node (node (lf 46732801122323) (lf 7449960551) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020251173) (lf 3277149) (lf 3020251173) (lf 3020251173)) (lf 106115557105825) (lf 53332555767885)) (node (node (lf 102815008792731) (lf 2040055) (lf 102815008792731) (lf 102815008792731)) (node (lf 864788446912544936) (lf 3539325) (lf 864788446912544936) (lf 864788446912544936)) (lf 14027382921) (lf 141302345490649)) (node (node (lf 10625756967207516225564) (lf 3293443) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 31339638497305) (lf 123159530176596) (lf 31339638497305) (lf 31339638497305)) (lf 7449747535) (lf 1892455)) (node (node (lf 11342766243) (lf 3162419) (lf 11342766243) (lf 11342766243)) (lf 68723570860061) (lf 121510330785941) (lf 13355938164705535475754)))) (node (node (node (node (lf 17716936713) (lf 68726792478821) (lf 17716936713) (lf 17716936713)) (node (lf 89464347826477860678582308) (lf 3211583) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557138589) (lf 123709622493337)) (node (node (lf 954862087519248530) (lf 1974385) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8707709976289488486564) (lf 3408231) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97322144410151951708749891) (lf 139103322218709)) (node (node (lf 4093878293) (lf 2072701) (lf 4093878293) (lf 4093878293)) (node (lf 12550824083) (lf 1376296) (lf 12550824083) (lf 12550824083)) (lf 58829979639883) (lf 6778806307)) (node (node (lf 2886000675) (lf 3211535) (lf 2886000675) (lf 2886000675)) (node (lf 106115288703129) (lf 136354072559706) (lf 106115288703129) (lf 106115288703129)) (lf 62128917192781) (lf 9076843046387410583718))) (node (node (node (lf 1433759) (lf 132507057873101) (lf 1433759) (lf 1433759)) (node (lf 6789194545579406164104) (lf 3162439) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4228341807) (lf 12765570287955624935450)) (node (node (lf 84628054252200188107194376) (lf 132507192074417) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226795) (lf 3375473) (lf 12819226795) (lf 12819226795)) (lf 1459212463857246274) (lf 6510338079)) (node (node (lf 4228128799) (lf 7449862207) (lf 4228128799) (lf 4228128799)) (node (lf 103916265447573) (lf 126455917625396) (lf 103916265447573) (lf 103916265447573)) (lf 1053962173398212802) (lf 8634112179769926238370)) (node (node (lf 29140078370853) (lf 3162395) (lf 29140078370853) (lf 29140078370853)) (node (lf 11584834534455804051498) (lf 138553901154406) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 5704933443) (lf 136904835916005))) (node (node (node (lf 12013707411) (lf 8855504637150434525356) (lf 12013707411) (lf 12013707411)) (node (lf 129204227498147) (lf 3391829) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238779568176) (lf 990912328639266970)) (node (node (lf 7969714099905612644488) (lf 811091) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11216124835161333678124) (lf 3449251) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 179227241070663) (lf 53332689952801)) (node (node (lf 14966841503) (lf 141303419248833) (lf 14966841503) (lf 14966841503)) (node (lf 16577454247) (lf 116561118134336) (lf 16577454247) (lf 16577454247)) (lf 15906480331) (lf 128108474425509)) (node (node (lf 810742502202319010) (lf 3424553) (lf 810742502202319010) (lf 810742502202319010)) (lf 855787295844155546) (lf 51133264076869) (lf 136905372803241))) (node (node (node (lf 46732801187861) (lf 7449960495) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094042157) (lf 3342687) (lf 4094042157) (lf 4094042157)) (lf 141300197695649) (lf 68725987057693)) (node (node (lf 120409073885339) (lf 206716307046456) (lf 120409073885339) (lf 120409073885339)) (node (lf 1080969475564863656) (lf 102264782405656) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 15638077637) (lf 141302345490593)) (node (node (lf 123705863954585) (lf 3449251) (lf 123705863954585) (lf 123705863954585)) (node (lf 66524816023593) (lf 131955623329876) (lf 66524816023593) (lf 66524816023593)) (lf 7449731143) (lf 13208364209916567371814)) (node (node (lf 15503532199) (lf 3391797) (lf 15503532199) (lf 15503532199)) (lf 68723839311917) (lf 121510330671253) (lf 131407546245323)))) (node (node (node (node (lf 368669) (lf 68726792478765) (lf 368669) (lf 368669)) (node (lf 89464347826477860678565896) (lf 3375425) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 139100905971885) (lf 16711950553)) (node (node (lf 152834129715218) (lf 62129856913489) (lf 152834129715218) (lf 152834129715218)) (node (lf 7449485359) (lf 3359083) (lf 7449485359) (lf 7449485359)) (lf 15235326147) (lf 139103053717709)) (node (node (lf 10537361557) (lf 208915598639164) (lf 10537361557) (lf 10537361557)) (node (lf 31339638579221) (lf 126455112319016) (lf 31339638579221) (lf 31339638579221)) (lf 113813212455107) (lf 7181459523)) (node (node (lf 11208532131) (lf 3326223) (lf 11208532131) (lf 11208532131)) (node (lf 136901614280857) (lf 128657893703776) (lf 136901614280857) (lf 136901614280857)) (lf 123709085573325) (lf 62129454243941))) (node (node (node (lf 1204243) (lf 130307900350637) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123400) (lf 3162443) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691405487) (lf 122610379350219)) (node (node (lf 119307280507029) (lf 141303419347153) (lf 119307280507029) (lf 119307280507029)) (node (lf 16040583343) (lf 3482023) (lf 16040583343) (lf 16040583343)) (lf 14295802051) (lf 123710025195727)) (node (node (lf 4228112407) (lf 7382745150) (lf 4228112407) (lf 4228112407)) (node (lf 828761849185206420) (lf 138550545711156) (lf 828761849185206420) (lf 828761849185206420)) (lf 6241755211) (lf 59930162520133)) (node (node (lf 10773132750418941878306) (lf 3178785) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 105016045559987) (lf 136355548954736) (lf 105016045559987) (lf 105016045559987)) (lf 12470404363979179180050) (lf 16175145191))) (node (node (node (lf 12013756563) (lf 1957999) (lf 12013756563) (lf 12013756563)) (node (lf 129205167055019) (lf 3539285) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421857) (lf 53332555817037)) (node (node (lf 7969822190145161560200) (lf 2023651) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132503030849709) (lf 3187075) (lf 132503030849709) (lf 132503030849709)) (lf 127007486173379) (lf 12986944728738600517664)) (node (node (lf 53328528793625) (lf 1157563658807279808) (lf 53328528793625) (lf 53328528793625)) (node (lf 1107989974287270038) (lf 125357211287616) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 14832738501) (lf 130307766132901)) (node (node (lf 1026919682631073957) (lf 3244331) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738222026805) (lf 12544200349672429731908) (lf 1925227))) (node (node (node (lf 99516071190675) (lf 132507192090855) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315365933) (lf 3490145) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595480224) (lf 105181121531399715726917660)) (node (node (lf 120409073868947) (lf 141303956300009) (lf 120409073868947) (lf 120409073868947)) (node (lf 3557187603) (lf 119856968712216) (lf 3557187603) (lf 3557187603)) (lf 15638143185) (lf 141302345474257)) (node (node (lf 123708011454621) (lf 3383707) (lf 123708011454621) (lf 123708011454621)) (node (lf 11511308769138242289688) (lf 1835104) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 14966989007) (lf 128108608643239)) (node (node (lf 15503581351) (lf 3522869) (lf 15503581351) (lf 15503581351)) (lf 95507501207548606221221916) (lf 972894631594852500) (lf 131407411962059))))) (node (node (node (node (node (lf 548899) (lf 1071986469458493610) (lf 548899) (lf 548899)) (node (lf 31339370061863) (lf 3359035) (lf 31339370061863) (lf 31339370061863)) (lf 139101174472891) (lf 53332287332377)) (node (node (lf 99516339658901) (lf 131407411994831) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218155) (lf 3309923) (lf 15906218155) (lf 15906218155)) (lf 5033730115) (lf 123709890977949)) (node (node (lf 1286173) (lf 141303956054201) (lf 1286173) (lf 1286173)) (node (lf 12550840499) (lf 131951596797976) (lf 12550840499) (lf 12550840499)) (lf 1044953874094915720) (lf 9445746397716005126304)) (node (node (lf 1008911880453079192) (lf 3178765) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953526441) (lf 2031736) (lf 12953526441) (lf 12953526441)) (lf 14966972615) (lf 128108608413863))) (node (node (node (lf 1679517) (lf 68727060930605) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 3522881) (lf 128105521160359) (lf 128105521160359)) (lf 9298023808194401632412) (lf 1794139)) (node (node (lf 86871620378770) (lf 13577312605488510795824) (lf 86871620378770) (lf 86871620378770)) (node (lf 7449468967) (lf 3195245) (lf 7449468967) (lf 7449468967)) (lf 15235375299) (lf 9298167940976811278492)) (node (node (lf 14832378013) (lf 139104127525053) (lf 14832378013) (lf 14832378013)) (node (lf 33538661720085) (lf 102266661453876) (lf 33538661720085) (lf 33538661720085)) (lf 129207314784459) (lf 15369789635)) (node (node (lf 15235080355) (lf 3277077) (lf 15235080355) (lf 15235080355)) (node (lf 9150449853405299277976) (lf 128658162139236) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15101206733) (lf 66527500754985))) (node (node (node (lf 1812127763) (lf 132507057823917) (lf 1812127763) (lf 1812127763)) (node (lf 58827831894059) (lf 3342667) (lf 58827831894059) (lf 58827831894059)) (lf 12819325087) (lf 122610245066955)) (node (node (lf 88520954912905) (lf 141303419117745) (lf 88520954912905) (lf 88520954912905)) (node (lf 62126769446959) (lf 3473779) (lf 62126769446959) (lf 62126769446959)) (lf 14295867589) (lf 122610177917086)) (node (node (lf 12819112095) (lf 141304224751809) (lf 12819112095) (lf 12819112095)) (node (lf 12819308695) (lf 123157785346106) (lf 12819308695) (lf 12819308695)) (lf 6241755205) (lf 13134568226422340206660)) (node (node (lf 99517413499043) (lf 3195173) (lf 99517413499043) (lf 99517413499043)) (lf 103916399583387) (lf 14698569875) (lf 136905372803301))) (node (node (node (lf 46730922074131) (lf 62129856897071) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064422562) (lf 3391835) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115557171377) (lf 51133398294557)) (node (node (lf 10404224882845128286226) (lf 1728691) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 132503030833321) (lf 3441021) (lf 132503030833321) (lf 132503030833321)) (lf 13356277897) (lf 123710025212113)) (node (node (lf 53330676293657) (lf 3219847) (lf 53330676293657) (lf 53330676293657)) (node (lf 35737953542185) (lf 138551351017536) (lf 35737953542185) (lf 35737953542185)) (lf 5436465227) (lf 1044961022799544484)) (node (node (lf 1324083581899038754) (lf 3211569) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 33539064504349) (lf 119311307530437) (lf 61030076801067)))) (node (node (node (node (lf 1597603) (lf 62129722712165) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 3277117) (lf 57727649128485) (lf 57727649128485)) (lf 139100906021037) (lf 1549304248486494232)) (node (node (lf 810733705035423890) (lf 1080995317913600174) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12684992677) (lf 3457381) (lf 12684992677) (lf 12684992677)) (lf 5570617411) (lf 139103053766861)) (node (node (lf 2214830101) (lf 1153058410315055288) (lf 2214830101) (lf 2214830101)) (node (lf 1466531) (lf 102265856147496) (lf 1466531) (lf 1466531)) (lf 50032947060803) (lf 6913040483)) (node (node (lf 2885984291) (lf 3293453) (lf 2885984291) (lf 2885984291)) (node (lf 16711622825) (lf 126458467762266) (lf 16711622825) (lf 16711622825)) (lf 1712209) (lf 9076870068535266394310))) (node (node (node (lf 647199) (lf 110016824881924623630434348) (lf 647199) (lf 647199)) (node (lf 128104447385737) (lf 3195205) (lf 128104447385737) (lf 128104447385737)) (lf 4362592315) (lf 52232909905995)) (node (node (lf 84626873552489231146975240) (lf 132507192107217) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819243183) (lf 3285391) (lf 12819243183) (lf 12819243183)) (lf 55530505150531) (lf 6510338139)) (node (node (lf 8117414157133615939732) (lf 1153060608667254972) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11363464594523139899412) (lf 119858847760436) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314768067) (lf 15504007331)) (node (node (lf 29139809902627) (lf 3408153) (lf 29139809902627) (lf 29139809902627)) (node (lf 33539064487963) (lf 128658296356966) (lf 33539064487963) (lf 33539064487963)) (lf 1080987069898670284) (lf 66528037642281))) (node (node (node (lf 82814444134824463330082835) (lf 139104127590573) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816082665643) (lf 3342673) (lf 102816082665643) (lf 102816082665643)) (lf 35738356228145) (lf 999920078253867210)) (node (node (lf 119309428007061) (lf 9445818464107209818288) (lf 119309428007061) (lf 119309428007061)) (node (lf 62126769446953) (lf 3375481) (lf 62126769446953) (lf 62126769446953)) (lf 1026937276964839618) (lf 53332690051105)) (node (node (lf 14966579355) (lf 141303956250849) (lf 14966579355) (lf 14966579355)) (node (lf 16577405079) (lf 131953878499386) (lf 16577405079) (lf 16577405079)) (lf 14027432139) (lf 13134568226422339960868)) (node (node (lf 125905692598437) (lf 3211559) (lf 125905692598437) (lf 125905692598437)) (lf 102816351084699) (lf 51132995625029) (lf 136904835899561))) (node (node (node (lf 29139004497941) (lf 61030076833871) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009387) (lf 3342685) (lf 4094009387) (lf 4094009387)) (lf 141300197728433) (lf 68725987057749)) (node (node (lf 120407194837147) (lf 2023655) (lf 120407194837147) (lf 120407194837147)) (node (lf 1080961229026328744) (lf 3383707) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 15638143175) (lf 123710025179297)) (node (node (lf 106113677910173) (lf 3326211) (lf 106113677910173) (lf 106113677910173)) (node (lf 66524279119913) (lf 125358553464916) (lf 66524279119913) (lf 66524279119913)) (lf 6375989323) (lf 61029942616163)) (node (node (lf 127004935774371) (lf 3195187) (lf 127004935774371) (lf 127004935774371)) (lf 35738221977645) (lf 121510599237829) (lf 13355938164705535279146)))) (node (node (node (node (lf 17717067785) (lf 59930565189709) (lf 17717067785) (lf 17717067785)) (node (lf 89464347790445215167578120) (lf 3277119) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 139101174472885) (lf 16711885013)) (node (node (lf 954862087519273109) (lf 62129856946281) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3288719403) (lf 3424615) (lf 3288719403) (lf 3288719403)) (lf 13356277955) (lf 123709890928797)) (node (node (lf 6241361941) (lf 68726792364093) (lf 6241361941) (lf 6241361941)) (node (lf 1482805) (lf 119858042454056) (lf 1482805) (lf 1482805)) (lf 58829979607107) (lf 7181492323)) (node (node (lf 3422871587) (lf 3244303) (lf 3422871587) (lf 3422871587)) (node (lf 136902151184565) (lf 138553095848026) (lf 136902151184565) (lf 136902151184565)) (lf 1513262256791076940) (lf 9076870068535266164902))) (node (node (node (lf 1695903) (lf 132507057873069) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123428) (lf 3211591) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4228341791) (lf 12765561280206010400794)) (node (node (lf 88520954929301) (lf 141303419363537) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040452267) (lf 3408241) (lf 16040452267) (lf 16040452267)) (lf 1459221259950268482) (lf 6376087631)) (node (node (lf 6375612447) (lf 901214) (lf 6375612447) (lf 6375612447)) (node (lf 103915996881045) (lf 128654940913716) (lf 103915996881045) (lf 103915996881045)) (lf 1679437) (lf 1876069)) (node (node (lf 55528357437477) (lf 3195163) (lf 55528357437477) (lf 55528357437477)) (node (lf 11584834534455804051482) (lf 131957099724906) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5704933395) (lf 15638257893))) (node (node (node (lf 14161191059) (lf 9298240007368015970476) (lf 14161191059) (lf 14161191059)) (node (lf 129205167038635) (lf 3424597) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568160) (lf 999919527894007962)) (node (node (lf 7969822190145161576596) (lf 811059) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11216124835161333661736) (lf 3473785) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 13893165251) (lf 53332555800657)) (node (node (lf 8191210140627843104918) (lf 1157563659344281824) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16577257623) (lf 1572928) (lf 16577257623) (lf 16577257623)) (lf 14027432133) (lf 130307497681061)) (node (node (lf 1026915284316102818) (lf 3457321) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 846779546229620890) (lf 51133264076821) (lf 16175145129))) (node (node (node (lf 10182836931263069331474) (lf 7449927759) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7315267629) (lf 3375457) (lf 7315267629) (lf 7315267629)) (lf 7121298999747529801888) (lf 68725718556749)) (node (node (lf 102815008776339) (lf 206716306915384) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466419) (lf 105563317338136) (lf 1466419) (lf 1466419)) (lf 15638143173) (lf 123709890961617)) (node (node (lf 123708011454623) (lf 3482023) (lf 123708011454623) (lf 123708011454623)) (node (lf 66524816023577) (lf 136353669906516) (lf 66524816023577) (lf 66524816023577)) (lf 7449862223) (lf 13208337187768711561254)) (node (node (lf 11745419427) (lf 3424565) (lf 11745419427) (lf 11745419427)) (lf 68723839311901) (lf 990910679573217476) (lf 131407546245291)))) (node (node (node (node (lf 630813) (lf 68727060930661) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 3408193) (lf 97318121824421) (lf 97318121824421)) (lf 139100905971869) (lf 15101272217)) (node (node (lf 87421443301523) (lf 62129722499121) (lf 87421443301523) (lf 87421443301523)) (node (lf 3154468903) (lf 3391851) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 139103053717661)) (node (node (lf 12684861595) (lf 1711436585126035516) (lf 12684861595) (lf 12684861595)) (node (lf 33538661834789) (lf 128654135607336) (lf 33538661834789) (lf 33538661834789)) (lf 120410416455883) (lf 7181459491)) (node (node (lf 11476967587) (lf 3490067) (lf 11476967587) (lf 11476967587)) (node (lf 106115288604825) (lf 131956428636256) (lf 106115288604825) (lf 106115288604825)) (lf 132505178595533) (lf 66527500755045))) (node (node (node (lf 1543675923) (lf 139104127639757) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034107016) (lf 3195211) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691405471) (lf 122610379350171)) (node (node (lf 88520954929289) (lf 141303419347121) (lf 88520954929289) (lf 88520954929289)) (node (lf 8781505959783715651750) (lf 3539313) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15369543875) (lf 123710025195679)) (node (node (lf 6375596055) (lf 7382745150) (lf 6375596055) (lf 6375596055)) (node (lf 846776247694688404) (lf 105565599039546) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315497035) (lf 59930162520101)) (node (node (lf 10773348923201055662114) (lf 3211553) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 105016045559979) (lf 138554572243056) (lf 105016045559979) (lf 105016045559979)) (lf 14698586323) (lf 132506789404841))) (node (node (node (lf 14161240211) (lf 62129856929895) (lf 14161240211) (lf 14161240211)) (node (lf 129205167022243) (lf 3178841) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744829) (lf 68725987057755)) (node (node (lf 1269787) (lf 2023635) (lf 1269787) (lf 1269787)) (node (lf 106114751783081) (lf 3219847) (lf 106114751783081) (lf 106114751783081)) (lf 126457663250626) (lf 12986944728738600452128)) (node (node (lf 53330676293663) (lf 1157561459784024256) (lf 53330676293663) (lf 53330676293663)) (node (lf 1107986675349635222) (lf 126456722931776) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 15906480325) (lf 128108474179749)) (node (node (lf 1368103) (lf 3260715) (lf 1368103) (lf 1368103)) (lf 35738222026797) (lf 12544200349672429731860) (lf 61030211084363))) (node (node (node (lf 117108257235091) (lf 132507192090831) (lf 117108257235091) (lf 117108257235091)) (node (lf 90673421238059478307651620) (lf 3514795) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9445602264933327044768) (lf 105181121531399715324264476)) (node (node (lf 837756402579759250) (lf 141303956299961) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3959840803) (lf 123155503644696) (lf 3959840803) (lf 3959840803)) (lf 14564335753) (lf 123709890896033)) (node (node (lf 123708011454617) (lf 3178761) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953526453) (lf 1867876) (lf 12953526453) (lf 12953526453)) (lf 16040730831) (lf 135805726957799)) (node (node (lf 1035923583082487970) (lf 3178809) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 95509714830349899919622172) (lf 990909030104334484) (lf 131407411765419))))) (node (node (node (node (node (lf 141841429446674) (lf 1062978719843958954) (lf 141841429446674) (lf 141841429446674)) (node (lf 26940786663433) (lf 3391803) (lf 26940786663433) (lf 26940786663433)) (lf 103916399665325) (lf 66526426865689)) (node (node (lf 117108525703317) (lf 131407411994799) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686309) (lf 3375461) (lf 11879686309) (lf 11879686309)) (lf 5570601027) (lf 121510733455565)) (node (node (lf 2214830107) (lf 136904835801273) (lf 2214830107) (lf 2214830107)) (node (lf 12148170915) (lf 136349643374616) (lf 12148170915) (lf 12148170915)) (lf 1044953874766020744) (lf 9445746397715736690848)) (node (node (lf 1008911880453062808) (lf 3195149) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953526425) (lf 2064508) (lf 12953526425) (lf 12953526425)) (lf 16040714439) (lf 131407143526599))) (node (node (node (lf 1679533) (lf 68726792429645) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 3547567) (lf 101716705222821) (lf 101716705222821)) (lf 9298010295745849426076) (lf 52233044189259)) (node (node (lf 1253401) (lf 13577312605488242360368) (lf 1253401) (lf 1253401)) (node (lf 7449600047) (lf 3309933) (lf 7449600047) (lf 7449600047)) (lf 8338874188302428700867) (lf 9298154428528259072156)) (node (node (lf 12684861589) (lf 140754468831452) (lf 12684861589) (lf 12684861589)) (node (lf 11363464596172608782372) (lf 105565196386356) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416439491) (lf 15369789603)) (node (node (lf 15235113123) (lf 3211543) (lf 15235113123) (lf 15235113123)) (node (lf 1531963) (lf 131956697071716) (lf 1531963) (lf 1531963)) (lf 16174948557) (lf 66528037642341))) (node (node (node (lf 3422740499) (lf 139104396091597) (lf 3422740499) (lf 3422740499)) (node (lf 58827831861283) (lf 3457357) (lf 58827831861283) (lf 58827831861283)) (lf 864796144299262110) (lf 122610245066907)) (node (node (lf 101715631349909) (lf 9445818464107210014928) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737416605737) (lf 3506547) (lf 35737416605737) (lf 35737416605737)) (lf 15369609413) (lf 1843297)) (node (node (lf 14966595743) (lf 141304224686305) (lf 14966595743) (lf 14966595743)) (node (lf 16577454265) (lf 125356808634426) (lf 16577454265) (lf 16577454265)) (lf 7315497029) (lf 13134568226422340206628)) (node (node (lf 125905692565667) (lf 3227941) (lf 125905692565667) (lf 125905692565667)) (lf 105015911276715) (lf 981901281160872082) (lf 16175145189))) (node (node (node (lf 29139004465171) (lf 7584211023) (lf 29139004465171) (lf 29139004465171)) (node (lf 1417261) (lf 3440987) (lf 1417261) (lf 1417261)) (lf 106115557171361) (lf 68725718605901)) (node (node (lf 10404368998033204142098) (lf 135255098540210) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 132504104607917) (lf 3473789) (lf 132504104607917) (lf 132504104607917)) (lf 14564335815) (lf 141302345490653)) (node (node (lf 10625612834976808796184) (lf 3227907) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35737953542169) (lf 1736788) (lf 35737953542169) (lf 35737953542169)) (lf 5436465223) (lf 1062975421309026468)) (node (node (lf 1324114368627269666) (lf 3244337) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 68723570860085) (lf 119311307530389) (lf 58830516477995)))) (node (node (node (node (lf 13020446866) (lf 68727060930667) (lf 13020446866) (lf 13020446866)) (node (lf 57728185999397) (lf 3309885) (lf 57728185999397) (lf 57728185999397)) (lf 139100906021021) (lf 15101272277)) (node (node (lf 954848893111279762) (lf 1080995317645164718) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906218149) (lf 3506533) (lf 15906218149) (lf 15906218149)) (lf 5570650179) (lf 139103053766813)) (node (node (lf 4093911069) (lf 1121531562716496056) (lf 4093911069) (lf 4093911069)) (node (lf 1466515) (lf 105564391079976) (lf 1466515) (lf 1466515)) (lf 58829040083011) (lf 7181475939)) (node (node (lf 3422855203) (lf 3326221) (lf 3422855203) (lf 3422855203)) (node (lf 16711622809) (lf 128657491050586) (lf 16711622809) (lf 16711622809)) (lf 53331750412365) (lf 9076870068535266394278))) (node (node (node (lf 647215) (lf 132507057873125) (lf 647215) (lf 647215)) (node (lf 101716705222793) (lf 3227973) (lf 101716705222793) (lf 101716705222793)) (lf 4362592303) (lf 12765570287955625001034)) (node (node (lf 84628054252200188107210772) (lf 141303419363561) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16040468655) (lf 3309935) (lf 16040468655) (lf 16040468655)) (lf 55531042021443) (lf 53332690034719)) (node (node (lf 1302559) (lf 139104060407996) (lf 1302559) (lf 1302559)) (node (lf 11363464596172608667668) (lf 123157382692916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 981897982156300482) (lf 15772442819)) (node (node (lf 55528088969251) (lf 3424537) (lf 55528088969251) (lf 55528088969251)) (node (lf 34638576115755) (lf 131956831289446) (lf 34638576115755) (lf 34638576115755)) (lf 1728595) (lf 13282196226605860044900))) (node (node (node (lf 10134659219) (lf 9298240007368016167116) (lf 10134659219) (lf 10134659219)) (node (lf 129204361732267) (lf 3277139) (lf 129204361732267) (lf 129204361732267)) (lf 35738356228129) (lf 999920078253867162)) (node (node (lf 101715631349897) (lf 9445818464106941382832) (lf 101715631349897) (lf 101715631349897)) (node (lf 11215908654132681343016) (lf 3408249) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1630279) (lf 53332690018385)) (node (node (lf 12819095703) (lf 141303956250817) (lf 12819095703) (lf 12819095703)) (node (lf 12819259543) (lf 136351925076026) (lf 12819259543) (lf 12819259543)) (lf 13758980293) (lf 130307766132963)) (node (node (lf 125906229469349) (lf 3227943) (lf 125906229469349) (lf 125906229469349)) (lf 855787295844221098) (lf 51132995624981) (lf 15638241449))) (node (node (node (lf 46731190542357) (lf 61030076833839) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234859) (lf 3211615) (lf 7315234859) (lf 7315234859)) (lf 141300197728417) (lf 53332555767837)) (node (node (lf 102814874558611) (lf 2039929) (lf 102814874558611) (lf 102814874558611)) (node (lf 1080969475564880044) (lf 92369177608216) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 14564253833) (lf 141302345490641)) (node (node (lf 123705863954589) (lf 3350935) (lf 123705863954589) (lf 123705863954589)) (node (lf 66524279119897) (lf 126458065109076) (lf 66524279119897) (lf 66524279119897)) (lf 7449731147) (lf 61029808365607)) (node (node (lf 11745435815) (lf 3309875) (lf 11745435815) (lf 11745435815)) (lf 35738221977629) (lf 121510599237781) (lf 13355929156955920744490)))) (node (node (node (node (lf 11342651529) (lf 59930565189677) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826474012186542088) (lf 3309887) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 139101174472877) (lf 14564368537)) (node (node (lf 1237015) (lf 62129856946257) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 3457383) (lf 3288719399) (lf 3288719399)) (lf 13624713411) (lf 139103322218701)) (node (node (lf 6241624093) (lf 208915598770268) (lf 6241624093) (lf 6241624093)) (node (lf 33538930286643) (lf 123156577386536) (lf 33538930286643) (lf 33538930286643)) (lf 12175256455500821782594) (lf 6913024067)) (node (node (lf 6644129827) (lf 3260687) (lf 6644129827) (lf 6644129827)) (node (lf 101716973658265) (lf 125359358771296) (lf 101716973658265) (lf 101716973658265)) (lf 1513271052884099148) (lf 9076870067985174806694))) (node (node (node (lf 1695919) (lf 139104127639781) (lf 1695919) (lf 1695919)) (node (lf 8560081976655523119240) (lf 3227975) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11732417495893935505438) (lf 12765570287405265141786)) (node (node (lf 84122774184073) (lf 141303419347177) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819226791) (lf 3441009) (lf 12819226791) (lf 12819226791)) (lf 1459221260487139394) (lf 6376087583)) (node (node (lf 4228112411) (lf 901182) (lf 4228112411) (lf 4228112411)) (node (lf 846777897163571364) (lf 131953475846196) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436448843) (lf 57731139264581)) (node (node (lf 55528894308389) (lf 3244315) (lf 55528894308389) (lf 55528894308389)) (node (lf 11584825526706189451290) (lf 136355146301546) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6107586627) (lf 128108608659625))) (node (node (node (lf 10403111059) (lf 9298226494919463764140) (lf 10403111059) (lf 10403111059)) (node (lf 102816082649251) (lf 3473749) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238511067168) (lf 1810525)) (node (node (lf 7969822186296669536392) (lf 679987) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97318524526761) (lf 3506553) (lf 97318524526761) (lf 97318524526761)) (lf 15503777987) (lf 53332555800609)) (node (node (lf 1318945) (lf 1157563659344281792) (lf 1318945) (lf 1318945)) (node (lf 855785096216887446) (lf 119859653066816) (lf 855785096216887446) (lf 855785096216887446)) (lf 14832771277) (lf 125909316706469)) (node (node (lf 1026919682362613922) (lf 3162411) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 855786745484361882) (lf 48933972254741) (lf 16712016041))) (node (node (node (lf 10182981046451145187346) (lf 7449927727) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4094009381) (lf 3408225) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595545776) (lf 68725718556701)) (node (node (lf 120407194820755) (lf 1693419987324829752) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959857203) (lf 116558433779736) (lf 3959857203) (lf 3959857203)) (lf 14564237449) (lf 141302345474265)) (node (node (lf 106113677893785) (lf 3514795) (lf 106113677893785) (lf 106113677893785)) (node (lf 66524279021593) (lf 138552693194836) (lf 66524279021593) (lf 66524279021593)) (lf 14027448523) (lf 13208364209916567142438)) (node (node (lf 127005338427555) (lf 3473717) (lf 127005338427555) (lf 127005338427555)) (lf 68723570810925) (lf 8117540287063797563540) (lf 130307900334251)))) (node (node (node (node (lf 630829) (lf 62129722662989) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 3440961) (lf 101716168335525) (lf 101716168335525)) (lf 7084401006900703232156) (lf 136904298930329)) (node (node (lf 10268893331) (lf 13577312605488510992464) (lf 10268893331) (lf 10268893331)) (node (lf 4228243499) (lf 3441003) (lf 4228243499) (lf 4228243499)) (lf 14161600707) (lf 9298167940976811344076)) (node (node (lf 14832345243) (lf 141304224653533) (lf 14832345243) (lf 14832345243)) (node (lf 33538661834773) (lf 131952670539816) (lf 33538661834773) (lf 33538661834773)) (lf 129206509478091) (lf 106993846205060452603936802)) (node (node (lf 15235063971) (lf 3178773) (lf 15235063971) (lf 15235063971)) (node (lf 136902151184553) (lf 136354475212896) (lf 136902151184553) (lf 136902151184553)) (lf 15101206735) (lf 57731273498665))) (node (node (node (lf 1812111379) (lf 139104127639725) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 3244363) (lf 1400875) (lf 1400875)) (lf 12953575599) (lf 121510733439179)) (node (node (lf 119307817394327) (lf 132507057660081) (lf 119307817394327) (lf 119307817394327)) (node (lf 1450033) (lf 3359091) (lf 1450033) (lf 1450033)) (lf 117111747289283) (lf 123160269373646)) (node (node (lf 6375858207) (lf 7382745150) (lf 6375858207) (lf 6375858207)) (node (lf 846777897163456660) (lf 116560715481146) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448837) (lf 55531981545509)) (node (node (lf 95119098552483) (lf 3277089) (lf 95119098552483) (lf 95119098552483)) (node (lf 105016045559963) (lf 138555109113976) (lf 105016045559963) (lf 105016045559963)) (lf 14295916739) (lf 16712016103))) (node (node (node (lf 7748434236364146507923) (lf 7584211051) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837765199746654370) (lf 3227993) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744825) (lf 53332555816989)) (node (node (lf 50031738724379) (lf 2023603) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030849705) (lf 3375485) (lf 132503030849705) (lf 132503030849705)) (lf 14027382981) (lf 12986944728738332016672)) (node (node (lf 35736342732825) (lf 3162371) (lf 35736342732825) (lf 35736342732825)) (node (lf 1107989974287171734) (lf 128655746220096) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 15906611405) (lf 130307497435301)) (node (node (lf 56627600613411) (lf 3309867) (lf 56627600613411) (lf 56627600613411)) (lf 35738222026781) (lf 12544182333624451366932) (lf 61030211084331))) (node (node (node (lf 99516339626131) (lf 132507192090799) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 3539297) (lf 11879686315) (lf 11879686315)) (lf 9445602263833815416992) (lf 123709890978005)) (node (node (lf 981871590655615122) (lf 136905775325369) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3959840787) (lf 125354526933016) (lf 3959840787) (lf 3959840787)) (lf 1044953874766020804) (lf 9445746397716005191888)) (node (node (lf 864779649745649816) (lf 3211529) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12416622761) (lf 1884262) (lf 12416622761) (lf 12416622761)) (lf 13893198023) (lf 131407277777095)) (node (node (lf 1384489) (lf 3211577) (lf 1384489) (lf 1384489)) (lf 106115557187765) (lf 990910679573102740) (lf 129207851638955))))))
set_option maxRecDepth 524288 in
private def p2438192 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc448d4dc180e20ca26dfc74517d22a2a6dec03110f226645388aae8487090c12386310c5e037c07185150a2230226ddcc930e8d24ee216893a94772b6c51d4423892e153c26644218846008c2104db983360d2419d4db78b7a193a663c9491b6a32844238cc69b6b24ac494869d1a5d34c62d48d309b670e146d8c1f30475328620c8ca09b5f15642aa87609b5b220c0fb878e9b570e141ac4da59b4a36a634b884b124d369666a8da49b4f05ec34c87029b4b249c49486991941368e61b852e9b43157c014869910ad367e30d8b7a9b3b156c2664d9b9106233a6cccb7d0f362dfa6c9cd8f109621346c94d978e421d926cacd8f1092211c6c9cc1b0052364620c892a9b1f249c494841718371a3c60d4d8d873a05f406c4d8b8c3a1c1a6c4c4150671361e26c878c9b0b1e346c1c6ab1a9d36063dd878e9aff2b544794d4f90b624d24fdc9fb1a9e23ca685c1250abe342a6bec2e908ed35ee25e87649af330c44784d7785be233a4b8c971159e23c26bac303067535ce26c88810f1935c600b80d89adf13242ff4d6d992e2b3a6b5c28d005135a61cd890c9acf0e6c4854d658e521e326b1c861127d3586310890e9abf0e3c310890c9abb18844884d5b91d6242a6acc4f90bfd355e62f8a86942b00c421b8997155a28526aac1cf0f921d8a6a9c72311cd35460e787c90e4620bc3b14d118ad23442659c3911965353e4bc8ad89a9b0b7423a499b860a0ffc19b496f806225bc4cd4d4b91d624326a4c3e70769351e471880294a7294c5718a769a8b235c2ef4d438706243a6a0c0fb07ad34fe42180289a7b105449549d395a6274a69dc2b7088d34e61c687d7121d34de696891a9a6b13243b04d33908e2342698c84311a134be4238d0a9a5b2f9c4fa4d2b97ce2952694c8611a4f1c343b84d258e1a1dd2691c70d10c21e6c3b94ce588723392690c1f30f1d347e43b89369a3b218449a4d1b856e00e252cc97314f125de52c891b12ee2ba268cc7b91211345e1c1890c9a2b27cc50e4d138d621b7c688c56b1269343e43a89349a1b0e5448649f395c627ca544cae31511342e4248028936329f44d84d098fa22422683c4c90ec9341643587789a071a44680c4c50be933fe4b98ad093672b6c4d94cfd95a22b4c50f4cfb927215d449b4cf98062039c4c989b595ba26d267bc30b080a0f4267ac7990c2a243a679c81d0f36316a678c51b094d33be49a82a7086d33b6215893899d7219c49a4ce985d211f2673c40b07a13396185835a99c721a449b4ce1928623ac1c1861b1219337e38a8ad5152e1dca66ec4cb0051336e475830307060d6a4eac3e1123525d64ba89d499b323644f88aed157d335e25f85f499ab21340144cd38f8233461cf890a999f21d4666c6b11269332e0aa8cc98d5624d2663c69b124d331648d8cc3959e33065718ae0997f0e544854cbd8fae325265dc6ad127132e6181837d06b5320e64189d4996f073c19b4cb58d5624e2659c2e908fd32ae2de8caa9963216c49b4caf8a5a19525fcc4d717f132b63eb890a995719fc3274ca992f227ea652cca514a5329e4f98ca592e2328e56788f49943105c0144c9f959e2b8c4f9832a993b0c0c1bf835c951b25dc52c4a578bbe2a3455d8a5699370cac64cca5914fa27e264bcae314a532561cc890e992730844fb4c918e2a21ac3b84c8f90c224da646c7711917317c5664c8995a22b4c55b4c878cba246a642c70d0e91320e55d8ad49903184448449cf9596273a63fc94518fb0e244854c7b876628164bd8a0498f31f1c264850898ef1ecc4844c75906e24a2639c615121131c642d893e98df0e54636c94f121528de5658a3698d71c5446c4c69899e1dc2617cc2f13e5319e18188eb07060d72632c94d1211318e4dc89dd955a2772630c2f707ce0c9a62fcaed152131762ad802898b71c343a34c59882200a261bc551186d315e14a824898ab121429c8517096a314e51d8adb145531463b287630aba21140144c4f8b0e30fa626c25d1011312e387880d0fd531260f687c10f25311e47488e6988b1c3c40987e898871c3c4098bf50fd2310656f8a9b95da2a6a61fc2bb007130f638787f0987707740d44c3984ae0f5a61bc553124d30d647283c30c9d30ce39388e698632a24617cae3159d30b657e8071165d2a5e55d8a9697db2fb40034c2b80c21772614c0610655309e09583d0984b0f440a9864e984703ec3274c2192ea2a3260fc963000d30763b387610f9a074a603c0070372301a60dc68d005130662078bfc982f200c4048291182b154c0144c13932630460108965130d303e42e8772981b2584035895f92be001a605c72f0a5a201a604c007180f00844af8adb130930163d38746980700c42ca8c0193222b6c5244bff95221dc25fec83f107a00a25fdc30507fe0f425fcc8e311be2f725fbc81d17eb0fc448c4bf38b0a1b0a5f8c4d517df149c2534bed8062258c56e899297d7264c0184be9922e2f9e4b98ae497cb2afc5768acc97c7126c24b880097c30e2c06c4bdf8f4223ca5eec1f30f252f6e3d388f297b32f1447a4bd783820cea5eac0890bf52f4e3d088f097a3073c3b24bcf96661e8459b4bcd96de1e845b94bcb8c022f145e4c4c90be92f1e5e38ba917621e6c5dd4bc7978e2e8c3d08ba6978f1e743d38bae978b2e145b38bc38c062dea5e0c11b0051) (ReplayFast.packedGroup 6 0x16642804ac195c62b046354f75906224a27b9c5890af6233a7b8c8c90afa23427b7c52b0e5222144004f6d802e141a7b5c52b0b153da63598eea95432aec5504f6795c223d27b2c01701b53d8e3fa87629ec31fe432949f595a627d27afc1cd0ec52a765718a9c9e87046423c4cd391d2334a4c9c8e91959261e7a388710062264c56e89871e86206c40c80209ebb12f42534f5b90723d66263876895c32b845674f57829a0f427aac063015d342e4948d0b12553d4e419883500513d4640588a09e9f2ff44944f4d84aa0f3a7a5c115123526464c880309e930a141304f478ce63d161fc891a9e87246448b83f907ee19c40104f418d6624e279fc06d07f20ca279ec115065126360108a7113193cee46987449e7333fc4794f3782521c0279ac8e507a13cce40789189e6319745b44f2f919215644674eef9dde227a796c6ad1c0d3cae33889169e5305ec23d4f278e1a2db24b1c963000d3c963b084c70d51351e6a383ce945f2b2c5174f2380c20ca2516cadd14593c8620289289abb1f5c6ae4f1f901a2dc278ec19d03b13c6e00b80d09e33068c0d083ce9e2f238c391872704c20f3a78ac0170c420362789c65d122d3c461ec8ae195c62b8448c4f0f8c02243a786c281079d3c2e2d287009e131ab4783c86b126930062cb8c0100613c1612e83ce9e0712f43b04f01857e07741194efb899e3bea77fc1410232060277ec23f18953bee2c685009df322840d582bf04653bde3e9890a9deb1f344854e59903a3bc2548ce5915213bce4a985ab119d32de1c2830b07fe32da778c8a11ddf24646608ab49ddb131c3b04d3f87ae0f3c08e8c1690a3211469f484f909e009c4284e4580ba3912775c2cf006226444f14a3395b628ca774c7470e9a1c442594ee783e60d62772c7a91c353b8e0fc83609dc3009401188529dbf16f4344892b1b6e3b7632682911db7047476ccc3700513b5e390835f89b21e4a1abc35f11be0d5a690c8ed1a413b565728a790ce6246c08786da9c1f1cb44768e0e9da711146274ed18d3a1a6c0144ecf8d2e1a640144ecd88d211741ac4ecb804a009c20f4ec982a6111a763c79d11e6322c3ba4ec586760cdc093808e9d871104050835a9d832d2c1f08b5e9d7f1f4c70a4ebd9582236275dc1c30ec53ae63e287689d6f0a2420f4c93836e324c7214eb58c9e194425185309d671c343878bac93232b6c4c84c9399260c9a758c4970a613abe30a8b929aaf1dc46ab87449d5b049c6974aab95b62aaa755c2f7064d3aa640989169d4f0b344544ea58f361d12751c303067129565698a549b8f371c2ed4a8b95a62a2a4d7cad3135d3a8616684569d3f1f144874e9d921a243c3e8895a9cb720746948e5b122d3a6e04183389b93372449b4e99885611ea74bc7ff07ad3a5618780fc9d271c84748c30311cd3a3e1ce84749cfb2b8c73e4e8d95722882745c8eb1a1134664748d1892f723a44bd4e898f7e243a6d9c7c31b653a1e0f6878e9d0b21843b84e8388560d62740c3051aa539fe3d9878e9cfb2b8448b4e7b8d5a24d273cc8a715732aec55c4e7791e235b42ed4e758f6a1d82739c30911cd39c63e38d349cdf1c840e787b70ec939b64068e688b8f002400685c69cd71f1c4684e698e1e1d1a733c7b70ec126564ca8030991b32344784e658f621d8252cc1650db6296447c4a7b94fa29ea731c80f122d380e00580fb1c05310662087ea879b23942968c0b079a19523bfc7610efe129a730c80b0ec5397e1f3891a9cbb2f6c40e8be89cb7317c56f4e5995da2aca72bc88f100139565f488f29ca71b6c728c91b198229da727c90f0712256a726c85d0e2a1dc2725c30b079d391e0308e469c93020c19e4ad18c122b42723c4a90bf5391671188e69c8706dc62d4e419a9e233271fc60311e138f667683d09c770c2c1e84e3990161d1271bc60317a538d63028e3382ca1b6a718c07106552a565698a9492f71efc48445d791b22afc4bd89f1150e0cac2eb87489c5f181c716c071194b32942ee4e2b8c0e01c46e288f69c5310b449c4e278c0e0dd447a4e2586060f42061c0cd0186017a711c00900161cca710c4a10936140a568c37502ca23d436d8a5994b22b4270fc3d9123538760db832e990b06dc6424d1791d6345a70dc2cd1141386642d88ca9c2f171407e4e158732242a6bccd790e8d384e618874697cb23645f288f69c2307e43cb4e0f83f21e4a706c6831255382e42f8e09885a24da703c85f12693816429892e9c0714c432a4e01885a32ea512cca7065d25e64bc8a249bff2f9c6f14dfd90be374a5f3cbe7151537a61c18de89bf71e744784df986fa11fa6fbc7ab11e137d6355864c9be719b448b4df1928e24c26f7c80b125d37b62d985b5181137ae0308d749bd30c0c19b4de78e1e205425887449bcb1ee44a0890a9bc7204c48c4de187b20cda60fc70f101a1e9c3a2496395ba258a4b2c965095e307a6efc1631827304c0184bff913e2acc5768bfe9bbb1fc43f5853d0a2d376e03683289bb321ac3b94dd786d20bdc1ed83269bab1f0c3c64985930a00826e9c42b126d37461f8836912e725cc48d4be997d22b426e7c0710bb9373630088f09b970dbc47a4a5785f6257a4b0ca570e89257e4b0895e9b9310ac1ec847a9b8f2fa452a4dc595ae2a342ee497395ca25cc56888f492e3245c4b88ae09b87)) (q (ReplayFast.packedGroup 6 0x2dfa757c8eb07123abc486503b8f72242a812c8eb204940e64bd8b5ca06f23ac30c9024a06b038c60450339c0e2c7a7fcc6191ff140c61c48ac8a05f23ac1c4902d8c2a2432815d01d0d3a1a6c814cbfd194224a27f8cff1204f10ac8104007896a001c5184d5f8bba01c46af8af8a04b0e3c486502385ee28a2810cfef12713fe61d0890c9fe33fe47f88b40a007400c072501f871e242a7f8cb2b1fe22d9a80ec9271256406e20c8bfc9fe33fc45be5019886610b48024ff196f23fc45895017861a07f27f8cfef1fe218045bd8e290c0a40565aa8af90742352a7f8cfef1fe1404e0b3896d137d29060b38519148226fa7f8c1b70b622e1c5bd8e290cb22d548098a77127210d42198389200a0dac7f8501385ee28a4808870d06c62dfc47487bf1215404617b8c9713e628a41958eab0e221c4c039806b07c6257c4c2900f8cd6403625885da947f259c51f500b94521c345bf4ff99ff22e12804c9bd02cd3fe65a08fef178a3fd42248ff906c60e1c47a8acf15ae29ec49c843508662cac17b8b1313e640245b34ffd8e223ff2804d00900e20cac0db8b7ca0132bf48028afa9ff32f147fc8b84a00f26ec0b350058b62196436c86db1a22262c4df8167020e043431885dd14aa299a7f8c939200a29e453b89f5144e3fc47555005927210cc21a82f70db21b6c688815717d611e451e83d919423aac29a89f11416278431787110e1e14627fccff91681400e4da8bea9ff33fe4800cb131fff0db45954ff99fea2cac7fc8b129ffb1c4c5f64ff99ff22df27fdca3d0a313fe647a8acf13e60bdc49c8433086a2b5c53d81b7064e0f641f283e308f2055c5b38b7b1a271b6c689866b18253fde7fb837306d22c2a7fbcb0f06da2c9a7fac9391fe710b45aa4ff1875618c2563c3db158d3fbe5bd86ad16f13fb612788049fd72e7c32e8b929fd315ec2c285069fcf2c3c3d48b609fcb097469f4fe391e63f865be8fdf8f562c4a0adcb9f17762c1c36d86d902c2056c7eec5930b22304a7edcb8117062dfc42e87ea9fb3022c20983389faf053407f4fd590a200a47e9c4cb0ecd3f4615a82b903513f3e0fb87969f9b2ea46f18bb69f9709747a988029f933d4c4004fc7806e16047e2c8091576097a7e1c7bb0f1929663d58a589f83161426e4dd98e2a37627dfc85d0fd13ef60a680fc9f773acc7dcc8130e893ede38787449f3b3e745da8813174d3ed62c4888f1f6700cc3614fb18e621b0618388e68d7f1b0401a86be9f5f22bc45b88009f5b16fc39788e69f5705440524fa9898a14027d3c4bb0a013e967718b849f471cac3c64fa18f521eb45d44f9f86720cfc18381d49f3b203c40e8ba48207021c2fc812d0b82040a7cdcb21169e2ce467b8ba89dc73b8c5bd4f998e5e3e46398800e950b2a147c889169f2f130c0074f958bf604a42fa4f93861217044734f9192320f9c597865d16593e3e176828b1f0b09fc4014ee38c122be275ec08901a92b4e004830915a5369672f8917103a2cc2694c78f09da1e5a67bc3e7103a2b6c649cd2d123131264008abb10b12bb600781a106b12b8e3b38aa5833a2a9256ec7ad11e52b6e0db8c6095a7020c565c33b06720a340ea4a85950a245a564c6151d112b1e17b8365036e0c9a562c52d094d2b0e30a8abf8f96243a55dc801050a2022556c16506e21162552c28103a52a165a2865d16852a0e0da8c5a95031e7c6494a7d92963692538c79b1a5129964768ee294c710e467b4a5f91d2312250cc2a91f09008650c8020800f286400349839432260a018ca71006125ae538896a948729c452149c1955a27024c5caad131525b6556896c92d32ab44b44a41955a29024b3cacb12cd293e5658a5e94032b2c50049c79596271a4d4cacb1351268e56589a293032b2c4c0471f95ba1c7a180cadd0601291e56e8aa4947b2b7451e49d995ba27624e2cadd1389268656e89a093332b6c4cc4a1195b628424ebcadb13ad272e56d89ca93d72b4c4f54a2995c63af2249cae30925289e5718a64940f2b8c50349e195da27824c7caed131d282e5768a6293df289c505404d94fa01322a5cabb0a9509f655d827c83332aec0cc48d9959223624f6cac711b127ae56188d893c32afc46c49c3958a236238fca810e3d2706541871e933b2a1438f45bb949e16ea2a5ca470a95124e5148492860327b4180499993d60c024cbc9ef060109f64f0827c8333270c0cc498f93820662026c99d009900c64cc80309317265c0184021931e00824c4c989004125b64c58020800f25b4003496b92d6001a4b4c969000d259e4b380069f1b1e843cc87a5163e3e2e0e784c90eca23843928727001e020c2fe88e3067a04ac3b482911f13157c0144c4d8e62313272dc79b1cb5355e3868d568eff1cac3bf4f8397b22e7a722c05b1c8938ae1b78e2a9c0717147014d95929236525e5c8ef17953b1e3868ec69b730c346dc4d058e2a34126aec3a31ab93b5e3da8ed699a31f346684ee3861a3b8a78ac3a31e293c864768f829dcf23b47734ec3870e3b0a673c30519cd3a4e4768e929c871e7c7214dad8e5a36b26d3c94b1b4d31263968c489e3b0a0478e4c57928a3c82134c26918ad3ac62a78eb09f0f1f344874f8584fe0bba7c1c30b1dcd3e060b2836708a93dfe09586a91efb009c2144f7b90be24da7bcc52b0c993dde295880698d7) (ReplayFast.packedGroup 6 0x1aac499912b2252282450f911112560f6475583b513f20374546864f0b5e23745aa84550da21b346af51118d1e44441ed8d2f225944ae1d3885b1252249c1ec868f1d56107c4f9828905062874895885b225a2d8442f886116be2d74897c729100544b622982cd170544ae3e888c8a22334bc5fe9110a2532a2c4fa8eab07b20f6c880892aa2432bd488fc621202944660db911f2232363a88fc1b3035a06dc88f86b32242449e5be88371082448e5c1885f170144860db81ab10b60e9c49489270d1e107c144912316b64474890876316c21c84892c86116b9448e494828907b224cc0db885b224627cc50e845316fa0b348908b82a24724a414483d9036606b40db885b05ee189487a832900d62df48908b83059a217c4348453143a281c1da83b318c7039c631824aa2431f14464511f85ee24e4475842d16b64474485838f15ea446c41b884116be381c5b0511b9252249c1ec8657223544765ad90a70f8a21845b0511b8c0a01c419489f9151a29ec6e785e30db61b6485481610a7e261288cd1071b2636545fe9113974e217c5d2511196be217c5b0510f926a1aac88789370856442488682f71b1e444c88889f0a22f1efc63e51119b1e441c5fe91111dba16bc4f091158e1e2e02888c9252221444e75583d9125644461c4910aa21f2c4c0db9109221b364c5be510b88ee0a2c60d51099fe624da883c68f1b2144163d4879f1b2a2c145d791038c4225ea880c80b0d1e306c5fe8d2f109a2d7c5b08b5b0e1e06dc3d48746a1ff01c47c08d15065143f65fe90fb8e62094c40150f79b2a2c7c42f90f6a1f30f8c17b81b904d62c641d98d93085a2c3a87bd029163943d617b83e5219b01cc1944edf9fe2433476f8b86a1e7051c23d50f1865204241da50ef8fd614f43f8507f8eca1d840cd907ea1db26d44ec824b076e00fc07350eb93b22faa871c721105e438a874c72310761d9a873c4c90bf9439639090e38f621d8a819cacf15b227cc503897920653b7e76f8b66a1bb207c2c9889ea1a31c3c40a87eaa13f06dc3868e4310ee427a825c70f10e6412a821c1670db940ce17b842d07b6434276fc5bd0d1240cc76f836d06ca2d8c8218edd1b2a1aac86d4edf8d12249c7f386ab1dbd3f9e819868912560f641d38939085a3f9c86e90e11b2640ac6ca8ba51c0e2e9a870c1b70f56437e4fd8eaaa1bb410c6ca90db9c0e2eea7f3c6891256249c148880b0b7a2d8c20f8edd023a049c32985f90bfa160430084a91d6223d441b8831159e2d6c7f38a8921b306dc3a650338d1216f476e86ab127210b4587902b1b2a40cc58e50d793ea33fc19488f500c218042fc50cd9fe243345c350d5977a21845d950cda19a2d9a869c2a119f1434619483b508a63e0422a803f020e0b0403b89a313293b7649589271dba193a867ce2916a5415e01f9056a0534074346868f205143361d390c8a197160475850c98d1224ac49382910b7a3b7c8638127005230dc32980511f79431e2de86890c2a17e2862c6b70d6a423c860c71d12c643045f550478b6223d45678c97144e176c318862f127224d407085390ade411a861c87b0f19430621990bf90e624da85ec60112f5418e5cb9063126a1ecc3e290bb973221845ce50b98952177a85bc66f0cd6304285ac36d20f30bdc83c50b3865642c646985d10e91428632d8c10925b2004850892ca15f122425a50ad835a06cc6f650ab899e29c252dc6590b620bdc1b580711b9e294452d8a0b195218c41d5832899370dac0388c9b1b9d42a62d985b512bd429e5ad87b316b9373e3028dcea14b38a459350a38b72259a850c50b2121427e3a4909d97d6151c608509b96be4266494892b0d3a2ff284bc547212b20b40108aa8a1270b4c10d50918cae18ca723ca8913e61d24723832a83332b3c0cc8ad4a11f1c6c846c5b71451422e0b386e083332a5c17b8715145216e42db90890ee621bc4ca8967048e06b40cc508983c2077c5f650878e4642164178e70a10712a4840c7650ec241fe14781d2a0fb2c8482c8bbaa0f70b34229507987c641de0d98326a09b20dc82690759da2249a839c7cb121141c62dc85b701c22fb2826c84d0e4624a414682830ece200c40384c30b06368a2b2c9eb0c5e18c478387170a6e159406f8519207f28ec4c2501987b224c27f8cff1209a2e1c81f8bc51fde2d9c5c28b1316f22cac5bd85b10cb20db447a8acf15ae325c5138a7b0bba18c449c807101c24062837c36d11e941b63908b5316e623b442088c90f1e1d8c17381f903a541ae5b88e0716e540fe7f787cb20c22e0449c903f1fe541a65cd8f071731419e5b790659e0e2dc2831c939085a31f45ac50618e4620dc49389290ec2156c82fc12b0d4141763e58c7ca0b738a45ac5059859a0d942294c7d91d631f282bc0e700ee268c4db505590b6231a829cb5d20562eb2828c7210f6623a43c6504d9fe22e1c7f78939126a10b45aa902b1702381c4358b83209a2dfa827c7210ec1413642087b120831c8469a4ff196fa0e9c7f89041170e3fbc5c28b1316560db43d58fe3036e38a417b8acf16aa2a244f9902b064e24e449a8b8107ca0f8c21a84330e1e21c4825c74717d620546085049886a411e2198c12a08b238c1ad4fe386da3f8a821d02b176d41067f78b871c522d548158b81207f24d4703886b207b2e0c47583892076))) (q (q (ReplayFast.packedGroup 6 0x92c8c1c987126946063008bc8a2fb10b4219843522f945fe7559079035a30225e5ce5f0ce2195c7a3842d086610d41f38b67170a16f48708b7d179645f647a8acf13e641e46088beb0d62458a8bdc4c30be945e60f38212a2ef0bdc83c832912da00fc4dc80e68b77000400285baa2c729e44de916317d545d665390b4a2e729e44dc89b3131626ec35891639a22059c36f511f8ba2447c8b18b7a9cc30bdc1f3886910e621dc1508b9d17362e641d987290f7228244f789f515d63aac56d8919035639845cb517185ee2b9456f89f513d628141da83b3032e1f94125801b0366039c8b7c06b065945b667d916b85ee0f9c4c58991137245ac72f89190cea19dc4c28c7ba0f209bc63d89f0a2d70bdc5728adf13ea28148b283b48fbf2c5c17b83e7173e0db48708b9722d22b3c6608a0712320ecc49b880b0fbe08fc42d914310062e6a8b4c5c91f05458e17b83e70cda397c56f8a05076a0ecc49b893905421acc8b191690c0a2c4c3008ae50c4a0f9c8b58365202945ae15089f505ee3aac83c832922ca06b42e589b913d627743f2824aa2d319b472f8adf12721ac4359893707ce0bdc50283b305420ed457289f514aa18948ac898b17d626e40738073065a17740c69138a2cf01cc19651638d621acc58985c90c4a2f148b1516585ee43d4194806b01cd458e3368e5f15ca27d452a82f707ce2fac4da915901ce01cc19685dd035a44e28acc5b500d61772255c66d1cbe2b9452a8ae914f627d417b83e71d5643d483c8329035a01ac255511f8ba245645bd8b1322c20dac57c842d223d45863368e5f15d229ec57289f514aa10b4219843505ee0f9c75590f520f20ca40d6806b00e212ac8afc601202945665898433086a17243129159173e0db47c1915d86da0bdc1f38acf159a33044f98a071cbe246485a8eab21ea0ca42a481ad00d6173c4c2898912ce27844d989d70e36039c8adc24b076d456675b9154a2af1b6c49a86d902ae15ac23c847d13220a244dd8427020a059a8aac66d1cbe2ba453d8ae513ea2954219843505ee0f9c75590f520f20ca40d6806b1a2612ae25591118d624442255c99109562faa2e8c5d11655454e7ee86d8a2a323a43cb514f966e2184599514d966a217c59b514b91d641ca8a4c92b1252213460d40698c0626445f590b7227232942ed84b1095e26140348962a28f180c4c88beb216e451c89c8ca4a28f01bc03284ab930a12ac4b14965a28a27843a482fd12c94516389871112c517462e88b7aa2871c843919141973221ac5cd501f91d6407a539c96f14e61ae289fc5450bbd44f65ce885f173517462e88b86a27742dc6e791398b6616d44b14045808a026a89bc4a90ec944ae3918762a2432ef46478bb2a22f068412f4ff1a022375a76fc60311ea2b3c4f9907921ea2b5c53d81ad202244ac21a843312660a922e8cedf0ba23fc287fc3db21fd41ce3109072a21b0cac3878cd89abf1c3c4f08a870e8d174658985d11abe3ade1b68b849a2717245e245d19abe3adc2e88b850c0623d4567912122190a96301911702ce344a108c2f70c0623d456789f3065601c4035907921ea2b5c53d8ad512ea281c49b89390d661ac415290f913222fac4be89bb13c626144da90b702ce039c37083b90b26064c00982d304210a9614d82a1054a08441dc80e7136e260400947378bbe278438787130e1a1cdc0f388790592084a89ac0dd0c9d44ce14d82a50425449e51485df0912267287cc60311ea2b3c64b9126a023180c47a89390d621acc49b8acf13e643d45038c97035a0bdc8088a07192e06cc0d681b705ee19ac85b90ad131a2fac514887310ee0a844ce848907660c942ef5011a20a40442d985db21ef1224514501192d2259c4dc899501ce44ca2e8c2f71642364c3018b1911ea2b3c54489f321ee0cac80888d30ba21d2c4058d8ea1ef180c47a8acf140e364c58c90f9036243dc895513385420ee2894c1b111ea2b3c4f990f5140e0bdc8829133064a44a2899c8f5159e325c65285e3215212c44c2513181ba0ed2896c99117d6261485b84b10bc544ae30188f5159e27cc87a8c97126a24dc35986b10866449e4c8899517d6261485b84ab220a259a75bceb716a944864f98a890c060bdc0db87ab21664042882c5b500d63292255c5b30956176a75bcd5f220a10b41ed89371d6e449c8708b84a20333fc5044eb7885a0f6c6af910522023adc7558ca913e62b6450e84550da2446a75bcd5f220a440435986b1085a24dc1d38929124e1a3c75b85c9178a06dc42d83db085a448465489f315b2287447a8ba920fa1f1c464512187b610b417b862521ea0ca40359121141244a61da90d30765448667f911b91ea2e12887c4a90ecd440617b8939086a10cc2168b630c0623d45678ad7151227cc53d90f520f2344c88b816700e2443c194910122330f644955117937626f44c890b72223344436c510f80e20cac0d6911aa217180c47a510585ee18945908b0f0c0610b41ed88f5126e24e456786b30d6227cc50390f506520ed41d9806b21a5357e17b8b131abe0d941b59121220e44146ca91111b1d4416883836b06c6363c49a86ab221a06dc8828a87126e10ac5fe8b810e1e27842d78edd124a442a882c80b220e44143a38bfd222e3aca6afd10f1abe363c8838d9522232ff48914d5f9626443c88c82f71fea) (ReplayFast.packedGroup 6 0x6ac0d680611fc62ea457680a72322018c7d2919d8d5a444436c8beb1822258c29b85b70c5d2bb65b186ad126a216c583838722ae18043f388e10b5e237447285c10b7e18bc4f58aed0a161f8c4048bb6a2c3049406d4fe391ea23cc3cc916111c2341c7f151618c021f9c5be511f85ee0f9c88f8cbb16d219b472f8adf140a0ecc49b893919f60a84359916aa23f10b4255916116d22d4c32e86ad1cbe2b944fa8adb126a2db463e87b30f8a2f665b7886116e512ae2558b6916ea197472f8ae519fe2f62255c433086a0bdc1f3866d0956397c3018ae515be2e4c4fa8a0b0d5a16c47558329126a18bc4f581ad00d6435e2b7849117d940be386879f0e91398609b91768edf00fc02183b714520a7c4ce4045a23e18942e88045162e2dac2de902f19f20db41b2836b173e1dbc5ac4cf985ee0f9c86b8b9f18f62b9456f89f5140a0ca41da8937127233ec084803f1cc204e467c4c7b85ee0f9c72f89190a9231ec8ca810b022a0ed419489f51411435e5b582f707ce29a486b8adf140a0ed409c8938a1af0bdc1f38e5f1232195c2a48c7b21ae4654504810b076940be5b5842d16b240bc1b6836b173e1dbe3b78afca05f10b45ac843516d629a48178b9ea32b19e481ec96d14d529a65b582f707ce43845cb8a6915ca27d467f832911ea018430087e694d32dac1f390e1172e0bdc72f89190cae435c50489c1022a0ca46548ad9230223d24e0c54905ee0f9c33c8a6914da29ac4d9802120f209bc40d89f119520edc56c80e711e60004001804b0f4a27044f04045a23e17440228b1316ce46541b6836506d640f45c251958c4a0bdc1f390f12329466e49c918da31a43c617b83e721e146663048dcaa32f189417b83e7232b46545728adf13ea281419483b5127200fc35980e7136e268c8c78076a32b463449c51938b2e1b7a878cf4715ca2b7c4fa8a0521e146467a38d2d1e7d463e35886b305ee0f9c8c68ae515be27d45028329076a0ecc49b806321a5463635886b307ce397c48c867118f630444c68beb154e24dc17b83e710e60a8443483b3105628244fa8ada98f70bdc63d4d4b96ea0db45ec82f707ce2b3c66089f3140e397c7a383b5127219c43599176808b2c4c88f85d1008a352c5b3836b231710b481e518997ce24628c2cc111eaa2faa8b9c7c518f9152e4c5854b134a000403b516385ce234288dc9351a1e216c5d888ed0f761ca4464878f10060aac17381f904bd352e2e8911f1d6e011254cc1b306591db605080388b1f0e246a54045891e0114300842d086610d431282f707ce1db44fa8eab20f20ca40d680610b1e3cfc055806316ce16f42fc86571cbe2b9c56f8ae91542281453d850f0dba24d46888fdd17d62f2c43590ec8f5f23ac561458f8c02163a3b6c62514122b9425b8e5f13ee27c436489750ed9163e2169014808b1894022911b01530f9c17b89f50652018c79f8eab035a2b6c83c89d311de10cc21a916315ce2b7c5748aa1140a29ec2878935015245dc4c283b713ae163c4c840a9926a10b4219843505ee0f9c33891110db61b640188beb01523f744e889e915321ebc876450f886610d417b83e70d6224cc4ca8beb12ce3044876850f10321c6c3f4516387ce0bdc4fa8f3f15b641e421984351cbe24643388985131a264455386b1126a261c433882aa23710b45b3903da02a3fe630c8af89eab1ac48888d110ce2404c36f499d8fc2092a022c62514122b9425b89f713e227e44ba89b1133a397c33883e712323d1c31280450edb24d4312876d1a1e219c2168bcba07a2d523b6c433086a262c5f589b90ed90116219843505ee1ac4366898b17d626e44d58c1104de0edc07380451ea9267631284b713ee25d44f88ae51cbe19c432b83e712323d1c504842d086610d48b9899d22c61db449a476f91d63fe23b6ce5f0ce20f9c48c8f47086610d417b8c11130e06cc137882904ea0edc073804b0002000c4f0871f0eda1dbc109499d886610d417b83e70d561ac45f58b67182209bc1db80dd1b6d12de5729184891f0f9c17b899d15ca27d419480611d5606b40d58adb20f22ba453d8adf140a2b9c5508cff086610d4312911b179623cc25b87ad003a19cc033810d02120edc24791878dba460e6888c00891f33fc47987990d6224cc018899513be259c125871b13d6123c3f4880b16ce2df4804c4c90ed12f2e3008b75175216f43f3c4c90bf512de1f38ae513ea3aac0d68adb05ee0ca483c8ae914f62b7c5028ae7086610d425b86710d9245dc6088985126a0edc5f589d70b1f21c412544b78c1210b42198435096e30444de8beb02ce1ac468886dc896f18242168433086a0bdc1f384b7126a152c2c788710dba43b4804454b93162fac4d290ed00ee010c01f89eb0fca0eda25bc609086610d417b83e70d621b3c4c5896f17d6269451890ed00ee20640018043007e12dc4f583b70fce152a3d7c86b05a61ebc0f38218933b10cc21a82f707ce397c7a386570ce22f2c4fa8cff1d5641e41948adb035a26344b68061134a461c30086c92306182403b8003008626744f5518396ea16f42fc499d91e61e948c1899ca30f0bdc1f3832900c22b6c47a8b75175216f48734bcb9796461c0538fa4a30f18948c28ca915b2446a8c2ca091cbe19c47a38433086a0bdc1f38eab20f245dc0d68c11131a0edc5f589df0d62)) (q (ReplayFast.packedGroup 6 0x19ac5c9836d0c0641bc67f917c854b24e42168433086a24d417b82a5177e2e4c5b189491776381c4338ffd147a2f14160c5b1200a29e453b8a5513d6289c2ed862f091214e428c42a58c063262108c6ad0d661ac458a8b9516d22e4c3018c9b20c641bc845821115ae10cc2168ffd14f6262c5ab90b7137e25240b38b911fba1b8213ec04505823fc45898939085a10cc21a89350cae0a941b5827d16ee2dd45a986091b96418c4a48acf16e641ac54489f30f5a219c6ed8beb182214d42a4854519421cdc86c8b6c8e6f20dc497427d86d624e42168433086a24d431282f70c0a19bc33580711a262efc5b189491776381c4338861176e2fac4ca8031176226d485b89cf155e1ca41f181b3059241e44fb89f113f225d45028a8d0e6e0edc13e80e7112a00048bc473790b608fc1208803227220dc39b8ba89a2701c4302836b127210cc21a893505ee372c8318acf192e27cc19581b7035a344c4c68d0f10e242b489342a5927210b42198435126a0bdc1528b7716ea2d4c1b6894916e61eb443388f313162b3c56b89bf13e629ec5e290b5205a3cf61f28f3ca05b059c7ee86de854b19bc5c28939085a10cc21a860320c60a927f8cb13205a3fc28a9c9331ffa227c8a5c54918213fc67f88b66a1af2fac808c9d904953fc65c286c90d62189483190b71ffa084264dc6b10d66344c219901084230db4301906f159e27cc7f882108583189417b80450582435c49c8435086610b464d8b2316422c44587836f0c06372c0388949159e2b5c58f89f314f643d419486d922530f8c7ee4c9b927210b4219843506d6056c5bb8b7516a618246e5906312922b3c56b8b7313e629ec6ed915282b70dac49c842d086610d449a82f722522efc5b189491776219c7fe89b502b60f8c0d99079193627c42da9139140a09041db801b01cd056e1b5860500e2029c0ad8a7914aa27d489d9143835a0caa894c6051b96344c56b8a7b2221435e31282f70d661ac48168b2316422c441b786031b9601c45678ad5192e27cc55c85e321ea0ca419584a907b60f8c0d58b0f12922c7c86b8937191e217c8948b1b163a2c64394911f906e1d9a86bc6b10d6610cc4998ffd13223f7460889e30a8e0b3c452502da05a2d9a6edc2f707ca376a816d02d21ad43fe17b90fea1af18948088b848e3f000c38f501180e218141b582f71b962b3c4f99011065540b635986b108662e14689c0710c0a0dac17b8dcb20c62b3c64b89f3065606b48a342c1962601141608939126a10d4219842d10b6344c5bb8b7516a60db44a48b7320d61eb4433886111e626445b78cff13761ca45e2902c9a27344c64c8b84a05b0bdc5048a790db6059c08283e5020e2ff476fc3b7047e200a64cc939085a10cc21a906321160a968378ad714f60a92160cb67008a2f14816911f21ae287c50486b10d66189417b8edf07b60d9422983b505822fac4da80e722ca32648ac4edf8c4a2e14108c36d1dbe0842816cd13223e435c816511f99fe41bc5c250d7970a422e1b688f5185e43d2816ca79205a007c5c28bc306da45f2831c36d22e940b621684330d621acc5c38b8517862d544a48991205a2e0a81bcfdd211540b67ee89bb2115401e1f4891904de0eca7fec43508662faa7c1c82915051436216850c9e63182447a4045808a2caa520c939086610d448d89170db244441f485431825174630b8bc88a6f2b9456f8a0b0c6218bc07183b10ade3ff44f5450d87c2059422a40a98a1a18ba022cb13008a4084054836b06da011417b85d1086a10cc29b8b89173e2bf481b8fef16d6198c2d88e5f15ca2b7c4f58a0b0c5e18c449a856f01c62fac8a290628a6f02a41b5836506da0d8c02285d10a6e462c75b80a88a6f10cc21a842b074e244c29b8eaf1cbe2b9456f8ae9141629ec7c186ad126a29047988b5294831ab452a843505ee16c44f5862f0c6215bc3f1849101be457c2ed86db0db214fc5204f8396ae3fbc798d15f22ad3abe3368f308a6f10cc21a82f716ea2e4c7f585b10d5a397c5728adf15d227ac5058a7b0c5e18c449a856f0fc6124406f896f131629144df851902ce14dc36e40a981522c4a3b7c5b100d627ac317819121ad02a602285d101521dbc8104bcb959e281c1da862912711dbe5c4842d16b2159447583890ede40b45b5476f85ee0f9c3318e5f15ca27d41948adb00e22e5c8a58afc8acb2e241f383a7173e43845cb85650ede32a45758ad9150a23cc40587990f4a41045cc476f87ce2e7c8708b971712159475581ab0ede2b9467f88f30f321e945cc8aed8992365a3b7c3e71d5606b40d582f7065241e45cf90e1172e2e242198435074e2a1472f880b0a9219a4608898d17d6277c55386b515da1dbc8bf908f19d620aa576cacf11e624d43cc91430ec51dbe503876e8acb2dac3318e5f15ca33fc7c140a9808a17440548cbb16f102a688f842d15da23bc0548ca915d6397c32e8eaf16ad02a688f8aed085a10cc21a82f707ce3aac83c8329035a02a432e86ad1cbe2b9456f8ae9141629ec803919100c6467405586dd1a223f745f58bcb12c616dc2b250079cbe2ba453d915f096f444436d8991021a401a054c42d16ae12dc475903707122bec486860101512bb62168433086a10ac88f82f707ce244c1d38b790cba397c5728adf15d227d467f8a0b14f63aac83c832915b6) (q (ReplayFast.packedGroup 6 0x10b41ed905887730ee47f1c42d20410ee6022815b128a25048be83b916ae2bd4356893510c223ac7f1517d972238045b043b9808a0ee40ad51698a121d84282855921fb15e42d643b986d625044a290fd05ee24e449b8cfb0d5a1acc5ab8b9107b63e041dc8869143e262c4fa89b91bb60ca403180e6a1fb23ac4a08945085a2d5c5b086ad1c0e24d45af885b10c22d74564872911d6240c3c7834103f2239c7d690318b82003a32dc65b170d29a647490308cb729a449b815b074e216c32d85bd0d1224e43558ff90c9a36dc2fc85f50a9e125c816808700fa2f0407e8035001e43f47584fe3871e2b245ae465b808a056c4a08945074e3f8c32d515591d22b227f1c689077224e406e86ab1b6d196e32d8b6094d3056c534804495330bdc1f18a9899f323ac4308ac91765326630a8bc88cb723ac34485bd10b6217c32d4a69885a2d544a28b868fbf15fc298465b90c22d7c5ae87291931159632d864c891f20bc3b0415b970a056c2478b1706da15943128a6916d645a43ef8435086645722b2c565204129a62e4836d0c4a16f467c843514d1123e2478d4b86da2c4a247cb1302b612ac7f1848f1976352a255c66d2216330c72f448f895645542474fe382b63f8c3568b790b92123c87885c9091e465a7f1c5c907ce438417b8939091e2de432e8e5f15ca27d467f8c61065206ac0308fe2a2f31d9c5528806a2eb2a943b151658b8a0c3c47351538f621c8442087628cbf197c8a94f81885a0f6c7c04c858bea2f242548c851751056e0ad8b7aa2bf0c348abc73111cd30ce1868c32a2a7037c31851278c6214ec31b415b82b62e12869c5190c6d326664c84b791da1ca425b50ad8a5a003a0adc15b170d38b60a6805e82b7056c5894c9991ce0c3c186800f1f8e14b4361865b829a194a25bc5bd0d1219346db88e70a5a016c152c30d001d056e0ad82a5008a196c64c8e2d096e1afa821cfdd208512de1b687ad11e62b3c4f990b515ae29ec17b85bd0d1212dc30085f900c20cac0db8bc916f938b602282a51c5942860b38d65931626fa689c6df0a821b6a64cce2d06da18246e58acf15ae29ec83189351272224c3d68e0710ce257435f8a8913e6376c7fe8c11086610d47ee86d90a8a152486c85350d1232845c0873716f9196e152893902b601146898d6519320db43d688f3159e2b5c4f98a2714f642d449a886110ce381c42d8939085a10cc21a8ffd131626fc5c08b7f16f21ca432d81050cbe037c5fe86332097142c400465b9fba30440b3865b0db935960228d651c593fc60fa83589acb0db43048dcb159e27cc6ed8ad714f62a2483189351272224c3d68e0710ce257421984351fba3ff436c8c110cae196c2a285350a922e3c86c8ca10e6e2e2a689c36d126a216c49c82f7074e16f43448db71fe2029c3048dcb20c62b3c56b8a8913e629ec6ed8d13205a17f471687ad1c0e219c43084a9086610d47ee8ffd0db230442a484e109ea132486c8ba31aca2e92819cb8116fe35964768d64a05b046c028808c9fe30db417b83a71c5a1eb44798acf15ae27cc53d90b51a26180425bc93510ce24e42168433086a12da716cc99127112de25b898b13f226fc81642a5854a2e121dcc2f707b63e041da8a0714390b06650892e854b2e1c58982a506de182447a8acf02b601148318e2d126e3fbc1b789f31bb6281c35582f70d1236dc06e83b9076a0f641ed892f05421aac34485bd0c9a36dc54486b10d662fac16089d91706217c5c0824b0a5a2ff40c48f3d81e2003a716c60920c60dbc47a8acf13e62b5455c80451fde0dbc6ed8689126610b43588b551ffa25246088b830a6a164c3d68ca11bde227a152c15b054a2e1c300804516261aac1b68e2d11e61eb464c8fef05ee0e9c2de86891a2636dc2fc89f101ba046c50283b507b224bc6978b82993310b464c4e2d8d560bdc1d38acf13e63fbc689c5bd0d1217d42fc8db70c9a018408d805101fa125c2a78329006a0f642988c9b97fa24ba152c15b170e0a940228fef16260db48378acf13e627e456a8ab9140e2a2483186ab0cae36dc06e86cb0d621acc2e482f72066326c49b83b507720f64150892f17d626844ec82c11706217c1258001035a01dc1954c9b99321eb48a94c99970625245aa49f985ee3cf2152c0451fde2e1c2de86ab0d1236dc32680dd16260db48378acf13e62b5c53d8a9d140e2a2483186b10d66172417b9033054a24dc1da83b907b20f94150892f131626fc81b8b8305832524420883116b62d7c0db87ab20950a9635886b3086624cc7fe898b137e2d544ec850b05ee25245c1903707ca3aac19483b7035a0184033824b0bfa258c2a7871b0fd232846f7415b82b62dea13ec2f706520ed41d9806b0272434a108cffd22a61504608415b85ee011413e8211127224d421a8433085a056c5918b1516422c4458785b10cb2180c4a48b1f1c0e219c7fe8a3d05820dbc716415b927210b42198435126a0a941b5815b16ee2dd45b48b530c12372c4a49063159e2b5c5b989f314f6219c6ed8ffd18223f7432d86d882b724e452d815b172619bc3358d12854b24e42168935054a2ddc5ba8b6916a60db44a48b730f5a219c4798ffd159e2b5c4f98a7b216a27e432f90a093f32f1425bc939086610d449a8867131626fc21682f7205a12dc1f28328854b24e415286590cde) (ReplayFast.packedGroup 6 0x200a564ca2d182206d47744a99808a2caa542c7b5208127762c98547113d267619585e30356443a04cc5b10bb500f601e8098913716f434485f88fc716f43448bc88c1b35940b44197832e2672287c6251fdd12264fa8328808b01145bd43b9836e45bc8a242a18c422afa120c98d13be0f9c17b8ac8842b208c44f416799f624dc0d681390542056e5f5885f2021011658983b902b601144ee816719760f9c49c86b30d622d9c3368e5f126e0bdc56f8a0507660a841da8ae513ea00c44c58beb13be26e48b885b52272039c0d69166841f34b472f4167885a059c5aa420b86d637020b3c94f02ce08541c48f5516ce1ab45c182f707ce397c57289f515be28145738aa11572295449986b1086610d47fe8995136a1834105806b00e6039c1db820f104a0b2412088a52272259c36789eb0912176a107c2f71cbe2b7c50283e7086a01cc3588ffd136a1ab403580e7076e10cc4c589bf15ca2ba453d8ae7154210b42879037032e172c4f5420b865a083c10581ad036e44e42ee86010d9e229c878460d85ee0f9c3568c61065241e487a81ad00d6143a248cd2d0651085617b836b23221ab41f382151cbe2b945738adf13ea2a845028c61065241e4542421585ee0dac8c889330d6219c433686cb19ea2dca0b3c3e71e1e0e2473081670cba2b7c49a82f715ca2ba453d8a0b140a10b4219843511de085480285b10c02197c29b89eb0c5e33e48c784910fc6007c7fd8ffc842b24d44fa842d086610d45b98e0710ce18320b3ce6115d229ec56f8935140a2b944fa89d3085a10cc21a83e705ee059c00d801f03662a647aa8b6700d6410c7fe896f132a42844da8a4d1302273c36e80e70026165c1db88610592226c12081e70429410e4338b829eab19b45b341679cc22ba453d8adf126a0bdc1f38ae513ea281454590572086059c00e8073065a06b40db8f551ffa4444300918e9eab2954516913913d642bc2f04167926a0bdc1f389f5085a10cc21a8f550c0233e40db832d00d6172c4f59145137a3ff40b3856b0db93d567aa90a10db533e68c78cf921e1410e49a842d086610d45b98af711d6381c4338ffd1316276451689bf208600748d286dd0c42226c44b8abf16da06dc77450578ce6415a8c7c86721e32e9c4758abea0af19c4336904910ce2dca730c3e71cbe3d1c7304f0f886610d41f382f706d6464482b8ae515be2ba44fa8a05141629ec56d8c61065241e449a81ad00e2018c5b98b6d11d60e24703886710c23ff48248b6f21da199c3d98f0f2339415e17b836b23220f9c72f8e61923219c43368b73104a33ae67590489593318473091a293bb0ee41f382f70b9227747fa86ad0d663fcc5648f9721e2466c5728adf13ea2814194905707693e5e1b28b5495c716f47f74ac985ee0dac8c886ad231d2a063e8890e93bb056c1dc804515023fbc4a785bd13ba2b245c186b10d661ab422483e705ee2b8c72f8ae515be27d450283b5076624dc434885f0062262c4ef89b91f2e039c00d8109049606b41964f97800200fc54c824a95c73fe435886b30cae19c433986c90bf2018449b83e710d22fac571891915ca2ba44fa8a7b15324612571c82518212b267fc85bd07122e0c5648e5f15ca2a2c8d0880b101e20742de8b8116fa23ac39188e7061e0c340078f9715c6302a8d0cff911d6455455f8b7f1c862df28c6c79920b323ac4874ac98d9619cc33889330d623ff48248ac92341277635986ad129e0f9c17b836b23222e0c82c918d15ca2b7c4fa8a050652318483c83b50766018c0d680e71372277449b886910be092a82cc36b05ee46441f390591cbe2b945738adf13ea2a84502832918c241e403181ad0d5a143a82cc93305ee0dac8c886b10ce21b2c67acffd20924164564c2c9104a27dc55c88a4950b018c0d6850e9503469c49a886110ce24e421984351c0e056c1dc8cf5008a2a041c484490b920f9c4778a8515ca2b7c57489f5140a29ec564860d93163ff453089d90c1a4694850460d8c1a1b6a564c65d15912a161d38e5f1e8e2a1433888252091469e022815b129e2e0a67ac15b008a33d41dc51a580360bdc0868107065a468e1db81ad0495468632b86710bf2018454c8c1099eb0e244a78b830c4a24e4703893510ce2184564c433086a17241f382f70c2a45544758ffd13222afc5168cf5174606dc40e8ac915ca2b7c54589f5140a3ba43a3832d003e007438990ec95930f9c72f8f47123219c441489849503253c49a893905ee0dac8c888eb071218545648abf150233dc4308ba295030f9c17b8baf174e343c5408ffd21ff209c4148c1094b70d9c87f43b99626056c02283b914b62e1a8bec3a11d1323a47444c6383ba348a52dc2f7128a2504631917d14b610b41ed8365059a114c50f8a1d13ea281c1948eab20f20ed449c893719f604240d681390d5a21a442f90ed17d5296e5a98b570d5a24e449a8a5b10c223ac57a8b5d233f0e3c7445197946a1342744c6211d1133e65f5898b216e26fc8214c638c4a0bdc5c18ff50d662d5421683db06ca0b3449b845310d2217c50f8a1d13ea281c83c83291d560ed41d9803f021206b463142a5861e0a9232dd165001d0ee632d83b9172a1ab467c918b9c522d9267cc15b0cb60ee40228cf9172945fe5058a7499f3253c5de86ad126a0e2467c505986d6376c83c8c10a043))))) (q (q (q (ReplayFast.packedGroup 6 0xf9c17b889502b6152c63d8a1b13e2469c0544c7b9cbe198c8b540a98a96397c67b83e71232202c33182f70416318419481ab0b9e45dc09c83b5141227ac385893701522d6c88e8762912b00b401786b522d9152e1f382f70d8e33ec2a5815b95ca2b7c4fa8a0518c241e41d983b5233a24dc0d6813902b5152e8e88c7a8a6f186c8e58ff287730dac5aa80a992a24052033c61b127247748388067126a219c17b83e715ca27d45458433086a2fac67581b70f5220741dc874680cf24d443388611c0e02a41b58433086a38a41f38895103a2b9454587a9036e1d1c38888d321b227d417b832d15be282c5028beb00ce268451e853723ae1514869406795161ea40db87470e2243644fa82f7065a2fac516914500ce152c00f84b2a1af1c5c4f5507187ce246440e8ceb815238a468e889591d60dac1b19015121e254485340a9886610d41f382f7112a2b9456f89f5140a282c630832920f224d470381ad10ce2fac4ec824b076e042401f8c1121da258c3339071015122561f38919101e208c72f901119d610cc21a82f713f2042c4fb89f112ea28141db893510ce226444a90d7035a064c10951dd927210b48e58b609d6f0a24176424182ce090475b51d18d6e1ad472f90110cce19a460891d0a2ef46748b6516b87ce0bdc50283b5233a33ec09c916aa2b7207444f424197062e141f382f706da2b745678cc113e6281c72f891920220c9c8ce89f91046203c0d68241076a2f2c09c9176848327e417b83e7130a09044eb862922b527065678cc11cbe0f9c48c854913e60db44fc8a0721c210d421990490d6a45744e04edf886610d41b6906320de422c8ae8663208d3ade0b38b8312723adc76f8935170a219c83c83e715ba2b3c6608e5f123227e44119048a3b7199c3349048a3b32b7c505862e9f3727bc5754edf87ce0bdc1d389f1195228145758ad9127224d47038e5f1232404456e885b10ce2edc40588231f361c8c824810b1dbd475e07180df00ed059e0b38b129b832a344f64a2182fa1c0a38fc3671b8108464a186930bfe17e438488dd09e624220b3c21105ee2a6438f91c714422ef45b2842d07b60d940b34a218c362e0c4a186ab074e475c8ec8a2113e628745aa91a7885a469a8ecc36523470dac80a4a219286468c5108b55158e2df2510c6b70d6a41e44a186ab05ee31dc51091d90b622d5421683db234e3aac50f8a1d035a27ac50383b3233a24dc3f290d6a3b32d4c5b78e79885a323a510c94318ee1a4c37f858d16aa2dfc21682cd234e1e8c4308e791441468e5ab91a3085a31dc6478b8ca3af1a0c38189271256475609191d38522107a8e8cbeb1ffa338a8e7c5bd0cfe17e28e6c7a91cd931de4748c76a31721ac49b471f84222a648e6918b0c361c7a81cc69912551c7e38f8e29128624d44309038a39b08448e38a98a39725442c74e6d836e39b28e4c9351c0e21845d651c792a2186c2c7510187664404479421184222c4a8e2ca490b29470e4a591bfa03a1a648df416782ce469a8e0cc21138546762198ce299ab212c66a517595ee41f60be838708f1084610891ab20fa2ef45b29175085a33f48d351719c522d8a38fce2916c108468b8871f170608445c24c0d8e1e2782108cb8706da2b7456789f305ee2a243d68a99233a08445be81b7234a0cac8588a290e221c4c60651bfa03a3d3c8dec4171d9d08461b68add159e27cc54c919d21ea42d417b8ad515721eb48de85b1042101362d882f700d6038c026421194521ad451391b31702217c862893701c6084482485110c6946f66c98b78a33b0db48ce90e107b22d9c8ddc693125546765be86ab16ce183c6d38a7c9f1f25fc4f280130436085c14b82d28e3f45c45c18b8715321c7c8ce8b0702fa24e449a8e070856216c4308bb7070e11e45d8872908fa106460b82a91f1d46e62ca91b7804229328dac58d0e11459e17b83e522cd303617b907921ea0cac6068984a34b12c440f90d8a33b0bdc1b687ad15ba2b3c5668a8913e624e449a8e070856216c4308867223246748d28b7d036e0cac858806b12ca3ff28d9cc752363106453e519d86da2bdc8ce817d16da0e1c87083d908f11c7e54c871f170943c640687448e3f0dac22482f70d8e1eb456e8acf15ae2a244f989b11bb624e449a8e07086a10cc42d886110ce446487891a516da3ff44ca899100e2181c4d489bb065605ac0d680af2272026c38f8a28a1e30dac6ed82f720f23ff48789048a2331124307869320a646b48d7911921c146be8158ba4a35b13245e487210f6a365c84088dd03361e3a8d4c6610bb545c654c917112ae41f65c18ff3235646a465489f315b2287483e51ab86da0d945b151a997063fcc49b885b10be21848d48ad912f2469c5aa507d95ba41f28d4cadd16c62edc5d88ac719ea2ea20b3ca1f143a27d450390791d560ed40b383b2a34f0f6c83d51a5970233d45bf51a396ae46865638b8aa33b2dc48cdccf516dd4646307918f8cfe16f45e4507d96c60f6c83e5175977e2ef41b68adca2e3252c5c3516f83f2443e26b800ea1e306dc40f832b0e8e018c8a250af91d21ee44875057a02241044c290438ce2208c48b50418ce640de1f5891a9fe30c347f8501187d2401641289189ff71f1c3918d349e1f206c48c4e6186e235960b2845699f31c640ef877299eb1ca441b87b522ea) (ReplayFast.packedGroup 6 0x2b6c5be49f78b560dac4a983e70dfe1c24355817b02ea42444fb8ca918422bac56c89351232216c40588c7119a1e643dd82e711e62ec40148c851f5216fc7e050918d560dac05383e705ee2b6c1948061239e17fc2fc84bb11c217043628fab001e16242c08a651f923fce5d18f07174906b62a58a9912a610ac0d68ff322e941f683e8b06a1170d8c1b6847902fa2c1a7f9c7c70b56254c4c780191fe605f4468870905ce41e634a8691005106b654c854b014e00640cc83e7035a32a4838caeb20db397c48c86571016411a829c7a511e5411e4a985ab0f8e141c38488d1118e161c80ac1751d170b8401c41ad9532152c053801906d606641f382f718c20ca40d581ad00c63a2a7f9c8510d2a18ca745c953086a10ac2d587c7131e141c7f9880b105e21443198e8b12322dc4342817b0cae2b9456f8b690e0e27ac50586ab0e3618bc49a856f21813fce87288d1118e1d8c17085870e462242745c953085620bc428863316e21a140bd8b690e0e16dc3558963126a21c47fe41998a962a644b281989b4718442c74ceb895217d24b2c61b0df3253474541998a960bdc54c81990df20f644b28bbf06da183c5bb826b0c3a2c224b2c9651709269e3dd88c692cb0f6430082f706da41bc8708acf13e60ca44b28071134e187457f49a786da0bdc1ec860120de2b3c4f9832912ca01c421689a70c3a2bd24d3c841128e105c767892692cb0f641b690e116fa10b44b289471082249a4cec6b512692596349869719422d4a37ccb87085a10ac17b86f916c6183c4ce8b748df3269c216860120c6422c1b682f720de2b3c4a3842b112a195c37c86830d3244144b28b570b62411c7a78a29218a2d7a4b2c94712c9269e4a3842d134e36d45a949a7928e10ac44a86f912cb11ec1738ece833310b4215854b05ee2a640cc8965177e2d8c4a3899d19421a5c2d48847134d26764a3907d160e01c41b58d95237e2e4c5db85b11fe62ea40db910c92cb10b421582f7074e0db44b283d904d626745b28b0912a631ee0be838708fa0a24213812b0b561c224cec2f706da0f6413590e1085a26744a38b5b15fe105c650817d1d9e31e62d48708933b251c17b836d07b210b41d3884118f21a5c341812b19422d5c20f85b105060a348728b5d0f4a23cc567899d14522d7c38590e9100e200c2c184971b4531e62168b55128e210465085a9134f1bfc38486ab08d639024b2c36d085a10ac17b896521c209ac63c8947134e27965ad907d15fd269e216842b1fe62d524cec9f314520c9c38a81ab21ca2d724b2c36d085a10cc21a842b11260bdc36383e507c625944f28bab18f2181c038906f159e2b5c64b89f313620cac0d689a70cae26724d3c0710c0e44146529139134d2676215842d18f201c417b832b035a06ac5b289530c6643945d9899d126a1aac63d499d85ee21ac43a8bb920923ff43919139227e2672319c9530c6621424f2c893086610b41f18965202918ce0bd863292cb0db417b81b70f5623cc5678ad5159a2a244f98975065601ac8588965145227344f287130e1a33aa80acb7d128e21044944ff38f8e251c42089311d9e0b9c23d86fd11a1369e2d8863099ef449c8244199885a152c0cc8bbf16ea331c5b145d5809e02320ccc42d0a962a641b685d50d5633dc5bb8b531b4e34bc0cc90e114fa2db27f3c5a90dfd06665bb836d07b20f941f183a903322db43d588f3159e2a744a3842d16a624cc6ca91bf16d22dc435a90d1209106664a3842d16a60db421a842b2366364c5b88b6912621ad476782e708f61bf446887990f6223cc0cc8b6e99ef1aac5c389470d2631ee2d586fe925b2b3c47945d586da10b4215854b15321754870892d16ee2d4c5b688412362251c4988ecf05ce11ec37e8e40925b0db4870842d0856152c54c83a7125a31ec5b2895319ee2c240be838708fa0a242138695010e1c2438191cf01aa168c05086c499ef0db48708bab1563029c5584c7b928e1a4c4938cc710822d6a63ccb651612254c83e492d86da43844964ab18032263a50dc2e71199263e2d58c788bab0db41ec85d519fe23cc3d58b67125b2e1c4a38693126221045be463388f622fc38445d5926a216c54f8a6707520eac1f183e507b20db42168433086a224c49688f30f321e943d585d51436263c824896f224e2ac44698632931f216c438856f2122263a50dc89316ee2dbc5b6894720d9263e63d89472136414c8d691ae8bab2d9c2ea8cf6925b24d454f8a6707520eac1f183e5086610d444982f7159e2b344f98a1b125a3ff4824896f1562449c46985b90b6e258c0d6898f211218ce43c85110fde1524319492d926a216c53383ab07b210b443a88710ade18dc31985af0cae3f9c03085f916ee2dbc5b8894710621ca44964fe787b20db417b832b036e3f9c5bb8b6f16e233d45b64fe798f60db44a391192135286e1ec8b6714362d9c2ea8acf13e60f641b682f7065606dc67bccf7128e24c47f38841171533de5ca918f1755286e0308a1a99d7079c169821298f72ecc8d68baa934f269c4de809b02d602ba50dc5d5239e2e5444ac94712551756349867f1729152e0338b128a6f059c1d943b98652175447a426b8c0e01c46e58241985e0ca20b3c18d04d6092a0adc7a7163102a60c881bc80cf059c54c824100ce2e0c29b861b01520d941dc40a98a96)) (q (ReplayFast.packedGroup 6 0x250468c52638b62198c2ee5261929a346283bc3ed20ed497e1388452a4bb0f641e8525b8cda397a92cc66d1b85495e12d83d6a4ab271c0de52538ae21dc2928ca1d249f33046e1524d8562200a925c3f108a5492613083d4a19b0fbc866524791ea33f422a52458e7223ca921c7c1121d490649c8cfb14e548fe4b18edea4770fc4038866d247548f615a83d6a4770ca44fa8ae51b8548e646d8908a46f253c3e88910a46b2544919c61b122148c689c8beaa45f217c625522d90e22642915c82721b248a62a28916a00b00fc0724ca985620982546c3f7200927b6391876691b3043c2cb86e08e8327b446c8a29151a32a456785df06561d0447b52278b7a17f2912c6ad127218c421580dd07a128361fe896d141935f64a48d7ca44719d448b5221890a145a1fdc96d141a0fea058c015016139b63d48e6ca43f2784566521d87b23d9a90dc3ff079d48663e18d209e8310d47a0521786de09aa90ac5b10bb9484e22b810f08a5484656b8a7b15aa2ae445384510dc1483e2d88e2a999b219c666520d929624aa905c3e71ecd48260f7843f06ad2fa65f488f4a40f06e41f68326a40b096c401473b99821cec48b52038bb20caa39dcc9714521cec2ed520186561d0c2f151ff8f5606dc8fece1311e547ee0a9814d07a547e64a88d0ca3ef1c44389895ea3eb0b348f9c8611de147c64a691ef8fa247aa8f6c70512021c02649cc93065147ae30d8908a3d325443eb8c7ca3cf036c06b8143030543f628290fd0a11294e52986daa3cb237c4718341120e1e4a8f1c7bf0f1d478625884af1811477e4f08adea3bb16043294f89851e3e228ebc37711e939a60dc8e68a3a320ec41c8028a3830e6c8dfc089067146ce012802310ad46c63e88508a35f127c2bc84dca35b106c20e8028a35724a44938c5d8836107462e4d6b9252249c3b1812b1ad5469e206840f1da200a42ae8926a1934324344892b124e1034207918f8aba00a28bbc6591b9d45d60798652a2e72b9448c516d8b56141a8b5c49509b9457614283d4a27f237c1e883d7050610a2893c3d105060f5a644c89f191223ca88ec1410e01446e14e819304913d2671283d505663d2288cc1cf0ec5443616687ad114d43b61f88365036e434a874c7a90e1e217c3a290e19dca2a2455a4e6d8e1e47047364ac98b2a2b2452550d3951627d4862c74708cf235419342118d26249c4958291042200a42ac86ff0e12119c861c14702fd08460918127042143061c188eb18ce0d640278445014942c61c183811f49426e29c84b2a11720ec41c8337067641f60938028980f06c460350718e52430a831c3f71cb720a448c4d578e260be45144a91903a1c343cd8861126a2a443b88d571cb62a4c54a85451512330455b8c5b1232227c08b8277004234443658a4d0b292a464308937152224d43cd870d103a418c55b8ab51516330462d8745122e24642a2811704ee4152836c38306b1418e43089350ae224dc548813f0f361c3440e889f132225bc5248a3920c61d146108ae7122e15043658594a0c715c424184d0a0ab304476f4a9190c21e6c40e82a30532348c54888a0a08f0e4c4cd4fcd8e563f16396800e9dbf15c4642c13f17d531ee0f9838d0471303e03182fb065127de4a7917293cb17e42fd812b19b927067ec8c58931f1c5460746338eb61d742b045cb91c63f121dcc7ab11e506b635586fe833306642a58a99035a0ee42e58b850c021b1c837906313823b7c84586328b970e9c489842112a6172c5c246338c3a183c57b45cb87ce18048378acf1982246440590630d8e16ac3e388c710b6270449a43b98772152c54c83a70332244c0d6842112a60f9c21585cb18f6426a2e5c3b9074e066448981ad0842152c54c863313ed0ee61dc8199035a152c54c83a7122610844a985ab0f8e2be40be87090e0e04ac3558427126a211482a43b9874e066448981ad08420f9c17b80a70032172c1058ca915d60ee23b7c6b51a1d172e2a58a99014e00644c78b6687730f9c2a5906d153106b60cc83e70a960bdc54c81ad07721dbc216842b0b961804219843520de2b3c6608e5f0cc645723b7c36b04d62e121dcc1ad03320f9c216842b0a962a641dc86330ede42442e5476f96b6254c4f2463387ce10b417b83a706d609ac1058b63175232a44a98aeb0b56397c48c8fcd0cae19d433b880b10521bfc82486ab22350ee60d6842d0856152c54c8c850772172e5b1895320f90ee62168b5506da06641f38433086a10ac2a582f71532411c5728adf13ea33fc5058c61065223d41dc85cb13d61c2c0d589530f8e16ac3b1863310a2049434284790e0e1aac49a83870ede2bea823ca990a96254c2d583e71cbe246432b880b0e1205f400c9046990b06b40cc83e7085a152c17b8a99014e0dac135820b16c632a400c9070835b2a6464281aca1372c1c57f909186da4382845c3e706d6183c8484c858c1e2d9a558c87b0f1d06b60cc83e7085a10ac2a58a99035a46ac5b18b5321c22d6c5588af50f8e263c2648c850cae1a5472f885115ca1da44fa81ab18c132162648bc90bfe237447280cb016e0d6a558c42d07ce43845ad8ab116a506b62a58a9912a606641f3842d085606b44fb89e52116438483e49f79532152c0cc83e70856029c1b58019212227dc642865715ca397a848cb7521c22db2642c36b13ea) (ReplayFast.packedGroup 6 0x509e00580fca84b0e0c19b542391d6239a5f4c6030cda2fa2649c3e7192550861c782a0a83f1aac676541d8112506e1cb833aa8330f9c48c427384ee09cc10954178f6623a448745cb893a172aa0ac19d03a9504e205892e98d331a428054118c2e17e2a07c0890bf945ce12e8802a1db0fc487691729aff30846bf4f3b992e2a2479d540d83d60d62862ca8913e64312a05c6091bf5502622a845905320b42a02c0092809501e00481a3280b066c7624f3b9e76176aa01c71303161d1a9bec7a70e1e4df2a00ca3109654ffe9fd8990a7fb285c21b53fb90ee24dc15193d28b2316444338c889cb70fa472d53f987260c0c8df53f795c6353a9fac37d067d4fce5448744a7e3002c04653ef928a163a9f6c3890fa2356a9f5c90506b54fa6052927ca7cf1efc3c6519f91d6467a8b5d1b122d6141a9f2c9f3065d4f8e2588e76a7c309d413d8458a7bf15242a186e0a7bb09cc16853db8d664f662188938a7af1c3c6bc53d583aa0cda9e9c70d0ee54f460ed81a8a51b0d9c94653cf871e02929e6c30320d94f2e409870f1bc61d1c9e4c3d903560cda9e3c19b03a94f161b983b8a78720844c253c1847a08ec0cd81d8a77f20c449353bd822211529ddc81317e94ee607d8db6a76f19a49dac66718214ece00480fca7630fd49d7c67712354eb61c7890ea5e70b14979501786b6405c1ab53ab8f66242a9d4c42b19614e9e0d083d6a74b170c47353a38c36243a9d0c8eb071a186c7c3539fa61a11529cec3f3104a3d9a9cdc071065d4e66412891904e622829cbc3851dcd308e2e28c22a72b072419e4d1f885e347a9c9c81d0f4e25c29c8cd2b24c54e3e1f08918a71b023c19e538b8ad215d444f53898a5a19329c3c7b717b94e161668458a7071264473538194ca223a9bfc7ad1c354df64068d789a8b0cec0278ec484d70dbc13580711a894dee4a48d3c8943128426e537984ea114a44cc80b113224bc1ec8452a6ef0d84112835aa6eb23c46188748a6e703ec1ea537190261d1a9b7c827122d4db633389169e9727cc66083f91e960cba9b5c8e311b60e141ad47dd8c5e1f7449a51b7a36e165a6dfc81d1b7d371e4078dc6a6d3198c48b536787b20cba9b2c6210c2a02529b1c49b09994d8607d8652a2870be48a1535f8b7e45ea9aec4a90ec14d6e40588ca8f2b236c3ca535991da239a8c9c021182229345f5813523254d5e04485f8a6ab1d2446a832aa6a7141c8b58508a6a31274400534f806227440f2534d907213044008587094d4d2e21c934902362fea9a4c37d06714d1e17488c8a6171edc985534591d61f4c9a1c38d12154d062058305079d4cfe40687e8a4fb0d7493e835aa67b002c047533b84ba201a999c33b066e049c9995339860a0cdc99bc407081200a299ac3070e4e0cec19b87630eca049c2ae9333852200a2998c7a711e1338e14c8ce2a65f1f0464a532d922e246c41183eb13094cae46f83d107ae04ac1418028a6530e641cd8018a64f006428153258e4e1d9a991c55f025600a2851c5b721454c8618291bea63f046407f531d8d5a38fc3018acf15ae39ec73b8a2714f612c46d3893922221b6409b82a718014c6e98b86991d9e34bc98cc40d1251400e31b862f026e042c80153179256249c2078d2ea62b2ff420e892aa62717f43af833ca62316ac30786fea61f07c43c746d18da2246c923c6cd0d92491a368cae515d633fc4bc88f50da21152986c93719f604d414d8beaa6171ef442c53098b56254c384516f91da1e3c8b7878ca60f0084554882aa60b1cf4233530397b630c460f53018106022c07f51dd8b7a47746db52ff80b23eaa97ec1630cde1b6a97dc8e511ba0d641ae814f014946be28491af0a094be602a8090a5ef049c04652f58676015476252f38596304a89dc07102ca4b0c95580b3227625fc00a52f18256047c1e952ef8c2e0232976d21f11e14bae30b80d2a5d3153c29752e785120bba972c11d01f94b8e42d8796a5c3251c49352df8502097a96ec28106794b6e1be8476a5b304940c052d7823e03fa642c56919094b5639492d391da1e5a967c339067a0e640ea4c07896212bc60352c9854648fa963c70d25924b1c96692cea5a316ac3dd8502a58f316c54192c6a59f42245f5821304ea3042966c1e122661dca965c8770ee54b260da92c7835e3022962c38508723c82961c1b105f20caa960c38506ad4afe30d897a9adb35b42ef52bd8fa624426d1c9511b45083e1078c60a5771ca44439204a57320a495bc3f312314ad63d588f8a567052405252b1829203fa957c8ad0e094ab63de8d20a5570fb40dc832ea5530b1c0da8212a54f19a448d52a58d6e24e2951cfef1269493692681fca54302941ad529f92963832926c2b924994a7623c84751186255294dc42b23154a6615f88caa52f133c76352958b46231a949c165015d4a4642d8802a51f318c119528d8cda48ec46b8dcea51710c46095289928a242a63dc7c118f54a1e32692858b12200209ac133026a24e2941c2ad05dd4a061c380a4a4ff00cc052527d856e07f2788c70b0ee60f3c7888a92a4f70b341f88ef0a4f3114c48c927799822872937c2cd24dd49d617d8a28a4e707f41b05271827e2852937c861114149b63e78768a4d706540c58326a23f1c8c88f52698dc215a42cb489d913a1162933c40b06794996331891a9a33))) (q (q (ReplayFast.packedGroup 6 0x246448b87970cce07740f69517130a09cc58948bb801e09741e783d7270234fa14ad2b115aa2ae45678a9d074e17042df800f031216f45bc88e50e6a360445d8b830f4e4c7c14a8b812a3a216c49b842b07ae4e0608e80ff006a00cc0a49380852b1c3c4068e0710be1fac35b86b511420a545f589d904d154764708c4d10063064148855310b14c7e5c185bd0b8216fc00788e511ba23841ea83cf029610ac07f8937004a216c42f886117022dfc62694af1c2122ee2de8b791b024ac456a8a97159e2a7466085c111ca2384a8d8b8727fe0f64a7d83d5079e052c21580ff263e24dc67d8939020a216c3558ae30d6e22ec5c0870f10263aa443986670c4e26443f7826d130922ee47088030c1e22ea9ffcde31232246c5c0880b1052209c3348803130a216c43d8937126a2dfc09f86b50f3a4ffaa8dc5bd16f217042df800f11ca238498d8b7b1fde32ec49a842b10b60f3c1eb8fe5081e2e0407f886b029229945bf4d81a5622b3c54e951b11c2216c2e085bf001e068446e825d170221ac5bf885f1b022e0aa8dc5c10b7e003c12e8b810e1e08fc62587eb126a2e0c4098ae3170e4c6e4a3931aaa2f54645bf87990b8216fc00788e1033607b458987ab1a0e2df2958d5172a322dfc3cc85c10b7e003c46e88e103f2383c3c78ed32a2e1e642e085bf001e54645bf8e0f11c207e446e878f0b0e544447785bd11ca299447a951b033a0f3c1eb811d2561546e30088e511c206a47e8825d04a200e44468151028602847d285ab20f21c02a8cc7990b8216fc00788e10f4a1e745898b7d0386341aa8bc8f32a230d8c2e085bf001e239446e951116560db41b48b1316aa07aca8ac43906b154461b185c10b7e003c47288dd2a220d6497d843901122d54a78951386e62c4aa88c363033607ac4cd950f962654361b98b54aa1724dc67d8dbca6f309ec9bc525f84ee497aa84c0ff0052052c206950784a20f3aa82c87d2a0721fc01c4f999f32200440382b510fa00e2a80d50116321e945d155018f3a1eac58d54ff97561eac59154fd84f60feaa7dc3d5079e4b5e0a592d6a9f31e740dc8c5b04f60c9aa7bc7bb110213643c854f58e1a1e743a254f38d161a1c01454f191ca16fc2e0833b29df070400754ed8112048c09291bf11ca17e2a75c36917bd53a617b8369243f487c5ef54d587020224a6a53718e1e4dc2a73c367181d53963928727001d538e8d6892929c30a3c19e54df9da22152a6ec55d0abe17f2a6dc1cf22321d94a6cc55d2665535e46d88dd1f1153568df833b1382534e14694d182561092a67c291051e0cfaa66c50d24ee4e3aa65c08507263e7aa64c66d1d51531e3df850309fe188400c54c597fa200a957c8ab255d512e476835d0f26512c3c754c3823e517a7abc1531ead5306187800918ce0e0c0278acaa3fb1e9c8fe54bf900e200415a825ea97b2004402873129770acc12f54b98d1a1a3ca5bd1ad1e9d4c5698a8926a96b04a419c5029928a40a2a59ceed1ad53e262648bc90ec21d947ca8f88a9630a3c014524391d2490a95ec39f129e4af2716c8e311c2054471654af8afe127429754ad801a14a413054ab8a4a00a434280ed0c9d52a647487c10f1d529e18994a58622003aa51c00b01494c763ce8e7b0cb216c4430931ca8bf0524a2f48bb8e0622ec380549d82a65272a50c7b10f1d527e3da878ea93b052c327549b81e60f529a6c7d5269952660a99472a92f05f4383549593ae2612802c6350c5e04e480254938faa2342a48c0170a01523e11f829297cb1c3c5f2548d85ce11faa45cca1126145ae0a7805e845f45ac1178018a9130274007548795322c92a42ca91166d520e13f82eaa9031bc40bd8f531199012602480e4a8ff08fc3f5547d83da08e2a3dc1fb0f1d51e64a88b2ea8ef21ac59a5475851a0f3aa39c6bb007151c65058939126a18bc153856f1b793ee63878fb8a8df1f442d5861b246e1bfc1d0839f003246c4283946d892a3672a35c5510a6151a68ef8916a8cf2d1c0db8b0ca8cb1954326811f01f9518e01186a8a8c32d3440e8b46a8bf015c07e545d8e1a5172752c70d1d4951763b8879f0f362c7a757ceaf16d6198c5c4545b8aee15342d65459884619543269457823e156c3544a538c0a05945298dcea8ab07bc1ac529380e20d9c9495453824e10a2a28c38d07ae06840fe544f8a0a141c2aa84cca89b202c4008f9ca897053c6275449802e08f29a6c017047548ee15c8038a1d348ec57c4fbb9d5e245a0ccc3150331019e0ff80669cd320348744045862a011252cc37314b1222e397934c91131f6c7dd4795902e39a23c8c7950f211a8e444803711151a7e34f80250d4506660ff819884d7181c1355447862a152a52cc60914b14d3628d934ca1830c2c86051ff86da47fa99fc70f267d48ee1b3923aa0ef0d9483b51a58f524692541c79f15053f1e2c48fc69f071e7c7c14fcf8e5a3f3a99dc731267548261c29208a137121484d419784de065a88bc2b1222d4b7e0ce92dea88b14142bc85089b0f361c01c52b380ae4acaa21cb2103e62ec2a20c6030cda331447c543f911a45baa1ec95d125550ee4759420a873188482c5437880a24aaa1ac00903923b12a19c0610bc5377e18888e682bb05746ef5431a0824122a17c6ad0cba1b62a16c327065e0bec03b542b80120232a14c8d30bb9) (ReplayFast.packedGroup 6 0x11842318ed1046624bc060810317f933de387885f13862a8462549fb84e62d042f28b550daa090c5be85bd16f217042df800f11ca23742d78b2b05ee2e0c3d388f3288e2b3c514870d0e1e2dfc5c081ed238636ac5bd88bb885632ea2f2c3ab04862df436a8b830f4e09cc5a085c10b7e003c47288e111762cac17b836907b6179245dc273168210b41d5824316fa1b545c187a7113223cc56c89791c523824571885f10c21a4c5c08b7f0b8216fc00788e503f222ec19e833b07b20dfc22982cd162522ee2e0808901164bec5fe8333125d22664728d808757090c5be86d517061e9c1398b410356226459583ab16aa0da44fd8dd6875722641398b410b8216fc00783ab1da21a4c0df8a988757226459581ab04862df436a8b830f4e16f45bc8273168216bc45d8d5f125e24ac405894b16f63fbc2c888f3159e27cc5138eab0cbe32ec1f183ab19ed357e59581ab16fa1e9c1ec90de917709cc5a0889916560bdc2e085bf001e066c0d5824316fa1b545c187a70b7a2de447288dd0b5e0db45898dab11761174493902b1016357c5c048bb885624ac4a5921e913306ac2e085bf001e23940e281c11da22c4c44c8b55082a24bc45d836306ee46fc57c48bb9016090c5be86d5170623948fe870f17022ff41be8fd8913317042df800f03822c4c0e28ed10356090c5be86d5170609cc5a085bd16f20dcc16687a7085a23cc7148acf15aa2b6435b86b515122ae44bc919d126e114c909899111320f744c288a90a7e1d3236ac5bd04e62d046638b55248a211c697869d0daa2cac8d688951fc51b561218b7d248a20c45c0870f1016331c5aa8273168217042df800f0b5e0bdc6dd95170f5622ec5898cd90da936ee5a083db06d22e0438785af201622ec0d58dbb1bad22ee5a083db05ee23942d788e1035208fc21688bb14120eca922ccc716aa16f45bc827316824ac43499244a0170bdc84888f316262b3c0f6900aa70323940e2841b06794ac66638b550b7a2de41398b41124e251c922c42d243f32ec5bd4d8186c60dd4559c33b01122be245dccff13ea0bdc1b48dd7248a27aa36ac1ab0382375c595424384e62d042e085bf001e090c0e181c703923b4436a8927156622ec5c14ab384e62d042e085bf001e090c0e48b2b03862c4c1b681ab038e3b4436a892f07b23aac4f98acf15b91b560e48b2b03862104a23454b8e2a487a121c5bd16f209cc5a085af052a2cac17b8d8129d2202c420884b109a2e0c683883729be2e042a5892b16fe217438a92b113c227ac5aa8ab3159a299c54f894b113e2f4c3f58b7b1fde1b54121454b9b0253a4420884d052a2cac1398b410b8216fc00788e511ba23849c081a903da152a9c0c1a12702098aa74c8e1125e17a43b353819fa2527a958c71529d13f5e2168b409b0323841398b41052a2cac6c0812b1fae341c20c8b5506d20f6417b85c10b7e003c47285e58bca06a411f9101885a44027ebc8410ec6249c3e489470089360614a8b2b04e62d042e085bf001e23944708cd51b021d9c3b182830bd206a449385e50f9222ee4a38a988bcb07aca234295852a106c20e8d80852b239419e95210bd63354497427391de16f45bc88e125622b3c6608a27052a2df4139938107b2179421583bd126e33ec49c951b10b61adc5c389191236202c2a4866910062e0440d88731825179647792b1159e289c14a8b7d04e64e041ec8ad5152e33042e085bf001e239447085e5020a103c08e8b8707ae246448d825d033a202c2a48b810ec6439440d87990f922dfc6088b1310d63764648918b126a078476f45e591de4ac45678a27052a2df4139938107b216f45bc8cc10b8216fc00788e511ba548c1eb951b01fe3f5c5c381490282246c32b865d16f622ec42888e118a21d9ca9385e511832304381552391c254b29c0c5c10b7e003c2de88e511ba23849c09523079e54b60ce82511fa9548e215893710b6548ca92c3d5029603fa9c0c5c10b7e003c47288dd11c2008c9c0842b126e24e442d86ab15c641e4a9183d502960464a92819b03860724a96952f888600e2a96c5c111ca23742d187010e0a184c4a980a5074a0d72a92c8e511c206a415b952d0071548e12e81a11702462ca9153818b7a2de42e085bf001e239446e88e1079e0f4478c825704ba067408f80eb02322e0401c9381170e54945bd952d0b1254aa9c0c841270154b62d19526aa571aac2c289350f2e54a64358b7eaa4f238438087050bca1d9c45b8764aa4b23942d7865d2449548ea508b7eaa432394045833caa3f100c2008028aa231ed46c3538191c21d9c26585e9263f24bc7e9c40f081a00a269fc92b124e103c66a4d0791c2341a139cb83052a2df49588ad515722b3c54e8cc10b8216fc00785bd16f223841398b811c0e217c57189371a7e08fc0ce8251263e2e1c7e98d078f32341a98fce63101e189c3f64fd3a0f216f45bc8e070d6a1adc42f8d81020a103c497892b1016252c45087ed16aa338c165851118253606470802919aa3f4a69fc42b0b7a17042df800f11ca237447083cf07ae0f6408e80ff02923ccc5c38cd52a12132c3b388bb83360d82139c5bd16f22e0c14a8b7d25622b544ba8acf198254442e085bf001e239446e88e104ba22ec215893719f624e442d886110d21adc626880316fe264440591d1106e20e40828b87295e)) (q (ReplayFast.packedGroup 6 0x2ee45d583692605396659c8bb1176e2ea45dd8bbf16c60fc442e8e58ab571474188800d001256a432783cb077e03cc497895711f61f2c3eb88e7033e4edaad4c5bd099a1f2c98f8956ab4f103c01455a58a824652ad1c0290a4a3f22ad0c305100620cc7a9949ba66e526aacfc14f02920f5aacecbb30cc62e32acdc025004e109aa4bc953292d56663ce93d3191623caacbc31307ad4e262e19388a073073c1c8833e94fb252c81c8a7c90df0784437877298f3254c63c559585ba564e21f847cab23306c20b868f0d06298c21c80f908ee11ec1c38180ab1f106c4248928a4cf0c14933558d8b7a47747588652994f17f42fa80610c02329c194558b8d1216f48a48927106e335408e812723ba194c75885fcab1316c45bc55878972140c2a684a6ab0b00a462c9516a8fb0704a3e4d8b8b56362aac1c7c929b5560617f89e0aaff238c19d557d83960cfaabdc7210f6e1e3a81ac0df206941ee1b9907aaaf3108c28155118e425442abbc09f074955d639087b51f1155ce8e6880d21c155c658b87ad173955be1f394191f360ed2ab6c3e71e6555ae0f78356aad317f405d85f497f31f0c5fc556781420d5aab2c3f108a94e1e3909386aac70e14a74556188720f42aafd44b272d557615688ccaab71104aacc43f0071555e44388850071555644088830071554e46788c705160baaaa8c9c71311553e42888caaa9b14b4a5f547fa8fe0f3aaa5c30306fe3b9aaa4c3d90671551e181837f29d155163d68b1aaa8726444be8014aa8304a4047553f847608e414382eeaa7b0c0c1bf9454aa7700a426585f4aa733b14047953780460752641cc83042554d63c781fb1b0d54ce14382ecaa63072419d552d99862752a55c6bd2955549e43f82df1195548e2af89452a4611ec23b8125074200a414283d3079e3bfc0a083130d0603faa91c55f051600a408f92f107a20aa418882ed10620982a90c39f08ee11e417181250051546e4028801034e097a916c873245954661c38ce4aa2f021419c54e983e623b41ae54df8c0e372a9ffc6630c694ede01b8035005203fc29588c305e2213c14948c3918622dc1494c5988263162971d2e30c9d4c362de8db725c7193407985250051452e1f88a1f15ca492c22a8bf51b8609d4986811122954ac647088091576445a944c5c3248b17140074d698c4235a268ac4531a2a0c9a8edc38f071a00627a6c40d1e99437e3eb8615071a243a861c37f06064cca805cb0306ea2d7a7f3c70921861bfa766d2fb03d6003a730c929124e1a6c8d64dbb882a237c19b89291a7a0a3c2af88529b0323a43df92889abf23842df85c10992003c683c1c30ec933de4a2902a95670e0c8aa49fb970622664308b7e8bcb0b3473043ab83820cda139c92b124e211c8d64243958e1c3466c422d83921d9a060c5bd16f209cc5a080c1170e2264116824307562d5421589fb15661794595422d91322b644bc8ad5152e2b3c660822d170603045c38273168223bc2e085bf001e16f45bc88e511c233dc5aa89fb0342066c68381eb16260664595837d066e3f641ec841127fe3f545be4d078b8216fc00785bd16f209cc5a080c1170e22645678cc115b225e467b8b5513f6066c1168b8311ca32ec49c8ab316f61aac595895306fa0cdc19d89c10bce17ac7f34cf787c210b44ea938f08aa114c333866926f2304498649fb913208b45c180c1170e16f45bc8273168223bc2e088e511ba27ec215843f088232ec49c803916f61aac2d1895315662cac1be92fb0c26525a559cacf19820f9c17b8bcb1cbd27ee5678cc106b236ac1be8b1316560f9c17b8e5f03322f2a44cc22d170609cc5a085c10b7e003c46e88e1113223cc47a87992a32545c3008b7f0f1e36b442d88810072382449a8b550d562b8c4a985ab02ea1c1a44cc8e511c20d8c1d5889911e21e64a8c951728962dfa44cc24316aa0eac21f8441007210ac1b1822d170616f45bc88e50c0232ec49c8b7b0d56254c2d186ff0e0e17ac0be845b15f20ce41b78b2a8bcb0d8c2e085bf001e23940cd81eb06762c4c044837715f10eae1b185c10b7e003c47288dd0bc908b60608b8704e62d042de8b7907561b544798243045a2d5236acacf1982467436a889913df219c4ce4899886a40448ed899126591b568ce8acf1982404449c8cfb0d6e26445f593b7265908b644980c1170e16f45bc8273168217042df800f11ca237447083630daa0d6497d842b088210fc01c856311322cac1f382f7288e32ec5bd817d0c2627bc1d9823f035206ac0e1822d16fa036c40e8061123234b419649ef93de2bac8ce89392022246c35b86670cd2304a116c1c3045a2df4a258a9116fd226646e88e506b210ac2e092fb01822e1c2df800f11c2022419d81c916fa2a445bf84d925c624da36ac36304e62d042e085bf001e23940cd81eb1626511c1bb8ab3165517961ac835b03d62c4c1b6837716562be40448db8875717042df800f0f4e1eb45be8b130386341a121c5c10b7e003c1b4837316562c4c0e088988207096401c40c18b7a2de447286d517060eac2f28b5501821054a90833d0bd624ac497894b17fa2dec7968b80818317945aa83ab0daa2e0c1218b7d0b7a09cc5a085c10b7e003c47288dd0b5e238459582f713f60d8c1b7836d15f22c4c76181eb1b560d740d4823f19ee2e0481582531d9a) (q (ReplayFast.packedGroup 6 0xf6c90b563396be462c5ae55c991ce193c326805b2bdd118eb1985bd08c60894ac680fb2b9257be24b800e88c758cc11296592bde507c2315607a8ce2c92231d65b09ea58a4b038eb10aee118ab2dc42b2c3258a43df8b412cb613d4b03565b8952125c00787c32c9e2b4c54c564f86c60df454c964eac0f16f4b2d8650a8ef51dc59955ef885632d4b1996592c0e57bab2ec37d159557beb198225085632d4b1485bd08565954b1a8651092e003c04195eeacb758d42fc5659ac6658a4223941f2cb137366e685f8acb358cc2de803700663ac43289657ac6a595627a85f8aca7015c0525651977221ac5d9564f96962d1c5a79303169959361cb8338ac97075c1495649a48a194cb23c0fb001d591632696438b86003ab20c8fb11cd58fe1818d88ac7b4a24329563ba5121932b1ccbe9168957be3dd95eeac6f4b944975633844a58cab1ac0512c0558ce94484232b9143c65d58bb921e22ef27cecf9d123158c65d88a91177558ae5bb8e3f174157be3ea95ee9cd3578c7fb88f3159e2a244f989372bba57ac5a88b3b16ca2b1c5914d65804a009c2124225844a3594b1480391cd258aab17cb5b07e22cc2b16c1c5052558ae1128d650b7a3ac4ae4562982a6052c6db5627859a2d6ab12c17b005156d67ce95b5175539a639896169acb08946b28e690e4e1d74b12803901f2054c3288eb104ba200c3da87c7111d589618882b72c47095c0d44e699aca089400684a9099a108c2aa84f509c6507c73455b5977220345de4e69a6760c4421595b50ca2193407c83cb11c2237401c8d1b057610ec0d48fcf0356588c3eb87d12bbe57a4b128e6916355896548918b176939a65d78bad1cd22d72b11ceb30f32578c5be962126ea1f545e289570dfd5886af18eb316fa1d246108ad52c3f2c4c9e28b549acb3594b0ec7b50f8e586e215961993f624dab0bc2bb0566200ab0acb21169e019c59c4d65801a133421195af004a002407e8d64ac27254c466561192f21792ad7c15302961942112c2252b5e13d401a85bd00124774b0185f8ac1f01145a88b0d168e579c5a5560dac02582e54c9609968e2d245488b4cac0f254c9885605861a57cc04581c50051580e08d80fcac032a645a855ef95322d248c58b4a9a930bdc6a455af844a00dc01a95af0eba57bc28e85770b0213d43e78447061a57ccaffd5f508c71bfc23187009adb35b447855fd81ae03640908092abf71c543b955f9969a2d8459b8b9d14b62c12afbcb710e2a2dbaaf7c2252b5e00d401b830d088e1d7421595ef0d761f3c26395f32beb2a645a055f398b257c61be8336abdf138c2798cb10b1557b64788bb6ab8f571c5b655af844a00d4004800d099a009407e84231acb10ac65a8650844b0c44ad791dd0b7a0f2c11287270eba0d4a112c2250fa23592af5ceb32bc31d244448b35036e2c726b2d41f1ac94ede1c991be9acb0894ad791dd077e24bc07983cb0b7a002421584a90f32193428e852b0b0615dc01484f50f761f546b286ff12a64edc0d581c52bc63fdc75995e0abcf204c8ff4d65805212a4497842b0bf210e44ac88cd057e0a1c75995e31aca3fdc5958b7d11e62b3c67f8a890e9206dc587914b1645576eaf18ff72bb62b3c67f8a892bce57a65dc918b1765579e49b95dd11122d7c8a58b349acb022499c8fa506c623e456c89791aca57968c58b7e9acb2d7c5cd8d651605578e5db918b176157864798acf15121d24aefc9372bbb2e944358ba2ab5f08943e395aeabb73fdc47c55d991e22ec2ad7d41f2b5d575e5db8f07176156be0068423275256baaeac2eb12b22332112c42b196a0892adcc399075556ae1cc8336844b0c4411295ab0b7a47741df80f30796193428e80290fae56e40cf9422ab9b2e0c5c38b7f15222df2adcc037052610e417855b78e5a311aad5c2250f9656aaad6cbaf1e0e2ed2ad5c225001a1334211855509c61efca0f92d29d673acc5d2871517450d4e0d4835311cd39667838bb2844b089426482250eba1c9c18884a91cb2160435d933b2ba656e42d788e72b56194a72cc2250eba1c9c25495b709ea138c27987b525a614acad685af1cb256e6adc8b86ab5b0c44473864f2b570f2c1a981a8a5a74cec351858a844b57348ee95d70c9215dc27a82251cb31bfc38084632b550896ae691dd07960efcaeb857f0c92147407980290b0614ac497831109521e6496987d9044a06fc14982bf05c63964aea95ad167557565c195d5159e2a24ade52d38e5a57640cd92d2abb31cb40fc81a8abaf57342de95c8abab23cc5958b7d06d22a445ae55c18e5a0714ae055cda83e5732ae9c92f124e10144ae55d195222e62ae7c1eb035157362548423001a133427a95c90b5e238499d8555062256dc32895af07961a8c3c081a90356573437f870108c6255aae6cbc52b722ef45df95cb97724df45d555b9978a56e2ae4d41f0c99571e3368b96ab8b0cdc19e8397011d570e3879374ab8306a43c1c78311cd56fe5de8e07177156f65c28b7d1706307c5c055bb96f62d9c3028af8ab732dec5b38b83170219b46e355b7ab6a147498f55b58ca20efc49747858f0a06a2ad9cbf5122e2d4cad8c66d16b108960e0822523ba13141e580f3267200a41188292844b0704188842328b2194447083cb066e08940d455af8c9a16f4266855509c6162aad6cbbd16ca) (ReplayFast.packedGroup 6 0x5b5633f8d9cad9f1934b1480351d6157b65458cff111257b2a20cb7128822e6ab46d67b12363aa476055dbabb6218442f8bacabb72ebc4358bb4a8470e5419c43bb9cd20eea924c6bb0b153dde1859422844b5a341124e69860a5b3a112ce69097a08921e5c2b3055a0a4a1e4c80f16c10d4e221830b249108961a98e69079212ec11243c98936125c2e188072c2e2f8c1e5865502a63dda112c225079212a43cc95db0d065b4e5e29620abb70d4c73482250792126c32b842b09521e64ada96d12bb55a0e5d48bb70e1e5a0ab68c5c32c395af6ada8b7d0e8a30845448ae7156a22845de8ea917695886b3f95bc879339a425d83c8ac3b0c2c9ac55e984aa201a1e4c3c906a6089460d84f31cd2125424b840d0886111401c842b125222bc65a858a879308943dd83531cd2125c3ea85c30016195c2548799283e516432a86850796302c1e483bf087210acaf196212d7a06acb4b4e699cd21f543e1961aabb759e4af44e69844a0d4cb0e86570d1239a4aed56c9a22a2df2aedc5bd09920c2c25487990fb223b4473870b0e525a22734d61d09920d4c21c82250ab61eec27984f92c3a53cc34485f30d1619fc27a835309521e644ac8e692d92576ab67c31103ad596e47187312d25576e21584450306596c7d295db04aa5b2ab66c52b00715b2e01c95050a562012b64d4f3060a4cdc2318281038a591c1ea4463860a118ab0ec2252c3a3672b63c251001d5b16b0b82552d87200c40396c18a56223ab5fd6af177d5af67fb88f3159e33045aa8b2b2d77370c5c356b9a676003ab5bc14f00715ad612e800ead67306c2069148ad63323c5bf56af976e2c845d88bbb16c62ce440783c790ba49ea1ddc3c707760a4ab56c15300715aae2c486c2ad5318ec4008589111d5a8eafa83032be6595c4ae96a2ad4f27545a956a5866e0cfc184808ead4752e435456a191ce3ec4b4fc309001d5a764a28d92ad371a140145699966e398c59a5697867a0cdc1c0808eacaf04a4095833cabff0dfc6ba503998b240e21a9d61d06a557ce18195f2aab306a40074fed967e511c5944fc78c0e2be27bcc58b00713dae1c08d748bdb0a944734353844a17b41a981530c763fb47b58be31eef162401c4f6b8bda08941a9863b1fda054c7b594f31eee1a242f9867f0c7a18e42ad84a909f23de43618447001e3dbc2c482a5100a017c96f827f068a0d44aff82332c193de60a98f770f321f443ea86c3088e003c7e382a50e16597402f8a99013e2d1c5a796071f4a4dd27b5c55b1b3a4d8c0068fc700710d4e2f6822509c613ccb2b85bd0be653cc25d83531ed600d40199697061a1cc487d8f7911cd3dae2158cb11ed53dde12980390e623dda7b5c42b1ed6346c96a961886a753cc344867f0b7a1f443ea955910fe21f41a9844100713a8e181965c86a73a8cb4b8253061a1cc41a981c52be955667b590fb2d2e55647515697829e052c007830f00bd5a561f383e1164d59ee5a389d516b5557662c83388bdb507c2f64ea3888e2564734c2bb2ab917b6112967b29e61a242f685f30cfe156c32b842b09521e6473484bb0fa21f5c3df8ea32c9e0e5462c8ad32d170cfcb42c1c5001d593e4ad8d169d472a645a58b4716a2204cb3c4e69ad1608942ad967b0b7a17cc33f842b095239a4b0c8b410f862a64b428c592c9e3a8ab42d685088d5a4e02f800e9cd359ec25d84f309f208943cc84a90d1219fcb4594f30be610ac3dd87d51d66578cb078e691656156c62c82a526915a4662c93489cd310ac22389591cd2053c0a2830325d63e94b47ccb1119a0a1c14482e5067a4f5e54c8b4b168e2d445a7960710264f5ab45c2252cf619fc27984e30d12195c254968b2d1b1f443df961aad171e6415682b7057610ac21f8959119a5a24b0c88ed0e161e5c7595689ab6a2df43a28c2115ce5a1e48b8b86acef56d4b3b5685806a052c7588654ad072ea45df8dbf17755a06a0f8654acff308456a88f1170959ee2158cb52cf559f6ada891715ca2a2cade567b844a595e6ce85c30846002cb2b8654acf33acc48b8ae515161d14aef56779512330448b90f0acaf047c0a580fc9ef31df44474463a66e0cf2112d41f1ef2118c11294bda71241ee611800e9ef3507c23194bd0ea2585c11293892c623de40074cfd99fa41ea7bcc5c51ef200e2b18c14b001e171432756298b7a595c32754bd844a118ca5e96290b7a13d42fc9635283e36da8b8d171169d56be5d49631177d52f621195af1fda00e4944864d1f8e16249b1802729793fb615d8fed297959d64979645881a103ca4cc4c70051118e11284632c8a5262b31cc232bde1932b22d6452cc6110c25e800f2ce700e42c093618b8a4d82b22cc232bde5912b32d6352b1955b65a78bb7177e2eecab68b38abff3164724c3091c912706181837d13820cdaae4c91b0cda2dc47998b72aadf0bdcab75499acca118c3ae843f2b92237446f95ff0f9e131caf99498abff598c3ae864d2cde57faae4d41f2b915266a4c95f4ab93089494484630ea20894ae455ff9d6215dc27a87cf2bfd59c65a48861169959beaf9837d0a9e35d4b1a8650acdb3fdc479566b96a2511c59d56699682511c5955665a83e5992b33c3031a8a0d72b32d663088e00dc75882252c75598e01a8eb12b5d598617b83db0769597e25e800eacb7034c1a280daacb3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b4ab84c0392ca707bc1ac83610716594a939c961044a12a43cc92732e12195c3e196899d665a22b84d70909ea5b3ab89c1cb066d5c464ab8705028205fab87cb5d2dbe2d94b86ca9116c15c2ea0c8b2eae1312a43cc84cd09e6108c01284f50f861934329856528be5c2435d8039241207bc4ab8fe707160d5ab84c6ab20d656fc75996890cda47245ce570796e62a445b7562d8d5656b68e495acaba32e5cae88b9ca1e32f145c2968911e22b3c54490f10e8a571a939c961044a12a43cc84f524e65b3c32b85f329e65b54b168a992cd62d1c5a58b4d0e1e36fab16c7990fb25704b44800f0e1623b47c955c1860e57040e2962cad9f5b3cac695d70bf15c0e6a78fceade3160c758562d85060cf2b12c34900bd49ce3ec8d9d099a108c01286530aca1deea2f8e950ef5390635e947292c3258472096d725b61f5493952db91c216f49df84231f5d49ce4b087bb09ea089472096d7277e365449788af128e4b6c262889b235a5bb4a6a8127083e14ac87d8283298a236c47186c30066054493952dbadae133421180270c9a1594a8d80370d8539064b0822509521e6472088e111ca16f42e28d9d099a108c01387bb0faa20044038faf297e22cc43e819d02064b6c35e96e6a5b7540c96d837d08fa05c476252db804a3594b4b4e4192c2089425487991c8258942ad8d9d0be653ccb6a87d505ce1eeca818c592c5a22bc96d562daa0643ec00783092cb95896720896109521e64b1285650a4a108c3ea84f50f765bc445987fd2dfe540cb1685f8adff05d4984562d8116020c62c80292c5a003ab78c9612c4a15943dd84f50a4a1f5421184a90f325bf46db85f90d7a5bc4a81ca99169e2d1c5869607164a2d241b69502ad9b0f9c1db562592c254144b084f309ea3904b6684c52c5217e4b76852b0d86254c9848a1b2c495bee398810310055b362668423004e193440088050e62097c01b82e12c261b0a720c96109521e64720855b1b3a17cca7996d50faa13cc3dd96cd2dfe216cb8186430ff61ff4b7d96a12e0e237c00780a300bd5c1e18381c503520d2c19d5703ae06003c07b970599921952b81c73104a6201ab7fd6cd12b25bf487d88cd001e09fc40180a32cb55b364ac9505119a09fc16d96cd100939063ea8e40a5c3159429280332dfa36dc0a886bd00be4b84aea56fd81da03dcb77568f829203dc1b081a1001d55de1b083592aee003a720c9610f7613d4112968f098a17e4b768e412dfa216c3fe88af0ff6332415284c509ea1e6432796e71782014400795f526ae07147d281a92dfe2d3cb80ce0916c55bfe0ee88f115aa2a5c5aa8e09168e4f4c5a456fd89521e64a6a86bd2de25bee54c8b4f168e2c34b038b491fee540e4798c31205d39064b084f50f760a94112968f0bf25bb429584c509e658a436195032de25bec21088db0e621ffc72081d70052230c14987091fce0b6c05a80c7202d5bee40181032df2093c01c56f980525bde040800eade3022c04196efa5c200a2b76c64d2bae194ab47c4cd08460094013864d0ca605347de8e9528be0024a8294bf100a236c88b8360a9ab193c5e0805125c343ec0074e41804a13342fc8087011602041d293d692c3089425487991c8216bc46e88e50b7a17146ce84cd09e6108c01284f50f761f544b08d95124e24bc4a38ecb29aa194497081dd2c1f239446e836106b20e0497f54d5a8be0d840ee92e1970a2f144788ad5152e2e046ec8b7e92c3009c01292e10d56258435e86bb27ae5354af1800f00720e1c0fa80a506c153561b196f12ddd4f5e1ac800f1b7307d401c49618d563acc5e2800f2dca583c1ad83591b72419c03096ed17522edc5df881312c14b8632880fd28be00d4019814111221c045e293d72ba945c61c980d89c833904b6b92e11c825b5cb7084f50f761f543cc96d72cca1aac6ca94d522e15996ac6889b2baf0534b1a54d58d565b5c25484cd084614d4329814d0d862f142b188f115ae29ec49c89351b2a5b6cb6f886b2b862dbc58d8b4917322d740da92fd20911dee47688e70ef60d82720c7992d1e535427a84f30f761f5435595d72daa1af47209665239d390625496d50d7a1aec75884cd1c82194ab7ac17d2611390601380250d563ef4b1a803900120754b7a895305c23902b7acd652de75bbc1b1833f1fed5bc64a98e8b1c815bbe49c88f32db65b7c5678a8911123962b75c88305c2584aa6ad68f044a1e6427a84f30f761f5475986ab09525bbc262960f2de20a94b7294d526ad583eb078b4f2bc60df454c560f9d66583cb7556f1854a5b94569800f1f560d5c0cd833b0be6022c7de958cadd70d8c49c88f3159e2a2449a95dd28ee0df4b7596daaddf3acc6ce84cd0846194c01280271f7a517c0a680090d8600dc2c481fd2baa0d5c1be96e4addb23c45678a8916fa2e1c4448b80add721ac4448bb2add32e7c583860516e95a3eb4787bb0faa5ba44a996d52dcd5ba67599459098a0a94b728c5906fa5b3c2f98338adcf13d427986feadcb2cac54c960f169d5b8e041800ea7af32e49eb568fad1e5b54b70c64d2d9e108ab6fcb47085a2d6ab47c7bb1d66516426287d509e625643cc82a52bc6583c59596cf0cae17cca7994d51f4a23c4b478acf19825a34b6ecb51085a2d92af1cb4f16c610b4af156db969610b45af56d9836e2ceab6bc6891b39) (ReplayFast.packedGroup 6 0x13d411284cd004e23ac181838320da47e49e38d65066d5dd63e5814caee716f4b76958d1d625dc601a96348bdb23ac2f64e57adde4a1c72b576f92060e3c7f3576d97462c6c5ae8ac716655dae18183831aea239c0cf8acaaed32ad445057678ef62e1abb2cbbd0cda2e72b2dd65b17655d8e19e83370736023a74ac8e50ca6159474a576196a22ecc5de8e7916c95d7e68e8b4caa5b54b4a89d51311e55d7648d9695164a370c59e5273ad2a49cc5924f3995ca3fdc79c575b9c52449449a575996825d5ea2397559c122c9aba9c6bb0dfd5d461ac80b906c15d3e3099356ae9b044422c5529926a54a45c05441a8822ee2ba5c9392db621acb9c5749901e2282ba3c5c52e055d165a69447166d5d0e5a5944716695d0602b800eae7f23742b2573d96a22d143368b3eae772d3c2168b62ae732d242168b5cae6b05440a48650ae2f1af4b9a8650829b05343e39716ae6f2d54b96ce0916815a3e2b288dd2d1e5cb41b0573582821c12118d29d046211eab99c0870bf14a1e2959286ae630b64149572f82065562b96c1510ca14a162959284a24b44945b0572b86060dfc19b5717829a1ed4b8b87cf098e1d74af99668ae530a24213571bae4e1af4b8d864eae4f14ac35d864caab3200c91d9558a503239446e93d725025c0ab8bd6192e2b3f5c5aa5709876604dc073570380723f3c00756e1914e09d444f5665970a58a67e38b6684970edc1da829f0495589e5898b83270a2d5296ecb410ef6397a939c3f116793d0e08e8f429f9f239446e81f506c13d564728fd125111fee0388d6c8ef73d545bd41bbaaa206ea234cd6d022a39da0a6c14d2dae1dec2e285bd09e6108c266802509ea1fecb87846892c3589c58c47fb829a1dec2de84232dae1714266802501fa194449384e3125e239446e8961044a1fec4a586bb1d963f3c3ec911d86fe4f5a7e7c5c511ba369491d960e8ff705343bd85bd2dae1714266802509ea11a6493892f12c2257420a846908de1fec0498f651d99369601c8fcf001d1dee0a696d712c21dec01a85651d6214944978ca109ea13cc493895d0d7a44743274241848223ca3bdc14d2dae2584112877b1b4a49cc49789272c521bac35586bb239e5bb4093852500520a0c96e87d91a9e5beca62956b2e514b760a696d724e61dec6d29629124e1bac8e796ed0a4a1aec96e52738ef636940a696d712c2089426684232e060094013864d0ca61f6474a80fd0d760024a5f88db2e1136963bd814d2dae25846d29273098a249c160895caad7013c0075273adae108cb90864c9b4b1dec0a696d71ede5c0c36196288ef70534b6b8961044a5b846d286bb1d62194c93984cd00721dec01280270fb2517c493892f1296107c1bf956aa4e7599437589268ef71334012877a9b4b0534b6b96e10d562584ad6814d2dae25843e187fb924e24bc4ae84152be905364b08225095249cc0a688e10b7a17146ce84cd09e6108c012802709ea200440396ef297e06843fd8da52e1f1af4b8a4da5806a3694447565b8cda2e62b29c3910675369647288dd0f321f0cb8b960f2d1e19423fdc0fd02061624328414d829a5b543fd86bd0c9e13d4279911c8ff72584939814d2daa08946d286ab0d76596c3ec803909ea5c3c46d88e30e62003cb2984c50bf25bb404087fb0ffe00a416b81ef0579594e21196530ca55c1e5b6970716ed5c3e01c96d52dde108c01c85f91a9e5bbc29296fb1006093cb7c56ef90020ad4403565ba4e605346d286bb2daa5c0c27a84c525bb00e439488872df6200c12796f90bf136960a696d50c9a58a4211414da4e62584112879925ba1f0c27a96ef2e4213146d28035006605440a3814d111e5c9c007965b2e1e5ca646d88e326ed5c3ead78b8712aa1aacb548803050609fc23d85f9010601f47d2970eacb700cc014825f0102596c4015727898a1aac39890fb2d52200c01491172b5e2e1c2fc808701163e94960970f91e22b3c66089392e1e38a4592946117e936964b0927325ba1f0c27a96ef2e421e647da86c3006e14ac400880511c61cc496f825f001e0a0c6d285f32dd93696ad78b870bf20cf432b863d1b4a017c04f8fa4ae4b06fc11957239a9e200ab90cd9d099a108c01280270ca615947de80091f6a1b0cb8fc805006e097ab77c96124e64b743e19459098a13e427a822509521e64a6a86570d1617cca79971f2b5e2e1c4aa8da51f4a2df459596ef159e23ccb0c836306d2035c7b2970f28be050c171865508ee14ac146803903de08cab8fc1cb2bfd5c760df81a8a5d74bac06b839d03055c6e019888f2df95356326852b0bf258a4a6a97198066223ab77ca8919825bbc72f881d29ea2d226d2c8f1159e3304b778da527262d1ab77cb4d1cbe2cdab50c0f7001d570640e9418a5bb49cc4b084a90fb25c0cb5085f329e61f6439487992e2e570400783091f261df4401828325b95a8693989610fb213d4b8184c509521e64b8b87290bf25a84041808b0efa5bbab8bd66b153258545a38b0d2c0e2c945a694610e9a0db46188adcae071ca47b78d9d099a108c01388070aca040ca5f527392c212a43cc92730b7a17146ce84cd09e6108c271802509ea5c0c3e18eb321e258b4b8ac6510e02050407e50f1ab6a43c2b81c5c50b7a23743cc87d92e2a1aacb6986bd0d7600e4b819288ae2b194407e81410e02)) (q (ReplayFast.packedGroup 6 0x89425487990fb2003cb5c86a30f025a2c92480391e1a095c0f48229057911ce2de8c39099a009c271842309e602040a687bb0f86076c239892f2ba65a2c2e288e1001e369435d878488e730e42de84cd004e05343e181db0f7613d4271842309e61714040822509525ae42e288e511c2003cbb78da50f3216f42398781a1e22df2239c8e511ba1aec92487010dfe1e044ab847306b130e627a87b518715d96bb28b728f0b5dfc47288e10ca2162c1e28784aeff239447087810b1206a41e28650aefb5a2c47288e107a23c64323938d0dfe22bc9245623953a1faaa95c3f11e653c3647288e12c4536e6a958b80987316f404084c7263e1d743a88081044a1e6427184f30f9e131c3e38c390b8a003c4728b7f1b724cec78695a98d5654a2786c65125a603e49d34db9978a2394285864b1e1a0f441eb8fe507b208fc1418b852bb600a44788403159e510454e87150fe130e62e2800f0f8e131c4728081044a36e435d86bd0c8e30e401c4db989e6239404082250e021bfcad4846f02f636e2bb4c25100514e165da8b5f270a2c72786c8e52de2192c47dc25d07ad05360408225060a053447d855b0be653cc99b8f0d08c523ee27a88faac9f0c141ff93b6abdb132c2314db9aa0e00a247dc225010205342de85f90106022c18284c5266e00a4b6383ce829b0204112814d0ab6367499b8e2501f623ea0a6c4f50299033619e80cd066d05360408225029a4d84a0984a90f32593c26684f309c600940138db90fa21f5c3df95ed001e4cecbbe83d907fe3accada97690e8a30845448ae7156a3e745918bb3177a2ee45b2885d1dc95df618283cf033a5d8abbdc66d16e15da675995b517462eac5d38b1916b62e94ae3885d059a59dcbb455eda6c20c14b45800f26761a8c924803904ae0f3c1ff911585e607d415e4db9ac9e1334013802509c60204112814d26c2504c18284a91b721eec3e195ed12aa003c99d976f222a0ffc1e7825705da11dc23d839303014456ada87992ef643c688a90f0aef72ea45d58b6d16322d6c5cb837317d15dbe3968035006603e4b9f888d07ae06843cb560f8c0619b49c955edac9e36e42668027004a0204a098225029a4d84b4595ed001e0c141ff83cf26c2067482355ed8f861eec17989572dce1aec00783050e5a00e40fb8257057a0f5c3be864711cd44769b096b89b73593c04084f3044a05343cc8db9223a1f54af64dff9bfe2222a20cbb716be2c741b99440abdb504c2549361099a003c99d8027004a583c823933b28265dbcaf688e10c9a1b0c2c480372ba957b6a09933b2ede25642548b7d178a4d8418297792bda5a5abbcc039271a3f4415588ccabdb0f6499d80372baa216c2c48651078a06a40ee95ed177e2c8c5d98b6506e65662af6d5ed17015dbe01a803311225752b8fcb7d178a59fc3a455edabda2b946f1511d9b72593c0409413044a05349b084a90f32003c99d8eb321e136e6b2784cd004e0204a098225029a4d8418284a90f325a2c88e87d51f32583c6dc88db11c21ccc32681a50d764f5c1b0838123f1583e7598305035607549e3819d079e0f641ff833116fa1d246108ad515ce583c32686ab126a5b3c4358de317655b3e5db8b5f278a2c72b07c8dd06b136e60408225029a593c266911d09e60094271968b26c20c146dc864d0d76003c9d3c03903ea4e326dcd361060a5a5c00783051b72191c9d3960e9b735a2c32886ff078a22bc0d492491b7144760408225029a5a2cb2784e309e64d8418287d9001e4cec0e086a32492588c46d911cad1703e435e8650ac474e340f48038a71b588c01c4da591ba36947aa8038a08f0c141ff90472719593e0408225029a4d8447d54d590025bbc44748fb8eba0c1426393371c4a03ccb4b414d860a153c21193370eba0f3c712846301f62f0412895ee81030534bba80812dae249c49788fb1202240c4a08943128a593c76584cd0b7a226cb6787d70f7e5bb409394d50b0200a47da86c321f60a940a8927cac9f0204bba96d7029a24bc20e91ad0a9e249c4a1894111f608943df964eabbf5b7caef564f9d2a336c836945f0ca2194c3558fb5256256b2040c14d0f7e0202b06ca992e865d145a38b0d164a2cf442f9572a3f35cd40524081829a1f440404fb3806e3eca722c64d0ca615947da8fbd0d860024b8f8e4481030204bba814d0fae5834b2791f9098a05343eb9775072a3164569976f0be65a2ca79576fa3f213d42de85f92ede5dcab27c14d0fae0204bba964f2c195dde5488b46ac9f02040a684f52c9d5dbe8fc84c509ea16f42fc808b0052020c04094d5001e3ed487d4081829a1efc0405721a88e2cc2b8dc1fb06b102060a687d1029a47e46d1814d09e647e430891cf2eea5b54112971b01020484384870111f6240c35d86bd00723fc4007571baeea05348fc8611239e5b54bb99775029a1f5c8fc84c509e618448e796d50b7a0894b8d972700721844475976f0bda3fc4471966faad649f28fcd775029a1f443eb87bf23f258340a684f523960534bba84f5099a009421184f31b3a0894475976f1d2a0d6cb9a945f0ca2194c35d85c527ad47e60a697750f7e1f5c3e884f5099a00942118d9d044a47e4b3788db11c2193432997211c8a3ef2b37c0272c9e108c66d88eb060641b4b9a93c72cde1aac7da88012b5947e60a697750fae) (ReplayFast.packedGroup 6 0x8c40ea93f5254108c6a8189550461540e35d803905ba4b829c6c225011a3c1424b849b069612f42e1865300163ef408c80230aca4b94b7686ab001a12a43cc938d0f761f540ea96f32bc54e363cc938d253a1eec3ea837d2a054e364a986bb1d1611ea970c38508e94a86ba28e072e854a1eba58934a2a32ca40db8b10a27f45444614f05811a44fc7825249a66e0f3a8a8ce69079d44fe24d96d0a1b7436c5db50f188023e6612697309e0b3c14046849709360d2cb164f05811a125c24d834b19bf1eecad44785849a1e1414947ff836e2c821e1c57b0b1223321a5c5c30aca4a1c049d6ef0071023604680930102053411287ff0696308c3269663186a0f0c21184f50bf23ddc97b88db25410f0e3a88f7687831d44473434b8102024c04687ff0782432c32983c321e256dc355834b2b591ffe1e0808d0126020411287ff2cc6337c18895068fff432c2b286ab0fa243c41888f19079e095c0d380390b0a16248a895ac8f073c1c58e43c1812602043c183c11846193432792e3186a03e4146852b001e1cc4b9743c18f0602041128f990782103c20680290a9e59221e0c783044a02047cc9649078208940408f99012605342a786491d2e108ca8f84f50bf25294093913f11cd1e0e0408225188241ec112808118825564b2443c18f9602321a5c7d1011b02340498081044a0d2c7cc83c11e0a5a3a1e0c225010202341a58f991e0a023404992870f060f04112808106963e64afe43c18faa1ffc1128081011a0d2c7cc9249012613cc1e04f99a676192447d43c187823c16b248e9791c6192474b43c1a71a153c2118fd3271a192435583c107ae095412d87fd0052100c093800f25c259ca3ffc08d010208943ff8c4186223c123ffc34b011a02041128c4111c60f3c1e88f570ffe03ec7cc4c418696023404082250d565564620568fa71a153c621d38d0c9223eca5283d704aa096c0148127001e310cb3955fda9aa556632483d1294b0c4c00752498f8e023492480930ea24a1c1a5878301020894a6a864907a223ec46f8db8a4931f1c92443c187825c8a9c6c65325b70f1440352498ea20d2c04687830126020411284f509e6131c7e9928729aa192492488fb862223ea924d2871b72237c1eb82550052100c091812712ae1c247c8c00f0d86310e0a8805e869702340498081044a308c326864f25c614ac12a834b294a0f3a1a5c25501f2308c61a828d1f2255620f4cb1b10d62c72046c08d0d561e0ca94408d811a1e0c040924906220d2c049814d044a12a43cc864d0c9e337c27a84f30faa142c21196f101f203cc12883cf081a0a341448401119a2564380817f188659b49c681dd03d2236c96d54419b4a1d22621cb39176e2efc5b18ba9176221ac621538d959e2b545448a97271a37645c0538d976657ac5d152db91ce17e4950c1a52ea102360408093044a05343c1834b249258b43ec83110c9a193c66f842301e6094404688db03d65c72046c4f50012239c2fc81a52ea202326ffcbb7177e37fc5d4434b8f8e0204049875124920c443ae8783029a08941a595d3125e103466f86bb0d7a4e9a1a5c7cf0695337e326864f0a9e03cc014434b8ea21d7426484c72c5a13e427a831111ce00243cc864f01e600a412881e9079e07741aa83d908020d2c4ab95fd2dce576cb328b7f170a510466f88f0a493024c040966321e3432cb244783810208943c18f6f257643c4188825d248b00e407c83d6a1e31e0c3da80810e52024c11284f520f61aac6dc88df0efa3104401854f0846192412a80290bf2049c1e84db9801e0c4c4734c419a9e20023c1c7bb012602041128c412b1a03ec007872d0622563407984c5005209441e7828d0f0607a2620c7b5012602040a684a90f32133421180270f864d842b2864d03b6003c6208c39862230e2620c6bb2ba61e0261cc72d271a07dc01c41e984a206a2049c0810b7a171462084232d7231042de84cd029a07a427c84f5004a108c2e288e511ba02041128c3918ae249c481894301265cd41ad40938126060c8784c398b7a07a43df8c41099a009c0a687d703b61f4427a802509c6108c27985c511ca0204112800f1b7249141e880f9187149162c784289b7316f40f48c410fa236e42e287bf001e053426680270fae076c012809309f213d4271842309e60204112890312b6491407c962d0ca149162e288e511ba30e423790f181b64a826dcc5c5188216f40f487bf0fa2003c35184cd004e05343eb81db004a138c21184f311ca0204112968b249230e401c842904ae25441eb86472dcd31063e581e89873239447083d11e32191c969938c88e7203c6208f3283d317142de88e5010205341128c39099a13cc21184e3004e07a4493847325b61f5445781db001e36e407c83d703425a3a6dcc8e511ba2384878858b0c8e0f5c0d08db8a1e3239447093a688e702042de8c3908461714b5c847318721f6404081e90b7a138c21184f30b8a0534112800f2ba61a8cb4592491e1a00e478e82290f0b088c15e41e98b7a30e421185c501025ae41128081187211cc0f485bd099a009c0a687d503b613d401284e3084613cc2d784a90f324914878968b0f0943c67598b7d2e3e3694af58a8713c22e04595831d1bfd3696b6c8b228f0b2394470977d0852254cba9977883d311cc2de8c3909c6108c27985c50102))) (q (q (ReplayFast.packedGroup 6 0x2eca226d14b17710b6e146842884cb0a341e94225976232445db4081829a1efc040408d8b8600e407c86548103053404682250d12156c16d87c30f761a0c1328081178a306c25487992c42302c14096a285b74f34132c08d044a1a243418c1b029a156c254879904ca108c9b195e90f765b4a112c14d05b602341128265089a020400585c3092e195408f945f01fa05043c28be30f761df425d84f328b213d43e187072cd232e44ab47858b86125c32a811f28be002c07e8141097612a43cc84f328b213d427c87bb0f861c1cb1089572cd245c4b32444d811a0b6c112844d0b7a53cc79c844d0b7a053416d865501f6587424d8fc4889b0994046855b029a0b6c32b84a908464d8c26687bb0b8651645c38685005257a4b3e42658f6a0536226826526560b6c6c1808d0ab6053426685c30fae1f4421186550d061a3c0059363044a1e14a2f80fd006a535466d960c8f0b360c046855b029a13342e1826526c63dda132cd83029a108c046855b099a170c16d844d0caa1a0c347800b26c612a43cc878501fa2f1401a826529aa5882132cd83029a108c046855b099a170c16d844d0caa002c347878501fa00cc3418c1b26c6099460582832ab109963ea8bc5099a003425487991d660994b3f95f5235646b446181ab1bff1d245be47859b060534211808d0ab613342e182db089a195460d84f326c6138c112840d2bd203e46ff87d90d46162c01c82d70f0937fe6c1814d084602342ad84cd0b860b6c226865501f2306c20684f309c608943ea8929115e3de489f444d829a11343e895cc889b02342ad8d83029a13342e182db28b21a142118655001613e427a84f326c6195c254844d28be03f401a81410e0e37fc7d794d49bff1e646ff87d92c42255c6c696649bff1e643ea89531f32578a226c08d0ab6360c0a684cd0b860b6ca2c86850052108c32a84f326c6138c32b822509521e6407c95e91d6637fcad787d92b6a1a8cb3b8b87122e59e42c58acf2bb62b9401c88f32d7a2a2c16b8785089a1d14a8f8b5a9bff02342ad8d83029a4d8c21184cd0b860b6ca2c8685005257a427a84f3044a12a43cc87d51bfe547ca4b82e712a6599423b837d170e59fcaf58b7c9bff360c046855b029a1f549b18423099a170c16d94590d0a00a4af4800b0cae089425487991bfe4cdc18283cf05025a5a6ffcb87294a37fca96cb6307e22ce2a52cb552cda2b3c5448cc12bd6370c598414d829a4f3625e97749f332e1c5a0952d16a91d764728641224d05363e5814c84634cdc1829762829b1f1c3ae875105b602342ad8225029a306c3478683081a45244ae8f9909c613cc25e8cdf0d464f3425e8e030461053616d808d0ab608940a6802901e604ac1e888e506220c4caf78654829b1f1c3a882db011a089427184f3097a337c351814d279b162c31f8f398c864f320a6c225011a1d443e384bd19be05343e780230eba0b6c2ad86570f32380c5c38f391f3208c601c80f90462003a79cd6af1e720f22a20c6fd08f50f2648d89172d3249241f883c8a4932cd46e18b5e9b0702346c192490d1257326c1c7cb1b0549263e88d82a0d7118c18282812491360e04686890cae0894254879920d6132425d80811b065a2266fccdf2bd13de61268f78a0d712ec835808d0d121324a7985bd05b608942548799010205343ea8d831d664f3407d800f062209441e783d91bfe59b45be8acf151257aca2053cd8caa08c489383132bdd360ea7982551b06238c3989647224d41ae25d808d29e6156c11280812a3e0c2c1e883cf01f65b1a31cd51f04aa31040eb86389b0753cc4038cdf8c86529231cc2e72a3e0a4a1e0d51f07a50b6e66f83c1011a18f431c822505b6306c341906b1f66126cb2487d70f7e5aa46c1932b2c1a46ac1819640a65725146c742db99be0f04046855b044a592416d8fb3265613349b186a9001a1f5c3df80232d52098497893cca0d7023431e8225294a02021e0c08d07821a0c9958bc520d656a425487992c925882835c08d0782306cad4863d044a1aac3dd8d8320d556fe1819696a0d736549434d838616449a1e0d32b2b520f0404686ab0cae12a43cc82db19be12f483595b52d0656fc48b8ae519fe38fc89e893499bf56a466f42dbab521aac16d86e59702381c5c142db811a156c34280290dca1b9c72082db1b062332b24c4bd078158dea3b8934ac17331447855a98782360c5f155599f5e24a2995c4bb0783023411280810ab618f499586392ab21334a5383c0aab318f4a7994a5846252948934231862209441eb408d811a170c24b82310c99541e1c791f8a79b12f45c3800d11d61efc0fe93cd2c15540e47593cca7eb162444652e18d7a00e27ded77b173508c6046849709360d2c1188fbd25c14e369c68fb716694e367db90d916394b961e782a908ed4b8635587bf2b593e66a8f8f990051436e170847a9f7b1f44118c08d092e170c118864c9f730ba49704f05adbe3ee4b6e48c191821c02760d6db2e72376454b8ad52cda5cea118c08d092e170c0058f050462194c2b296368463023424b85c30ca63c140058fbd0232126c1a596ed0aca1aac11284a90f3212f49c6823112ae13d427984bb0e1241acadf95b521b63b0430192a1a0b62d12760d0db11e22b3c5448cc1123224e47608fb72dbd08c60058fbd0232008c97286ab001a) (ReplayFast.packedGroup 6 0xd3447888f306c659fc8c89629170e59e4391908b2cde09940e881c92c2e52eca5f96c11005099639182652cde4dcc0e483572d0f027c007567996fe4bbcad69679170559fe3008bc517aa3e92b3cc435086618943638b81101e578c539566f86061d9c19d88db0e4a1c9cb37434dacfe2e1c3918acf19820c0c3ac834d10b659e41328767100207440e4852500525a1c007975b00fe5a42b43c9332c3159e6405875b10724e3caf99124869b1c8c18187590f3224dc49a8433086a1aac5c19679101609943b381d1039252fc2928029001e03c42e2834cacff4bbc5c395ad086a10ccaed8799170659fcb3ccacf19822b5455c8917113e4e2c2a086cb180557f61e48b40a1171d6c8454bd58b7a2f52af1d38b0ae22adc54a8c90a6e749349b981f52d8557661e487c70f9e59a21a6c64f1d2201fc095805f069a0ce2739c5c51ce554b62de808b2d354a4650483b3126e08fc948537383424932937c3e705ee0eca8fac36d06ee2bc271ec5bd0cfe5d3a3acc75902990f263cc822510161d6c3e383c91072474441d80f326e60c2cab087cf2a5a38f41ec926f17622eec5df8b2123ea2d8a937d66d15aa2ae45678cc112322ecc5918b6524de2ef2a96c6570d1652945e295e32cda57645dd8bbf16422d8ca9691f4abc72b3c6609686aac3547c621537381e60c1499b96571c7b0f5488e87f90d56194c4728e3ca23b4b8c32888e5208f1fe41ea43c98f8e08943ad874f10161e641e49561004a154c2af8559170a4d841829373208e44729b9c5bd26e54476b4b83d92bc658b488e8650aac30c1442a933708c64ce40118285070227b41e7808f068e16f474852efabb624da1e4c3c917094a0635591c8879308943ac83c90f8e0c2c21c952f10aa00942af855326c24bbc2ac86a3101658b49b0843906161e64328864d01f223742e192810b164a2427695611e320f64b2095e3978a23c45678cc112322e1aab0c36106b20e1c8fc552f88020a141e75373ac5a1932654ca9d0fd10f263e382250eb21f3c40587992bb632a442a80250aa6157c2ac936125de5afc49a86ab0ca244747fb88f3126a2b3c6608b83170e32241e495b30d962cba88ec9570dfe1874b884ca988e60a141488e4a98870c2cab042f3a9e636da112c081044a0bcc39187671186310c654826519be306c39b840f00523ebe292911c99bf1c8c14696c519be1cda654c7230f9222bc552880298875acc49342f38f9e0bcc3e382250102310cae98c1b081a576c6e988e31f5e5392621c7270e4a238c46d95db0d06249ca09892f1296103c20680290b4a158462186ab0c9224f42158ca89887308ca72488f888a54ba179c7cf044a02043b388c30f8e576c3518aa5111e071c0cd8c1b124e574c497894b081e0bcc01485a50ac214746e98c42911f1d9c4618aa503a60a34497914913da1a0c4ae800f154a074c14689ed0b862fc44479285887a10ec01c4ca987ae32a4abb4f7996fe462c5c04c4386220f5c15e80f9007127b618993729187504c0e88c1a911f074c1468aa51c9509962e182648c774cdc1e84225844a1c8c3e3888f250a18ecb0b96ac8c774a14a6a852d0c92191431d852511f6310cafe488f844a1c8c3e388c30b861714b5c852b0c964a2412e88fb1006585c44748c381021f1c11289ed0e4609947bc96b911861494295825d038e200c9718029111e585c9784f79862603eca3f8c230caa5b14b0b85250a5600a4af180389187020400782658a5a129c400858729a908963e38265044a58b418295db11c224dc215947f29c908963e3962d04ca02043b381c903a20c143e387992d122eec5df8bb7101e089446e85c5118508965df9699001e59e4b4c800f060a195c7bc8643122e129c57284cf152a0892b44d5db1ba65a22b4dd4f30bf95a6618280fb1ef2308ab44c1c925120724182947f03a25a24327864d01e600a4290800ead131e6432b94f3294a5a24b47cbc511e15a265678cc1170e2e0cb41c9172cff203c5c042658f9e0992b3ec5c32cf3193c32680f30a4200a2b3bc6572c93142c32642658f8e11cc13288e111c65394b16947f81f6308c89383d10caa53cca52812b0aa21aa2319c725001d09963e3962d04c90b0e1ec947e84cb1f1c2398081058603e43b38aa504ca0c441eb4473abb6374a161d6490f3202043e3967703a60c440c48009154a576c1d383cf07ae0f6408e82db00524bbc3198bb116422eec5df8bb71e66203c38a8ae51de211cc54a82c90586092411295ad126e276476f463387b2074c0cd8aa50d4618cc01c82bd08da11ac9699678a5df16f4a7985fd25de17d2b3ccb870f322f144788acf1982246cae497651e662e6a969d4a52c6518ce04087990b32147496994f30c6559de55295db051a374c7254bf197e2003ab24c0810ecd590637f846f0e014b4e2cc851d0ac24b4ca5284cf178a2dfc4788ad5152e32445c056338e0a13ec3814265954a09940e955eb87265612af1c14f0252017aad4c8e507ad556697886a8a94b1a04b4d5475a8ea074aa4bc52b10fa200286dc43b21b5518e33f85f49e1f0fdc78753cda24e53ca8b8c2b106ad44fe29380389f5f03ec1e84f99804e518a7bcc6550aa24cdc79cce2507aa0acc1304d83943600a2461d4e511ce1e163b385c30efb0724007444d9fee23cc67f9633126e51dc226918b2296)) (q (ReplayFast.packedGroup 6 0xa04a0a56c38c0637cc3368ed5148253f448d528ba7624a2a101c20317015b069bc8a82ad7f0dcc35986b1126610bc67c96b3132a2a0c0da827504f62604b5ec21b155a004ab59c6b300d15ab600281df09a21dd2868c4b1104e1d12101c20316fd0b0e2b6922084070b0c1128799216a080c589488990d623ccacc8acf15aa2a5c648918b0ae210bc09f8031132a274451b81e5091a065451442039d6643441b98203060336545aa42039e0e0dcc4358eb30c4a0c045498c912316080c5438c2115365ab2180c3151d6618945448cc1060223c45c388891f063aa46f185450d92174cb57c11723295ab62b896ad053e30f4877848b09a2145c51e8a34ad5b15c409f8031132a285c51b8437091a13444e1848b075e1fc2101cdd904064dc45c3430195aa2a5c1808dd8ad472a2466093caa1a321ac18a862511e6566449a8acf15aa2a5c180cc91231604fc2b88a9d03be07844358edf132a43444ec8a371c1212341808a28a1a304fc2b88a9d03c200c44ca8a17146e10dc24696a314510c06180801f04924342246c571091a1342b51c2ff075e42242458c3c860328f44ec8300a16b08945be4e598aba053252bc95302fa362a161c2251d66224c3cc82c3122639645d28bad166a2c748ff81b706da202c4798081159e2a244f9874926ce151c5b884af2d362d7c4a48a5704ce42d460d8b4b080a24c252bc36d105a2a8c553898d00e6450c52b832aad3706dc1b688f3159e2a243a484af23fe151c56a8a9712ea4b3456c897913e65a6c43a96ad08625a8ab56c36d13222a8c416801b29f20bec96356a3a6f220b45518aa71322263409a83ef08a95a6e0db836d11e62b3c5448749095e2b5454b8975259a0db44798ad5152e33e43b88773159e24d449b8571027e3b7c844913924e9396672c8b7ea6cf1a24913892f00c24d9ab4bc07307de0cbab28c141023205fa72cc2c31b2a39629fecc910ae237644798acf151227cc3ca8de7231604fc1519055277700c487a93fc9cb321ac16182250f3224d43558e590b7a1a2476e864f116e02042fa8f05a44e185c8164e59acda2b5454b8dd923160a8c4358935192215c45678a9d13e62a247fb8eb30c4a2df472c8b0b164e2ca476f8cf9085a379c4ec8a3d227228a4180c3010006145c3f487f1102e446a72cc2a3027e15c43ca8e59162226440188de7130a274403992c303c939663ca82a30ae206648ff81b71e090b0e11287990586112472c8bb317562ee4591965116760db447989352b322b540f08a972776324272cc2c3089208943cc8e591701579e4798ad5152e24d43b889371dbe120caf0ca2d096539667598e591d6657844098b1323fe2caaaf0c86b16322cc41b688f3126a2b5454b8c9110de4eee8c58571027e066450a509f90ea427a72ccb1b1666579c5d1444d836e4dc2161c2251d661e64312844d2cda2b3c56a8a89153a2a5c1618bb317562ee4b6e8b6516463964b288b3b1bb232446d283a7085e1e548ff85711e0b3b7c3a4881513b228f4241911b0a2e30f2161cb8105861e64112966d159e33049dd886b126a1aac2de8b7d153a3304754967718890b0e3cc82252cda2b3c4f98cc115123fdcaf093bb10d60b0c704969516b62c3c8488b26858708943cc966d159e33047fb8a8913e657849dd844d0586330454482f506162b04b468f050b9a2cfa161c799044a3fdcb368acf151233044f995e1277621ac54e844d08563accb4b96e516fa378c40982c2ad2f08943cc966d159e33047fb8a8913e6578422686c72d2d57867598ba516be2cd458e8b71249257841f881b70bb20cbab4bd66d159e3304b4b93bb96662d749dd8ba2ad2f59b456a8a970c4a21ac6ec8c91126a0a8c2b89691827e29cab44d55b06b5544e1bb8b02a187430c6b2972aa9770dcc1ba8aeea6ef2d244358b4a9b2730bc6eb475b8106489a132cd93297508963e7875904ca1d6c41b87230ece1f1c1129377238657d420a94bb83a2306c39b5377906e1c8ca5d8d93154a200c42d97589b270a3441b8723039246b429294be8eb71f3c6c9826526ee1d6c3e382252c294dde6c98225169e1f1caed97009b27089413287591b260c0c3ad951306fe073c19d972b083a46b466a868d0ece236c47087250e4e5bb4ab5851d26ee3274a4e8d1a8eb70c0c1be8415066e1d6c0e89679983624baa89cd9306061f1caed822504ca1d643cc928725de1aacb9c96db0e2a544c4058cd510961d6c426868f083a54b4999833d06c60e0408d96650ca223e42858ca9159d544e11287c725de5b6c9438d932bb609943ac94bb235a1a34493895d0d8e16942b0850b2a2558a659f95fd9c122d4aa89d7390f3257f4a898b54abfb1c5409f8625159e2b5454e8a970fe2324414f95d98ae229ca6c9c7cf1b253b06baa8b249b271f1c11282650f323b044058d932bb659b4ba28ad515722284bab8b0d059a2cf2760cec11b27364c4a595f49d83576c7fb94bb2e8659b4ba2893507b22b5456c8ab9152e25e49779757027e3b04b9c82a3161a2cf438a8771059a44342b888a108b2150c4c886d3238952ee49791490d06257279ac0350d7a3ad2112c265044a3354207868f01e61f1c41b95db126a4bbc355842b1e6a193a5eac6770cea26121e4c655023e4742132c26517090d3630b8bd484cb1f3cafe95d906060f243e387590f32) (q (ReplayFast.packedGroup 6 0x44cc0348d830a4a169c2b04d8386022c94600c30b14b35afc7a695a6860346b449740698c0626444be83730cae306c36d8a5904ce11440098069035e086a056c22516fa2c4c180804711261e640568b7716d62f144788acf15aa2b5c67f8a8924522a5c53d8ed51f065ab4687919291b32b3c5448cc124523e0c8208d0f209224e2056c3010f325a3c46c837706da0d8c05683010e1a011c1128203159e2b5c67f8a89198229ec71c89351272216c2158c01004a009c29a88330a4a169cad1856111b6238c398872f0cae07546c18b6516762c24007809f1971360eb61891b1bc22cba600c04711b20db4056830104061e645c38d0f159e2b5c53d8cc119fe48a4b618d8316b1236605683010e1a011c10188930f3223cc49a8acf15ae216c43a8877151229ec71c88d92baa40dc01280270a6a20cc29285a72b46158447186570c7a49d45d086030db61b6409a8c00a4eb24e42158acf15122b5c53d8cc119fe3e0c93a891b2d860f641e88b4507d6412281bc799206d57563cc8225008e0c0405688d911e624e4215870d159e2a2471c893510b6080caea8025004e14d441985250b4e568c2b088e111c61cc439786570caa0754b59800f28fe0144b2e9600ad6723cc567893510ea2b5c53d8cc119fe49d448d96c307b22cbc0078051067957563cc8047060202b446c88f3126a21d41019037970e360e49c842b159e2a2456b8a7b198233fc9148f8324ea5b0c5978207168a41244ccc677206d23664798acf126a21d456b8a7b198233fc5b28b59245249d4b6140ad8602011c112820311261e649e28acf15aa2b5c6608a9714f65ab40568b7716d64ae49148d0f127210c45f5899114925b1a056c44912b24f144498935015a216c01388330a4a169caea88cd05522012180c047040616ac46c830106c60dcc4cc86bd0d762d544a985ab126a24e442d842b1b0605ec745847c8603080c11285ab11b2011c3cc88f3159e2a24b5986bd0d760c0449a8d0f12725b4442d8b7716a648a47c189531b0604148248b3f01e655826c1cf531b05081e62c8305040e2feab68c8f3126a343c49c885b08562d5401c895305c2520423d8b8724ea3164595430191262d9c47980ad88921c345678a890fb624e40568f8306015ace1128203008e5acc4ccc5ab11b224d442d899916a95afe1e88207879e03cc10356b38f3223cc7148ad5152e5ab45678a890b562364b598b77167e48a47c189351a1e24e442d842b08622fac1858c11020a3d4c01490fb224e095407d96f2ad6711243cc870d11e62b3c54485ab11b21f6c44996b31f060c0496956b38f3223cc2d588d9112602b62248ad5152e5ab43868acf0fb6343c49c80ad06035434b4d8b3a815b3304914928a808f080c85a80ad16fe2c4c3cc8301008e23ca180c3730601011e0238b66a58f36545a94a2d84ce20b213acad714f62b3c54481650c124f7c370853f29e908063598ad5152e5ab438686b117d6291c5168acf15122b644bc882d182253d462d81630966120c3b887751266080422b40478f322b5454b96ad0e1a2b3c5448ad7136225d464b96d91062224cb59801b003e2a0c0da8275205e086c25796bf2d821ac43598603258e26442da897d002601942ee86cd1452011c05756bf959e2a24541870d15aa2a5c56c897912ea325c48987db2d364de4b5f9133a2662cbab59d6d92d655b066ca8b58a26710ac2168b45060a504c7a68c1a815b02b45bf4299a26624dc14c82a30425236641980812de102b65898799015a5a3c05690b511261e64b60837306ee2d9c5c38ad5152e5ab45678a891f062b3c9148ad714f633045bd86b10d66180c3368991230a246c52488d8ad832e1c5b38acf15123e0cb59c7992d662dea562c72f15895ace56a8a972d5a1c345678c970d621accb5996d1132911c635886b317d6304433983f5123502b685a86ab04061e642d580ad11e21804b0f895308e21a0437f44718b56254c4cc870710fa21fc0ba8038815b42d43868203159e2a2471c8471062a02b45c356ad83c221dc9e9550d88565b741829337079e31041e8825503aa2f0419e52d395b225e45678a892d8145462a48744815b16acb788b67159e48a43cc8ad5152e4fec36386ab0c4a454449b8cfb10b629cc09a89992a1a1aac4cc813d159e2b5454b8ad912f22b5c4d880ad16a926662d58953133220d450d4999805205ec969420784aa00a2056ca891f061e643868cc1192e4ec422b8455182226141f08a352d5a42a45148999008200ec00184d10eea08041038747015a202c48a85dd0c022d0457c9701294a00a40bc88c0ae03095487d96f39816003ab78c8330a4a5b9e3408560a77b2b644bc8acf19820fd49de891aa45333045448827245253d2238cb870f3211c431286c722a233ec59592758e1a2b3c54490d11f062b5454b8cc1036e4ebc3a48c11130a26242578a352d5a42a493a8966a2a31c3456a8a9727f624cc09f95d90ee111c63cc8ad5152e4fec5678a8912ea27cc6608cff0b561c343558b2922a20db48ff8adb24561d244058b3f2bce216c499914b16a6254cb098a1b057e5294969821325c6308c0be847103ba4beab72cc1b25c55b663418947277d5b4e2928560a75f0fe49d756d1946e5ab29b7c67126dd518e2de860f28c538e63cc84a91c720532b63cc110b2e19cc0b186dca82b) (ReplayFast.packedGroup 6 0x418c4c24dcd801a1cbcaa64d83837e094c1494c29873a05f423f4c018e5e14b455d4be7969227545ae4aadad4e2cfa523c525267528b621583d693830c4ca3f916b0071268646c8525100d2366182949b0051230620382e504aa072c14948b99c862f9c5fa482d8e620c447f24639826a1b722fbc31328fd0d36572914b040710bc9454201888a00e200dc01b1709043e99d9646815b3e0c5f392b8808f53cc986401ba16a080c023810f0b7a006c3448cc710624efc040892f060217d491389470c2e40b41d292f70c9e4774004804f0d863ecca4e807d83fa0d5a00dc203008e043c449879900fa02b44058835116e22e47a994f30402081c54c801b16362ecc5998b4921da0d345ae401b844a081c54c880b0f321c342fb834d003659b46188e388bef2c948ff8b0c869b03cc2018c42840f53cc2de952d01165952100c60f0e1204848e740ad96fe1e6411288930406011c087807d0102080400d80ad16462c5c1038a99161a24d449c885b085617da103c34d15de502c3048acf15aa2b5c67f8ed524522a5c53d93fb1a1e464c133952d005102b63cc82251126080c023810f00fa02041008207015a3ffc47940ad9532224c087801b08922b3c4f989351272216c21580ad0bee581c592960106da2b5454b96ad159e2a244ba8cc124523e0c4168f47014e263431c89889167004c10d45f7821e547cb5f8c4111c60c4c8568800815b2cbc5a281b706da547cb5f80ad05ea30a491342078f32020400d834d040e59fc478420798b21f6c3cc8acf15aa2b5c5448a9714f65ab468789390856081c2fb8ba116a22c247fe830306fa27043048a47253a3f640d581570052316c6898a2c8bef24e421582071a1e2b3c54492291f0617dc416cacf15123e0c9148d0f15ae29ec67f88d915e6182476a91928bef10ac1038b45209204141be89c100522b4c1ddc281038a5bca00dc01b16462c5c58785f715de0d34b368ff7126a2c2c5678cff10ea21dc8a58cc1245210c495c8f471825006e2e483bb153259b47fb8935159e2b5456b8ad910ea21dc5448cc112ea29ec4bc801b16b22c9c5b281b71e8e48ac8319193131a2624304863993d226040099092803724e421589f315121c343ed843117d626444d08a47149218e45d08b51167636948ff902f20ee0c2c2a382fb2d7e20b41ec801b058e4aac55680768c7327cc6608a8924523e0c60896c707ea2cbc48d81b7022a0cba1ddc34d07764f144788b590c122bd21ddcacf151233046878939085654341dd92291f0618e45ac9431167918e67148b4515e617dea058ad10c122b3c56b89350ce619c46608a7b10ea21dc95c919287770c1499b96be84030204a31407d8406011c087807d16fd043e41985250b4e1314343856080fb080c02386ab0b7a1e6403e883529e60bcc5e0810f18422b546e6410f8e1a38e4913407d962602041128203008e1aac03e8799021e4f1447888f306c60db45aa82012cfe521a100d51f0776216c45788b3126e10ac23b410f81021c341128203008e1aac03e88930f3218945678ad51512330454b96ad0402112431c810f12661dc45c38f83245215c409f8031142e10dca188a72821f2b3c5448cc1126e043c54c9601164a2d147c18f470d66427a087c93710b62b5454b96ad159e2b5c53d86ab069a300432b94f304ce2e1c67d8cc12452246c5bd86b317d626446088a492082043c2cb85f715e518e6a8f83bb10b624dc215830b2d7d0eeea8f86ab118202b498682e704aa43ecb2540adaa3e53cc056863905ce0eea100c79915aa2a5cb568acf15122b5c53d8cc10102080c02386ab00fa224c1008b6516b23e0c91486b10d662fac4c88c1114923d1c3398597164e246c1a6810f15ea17de30486e08403020410180470d5601f444987990bee0804655c9332e6d08061b98cff126e4b4c42d8201153258048a58b2484031aac2e487db069a300432b8200980336dc9c4875b244e5bf4b01420186e62b5454b96ad159e30045d08b0904ea0802600ccc1245227542388b448bef0dcc3cc8ad5152e5ab43868acf151233045668203008e1aac03e85c90bee10ac499813f0ee215c44ca8a37091a278417a96bf266e2e1c7c192292bce11c481781b7165d17de10180470d5624dc42d85f70cae53cc12a880311c602b41ec891b170d23063559337060a02b42fbd3b92e024c32056d4f304aa40dc402407d8b7a183c33f8cab26222304b939389116e22bc4a98119028202040bf96fb0bee01a603e800e808f2dfc0238225040602b441880811bc201a449c8d9508563004b6f4069906202046f088930f325b640348b11162e38fc3018acf15ae2a2453d8b170e1a24d468788771b06195c335866f0602464c54c8267161a00a4207892e80d35b6441880810f3201a283bc70d23fe0dcc9e28acf151227cc1939077205e0fbc84b45d98ace1dc2034cde100d2176496350378c860f522ecce29167e24e42158c0080d33784034893510ee5b0471f8acf15ae2a244f98a7b0bb101a69e28935159e2b5456b8877192e25d453d80689bc320c429285a70d1a15822eccd0f0e1a20c444996c10c06360c32b866b0cde0c048c98a83036a09ec81785d91bc22524a454de19fee0cbc5934d838db61b6409a89911492165c25885430e8901a649c842b1a1e1c3441889130fb6224c71484312d36))))) (q (q (q (ReplayFast.packedGroup 6 0x565401c4207840e2e126c9c6170be9081e5bf801b044a1f640a682071d6607fc5958b550f320da4b598b80911307ac11944f3abb62ebc5b08b37176a0da44444207abaa089400d87d909e62ec45dd8b631b263bec4ae820718324472103c861040d44767e991018d1a249a77dc0170c3a3becb478bfc9df71a0c43080812da23f4c1034d93803613cc5b195d51b26257477d8bfd0d1e24aa77dc9292ba9364e00d8bbb17622184aea86831b262ff441f820702f203cc88e812d0d761af403c803904b60f544728311215a194a6c9d5d50d0624ba279c14d2baa1e6431284f31df60f64880943d2d4a202c41e8bfd107e30640938f011b265922780c5bd2821364e112801b0fb2005c0a687991b264a4443080170f322b5455c8a971142348c1c58f00ad4b006ca1e895d09e6249caea55a7851a0a24119543da2023bec1ec814d2baa1e64312861d287a202c5fe8c19273e569cb24543d844a006c30e91011df60f6427987d9002e0534aea87990c4a0204b688fd328c65924a1e841f2d1f05e4093838b01b559265ae8b3316de5ce45a4836905ee23cc1208acf00e627cc5038e09127209f667d827ca87b4a44144828d15aa2a5c69181dd071608ca880cefb09e60534aea801b0f322ebc5b08b370e1a0da44798acf19fe2a245038e39220225744938bfd1832049c9139130a53f14947e951018c3a3d844908bfd183205e45a687030d565d6a7b0cb6107b25b447e98b4d1ec210b417b975b076a238435591349df713ccaea801b220250f26c9c1ab03b200342668e5916ba2e645998b6f1692364c71f4e598e1a396477d513196c22cdc94f83db16994406279814d2baa006c3cc8b83193605e4497880b2202569c5ae8b332e722d241b483db05ee23cc1208acf00c2281c898812cab4f089400d861d0fb2005c0a6918f25214e7e04391cea5232caca758b54a31f21843cc8acf15aa2a2455c8a97113e1634634510180460094079911d0d761af48804c698f321c344308e3918d1440601c830b08865afa77dc70d10c2316c5438a8918be2ad43b88efb113d13ce0a695d5044a006c3ec87990d12306c347868309e64a441ec840d05120e2c00b8233253e44048c78b5d1c122d228c7c1dd1a462a5c56a968ea2034a7c892886110d2219c8a7918f06d22e645b78b490e1623cc17b91011e822b3c8598a29031a48c294fcbaf16c22e7459b8b73169a1c341b48e3f085a0bdc5678ad9216628a44bc81b122724e7c8c9529180365754341895d0d1e3d3a8c7c85b224a21848a794c516920da411f83db05ee44027b0c42d07b60bdc94844f380365754341895d18361a3c1468f4e829b05345c242079c122d3a0a6d5d5044a006c3ec8799029a081c2794e598c0235e2279ceb3082a4a7c279892f1dc25cac40581ab039635e4014855d2cfd081eaea814d082a4a7c112801b0fb20e443cc8e59231e24bc4058bfd107e081c5e295a703560cdc4728f60ab4f23c45678a892837316c5bf4f61882a0cdc19f8307082a24bc41e8bfd107e236403f90ad2dd923660798f6111b1463e1c884150d12306c34781cb2d49396620a84f306065932279c68d18360ace0e595f2829b5754112801b0fb205344ae94b92bb65b1c495840b2e6d0536aea822500361f64159860f09e6473ca31808b029a1314b6c89212d86214a159d5d50d06089400d87d903fe1e6472c966511e22b3c54e82b31d66576cb60918f081624dc943837f1d9a5b6c3559649267d463e759892f101635e40d5972a856708943cc801b0fb2575472c966511e22b3c54486832db20094180880b0566463c0d581c118b65ce494489390d564e2479e864ea31f1074b9542b38d060094180841d00460c140798a5911b244741598e409cb31e6430e80172de25b64759918f235a39648d685a508165bc400b861d0d061404b7d856110162484b7995a71f82170c74a96ed28355bee28e852109b9463e341892f10165cac0e5918f2de706ac0e5874700522a1c2d28c5f0a022e0c8558b7eadb31a0c5fe80812db224bab78c61d072e02140bc8f64adb31a0c98a91ad12425b462d296d2ac9b24bcb26808517f95b1e3468c1b235a5b0e0e5972aad83576c5d78b61160a2ed41ba8889911224d2a5cd4b926295ace4448f06ad4f2e643048b008cf729b433d4ecd8b861714766569b926e28a41518195269d59b600d8b82acbb09740d44e3d9a3a2ef2279c60f0cfe16f471e91cf0bea022c2798fe6acab56045be564b86d22bc2aead5d516fd580e5de8b651cf22d42090c12102460ce2af3caf315ea39e458255d5844a2df400d9580ab4f1a042d286feab032e0c5488b869d5b3ab4493554d808601daa86c5b500e9527630b9356a93742a4ac0895ea91720cc52349a183aa067c0ce89a0a90324ac45b892ea8ff0c441ea5431885624fa879c15321e5503615983d0a7cb0bdc4f053b985c221fca404e178c9a385c328530d849a0f3a969d3e5159d4b1ea8f843b08f542ce54489f3216628a294ec009011d006e3ea801aa5170c846b6527581ba59828c9c3db06d2114a8b5cb4105ee2caa899cb4505ee2cba87dc96f14721232088c111281142d6186940ca13f42945925097aa3e5afa849c3210bbd41de72d94309bdb178c2ed80731bd9230641a88c0a06f16f42fa4fff880e072c18283369fcb245ca0c973c9bc3) (ReplayFast.packedGroup 6 0x21845678ad515122ae454b8c5b29ea227c53881b90a7e28fa33dc6c70e1a244c3cc8625160a0dbc4798acf1512325c71c8c5b29ea518c0dc8b730c0e12c460380210cf64562631c70d0f322cdc8a78af118c62cbc80d88f11af22b3c56a8a8915722a5c45090dd1a4609c4a0181ba98c71e643638c631652183ca3191c309f22c9c8c7837511e5318e386860711e235e45678ad515122ae454b94f51142227c53884b104e228fe2b391b88ad3202c0ff86250cae1a2460d8683107e3acc14e8b3316022dbca6f8acf15ae325c4f989b11df50a76aed81ff0ad230ec14e8b668ad3576c59b8b2f166a406c59488f1159e2b545448a9d1e762ae454b8de7267e228453895ad231633349108ce3147a3b7a279c207029a5754112801b0fb207fc3cc86250102391475995db09e6318c5d78b3316022eb41b7880d11e64c0c64491fd126a2b3c634853f0ad206c454e85af267e28a4910848505f628fa631d5db1b1e3d845c18c63244e40b49408db698c7318c7c090199bf643ec91f8af69f03576c5678ad5153a2ae47c0880d267e227c285858d0ac20b027c0cad5152e348caed8ab9159e27cc64b8b0317362dc41b7829d00e24b0caed91c925de333436586b305465b848a34c6392ba40646314f61966e2cd480d859111e216f46344d8fabb6518c2c8892f07b2318c4a58d8e98c730ec6318c3b159e2b5464b89f3152e29c46918f6106de49ac607941104d612bc8e492c925dd318e47994eb06de2bd261dd5db2d822dcc22493fc8b232cdc59a8b2915e220343038d7911e206ac5678ad518d22a7454b88e111ca170c2e28c4b1a46003c11f8c3a89e7006c72282251d66081c0a695d50fb21e6432b86890d1a306c3418b7f2bb607fc279913118c60a745b58af716e22cfc1b7880d05ee4c0c2a58c8f191216442438ffd0a7e5782631cb2f165238fc5678ad5152e29c47c08d2289e7576c0ff8fd318c613cc2248b6727fa0a7614e94df247f38fc57e429d959e2b545448c9713e62a7454b8a711a464a3c57e8b030c06203460f8c4b1e0e462c8ac9403095e0a7491f53fd960a2ed41b794df15aa24d454b93fc89e713ccaf3943d159d579e6fd94eb21f62bd2a1ec9f315aa2a5c5388f6106de4a3ca08cb532d662dc2947c36f00e238ac9619139239228d424650fb8c12181c5b54f6195ea2c0c1b496b298c72cdc5978b351652406c71f937d12522b3c0d5895d153a0b8c6314e459c8a2dfa77dcb0106de195c3448c1b0d062dbc1338b992d4e01c471592c30bc644e485484b112fe261400a81610165391604095d5044a006c77d8f61004a009c29296d12da61664a6a88db11c2574c7224f618f32006caea814d040e020477d82c11ec13e0687d89349ec33d84b688f809ec33e04a31966511e22b3c67f8a07125e0f647e995e71ec221847608b4105ee50f27b0cf61166d44c659b8b05173a2dcc5a6919906de181c03882f7159e1d048598241192e16cc2da81b103720f944b38c07131219ac2f14f8192ba249a77dc70d040e0534aea822500361f640ff87990cae1a243468c1b0d06099c77188f1159e2b5454b8f8119420b8c77d88611a4629c45b39131126a27cc64b8ee30ae243ec5bd8af916821acc038836f233a43d4896513184aa302c9474f818e1a1a0c77188f115aa2a5c56c8979159e1a244ae8ef92262579c4308d2314e23e04a08543da42e57f2a08d0fb213d3e065bd8b551f022d02948d45b0b5a15f440050fb8ae22cbc59286b3233a43ecb4d528f85c6360c77ecefd001d447646b8e309df723c45678c97166e2dcc8ac8efaa0372cbc3048af09ed32c941b78af29dfb09544f64efb966e2c145ce8b7306de466430480711c562b3c46b8c9713e642cc2f181ab180e0a4c6ed825516993be63468fd31251081e1038b849cb305443614df5a41200e2103c20716fd31a65678a9d267e381c2858df498c73bf41494207844a006c3ec8207073a005c3cc966d1ed2202c634860109ea23c456a8ab9152e318c72c4c69844a006c3ec95d5040e59b477c8f6910161c3477d839d002e31a48c78dfb178a40dc2628e3910a62a1c171828f18be4a3a7b4cef92cda089400d87d9040e0e7400b87990102406c30088f115aa2ae454b8d2303ba3da472c501b803608943ec95d5040e59b477c80811df6005c3cc8c69206e2f14478918f1ed320345c04c699df259b4112801b0fb257541038efb002e1e643448c69178a2e6c478880d231d31a6430844903fe1e6432b86890d1a306c1338b670c0638fc5678ad515ae2a2455c8a9714f6348c634858d0b5a229c36c8563052e3da277cd66d044a006c3ec95d5040e0e7400b814d0f32406c30084fb09ea23c456a8ab9152e348c0ee8e5910163be4650868d2da53be63cc88f115aa2a5c69181dd223a24ba72cc8611df2396288ec39d183620fc1718d8304663c74605800f2c3210ac04f8356a037089400d87d92baa081c77d911d080a328420b841920361a3429280810ac21664a6a88db11c2391288ed66d044a006c3ec95d5040e3bec1ce8017223a202c5fe918f02ee37ec06d80871789447688e892f2ba94476b36822500361f64aea82071df60e7400b814d0f321a243468c1b107e0b8c5e288f1159e2b545448a971a4631a40ee945b0b5a08cc2be8f1d10093bee1ce8683129605f4b1986bb0d7a)) (q (ReplayFast.packedGroup 6 0x163c4759411121d574621184ff093a15fc26e546fae0e46c6110894d28de0884ae8858f2caa5a94067c94d0b56362c37f80cf2362141c24a96d4ad4b163c117c94d0b561c1c37f8125294a05fc01a8033045e234446788351121595630d8220aba308844a6858f246553462168c6ca96b19547cc855129a252d4354541187060e34b5252fbaba22e82110cb7f2caa5bf41104c6d86ce01c4244c489229508865bd822118da163c82c8b670c420adc5a04f018b220ce419d8d652821088663682210b1e23ac487862125420c0c32788e70b2255fc19c976b03963c02950c3030b8a170c97d966d1d8931b61c488eb0b1e31b22bac94f0b1e31bc1ca88dd1222193c3269717254215d2b8bc59113964a8662c85250aa6169c28e88c711a20abc448459180a2046c047457593960324b1a814b08f108867cc9717129e534432b858f0c4a2dfc1108ba116d62d145ac92a10b220f842168e090aea2b9456f887714aa2814b8e913311d60e0c487860118555c761da813914e55c661d1890e98570bd446b8c2b06710886b8b894f0442163c47596fd121d43a62c788eb275908862c789050c422d045b38221056f2cac17b90e884433e64a68830306720cdc094808f0d520024005804f0ab6155c0ea8c6719b6088415b8503088e00d426e4d2b9a564a32874cb8721d22d52b8bc58f1ab7356cb7ec383071a57d2b4dc58f18f959be2af855711a158ce2098129139557e65be8b2b16aa2c4cab98b80a86b2cc44068b34a3ab57e45b95107823a048c75a86510aee1c122c7c0150f96163a3acc7cd0eb223ac1c196fd0b8a170c0078303039250d4a98966f010a335269ece0d0d06441c6508c370ab25c5c70b458f802a1f5c69e80152d3657d44a186830c363834b19858f23aa249ab88ca991691409631090249f03250c3418e0d124e46b42a985592e2e3e0269ec0150fae34f2b7dc28f299e5bec19b4d3dae220054b4d97012bb65cdc18183832656251469e855f26660a3c60d5711802a5a6ca5c890320db40a4a5c970106065a3c47085c50b8641b4007883d17fa248499983390336021497d57019282563c60d8272adfb1f341c1874f1d215bee029808eade71f5ca23569bad362dfab78d4c306ad5a96ba2966b2d4a2a44b9056ed90c22ef2b6cc861174d5b4e01a971894b72d445bb8ba116122d9459d96dd14b51d4e2af88588d831c9c360474f8ea61d3cb3756d18b7a19fc30885f4ad3700543e5969aad8f0c1ca1a47858e461d64475838306063a4484585c50f095b06ab58acaad670a1c144833ca0db0c0c475937318ce41b40a796a7ac2e111a6f5c1ab1bd55a6eb4d9654ad4b5ddc5a6569b8fa20052b47c8eb2c915a3630f9024acdb066c007564987063ec4181976b11ce49f4397956aabfb2e044359736abcf21ac5c055e190d62dc2aeac5bd0d123b72880c84b2201530e32694c30ca955762598593115154b642681c70ecd525e5a98b271c622bd2a48c5830a61523e5cd81651605518e0e795fea87b2e745b98b61166e4a4c58240fd806a002c29380fd0ca95046146811d00513c167829036a2a315148a853fd96621c3459953d385ee375c1ed919303560ecc15f948ea79b306c49196c2a59347443f9868501da1942947c1790e010f269c48f990791302e1408c0a879314b49c483c91b993efe38a8fbea50314ac55d4ee3a3a23b8a91fc145029e03628e4d67b122e246ca30881d07c22d828c7c39103820cfa8a3c3912ab944c61c282a506b141961718474a0331804a4896649f0300942af8e168bef17142fb4f618e46525a653c2f7194d3cee3368b6e9e0304742124efb8aa21952771c7232c2e200c96f87669c8b0db456d4e3996ce2deca648b869b1f205c541463d8c7a4f32634cfbd1771318eb46973d2b8e3ef4409938f16a653245ac4c3b809e0292603c17b0e092b16b4a8918947f008ca9649cb91be0ce24c1c5c3158919ee5c3976716aa27545a0459196b227545a24569810e3c0214bca97157221949e982971141159e40f898525860cac85487430bbd13ce34485bd1256249c20591ad0aba154c112d6ed244d0056112801516f90a7609f82a314e5081e30283671512325c4f98f3b18b6373c8ac8c0702c3235c866401b8e1a006a0a6cbfd0d1e01b660c892a8037316c6038744802b2e145bf8799044a006c3ec95d5029a081c2798569101607fc312867b2bb616444e58b83053a17242de80151bf618042fc8c63206d00565678ad515ae363c2b38c6915122a5c4d8801d160653d4538836f02c201b43048483016612cc00a898314610a7680c95db0e1a07fc56a8d8f0ace2ae444f829d0cde1b2c83249cb8f32006c11295d5029a081c3ec84f30ad219ecaed8591101607fc3638c3b0ace37ec47994eb0c020dbc57a894b1c7259922b3cacf15aa28fc5448ab9152e007462d88a1113e29c469181b1052e159c2ca8a491396079261dc70d2d8230ec4a5860f1c73473ca3194372ee5164638685911ec2183c8e7946318c740b4ac6467b8f32089400d87d92baa053410384f3101607fc5fe810518c619ecb368d8f1dc637ea6c7c861159e2b5451f8a8915722a5c62d88a1113e348c0dc82971fba1acc49a467b803608943ec81ff2baa053410384f310162ff40828c630f321b1c33d8a3f1bf623cca75836f15ea252c8159664947f) (q (ReplayFast.packedGroup 6 0x2a061c786211501429629696b4819f471c06790a516922c94b8686ab2ebd5c3606786bb0fa2253430d85ab12224ca49a956d58c362afa852d0a5019e1aacb6a975aadfb229c40f8594ade75c345ad56d5929a1f44a0850a5819e1aac852563fac7e2e12b56c1cf0f9e1d9479294db097a5a7a247c723091d58feb1f8b7f27da5ab406756738f965042b1fd63f168132b61cc8cac9c3f4164b474c2b992e33045148e1f185558feb3980ceab634e3cad88916950323ac540553daa7a5a3a95ec95305c220bc43f88c8a4730adc5c252378d06250c41b8926856f0adc5a04ff591d6242215bd63f24721aec3558ff5246e5bcc4a882b7288d48de7fa92370fa2186c2d592bd00324d4ab66cb5b0e3e2bfab56c6ab2d9948e65bf963f0d5648e4b5696cd9a3a2e0a9a1c8eb26855ab6b568b40a46f0e843109236ad5b0c54b5253ed929e4fb2b52c94f2d2b4d1454c4f158c42005c3eb8fe90d8605440a38f14a6871f5c9a15239ad2a58fa286c941268908be4a087c50a1a48e4117401ba2b2006ab4dc5590b595a565a096738d563fd2b2ac2e3039a40a27b6c61d0b563db2a36c50728da1422b1fc0cf170934ce2d38d32ac6301cc33785dcac1301cc2ee55fd904206e462d498790e6261a996d01126594bae00b92ea8ea323acbb5410180120402108c94304211d3e3a8874eab171b1c0224925924a315aa65c4132995357e3e78d5ea7ff16c49ff54b9912652e21a5c52d069538464768e10a69710249a5504dab1641326d4c9472b1e3b3c1394a7d929629f46d48ca08acf20842b3513b86ce44ea788c8e31e21236646c8028938303ec4e052eb8c2e4baaa91d68b2e1d54263d590ec8203542408042118c220842782c6891e091d3e390874e852f1e6c14b52e588764b9279cc3051e71547612e951c924b2494a9154e3804e538aa65c023299557463ce93fa9e930c147a44067862a019a0f1c71903c54ee637993b8a5931af49645131888244c25f8d28917e156e63cf96aca0d7009c83555958be65dcaa98c1532c6154b62e19746a74f0c349d3486f8e2a21ba949c6052525324e17b8c92a0c34134830539f8c264e7aa68c68b0ad152e63b595da86971cbc1a554ad91da5c6aa4fc2f72d995126b398c22a8730c1cadc4e118e5a3842a10c721293d4f361c29594a2870db48a1534b86064d2a7e5c7311f954e8e393952ca06f1a2481b42c38a720b0a7aac8e11ea94e1e1be963ea66b23b49c35323860e54c286fc8eb21bd4ba601b94aca44314e491052dd892e4ba2895c291264541b617b866d23be397a814c39d28913d8636984569a7b20dc89541e390ca078c3b94c55905e3d821ddc03f0495033e2c780cf0776250c3418edd11ba47aa1ddcd3d18aa033c2c79029297249dc836839b0c4247544878c1b1246247c46f89cb066e01ec1dd506da052163c0678d3d24ee52e41c18303254241b49e6864f0c9a164429291ad067140a62c79029246a57d2814c0cf1a7a40a462a8b7f1ab644265a088612211356e6ad8b4ca4ef1c8c41b82650ec548d61d194389b2b23ac6ca51d58c42243c46e864d28b6574269ecb4118aa34f406789452bb64422883c9211eb246b27c0c5910c9d371e2a988529b2b0e3c6b04d5b96c210b48ea4d3d819e163c6ad86831f02383449382911a7a3b2c883841e98ab033c4a0970118aa4efc34193452be931560678d952e02250462a86831c1a249c7658d2f0246047438285a31d6914364a091491082249c2868c1a98ab033c4a093452e0257d2286c289051a23442788eb8845f44044208d6a8317275493b850c819f163c117818b072a48d406745758aa61d82067cb870b1e033c117818b072a15d45b39767168223ac48794210c022dfc5c1886116f61cd431292a120b22e0440787151cc62b9c5748aa114f61fa43f59619222231541238ffd2272371a919c1cf2e5541663918e909e4b072499a45758b1e033c117818b072a31bc2ba88db2c66214479247798ab61d820c5cb87045e163c0678c7d11d60e24487860112a227dc5bf976716822e0c5bd8b2b25ba0bdc1f3886115ca2ba452a89f5152a29ecb0c8f41126a46748888ffd132a28dca108b7b16ce2be40388dcf065a234c246913903161de215bc39f246508be15b822f2ec131b630f8c6c856f0adc2c7905911d60e0c9d15059856e163c82c93ad91d6187c9d654b5abce3822117c2b7019e163c117505996ce2d045aa8b2b118a2be2636c3a3122123162168c6c845f253430d85ab1212244438386ff11b608bc0bc94a518a2214414388d0856f2e1c15b8b7e87935bbc96f8806856f163c15b83c90c420e6c82c43c9856e0e0c18192a11e0252d432742b78b1e2d0454c82b712b623ac9a142b7819e163c54c82b70c420e8c00b8d5d121e236c46e95fd105e0f247b0876309ba073428388b5118a200c88b934c856f2d9c57c82b722665a545ac94d1165d51be1cd82a0a26f06ac89b51b18e4a1d820c2c12d028a0612110c3a30541033e110858f019e32564a8861b2361033e64a8bb30442163cb01894d0c362444067822ea3630e244884c95844232544a8969a992b46c464a9608a82323ac874c3831215325664a82210c3643a264ac2210c3651bc8d8858f28222d7458088eb2e723824aed8c6d16660e0c64a92a12d1d31b61f082f718d95046110861b2362) (ReplayFast.packedGroup 6 0x246c48c8c691026571a8abc31122ad34ae6958dc2a8ab141c28285550b59513e68e8b6e812b04a404a4ef5871a3bd294fc65528d6193a946cbb916762d945de95731645475654a8ab928ba2d748ea8baca277181489d449b8a0a126ca2752358616110ca2a51d5975e2c6c880c80d1dc9438649785611fa54166a1a8b369fb70e347c34dc18d1e306c66a8f5e9b330a340ed48c3855e08ea0a6c2910851043e0a68ef8802736640878b7d16fe004c477963f11865602087c0132d3a5d9c477963f13ee043a248c49112350b166e08dce821f2decb4e8b8716fe11241d38b83021e2e0438a880f1cc62b9c5508fdb1c0e586414f86b30d622852087c10f20b21c8c5bf8b8310c223941888313058a003a82cd61b212d3bf64a78c7c9b334fb40094a47aa422492461c945265650dc60d828b2b211d66295963c858b14b416291d101e65c12087c7592512043a1d0c3a105411d6641c8a46858b14b41e68fb51001004e5bd8b7f16ce23bcb1f8013060a1d645c095e70e2a0b145c388c316fa5604a648813126a2b9c3558aa10fd624dc11f842b0bee0f5c07c838311d6336c6b080a49343073cad542c596fe1d645c095e711de58fc0099701058a2e0c5be8d99101a102c38a830507060cdc0d58747150e2a6c9778c4b085608fc9a0475996fe004c477963f13421d645be958111de58fc77e830520b22384880968e93432684870872f23a9268611797010e6226828eac00f0b8a23628d2cba316b62c645d58ba50f460b3442e8ef09dfb0c14398825d1dfa568443e803901f20f54a459336a2031cbc47088db11de58fc0079101088654f2880d1012a0a0e6439783050072512429591a52b5655fc895956b100a0ef466d51a5a20200e407d88e10a5619542bd95050fa60e643978305234a27b419c87f72ad6232c10e8c66a34b440401c80fb0a5619542bd94492a0a1f4c89596cb11960ef410e9502a20311140518cda9dfb21fc12d95a091b3102c77e8c1b282620f446c49a184ba0024182840b268250e41ea80f317fa5d8cb6289a0a1c30c1482cc8eb22ca4e940074faf804a3eba118c7630eca15741188faf804621524e9c723060a0724b2e48c380261d644e988c29caf008c0e88c509acf210c77649d38f8a23bcb1f8305070623ac7928abd11c21c944e98d67039e07443ab801924fa4acca728f392d324cdc7e085a70a05359e99c8843098e3ae24e9c7c507063c9455e872511d60c146b381cf13a649f26b3c7c507063c947b58cdf80f6003a55ec8eb1eee4594b2148c391de58fc00982c512b659ca3acc8ef2c7e004c16283050eb1043e39188390a4a5bbca6a8e572d52222c0878654913b1f341cc94da8f0b0c1499b93390672074404280288eb31c8c1c188eb20b245949d292a10eb21f14792800e8eb323ac4ad87851acd0b16117840b060a0e0c3ac8f25066e230c66a80f31e9108be3918837118606263b380810ec5004e5958b55002606245c38b6716f65d9c6e18ae514aa4a3466f42218c860f4a0c4c013045e23bcb1f8b7f113a2cac5aa8b7b11d643840c482c517022af45b38b551e0e1ac435989951352088452a89af22b2026c9498cde84431acc1178b8316aa287c55b918b0856088458983650f460b3445088a710221b4c7ee83ef2c4d337ea1d8af8858b0c2c3918837274a337c16296c51835062687088eb045e2e0c5bd8b7f16ce23bcb1f86570cd619bc66f8b811f5e3c1c35986b125e606245f58abd885e462a0c4c6570d56308c36686cb14aa1c543128a3d216e099c1f688112cfa22940078ab5157a062454e897922723efc22c89eb05860c6c2ef50e1a87656ea7d7c66f0cd62adc783918b0d661ac4365842f17d64bcc85b88111149337e1858723106e4e9439b9165253e5ae244ec22f2bb620dc39187cb1a7a1d8425e84c719be3f4cb3c422191d608841c68f1503de0c2c475835b216a3b3444e92b31aa65394acb8f61a24e098278ac8eb06160d624e9c09f29c925fe3e2848e913b3ddc1c68ecc816744047e9401396562df45aa970d17062dfc430879b16f62d9cb8f88ef2c7e004c50f8ab7016657e45898365059a26b4453880b11d60c2c9d282c508563d8449e42c59e9a296460d8fae816702cc71195ba81672dec00982c50d621aac0ff8ab714f2287c5c18b7f10c225fc0b1866f07de1b842c689d315f20d9c44e80b293a71f5c00b83a30c4251b48ea497f96f61ac43598b8316fe1e6c43090dd25e6229c45086d310423f74711842f15f20d9c22b42c59706086e68e8b7e80272e0c5bf88610f362a2c4e989f5152a57f41628b1306ca06dc16691a519f240bc10d84af2d2e30444c2897f12be004c17d8e30858b2dfc5c18a951a4607740ff87d7058a005c1d18f15047208ec8ea828718350b165bd8af92b765c82059c3670f36227c45086cb058a02ca711c7d7246926b68708e42840f388c8b240b382ca01c410386db135a4a4c059813d2a855c8652a89af13ea44ea77ccef9124d52165998b31290a2ceab8fd70d2b995c7631097198fae5c62b8dc52d01195c5e7cc8752ae1b23bcb1f970d2e1f250498b868d0d1e3f4c697892880bf0c4c7ab912728a6017aa28c8eb06160d6ca288360ae1b2cac5c38b672ece2dec5aa8dc315ca29549468a8115f15ad649c89350856216c41653a58e5e4e926b0c7d11ac1)))) (q (q (ReplayFast.packedGroup 6 0x47b2734c305188d370620080b3021e24946e097172469370649292351072474484b80f325e223943fc8654924b24944a28cd2880302cc6118dc1080244fc00794a709b23d5252fc5830afe3842200c0b30802170c6118a5f001e23948394bf19b9e2caa52fc401021e260c61180b3214a3c44b214401821e308c059864d0c9e03e452f80390802529cadb800e88035a644c188e92cfa127420091ed23aa0f3c3d98e69109e43c252fc10f18464e2497184011882003a4c1c945286d053618895b6821f02cc08788e30e561cb400780fb0bee308c8938c1a821f260c01b8035021e02cc47487bf09b2361c2be923d029a17dc5f8800d14be3674a634bf1a51251645f8414da47a0534059523d930602cc26c8c23227e529c7aa800ea27f00dc01a85c3227e19327aac8e903f2384453283590b06541a4c1c0b3130617dc7e689830bee043c05988e91eaa5c5c3df923523da135ca53800f11ce4694320923d111948d6852907ba57600e27aac9830bee256c05988e920f61efc48591ed09ae529c00788e7234a22347aa95a92d3203cc1e7833105b547b63c9878d057222328eac8e90f8207c43c9507b8bee02cc8529389001e3c4641688870071260e05989830e561cb43948dc10d1a3c426e0c0b30e5a1cac83d4983816605344c14a5996e6217c5b849839b82043c05988e9184629643df898311ca170c00791a5111a5a647aa83cf081a4d040ed51a58f1e07dc0d09244a0e71efc474916f03f229941ac888d071e49fa788ce03001d37066e080b2986b243c277823a9307239c326864f1306529a52ccc3511ca296441e8525125e4b6c3284c3591ce5b9461a8f0d907e24ba6e0c38d1e41260e24e80f90efb1e4c91d878c821f02cc3d9872111d2043c2fb877d06be07e4b2f477d816623a4087895b20e6260a118c7b30e421df411849838bee1ecc390969722de00cc852888c8ebb135c25e8982821f02cc3d9872111d2043c01a803706be15d426c95110afa1d740a694c71846131cb2f8fd31e311d763908dc103da58ea2bac5830afe1e320a6cc1b0eba5872087c0b30f661c84474814d0aea08bc08745758f661c844748575183656443ae84bd1df3529c47345758a9e03cc66a8221acea1d82087c10f106e34f42ba8923154a0884403414d8e4237042ba854f01f203cc01c8cd5029a1d846ef96628aeb20dc39b96450ec1153e3288eb50a9e15d2636c94d0fa631b215bc38d2469033e013868125c502ce00988ef01660adc06740b38026471c05946f9acf22c22059c0130c361be405946338e2a1faa103c7a31c3502ceb8180b30026186c67088eb07063be455f82070856223c2cf92ef00261aec1c188eb060a5a3c9d2852b0b8a4a8494496b904ba5b2c19b83d50672066c3208c67016a1c02103c8eb0026186c1c1890f157e3384182835906b65b1499b84070d0216949e38d450676027c05a91ed0d7600e49eb928d0972148442796e6829b00cc01b928903863c32059c0b30856004c2228443040e475401c86bb25de1114221803908560532103c0130166110c222842b2d1a250c01c86bb25de053647596270a564a246588c4c816702cc009861b11d65bcc0a680331e2200648ea928d2bb618cc10380a48c674a34ada8033006e004c30d96f3061623aca9683611eee077415884a1079e126c1ec87990c664692946c033006e0c2c475825b274a0f5c07d95a122ae003a8eac61b12861a0c495840f1fa616947f34f11861623acb4693ad071e250c3cc835906b63fc40ee82b1013e003c94483cf274a3ddc1ec95b5234a576c319d28d1e222d745d78b3324f62c6a0a6c61b2de60c2c475814d0c663be401c86bb0b3e17dc052945106c203ccb2881fd1e3210a438081a50eba3dda319ce411c19053630d96f3061623acb4693ad071e250c1ac835b1df207f401c8f19013e4f3c0d286bb0b3e0f647bb80f30c8205343809373010202f4ada91a50a02576c267928d12322b948ea8ae68167004c30d87cb016650ecb8180191fea18cc01b803326a61bbcb4b4633a876004c0598ef90c6651cc2fb463381663be4475861b0c660294a28952d2ca21904323859f0e013be635e8ef8ae07004c30d96f2ae033ebc0a6565facbe2fc2b79c8eb1a7135061898d4081671a0c05956cba66e0efc89585530ca15b161828e25079e03cc07d94152ec55aa6175827f05120f3ab4ec28f03b156a6b4c95a90c9d08de0198037056a48ec1eb83cf046e03cc16d56999846095c126967d001d5a5e47585f70c660294a9642d985b24b1ab45c72304aa474440340b3928602cc4954c15ab2230543b0567996022c145488afeace7529497153cf86160f5c12b81a128a24f3c78a563dade62d72b13c30b274a455c00780fb0bee1954af0c52b111d568647293d72e060e3c95946339bbe18cc7bb5597826a1152ac8c765051e1d82852cf3501f217dc47d800e9e6b00cc01a971a9df303e4019830b088a51441eb91270bee0f4405094a52cfa47e400790a503423cd4a818025085138364a186831c1a3be4a1b840f1fa6156461b87050dfe5a2c30f817ea34b56d48d28ba6ab0301c41965543804a008c42c553dabc22dbaa64c55f10a93bde1cf894f1ded24964a28925286d522e16f946d83de08ea6efc7271bbd5036a0683d4a8d7234446382af05d534ae3368d2aa8bb) (ReplayFast.packedGroup 6 0x364c913532583924c9264fcc9f11e5314e84d8c5324414f5e2a2853f0db14f3e5dc870f17554eb626b84a6a6e72cdc3d38b30a6533b2c497530f8f8608d297bc2a925bd489e2de864f205a489a82bc99120ad4b8e1c0835a9443184c510423d85ca072c11e4e198b1a3862970c727038e1d8a96dccd5005224bc1468762986337ec61894f4a58f0b9411e828f11954a361cb94daa4ff11e4b94847ca3a73b848e951a7a34e24aa922cbab167647fc59140f781ee4a7a60ac7210aea3ac43b08faf182948f6ae58bbca46b5c2c5a251eb8aa624ba747c1711d1d478e5db8ba910262efa8eac4d709fd4696a618531253e0094a2f513f83e21e42887c16308a943261828463080e0a041ea50ad893a3e8a852c72b11cd41ce18695b69a2b0bdc68a4fd1a5660d827bfc36515dd33ce5458cf29ec31c8c7c44f558f5236fa461c0392476230a127c24f05ae0af2788c61519793bf6bb68b489df7432481b44f38b7a1a24279892b21924bdc2fe4e0d8f9631ca701c309188d36b6443930e9a8307cc1c6944b1dcd30d64a189088efb15d424e877c97e754e456546e9910e2022373c39b1d11043e1cc8c34819f155c2d6405f8166033c02f872b0e5a1ca408780f902a60c4a087c0b3021e1ee477e86e7021e5c3c05987b900be1ca4396872b11c6033c3618fb3001e16142bd858901f651243c886ef1f3207cc17583532256232a373c0b30456043e059805f0e521cb439588e3021e10e41c494ad001e03ec377410f81661efc0874401986e4d82087c0cf021e2fcc059805f0e421ca4396872b019e100401b857b0b12003ca248d9d1ea910062008d1b124a1e42200c40100721e4400782b11a8110069fa82b51a82003a087c0b311d2033c02f86e708021aec394872d0e56238c30d8909121e250c007803901f64d84a0690cb0a6214249948f7c80bf033c35580b311d2043c3dc8abd00be054c7bb88e50dd24a22189c033001e0c4c37746f19b5a00e202fc05f0166043c3dc894f11d2033c55e86c3157a4b8444182e11b363cbc37892c69b0b09fc130405f819e1aac05988e9021e1ee455e805f062236b401c81530dd3353c8d2405f816623a4067810f0f722af4b8792891cd2361443d9071046e568c07986e900be443a374cd730dd200e26c2c0b3021e4a24734970f019e380c01986bd01f2017c0078d85093a15947cc8f7f04c247ea6c2c0b3019e043c47487b91b09380e47487b9157a00e436188830556253437388ce957b16142c4878c821f043c06780b311d23ddc4728647157a380c019815307ae23ec0d0888d23c5380e474803904ae0f5c3df8d7280bf05440a9805e93db245c48d881d2c5d1bbe7b083d68dd3221c12d88091a8242b2155c2af05561e3a373c6e90dde24222fbc2b1056a1e3a200c6e30dce2422087c0b311d2033c2c4858527cd033e05980cf0e5223840878e031f99043e0878e0d0166033c396872b11c2003c07d85f7184619542c1857f0f7e23a43c8834312161bdc48740cf81661efc0674331abf22e0a067cabd0166033c47482db83f20d7a067c10f0166033c115c94d0f7208aa11bc255106a200a067c10f0166033c118c951257d08ae47491ea819f02cc3df84010622033c05988e9045608c461c803301f222341ea81a10f1d08c6188819b033a1e3c49283ce845702cc474810f0802033c8f6861b121e0024706823104564cdc204833126521a042d28c392a463ac4284422b801208ac6cc8c39006650fa115c31103da52a444682af1fa2249411582368463043c30d800d0012383405982312e021d8c3b081c705b6137ca5281230e01100605987bf019e02cc474928923da380c88740cf81661efc059810f1c1a033c4f684012752097418888e91c1a27b46b980f907aa0514626878d0f1e547431f819b1b2e186c6dcc4df0e0127b68528f1088033bec067c0b30f7e043c70680b311d24a240679673080235cc2fb9235001e20ec2968039110e3122200c0b311d24a2479a8db8821f02cc200970f021e238439687291f9a03ec6118e030caa3e6401b851d13d9380e07d8e0318453df60128f7c93db1aa4130812b13d91006200810f11c202cc396872b001e03ec32a857f0b06516c3908c231b3a1efc7aac79103e6531a087c401021e10ac05987bf016600dc01a88e91962361a77dc3112b6e02ca75ac25107a9380e77d8e029b831efc0594d738efa346c627878e938350344e0492585762232200c88f021f043cb8785f701661ee44748fcd1ae602cc3dc8efd2e1e02cc3dc88e908020c446d691a5007221ec07c912707a20f5c0d08925004a04ac75a4925aa0610a2200d70f0bee02cc3dc88e9124a003c2e18dc1080212740468655110603cc3c786a90556157c2ab88ca9b83193432780f90efa2fbe24e800e924b17dc91a8f53001e03cc9448cae88035c3c7cc80b30f7223a43c9878d001e220c91d85c304c203e47348f7f07a5043e059810f124a17dc7aa88e9080237048398bef227e1efc1af513f801a367478c81ed2a3e155c878c4d9298d2fbe7aa80b32512003ca2c84db17dd41ce01b8f9911d21ecc1af907329921d8c3b0819b0ab60984aac5073910a20b482884db001d3d567e680b29b8310040598dc11eaa1efc18880b311d2469444682b507ae1904adb4f559b8202cc08789250bee003c3df88e909ae)) (q (ReplayFast.packedGroup 6 0x22403080b51b1a3eec0098015178a51b424d82e30052166428e85090952156c263864d2b5e2f1cb8385af1ad9126e975809d002e36341ce80d70112004c00a807b016a08ec814819b001e073c0e5928909aa126cac38028a5d702d400b87c309b2141c2cc802903960b8c8144fbbade6155404e8017073a035c03d80891b1a4baca368fbb251b5394181928ca8db0e7400b82e90b4208ec8148507033613540074fbb978e3eea975c7990f9e1f547dd5039970a23c45678c971e5e2d9a635c555013a005c1ce80d7011201846c68c6b1fd216142bd87990f9e1f543e187d7002a140425495af2e0e4bec3018d6d0b622e545c68b8b15222e42635c017013a35c40b88d8d0d85155600b839d013a035c03d8089016a1e040078d7102e2155426a8df48aab005c1ce809d01ae01ec04480b50f02003c20a8d8d0aaa0ace15980288aab12e428285010faa1664b4d8557125d02ee2af86a0816b0e74042809f82ee3d9204ec017073a02ec2aa809f060640e49758085016a31ac3ea87cf013a5732635c4150f0256fcab581cb045200a423a84b92ab61354635533189aa1402975c303207202742aa87d7002a1f543e7879901760e747b2938702fa3eea81cc0bb073a0224a7885fb228e156ca4e4fbb978a25c45c288f1159e33045be8b83170e20747dd4f2fab1255f42ee4971973e2e745d08b971d5e4e4a3c0c1c1060e1054ae24555814202ec1ce80170aaa3cbc4b8803909aa027c3c04971873a005c6d9455581760e7400b807b010a02d44b8956b0aaa141426a80391b670b74a364971801a1e022aad56b0972316401482e325d5027605d839d002e1f0ca3e9761013a00e426c8f2f0a0e1414044956b0afa12f424d8d20813b1f0c1ce801728fa02ec04e814f02e2003c7b284d7010a141c282855518b2419401440bb873a005c30086210c3a02ec30b89710f8651f481c8db3006a5d7c1ec841518b25d2c9984db3802e0e744b887c32ec202ec1aa803909b25d8c62c8db3067e08743c988e3228d5d8e4b887c3002e5d2cbab576183e20b7411d5331813a003c7e684d72b0e140c2e185a726615d7e05d89710f860d541ce801728fa02fc19f923d007202740a7800f1f9a11d426b821d0f255d5e26c97558b32140aba5c9710f860e7400b947d09725a1a81cd039098e39ba998d74b2eaa2eac5de9331177d5d567578b7d17064e4c5c2574b959e33045c38eaf123525c61ce80bb28c625c4ba5833f082a5732ba5c0bb12e2073c9c395cc92e302fc05d839d002e0ba43ea934d2052066c0e792eb18b2104c4b885a71c42003c399974b1ea65d4ea8288ca92e307040e780bb013e003cba984b912e25732ba9c0bb270d25c600b87d50b4e25c4281557d9d5e19645ca52eb84760d4423a523d806e00cc16e823b1a3611d2797c39d002e3d94283850502ee15546aecc592afa00a24b8c355073a005c4b8823b06063b0c04f81ef007213543c0497186060ba41ce8d89251a57323c0c00f08df07040f5823886ab0e7400b88db11ba237c4e5833b228e07041aa823b05ba11ac06880a10072027c00784d52b0d0d561ce801708de0d54068446f873a237c19d821d038206ac4e5841308220ffc8a38d8911b6536c00b817d02e211bc6ae835501ae4bac30088ed03de445c46d80390b321e042818587182e3cbcad792fb2e0e48f433689708f0312a4211855d297e23445e38780ae9702740b88f1aa6e30dbc17d806306550c76544937103621e54660870f1d52378c8a8831d07f228a44c490a3232939d63908e74ae8f249c2ac8708ae7715f42c48706a9db1f2c30a94d681b7022c1cd861929da036ab98c415128a24a2b97c9431252249c34b91acae57357c7b04de591d23792a58c30506724ce404594b0ae4736d4455892eae4323a4a10571f91be238c6ea525187e20b3492884528347068c46f88e511c60d7c3c788870fe6159401c571b8e4647443b381d1039252fc2a88028ae1f251c9884dcd8d121a4c5a186ad1689302e6058dccae1b20d47c288c8826307443b141078262041c306570b9032206c4c4570597be2dfab81cb0f06ee2bd2911c82324455c060e48188adcf139c3c856e58f823852b65c2a517f2135ca6356c5acae5d8ab5cc0f9253d5a6642288caa8931c843d8878ca1f743ec57b860315f91d4e7cc87531b99097e29588db11ba4a0440494490012097a996c0e7031a0eda5ead01117aa4cb2b4bc255100925c6ada8bc712e15a3e38787a725d959f607383b6aceb1cb4565567383924a22b31c28104c1597e0e78397066d4b8e18192e2ac7707ccabd52e381424b8a408c81105922282b13c1ab00c2499aa39c72d03da0d7a7d0c15b177651cc5d3415b9f42056c59055cb967e180c5a254a18e425282ad4cb990f422e72abccc51039a00a2a2dd45b2af10f769798c1107ba114aad1c3dd182122ce16688b2ab431ca43e08dacaab311dc23e951f18b20a440918426aa7319b4bae552d87b6424289fc7c3227d474e49591d3124d548e45e82a9100503de00580f6aa3b540447940f781ee00e2913d2270ca9541e26f88caa9c30ac41e754c98716005ca4554c3802e4d4aa39c7ab163d519689594e0a8bf2eac6938bb2a89300d429594649a0f1f3c683543f97662ccc9058b48a7cf1ed43909590a44f15fc24e929e9ae30e746b84d938b7a) (q (ReplayFast.packedGroup 6 0x22ca92d525268150e6182840b073250e4b8983392962020c045883d1e9203fc019814b04c24d02bc0c38329615dfe5059224aefb240c4828508aef729dcbbcca272449595e182840b125224ac63a8cd5109a047cb2b81c91e715dde40e8f12aeeb106c4944f1f9e3e2db2bb9c6752edf206448b576d86560c9c089827b14194f5e9eb85daa597343c43a85710eed422646a82f905f6259c84492cb132945b6307916ca2f320dc3919178aed71edc39087929f773eec67857638c6a14f448b576186d2452abafccb10f215d563e18014ae9716ac3ea8506acdb0ba43ea8ef29f7730647dd424385ee090aae2c6151a113ea62d28fa8ab7f1a4c2fc55af8f6a1e42ad1c60f0d262f22a62c02304aa53127bac9491ee93c7678e890cab130e6433d4f1d921e1f4c4ad4a199e3a28641194f0b8d223c2aac3c30329b555f618183952a0632e40fc8bf2a9cb0064284531391be23740459312a91f156c19e96570be61a8231dc8df0c754ffe4758d42a39f0c0caf551c1818217e27edc8eb1fb521b6289886d0fd1331666288f2989f44ac095872f0ece156c24b80290506201a554c5bf098617f44b8d12b0ecd0c7e6608c970b62499448b85db04f6044c2a3898512da00844d28a311552470403a831f12e2313c51451c18006010439d84b492e3325c2ed854722b225c44af51a5800600fc9ff8da7215f15b428c4f2f8c22473a780c3830cf52fbe01186a48cf708ac33d8bef1fdd39461ef95a29bcb07e43c74bef8dce08ac8aa8de50cf62e1c3dc88e918de3c045f78b7b0d562d545a08af903160dc45898303254235040f994e90e521caca7b91a497df19ec8aa822b00be3fba5cac6ad172919ee8aa8b67215e367c3dc88e918de08ac6f291551ca22954572867b0f7223a463791c104563c048578de522aa2e1c52a8ae512360f64300830517de0ce271cd48f16bd2fbe52a8ae5192e29dc5be8e331c72021403d8b811f9a2fba728c7b911d231bc1158f01215e37948aa8b870c0251b4182805f1e5e018419c86e707b23944719546d96aa514e7148b4097df41c443d8fcb17de3f229e1d4f700713c061c191551e014bae5bd8b870cba2de2780c6e704560e0c6f28df500be0c0c3dc88e90cae47046378f0125424a347d587b90456195c4748383060637946fa805f18de3c04950864e97e72b2c0278bf29f570c0c1c18fb31d92540c66d81f92d82002c7d5528da9d2193c32985811cb147aeac48b66a38347043dc83831e49470639087b923d6002c8b7928d23d622ac8e0528d8f725042719caf916f638cc5aa520996ca198c5a951eb8f7250444a6872111d2003c18488e70b8a3fbc02c8ced19b5470639087b91e05469e893945307a1463e34991a69d6b0c4475a50d3ae2600a281cc81f27853eee495883f1d9d3c6e0e88028916b17ec28488e10b8222d48b791ae9d5f132430a8c990bfe238403087651d1f06ac1974e61836e1ea440e90d29a13253c6844e21818217d26fccb9d1a3a2e626faceaf172a2e8432c8b769bd72cc45c58b970b6219645294d8d928633c64948927081a3b3a64ec9f31452355c19782fb12be0fbc4c24c4fa3ee1c6c41549719aae0be4415871d145112261f884888f0344ac730449ba382022449191ad098a17fa1aac72905bb1f046a0423d9bd6177a10ec5750a6103363908d21266a110462740c989ae12f428140b580523354776409d813a551c6fa80b50c2e027411e8415019a13d427680c92d8600a2064c415073a03246c4918f0612003c16e855123d50326904807b0f02003c0648415073a087216ec8e311ca129a10ed5bf0452088c23a8c9d0882236c46e8cf10071033611e84151bea02d430b809d073a005c1aa82e305ba00a424d807b0f02003c6358303019a08742aac44106ad126e20a809d073a005c6c48f1b231e0c240b88df886ab08f49c38df52052072c014839d002e08ec11e8415016a01ec064966d247a3634635423d816a188430b861d0c0202741ce823d00c2518c78d815706aa0c2424d855506710d5604e839d047a018478d815728c602d430b86210c3a18041aa849b8f321f5400a8971170a23c456b8a7b170e3abc7f786da86ab02741ce823d00c23c6c0b88df51aba005c24d81c106aa08ec16e8df998d6003a645c70d1af131ae25c8c6b00710d5604e839d047a018478d81711bea357400b800f09720d5468d8c6b89aa5d521aac09d047a01841aa8cb88aab08f40308355013a0e7478d845b1971126e04e839d1e360cfc2359028847b02d43108601073a08f4267849b28c65734174934d03ba2e145bf8b7d0f3a37ec6458d24893702d411e84e709c213b430e8621073a005c03d80c90936155463581c1066a003c26a80391b1a08ec1748955088211e26c6c21d1b1931ae63590288aab073c79287651c42003a11ece8f00f608f43e7928c847b02d474780c900f637d430b861d0c4218041ce80170aaa31ac11d902903360cd411e89551bf13a3e05a86170c3a1884300809d073a518c78d855506aa32e4181845b067137d604e839d010a05dc78d4d8d88823a3a635c2e92b9915563ea80150aa9126e04e8017073a034416e923d066a40a211ec39d002e08f424d80288aab25c45e390388937005c2d385030972003a05ac09d1ae202d40b88df4816b4bac6358555002e0e7404e80d700f6) (ReplayFast.packedGroup 6 0x4a0c15d810f0f214d0e19085e08d3f017c34f93431246548403d86571fde47ac71195bb2f4e5e8c5a98b6b16d25dec57b57a39fde2decbd18b54af4f56ec8f58af1165e2cb4593977b82ca1b6c185977aaf4b2cacbd1ca5315f137ae57f8deb16b53bd64758ef480372a2464b801aaf433b84494552180be1a7c2028c57128a157c21c9520948f547c4a28a46af3f1a2c059553b87a254bc08f8028a2f71844a9d85f922f65bdabcec405079d415e35990569c7b38f45d9579b86063dac19c8acb038a10929f4c3831e4a073cbcc88eb06064fa29c8d39126d15e664758303070649f4019814f03fa540aa6cc7211b2e53643b1418182420602657c5c3195d51fe12e947eaf2f21dc2198936980f254c603508d8e2e4232461d53f0066230abcac4c91a0d5e4e26b84bb09fd0af601c81f70206221c15e578f8f6a5e3aa9dd0792a755e460a18700af1f599430085c12ae933763b1876103a23372bc6c08b15db1a542fc45c18b8216fc00781c915d95e2e42f8b02add32c143038b72a1f743ecb745789aaae200495d851f00715e1e14781d4ac9b1edcb2652f591ca4bd2bc2cb970d5a2e2abc1c8df066d5e063318b78845308a423f569f85c630a2b40c78f06be2232b26c72129b553be183969ea28f0e448a394dd0aba154c2af968129de1054b268336ae97251465f54efa28e53742ae855f2d0239bc1c894ef03da070439681a92e26213c3fa974b11ba1f0c3c7574b8bea1f0c11c972989de1e42b89c7bd05d208d2b40c0830b8217f2a77d14729ba15742a994eeaca7556caa5564d838253be007872b0b7e4eb2a6ec3911fb231648695147860e0c2400784bb06120c1c471800f11ca5374b2687c3228e39bc42782e911be0c2418388e3001e23941c88c5909ae4eb43c6877d115653bab26c7c3228e237c184830711c6003c4728391198e12ec737965310a60a3cb26565391ca238ca6e564d90a60b8c11a81f109ae4eb43c68575111953be23f81452ab1451e8a3830711be23940418729001e12ec26b93ad0fe61e32a6ec5532759451ea7794dd228d58462ae85fca9df23942e085bf29de594a8a3c303228d56be0768652a9f720cc2d488c6a9c7547c21e847a9ae305f46b84567822e159a6b8c61d1ae152c647681f30f7a2ac2a4bcb750cc62e4aa34c5ab0e094a064a58ca108f1425e391852b006e00d44428f6f09b24a04404951123a220e4ad788dd11be445c84b80f32d0150e626c8fc2a84b15047534ab18e522ac27a1c47908fa3d0cb9447a9972e1ea458b5301921e476c7f452d784fe0bb28d8c60f179146865ae87a5161d1f765678a270fb9430630e80172e9541ae0458fe6a06716c4a345027a22e20227a4c36315ea561c1b78b26844b53cc1124e49926a0a9c49c4ce9873a33a2678c7cf1a691a666788cd50d32103c4954d63872a25444884cd98e4620dca594c238ab635aa53fc92b0d323d3a47ecb5723422c5246cccd9292d17ae76885eb2701088e2ae85f480f73d244a1875b11fa29fc3b5875b044600247a48943060a102c46c807b281a308c3918f77001226840fe805918cd01ee3ad88d91e92250c03d840b060a268400c822301de014466a83392826240c48286a10aae156c2844c23860a102c1ea8f390046009c14286a1282529fe3ad8f4912862dfc53f88fda04e23f2569cf7b170129fe03d8af91e9225145aa875b16f225045c1894316f63fbc11183050816268446c8721162656ec5b38e030cb201747198e2514fe10acb0848d984463d24182840b0b82020c724833903a2241476885f88eb7088c005800900be16f4a188c2326c21d6c46c90ca91fb088c00483050816339c028906b259d1d561c1833884473d244a0894300f60c1420591b128262b4c02f875507060cdc19c808f0b223b841ea8e250fb61fdc3fa825d282a10ac0078f77093e430411190331fde358c5c147559e920c1420588fd067224143aa48fda362504c426883708162b4c03d85911e720e0cb63475580f6102c18289a1003246c4a098f490672499c48188fd03921d7c3aa800f11ce127c2824ad3a362504c7a4840b15a63354425808b2962499c482875f0bfd2b4e96b91b128263d244a0830508164c0430a8ad30052214c045825d259d2b4e7a4807b0aba156481b943900322b4c4818508a60346c4a09830508164d041ea814b07060ce4a5893010aba4e0e30a9036a64317d42fc855d17814b5e8d894130816009cbc051b19e9201ec182840b123e50c4a7d91b11da20a04a1251b1ad8a0674140800f236204a499083390e4a240c47e93830ec146c6007808f00520ce4967855b120646c27a4c40b12563d2496b94318d12017a7a4c40b125224ac2af9657060a00249908f4f00523d2402894e2a643008c09492cea5af102c494892b0abe595c18294fb050a3b4401496c502520674967407b860a102c1cd9321066e0ce402f808500f65494140802925ae24a42af892aa5af0c14205839b0672021419b932100be01eca928281005223ac0ce800f12863fbcb899415056e09843978bfd2c9a148c400885b25ae50c471252d7a5ae4b8c07f5525860a102ca92571391d60c14205839b067201ec042932100be0cdc3c289a10392074466a800f28261c9426085510ec21ecc93e80a101fe38941a9842b18e22002569c30508160cdc19c8ad3282a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x250c0598fcd09f2583406180b901661f0402f8e9511d2239c3be928928e607b444694a88eb713e406180b9016623a402f8f7f011e3a543ad8bd71b813dfe0128ee106011d6e27c80b9016623a402f8e950eb6370600785c321491d6e27c80b900be3a540478019016656dc9c080290eb624ac49783390aba1564bbe475b817202cc3df875a8efb00cc7d98e168eb71d6c49094108eb702e405997b51f0113e606180b9016623a402f84f9125e4cac3ad841f004a1484765808f001e53bc3be8bd787322f5a3bec0c3017202cc474875b083e13e4bda892f00be4cac7c08eca8eb702e46e044f9818602e405988e90aa6107c3e087b310a63b84148892b1286240cb7d894509e7030c05c805f2c19107e20f90ad1f8a087220fc583111a52440198fcd0ef91006093828d066a107a05cc0b92706565486340b9970202e40618b828173185420089430d12260c3ad85bd0bea226cac680f301f240b40c180b911d60e3c48784f901b102e644d875b0d1216f42fa958d205a02e44c180f309e6217c475890f0fae57e2279c4cb19aa4c7a200d43100be3bec49586191fa610042794ebf8746264a75cc3d5281a0982756cd3f1da2213498c4e4386ca2fdc1f88e6115c938b677b8a989bd72ccca238b489b6b58f45b24d9b943a408216ec8e511c20b726bbc82507e647ca6b5cd6b15ea3dfc5784d6b9ad60dac1b38b0e9ad72c9c1b88b0a9a3307b4a544d0b972e2e6c4068b9c93872ae44e14c7196022e345cc917716652a3e5b28b532a722d62108c61104222432061c7d101852506685847e8f1700e40508441202d1bd65c685b116dd14365c585b116d90d2658a85b116210d066da86931d5a56fa061c94101864c5c139850d11d647bcafa42ab806a00cc4484263961a0bdc58542278e561df207bd5551aee00e2061c941268a0d0411380f7106221246d08c1b1da247ac1318d2f023e195c4a088e920763464780838905d60ab415482ab25e22384471872b1f8a030c8b58b2b16ce2dec57c96c90589098e4a088eb12160e34131834191d603dc418822706822504484860110923b4460d8da12256195c4058c7d203e3fbc1a497a7290d0d261a48b7f16263fbc7218a8f09e329ec719435394a62c021a4d7851bd62db2131c0f7106221248958d2f023e23ac4a0890b06a60d044848129024a3b4460d82271b42211c0ed8fef0d7e13c41a484d709ce13844678d9b2aaa1e1c3c5826302aa5b2c0d480a38146003a1a4d1e506923f0c3c88fa311c258947e24349915a5554a63815526c60d243c944f188560d0c63896e7119d0d4e18583d1088a0f541a983432aaa069c3c74341928243a207bc8eb01ee250449389290256242c48484f100520a2446886f50c2a139c82f80130f260d044738e0f251103de4a08927125204ac46d88e1121213c401491ad051223444648f710dea18549b284e720be004c838955511063f3471680f689e32504485812b004e59bc34b869b0aae1194a35869f1d7e107a113c9410f8a21042788d6b11b6242c493892902560a2423280290ab6155c75c822728d535ae42087c5128252ca611cc23124d13c642087c5128223442788daf1ad513c642087c51282234446d8909124e24a4b37812b005213c41468eb8afbb0c14205926707aa014408d9524afb755cc5954a438ada09244ef8a4300621adc16157d982fa254c23f4d678f8e359a236c8cb08da231abebc4c30ecd54ee2af912b2a755f5654c8b0cafa7187438057d1861611d4be8827f079d5f4618582ed05520f3abe5d44716195236a468eceadeb1874b7a548d882e5232ac9c2e12b255e860be861d0e111dd638c8a29032a1dd26f8c6931be14d663949358abdf0c1caf75731abd253142c192dc817724ac05d8928ac671074bd0501d928a105480e97311e9e20fcb195161810a4582bb5cb591c122d12a8bc7cb28de236c46f97c72d3a1074a8b572f92865cbcbe5841d19a9417e493905f1251087e10f976a9ccb1c9c0e94cfd8e42399247cccfd11f15f3e04297cd87020ce2a47d48f125d5c6eb2b8837262a31d48d5812b2e355f2e494892b109a3b3abe4c07f001d5f1e4268130af8b171c6ef57c38b220ce2be0cf1b066d5efe4a88cbeaf7b032426b85ad0afa4142af7c305061257bca5f55178736545abddc47908fe0ab4176563382520e54b198cad1f3d5a763e580b48b0b16140a88038a61f07cc3de8ee729d2053ca2595550e5a07cc3de879129ee00e416f948b261e13acb4e88caaacf0e2cab357b98c2a3d82bdbd2dd0b06200a97bc8c71192168c96e92f7100922c645888af0e12051c37f568da95615929b8d2ab06564b0c19782fb07de478264ec365036e1e7c3868a8913e6390c3a492ab0656151c25788d7193945be4a1968c9b970024707916f0b0e22322b3c6071b962b3c4f98c9700e20dbc3d3882126e235b413588d70acd4dc6038836f25861d0c9b8832f022e4782bdac943124d5ece0a2814306c147668ec8916af6323a43e1838d1216243cbd7c61b12b517663cd88630bb2227a81dc8e9207512b64b184ad18215eb618283d4af572384bd4c8030b06201a9cdc3f127355e8e470933706665dee2fc855b0bf5495e22192569f030e0c9508e9300f61d447d58f80aa4300d401b8446821f19ec37388e90fae0c0caa3954b03e635140a781cb088e) (ReplayFast.packedGroup 6 0x1bcc33a854116a62ca444f8ab719fe0c0c5e995eb2cc91bce43087a1020a202c5b38b55165630443798bd3239e3f1a379cad51572227c8ce8935190a24da12fcb4f176248e44308b391c122d8c62c89350d564e24181837d044b3c94be4833881230244112852b0fe6097c01c81f711da508212fc2250fe6024441d94a523a21c8c0b786bd29562374a10819b0f6a365c3c6825989be13843804225812220eca5280fb0e46089412c8809222e1bcc01a86bb04be5442379c0392e7e508212cc885259200e2112c2590dd1068e2de852d09860892048c09101e31d7400740918e4623b48b240539076529407d91d1106e1c8c04880090b8a03c4327917b016623a470188e7257e014c4a886f3084204b2048c83b294a1c8c048800f0b864e242968e4122f602cc47487b30bee1ba2048c8390346024418381c907064cca0d1c83b294a03ec8e888390e462f040768f2f016623a43d981a311ce192c619888525620d7a048c83b294a4744391809111ba16f405987b31a6e194429587f31cfe41444e0861b033600e46cb816f1b7134de35e86bb0c8a30ce01c81030dd1024641d94a523a2194cb9394ab0fe600e44e080b3273e024479749c183ee5c82048c83b294a3264048475991d630ca07dc0fb23a220e418586ab01e624e4b5a842b13825afc0958758938303cc185925700723d5c222812b07ae1fe4ad793612c8503ee8e880f301f623eca3f812b2bc2194207dd1d101e632bca53883b106e52f407d800f225604a42e289c081f752f4944852b0caa047c07d80291116003a695c92f0ed20f647474cd3897a475260dc17d2fa52fe601c88851b0d0a0630785f4810704a4768868901060a04a924be591ae180c2ee4bdd88721014a1b8bd71251173646989170b9a1d125ebc55f08f211dc092828b0051296e3d58be49463236c471835d034a49f2446c2ad2a6521e6043868b0bf121360448f6a8f1340746dd477d8b622dca070c0e118251bde84c840d183241d2357d17d12b5197e20e8f9e8aff00ac016887889f323a49d544f39a6e0c9a230c1531ae5107e5158a3113ae26444af802104d21abc2dc865e874716f4a7985f50bf256342628bc0861f02248f343098c2a3a7216dc94d268908ae262933683b3013c30a8d1881fb46243a640b991c63a6c7e6408faaaa1e42027c0b3009e016e1d18e88809f02cc474805b1dee015c027805b0166017c1158a5b15f22d9c5bd8b551a562caa02dc0b300ae5ec4059805b12a2334a02dc08f073e016c2e28009009e02cc3e0805703e60c3cab18235256607647cc928c811f0e7c059808f08c202e44718ee68173016c05987c1061e3502047ccd30165016e02d80b31f9a1f0447484d717b9016e0598fcd0f8223a4007947303da1e3c446892500660294532404f81661f0447495890efa0e640278fcd00b62af48f684ef09ae51f4007405b809e016c05c86512a8203f42e1865480b702ccac487c111d2107c02d8025011e03f205cc04f016656243e088e90b2203f402d80b3009e164407e85c301723f3402b9459275903f6a778bd7001d02e6059861b0ef9016e290841e809f02cc3be861b0166016c004830901724b3c02795468173015c059958911d21f0470a895b08ba552a02dc39901661df447487c11c2a562402f8057004e072c02d83092b563164bd7405b8396008c0138ec5011e107c6ae8e950dee256a02bc0b900ae306c16d805b09e6106c07e81cb073256ac19f83092a8103f605c80b30f7e0b6c00c80b900ae306c02d84f3083613e42bf8683018602cc474805f0606239c7e687511f5653042c8878928b6195202dc0570d1a1a3c60d80c3017202cc474805f0f661c84426876125c24a244738bf92512016c24a80fd23d9016e944821d001e016c32a4bf9957a47b424a82a489e713cc2bf80570d060b6c06180b900be356c0598ad308560e34773875b97f20a92279c57f00ae1a0c279457f85b6015c346868318364cac4a28ca105160e242a7c47f08ee051496c44f991ca170c2e296852d89015e02b82db8172467c05940578172153c27c894301660b6c3ad857f001653bc02b477d91d24cba02bc5c50016002402f83830efa2fcc02b928c8efb336c63395311a7515fe27c89430a9e0b6c2e280b90166017c2bf86530aca193402d805701e21df268cc38d24851df647487bf0efa1b0c76493eb260115fe2a784f9128602e402f875b05b6002c06180b31a325244298857f2c1a1f040f987909a33154c994475b85b602e405988e90eb513e616d80b9016623a427c875b8e42459227cc92712560a4416d85c51dba153c06180b9016623a402f91d31b8e214cb7285650aba156427c454f85b6171405c80b3265625144958edd194230dc2ae85590aca334c27cd0f1257e1b0a16dc0b901661efc16d894518f90b6e05c80b31f9a13e4474805f0eb61ecc16d8cd51d2a4b6c497876311ce59cc76542db817202cc3ad87b31f9a13e44748d1905b602e427c875b016634643d988e91f9a47e47bf854f01da35cc5324f7f89f2030c05c80b31f9a1d6c68c8f7f0f663ecc6e54f7f816637064a192be9a331ecc7e688e92512194c2b2864d023a2af48a489430d851d6e06180b901663f3427c805f0eb6474c4a18dc11dc224bc08e86510ca6170c7d9800f27ea3464b064dc18172017c061875b23a6)) (q (ReplayFast.packedGroup 6 0x2bdc57d92651611270658a8663162123fe9048b568ff7181c3fd488d97be23cc3d28b1e8ebb20bc41b805311191a5604386950c2635ba2b4c01717c101fe0298837105e202c03f80fb0ad24e843ae48c396f22be49c8807116551d763ae895b1de91d761cf88eb0eb922367f78e3c8ebb1d741508af88ebb3fbc6fa91eb1c7a245c6fc875d289e2dca3aecae514aa2fc23accb951c791bcea538d528ad303ec3e68d5f2f7103ee2b480fa8cb724d4bad96708233048c08c947e81f720dc5c3883700a601fc41c882f101603ec59b8b2d1666453c5858b2926d224dc3d18ae708562ae410388a1126a2c9c15f86ad071251e4aac40fb91d601fc0298837105e202c391943b0f96196c3ac80fb288e2c7c5828b910eba01c41b5866326d24e44572860114aa27d455f85e1071212a45b086f30ec91d6637a8b8d163603c4580936900e20dac572939114aa27d430085e118e212a48e5876516ba1bce0d5939a81f71f2ca1d805323a2041441b882f10161c8c43094470eba1bcc1b183890eb21e8c58a80fb15de2c3c3318ae500e20fc452a89f5065e44dc2f0475990c250ec3ac8bf507e249ec5728ef11dde2c545778a550cc601c42f0876f126e14fc21892f28ebb16bc2d88f7716851d6643086f307122d52379c8eb2daa4a8a32dd43b11d601fc41c882f10162dcc5b78fed162221843d1927b16a60e24ab092b319c9181630f91ca8b8b31c45b745c396ae16c45a94569a8761f2c30a84c9003246bcbdc41a3839206a207dcb2316224da458a407f860623ac41b883b23a220e4417838321164ccc07d8c592bd60ce403f93e881f70e0c48596d512b503c6ace8b6e812311fc446847880a720ec8e880fb00a6016c04880f100265e7c2de8a3f0116068c3af85f911be23fc19d40f18122016c39188e90f6639cc2b483951e4a03c22b4c05b01221ecc41b882f00a6256ca08409180b61c8c18180911d2623b42e285c3001e07240fc81a90fea5082048c837170e0054029805b0e4618141818837105e03ec41d91d11072202c2b48091159e330448c891707b2195c32d825f2626068a12fc25f2e79196e41791d101f6014c02d87230ad2202c41b883910760054181860501222b3c660891907b225541be81212c3210ac23c425fa71e56c45a9409191ea23c41b180910f5a536c3d08b1a83471c8c2de81a31f26097a2b4c5692c7d18165e284c92cfd15a62648a3e80b71c8c2b4805b0b7a20ec07d81a309df23b48b2915f001d016e32d8b85106e20bc07d86f32cd61c8c405883701f6014c02d85690f6613bc379875d2e7a2cfc5928af3122e18140388ae514aa373c2f185af0eb11d7602986f315311d6683990828de720bc41b85690e4620ec07d87b311d21bccad080390eba23a40f991312f6113be5a28b2f174244cc57e8b6b28320f9c0388ae5192627d41b1836b2b02505c58b81ab266a13bc63d405b8cb615a441b882f00a603ec02d96150d5f1abc88146f38a562214813835e80b7196c2b48837105e20e441d930b03fe1dac391805b0eba005c476838b288636b45fc91312a7d196e2b48837105e014c07d883b1072202c391865b166e2cec5978b2516522a646f98be926162b9467f919d1e8233344c889fd0de62bc400b836303fe23b40f983791b5a1124a9f46f38eba1c8c7138b27212e23b40f98dad226200e232dc837170e014c41b882f11de25542b480fb23a2202c7f28ae519fe1bccb9e8b3f168a572c6e88be91c7e41bc59e8f690f32196c58646f3901620dc02988ef0ad220ec41c872315324c2c37990fb24160da447681f31e9236b45fc875d22611bce4778053178a15a4477883700a62a6441c883b2616202c417895523a21c8c90583630de6196e0bb865a8de723b469081f3002e0d7c461465b8e4623b406681f3279a559c5fc4569906e20bc02980fb1076474441c880b0cb615a45c188ef020a202c37990fb0eb2270459d8b2f169e2c924e0c8ef21f62f4c56a8ab9159e33043d08fe517422d445bb96ed233a3d0444f8b0905ee44a490b475996022ccc1b7943e8de72dfc37987a111de255440589c1191e10ac3ac8363073a2a64b1c8fec938321843d0927312323bbc5728cff17a624d4367976a8eb3202c0bb955908f20afc1ec91f28de71e84477895510165bb4b35962b15aa2ae44509603126e0afc1ce842b2ab115a6477895529e61bcc2b4966b1766347489086ab08562704b6e45698eb22d245928b4510c21e842b48af31ed246646448935159e1b2c73e47598b7a1d645978b33169e180443c901a969f2f4c68e8acf0d6233048ce90568eb316f4a0c8ae519fe15a43ac918117a51d665cc919916011bce5de8b9d169a2cdca0c8ae519fe46642b48b048cb720bc02980fb10761c8c3798bbb002616f40d188eb0eb2196a379c6f301f658fa379c837105e014c07d883b23a253cc3798955169e2ec4b0a88611c122d8c49a89370d5610ac4e0cdb7070a04647a146f38b7a3262029d19100a51b06a52968c84bf1b040074053905e014c5c1409186c60244ac38b1e81230dcc1bb8b61239e2c12029c0530122005441d94a501f6474441c825f00a6024441b80fb23a220ec41c8b7f294a202c4e086f3170d270643087a115ca2b9c67f8ab917a6227c49a86012cca1634355928e8de72d04405891710c21e8470490112832) (ReplayFast.packedGroup 6 0x5dda115c089237e08ac2fd4cf399e62b92994d40517e534361ca84411a1a528c9944d0d860623ac1ca835d24fa50140cd86151bd211746865329814a34da19dc08906754c66be49422a4a3202c48e45c391d63ddc1858fad01de09743be97ab0b853fd61c18303212e494268ac3050e625e8cb71833c91b3254454c477d9006201c2c1852e8b873df498b424392ca3fd43e587bf1682090c1b190250c36170c68a424397222e9c59b877d0485170e73c85c316b62c3c593870d036e0bdc46c4efb9df602ca98bc88f079d43c6a238b408b5b53b470685ad0742256a2d6ce0d0f5e256c1ca839f003216b2777c38911d2531c87884d72ab60a94a56835906b63bbc01c51198e424462989d6e30671494e471872d0e565b8cb3a518fa7fe5ebca085073872a45527e6c72b0e5a5b8a0acc43102b255927ddcce52566310a187c38f1f9908463088943121a1a4c8c791bb042217fc9298fd2847b2a2464b823d0e91036e1cd861901b60c3a3a8d0730ea13a5e475830b274a16f44758f7722be52f4b238abf0ca6477401c95311d2d34e64a18fba9a2b2d745d788eb1a722c6c166916f186a250c67087cb166635ac5d181b7262629fc7dd83d916825ce468a5313975e576cab98baca09f1ecc827530b90f6200a980c4af0e914b86be49692984b3094a06864f0ca6160401c4c2581f2309296cc85f267d42fe47285f49b631f0c6d84aa9885e42fa4ced0c7132248b44ce49e5a05a469a19dc33b03a227942fd8339098653ba19dc33b15520cfa1ddc07700020eea2d6c4c90f96185428485050af216b2967c5f72906232a3aac3030ea92aa64718aa929dd4b26768841b2591405e3939016a5931a747688cd503a24b2419e88e32fae53ba964ced103a21a7466a85f325914ac6756830525623b44344891f03a2523c19e92c98ece4e8c80b52b19d5a504c420895ca543208460252958e5a239a75cca9900be2d025c7c7650ed21c9c3928851108a100c0078eb893830fc44e092951e65270644983f108922dc45c78b1d138249941b28d5b059a1e8c5738aeb157225e49c281332972081c4538e89126a1dbc41186ad18054a565738aa115be203c38a83c71f7e2c541a485130a2a3a244f090c705f60be45f649c19382198c5c883c7171d4a3e5488e4316354a363348988878f203c1e3526185765ada92bc81d271d090e5b08b1f04862eba929c0c72e8d49466238acb25ea0154a9b933ca487198c4ea5239a88e2c9a6dccdb91cbd48de394830b1eee4aec077933b04ba297c44780392b3e2992905c8eb2b89480e515909a863f198c18f51f9872e0c3a7b6c01708de16ac30e8f6d0a12125466f968701ad22462c38890a3e710c4acb51ef870246fa8f6c0812da1479603480d6a3a7254c17491d2a3ab206c783918b20aa32428e9c5ab29253d163348f44a39f254c0be86ab19da33a2848d0911695472e02f85bd253d13ae0f994f70eb61eec77394e9029e00e4aaa82ad291644fc27588caa34b23247b88890a32302cc780805f009e57d28c4c9532aaa4a54aaa803905c223228c0c1c12e2545ee5c391779702204c5be516586065a228a4c95318b211e423b817b22630b9c01451298f7616844634149a25205240045129ae820524005504591b64112687cd0f10ea494a890d44b06b105ae09a816aa20733049d750fb91e2330c9d750e995625c3488b50c78d6e4f6285ec17d12a633a2859c3f124c9393e39f920292f71efc4748e4f12f542b602984ef18161d8a852c61124c113be39484eea133250c108509787060c0c47481f9212d41ce18188e920e6239c39596e2a12f0d64633908b829e0292757c9f51d5d420e7d896e2a0eb18544bd505f873e455282bc19b03a540ee3ad8354a063250c7fac61b1fe9409e39187cb1a6931963e28c648b5b1324b4d85ad1a6a1da40138e649c1b53b4706501bab0e518c79290178e4a5b8a3c0d0990f024c5278ec38d1e393f961c183089f9b18644874fc581863eae356865a9f3f06c47018d569f3705f41c3847c9f2745449f14f8183e623b43ad83609eff53bc19e402d8b6218c431791a501ca00b428c4c3f85d216ac3ea966d11a220c442088491a5e3684603817b0b1243cc61f847a9ed307347674295852a07240774f49901a1c3c8fe4f438cee3bc60378ca49ddf07e40514edda7625dcc4c282031d8b48b449b4e9ba45257446094e8f90420fb40dc846718093a264348e7f885e24da73ec36917b6330c5fb4e73aeee2d32720c6b31c7b04d436d4e278f6e03349cb431f992e0c7c9314e1585f601ac1954e0391a6235c8594df9897617d26ddc72b0e5a55aa6dccf9b24dd36b60e884c72bd5361e1bf96ac9ae7028c07496929adf03bc473427da1ea09f212fc91304bd1e260618788821f437c0874c639226318a6aec2a52aed176638685d89ab70d949284d3b91de06621e3c7a3078d34dea7796c098f70d9c9cd486d8e2a21b2157c2af2a4530ce85e8bc4862703d41894bf18f3657f20d1c307034521e62de887897c30c0cbe74a47948e260a5a1c6932e1d2cb62de92a0879b0f34a534abf8616495a07fd23700ad03be2df9030801f03bc00740e981d2003a07ac0f5001d01e603c800e80bb0174007405580aa003a028c051001d016602c800e807700ec007400b801603fa004c00901fd029600480a4947f))) (q (q (ReplayFast.packedGroup 6 0x181605988e90ed627cc66083e716b6429c390941910161d8c0d58eab06c65b52078c61f1982244c07888ff1cbd03c666086f50462187c4f98cc107ce0bdc078862916d22e2c5ab86f512a2181457d820b1dea2c5237ac9131bea397a314c0f10c3e33041f38315074e18a45a98b6d13ee244c48d8fed23d237d2314ccc107ce4992078ccc107ce244c3148b6f171a03c437a891d1026209c4148a0713e60f9c17b90231aae1c4439e90350496459ca4a462985ee1c348f58a288c3f281c66082f717ea10b46e1880b24de352411f86290c3e1cd48bb871f14da23f45b780b30e1a41745b448fd85ee33046e18bf51016281c216926f047e18a430f873522ee1c7c4f98ac71a92042c2a49007062a0e9c47e8625128a465436397d4928b330447e82f70b7a370c32b862913e60f9c3e988eb0c2a243c2fc83631e4523f66608dc317ea202c503842d24de08fc314861f0e6a45dc5368d49089223f4475894491fb1cd44f982f7062a0e9c47e907d1df9251631487d31fc62534640471f889227cc66083e705ee172492d871f24ca25140598a6d8e524c2a4a2c9f319820f9c48988fd171231b451f461f8c52224c6608dc3140e10b46a4810b17ea152440582f7200e27cc489861f18c226340d58aa710561f6c8bb90e5128a1724059918b01e125166608bf50c52224c17b8a07085a401c6e185491a92042c4f9861f131a2a9c4158c6124de1f844e4818d037a07fc0108a6d0cf333046e18a07085a35240858bf50a920bdc0228a290d8e18ac33c461f8c52112418a836306ca187c4a28b111ad62c6430c88eb1d3d2516314861f06ce388c57b8aff1ff23f6a30fc367089227cc66083e705ee496c30f89452d9a2bf44a68ef4928b31b4a1d8b968c3f0d9422483151ad62c6458b88eb0c3e3192314ccc11b86281c2168d4902162fd42a4926f05ee401c4f983e7128a00fc4c68989130a27244ef89a313662e0c5fb86291d560d9c03b92430b9e039c0158197145118a60c681bd1b86042c18a83a703fe5d14a958167005621a4073862912752516194832d06ca06345c1898d17ee251278ec8eb0c323c7283ec70d20bb18ac51440a98e7a02a2828c4c90c1e17ec2ff88e10cae49443b34c6798ce370a818c48721ed40763348cc49eab252c8154f2589764fc42fd4eef87164aca6b1c3e1198934363d88014997f1ef400a4c7d860657c2633c6570bfd2e563da801497230a54964940e941f022c66a49c18e2625ee17e89e0928b27240de48d98f9e3362036c06d124d22ce40e950890ab25b44c489b912ce121480243fd931a2624507898111660ff23c4d2890256049cad7852d2d251db647694ad0eda0d6a3bec0690bf51d6600687310ef91b9640c91d48c430a3483e4421838607340148f3d05e5071e05d81c70f7e463a0e3c16f2b9902ee8e3816f038e1efc05980bb2e0e4bec6fa84210c421f6c3ac8b830dca34745d146e581662a4440e86f516362e3448b91d915be282c325c631103a245c5728a55126a24e47248867026e2fac51e864b0a7212bc28c464b9eaa178401f91448c4305bc0e387bf016602ecad68421a5f65e144bd86ad172a2a445c640bb882a251480e96330175071e475816f072a243c31081c706063434a81932919b5071e0e3816f072a243c31087291fe9071e0b781c7072a1084474917d060632fc00c90310dca1aac84b957d1d462fccaad845d0b22319c26c8337278e516c7cc8650884302cc46c41c7872a5d2c4a2878882df1f2c02d816f038e108432588d90c36358a325c05b084205bc4e04421838e016c07f816f01661f2c181839529b207442108e751dde156442a41c780b6071c0b7805b0c96270611890308c97016c325895102de23624bdcb910d5a2e7246ccfef2b59192e82e805a82df016c325816f038f02cc02f81c7168105be02d816f0c971c8c3e583951e4a192c07d87630ec2074426384bd2bde316498c80288c971f2c181839529b2074447497bf282e108473a8eef09ce5a6c442905088431f2c1ca8f25098e12f462c91a7005105be02d87cb02de23a48be8c7d07122544afa8ce525ba4acc41c9560838f2a6446c92be82df1f2c07d92dc80b750ec99f80ff0f96016c0b7805f170e2cac8f58b8316ce2d545bc8af907e227049328b7f15ca1c844fa9345226e31ea0b7d1232eb1016e475933f287603fc3e5872326c202cc02f805b215a10840c48e7525f24a2455281c70792131c70788030052192c31f84e1110e04b44bd816f17f14d8699f966901fe1c8c475943b267e1f2c7bb830b0b8e4b74840880b00fe474425484bd001e2afc5fc844507a20f645b38b2b23d62e1c48c8ae515f24d1652a80712f02178296ec72325ba1d8a99fc0ff0f96463a999c72300a65c0445a52778b4a3ae626385089d433a8458940ff8f9649dc07f932f22463ae4951532f8e4634f441b92dd954a1d84bdb8806a063448c9514eb98f9640c207fd27701fe3ae293bc7cb00f64b7493b8056a5bb01ec3e592dd11b61c84ba5972f26573fbc32d52dd8f965f1cb4e841d1bd21f2cbe3969d004a545c00c81c925ba5cbcbde88eb06060e0cbcc94a324f94b763e597c703925a7420e91a7af921d52623c7231a7a20dc1e4876125ba131c25e803725be1df245ac0b32512311a100c30b116a142481685a1234e2afc1004cf399e6) (ReplayFast.packedGroup 6 0x9be30e80d481c318ac8ca407785d2556c47e91d280c7168c7b888cf1ee644ac957404393e60bdc1f3832d1d5602a45038cc12832246c2a4811500c61cd4021807712da4c1c4dc89a501c20dbc51487e107660edc09b803f0c0a039a070c2f701e2010c0548cc107ce246ca0c854913e60cb40318735022a01dc98380e110160e841378b0700e22a145ba43a181e202a466083e7123650642a489f305ee0cb40318735022a01dc983880b0e3a3aac1b1842d06ca462c59084eb176109be0538cc107ce246ca0c854913e60bdc196811500ee30444ff80a900c61cd498380431d560dec0cbccc1283203c450382f7145206643f0926e80ef27cc17b83e7065a330448d811528323aac0788a0704de401c1db8137007e01dc331958101ce26dc5008197085a23fa0cbc9f305ee0f9c660891b140e506480380772b0219b42e4881b04ce018c38e8eab06c6244c1b68dd716261f240cb8afd160628fc57a8c551d9a4af43608038832f10ac0cb90bd16a9065e2e4877a80ef27cc17b83e7065a281c660941904de0edc01f80dd200e04dc215881b0086018c48d811510161c740308eab06c6244c0cb836d1bae0dbc5148b1300ee1c2c4cf89b301ce189464383a115ee2d4c85e8df49223254c7cd43a18f920e9c1d087630ec2070c26182a52d265a1c0518afd16062bd4a82895325ed065e078819716e923fe0cc837a832f1c7466094191016018c078881b1ff62eda021c06313e60bdc1f3832d1982246c08a941910161c7475580f1140e173c0218197103609bc80383b7026e18ac07389b7134601dc1b7836b176e2dd45c98b210e4632fc69a41978086173c2d781150cae1524030896d134a01dc1b790e716e9018e4f982f707ce0cb4660891b022a3aac07880630b9e010c0cb807706de2e121ddc96d13722dd42d7865701ba18ac8ca80e717261b1c097864f23ba1b0a0cbccc107ce246ca0c8549140e0bdc4cf89a5136625b41379007076e10d431580e680c727cc17b83e7065a330448d81152832152475580f11452065c1b78063175247dc6f0419785ee28a4660941922ee1f6c4f983e7065a246c08a85490e3a3aac05480f1140e0eec5d4930706da09bc8038b1329620edc5d1803f0e321c5c4b4896b137226944ef81970c0b499403b43bb99820f9c48d81152832152450382f720c6355c4b6898d137226944ef83bb0496198c302471d81522e0a1d0c8e111ba239407781c30742573a054c0f1140e27cc66083e712260bdc18a83a71126506448d8f33151a202c2a4881d0e3a172448e866901523aac196896d131a26944ef83bb06de0dacab68ba912222c82054c91d140e33041f388931e662a3448d94190a9219a44c689df11fe18ac4e482f71452019c054491d8e3a172466083e7123650642a48a8d13e60c544a2891d03fe0db454c89f913ef1b1c8ca491d928a24746609419103a0f9c48d8a8d1e66281c4fb4a8f8e4606224a2c3a7062a244c66080f111265064405881d0e3a55b45d4961512231c8c678471d998203c4547889316ea2f544eb89b3275e1c741f3891b2832281c4f982f700ce2514488832c951f1c7466088932832207454683e71e66246c503891d00ce27de4a2810b293e23fc0c6925513b525166609419103a0f9c48d8549151a3ccc50382f712da263430f89b91392277c51481bd11fe012c0c697088c0b33049d783e71236506450382f70b9e01ac51480e7026e181248eccc107ce246ca0c8549151a3ccc50389f305ee3aac196836f022a25b44c689b9134a277c1dd89118b9e01ac5148605032f10cc21a81972cf918169378d490c0a065a38eccc107ce03c4449891b283215245468f33140e27cc17b862524ca19a4a4b896d131a26244d289df00ce1bd4755832d06de0eea37accc107ce246c33494190a92281c17b86f50e39059e0b3926e91ff0f9c17b83b5293e0a7c0b3471d8c3e28a2314ccc107ce506448d86692e16152450383e705ee18a437a8a288c531c7440d862891fb11dcacd9558848b1c345be40e195822ec206fca0724de352412280df01c11c7e3e490088c53281c84787e10c511bd631590a3031a527a314d035076d187e13c95510151118655e8460874308fc0d08e8307650b6e1cf8f8681e30e8437a82db01e20e84308861f19822d84a0c881d16b63f6ca2342db81e20e84308861f13e60f9c17b894d0e3e0b6c5ad87c512220d8c63083290356018431442db874203c430f871f129a18444f982db161e468c56d471f87421bd66d180f08c5318443e28c6511b623745768c508c0b00ac07343a181e2437c02240f193e633041f382f7062a03c405988e90c0a18a438f86f524b62e5c3909419101606240d5832d074230b237ac6290c0a3304ae088fd129e330431495c111fa1cd407880b307ce244c37a872928b923f648997651cbd1bd607880b31982570437a87350c5223a41f38913074e5064a2e880b10f623f238fc6290c0a03c405988e919820f9c48983a716d65064405871f0e6a5704a2e8b730e5221ec4a787b911fb43a4401471f99820f9ca0c880b016627cc18a83a716da1ecc390876303563aac1b184f9129e572481d8fec8deb1ee45c146298c0a03c411880b28c0b03c4059861f13e633041f3891305ee0c541d38a8f16a61814ae08b610f72253430d891106c60ca4038919f15e9)) (q (ReplayFast.packedGroup 6 0x1da25b4d009039a3b425abc0b30c22250c77d4b1591c21c9c392877c95f72d9c32c8b7a95db0c0c0f9954b06fe551ca258dbb06712b6e5138da6957b097412a80f501d6148c0144aa7806a4c5a542c41512510d56185835494db20745cb4a6b8cea403251fc42b2a95280e2028f7494032b3c6608dc9123127fe3488c7893f34b242fe84cb098646b47bf49f78f4e203464449df9abe2f224b5c2e912d527263e781cf066e238c6bd94ee938f474c61f8847194126963e184d92ebd25ae1ce934c928b101446f94372a7624a2496c00f005124761ac8eef06c12446142932091ff05f41c2861d0f9e35c400b8f652caa028493b8029024e04a491e80390b3e3fa460d48fd86fe1f3c80d48e9839e1bd23ffc1f329ee594a3f0c7c91a61172e2e582a48f2f1d6c713477fa83a0704077474385c65c9239ec2e303d65c9238fc2a5097642fa38ec30b2a291bd618184152be11b0635695ac85630c146f49503033607f401b82b1262d19e61b683b884cb20bc536422f9a7a311c11782648c571544403462991da1e3a302c2831d9d17b625d85fa8b9f1ca4aab87968ae7338c16743bbad0e5a4a098c72302610ede00a836d12590ece1819348874353bca6e437b99f2077c692857309a10d2e93486da84d705d437e95052c25082e1c997d8832f09541ea41678722266a085c72300a62e5469a40e785c600a2070c60f11ba340a06fc02920f23402054c8e91e02256cb7240778a5a529a022c5ed093a22ac24a877e808712a42ff402b8c1e4c2200ac043005633041f38015123627cc18a958b1fee01140708196808700ac66083e7002a246c4f981ff008627e4025c36916a9010e660941907ce246c2a4804304f2281c17b896d0c3e26e4025402b998203c400a941907ce246c2a4804304f202a450382f716c610b49378d49031a042c4c6896d130a2a9c5358077145218ac854802b03fe19e203bc2790e7a1f844154015815201dc00a8043140e33041f39419123609e42a480df01ce49bc0c6816703fe06dc98387e100863304a0c83e71236152413c898505ee0c543148a29153242a44fb4167998250641f3891b0a92010c13c898905ee187c37a802b1451039e0218cc128320f9c48d854904f2005403b80df12da280c4d280f1014e11244f982f70332187c1bd83291452173caa640df81e202a45dd8a0713e60f9c48982f7062a0e9c0828673021627e45cf83b506c6254c0be842b24fd01de00a8043035603c45038cc107ce0bdc48d871d00ee19cc334810b01c20ed4589842b05d224445c48cbf205101de660941907ce246c2a4804304f2281c17b896d137201dc02281ff0c3e012e51483a1005600040c683b3076e10d4073402b80863304a0c827907ce246c2a4898d13be26244e3896d1372281c17b81bd1bc6092c02580e7005604dc0b3407780863304a0c83e71236152413c89850e3a005450382f70d8e254c0be80e10c3e28a45898ce9085649bc6a4818d0c5642a48ca4015808602a40788a0713e633041f382f7002a2eec58280672832246c1d0836f242e3cfc60782790a9225b44c480df2329005600a8077008a07fc10583a119820f9c489891b1bea172402281ff283215240218279140e27cc17b8afb17120dbc79f8c0f12da262406fc0df1372271c6f183ba841700540788077008a33041f3891b2832202c02181ab192e189465f820b0e6a1da4254826b0e3e01140ff8cc128320f9c48d8549008609e450389f305ee2dac57b834b1e8e0dbc607970b12da271c4dc83bb837a3d04996420b8c4a01dc66083e7002a246ca0c8043192e45dc3ed820b2b8e1d0c1a5826b8cda09ac57e434b93e60f9c57b836f181e037a105c5c9198203c400a941910160f9c48d865722ee0d2c3ed8077008a32fc31282e9008606ac1c2823503d600ec57c80df998250641f3891b0a92010c13c80a9140e27cc17b836f1e7e25b44c69195260e26e44ef81b104963d040734077998203c4489801528320f9c48d85490cae010c13c880b0356281c17b8feb173e037c92d8f4716ea26344ef80771642187c1748a29070a08d40f590091752478c0d88de30696092c01d83ba80ef0c540ff8a98802b03c43028b07002a03c41f38cc1008606ac0db8ba913e60bdc1058b7506d60ca40309050802b03c4302801512260c541d38b2112a60e1403b4605802a1b1c4f98cc107ce244c1d3891b01c218140cbc9f9032d18164a9831506c601dc589419785ee010c66083e7123650642a4861f145209e436389f30652173c1d0919481c3010c660941904f20f9c48d85490152281c4f982f71c8a34ec1b68d49065227e498381970b9e03821d0c0431982506413c83e71236152437a928c81bf343465f87ff175100564a985a307421b1c30280f10ac600d402180a919820f9ca0c891b1016152413c8015172619a482480df176e4c1ca8281b7119a0ba459046058f32158c02180a901e233041f394191236152413c80150d8217243028afb0c5219a49838989036e1bd2302c0431982506413c83e7123615243cc89f305ee0dbc79f88f30c0a4652360c0431982506413c83e7123615244f9891305ee28fc1b792171e7e23cc5b48605a0922f2a00ac80b1a1a00547b791768743168c4a98043035633041f394191236202c32b8f71118e0b9c43e858922ee301c196d4990ed1) (q (ReplayFast.packedGroup 6 0x2e0c5bf8b7d012604bc91f80a12ace036406b81dd03d605c4044806916aa2cac24083692b323b1c4318865200e1342049c27f11de2f1406086010bf609fc15687cf16fa2dec3ea8b830f8609145bf87991136051c5bc81ff11de2f140608fa5178618040448b2b030611240498b8725d62074bbb8cf31cba36fc5728ae7037206c418c89eb15720a5c85185b70b72279c4af82cf14565572049c017071617d434d8ed101261cf43be409397062de4240800b0466298c8b58093170206fc5448a9d15823a9462d8fbf0b7206c471141bf90ba2a4c55a8e4d113e133c2c68fa6830702240308b7d16f62e0c5bc801701822d540c1836929d615a45678ad515b205245448cc113e6281c5138a9d15722a5c4bc8bf12eee4b0c5c385f50d363b440df9687090208cc75282970bb2107c5c08093907e024a20fc85d1f7e18cc86e88a1083e426a119cb83101620345c080938e5e4a4428084d5295e024a0dfcb5507160c340f581bf0466569c50c828b0352236c75a9751168210ac9e9427f855a1f545c187cf16fa226c0a388ef1f4a005c1c58bc50c0212a426284bb005235c40448069165607ac0df82330e8609fc1458b550eb20da46d9d303170135c61c580d723ce1cf4b4342ad913623bc5e280c11f4a18041568878913723bc7d28bc50c02021c8d38125238121e600b838b047600e40f782390052131428485570be90ab64778fa5002e0e2c5e28601247e02847c0956701b2035c5bf84a103ba07ac0b8808916fa01a45aa8b2b09760da494b8504828f23bc7d2801707162f1430088792eaa0ab411d814700720b5e05085688477005c1c582d70052511425d823903d65a1c8f2423984720a1c11d42d7898a166428442ad83de08ec16b82ad005253cc6b8871f06b1051e47797550c022f147d28879002e0e2c0a380391b66060a0a3c60111de3e941c580172eaa051c5e2887902a602840b88b4101ae2d548fc889b085a0184595916b170e0da424441479fd23964361814701b1226e00b838b0d12575444d903729a2257426284bb1a5e00a40348f87125d469e1c58f64a3470fcc9f08f669edb1f547b6518f903a0b3493c516791d63f9289bc95b20e944be4338beaa21f0c2c03d88eb0e5248dc6b7883f03f209749e850f7a3b61282879c7270e4242b24a6c94d00b6315e3e586150941291e552947481f71c8c07d85c29307260c62b855f0872291a874c30524353ec62e38fb0a17f04a420e833881a705cca4480d2a133328439b5007946e265268bc611129a345a692c30d1a4915e6b7197992945128626485050a1215e425091af1f113fae80385189ad323ac84c45edada6111a24dc8eb0c2a35a42f6849a993313243d78c990f9646bc2ff8d5f1fd52da63e7869d19aa2da22f5c5eb01dd42b6392968714612fbe0138bee951f014c54750a7860e4a52845c30323dd41f6b7185f8a0c31ca482e433b81120cec99180ee8ea31d4484b80eea0bb22144045051923e5ccc5fe5035882a48321e5c3cb2619406e044839729e25272806c72b27591dfe472877e8a9f34bc4988ed105ce153a803ca3d17d53bd62658ef49ff7216c77e4ff991d618446324feb819600627f1c0232d320a1c6284f9b8f923e2a78dcf1b2be53e1e0f595a69eff16a42b0422d91c208b40774f738f8e40227acc6170bfd23e64778b1902b623e279fc731100d3a0e2ae875f2be51b3e3d086cf190f2184af189348d9f1e844308f3f1c0e3a0c54f8aa1153a33fc5738ab511e2245c44f86cf190d3a0e3d08e83191e04fc4ca89cf17d621847df86331eb22b945738a9519fe2ae46ec88f31142064c10281e49eb3246448b811704da14ec6084f3f8f423a0c4308a49126a264409f918a9d071c544308f7b19c60a7c741974883131c840c44f3590b644bc8914f278e4a1c9c66f4f2390b6576c77ec8ed2c75353601b83852ab6353277dcd5f21cd2e2e0e7837f17164ce277ac8430ed1059e0e081669ddf4cdca064565aa0223c20a9ceef02a616f479a852d0e5e1594a7982552bd20a448fd4eef82a6003407c8033061611143774789aa02395231ed177122d054e07c815305e6529c189c445224d054e18994a70b7a054c0a8863d0f121592189c5bd294e00d4b5c81530c7a1594298802501f20f5c18981a12b1a3d5c0a885fd0bea3bbc19983569ddf185ca15478981f20f44893852511f61e2401446f38b7a130c379958c9d9b0a9414681c503960e0466f9687139649f274fc81b10322612741d623156930962de8c249cbf16b40b7496992d226e2722c3ef221d24fe891893e9c47257c9014de39e4e2dba6f0c7cb20c109161228b7e9b93236c2ad89709af72c6c5488b189ae323743438d009a932c6c58c8a91163d097e12f89168c57067c0ce862b0eb134ee30e93269a4b0d7484583589a1b4cf4ab54d038f4a2eba674d4ef19d130fe20a97bb187e5dd2674ccdf067132fe15492d6990f15042ca4c8196261eb45c14c6d96262b745c14c6196221eb45b94c5597ee4eda623c5b10cb2180c652464b8cc616c440e91d9122e2b7c5058e070c9517b6a7788e50c2e17b261fc47f05165eea5fbd4ef11ca17b604485ec979743cc3834225a9de08925cac8ed1d862e4eaaa95348ecb1d943b488e30e4e1c9442897c906792e361c889c90f92073c62c8b8b90863d625c4c1cf2356) (ReplayFast.packedGroup 6 0x2d0402d891312b601140c58b8103122a6410fc0b30b7a23ac70f418b96aa02045a0842d2bca01140408b4100b6244c4ad81899e022a62022cb5501022d04216805b1226256c47587d321be004c16e94b103e607640c494a9008a1e4a0c4cb8123162dfc39081d88103016c489895b11d61aac02f815303120c2c04088af2aaa0c3c0c5821f071a0d6c2158f78843f1aac4758b5500b6244c4ad805f03120204457830f0316054caaa85bd1eee2c4c00c8a31120a0e0c1798b2a8317017c2de81532566528c32a85832395020602f85bd1eee016c489895b02a6062c10f8901120622dc04087b90bf628c45408c3a85eb528cab5421f80b6244c4ad88eb16aa017c0c4818b162616f4355830f0032087c482838316560e8c0118f2505e6053405b9647253d0bce5bf84a116fa45dc45c421f91d6017c187805b1226256c0c4818b0b7a3ddc487821f034a349210fc30b0b7a1aac10f92271b6e195417985ef094a449cb49842b06a21e447bc421f86164accb23872b24f9062e86f805e831316f40a986ab008e54148ab883504aa3004041c8052c8e14ac55f803880b723ac0418fef00b6087c5a0405b80b6020ca08969480b7016c3ed912306da5cda02dcfef05ea2e040c48b8306da2d040c5808316aa016c5be842d07c223ac4858363299a463c57c8ebf16250bd65c089131fde57341db80b283130db45a08b551fde382485d82f500b7014c827818918ee016c27c42f586da3fbc0c58b551682244c704885b21761ca404188eb0f1e41d49c78adf140a10b41f083b505ea07e494442f59fde1aac89a82f4876b5c5c7cc91171e690bd61da82f526b10ede029902686db020c4758fef043f31cc02f418b810623ac405818b173a203c40e8b9b172e1c8c48589090ec61d8402dc8eb1fde409c009805b09c2087a0c5c80b01062d544758b83101e20745c08b7d06da242c1b18fef1682244c81380130ef61abc0c58af886db1aac5c08b7d1fde0c66475831900bd020e3e88082863316f41e68d5281073fbc35580831fde017c48983190f7e573218cc9130b59020e3df858e80ef10547aa902b19ee331c18280770632574c76882551e9a5f7422f80831b110c66182902b106e2ff441e8fd90116537422f9267282a4d0203bc5bd0d12326c079917500ee309204fc087013d0ab65c28b830f4e2df214bc3850eb607ccaaf427f96fa36cc5c14233a5a623ca080c69b1da21a247e981011d6908ae2648b151ce1024e1b68092843323842fc4217a6062e7204fc39d013d06fe1c5968706b9060e07785f8828f005c1cb916123f1042e4c689e8816f13642d0850681271eac0db8c9e802323bc5e280c11f4a029c3008093037e2cac008810b099255d43e385fb29ae3e2425088e30e4e032c05b927c8217224c5898b7d0216331c5aa961f159e27cc5638b4106162b3c51389f315122df40db87ab06da03045bd814710621bdc9ac8b7f048a40bc72384a911ae17d49b38657124648945bc4147959e27cc5448b7d036e1eac1b680c117025b248ff87491c8e202c25488d70bea4d9c32b8b791fde1f72085cb7d036e1eac1b680c116f62e1c1db88f316822b3c56a830b151233044f98975089a035c5c0935916fe09147c1902f1c8e0be417d8f47095a3e3a06bc3f1065e119c03087490952319a008cb8301262c4c0c18b5506e623bc5e28fa5018206fc5958add159e27cc66080111902180410b85fb1f2a17d403080d70cae2df40a3810b0fc63b449d1806900161c943b381ab154a0a346eb832b16820bd41ea42179706024c589818316aa0dcc4778bc51f4a03040df8b2b15ba2b3c4f98a891902180425484c9097656f45be80d7116606dc56390d923822e1c3a48b4110165b5c768870b2e6106fe300935721620cec5fb8089237e3dac56585fb025607142628028830723bc5e280c11f4a18040c18b2b18aa0224bbd8c588307060c5be88ef00222e0c0498c8116262f14060860106da06dc1dc8acf151227cc0df86570bf217d403084a926a906fe589836d07722b3c54491cd170227cc0db8315089206fc25487490e9a235440f881d15325db20dfc315018217ec7ca806106560cbc8b583d91cba10e46218c41170e3c140058050830723bc7d2838700222e0c0498b13178a030430084c92aea2f2419d85fb1f2a195c595806106da2b745678cc113e6051c08587e31da24e8c03490ad00161d9c53181ab22d60caa085ccc10cae13245c38e631702042c3918bef0ece18ac0e9414799aa4744b418b8680232e0c0498c81162623bc5e280c11f4a18040508147070e05c422080d91d7a0d5c8228011165607741b68add15aa25d410c8217057e06ac0db847516fa13244b88bc8828f024c5c188ef178a03047d2860116aa051c264957517922dfc2fd8f950cae022459594eb159e33044f996bb0112018458983731da233549d180690e4a1d9c0d58dd706562d0417a8445148d051e5aa88ef1f4a02845c1809319022c4c5e280c10c022df406b814716564d5c8588bf704563af48df85fb02423174bcd4147a78a2b3c4f98a89018222cc8e68ac7170e2e045a0830b088a17e47a68ed081af4f1456a8975159e27cc544837311de3e940538bc500c2022459588b3036e2b1c747832b065e23541f783fd103e47fa049c8ef1f4a2f14300838b002e0ab43ea87c30f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f146a18601062a19b43568e29168224e472490c708560ac41ec926515d20f3453d899f22222642158c30b13420ac21e6c5b115ca2b7c5748a55141629ec2ee86311c6a4bf401f807481bb2dec3368b55009e2de43568e290b6201fc21080dd0e6a12046e18ae515be24d452a8a0b1c92431c31786310ade26544c58a2f13720d241e685e089031ab47148b41061623ac49c89350856216ca3b882d105e25fc3918d5310062f8c02e825b00b2514206ec42116f62d540278b790d5a01fc33680dd16622ccc24093b126de4ae460886ad1cf621d41b6448195d229ec71a8a8115e103765bd8b55009e2de43568e2916820c2c06e442196f62d540278b790d5a38a45a0830b218e0374210876b16f619b40278b790d5a16c403f88931662120471a8a7714ea330475494708903467c578442180fe1ee45bd804f16f21ab47148b4106161c846a08d4f0e4201fc3dc85c911d65124a5081f920fe137c7f1943b03a656ec872880b1185013e03f85c90166017c7808b41153238247fd804e876b180474e40dd8d5a16c433689131b862b9456f893514aa282c49c8e49218e18bc3189225085615bc06e8f7d13222fac8938a2b136a28f40148349020a178407284850a720bec25a8c0d0a31090e3568a0b127239246678631026e285203fcb7b008e090c1da8421083e172405991eb0cda23acad6893500fe1c8c42d914f0902246c92d8dc307b22d048928d470616354c620838919ca095402c8499183912062e480b315ca29545c18861287631c2210d61b076b1efc2e48b7b0cda011c121842112260ed44ad901f186605bc5c189ed09e22ba21dac9130b92090c0238421071223ac487860102de45f41da8b831186117e40e8b7c884323ac489838d03e6264c4ad84210eb636aa210c7c103e623ac215955b06be1ca449f424391d6244c12184212dca02a4aa587c108ba2bb2210c9130b92071a121c9130b92071c1c18047083e1f341219586883f244cae643fd895250ca1e6c4850a7212d21a4c03f02120392134c071063d090e39195ac8423272473784c718b1062e5c3916f170e250c475861b121a0d8c61a87d70f961e646e08b5716f21b1c0618ce127de090c759912303162c7c5878b0b163a2c6458d8aef101a321ca238b4104222c441a48071079a0be417d826925b23dec54f842f08622a549a78dd884d3203464385150a22258c51a8a4b09a216545ff418b970e030c5c180c30486448c30d93ef19c223ac61a87d70f9637040c58bad16be2e9459a9743135a202c6c642438c364fbc67088eb186a1f5c4a1890d1b822d5c69c8d690485062e475861b27de338461a87d70f961e646e08b5716f21b1c3ed885f1d660ff40c582f905f60bdc5a08d8d101609a44b08ba31142321c7038ab7156a1adc54a8a9d21121dc424587e884d3217c8e68a8715122a6c55a92d91896144c28a851112c6259c52589db0b2a09a445143fd90be2cc4bed8b268317217c30d93ef11d630d43e58dc103162d74ab98ba28317217c475861b27de30d43eb87cb0f3237045ab8b790186062c5ad90f111d6186c61a87cb1b821f6c759885f0f322d5c6c68211101614344e18e1a831720348e68e6d150e16dc2dc8c5f1536349c67c886d03150f363cd870d1452278454989f11a1e348c74490c725864d3a1dbc70d15262ad468795b9126a24dc35b8a1513223b941668a492df90ed602f804f038e59a207ac0f507a10db68638e4917d5013e059903b009d020e7a9825501050c668fb8748860f12cc3a442f3834a53840fe42db8f9632544758d0905b6397a16ec61519310766a31927c8317258c8cb4189833607f2081ceb708f1033639284970ec10236183939480a7210c3bc40479226011c046810300a63fbc0668b2b02de23ac00987b3182a1c8402f9119113a39bc7d794ef09821aa474a40cd811a3fbc02f88eb00a6004c3d980470206244c60a80450d560e240c481f305ba0334b784189811a3fbc02f8b410206511a029c0530207023402380451fde004c02f8f01168246444a788eb19a22a62046c04511d6571448985ad00a7011c0ec8b7c808f23ac3558fef011a16f40238053151e1c8c18c8c0b0792239c5a0852529de108454c408d808a3fbc009805f1682023478096a4811b01147f78013011a1e5c0b7408d8d563fbc02f808d0026244c0c495f505ba13ba046c6ab008a3fbc02f88eb12260e5404694ef2666062c2098c590a4a040c70b80352e6a4592081c6ab008a3fbc489808d29de4ccc0c58c590a4a004c39488b511d6239c1ca805f2e2e3dbc1e4880725ea3b0c081408d80261ca402f8189195e4e2402987b328ae1d82023cb7d008e3fbc47585bd011a1ca4473830316fa0114023808d20be57d2046cb411fde011447586ab16fe163c5488b8318de38b2023cfef008a23ac355805f008e16f412a808d16fe2a44ae28b82811b1ca477c852d20ba1ba404641d997062a445bf881d1fde01143558b8103b22c4c1798b4100be16f41b68b2b239a2a1c6108a9b15ce4b64b3b891686db0e549298e6885e72e0c5488b7f1fde07644898a99038e41cc022418b808a244c355818b16fa2e0c5488b7f008a076405d418b80263c0402f83950e520624a778337116a070405d41898ea64e2208ec6d308b101160228fee810304740a4405b80d601cc60440458102) (ReplayFast.packedGroup 6 0x261e5678cc1130e24d24c9c42b0eef1d6c9cb47178ee61ddc38b84d092ff0a8c50a49719c9220b210ac593042925861ff8305067a0ce41c881d48d3b0df4181835882031a74080495f9cb63a6a4adc13508ad254612a8ece929f06ac0e58c051d9e202ca09486381de37e443144f18f9e13c24a6c40b15d921760778df910b9250e1c08ce70b22499a040c30b262e02041eb493f870e0c2c3b647e185d21f82496c5ab0f8e231a485ca97120b1e9443787151a1e462c9388f0691df4ad43d581b71c251c6e12d8255157a00e428f92e9125914ee3f587ed0e3614ec2b6903f0a2d039e4a58ca1250211dc0bd80e6918b169465048a38e420df44518d67229121e62c88c4284230e4410841819296470c5429035051e36820a1c37d0606556c23a8181028600cc8b2835711da062222dc5a52f41088e18194dd0d2216e4352895318f21bfc0ba822308b60f0c0f580a506ad0f0e0778cd710b9060e0e083350305088e18194dd05d211dc19b955b03820f0c07782228d4b05f430989ff18b24fe22dfd19d13222f521a5ca4d06950b5e77f8fb884771c346878e9a828f185c0a3901a82e3185c04f817105ae005c43c823b11c216fca2a829709b90b5e30b87d50d4905c60b882d691870a8c9a748bd85d25f6239ec7cf039e1cf4ac348b99cae51aa459c11307f511a63e7972a82930f3c1eb840f02910ae618582b505722afc1e7808106c10e7638c896680eb177c234807481a30e7403c80d086230c44b2e48af970a2d9c5958b4116aa596457c45c196ee2dd46e88b52861b23b4390830d0b821d6c47348ad8d563fbca798d92861b1ed439084c9115a0c0c1869080915b23b439085c111cd2296aaa94a08bcf17dc13045c189924f9c3da8d9711ba357c2e090572842216c2f388a511ba357c26493e70f6a365c2e090572842183c9fb48a58bfe41e457189348bcf23746af84c927ce1ed46cb85c120ae508476b88e50e4234d42f388a5115a021cba891d1124922b647287b50e4234d46af88dd09924f9c6cb85c120ae50842f388a5154a03bca15902d024e0f54b3448a589922144456808729c90d461a8944a914723b42158441087e24dc42d9510913b201c40196d30b0648ea44dc7272f2921b643d88ca90cb0544bc8486381de17d42fc84c52df12176077907c905b2b5c53d85d9222228520a2c2e908ee32cc9a381452aa91e0e333878289f312c42578a89193a2fc402d44f390a208aa107cdc31a5a0fc4279820f065e235c17c86310c5e24d4084856f09f11f8e53c8ae51daa1b6448b891b1482150ca7e47dd86064d62115c61704551f4e2658b908f9b26d41a447c186c6561c3cdd4bb2e051e0e5338ae52ec51df695983d289db3d4ca8288c7143613b4014851f0b151de6390826510f64b3a3acc3f52e991d4e41194248ad7225c2b5891913220fcc4c2474382fa0e041ff843908f2254cbe8473d9e4e55fa19dc61706751bce06085fc81e303c40c546e98bfa018469546d38f8e132430785ab0d5e14240e680188d5f1f1c264860f0b5641e44ef94e48d4b08eca6480388c5702147938c508c373f4c39b8f691a7917be28886610c5d176656b8a7b1c8116e61be85a90b46556c8a445b78c0e475a2c7c2e9185115a623a88bd08f114e63ce937924be322a286c783163513e66e18adf141624e42188e4907e20db44ca89b5214618c41a484f8878f27942fc83c70bf513e624882fb01c913c60e69008878f156c352811f184d0d96338976e81070c2c0a985bd11d6455ca828e971f5a5e7c04194f28563244c15880f112ca36d407dc6111fb623ac5618e0d23b62532078c9651226573415886111fb60ac40788ff9288e2d04489831509e203ec7fc8b8316260f1c5c040f185623fe4308831512262ebc58d82cd01e22d041b284f10cae03ec6e19123175a2b9c4078ab924f622943cc918d0b1a13248ed850886cb0ac47fc8baf163603c45a0831512260d9474b80fa81e303c46cd436596360d945d783f122462eb4407952b24f62b943cc8eae89e31844475867f2da216f4379935f1bbe591a25ad0c70ede2642158c04f12260ac439a89652e0d0ac602788eb16da186c15844ad97e64592252cb3500e22c0a24bc72d0e56337cb3a42cb859635da1e6c25b145903660b980a101b1081e4da80e4809f172402788eb0c36081c158cc652de605ba103c04f11d647c448985c9009e186c1e68b2b009e186c10382b1168223ac8789719092e3464b3c4497918a244c24b42b192261724027861b079a081c4a891e921e20ac2103c04f238e081a158d2bf2909081e027861b12ca0ac410344979a3236d2158c9131a325732103c04f122617244b2861b079a017c5bc86630d8e0ac4a428db5040e2e0a158c04f122617244b2861b079a017c5bc8663233e12046b58b3705622d82240cb2b08432df45898e4316a90f364758cbd038d0ac66e183f115ca27d41588c7b076b2df40db8b1285632e0c5778e6115fd081e6e18ae7157235ec166928f1ab62e8cb6c8431085e1e8c103876f1322229c41191c481bb532c7e4407fa6ba176a027c07f27da01fc4898b7b11d62d540278b7901ba0e0c15883b5062a1ab43368939126a3924863885b084229dc36d91110896265493289a30799108635685b10cda33045138c2b122e18f4317870b1016412a158cf0111d6)) (q (ReplayFast.packedGroup 6 0x8a404840cfa1d6092204bd53d1cf5020e06180fe81030084a00405f96a619645ac404591d60c2c02f80450b7a02047d68e9709de354c34480832b99020604091db008a0c2c02f88eb0b7a239c30a80970e421f2c2504097819e0114040805f071e025c18588eb0b7a239c0d381a51fa20f5a067c04500ae2e1c040805f07060e3c30a83a30046025ca158f2f0856011c49c409781020e0c1c7805f0c2a01142de83a300463c948ed830b11d6239c0a987332c8e1efc8938443068a00e4b4991dd0be65112040c0cf008a015c185805f11d616f447387af0c2a455448783a30fa2009c42791ed061210e438e951f05e501ee0958428808b017c86f8045170e017c061809701020d54891898300f60cc2040c045170e020404b805f0616260c03d80c321be18540eb886314ce103441f825505260f2c178409780be23ac18580811ade1c843d786150f9643da040c045170e017c185810101020c3416e408180be01145c38097029a1cb41aa80f1018623ac3df8dcb06be110c2fb80811f9d025e02f90df01e2017c1858045170e04044c1807b0186062c5bc820f22462a043568096841f03f46cc8f0d03b5025e022809681fb1cc418840f1808a062c02f830b11d607e40d288e715c6025eb5a8095945a2e1a022c05f008a0e243d7804500be482c04b841e808b025c48980f12b9a025404b80fd008908066608f12808b0114a9440fd80be083c26280fd1226025402f88eb061218543e8838f23b60804484420f80be03f4489820f0b862384475830b012a1f4418490df0c2a0c3c8ed83c7088a110ca8280390b42141c46594af2d2e0baa107c0951ea6017c475830b1f5a0114b5a89391ade003c21587f707ad03f604a891322ce017a078c913012a017c2d6809700be1f143d7861521ed025e02f830d00be29a45bc809501e2025c15b8adf00be23ac07e87b9061e437c0228b7b141635ac5aa8b2b0cba0ed410742b79e26246459783f116b107f65978b97162e43b45ac414986164d6207ec05f1226025489b40979566017a04ac05f0c22368c04a8097214a03f45598d19166210845d340fd861a017a04bc05f1b4603ec02f8da30562025448980fd1661025602f8097012a42945c140f180be202c91b9176812b244c04a873500be368c078814912ca52120a4c9130e6a017c07ecd172b99033e86f805e812f017c86f8a9116fe207439a805f1b46184418588eb0902350c3a8879923de213404483d9080e06ac07e90790085025602f8da316a9017e54d80950186244c0c5912300be4a8a04ac05f23d6244c0c5898300f6030c15b8b79074e0bbc04a80971b2a3fbc5c180cf16ce196449a9125229e21841a940cf96b22e5c5978b6b0f522c5c5cc90bb185a32741db409780be47ac489818b130601ec5bc8fef233e025a04ac7bf00be47ac489818b130601ec15b8b79019e1cc4397809512063fbc5189687012f2dec5aa8b6715f65e9204ac0cf0e5e1cc447082b71226062c03d805f061623ac812806d0cae02540fe974102920f4420780968293244c0c5805f23d6260c03d88eb068a3fbc4868d9f16aa5e945b3409780da244c0c5805f0d42155c47582b7019e2384398872f00f60bbc812809503fa025c6ce8657003256ec385879923d6260c0a489070a023fbc26782b914f238ca15cc9130316030c52a89af152a1714742943c83fb01b41859693023e2ff47a786a1077e0f1461b8361100a0ae40fe40cf81860adc02f830b11d6239c2e380cf24fa240c036961b06160d8492681fd17fa096c97840cf80be171c06189130316016424f8499071a05241c7890723b6240ca51850100da00d40674149856e017c18581491e2a096c0fe438d8186586a177c913031601ec15b805f061623acbe28de1265e354c391883712061ecc926835d00b2128c24c9178856f2a6c489818b0d3e294c02f8a4100da5bcc480830b11d62adc15b8d532f8a1d743918f0300b10ade54d88eb2e3a2adc959891303161a7c529805f148201b4b798901130601ec06182b7071a0c2cb0c842b216a3d341e882ef27823f4c60c84f709fa166487080390a46028a55bca9b11d6294c061838d0616586c1ad4599925e10347e992e72782166428f84f721c1294e02f8a5316cd2ad63b7836c95372e1c547c04f16cd294e0278b87130601ec0c58b790b6217248cf8fef15f22dec5aa8b2b15f6294a540cb9d16b22e5c5978b9b2ae62c5a533c0571483244c0c58fef145b030cad6435586aa443a515d01713f1218e76888628b07201c4018583262d28661b492068653344c36d8985022a0fbc1944113836e47fc0498327022640e222cc3d91fa6116429a8163130927e62fe89f909961d7c18049ad87e20da46e888f51ece19cc3388cff1036452c60893db085e26b2502c73122e5120e3ce870d06d253e429c81b905f624cc9ba89630906349a4ffc1e5032600146ee49f1a52642dc04d83ed29cd27b68d1899113da3b54689898493db11c49ef8f2a93cf0c0c8d68be121a5277e1c08303235a2f84be049db885a491c71446d187c21b4449c4757a02e1d5caf641d98e4e1c8446d8f272d0e0e040ec49a391a61cfc6b64075931247844d18074847b08f44e084af2935247e37b891f1a8e095476849c385f6259a4d6c9870d622faa2bfc6b30afe24d24d0c3d91002200c12e871b1885) (ReplayFast.packedGroup 6 0x44a2306c72124a511be1bf846e8bcb44ac5eb45c58f6a334a2e1c94b138d1706476947a8b5b2204a1c459986fe561a2bcc60f1e15155e3e7965481931ed406444fd8c1e3ea227bc7d5299113be3938d0685b3009c16c44ed872e1cf225bc25d0e35127e640814c826320ec09841a38e4e068a24dd6e9049112669b981f4892f56a415c4481aae20ae2149d00b052510a6a7f821e88432f340fe441f979e07d206cc0170c3a03641e343cbaaaa0e6a1e3c1f3002e0ed21cfc0170f860e7a1e2c65116f10ede0258b2a876b1f0c1cf948b27850e961b4837515e202841b1835706d2111484f43a38caa2de21cfc1f30eb636c411c92831dcd0e6e3de81f311da55ec690839991c64c3a1cac22b0992185c6af8f9510a10e3e3d087728027004c457438d80261702156c01305590e260098fa08707004c958435f80265e3a0adc01302b50d56009901886a7004cb10433180265992188c0132d9d0c3e0098d5c8613004cade42f38026574a178c01328850666009819885df004c7d242dd80260e9216dc01312ad0b160098b208573004c5cf42b780262d8a158c01312b90a8600986228527004c5db424980262eea118c01312a908a60098958843f004c5df420f80262f120fec01316e907d60098b3883af004c58341c780262ec20d3c0131751062e00987d882a7004c5e3414d80262e1209cd3db1c922642024c62f0c6a04e4024410f91ea37ec1b48b3082070fd40b18e528203004c5df8b51175654b459140ff86ea3cc207dc7d5298503d63ea80170c3a4d4a06dc5a30dfe301c27640c39d6654745678a9d0fd62c745d291ff166902ee25493f28167529c07a40a990061c6c400406f8c0e176c2ee806f23c102562d395788107185c250405783e623b43ad87212241013e964892a808f040c23e4045951227cc8628795181e376c0d88c088027011c02280130f9623ac63f8a9a808b011c05480b3008a2d0402780831531013e04a80b3008a2d043e8804f1226015a059c01301524fb405d40a9812a004c47587d71dee31fc027409580260e246c08a9a81073254009404f970e013cb83405783162a62023c013008a011c30a88eb0026571402b801305b6573202bd3ef0025011e1189155073e0e54afa4013812a03ec0228b41002602cc0418fef2eb5004e04a801316f22d9c0278b8700ae40ec0234013812a03ec57d809516ce467c07d8625008a2d047f78e29012a18948f5804516821efc05482f70106004c07f8af524721d6c162870b1a8102a60098b2a812b437c0234083808a2d0400980fb1532030c5c3804f21be2d9a023c0fb0202004e47580130736358400980470936036a023c0a9021e03fc0598b79008e013c3568094808f02a40598b79021e448c07f804516822d4c356893a802702a4009814d07061ebc0598083008d053600987cb015223ac1cc8f11195a27240e780b3220e011a009c0a901fe01140098b79029a013c7e28b868027043c05480fb11d6004c02b8fe4829b23ac3128153029a18546a187d1015203fc0228faa829b043c07f8b7116a62bdc5b68b11008e030c8918b73101a3b94746814c82a723ac7888b66821f011405481530166043c07d804701864caa023c0fb170e37d407d804f008a2d045a989d515d229ec07f8af702ca56ec02386da82a7043c054804511d63c4430a801918ae0e0c6a1815303fa1f444708d25033606840fa8d751bd2022c60b85ed19b65b4c052415382a623ac78880a92c91054e30a87cb1ec1043e475946f11d65c741cd80a901f60114475821f1fde054c24d810f2c923ec45fe88e1249a5e64b53950282a701145a08b8701b6013c867410f8046021432f40a9821e2c4c5aa80ff0152030c5c180fb008a2d04475842d07060c0c3738af9212e054c2f28b791fde288c53d893b22461ca46b78b6715f638d2087c0450732043a0b7c8e3092d054e596815281532acc78080fb0152071a0a9c7dd00ad03fe07f838301f605bc08040ff81f623ac07f81a7173903fe07d804516822d64216815302de2c5c05388eb11263dec5cd8e091272586442d8fef0e5203fc50f9021165e1efc8aa878f0606501445a40ff81f601145a08b59085a24e40238b871fde05bc58b80ff172e3dec5cd88932c321ca43558153014e27d45638b2f096e3fd207fc0fb008a2d045ac842d01fe075cb0c41a781862e1c027830916d503fe07d816f008a2d0407f81a7173903fea0b816f112603fa0fec30311d62b2c2bc927c83af03ec0618b87009e2dac4758308834f19ec54c416f81f605bc0618b87009e437c5b5416f834e01145a080fb02dd069e07d80451682069c5c3804720b5069e07d804516822d6421680c3173a40ec569415381f623ac57e971d01f6040407d8afd0dce054a0d2ca1f2426115c67d90c70c19054e07d80451682054c061816f97062e6473c8b5882a7054c07d8afd170e013c78e8b6a82a703ec57e8b87009e2dac475838f061e036c3cc80fb15fa23ac3e882a1170629b40fe40db91d60c3c30c80fb008a036c044884d0eaa534c6ac414d808a2d0421685e482030114afa40fb81f62a3c0c540fb91d647c486f80fb0316244c08091552b9904061c180fb031601145a092732e8a04048aa836321e22c2c5938b31085a463a080c18b12260ac4a4240fb861a03ea07fc61502dd03c60ce96628123))) (q (q (ReplayFast.packedGroup 6 0x132414f860f09421e645c08b7f1a9623cc56a8a9715721c544358771099e14042c6889f163e511c482429f97022dfc6a5886b111a0c5454c8acf153a1c5478392ef0c661fa409f829f0ada28525ebcbd717c613243e7959117a20c346af95a3115a56b25f7cbcf16552f8e5eb8b691df6357c041889b11b6238c3928a2b2dee55ac66a8927125e2f8c5f781f503ae0d9c15b845d26d52fbe1b183b708ba0d6a5f1cbd716d2226c77d87252dee335449783d90f9e13243b481ab1abe28ac03080832b460bbc0a68a2516552f5e186814d170e2f565bf8b830d9e2e025e7c14d06de2be2041c7cf061a005c0414bcda50a0f42393c4c70b4a15842908bcd114a2384393962d178d2f3618583d701f21f5c01c84ef22292f267e983d08f6f05f419843718d061eda104c657242a1a0a0c9c02f0e2a15c42b68c911a0a1fc488d819307c210b40f283710412114a16fc7c905be23225e3c7d70c9d22e66aa85ab0f8e22e2144c5890b56233446382890faa0baa5e2c7b10e4223b495694492d52541a5e1c7b10e422e4e4768b92977f0e043c24a2d95ca28b24bdc97b29352eee01380230d4d2ede724899c97631a0434280289753141c2c39352973f05d4aaa4b9583e64b023f0c9530fc12e4634086852262254c7b888d1250a51025c7c9530d7a05d4a344b8b8b461aec3824b8587a223943274b798d761c025bac68328252d8e86d803896af16ac7354b398f92254c17481751a62538a596c03f0bc11f7e07683c4893b12743ef4b218d06249a58ac4a919f92c1e4978ac7880217f2561c2b91c6a0ada55ecd671cae561255bc62f22fe1b6a102c205114d2ace2548e7480a70c14205941312b2014c08f86a09447529c01c86f10bee288a54dce011681220e25e80b501a305dc06847b78f96193215dc8ed03e65a0215ac721255907c63db8721110607c416f87911196137c3b040958f9223448d288c905760ad41e983cf01e6238c04a40cd8f9229a454d80f30fae1c9406687610eaa156c3264a9b8f92193c1d1868f0d1a03342989491005215dc548c2e52d312a3e69f89290d1a3f4a542c7251eb92a0626384bd18b2089478d4a698e4e3aea067c29f019d130e39284c30ec1299e356830d2b59294e39087b71ebd287e29a8a1f21dd1d5e3e48756948316f4b0e4a2d8406462a3abc1cf1aaa1d5c3b4495d8d1e25721c1c38308160ce419b859112b11f4e3e989de94471f5c1eb4a1f847e3f4c1e749f98b2e1b624f3c6ad0fc51d3e7cd801906fa1c9480b874f076611b4281858709b927262d38eb8938f0df47ec8f1b099617f480b8e70935f16f481690e69307142c326496588720f3c38e92e508ee3c646c2495d8d1a00a24acd7ad281a03c24abd3db19f62faa4aac03301e22a9a3cfc40b2682339c2c88339067a0dfca0a448b97d628f43878c3d1bba00142458c911a0a1e7c9a7493f9252249c3468ca086d70dac0eb493b92922a1248ac64d2bae194a487d0cb1d625dc4327490d8e5a1cac03449098c2e3402483c6ef1f66193a481c1f506c63e5c1cd82c492032e0c5c0880f170d23e65c0880d16f9211678f8b728da7349402c835c8d5f1cb4395830307025a1ca74816e8d2b20745ad81a7297623e2268c3e1122a0adc5b0939316b5078e2688a351472258c0f1896e89e71abc34a84f28d5f1b4c35788451ee523ae1f98c10914b1d843b387cf1549215e2d891df24c9211e68d88a482df1c840b744eb8f760c0c45a88ed06ba0d64a7b8345029e1c843958dbb007234dc19c844309d6215c4238d64916b23b439681f9224122be4508543114d215e1bf94b100ae13aca67802910ae1074576483b82f21a1438043418c2616f41a0457384b6186216ac57305a90dee3cf837a8093235c02441038ce6040a3bcc7b10ef105163de8144900b1cbc68a47f791aa393a3dfc4390f7d17be1778e3281532814054434f852a17ba1a2c345069d1b3e40786ce83b31c940ec46c580465a2a312c6250d891a9e31286a68d43189435040098c4a0022005c6250015171e31285c68a5f189429745338c4a14ca35fc6250d7d194e3298b788c9b19345bc464f8c9e2de23ecd6a116f11f5eb238b788fa33cf45bc45278a4e2de2343c68716f11a2e3458b788d1f1a3c5bc46438c862de2324c64916f103b60768b788c8f191c5bc40f381e62de207cc0f916f119163228b788c8319045bc463f8c7e2de2344c68916f114862908b788d1b1a345bc46bd8d7a2de235dc6bb16f11a163428b788d071a0c5bc46818d022de233fc67f16f114ae2958b788a3b14745bc452d8a5a2de2292c52516f11f2e9448b788b7b16f45bc402d8cc600b21bdc00506f51de64178778828b0e440a247c5891e2e3a3dfc3872fa11ee6489945c8f674dbc83b4013a2d6004a111c3910445173e47685ce8f5f1eec5ca415986ce05623d4c3691d1d1e2e1c3878a8ebb181c7a14341928e0d0210fd245043d037e30780de8eab1f24abc45efa59227e21a8c5b10bdd0d3e1a783508ea31e7464545ed857617b2250c30d094106fe15281be8e7b1f1c5c54733854a35ca38dcd3b09fd0e0e20583828dcf0e047b6469f8e522fe233dc94b2919197e01390c88cab587c0a646518702279a0ecd4ef03b1188eaad893e813f185c04f40b78f7602da14bc7c3052d186618593168c2b0df48b246119102) (ReplayFast.packedGroup 6 0x20f60798cd48f032434b0e45f1925e244430c441ba2d62cac5e78b5508362d022eac92f081e3f4c81685f10baa2afc870851f007211140aa46d38dee2424828931e8d3716ac7f38709024622522f5cfd3294e13d48ae892e8af34704299d02d0a66049c206942b10c514ce64d947f0046218a289c5bd18dd1076bd4852e88370f6c12043c398f217f2070c0cf1895013e02791ad0d3630b40704333885a2d12070cb5506660384027840b1fae487a199c0e1009e46b4262869b08160f640a68a530b7a17f448a85250a425b8c5078b5505de23d47eb8ad912f21154af28e3882ff1a6c2de8533190217e2070c303009e46b434d841d0836131430780df01c205fc1e185ff11c23eb46d4883d06661b4c0fc81a111390ebe17f83af187a14542898bec8a6716f464c85f882ff46b434d841d0836131430780df0b4a0f0c2de8fe7001a24842b085330b0200d40bf8578809f422c529814d0f021a4c964804f060617ac9ac8ed12d86547456b8a7b0d122de632b85ee8f03013c64d808b125e20c43c0814d0562183c8e048ab9afe1d323c8c1190c32167c7f48700852b297c830404fa116013c344865716f20a540a68a5305de32aa379c85b09c3143c49a404f96f20a5417784e10f22013c0a6892f2e465204405884906060cf419c81ab06fe5e1c9e3819f0de612a43148eb32a0230c46bc86ad1fe51e4614a82b1125513865bc8295009e05342de892b125e2a9c2fc85fd0562202c45b88ab09761384a77833d035631e407987d10382066c3c88eb32a0235e4aef4c798ca6432c32742958d26183c14a885d0bf217fc9c084c51b523812553c92b18f224ba004c2511d6a2a9c0044b79829a294c5bc82ef194e195c3448cab91ea28ae56b8a7b0bdf2dec35685ee809f013c51582b0994f022c5bc8c7b191634bc4974c9fa50e32ac90f4c7b98f6504a5bccb791b52322a64cc5bd121f245448785f496f31a4c307885d001a53bc045814d16f2030406f4b7984a23ad455386192ca200242cf8b78992b235c31a4c918d5a4a1a645cb5517f32e046458b82941f23b485345278a4e2fe21a7ca0f069d30c65cb8c311731322e7058b40990f0f0c0144295852a568a640c525122931fe7d69083067928ae42092c9052a0c041a78a2b125e009401383351fa931ee4958c799a5e0ac2529c14d14a631ca63bc3031dce53a47e687c3068931ce5aa8c7186ea2be2529ca530d3630b604484c51eb1294e0a6830306c646b48458339066e022c01481cb0f35208646e80ef0efe1b760f58d248cf7239446e81eb1b550b060fc8d248497202c12586931296249a125c14d198e202c5cd82c12bb639ec2de8689125e0bcc12583d919422d2c5d284cb194d0b062248cc702662e6c0a68bb510160b045d288210496195c344867b0dba31c45a5424b973605345da8bdb01da2b3c50389f3103e2084405892f05e60f645a58eab199a0bdc6388ffd036241244ec810904950b066168a5309963b441604c7185ee1e9c12083e520723d048ce8ccd13211b7622492c502672e6c0a68bb5062a202cac59743163a0bcc56e86570d1227bc56b86ad14f624d40768e49112e1b740998a148cf72e6c3568bb5029a207c5ed89ef126a2b5c434889714f603b436e810d0266304a119c7610ece1e640d58232842f2e6c10b8b9689eb214c0148ed10bf2049c49743b191ae0ec431841f7adea05f41c3867a81db32ec2de868918e203b465089390d5619342928ad281db03b449c411b89764032076ccbb0d561a2449785bd0c9e19345698c9b107e14ac29687f301da046c3e89321007217f427084f52c3207dc3c84ad395a62e0a638c6890b7a0ac465a8c6f924e24ac148864d1db6193a633c52b0c9920d600694a7087223b40fc835906c20e1c05247eb801a3f2c62680250a5d11fe391873127a909ae3408bb118b20b9c41a826b08fd145e3f787eb10e2145a11ac7d504690eaea7783ab2dc5319647187310e5e4c4a62ec8e5075603ba62bc525100d31563319032987703cc61b8fcb0fad30de296872f100130d63968e8688d311a45eb4c338a4a535260ecc1d2f520f0260ec8e30e5e1f5c1ea48c5929630748de88c52f410f0612a95e9250a190c1e04a0d8cde19ac50649dd8cd627742f14c2d8e42399a615d0a321ae259a0e1c1c303da03f2614d6ef267600e43e586bd0c99309e29586c52676300235cc02f0d71309695d8729140a2004295852d0a4a4a1401c951f01653086434912e980f1ca44428c06982f305c4004c1d929630a449882e31d9d30664008237182f14940144c15926a386436c4c0b8e8a1d34389827703750b3e43482ce8f4705f4427894b1816214c2ac87a2981f16c471f86030cb23712606c7cb0c9d15a64288177080615a2605c2e3052230a2604c0170f9e167c30e8f651fd23cda603c52b100130065d887cb17ff14ac5fcc6bb0c992fde35986b11266229cb708ce31dd52f8e292864c911b216ca8d45b5883202d20f1c8610f42180c71b8c8d25da347456a85b30b6a15c43598a9703c51e8e4a58ecf0e111dc6079865286770c341b1837706762c022b6c7a30f420b1214fc315061a11245eb814d1a960a7c1778a9911ea2b5454b8b812bb624dcad68b7f170604fc38a87a1131e343c4bf429f853e29f448044cf8cfe16f48d8429f97ae053400c8449061a)) (q (ReplayFast.packedGroup 6 0x13e65a0842d026a486475044d3a4320e22249cbfd0dee009c1804105820a05321b4c8af1211061e5f58991182240e42588ea4820b2d545be81870fea04145c1835506d22b3c56a8a971656012c54487a7126a24dc7448f9f0862124c5bf82452b32343c9a781b709f240ba249ca8913e61ea464b87a70ed61fcc2d889ef17d625bc4ca8a3909a6124c46a9145219a38540358c110e7e19842f044938b62325c5448a29089612bc24987490c4e4d0a369c5250ac106560ca81e4830f04141aa8009060a24dc2158f4d1d9e221a089cbdb159e27cc544899102264d3ca01818724d504165c18355020a1fd43698b7c86d30da45ed46d390c22dfc3d3885b0e521fcc2d890c718422cac0258bdb159e2a244f98d5724322c4c0db8e15228a4c044b1410596fa2e0c43087f506aa1b4c363810511c61ca45bf410590162ff4082840b060a21a443390c713221e041b183750672021457c47818f4e16c45ed8acf15aa325c55c87810962198445596270bc11fd60048b668da7102c3418b750da6326c3fa80f32f591b4e20583050d062dd464d883f01e61b4ca068f570d7600e2507c27d1c110da61b48b2a93872fe415b435586aa322a4a8cf9f01c1253e3878c0486ab0d54490c1b111f323e45c141b1874e06c40a64911959e2b545448a9d1aae2ae43ca80e083632e045c18b7d2d922cac3d381b08a2b1e9c9be968f031e03821aac14d06aa504c767800916aa2e0c2058305170223e45be851506c60dcc19b81cb16250d56488800916aa202c759840b060a2e0c5c08b7d16fe14541b1837306ea0cdc5898af90356253c3288751150e16942ae835518be42aa48fd3412a96247a488c00908160c144888ad308564d0448fd41512860cda3c0ca490f0124463e1894c91c70c14205941312a2160a3f9c7290d06238c3f986bd0d76531437b8039081e03cc12d940d101214b4a5348878616102c3cf8be119351fce44388850fe6243635e8038921346e445348e38d061ca43f994c50da51fce4438885007203e41e285250fe64c7a444c6c724810f762d88bdb15b225e45678c97107a39441ee84550cca04346524781a0721e0241ec5b1096246a23c0c59525e622a237bcbfd182d1b4e34186d30a4a14b47e9802904561ba6079947e8da731341b8469b8e4620dc61386830be230a42928fd28be31a0c49745eb8b621ad482485d58cca3bc22bcc7cb1d2106c602588f323fa2b3c56a81b903622a7455c80e08a670b344f7893515aa1adc55c88af221a3a2460145158e1e0c1420591fd03560cdc6fe89428a27335449080f31709141e43187cb06161a0c34c8cd5124203cc200c3d1111e1aec52f83c4865320f45ba40e19c0e3dec42f938b027e0382115c7cb178d0026004814c810f0c2cacf8360809f1c8c41b8a05298a03bc7688723106e24bc1ec8fd3099617f4030823280132d540438009009e10044208329099239c41158f7311c22c1c32b8b69153237345a28ad115e5106e0d58d3c86530ca404384011082013c00483b70836132473887c70456238400888f5159e2b5c4f98a7b16f21ba2225c2f91385106e19480870802210402783b70d1216f449783d91fa6132c2fe85f500c2180451281ab1ee50ca60278009165e0ca45928e010652021c20088410d1216f449784c9158e3dca194c009010e10040278841165e0ca420d86ad1ce21c8cb1b441b8012021c200804f10820ca459985bd0a662cd473888e3253617aa200c329009e002404382b1209a3ab45eb95db0802511c5a289351cf61aac6e6851288032cdc5998e7916490ca61868086854f141cb8f418787de40e2043c187029a002404382a7243e13845aa893328a50a9e0278009076e004447a8acf010e281c34482a728d9046e296811a854f1aac5958b551682193c2169274810f021c0c3c0c10299021e0a68515009e00241db80110d7e487c2708b7b054e1bdc20082b1010e15e4418892f1fa6103c26285a7030e17542fe42a7854e24cc47a8ad714f62b3c4f983a716562d545c08b7d2bce431c5db887116fe2fac4ca961d0e561cb401d841b11ae428c50c81b10652112c193441b944e355c20d90028a2b002428a830b19da17aa043c617121217e47e98087154d17ae2998689009e17ac7e9840f098a24242fe902d2856241a2f5c689154e172e07983d08a671a2437b82b1106224bc1a08fd28a2b1a2402786ab0c9e03cc553840d1fa613144564507a2be172c47344f599fe2f6a20dc51512c50cce1998b5887370e2c1cd44018d123b44206800909c2487c42d842b123d0e7e397852310010d062928653051330ec07c950484a731e42fa40098012094c1a08613128e1a4c5a185ab0e1205e40b98d2f0c4a37c401b828884a7094c004428f968252d45bf4253928e1a4c307869a84932d541ba964a838f0adc12481c71cf22d02004c14d018200220c5c38b073d031e5c18bdb16f900260a6804f00121a4c30785f5097656fcad1871f018e021c03480df03164d6464d8bfd0e62094c200889d0351062e02780091915031eadf8061009e322c9ac8153083503165988b3520b212647db40098d26183c2fa84bb098a56fcad1871f1fa624bc29986d3010e01a43c085eb09ea17c4004828f0516167c35d864d0e02127406380c50a0e22240c545338bea12ec2628533205a17aa431c7212c39) (q (ReplayFast.packedGroup 6 0x164c908411d98264bccb7083ed0239120e00480f709a61a5c1db869900da081c32d8b66840f1a640a988f3159e2b644bc8ad5152e2dcc5d38baf166e24d43868603191a27cc64b8a891f3e24dc68f8edf2272120cb18900f20a901b600480f709a61a5c1db869902a623cc5678bd9229e180c0368861040e2e8a036c69701ee134c8a7800917b206c41db869902a623cc5678ad912f20ac45d38baf263a1a8cbad8b4d00da1a3c3468fd31e9d1a8e43b88750c061acc4998f9f1c8a14e487c469982a623cc5678a8915aa2a5c5b58b9d173242ec5cb8b2f1d123e7c3869599191e343c49a8bf1086229cc0c384f900e6327234bc4d302a606c407b82b10012186c34c86970d372f6473d4697a62a195c3018e3f15ae29ec88886968d3303dc15881b10c36134c85d84e089a706c407b82b109a61ed466c44d396aa134c28987f517062df432dc1b101ee0ac473d861b076e1e9c32d44d38a261fd45c181b10e5203dc158885b10ce134c34b83b710ce1ca442d84d30d2e2df432dc6031c7e196c56746979c7e2b3c51393150c36195c9ed8e010d5a303c332cda70f9a0db20aec15d216e1b8232dc2071655186e98a868f0d1a52da289c0f716f506c60d8814c88372d4c3018b58881b2a74544840d183d06c60d88c8a881b488496c4285966a3cb459742078f4e2a244f987a9192e3a249ed8ccd1f3e2fac87c91392c61071e56a8ab9159e2a744a841b1874e03dc15880110fea0a142d881b11a7e595c32b83b711ea32945678ad7144e29ec2708b2b243e2d5489e8933220a01cc218911106da081c6d341b181ee0ac40d88921081624a20d8c1c71dc2157c0d8428581ee0ac414283299a7e2a3c3478cd4850b03dc15881c70d1e1a347e989290363202c0d88029050a4d042158ad2838f071ca098920838f202c77081b101ee102c63d40f781ee0532082ca89192e28a4849874a81ef2d5408280f70a26106c6d48831128e00240e38b2b00960ca20e3c10501ee144c0e3840d1b521f6c4498acf15b227cc5038979218e0a6c68f876f17d627645958b41085a14da2f8d301211114de17b83db0a6e375a14dd73916922ccca8589370536464a289c1050a2603da20dc831128e106c59043b985f647848498748851f06dc2d8870f11ee296c56782f905f62a2464b87950e920ee48f040f796aa041407b85f126360a3a302c37320a517c63d8894710821c846118cfc81ef2d540e380f7051d17b65be85eb8f3a2dfa2f0c3b9107a15d63ca8984877316c433296088413195c76782090bb6099c257805a81ef04142ba8b5501ee4c6c36387f50bd63fdc2f096df085a0ee459245eb8d8e17ac7eb85e08bd70d8c06c82488bc316c459596c922d62d041ed9023242e27ac50e8a09232611547048cfb2cc20a6c08345759b52041207bd31b01ee36a43418947124e225440583d916562df42ba870f21222c722bad1ff162503de3de85ab01ed0ee65c0870f16261eac0db83b923fe2b3c40b8815151227cc7cf8749095e016c9b8453386c609247fb94e901420f2a283c5210ac1106e6d48831128e4c6c3918c75124e141c765841b1d9d144e418887b0e52200c283c947277e181453f441b851a5ea44038c4f0a5d10364a38683277d0ca647a951d11e6180419887990b56005c5d488c684fb2dc43878b6c824719545be40f7928e1a0c49589271a5e048c5c587050d7a03da12cc0f90d7a193a0e3d31b020b041413e8329083609640e38105065209f420d8259081a012c8a78ec0881b0964391883706c610343cd89df004a1a5c2d284c7264a158492685232d0e0d5c2f68ee28837270c02b841b0096576c760441baa1e10363e79463039e48cc093910719aa2e2202bc3630f6a1c8402b8ff70f365f1c4ef802501690ca613e8105065220dc391840d11c62c4c7fb8f9703e90ca60a6827d020a0edc18583630816144c19c83370f3602144ac81c912aa33a4005832884fb09f40a6425988360962206c723106e1f3c776861a84fb0414206850704fa2e0c20d97152d61106e39188370f6a23b473a8d3d098e12f41e485750a5d09f62838105081a20dc34185f10da60f648d68b830a660964b828acf13e6281c32d827d1d825cb459e92391d561f3c20d427d90c224cc8a7827d1691096634188370da617c439187b51cea34f496d84bd0792048c15293590f96191412c8e0e8a6720dc0048b53167e3fb421687cf14d2323c3e58b6f0eb64d62283c105081a1c8c41b86c706161a6c47185eb10b62e0c49b8b550856141c7a687cf016a009430d440d96aa2fe45aa81050d8e00243fa8b83081a2e0442f850703fe217c2d890c71d1224dc49a842b0d6a26544e785332e0a2dfc5678ad50e2a1e845608a97032a1dca299c863266a3e042e384d700b1144e20592328a0f127c589853318d9103608286990d06141c35195ad25de1aac2158513282617c42068fd30b4a131c393851d0ac1141e28385e08da7169426386d28bd71c8c41b94c510063b3c45296450e6d17862f896451ce913e6863876f1d124d3a22bc6070bd50f7609f897e86ab115c9ee8454834b1ca447687c303e61d6c8904105829a0414b9b8b7d16aa27ec42d810506aa00243948b8316ce06941b985e0834b2d04216886910ce216c3638bdb15b233fc4bc84f9184222241ee8607034a0b342f0d2191625) (ReplayFast.packedGroup 6 0x1c3489689851f2609d4a8642838fea144c301806d00a606cc07b8301076e23d456789f3140e0a0c5998b4907b6283c714428383660a0c5a0430180da014c1808b7e862314943468831058e06c41e2950511ba052c9714301906221ec39487dd1002191431f82c7860200940d888e109250a0e418887b0e5252c44008a990a4a1f7431f8300836720c414481b30d1a14941a0933b0f9506ce55f830b1fa651fc1e883d50f96111412a8039005214ac347877081ff06c4327868f005103360b183df08a9025e386879d11ea2b3c6678f9f24624bb2043c6571949015e33593d680a7053407b8009041e014c043806d01fe210407b8009012e033432c81b311ea015c64841b38b622b3c64b85db162a327a066c0f700a60ccc90f8086812f2dac5a98e01167d014e1d38087012e014c06681b316be2eb4139c6590d5a32ec55a90c7136a088453b8acf0db6113c47a42218b62325c1cd41b38cb21ab478489351c922d7443890c7074a2fac47a8c47136a2b3c1a48ada819b014c04380f7228203dc2704053810e025c2d8806d01fe210407b800922a61ec43908cfd00a612a41db88f5159e325c2ed86570441025e04380f700122dac04b80870d5a0c2c03680ff10821ec43908cfd197624d4215885b0b822f12043c0f70012083c5c08087019a1c543fa80ff03660b1c5ae41b391a61c2c036884111da454c67e8273035612a41db88f5159e325c4f985db0cae24bc1ec84671655021e066871500da03fc5bf808722a50676346892e82c3257449740cd8fea03fc03680f7033a0a0c1db8b55058e0c2c19488f5159e325c56c897915aa25d454e89f30d562cac5bf80cd10d6462c68f842b027e287c5bd8b130d6205843d28beb132a30444c081b285072d5407f819d05060b1e7eb95e485070c0c03680ff108203dc00494130d1e1a345df8029070607444a1842b2bc9067603688ed22a61c8413981ab076e23d456789f3010e2d545958dd71681021e39087b111da58743e581f9033a383c3148bc31da6021a066c841019a1f2453487ca83670fb40d982c72d7909ce0e4857881ff03fc0a6415d951205743ca8c970e1e3e7c8548a2905f647842ef83212b8506d656a8a97130a28cc1bd90a8820b1c3c40b81b481ff03dc004828306a203fc5a98b5916b64c743018df716ba23d458783b7147e32ea07fc3510506041407b800901fe2e5c5b683c7174903fe1a88283020a01b407b800901fe103c5cd8311263a442c1398bac881f0d4407b800900da041414180ff0a260f1e301910b074b19642d889351272431c7148871089e0db436d89b514f229dc52a839b944e17741a48da681ff4f145b59067162203fc57b838b041e07cc1e388f509d60e921a8c283020a01b444980f700122b3c56b8a2714f639241cd8b5316b22d7c02f83510c061b642ec918287370a0c07b8105126a2b3c5138c970012431c714839b172e2db45d286590c0616c443886650bb90e6e566828301ee431c082806d112600241cd8b71173616c432c931d28e10e6e7248935159e289c0368893133a21c452487f506a2144c56b8a7b0cb2180c4fc4283820a0a0ca9443299e0e2dfa141c28316a90ac645a87ca85072df43fa851300da23b4141910b1c7e0d8c1db8799060622d43e588e70d5e0ac43cd42838a261fd40828b81159e180c56b8a7b25fa38a4544806d001224e449a8e4927b610ac42d8871245a262c5f589ab05060ca4595815d0f560e6c589432996560ca457c428385062d020dac1b50e8d0ca656b8a7b13622b3c4f989f11c690a0e185840b123d09ce1b182b1076d041607b850f020905766f38574820b144c35986b101ee00445aa8b8116fa5b240828b7f10d61e746fd8c8d159e2b545448a9d152e57ec8c58d1f1c123b7c018848b13b228f44e8911b1b1e27fa082c00916ce2df407b8b5500221acc358806d04e60edc595910b159e325c4f98a9d02c205747048937168210ac217899513220c2c50f89851432205c46b844b095e04120aecb55076e442c56c897915ae29ec4d88acf13e6325c5448b2b00221acc358889310b621cc499922d17d605743d5913b16260e6c57c427380122d9c5be80f716aa01b41418b411c122d5442d832906ea543c1398af886531acc91689e30d6221cc5f58b55085a0044449910b159e2b5c56c8a8914f625e40ae87ab16260d540b28af9072e0ac60f984ea850700245be80f7060a102c1588283126e10ac67380f30f3e31ec35786412c390ac6036950f0f7a2532141c6b10d6621cc9168beb126600245b380f716aa0044036889322162b3c56b8ad9151229ec4bc815d0f321eac4a68b1282bb29246f382830b2e0572141c81724be1d1a139c6af2559081e139958f12b906c63468be280db01b40a6412ba98a1bdc20785ca80db06c407b82b100da5c6c095885b040e2d645938e7b06522cf446c958a840f03dc15881b100da04ac42d8b7b1cf638241948b40825720dc4938c7502561c8c401880105063b62036c4d3036203dc158800902a601b45a98b5916c22d6c8928b5d263a186c5938935023b38fc56a8a971a461c3435986b1126e078c15182f7142901b6269815301ee002434b83b70d3201b41038b6709062e8c598893511e61acc3588acf192e27cc301816115b225e456a8ab9126e347c2c9811c82c30584b1845938cd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x572070c7a7173644f46858b2f0f2a312c4a7818d01c10a0e5fe80090e520bcc603868d078200a213fc5b10cb25dfa139cbdb159e2a7458b8b1d1c0e4b649818ccd0d5a314a138cbe511aa091e2b391fe847300241828bfb1e9a16444b04221832a078a0e3cacf151220343ca81c6823b054c0048449168e2d345928b4910c20472104c52d074504e6633864f01f200e208dc11b021f0024202810f19361ba43e5411b80121014347868d17fa00a412a82e31b063072087c009080a24bc64d87710a5a14ac3fc94a7250a5e72073c5bd0235033646f94a709ae3752036c10f0012470c03680cd01ce00244a5833102fa0e1c61f8bdd2cd1033609c80e680db039c300800912961a4c0368209019a05f41c38a210e1215ecaad86250066011a066c0cd0d260884117d1f5162508260738601041203343498bef0443180413f84a91c410826349800912961e8c49341398c02002409c833083fb576c2108b7116de57dc59488f11a3a0bdc5678ad50d6a1adc9768a9d152e18b44c7919d0fe2091c9a74181969a2c945a58b49167e1e8438a8d1d0b622f4c97686b50d6e2b5417c8a97131e230c977410f94fa0022073c00914fa039a07bc7a7166a453482c937d114209c428a40e78012470c0738153021e03dc5c188f116563acc0a98b7d159e2a74004894b030216bc0d38b810d060b1a0c0cad5152e2b3c004902304e62eb45a58d230872298c1858bdd03ba25141c38fd082731e8c46240f781ce054c00486f5035623c45678a8916fa23e4a0d40e78012470c5be810f027203dc0c080091296039c0d38b2b0f4e08e44788acf045e0d4c64b8d57096208220c0c00912962cdc0c08d4b06de46f4767969f160903de00491c316fa039c08781a702722e0c3d382b9165623d432b8ecf159e08bc652910506a6099c11040e782721a0c073836303fa0a0c5988d4b06de07cc07b8afe850700244a580e70d0604e408781810f4e23c45678a9d16560c4411cc7a711e20a0c117418186c62cdc6a5836f03e62c1407bc00912961f0c22d8017118a08e442940e78272002419091c3174e2cc434188ed0012252c8898ba5126e381c21586ab030203dc1c280e7216a249c2a98370864300248e18b8311ea2b3c54e868305720c462d7830197020b1e70392d90d56260a15cc7a70272043c47a8009129608bc595828385061e9c004968f25da1c2c14b80f7163a2f74049838709490a0e3d3800911aa0bdc1398b4b080a4b144988b1d101647fa139c80d122108be5668b71108a2ca438793e5122108860398f9f23c107f68e18008834f16c45b34181a86e002209cc00903021bd2087c00914fa00247aa8693021e183c0a988f1159e2a240608ceb0611043e06680091eaa252c34994371706183c08780f71655043e38f82972ac636ec10c40f7a88e5d0c5a3946726f903360048693206901b6004894b0d2650dc7aa85bd127e29f48dd82911b8e328448a961080bf2dbc2a58b7080b742341ce8a2880a7016c19587391345007e181837f2c99002600480f700da014c066822f00be0adc10782b903fa007c0d386ad1c022d043918831126a24e442d842b021e09ca00fc1f50572224c54d830b074e19642d886ad218e392449c8221143a29dc88886db0db204e42289183003e20f4528977f089e1162110cc9722b2088202fc0f70012083c02f4221992e16c42ed84af1aae25a411042758cb2015a139c30b01522f22087c7231acd017e029800901ee01b4066822f076e23d43ed889316f6043c5a9805f00ad043e47a8e0111261f6c0878b66845f03dc004820f019a08bc07b82b9056e2a6c0668009045e07f42d880f705721964356830308165dfc5288a750bba2b0c03097cd03ad08be066806d00a620c43ed889301ee00241398b5316b2017c20d80571c7e23d43cc827516b61c8c11787610f82504c2ad8bbe84eb4c746fb8b5d29622c3a02bc6ad0b622b3c5668ad70bb2325c513947114f6015c2ed862f1c921dbc2428fea84e703dc004820f04ea033402987db00da224c0048b670a26380432c86ad0b62431c65d8e49126a09cc2278dbd0ade2ada087c6590d5a16c456685d9021d09d607b8009041e033403680530fb6224c00488f5159a431c5b385b104ea002406680f716ce0a0c199921e850703342d880f711ea0c0c03680531062102ca098657194a018419c8381145509d6356865928e2380413941b3aef22b3a087c27328e10336029806d01ee03340d9810f2bea06cc39188310f9229a469e87610f96359c1e481cd097a1d54295868f0fa224bc07f86210e661b0a087c7c7045d03360a68b5500da014c066842d03662d02066c06d00a606cc3ed889301ee1fd4289860305060b1c1db810f159e2b644f98a0712f20c0454c8e291e825e5c0668cfb03fe255c4c889d913c614dc1aa8b310d9a14e413a43018c06043c56c8979159e2d1c59285391c8a1e747cf8cfb27b6347c87c42c785061fd4289806d00a603dc180837306ea0c441b1830300a6186c3b5806d106224e43558e0910b630dc163868f0d1a248c014833703963b343cd4311836620c45868af30ca2009c29283110d5624f47d9888c86030c5430181b3106223d456c8979168238a47048f41019a5e5c67d86ab10b60b1c32b868f0d1a00a41338b7d04eb26444cf860311ea2b3c64b8a890f3a) (ReplayFast.packedGroup 6 0x1de03b83a7001200049c3837d0dea1054b6181c10136011419087cb01da164407f86ab043503b6004841506520eaa03bc00900021bd4181806d00ee50545a080e1801210e4bce407780121bd40d59387082a5b0c0e0809b00ee2d145798b490c12218473d87511016058203bc009087201dc11c409baa96551c22082f480032df4022809b00da00243d38001153207fc07095db1d6600444788e7b159e2b5454e8a97233a3d04666899512de2dfc4e78a45170227fc69140e193262b4a000c7a701360004036800901da04ac21c830b023a5e7400895db01c104aeba18b252c0e1c3c4068d4b23f904764768009070e1014531830b0f7e546438e8ec302ee07e4b43872b00161f2cb0e40ed8012027c5a0809b2bb61e9c036800908720c2cbce801101c308fc4788acf153a312c5c0409fa58a2d0204dcb7d000201b40048045013e026c54c820f01621e9c47880e116fe091459582f703c503865948ccd233a3d044ca8a3715aa2a5c5678bd916de378c49a8a71091a408a058c3870349027e03680010f4e0114033800901da10ac04d8a990162185c04f83210d1205fc6508c9a816300249cb81f3172a239415295672aae0a9cb8f824f092a3b44ab4409b80da01143d38b4100cf002422483a70872298c185811b2f3a004473d86ad0d7e096c25b88f110b621a4433886112722b5c50a8a7b025e04d401c86df0b1a2dfc26c858a808b01b45bd400180da002422480452b7603845cb8aff16622db4a6f807106de2b3c56a8c47192e27cc55c8001168e046c8898ba51c0e3dec66686b3142a338c033838916322774453881122861b2c8828dcf1bda16cc00340678012063496281528003537c56b89b1159e27cc1b7807100ce46747a082f7199a2fac4c88995242e38c44e2897d13520f8c0de8001013602c208dc009080a10e4531830b18823d34bce825b096e06c2070c06d008a56ec00487a711e22b3c64b89f3153a046c070811d1532065421c830b16ce5e7411f812b229a312c59a412b8f4e2b3c4f98a89045e325c00484491226071c2528b1d012638740db88d517ca4a84506411d80da011408d80e12b761e9c4788ad515722b3c004815d2bb61b040c68ccd25de04745a08ffd147a04cc206836f1605047603680452b761e9c478811b001203840ae8ad51572576c360818d2b5a4bbc6668acf023a3ff40958a3d026506360048385080a10e45318eff01e611d48328029057e1a346f788a082bb56ec3d388f1159e325c54492c5199a2d048ce8f4117d6264451e8133025608841b78b030bc21032095c7a711e23d04666919d17d628f456789f3192e04ac87a82b902ba2c0a099cb35050a1032095cb7114b239ec20640e1ab761e9c4788ad515722b3c54e89f315122e6c57e8b2f16d603841b7818c823701b402295bb0f4e23c456789f3192e2b34004811b153204cc0ca84050872298c1858c411e9a5e74095825b096e06c413f869a836303e407987d70f9600e45fe80290e5e20042c481b0832b08bcb038fed161a2bcc5928e3100e209c2095c06d2b76002453181950d5a04aa0cac0f3050504ae004843906161ca422489351272392442d882d15f604aa099c7a7045e2bf45978b6b162e01c40db80931c0623541238e2a8237002403680452b761e9c4788acd070a04cc08d824b03fe2b5454b8ccd042e2d048ce8f41132a273c110819506de0bdc580870d03c5065659993fd03c60654691422195ee0dbc594421780da01140048385026656ec3d388f1159a333408d8acf192e092c0ff89f3042e1acc08e919d132a273c139822105ee025c15c8b008443453c59993fd0442566215cc2f721ea01c490b83e3225909ce57b8b2916de376c15c411d823a2cfa10bd5bb0f4e23c46668acf192e092c4f98935127234748a78bd916823ff458082f700e23e7c89c8dcf1ada1fdc976411b80121014185811b04fe2d9a099c1ff2b761e9c4788ad5152e2b3c57e8b2f16d60dbc7cf81a5173242ec3868c8f2b32347468782a3027e4d3a022cb7d00da04cc1398045045e5d0c54c96071e9101165f7806d026609cc0228bdb159e2a7410b95ad0d822b8c3448300842f01b40998273008a03b42158777001101163d38b9b15fa44f46858b45165e0b8c899836f17b6085c4fb8acf206214fc022831187523dea139cbef026601b4afa831100da03b4099800904e607fc2248b4115f22f6c8ce8f410f4e2b3c54489f315aa2ae444c893516562fdc5bf8ddb17e23f72194c5bd0d1212ec29689150bf90c8644c8e7a854f239439488ed054d0c46099806d15fa2d145978a9906de019c5ed8acf13e6376c15c827317310ae65ed919d15aa2a5c5678a890f4e2fc43868c8f1a46343c8248435269e207ca0142738012092e1c281a4826701b400484050872298c185902d1dfe5e7415c813306c608bc6a690651da20984179867b10a613142fe413380da002421c830b2f3a08fc531902d05720b8c77f87a717b62b5455c831117b62b3c54e800908720c2cbce823f018204ccaed80c31896092ca1a413380da1724139800914c61124b0e870b0e5a1cac3eb82851e5a04cc8ff4311801210e42028385258a419423a95db1da20afc7a882f285c72e6c57e913d165e312c1b784f5153d0ae6185800914c610e42028c411e9a03bc7688c9b0bfa12ec007418da1ea)) (q (ReplayFast.packedGroup 6 0x181c03887412636098a03ec067045e017c98d807d174a2dc459a8b4b16061eac30381b705ee23dc6178e3080fb017c98d8067045e020457b8af115fe2bcc17b807c8103017c98d8b7d00ce08bc1988b2b0f564ad45678a89020a27cc38781b7051e1d243a38b3f102a0bdc6ed908f0101021e3b08e650ed101f62d881b70f561c3c2eb828e80bf01b402f830300120df403e80091292081c9bd893b217e157c350407d801210544a493b71fb2153a02fc00900da2524043807d080a10e4531830b01c2251402f838725663bfc1b090db08f606841738260810f00240368a0300fb57d4033c00900da170c036807d00120e141748949009e019c5cc87d51a66328445d8d7c80fb00241c282e90f7a021a033c06d009e019c03e4087801225240438d331941021e00489491281019e033806c80fb2decaf38e7a80db00040a6406780120ba43ea89491a6632847ba405f801210144b2405782ea110423e404f8012252449f88491a5e25746c84045a50a11ea003c60f0a11000603680090002001c02284150fa607649c386f513be01840e481d11096337c26087610f32013c0ce8b6709c2303c89e404f90961cdc1cf86f312b901165c1804f000201b404395f500da00040278087008a015c00380090aae1e5c4ae805f16ce2dfc5c0916b0235017e0048837127e1e5c02f87230e6e328420b841908ba149437b94bf29aa5b4cb55867b18cd017e41b8009021e2574346815c80af013c00380010b7a1a242e8404f800201b4004804f00ce2e7459b8b730d5a180c2d8865900ae017c58f974520de101418581b280bf3c8c49a405780da019c5ce804f16e619643018b37000e00043ed88370e46015c837805f163d019e0278007000201b403e8a9900ce0294004838721e6101418587bf01c205dc5528cd505e61d9c26386a080cf01f400080450d5a02d468e804500da2c6c6f587ad00cd02d639188370f6a33d473a8d3d110a131c25e8aa50a5e201a03ec00100da01f479184e080fb001c00088370e46017e00485570f9e005c5348761110612f4b43404f80da013c0bf8a670001013e027800100da20dc39184e110b6200c5528160809f00040768bd6800f2e0c000806d0012013c00388e9270e1bd41be85910392074402f87cb12ba3a4c329864f0b0239647d9955b00f9017e004804f000e4e1c2c88a6300021bd40e881c900c20df4474830300da017c05a8e7b10be296458e87ad181d02d6add8b9b15fa44f45b58b1709022d142d883770b6e329449a8ad50cc22ae440884571ef5017e0048415106e1c8c39b94bf217e1544350400780da000402f8a99000e2d04043c00914c60c2c07080f301f23354179895d0c861904126825100721f5c26a8a84800f01b402795bb00be08bc47a8acd1532001c00480a5080a0c2c04384810f5a09fc58840a5ae863cb45a2408780da013cadd805f045e23d456680070012101418580e1047e021c73d827f14b1021e036804f2b76017c11788f5159e2a7454c8007173644f409580871c0e189c40587ec80bf001c036804f2b76000400481ff1e4602d43cb80a5023a017c20f8b29166a2ccc59288f10e2a347456a81e30d661ac454b82fd2bf646749a7405f96820bdc02f812506de537c90b92ef159e0f8c1f283a9086a10cc4f98a9d1c62333487c90490322078c8778bac824b2c0c08d8b0080bf0bdc57b822116e22dbc210919925de017c68e8ad5086a10cc3588a97131657ec2dd934e823b56ec5cd849717322d1438a8d1d191e10d421995d91919046e38a81e2816b000400381ff00da013cadd80090f2e02940c081fd0b621b045cd8afd165e2e64899836f0a9502963e78009070a101421c8a630616038477f8d4d20ca3c5c13080b503d603ac05292c0800f01b402795bb00021cd441b8723024a046c08e822f15323fb447a8b25168a2bcc5868071159e2b543d68c9713e62ae48a181331bd621844ee818d0e6e195c2f191591c56121c003418d80120f6465084c7046504ce41b87b51cea34f425481ab223a1fea08ec72300121f3c69e81cd02390496000883700da013cadd8009089204941178a9911ea021c35689351c9224e468e885b105a19648cd412580021c8c41b80090f9e34f43b081cd098e12f42da80b50e6e047c0928a631a9a0f2496f841c82572bf4597920f16d5013e0008133009e0004095800882ff44f4270404f8002002441b872301da04cc0b08aa5009e315c3449098809f000441b872301da04cc0b08aa51006216c73d804e82c3132488f404f800204cc076822f00da2cbca2384e1168a216c027415d8e460f0429586c4810f01b4add8afd165e2dac5a280710b62021c1794133a592002420a834f125d04ae14f8b2a823b25742da873681db1c8c41b8cf080ef12743b8400197062df400480010dea01dc0d5806d00224df45c04077800203b403b8b7c81db002437a9387060610540368be121162ff464d80ed282a04740e28f3f0aa257aa08ed41519be07543978027100e1a84296409b813603feaad876c81db02740044077801200041be86f5270e1054036807701da0114b0c842b064203fc2c8811d280e4a7469283570d1e237405281510c9d0476a0a83032f0e2fcc518889d06ad03fe004841501161a2464d40ed86fa0c0c04d955b028652b4a99409b8e525054bd482952f0d) (ReplayFast.packedGroup 6 0x1eec2d58006822b045408b832e832340f433e418d88563ca20c3c02b173e59b20c0ce49230d05de72e881d17b62b3c6608919022e27bc36a97770cce05dc1fd89851d12431c4c8417797b62b5455c8acf15121e9c1648ac9115105b611f8618826716ac3dd92ce824b045c3a3915104ee465208ec7bb0c1e5bd4b7f80192aaa02dc7458ef2818b16ac4d3401b80360532058cbeb184234448ad405b8b62016a027c2a30e2d006e000801b2b9a2d9c5be801b018a0474027811b076d013e000807d0036031408e80b1041e013c47a87a7159e5d949278b60823b000459d8b2f2c1e2cda062cb67018a2df2089c2031822343c68892cb139a1c6488681e4818b006c08e86c7018a00040a99485009623cc5678ad519fe2a5c08981251cfa36d2092ccc120c62d845d792290e1a343c1a641138002054ca42804b11e62b3c5448ad5152e3e7c86a8bbd176604cc49a9599126e1c3468f8d0f086229cc08984f903fe0492062c01b023a031403e8b831cfa2d52062c11d018a0d8c12480d91fed03160008b3b00362cdc40e811d093239745ed8663159e2b545448cc1153a2ae456289190b9a2c941ec80c501ef05243e58c4104ba0a5444740c5966e03142e980f6805f10dc0178ce306d10476000801b023a57320b0c0012b9904ce000815311e62b3c5448ad5152e27cc86a8bbd176624dca2f893517e24fec09f85712776061a08ecb2b0036046c0588b7c82370d8c6a5836f11da0a5c3ad81f3034a1cb43959397037e10ac582978b126d02c6000811d1656006c5c3833117062f6c72e811b159e174c5898a8901620c2208ecb2b003623d4567807d009e00541c487a7012f4b145a6401b80360532029c3850265013e47a8acf192e27cc6609063023a2354029401b96ce2df4027820f00fa025c0278b2b076e352c1b1813316f619b45bf879d1bf643ec5678ad50bb2006c54b8829199e3a6a0aac66d06360c5c4bb8be482670e6414b409796ce000402788931656025c5d595c7172e12ac8858603168e2b3c56b8dd11982440c53d8b5b123618f448b83d907ee1f6c40593070a8650bc0994097809e083c000804f012e23d45678cc1165601f45aa97671b85025e0278b2b02da083c4498001089223d45678ad7192e33044f98a7b012e418c9d7815500a604743ce8b992cb62fa49b785d9222248048db807120261b8208ec11d11e9055600088f5159e33049d79063192e235446b82f905f605548f0879d2cb6176a04bc00111ea2b5c53d8ad5152e2b3c4f98a8917662e843ce870d1f3e4fec0b08097145253e435981350bb242a4689866f130905863ce816082db013c107804f165623d45678c97198227cc0b6807d002a418c0bb805391a61c4c0294177800233045149767168216c448b863d101621ec61240538e2229ac029416d809e23d45678cc1192e2cac46b82f705f20bec0b6817720c64ebc8f085db02ff0004bb3417780024b145a8416d96563f7c0b0c00111ea2b3c46b88d502aa2e1a027c04f029905565448c9719823e7c5149063275e0ee2027c04f16cd04ce1448c4281f70fe466281150481017e0798f530511013e5be8b2b00be04cc027807d0bd603ea099c04b1a96473c52b411d959e3e7c08e40fb8c3a16ac4798acf15aa33fc6608a9720c6046c5bf870d2452343c1a68b551626254c0be966d2e7603ea092c0010e1a2c8c6d285f080bf2cac027833100fa17ac5e788f1159e33048318c9721f63e7c08e88d311aa1c34535873b00be2c0208ec8f1159e33048318a8921f643444c290a925da0bec8f0928b26e903b64a991d305d259b44058f5310b654140b68a0081d303b4478404f829a2d9c0008b2b01d2013c5c38b7d023652c4589411b8f5606dc33c8acf151233044f98f9f20c64ebc9158e15130a478418c410f91da21ec39487bb1f862ac426b81f9054a1f2c9ac404f809e2cac0008b81170e2df4b64881323fe038458940ed863e2b3a074c04b00da352a070c38b0012036202fc05f13090116201804480bf23d456789f3192e01c496190a90bbe1fdc02f404f809e05340708b2b0662092447a8acf296201f400a82dd19fe21ec39488ed0f763f0c55885c109ae07e434f82a501460d6c21584452ec22cf2070cb2b0662092447a8acf198201f405ad177014b2fd45aa407d80022e1a027c04f029901b64a982e9070a015c1e5406781f22e3c8938bb0809f0cc402794b1045e006443d872912a623b43dd85ab0b5a3f0c55894fb0b82233c463955b09ae07740fc869f057e202c7a982a5099a03a405181750a1205541ad86e30d7a1194096806100ce01f49c88b6d00da2c4203ec00117562c8c036c7ab036e320c95a406780022cec9c88b28809f00041988009045e2cac0278b6d16222dc413e8b77102623ba027c001001208bc198804f17722e9458e84a522ee23bc46a8092809f00240278b7d06621c3c4778b1280bf01f43ae82f905f64782027c0010b561eec4a98331101645dc30896eb11a22eac2148b2300720b9c14786bd02ea2ec4a3440098f76254c17481f3052e0e14b3680570f0e023a000c05f001229f40a6805f009e36a4000404f829a013c0008cc70011013e036800900be470c0a68067009d02063db870880fb181c038874080cf019c02f81f70011019e02f8067045e01f458c8b1d16162c44577870f0b62))) (q (q (ReplayFast.packedGroup 6 0xfc5a38259294e555c021880b17ea395448c8b5b2d5e14d4067403f80021ca4363815b11e62b3c6608a8d1512224ca23881d1cba042448c96af0a6a15049158c89161a216c01f94a7019f312442c852b250a54ba05ac00102b623cc5678cc1151a2a24449801b0b9256d47ce863d07f25abcad2854519124e3488940a9803a2cac00d85c9016a01f40548b7d1cfa207472e8bdb0cba2b3c5ac8cc1258a48d2054c15b11e62b3c6608f45151a02a44798ad714f62b3c0638b97182219743568e7b0402308444b863881535ddc05440cda58a2d2a063c8230cce395205ac01b0b922cac00e86c700fa2df4054c7a711e62b3c6608a8d1e8a2b5455c8a8913de39f440e8e5d0cce2634608898913d2292c51785951dd2456c45481b7059d007600e8b82812f216c690409384b2010e603907a803b00040498043003a2cac00d807d012e08a42de801111ea2b3c00a80c7016a1ca443d80cd0152202c7a98f670d161dc407983d9208d02a6073887b0e5216f43088c1901522814345864f2dee3e4205ac01111ea2b3c66080b4818f00445a28b3d135a033a04bc09700361ef430785ab2f2619fc2de88ed03e652c415280c72aaa4ab44878218818f1af4bd98700812f006ca5887bd0c1e16acbc985bd0cfe0964aaa88ed186a1f5c12940938002010c00e8b2b0036024c5d58ba716322d6cb1780c717ea3d9c5728aeb0c0227d467f897911e61e6408780110b7a16acbc98149294e19fc2de88ed0202025a087cb5b168e5b7c8c9820d1bad031e0008bab018e08a408740c78002031c5d5409397060004021801b003a2cac2e48093045201f4020810f901645dc394887b0f76032e401970d11920aa417540938036024c06380ca821323cc72a8acf151233045fa906312322c3c91596ae819719fc2de87bb0b56183cbc9871f012e043c47680cb020331e407c87d72aaa1cb46f240cba4e624645728cff0ca9031e4059177018b1ca443d88030f7616ac06288cb055e520a049c001003619fc2de8b2b08522c8c6d28b6511e6040456780c7043e431445588d5279e0f642548093019601847a985ff01e604b4376864e818f2cac00d867f0002202c21488f3159e2a245b281011b4a006c18580c6819721ec6038c3725762814486822a818f00044768429012e12a43a4870b279e21ec052c1331005025e3dd860f0b565e4c00385ff0032032c45a80688087010c00e8b2b014a031c0298011012e23d2063c0010086014c5de40a5821202940638097959e005404b4109803619fc0c340a58002006c33f810880872df4000801d16561dac00d85c9008602941c48bbd2e8a2c7c5ce88f3036e2b3c56a8a89198225d42269063022a3d1c14c8bb5130a26245558a2f0afe2644358893510b630944058ee8814b010c54c801d1656006c2e4807d014a010208ad36f24562c5a020cfdf002223d45678cc11232245c08b906315122c4c0db922b00810296405917710f630945a040438036007433f811d0002006c00e867f0d8e16f459585c907122ef4ba28b1f11e606dc5678a89198227cc18e906324562ed401f880b122e04548ca403f984a4aecaab86bd027100765be80a511ea00445c186c7033a029447a860100fa00fc0ff8b2b003617245aa83f103422fd45728a8b13ea010c00e80cfa9622e0200ecbf5218e0fc457289f515d625e45738aa10e1e058c4dd89e302be502400e851102d231143f780ab10e621c464992c305a2033c92541a180fa068401f419d814a23d401f8011018e006c4a982e92cda474c0c3885b2aaa44ac49b81751d31029603e803f16562b3c0ce8b83198202940d0d4b122ed067603e8b2b159e005401f8053012d064656b8a7b159e3304789865d101630520c0c0b3007104260c38bbc807f2df4595801b007e01f47ef81088087099c0dc92ab20f2119c03080430e95057e4f18a5d130a50240af860a82c7431c0d9410d802223d2084c76b0b9223cc72a8acf0cae19746608bf501fa2c5c587811d163d03f672a866911e62b3c54486671982418c4c48a2f131a27a44e88bf515aa25d40ce4041931228bc774403f9656006c2e481a1007e3f7c41388290ed623cc5678cff198227cc51380151e8a30444c289b300820fc48a590c7085e2fac35a89350ade2c4c0db8e1d064e0d2446b8636808320a441388f3159e33047a28989145e26344f489d115aa25d4544819d161d00fe00081a11656006c2e48bbd08522c8c6d28b6511e604045678ad515ae2b641d38a8913e6289c4ba8a7b12f2431c01f80fd037a01040b181150d5a060201fc01d0a8e152429e874926aa234c3898711200a18d44db803f12cd03f600088ed16ca2c8c214880b04ce205c9bc92a903b62ee421581dd01fa1ca443d92d526a20c3a020c8f3218e2b644bc8acf144e27cc5448191037a0fbc9828e1d064e1d240208109021a235c17c8c9508aa18c4242842f0d6a2fb20ded0c7212a26140d9d22d1cfe26720c8c115032106867ef81a0836320a44798acf19823d14413898d13d2262451789d115aa25d4544819c834311244058b2b0ed6006c2e488f3159e2b545448cc112ea01f47a288131052209c00a898d131227444f48a17155e28bc0ce81a1162e1ab465d857f19dd06860ca8b1e833b06dc14c82d30426079c0028713060d06564a987bb023a16ac8b19078800f) (ReplayFast.packedGroup 6 0x150c2a386d90bb61aac2d785b10451021e5bd8893043600fc0438735041e084c11fc07d11ea2b5c53d8acf1982325c10d8735112619b45f485d91236444413d823f16662c9c9d88d1f1dba2644983899f0a8e4f7c2ed85e302ca543211fcacf198249645aa421391ea2b644bc8acf13e63304594815916de2d4c10995b31e8e333c1f889ad1a3e4f6c3388991260e267c8d1827902ca50b211cc159002a2cfa043c08716f508c6391882f087208c2043c03f010e2d9c10788f5159e2b5c53d8cc10436224c21c823300fa19b45f4891b04f62cac5c083d907f20d947dc802102ae0d2a119c43911261f6c391882f04ea08c60c0805f10b6558447d89350a4a1f2c061418180be23ec4018801183230dc12d852b08060602114c05f074614b429594a71799021e01f8b411656021c03e419fa092462a043c015159e083c47a403f829a067c01f821b002223d45678cc116f600448438b5500fa4f6c114889309921f1c0434229966626b45d64087999e347c4c88aa3010e26b459540878e6a2cd49248bf50ce2202c4158267010d067e03e821b007e2a64224801111ea2d0456a8a9709921f1c247819f04432e645cd8905162d067e3e384c908920c2c21c807b0f8a08cc0cf8a46833b08840ce420d91e6242c56a407b8d5a19744b88cba807f2cac00888f5159e00fc10d807d16aa330400a8bf51682202c18583950992064473884f1115a24d449c885b08560b7c1068f1700f63bea086cb27165e057c592927313b65d7201fcb2b007e01f2034d14109c100fe174844904361f24086822908720c2c1188069002213246af889b11ea1f140e688ad007d08ce69a8d6710a203ccab04069861610e41c287c90ad229a426180ef2d0e01a49b596930ec2003c265875484631f24391882f091e29a426184cb0eaa003cab0403f861624e47249069105a00fc32b89af120d08a65a0810d802a2b3c0864221a3163c1c1ee8dd8843f10e4725421b80560532000c0011775086600086a6842f0004480407b800201ea109c0010719083600089e4840f0004aa14201800245ea0fec00129a507de00086f883cf00046da41e5800248220efc00125f5076e0008c68838f000486141bf80025d920dec0012c0106e6000973c836f0004b2d41b3800235920d8c0012365068600082da833b00045dc4195800208c20c8c0010451061e0008b6482bf000459d415b80022c220acc00116ed04de0008bbc826b00045d9413380022e82096c0010d5104760008426822b000421241118002213a087c0011645042e0008bab1e262e5a084c5bd0cfe1932055c48901565592080c8f3126a39545678627195100ae0158b7c807f1ab40c8402b803a058403e803f00562caa076c8270ce23952015c79d11e62b3c3868a891982035c56a8a97005648a46878b7b1e8e08ec359813501d903f63438833068103b656b8a7b112600448db86de81871aac1d140b58a560e8a015c01d02c201f4015801b016a00fc3ce88f3159e224c0ff86c70b92030c2de867f00622c9c00a831d167a2d7c073c25900be193c32986ab0d7614b449c8039294e0f32018c79d11e62b5454b93fb159e48a43868a891982035c56c8979006204d421893bd02160d52018c79d0e1a343c9fd823b00620fd44f481111989030e3ce88f315aa2a5c38693fb159e48a45448cc101ae025c5aa40b5807e1e7405a802b018601f206bc829123209dc3a340cf8f3a23cc56a8a97159e03341f5901c819b330472d879d0e1a343c9148e9b20924a92061c0ed11e502d603e86c70036172401f879d11e62b3c3ce8b2b063a2e0201fc01d16fd00ae000801d00fa00fc59595cd003a5474567950115b225e456a8a97003600ac5bf8cc120c62c4c0db80b50c263d2c11d8b5502b22be205ac9f319822a240db80d716a902a64a99505118e23242d18e8a80572c4ca8e8acf2a022b540158a97151206dc81784a9245233048318a270b9202a47a2823b130a262435b8a33145e24e41bd909b026e428c31b40a98cfe16f4140402b8892224c00a85c916362d2401581b101f9025e25a898500830fd480e402b92a616f433f8259262200ac35d93b9007100fe03e801d0d8e006c2e4803f22ee3acca80951d23fe2b3c18e8b1c807f45dc00e950116662cd4585947711e6566449a80c3159e07840ef8a8919822a74a7a8a831232311449b83a9148500ee30787bb0b5604740ca907905220a2c467955502ea2f2a00ecb7d00362cac00e80a900fa00fc01d804117b62b3c56a8cc11572207448c83f9151a1e9c73e872903fe1f0c5bd936f131a27a416a8097114101062e48b7d1cfa39745ed80b50ce22b3c3398cc1002a2a346668021148a1034020403b96fa000405480cd0e521b1c01f81ff00fa00744498b2b0036172473e87a7103a39745ed8acf15aa2a246608ab9151a246409283f92d5e569429a854522b622a43a6885b10d2219c15f82d5035631244f1852d0a5626448fb812f007600e461c82bd087e49ca066c01b0b922cac00e807d007e1b1c5be80b59cfa1e9c5ed8acf002a0c74020c0cd16bd00fe5be803f1656007403e881d00361724020403f800201f400d80a90b7a00744498b2b0b921b1c33f80b50e5200fc29685270c9a194c35e955700722004404954304b6509a01fc0010e521b1c0ad88f3159e33045468893288e)) (q (ReplayFast.packedGroup 6 0x49947048aeb10b651dc4bc882f2532114a01ecb41026602ac0978045007e02a493986c70436224c279804d007a005450e82f724e62dbc5ae97390536198c42b8e090fca36e201ec0a905ee5e5c3b7898b14c2182c331926509222b9401e8ae882672cac055803f04362d04279807d015218041f382f702ea254c2d596ff0e0e195c1988151092201841c380d4820f21443e487550e464692055c14d00fa2cac01f821b09e61f1c2d580450d8e02ac0af8b41009a041a055c4f30f8e01ac0558a570d5618945c085892cda3c1c49c850d03322d2203bc8f31caa331456a83eb152e5e5c372403daf2e00f44ca404d814e181c03b403d949e26a41f382f7007a182c02688570e3230aa083c21b02b22d049398b55143a041c216924b105e541494c40ab86622d04054807c80ef005450e82f716a62bdc21680aa808b01140a6406791da54d2022c21b008a00fc099821300ee03e435e80350436019c2d5830d066223d45678cc1037a195c3408685176201f448d885107b23ad43e583a3039a006406280c90a6107363d882e5039a21b47588768837b03e435e87b10e4209641e288dd0f96128c6b3821d105e070c0624077842655543d887210b5606f41188076837b23742d6823e80ef16acaaa87b10e4201dc00c80c91ace06f47f1802901e61dc4119864e80ef5554120803903e244fc4178851108601da120d4f70d76149c0f6822a8427084c0b980f90d7a16ac30e85c50e02529c1898bb0847f237437887ca84633f8c5d84213aaaa1ec439085ab0c3a1714118821311ba359c7f181bd176200a441d877104671aec29842138e4216b41094231aaaa0ad2033c231087a0c2c033423192a61ec4aaa823102f608ca118c9530f625554118823390a2231c46485a9226108c64a9868508062e2c5b142138f621c844238a22832723d40c3c159159d041e5a08015143a2d545c0842d23261154704887319f60afc083885b26b655ba022c045029905a626384bd2a3e558410f80f32ed21f5a09cccc1153a245c3f48657130501165958095007e086c022813916fe01f4363889316ce2d540b488f5033a18040c3833082d30fc45678ad515b233fc6608a9d152e25e49d78bf51b86347c8f98549170221ac7878f070dca5c2c74f8a2d131a25b43d289cf13ae27a44df819302d250220c3c5ab0f8e03d486080170d76161c93b883b152200a209cc13916fd057647d87ca827300fc10d8187008a025403e882f0e4608340ae81390339083643f9204827320bc61380390d7a04e20cec8f30f4a2c4a0aec7c70b5620bc613952700721af407a833111ea04e602f8acf19fe33045aa97611b8610ac32b88fb0f9604e207ac5ab01e901165bf821b007e061c0ae8045033a025419883a70892092c47a419d92a6295c0be96f50d761af45d882d9007106065888b710f4a08320aec723105e017c6139285030223eca8287cb04b21a040ae8bb0808b1f843e480452a3e1a144288b90830f04cc0a6415f91ea057c5674133812a00fc10d85ab0f8e04cc03e8b2b24e6086c5a08015143a2b3c47a860106622d542168e291c12114c355885b057e20ecaa7413380fa086c099815f9656056600a8b408267254c2d58acf11ea0cc452b96f50d561a145d8893510a2216c50d410d967a2d243028b0c815300546514095807e13cc10d404585d21f844a9951f012a21440bd8b8b008901ce4a98b8b2ab611f2035c82f015100fe0a68b7b033a00fc449810d02661ab4109815f030e05648858603188e19645678ad70bb201cc0358a2714f6369c700911101ca26d41b642138ed6197400888f5159e084c6608dc31655043603e803f0266083c47a810d033a064410d87b10e422cac5678cc12b66202c11882330cda3ef44d68b52846737445aa423190f6032a086c133033a00fc03e820f11ea2b3c086821b041e23d45678cc10f621c84690830b266a05fcaaa8ed3123603e492e410d99825d74086866d047106760ce8b7a84433a7c9b68984833b01f4224803f0ed6224c099819d041e084c47a419d807e0674099821b041e23d45678cc10f621c84476830b087205fc48d83d918860f3c07c85f72aaa20d401c944909b61f5a0cec19d2be9084e32e8ad714f633fc35689351c9217648888dbd130e1f8a0dec265154a438a0cec03f0f2e086a099c21b061a00fe01f814c810f333c22482310b621ab412189391c9229d471e8a14807f2dec449821b0e6a00fc0438133033a180c11f419d965205645b58b6f16a6084c58883f10c0a1e945678ad9198a33044bc86730ce21b2436b95b31e0e4f8498341338892021c54c803f0436224c123819d17322cbc0998b45162e1e944798acf15aa2a5c110820f0462198c2d88e2b063d067601f80871532091c224821b0c0623d456a8a97048206f409a810f199e1e940ce8603046623d2120c03f010e2a64123860311ea112410d873511262fa41248b2b159e3304336891b07b209ec3018c9715ae29ec39a8f4704822dfc224824b95aa2a5c58989051701092630188f5159e3304336891b17d209ec56b8a7b2222176464b8ad5152e25d454c8b0d2e222c943d289051e8e4c1c2a393df0bb6178c4698071064a4b3485042478892086c0ac8b6b16de2cfc58887a511e62b5454b890516e2083c122c44900f608c2043c0870299090644987db260e) (q (ReplayFast.packedGroup 6 0xbc0298079159e2b5456c8cc1152e25e45468dc317ea15245bf80fb87e247cc74488610f42025c07d9195059a1d62017c01b002a02f4a23804b005602bc3638b5d16c200bc26740fb812e465407d88d505f20e3c687934e817b02bc00a804b0056006c03440af829a01f4595809f80362e0c00a83b7002223d45678cc1151a2dec5aa8f471d124f6c09540958d021c8c41c8525184e30a2043c68110721b4a038c6ab027101566e985e4802b00540a64047866223d404a8acf07ce047402a8af2802b01f400a8b2a807b1aec2cf8c1a802b011c00a401d886a4a9200acb2b027600f400e8015061a016200ac159027602f402980150d8e1124198801b18da2b5c4d88acf1982511c57c849f16ce02a403890fb137a027c0b58087015e24dc09e8c208277006c0ac813b002a05f405e8c6d159e33040aa87bf07b249945b34155803659a209dc01b02b200f400a9669070e23b40be8ce50c461efc38e951f03f21a04b4387cb0a4d046e857802c817b00f4186801c813f26f44798ad7136205ac49a8939015e04ec6104015802a01f2027cf1302a900565958015008f006c08d803c802b2cac01e801b003a004447a8acf002a027c0b48481008e0064186804f017905a6023803d0036007400888f5159e005404f8019089201ec05e40bf8e42290205ec721061a1ed40c382a102d245a2023c01b007a065400e801111ea05641c388ed0f6a061c185843919ca188ca5688b52d0e011c25e80bf017a5d5c87e4159807a1e5c00e4155a6d22daa09fca8d1e8e04ae6668beb20863042041c9ef018e304a01ec07d1656020c01e801b02c2352c47f8bce81072cac0418b7e81a309545d8408381060e9c029803d0d8e1124068802f97be2b3c6608f450f42031c5468ad5157200ba068c053010600ac01e8bdf191e218449a8acf19820e9c3638449099e2d9c054808680ab16c402a402f930a284401740a9951a488c9d78c10810f04fc5098a6f0d7210da041cb2b00a62dfc0c38bde805f1e844308c8f126a1adc017407995ba2f7c58d406d84b22ffc01c40698c1e11a2031c60108d2126a01ec03d00f9013e5b58663025500f6595803d179e014c5bd803d05de006c47a9619159e3304546844901523d1c5bf88f5199a2b5454b8ab90f42218468e82150d66304450a8a35009d00f603e803d20022dec595801111ea2b3c6608f47014e112401e8053151a2dfc47a8ccd15ae29ec56a8a97157215b44308d1d042a1acc58991850042078451c871680a7006c5c1404d968e39cc5a2403d96562dec03e804d007a00440418b6700a62dfc008801b17a62e0a029c1550cda006c5678c9719822e0c5bf891b03c60c8ca14404d8036058201ec01b007a2f5403e403d843601f400d803d002223d4b0c8ad714f62b5454b8acf19820e9c39184490f9e05c45b393af16f619b40268b83105a216c54692230546304451a8b7f22221e8438b404d97d219b440589a112e500f63e78171041e064a00dc03d009a1dac00d805303ea0adc4818f9706ce216caaa82c505e2075cab384452e59014e01e801b009a14cc3ad8ff68037014c026803d00da2c4c00d91f506d607d200dc04d00a601b44a980790076006a029c03d00a60edc0a64053829a00f402680531a9608bc476836315322c94185871d2a3207e4b43872b0f5d014e3cb8052809b0534595804d007a0dbc6a5804b15f2254c17490bd0b1e05f4aad80630b461f2400d86132e761c248959612809b0534595803d06de2be403e803d1a9613dc1db896b03d605d42ab808704c2077400b83950f920ba4008836311260344185843916ce15a40ac804d14ee05e40344159879e1bbca8f80f918d61f5a068cb7f02b22a4c5bd8ccf16825e5c7a08995146e2e045b387151a0a3c1c246906c810f01f46a5839516fe352c3e4801101a20e9c5b3818d0cc6021c5bd418d82d2123a068c82f0e46352c4b581eb0f920ba481480170aae004488b8b41002a29dc0688b7b02f31ab432e8c1481a3315c1e480290a5a5a1c0684175807a352c1b783b700362be43ea817082bf0334099c3eb254d04be417975281a733048208f41047502566518cc124ca047202ec65d16d50116428832c807b0254022803d00b3069c0a6807d16562be45b380558cc638ba01fc7211a424cd41c58ed31e4100f60228095007e00f4070821b0c3a16ac2e282a511da1ec439088e70b8e015402c805d21022f0c0b980d301aa13943c9878d0686216c665411d84722ca2075c0eb07a101e64a9817d070e564c03c80350882028402b847904de0b9c0938623023901e647687b10e42555401c86292892168c0fc84db118e5a1c428807904dd00f601e814c81eb1c545678cc1153a245c3f486271e0d00f601e8045007e086c595807d16fe13cc5aa80f516ce42cc661819c81eb13cc03586631ba20cc43e385ab0c3a03d486080170716161c93b92c7005205e460440b38a8e0fcc98340ab8f4a2bba026cc9704d2498a01ec07d007e086c01e8045009a2dfc01f843d04362ce40ba87c712a601ac0ce8acf198249949b483d9101611ec49682e70556310405981d3097a1da2035c4f316cd01365bf87c700d611241d3804d04960672026c9530fc2474c174966d2a3e214442d818d126d00f60a6807d168204cc022803f24e600f4593842d043616ac3e384f31652) (ReplayFast.packedGroup 6 0x431c68f809713161e0c2a389b9165a039202dcb3d16a62c3c0f285b10f4a331472a88f307d20fac5678cff260e1e0c3b7801d2f2e038c1d6805b1329071e843808083272dbc3038b00810f021c5bf411d80261e643d287a10b322c7a043c175010e0472097d6510e0904768848b82810f2dfc08e87a50f32072c0c981750102021c0e98013010e073c1bf86e72466518c97a81c70ed20cc41ec859112e6195c63c411d839605d4040808703961b1c08e4087802616ac3e38723105e021c247813111721d8c25e802903925f243e58c010e6600e4157812e83a72c3c58681cd83d2382208ec17501021cd44798ad5152e4a1c08e87151bb2462c687829c823b5b6c5a5811d16bd072e0ba8191032602040cf8013002223d45678cc104be5cdc405885b10d62e043918d510f8e032a0c9c193099e02020e1c42d0239064e0ba8193033f2d245ae97390da22e620c9c08102ea5cdc4359087170105d603e819302ea2d040cf88f316fe1e845c1419f8daa2e0a0aac681004a05520c9c013032605d4040837d099e067c012802308261a145f083b32d8e2f04be487cb037b06f42968914837b56b4355864e833f004c04081750326067c78d41558e46055429281bd23a253520dec0350d764ecc1e241b5842e4e2a0cfc681099e021c2d295db033e202c2a98cc900260f1460d8591066248741d9419f8026169426380870d02133c99280132b5a1aac60d833111ea2b3c660819f07660f6410b8918833f1f2c2c8864e8333004c0e7926c832705d4224801111ea33fc0c984e1009642ea0c9c01302ea06545a0808106fa048478d818d0e4647440aa852510024c9499196d31f6a156cb1a83c4831b00445bf8b830d9e2d3c5cd41878026132c2de86870bfa405c2fa8d35264a13ec28396e282eb02040ba817b802616e41be8b8d0f8e057400c817b004a104c1129149097a556c26a850282f7004c5c6815d00321f1c2dc895310a23c6c4968b57098e0b84281848f112105e6009895306060df42dc8fd910a23c6c2658691045a4c942fe8561202e5b8c28d87672ab60cd423c901508ed05d60b88013171a05220b8c01306060df47ec8f1b099621440ae8e710b4e1d3a0b5c01312a60df4012817b0d0a45245c5955a827f04fc0a441698026055478d41498f8e057415080191392004c0ae80190f8e0df462c8f1b2be6089439284bd0a1251140a4876082bb004c1be87c70606076455e413f80260df418185bd027d05666818b1e8243004c1be83030046104c09092332f750556013872323a21494a5f4149917e050a025c015009504fe7ec88511e361a1c4e3413d8c0e2bca09dc8612731020603e808116f9047664788f31ac62b3c56c8139198225e49c7918b019f4de42a4930681032dfc040879d11e61c3456a8a972ba22b3c5448cc101ae2b644bc8b41019e034c08e4139885a4ef208ecb5516f60f8421691f311110206040807c8213004c307885c810302045be409f8c1e088a040cb7f168204240b080130f3a23cc5678cc115121c3406b8ad5152e034c5bd9229019e027c8bb837d0152254c2dc82e904d62d9c04089991626004c566870d0f3a2b3c9148a891982035c4c281b504790206300808082131e744798acf1512033c914870d1982035c56a8a9701a6027c8bb85bd16f619fc07d8161002645dc2de867f17fe0df4054914905c2149401c86bd021103ee215955b12721aac63340bd802a4994459926280df181c2d8866324c62704032806e8153004c2dc895306fa015c40591772a0a233204fc79d11e62b3c544870d1982035c5668e55123253d41f596af095e26142e6897a8127571cb3d407b97323cec5f340598026072c0e09079190d012e32e89e6808f2d1403d860915e500be02380132a023304181837d007e45dc759863d005e24645d18b97174a0fac1f48d0f0ce2067a01fc013060600fa023c01306062cf45a48b0d120a2d2c01fd15f1f5a5b8c751402f8026330454496a3175a2e6c06b80d280572d745ad8b3d16b22bd43ce940b159e2b546608a970037396c0694015862a004e0a68b2b00fa006c00980bd1706005402580930f32011c24f802b005e00fc02c40478036004c05e8b8301261eb400a804b005e011c0c580fa812704e41f88015009623cc6628acf15b219a46608979151a47cc029ce890105004e009809300a61eb4589401380260c2c0498799017a00bc4768139002a012c015872100363bf40f99335007e3b4c1b08331123a37441eb86570bee0aec2c287fd0789004e04980bd002a00bc00d80530f5a03ec0c580150025024e05e811d002a012c00d88f3159e330409c80532a562a341f88cc517ea15244058ad912f22b5455c865719fe00ac017914b23e63a24215813f027602a41a68c211a22027c10b910d01262c4c0e187ca82772dc45b58043012603e40ae411d802a012c0c388f281f7006cbe540bd802a012c015830d005d02be0608148805f053403e8015076e00bc0299705023a014c05786c716fe2b3c6608a8d15b225e456a8a97157227cc67f88610f42323c49a813907e2370c5fa8d1f0a9203ec9d880a9069a321405e4139802a2d5208ec01b002a107c5998b27166e453c59488f30596323c2178acf15aa330455c8a9724464ec408940bd9a1e443430f8466805f01f459585c9015e1b1c00a804b017a))))) (q (q (q (ReplayFast.packedGroup 6 0x13a064c66302e9011e02d8007007a044439480f510160a5c1c488f31caa198c0ba80c9008d03d601e800700b603d40098173022103d6009805b01ea05ce3da830300260df409ec2b11d2503d60098007007a081c02d872901ea202c476837d052e0e244798e55159e195c660891907b2026c0e197870f960cfc99e89152ad614ac30a409b80260df4181809b066d03d6009803d000e016c18685bd0fba044201ec00700b600f409e80f5066223d45678c97198205cc0ba85b10cc618f455985da82eb074c59f41738026016c1be81730026016c003813d01ea00f419888f5159e33041be830322ee18f47ce83d902ea072c5c183e9022e23d45678a9d1702078e42f8e071ef60ea429d41758f8605d20f0c63d1f3a2d04ae381bf1f7a0c4491740f5827a00f402d830d22ee004c476830306fa3f640e180ef11ce1cac30680b907424e5cab183d90822117407a80111ecd077659f946126d1075e67f804b168a1b545ce41d580261f2c0e092f4827b004c02d8729007a0df414b80470662054409e81738f6a2a0473a413d800e23d41c4813c82a3004c1be830311da301caad86150d3a52b495981f900721f2c05181510411011e009805b0e520a5c00c837d11da001c224830d071223cc01f80470123183c0b981c302123a8c83c86912dc617cc20895f309ae140437d86fd0121070e47682c082e7004c307830d06fa0c0c45a81091d465b8c2f984d70a09011e67f8011008e1b540258b9c807f16f401f403d8026001c02d8393013a23b418186af1d8603fc064817303860e248bb803d11e6395456786630396074e36a8b728387004c3da8e751b5a1d8a01ec01300b60e4c18180ff000e032404e838922ee395432b803d0ef505ce01b805b11da001caab869f18da54443cc8c07027b2e0c06a8e550cc61b5459f40d58daa5182064c01307260c0c07f84d911da3b0c04e830d27f221341c483d908224f1c2e780e48067038401940a580261c8472b403391ea2b3c64b8cc10bb62ab2004c01320f230b401440078026002409e85ab00b61eec476819d000e0354198801911ea2b3c64b8cc1014a1c843bc8e571ace03245c985ad005214c401982eb02e6069c0708917101633f446584a910b6176cb14417397621af43ef40a58012016c09e800701aa0cc447a8acf19820294094d17711ea03165678cc103850296003819d11da1ca443d80c501c2245c40580a481c3198c5b340c5802623b43dd8ab103f21ca45c9907109ae028c0ce83030f961af43ec80c50c9e5a4c0948f5281ab004c02d830311da04f43dd86af0c3a0e045c988b502e64b8c050842b01aa337c26b8cb11f45001e009819d060623b42d587bb0c1e038400c800722da02dc0e690790bd217ccb59946511ce1e1c46541cd8026183c18188ed0b561eec084872d03f21bc4bd988650e021184532419d802607cc1bf84ea81c3004c18683030f7603840ce41b18f7655548c48ef303620b84173802900721574bab4009827a016c004803b9146004a004c953001200ec09c833102e245dc7b383d900261eec181837d116a04e44768bf3066e1854bc386108397004c5a58b0d168e1eacb5141c79986013a09ec013027a064402d87bb11da071c00888f5159e330412f880b0396318c390801f19fa395ca3584df2e6e216ca2441cb8f761ca443d94b10b8223247c282ea838f04f40c8805b061a004447a8acf1982067c8bb81c396824e3c5aa419f802623b43dd872910f652c455890710b8207e426b955301de5b8c27384df0bf506760448381116a2b2a09ec05b027a004c1818139066223d45678cc10326389c0a44193802605c409c82a10f760c0c1be88b511da45dc48c83d902ea006405b84ac82eb2bb4009417180261eec181837d116a23b439490710b5a2e4c26b80a30c29050e57e8df315ed04f602d8013061a1eec008813d07b231647b385a7101645dc43d846c827b004c09c87bb06060df445a88ed061a2bb405c8c7d0b5a075414381428273004c18186af0f5d0436009837f0db903d634885a50c1e037c97f86fe81cb23cc6618f9c81c7004c26480890c2e1f9c2ff80ef045a44ac046407f8b6201fa067c0e916e501368e4804d0cba2e745ac9257172d021e5368b9c810305c40a44079ab06004a03bc0e915ed01a606b83fa80b701f4009805b010e05d4040807716922ebc0cf86d511ea01e42768069032501de009805b010e05d4040873500ee033c1f0842d191e070c7c687a508422c7c33184ed093625ca067cb4d0f42323c06382cb085e025a03bcb3d16c21b545ef405b96fe021c0ba808100b6033c03b80e301ea23cc47a86050f32073400981cf28c618ac19840e3802602040ba808700b6033c03b8b3f01c6198c0e7923328c61f241ec862b027a25ca03bc013167a2d7c5a981e500ee1e94587923309da0f6457a860712e5033e009805b010e02047cd80cf01ca380407a860509e62c5a07ac42d159e2b6409c8cc112f24e3c4ea876f003a5e5c9bc854918250396043817526ee2d2c0868b0d15aa03d43d28a97103620644378096819f020402d808702ea2d7c4358e7b09e62d6202dc0131126021c0ba80810e6a1f6c6a881c700b6038c0ce842d159e2b6409c8cc112f24e3c06789d481c7021c0ba8b3f021a2c3433185b1159e33fc3d28cc51caa325c1f983f50ede) (ReplayFast.packedGroup 6 0x2d4c3038af480e72bfc1ba8b5a80af2c041ba8b5c8057004c410860f10ba5e340f581c10056037a017c01310421804062885d01be01640f5802b85ca08d200dc0070002543c03e801300020644181800706c6004400d802b0bda01e491981cf28c6076446d81b32cce049c0f7811505ca041a015c013000223c45678cc100f65cdc015886b012635445c0402b91e22b3c660825f15aa2a5c4148b4101a62dea00dc0130002001c7cd801b18e200aa00dc1470025000603e8007005e000400c80570036224c1b1817b2a0200341988565159e2b546608a9700ee0ddc58d8b1902be2c32006c0130b72183c00690790d2210448a495f30766556c0e285f326625b8a006c01312a64c44084800d1f8213f462c96050765000602b801b005e004c35296f50002195c0ae817d12a6362c355800706c6564c0d38073122e47645a08ae515be142c505893908560ec42f289eb00ea3aca039c0130d4a00044a9836302fa564c405820100e6154403ac88d126901ce00986a500020c0c62c9149043211fcaad80852f52505419f4057800e00bc1b1801b00e605ec04f833100ea015c050cb1906ee2bfa03ac01300e605ac181895305c20b9c02a8bb1005251a45c7846b00721474be183c480af004c00a9501013e23c45678a89159a330464b830312a61b1c00383630152015c48b89190cae045c1ec80c308ee173433a842b087e556c49b805501b63acc0e581e901ae28a44e0837705fe01d204fc0130cfe16f430781090bea17e4262960480e7004c2dc895302fa564c02a87050d022ec462c82e70415015635d890c805f006c02a809d00262e3417480a90b72254c003836300e60cc40178799019a2dfc6fd8b7c80e7027c00940558036001c1b180dd12a659b48e9885b00aa59b442d91d30142154c03981d5126a1aac32640cd959e330448c83d9019902860b580a081bb001c1b1817280e7004c174817d117a01cc3408c58819b233c9d484768187378c09240a18566004a017c8f1159e2b546608a97122e4da433480a1167d006e224801b005e0204008950111e22b3c56a8cff152e012c6608b97168a04cc088402f8026006c5c6809d002211240178b7a81432db40668b6e805f04b4012ccff0095006e08f813f023e0044003950111e22b3c56a8cc1152e00940948b4102a20ddc58d801b163100965bd811f002254044788acf15aa2a5c0178cff000e0d8c5a080e10186009401388330a4a037446d8fc918ae541488b80a10aa903760098833004e0c0c7619505073e546c01b80dc8187004c1818c59018614b429580dd2f063b34af540dd8026556c3c586151fe25a1a061c01318b2112406e88dd1396030c48a40dd80260c0c761950501f6238406e40fb8026316422480c3122a03ec326833f0d3a3ecc0c4402f8026330422485bd005e422c42688db07b23164a0a89191016315c100411f96f6004c5c6809d023e04b65bf8b7d28162be208fc0130faa2e3404e800706c605cc5a081d505d200445678cc101c2047c41985a71196216c49a8937029e2df208fc01315ae29ec1508c59023e14b4295842309ba556c27f84750b1a055c3bd86e081c32b3c660917701c237cc6678b6e823f004c62c8cff0892030c48a89cb0305030e00a8657025a047c06187e28307004c07d8653256632e20b9c01306065374343882105d213142fe8183066a08d40f581732dc5060e00988210606537434384c50bfa0eac0b9c5211229027604e801282a33d04660904116022bfc667895e829f1ac43d9414b8f8e3c0a094cb1706ee2bf2088c0cd173103be2d0887d119503868bb90410c7a24647de867107d23d040704007800e01f2070c98520923b1206ac13901aa070c07740d580260df4306805a8107431c04140c580261804bc6801080ff045c5678a9d03c50176405807e80b7004c4768e90809b00440eb403d8cc60172019c01306fa0c0c0a88c0701fd001e003803d1916016c026830d000e00f4062803318da2b3c660817516aa490c5a040338026031402d804d061a069c01e8e6f09da12a41af8032818b016c02680130f6a1c8447680470f9607e40e494211ec6068a026c007007a016c02680c501aa45dc088838901c23952088c01306060dfc3e1818b1dce551c19883451b7655247b340d5818a0134003803d00b603d41c488f3159e330407091c8818b0134003803d00b603140948b5506622d041f0818b07120392062c05b01ea0354003803d018a31b206ac00700b603d4026803d1016518406a833109a2044440e96df0d2904460038b8281eb004c1bf81a481ab004c02d8c070e520c0c4768007007a0e040c5876d18da585c7648acf088e3304050814b23920d7432b81f91819013e40e81be809b001c01e8c8b0026016c003803d01920e244798acf1982472432b804f009a04240fc872d0c1e2b5455c81a101aa24641ec908b170603d431492d509c613a483585fe81eb004c18188ed10b6555c44f97b32369035602d804f000e00f4064838911e603545c140c980260c0c1bf87c318ee3b9caff954703e606945769521124a053c1da81fd2e52060a027c007007a016c2de8c8b008f1f74009403d8026016c023830d01ea00f440580071d06013c1af88f5159e33040648916809f004c9f3837d04221ed4181830d0e4203fcaf584d918da36bc567871b1982)) (q (ReplayFast.packedGroup 6 0x1ef479095470d5e0d12048c01300be024203dc00100be2afc03d807e813711c4081409184ba51fc39893371066315a00bc013008e051c3ea8017041e067427b846f0f9617b44788acf198201ec03f808582fe18f203fc0130002017c712842b088a24e401c86ab016901ee00988f1159e330400083d9266e582c3dc883300df195c1a040478026000418283ff008e597c3a1806f02ba011e009809d00021d0c023806f813a00040ca801307260ffc21c8477197e087a034cc97198202f2023c07d00260054000809d1126593c1ff8449014e0e9c09c87432a0200444788acf19fe2a2466080c51886017c100863d1d66030cae39151022e01a201fc149061a0202012c11d01222eba00dc1c711e1001e00980c3279235e2000c00700360004a87401d80f62d4a000c013000e007401f802506c6073c1818d450002361c39190451e46374a01fc00700360074000802306c606946454025802623f4003801b003a0004064802383ce0dd40fb401d803600040c5801309da027a00dc0130002001c1b180a3004a00fc00e809b2d8e01bc011835f0036127c478401b810a1b543e5804700362b3c6609011101e3ccc03f8e628047001c00080a3003a026c01180338f425512011c013003a0094198800701460284037803306c600fcb638001013602144788acf15aa330455c90111332488c36a802302aa4bbcad681b520910286588837715ed008e00987cb1e363164011868507662f040de97c880df001c5798377161900ce00980070002028c00e809b010a006401f8025032a04a4add81211e3600cc39082a100de23c43cc84c722d101be5678b41198241048088f41233a04aa019c01d004a56ec00380010146026c01988f117a65512019c013000e0d8c00080a3004a00fc00e96c7032a0484add80850892075c5a081690319007603e8013007e01bc18180a3000e0d8c00e80ff006601362cd87b509b2131c38d40378d021aec28e83c48067004c181800706c6007407f8563007e01bc05180011706127c00880010a6a00fc012844911e22b3c0268b41198240440198b67133241245694033907200ca00ec0130002028c01f81d9014202440378037004a1b1c29a800716822dfc3678b8102aa2d9c58988612f2e1dbc00e85bf132a25bc5728ae7146e293454a8ab90e2e165410240a180022e0a037c01306063c6c01195ea806f004c01f81d9014600040ca81211e36009c29a8011170602444788037168206348e886d5186500de0518001006e158c176806e81230474aa2406f802200040ca8025000e0d8c4788acf19825864215847707b2030c48d8825037210d482485bf20822daa01fc013004a028c000800706c60e2401f8091010a028406a830311da0cc44788acf198201bc0e187cb01a6396c04d881d2726030c32b807f095a2ffc5c0409b960a0ddc58f406f800223c45678cc1192e2b340ee817526d2396c40e806f01d1024603e8013013e001c1b1830301fe158c053800101460e2401280cd11e22b3c660809103ba05d404d80e88123004c01f800101460e2406688f1159e330404f800706c60c0c04880fe81a7004c181800706c6011c0e54091806e05f430e859f012103360098015013e001c1b1830301fe158c01f80a302de05f40538001004a11245c18b410b3e13640668ae715be2a848ce80d3034e00744c889fd06f22d9c5be881d0c96270435580db17025b247bd885f075e315206dc013060603fc4428e110b1614a428f8c5919d1034e2cf8b830c02158c01b86c700aa1c045d880d31702381cb488f7a81a722142958aba819b004c04f800706c60c0c07f803f004a167c5a08001170618042b1803702fa024404dc133233a00742df8beb16da43fc066409180aa1c0432b863d122e202c019403f8002028c1c480250892001c01f8085025256ec06a88f1159e075c6608a9d03c200cc40581431be60ddc588403f80fa004c0038449004a00040518389002223c4181836302c203fc0b78acf153a33040eb81e10a562214a2680c307b2026a012c0130146001c1b180d300320c0c7ec803f1e36009400986910c1e0c342d284fd02124d7c7e081c92c8231f2012c013000e0004051803f00220c3401288f11f1a0cec58d4025802600fc18680070002028c069801102520d8c1818fd91e36021422480251682061c8e8818c807f004c051800701a60064000836301aa024406a88ed071202140948011007d0356042967906ee3522069c0130112185c9fc8c59098a03042fd40cd9cb6245c09993b481872b8447840a38146004caa5842b2ca607cc4d240a380260c0c04e8001000e0d8c04f923311fa1f3c0e7859918b235147ad84732089027e000816081274b84009403b910216744654035802607b48c04001800e00d4000819d2a1d00d6000809f007600040038363013e024c06681c30032004c4768171036200d422086152292028c25c84d725a1027e0008093013e05240008093000e030c04f80010126001c06680a1012600440c98ae519fe37dc58940cd82720002062c31f0097012c5b5409f8002027c00340c38272021204fc09306c60352049c7ff00250216087837702b500fe00988f1159e0284224830306c60094b51803f0037544c58e40018002001c00d950e80f70dcc588401b8002006c63980068037004c373801a80eb) (q (ReplayFast.packedGroup 6 0x5e2410b403788be038a00ec04f002e00040908053003a1e6406f8388803b0004027801b0242039c10088ed019e007409c82050f96040c0ae81f9274e04acba883bf006d0076000804f11da033c00b8043003a038c0298087808e2df45aa81232a1e2c4c72e82cd159e2b5456c86750cee330455c897925724dfc7538e8910ce15ac101895a803b038c029801b01121b1c023801716a600745888b6d18da39545678ad519822ae448c92b90ea65aba029c04f01c2006c02380d8809f00245b380a700a6013c043804702a7198ca878e54816b2dbc3678b70814f006c00080b5040a1a0404a8047002e0684aed89350c3a16940d6404f802e013c0a94087810e014c05a8001040a14d405380e3104a011ca878b6701c6011c00b8c6d13de2b3c660961904062d52071c0171705029e00080b5040a202c00d8017008e048434081a10c3a131c2d282130ac21bfc3e585210c9206d41dd408781c602d2029c1f70169002600d80090001013e0fb80338066056201ed0c700a5009602795c6803f1a1c345815f020e00a200dc01b02ee000400f88ed019e039c090921f09c210ac42d94ad2a21006e01280a702ee069c01e801700020044090838911e2006cb058acd010e0f64bbf4177803e080447680e7000204840bb81390f96040c0fc812b03520ef41ac41778002007c47680cf014e009400b8011071223c45678cc100861dec48b40439016010c47c40cf888a05f2053c01f008e005c0c5402581c6000400f8025002e06f4008814f07b20e24b0586570435009610081c52c39007e00f8011002e029c05a81d903ee2c4c01288f115ae29ec5bd81df02ee033c2708897285d05de00b80b503b207dc012801f162600440bb81df808e005c4788acf15aa330455c81de82ef000405a8205098e05da0efcdf316a62dcc5ec8e1a82ef005c0009619085602d40fb82051016084c10b87cb03b2039c9268c3306ae222cb4340b5802e058200fc1bd07b2007c0718011002e054c0ef865d2c15007e05a8000802b00540bb4013803e004a10ec0151815086e616801284333174009421592b2004a109d325002508463ab8012841f31fc009420b98ca004a104d2330025081e1d58012840b2efc00942018d5e004a0fecd51002507660ec801283ef13b400941f5a9b2004a0f9c85d002507c64b08012828b051400941ef97a2004a0f6ce81002507aeb26801282cf059c00941e99f9a004a0f1d0a700250786874801283bb0ecc009408d811a004a0ebc73d0025074e6c3801283a323f400941cf8f0a004a0e5c7650025072663e8012838f2fec00941318262004a0e2c77f0025070e80b80128383201400941bda116004a0ddcf8b002506e6b718012836b337c00940b98172004a0d9d2f50025069666e801283475eb4009419ba28e004a0cac35f00250636a6e8012830f18ec0094183802a06ea0bfd463002505f6971801282f7274c0094175802a0fea0b9c9cb002505c6460801282df3ffc009416b9e72004a0b4d5ff0025057e231801282bb4c8c009415baa8e004a0abd54b00250556b63801282a30054a7e414fa66e004a0a4cd450025051e9a5801282874ce4009413f802a265a09eccb7002504e674980128267266c009412d86fa004a045c08b002504ae19b801282530cf40094127867e004a092c339002504861828012823f101c009411d8812004a08ac3ff0025044619a8012820f074400941038392004a07fc1cf002503ee1c8801281db0dfc00940e78702004a070c3970025037e00983810279037600980910f963a02066cb110f4a2dba056cbb10189005e00080ad002d032658b87a5173102b600981d91ace2efa00bc01700f90226009867f0b7a5d3a00bc0cd0112005c00080c90012011c04b95012a1e2d545bf951d1caa33141fa8acf15aa09ec54b90c704762df204bd5010cc607943338b1116da00745b780ad1a3e025a004c013109a422c14684090011036ea8088f1159e330400080db2c1618f41ec805f01222afc3e5807e81b754044788acf15122b5454b8cff0d8e000432b80c522ee030c08b80a30cea036c7598b5b17462e941f980d081b70054a80917701863acc4788acf15122b5454b8cc119fe00041d380d707f6034e5c08b7f01a3343c51640cd800202d40448017008e543c5aa80cd0193032400940cd80260004a80951d159e2b545448cc1152e033448d863d07b2017c06280d12f5903365bf86c70002195c06291771d662e0448c8d0f2316028c1f984311db9031604887cb01cd022600b80c50026224c0008089019a03263dd88ed0d5e0322066c047014e540400880e9013502260098381008e00041828089109a422c56583d9266e00440cd8c2d09d6195ca80960a818b005c0098001070203143cc950102de23b4064cb93088a4b8a062c01300220e0400080b5060a23c45678a89198202f431e8fbd2796571a05ec00100f602443e5409b91e22b3c56a8a9719822d4c5888b6d003a2dac5b793db1a3e02b4076809b047502d600980890b7a185ca4e85fb0d161a1c25d802908c607143eb865e802f005c03e409d82c6088200bc0b50026005c02381471126029c000820f013a2d9c2f680e8802f005c03e40b58dce004a051cb6d04fa049204fc013060a230402f809117621f2c329806d0a4a3bba00bc0130dce005a04ec013072e) (ReplayFast.packedGroup 6 0x243ed8017066201940048003002e0cc4000872910f608dc05680bc802f000400180050012005c00e801900461ca443d823720f2183c08480b70fd5008e0c8819e803b52c400140178002005c0164005801200041d38449000a0cc44788acf1512330401191770c7a030c08b802b006200743338b6d16e20034588403180120014011802b0032000c19888f1159e330431e865700622e3c0d84031800a0024001833111e22b3c660819280570024001833122ee030c4788acf198218f408b8001022a11241d387bd01f62d9c01a801d0cea05d4133816b0b2203e43eb81732aaa1cac7d185e70f1e136c68d81e0804700240018005066200043ed872910f608dc01180650159008e004802300321f6c00180050892000402582a100be071c05b928480471f6c004800506622d9c0038052800b000c0028022803703e43dd94f7011e30e426b87d6801b04140ba40058002045400481210f7a0634174819b00760514942895305ae0f42001c00500020e9c02491771d66000c023800d01ca1e24a8e8117159e2b545448cc1153a2ae454b80d70e8a45446088175130a28ecaed95ad25de013c1618431085e31140588bb4801b002406a4003809245dc00280090006003400d84492976025c3c4401b803600ac001401b80360036001804922ee0014004800d00621e6c01b806911ee1e247b38acf15aa199c33483f3152e2614027c06702c62eb2018c00d00061124015c0491d6645dc00083a711e2030c5678a8919822a7431e86670cd2013a006c00300923acc8bb8005001200343cd802b006d00360248eb322ee00140088b7d0056002400c8363001900ae30080c10061000e01580050006006c06d800500121e6c47b8acf151201248bb878903b6571c0388de716cd01c600280090f3623dc56a8a9719fe45dc061806907e61e2475981db013603440db4051801200041d380a103022dba00dc0090661000e00080491d6645dc0028009074e17242de805100561e6c47b878901862b3c08b8a89198201a41f980710e8a1d1c8a88989131a28bc00d81af0966000c09f903080e33acc8bb8ba3174a57740388f0680d30014004879b16b623dc5678a8919823acc8bb800500020e9c3c480c301ae454408b817480a316f40248eb322ee0014004860100561e6c0188b7c809305843ed804900a200241988065800e2d9a028c00100be014406280651761014600080910f960142032c11f04aa068a028c009009256ec03d404b801256ec478800719fe012a024c0010056001401680090f3654740248acf1512006409080690f12331440583d90c1e019483c82550b060f5438588e10e5e1cc410581c100a206ac2fd84a91bfd01a6000802b000a00b400480490032195c30785ab03e6019412e88331ea6053c08c8791116e1c22033d0c70475019630785ab03e62814a8288b11751012600280090f36547456b8a7b0bde19745bd402d824216f407e805f029e068c1e8941502560d1c107402b800a008e0008021822a087ca0a81c8800f16c43318001074e23c400e960b1cee2b3c1fa83f3192e33045139263122e151c010896d148a26e480284850235001600381ff0012019c00291771d6600ac44980b50046011c0f388f301ca39548fe83f507e62b3c566867503062a24660818f0b9a2782015c067000a45dc00480070662030c0ff88f1159e00ac03483f3198218f433a8ad5152e33fc75980d2800b058403380070fb607fc449802b00e6002419888f1159e2b5454b8a271982325c00083a716aa069c331926324ca2dfc03b93b107e6176c48b80650a8e2154983802112da00143ba873b148a26e40168571009101ce076800700120cc400081d5013e01ea015c00915ee2d4c5b6802b16dd012628c804880cf001c004844916ce0cc403380699d6645dc00083a711e2030c5678a8919822a7431e86770cea013a033c009000e0cc45b38449003a014c0b0401d91e22b3c6608663003a245a029c001001203ec08a81d500be08a4a0f81c6809f05d406b826d17462e94aee8632809b195c72a402f8876096c0f0401d8b62198c00083a711e2582c73b8acf04f6151c0344007800e058200dce551232045c2e480d7043a1d1c4c48183145e00142594007805e006c00080ed02de00747598001024200440038b7c805f058400b800102e2006c09080ed009a41e401780c307b2049404582071ea600a425f85231efd013600081210022013406181ab07b204aa026c01111e22b3c5448cc11e26042c62d8b98808f2e9c5d186cf174900de7598009174a57740398100806339544798657159e02ec2fa401b88be006c5c1402b86ea00c200dc0090056006c639402b96fe006c5aa81ff00622df200ed0790055006e8bb800102e2202c0048121022a03ec1748167031a07c410c820b040e12fc291839f094e3b4c62180a905ad005e2de80010012048404f817101fa017c0a7818d00520f44045868b0309002603e80090f32013c00d8017008e000409080e7040223b400e803703ea073c06780130ab21d7c38d8067009a3b4c3b6403780121e64027801b002e011c0008201003a3bb4102401d81ce03641c44009809e00240298013006e0074023815316cd005600a8b1080a7002407180e7006e013c00d804716ce036404340378002013c47680cf0402202c00b8037040a)))) (q (q (ReplayFast.packedGroup 6 0x1c8c0e9401b80060d8c000812100121e6c07f814900f207f4822929b05250036004801f0f3605fc00082090b220d8c07f81b30286015c0eb800d002f0a4c01a86cf06ea2c12006c52503da3724329400b800e0d8c001800900020484006801b003a07ac3cd8017001500760038003001200740068003000204f40108bd48037000c0008023017e006a011c003001200760e8879a803700041b18009022a04f409984391886087c01092b322e203c2006c00706c6000c0048001024200ac3cd8147022a214409281c31ce1001e0018009001a065401d801b004a00740188006803b0094011801b007600244798003001a06545678cc1192e1cd4449803700820046008801d16e100de01b8b52806301044798acf198200c45da801182c6088474f92b6800f004406388f315aa2ae45678cc100020e9c0038f331cc6217c08b803c802300445b9400791e62b3c660800900020e9c5da8b0316e2031c932800726d1009e0008115001223b4096814703ba05546868ce480170484713811511da04b421c814703ba07240138ce5295a040ca99956b04c211d41e981410015006e006803b0006006c021c00102421c8447681390f96040c0fc81a904ae1ed4b40401b800600043d88721024204e43e5810303f2383c628801b0c52047476983d0807b4e640ba4007800e054201dc003001a00240ca8023005e00f401d8b82807b2d54018c041006100ee00988ed0e421ec443d8779091e137c3c64031a73a00f2017c00102721f2c0fc817a8047008c0064025801a0c34001401d8cc649949b480b301310046004849b003900360068bd5000600ec008800d16fe23cc5678ad5152e2ae46608b552762347c5c19223027621840898c8e802300345ea8b6716fe0034001803b16aa23cc56a8ab9159e33040008d1f002200940208b830276020a008c8f315ae004456c897914f62b3c6608cff005e00c2012c5bd012a19fc0a78024802323cc68f8ad515722b3c66080031706004409d84cf0082020a01dc001027a008201acb5d16be1b3c5b0400d808600d400680091f8e2d545c08b7f11e62aa45678cc127622b5454b87152316343c218803a808700d40048fc711e62b3c64b8cc100864ec4023866324ca4da45bf876f218e026413d8d1f2139011e001882f00021c8c10680910f9601fc1ec814f00de582a021c00d16a900ee4c88beb1d3e39547b3867511d500de2e4800900ea007201acb67000600342798b5516fe23cc0188ad700222b644bc8a7b159e330467f802f805e2dea018c00915f1009e0138107028500be68f8ccf02ca4f6c4f6402b81fe1f241088ef510a2022c0af400d801a172400fc001022a002443c81dc803b23cc5678cc1192e00041d386630b6249940748e5501321d742a38150801b00040018449027a003402881790101005600f85fc801b23cc001800d003a00540358b6a804300040178115001207240968439188606249598356803b421c001401580020e9c122400d8012000409e80190892180400680510f8e1282006c009210e0cc2003c5b10c0e1752002c0ad023e048402f81970159000e03e8009000a003419888f1159e330400e80070c7a000c331801480070024001800d066223c45678cc1000e18f40028f9d07b2007456a8ab9153a000432b800911da008c0d0802111c21f2c0fc8031006a4acc323965114ca00ac381888f0afa34a201ac121080100c60ed8b5516262df40df885f22010086000802311da195c00481210042096401692b3006201540fd844306c100c6b2881a10c9a00ac381854d0aee13ec1138530805b0484a0680550c9d00ae0d0812e8043195c0ed81bf058e571a003c01d000a002400683310fb60084003801581422db400a8b728043003400280010012000c198802101860f6407b402597fe15cc03640218002002400183311016010c95d80f9088a38ec47d83d90f960084b0540238002045400488ed025a3eea00ec00900060014006833111e22b3c660801c8043195c0368024803b0024000812101da23b40ad8157021a4acc22294a32ad603d47ce83d9042a049a006c00300460034476802a801b008c010801d22ee00140048001074e1e6c4798e5501ca2b3c3348667151200341f9803d170500ae0048001022a04b40e4843919ca50543be4023803a45dc00180090002048407688ed02b6055c0868445294606e40b4812507b20474061860100b20042010c01d005600048bb800300120084011879b009900ae001801d000216f407680232c3a02e4343814e803b000c00bc0af000100160048005002e45dc015833111e2030c5678cc10c7a045c00e866703ca198c1f98b7102c6261200ec01722ee0024015833111e22b3c5448cc10c7a030c01686c7014619d408b8001074e001400e800d22ee030c4788acf198218f433a811715122a740018b7d01860fcc4c28a3b0012006400083d917021c3c7db84a9095e4b4428b84d902d900b6004801700560cc44788acf19820212006cb0f16b600345af402b8056005c8bb8005001200743cd8e550cae0064001860f016e0732015c01722ee0014004801d0f363954015865d11e62b3c6608919022e2a240858b1717362d64082809c8057005c8bb8005001200743cd8e550cae000c00080238b7a23b402d81e303d21cac3eb83c2803b00140ce8002802f) (ReplayFast.packedGroup 4 0x53c014810301de003c01c84451c75001600d8003003a002c06680090f36001c0008121003e001400b8019066223d45678c971982008448b8129011a202c10a80150fad0066000814f0d02006200bc00100060334003800902420324add910b159e325c660891b122e0f644058015002e008600187990012000409080610b22178c10a84a90395001600080030f3204843918131105e017c048800501ba359c0a5820d0f9606440c3802905d6032c0498f7124c1007e0008003019a00243cd80070242195c33680c9000a0cc447a8acf192e008400c8129011a085407987d710a2005200cc5ab0012006400187990002053c08f801f108649dc081801528d61bac115402180120004198800500061e6409080610b22008401682150b5e42e40e540218222007a00ec01d000d007e00187990002047c08e8044803b075c000401b8016007a00bc08d02521f5c083816a802b1c940a5400b800e000c00b800b17ae00ca005c00b000e000c3cc8009000200ac8d084c909e6032400d80150cba1ab45688af8802b16f400a401b8116070c42881a4802f001c00187990e4606ec84280328017001c0018001027a00cc279803e800f17b4001c07d000600240008121000e0d8c005801703d6009c3cd40178016001c004801f00ae1e6c00d80170006)) (q (ReplayFast.packedGroup 3 0x1e843d2813703ae043a002c0070006002c00280330842003c006801115ca49941ec820880232954931806102fd00360028007000600cc000800d00221a0400a40118002004400ac14f0411004600080030f32131c0f784ef0332238439287d70aa6194a007c0030066001c0048b7f0f42018a006c0070006001401980ff0016108400480010242125cadd866d001a23d44b98be9159e0f644058c9702520ff40cc40058036002c003873500060024449801d0f3603348d080050cc6003c00a88f512e62b3c1fa8c971982004200ac003019a00245bf86070155003e001879900021c8c098882f1ace052c106876305d6) (q (ReplayFast.packedGroup 2 0x60058001000a00bc021400d801600140068026801f0004006800718c2000a000c00b000a00040018799014a1c840908d671726053c014844501d50036006800b800e3f8400140078016001a006c30d0009001e00382ad0005002e0098004800f001c00092c50009001e0ce8005800e000c0008005026a) (ReplayFast.packedGroup 1 0x29a01f400280030f320024003800b032a1c84007800d0f3623d45678c9719820004331805d122d))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438192 : (runProg 6 (evenMask 217) (s2438192,get4 s2438192 0) p2438192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  intro h43 h58 h59 h61 h63 h64 h91 h100 h107 h122 h125 h127 h191
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2438192 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2747 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z3583,Z952,Z952⟩,Z1509,Z2223⟩,⟨⟨Z454,Z2838,Z454,Z454⟩,⟨(R u70 Z1089 70),Z3767,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1640,Z2357⟩,⟨⟨(R Z631 u69 69),Z3095,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1237 u27 27),Z4026,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u100 Z1847 100),Z2483⟩,⟨⟨(R Z787 u72 72),Z3353,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨(R u91 Z1404 91),(R (R Z4127 u43 43) u107 107),(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u71 Z1999 71),Z2627⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2766,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z980,Z3617,Z980,Z980⟩,Z1529,(R u100 Z2269 100)⟩,⟨⟨(R u91 Z506 91),(R Z2881 u64 64),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u7 Z1126 7),Z3806,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1682 65),Z2377⟩,⟨⟨(R u70 Z670 70),Z3199,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1277,Z4045,Z1277,Z1277⟩,Z1883,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z830 65),Z3413,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1420,Z4145,Z1420,Z1420⟩,(R u100 Z2043 100),Z2652⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2790,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1009,Z3666,Z1009,Z1009⟩,(R u91 Z1566 91),Z2309⟩,⟨⟨Z562,Z2902,Z562,Z562⟩,⟨Z1168,Z3835,Z1168,Z1168⟩,Z1725,(R (R Z2431 u107 107) u127 127)⟩,⟨⟨(R u71 Z714 71),Z3301,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u91 Z1350 91),(R (R Z4080 u43 43) u107 107),(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u6 Z1920 6),Z2557⟩,⟨⟨Z873,Z3477,Z873,Z873⟩,Z1459,(R u121 Z2100 121),Z2682⟩⟩,⟨⟨⟨Z421,(R u63 Z2811 63),Z421,Z421⟩,⟨(R Z1053 u69 69),Z3729,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1622,Z2334⟩,⟨⟨Z596,(R u121 Z2942 121),Z596,Z596⟩,⟨Z1198,Z3874,Z1198,Z1198⟩,(R u100 Z1827 100),(R Z2461 u64 64)⟩,⟨⟨Z752,Z3318,Z752,Z752⟩,⟨(R u91 Z1374 91),Z4098,(R u91 Z1374 91),(R u91 Z1374 91)⟩,Z1952,(R Z2588 u122 122)⟩,⟨⟨Z905,Z3531,Z905,Z905⟩,Z1485,(R Z2142 u58 58),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2752 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z3593,Z958,Z958⟩,Z1513,Z2242⟩,⟨⟨Z463,(R Z2853 u127 127),Z463,Z463⟩,⟨(R u70 Z1097 70),Z3776,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1650 1),Z2361⟩,⟨⟨(R u6 Z638 6),(R Z3099 u122 122),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u121 Z1252 121),Z4030,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1851 100),Z2487⟩,⟨⟨Z792,Z3375,Z792,Z792⟩,⟨(R u91 Z1408 91),Z4132,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u71 Z2004 71),Z2636⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2771,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z990,Z3623,Z990,Z990⟩,Z1533,Z2280⟩,⟨⟨Z538,(R Z2885 u64 64),Z538,Z538⟩,⟨(R u71 Z1139 71),Z3817,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1693,Z2381⟩,⟨⟨(R u70 Z677 70),(R (R Z3206 u122 122) u125 125),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1292 u58 58),Z4052,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1890,(R u121 Z2525 121)⟩,⟨⟨Z840,Z3425,Z840,Z840⟩,⟨Z1430,Z4150,Z1430,Z1430⟩,Z2051,Z2660⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2794,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1025 u5 5),Z3689,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1587,Z2317⟩,⟨⟨Z566,Z2907,Z566,Z566⟩,⟨Z1176,Z3841,Z1176,Z1176⟩,(R u100 Z1733 100),Z2436⟩,⟨⟨(R u71 Z723 71),Z3305,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u91 Z1356 91),Z4084,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u6 Z1925 6),(R Z2565 u58 58)⟩,⟨⟨Z880,Z3495,Z880,Z880⟩,Z1466,Z2117,Z2686⟩⟩,⟨⟨⟨Z428,(R u63 Z2815 63),Z428,Z428⟩,⟨(R u6 Z1060 6),Z3742,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1626,Z2339⟩,⟨⟨Z607,(R u121 Z3027 121),Z607,Z607⟩,⟨Z1207,Z3878,Z1207,Z1207⟩,(R u100 Z1831 100),Z2466⟩,⟨⟨(R Z761 u8 8),Z3323,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1388,Z4114,Z1388,Z1388⟩,(R u7 Z1967 7),(R Z2593 u122 122)⟩,⟨⟨Z925,Z3550,Z925,Z925⟩,Z1490,Z2148,(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2757,Z141,Z141⟩,⟨Z972,Z3606,Z972,Z972⟩,Z1518,Z2261⟩,⟨⟨(R Z471 u66 66),(R Z2858 u127 127),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u70 Z1103 70),Z3784,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1659 1),Z2366⟩,⟨⟨(R u6 Z648 6),(R Z3104 u122 122),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u121 Z1260 121),Z4037,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1860,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z802 1),Z3382,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1412,Z4136,Z1412,Z1412⟩,Z2019,Z2643⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2781,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z995,Z3641,Z995,Z995⟩,(R u63 Z1544 63),(R Z2299 u61 61)⟩,⟨⟨Z551,Z2891,Z551,Z551⟩,⟨(R u71 Z1148 71),Z3825,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1710,(R u63 Z2390 63)⟩,⟨⟨(R u7 Z688 7),(R Z3210 u122 122),(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1306,Z4056,Z1306,Z1306⟩,(R Z1901 u69 69),(R u121 Z2532 121)⟩,⟨⟨Z854,Z3437,Z854,Z854⟩,⟨Z1440,Z4155,Z1440,Z1440⟩,(R u57 Z2070 57),Z2674⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2801,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1035,Z3707,Z1035,Z1035⟩,Z1595,(R Z2326 u125 125)⟩,⟨⟨Z574,Z2911,Z574,Z574⟩,⟨(R Z1186 u8 8),Z3860,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R (R (R Z1768 u3 3) u36 36) u43 43),Z2442⟩,⟨⟨(R u71 Z730 71),Z3309,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u91 Z1365 91),Z4088,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u70 Z1940 70),Z2570⟩,⟨⟨Z889,Z3505,Z889,Z889⟩,(R Z1477 u125 125),Z2126,(R u100 Z2690 100)⟩⟩,⟨⟨⟨Z437,(R u63 Z2820 63),Z437,Z437⟩,⟨(R u6 Z1069 6),Z3756,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1630,Z2343⟩,⟨⟨Z613,(R (R (R Z3073 u58 58) u59 59) u64 64),Z613,Z613⟩,⟨(R Z1214 u72 72),Z4016,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u100 Z1836 100),Z2470⟩,⟨⟨Z771,Z3331,Z771,Z771⟩,⟨Z1392,Z4118,Z1392,Z1392⟩,(R u7 Z1976 7),(R Z2615 u59 59)⟩,⟨⟨Z931,Z3563,Z931,Z931⟩,Z1494,Z2158,(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2761,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z976,Z3613,Z976,Z976⟩,Z1523,Z2265⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z2863,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨(R u7 Z1118 7),Z3799,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1675 65),Z2371⟩,⟨⟨(R u70 Z661 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1271,Z4041,Z1271,Z1271⟩,(R Z1875 u5 5),(R u57 Z2503 57)⟩,⟨⟨Z814,Z3388,Z814,Z814⟩,⟨Z1416,Z4141,Z1416,Z1416⟩,(R u100 Z2038 100),Z2647⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2785,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1001,Z3651,Z1001,Z1001⟩,(R u91 Z1561 91),Z2303⟩,⟨⟨Z556,Z2897,Z556,Z556⟩,⟨(R u71 Z1155 71),Z3829,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1720 100),(R Z2404 u43 43)⟩,⟨⟨(R u7 Z701 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1318 u122 122),Z4060,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1912 6),Z2545⟩,⟨⟨Z863,Z3446,Z863,Z863⟩,⟨(R Z1454 u61 61),Z4160,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2083 57),Z2678⟩⟩,⟨⟨⟨(R u65 Z409 65),Z2805,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1043,Z3713,Z1043,Z1043⟩,(R Z1613 u64 64),Z2330⟩,⟨⟨Z578,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z578,Z578⟩,⟨Z1191,Z3864,Z1191,Z1191⟩,(R u100 Z1778 100),(R Z2456 u64 64)⟩,⟨⟨Z745,(R Z3313 u127 127),Z745,Z745⟩,⟨(R u91 Z1370 91),Z4094,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u70 Z1947 70),Z2579⟩,⟨⟨(R Z896 u66 66),Z3519,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1481,Z2135,Z2695⟩⟩,⟨⟨⟨Z448,Z2829,Z448,Z448⟩,⟨(R u6 Z1076 6),Z3760,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1636,Z2351⟩,⟨⟨Z622,(R (R Z3078 u58 58) u64 64),Z622,Z622⟩,⟨(R u57 Z1225 57),(R (R Z4022 u43 43) u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1841 100),Z2474⟩,⟨⟨Z778,Z3339,Z778,Z778⟩,⟨(R Z1396 u27 27),(R (R Z4123 u43 43) u107 107),(R Z1396 u27 27),(R Z1396 u27 27)⟩,(R u71 Z1991 71),(R Z2620 u59 59)⟩,⟨⟨(R u91 Z939 91),Z3569,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1500,(R Z2166 u122 122),Z2736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2748 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z953,Z3585,Z953,Z953⟩,Z1510,Z2235⟩,⟨⟨Z457,Z2839,Z457,Z457⟩,⟨(R u70 Z1091 70),Z3771,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1644 1),Z2358⟩,⟨⟨(R Z632 u69 69),Z3096,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4027,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u100 Z1848 100),Z2484⟩,⟨⟨(R Z789 u72 72),Z3359,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨(R u91 Z1405 91),(R (R Z4128 u43 43) u107 107),(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u71 Z2000 71),Z2629⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2767,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z3618,Z981,Z981⟩,Z1530,(R Z2272 u107 107)⟩,⟨⟨(R u91 Z512 91),Z2882,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u7 Z1127 7),Z3810,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1684 65),Z2378⟩,⟨⟨(R u70 Z673 70),Z3200,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1281,Z4046,Z1281,Z1281⟩,Z1884,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z832 65),Z3415,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1421,Z4147,Z1421,Z1421⟩,Z2045,Z2654⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2791,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1013,Z3668,Z1013,Z1013⟩,(R u91 Z1571 91),Z2311⟩,⟨⟨Z563,Z2903,Z563,Z563⟩,⟨Z1170,Z3837,Z1170,Z1170⟩,Z1727,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨(R u71 Z717 71),Z3302,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u91 Z1353 91),Z4081,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u6 Z1921 6),Z2560⟩,⟨⟨Z875,Z3483,Z875,Z875⟩,Z1460,(R u121 Z2107 121),(R u100 Z2683 100)⟩⟩,⟨⟨⟨Z424,Z2812,Z424,Z424⟩,⟨(R Z1054 u69 69),Z3733,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1623,Z2335⟩,⟨⟨Z599,(R u121 Z2943 121),Z599,Z599⟩,⟨Z1200,Z3875,Z1200,Z1200⟩,(R u100 Z1828 100),Z2462⟩,⟨⟨Z755,Z3319,Z755,Z755⟩,⟨Z1375,Z4099,Z1375,Z1375⟩,Z1958,(R Z2589 u122 122)⟩,⟨⟨Z911,Z3545,Z911,Z911⟩,Z1486,(R Z2143 u58 58),Z2712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2753,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,Z3596,Z962,Z962⟩,Z1514,(R (R Z2245 u36 36) u43 43)⟩,⟨⟨Z466,(R Z2854 u127 127),Z466,Z466⟩,⟨(R u70 Z1099 70),Z3778,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1653 1),Z2362⟩,⟨⟨(R u6 Z642 6),(R Z3100 u122 122),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4032,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1852,Z2488⟩,⟨⟨(R u1 Z795 1),Z3376,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u91 Z1409 91),Z4133,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2005,Z2639⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2776,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z991,Z3632,Z991,Z991⟩,Z1534,Z2283⟩,⟨⟨Z540,Z2887,Z540,Z540⟩,⟨(R u71 Z1142 71),Z3818,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1698,Z2382⟩,⟨⟨(R u70 Z679 70),(R (R Z3207 u122 122) u125 125),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1293 u58 58),(R (R Z4053 u43 43) u107 107),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1892,(R u121 Z2528 121)⟩,⟨⟨Z845,Z3427,Z845,Z845⟩,⟨Z1431,Z4151,Z1431,Z1431⟩,(R u100 Z2054 100),Z2662⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2796,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1027 u5 5),Z3690,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1590,Z2320⟩,⟨⟨Z567,Z2908,Z567,Z567⟩,⟨Z1178,Z3854,Z1178,Z1178⟩,Z1736,Z2437⟩,⟨⟨(R u71 Z726 71),Z3306,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u91 Z1357 91),Z4085,(R u91 Z1357 91),(R u91 Z1357 91)⟩,Z1926,(R Z2566 u58 58)⟩,⟨⟨Z882,Z3498,Z882,Z882⟩,Z1468,Z2121,(R u100 Z2687 100)⟩⟩,⟨⟨⟨Z431,(R u63 Z2817 63),Z431,Z431⟩,⟨(R u6 Z1063 6),Z3746,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1627,Z2340⟩,⟨⟨Z609,(R u121 (R u91 Z3029 91) 121),Z609,Z609⟩,⟨(R Z1210 u72 72),Z3879,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u100 Z1832 100),Z2467⟩,⟨⟨(R Z763 u8 8),Z3325,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1389,Z4115,Z1389,Z1389⟩,(R u7 Z1968 7),Z2594⟩,⟨⟨(R u91 Z926 91),Z3553,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1491,Z2150,(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z2758,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z973,Z3608,Z973,Z973⟩,Z1519,Z2262⟩,⟨⟨(R Z472 u66 66),Z2859,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1105,Z3786,Z1105,Z1105⟩,Z1661,Z2367⟩,⟨⟨(R u6 Z650 6),Z3158,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u121 Z1261 121),(R (R Z4038 u43 43) u107 107),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1866,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z804 1),Z3384,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1413,Z4137,Z1413,Z1413⟩,Z2025,Z2644⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2782,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z998,Z3642,Z998,Z998⟩,(R u63 Z1549 63),(R Z2300 u61 61)⟩,⟨⟨Z553,Z2892,Z553,Z553⟩,⟨(R u71 Z1150 71),Z3826,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1715 u2 2) u36 36),(R u63 Z2392 63)⟩,⟨⟨(R u7 Z694 7),(R u63 Z3231 63),(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1307,Z4057,Z1307,Z1307⟩,(R Z1904 u69 69),Z2537⟩,⟨⟨Z856,Z3441,Z856,Z856⟩,⟨(R Z1450 u61 61),Z4156,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2072 57),Z2675⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2802,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1037,Z3708,Z1037,Z1037⟩,(R Z1609 u64 64),(R Z2327 u125 125)⟩,⟨⟨Z575,(R u57 Z2926 57),Z575,Z575⟩,⟨(R Z1187 u8 8),Z3861,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R (R (R Z1771 u3 3) u36 36) u43 43),Z2444⟩,⟨⟨(R u71 Z732 71),Z3310,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u91 Z1366 91),Z4091,(R u91 Z1366 91),(R u91 Z1366 91)⟩,(R u70 Z1941 70),Z2571⟩,⟨⟨(R Z892 u66 66),Z3510,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1478 u125 125),Z2128,Z2691⟩⟩,⟨⟨⟨Z440,(R u63 Z2821 63),Z440,Z440⟩,⟨(R u6 Z1071 6),Z3757,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1632,Z2345⟩,⟨⟨Z616,(R (R (R Z3074 u58 58) u59 59) u64 64),Z616,Z616⟩,⟨(R Z1215 u72 72),Z4018,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R u100 Z1837 100),Z2471⟩,⟨⟨Z772,Z3333,Z772,Z772⟩,⟨Z1393,Z4119,Z1393,Z1393⟩,(R u7 Z1977 7),(R Z2616 u59 59)⟩,⟨⟨(R u91 Z933 91),Z3564,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1496,Z2161,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2762,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z977,Z3614,Z977,Z977⟩,Z1525,(R u100 Z2266 100)⟩,⟨⟨(R (R (R Z500 u3 3) u27 27) u43 43),Z2865,(R (R (R Z500 u3 3) u27 27) u43 43),(R (R (R Z500 u3 3) u27 27) u43 43)⟩,⟨(R u7 Z1120 7),Z3801,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1676 65),Z2372⟩,⟨⟨(R u70 Z664 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1272,Z4042,Z1272,Z1272⟩,Z1879,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z821 65),Z3390,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1417,Z4142,Z1417,Z1417⟩,Z2039,Z2648⟩⟩,⟨⟨⟨Z368,Z2786,Z368,Z368⟩,⟨Z1002,Z3661,Z1002,Z1002⟩,Z1562,Z2304⟩,⟨⟨Z557,Z2899,Z557,Z557⟩,⟨(R u71 Z1156 71),Z3830,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1721 100),Z2410⟩,⟨⟨(R u7 Z703 7),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1319 u122 122),Z4061,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1914 6),Z2547⟩,⟨⟨(R Z866 u2 2),Z3469,(R Z866 u2 2),(R Z866 u2 2)⟩,⟨Z1455,Z4162,Z1455,Z1455⟩,(R Z2086 u43 43),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2806,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1045,Z3715,Z1045,Z1045⟩,Z1616,Z2331⟩,⟨⟨Z579,(R u121 Z2936 121),Z579,Z579⟩,⟨Z1193,Z3866,Z1193,Z1193⟩,Z1784,(R Z2458 u64 64)⟩,⟨⟨Z746,(R Z3314 u127 127),Z746,Z746⟩,⟨(R u91 Z1371 91),Z4095,(R u91 Z1371 91),(R u91 Z1371 91)⟩,(R u70 Z1949 70),Z2580⟩,⟨⟨(R Z897 u66 66),Z3521,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1482,(R Z2138 u58 58),Z2700⟩⟩,⟨⟨⟨Z450,Z2833,Z450,Z450⟩,⟨(R u6 Z1077 6),Z3762,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1637,Z2353⟩,⟨⟨Z625,Z3083,Z625,Z625⟩,⟨(R u57 Z1226 57),Z4023,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1842 100),Z2475⟩,⟨⟨Z781,Z3341,Z781,Z781⟩,⟨(R Z1400 u27 27),(R (R Z4124 u43 43) u107 107),(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u71 Z1993 71),Z2624⟩,⟨⟨(R u91 Z942 91),Z3570,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1502,(R Z2167 u122 122),Z2738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2750 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z956,Z3589,Z956,Z956⟩,Z1511,Z2236⟩,⟨⟨Z459,Z2844,Z459,Z459⟩,⟨(R u70 Z1093 70),Z3773,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1647 1),Z2359⟩,⟨⟨Z633,Z3097,Z633,Z633⟩,⟨(R u121 Z1249 121),Z4028,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u100 Z1849 100),Z2485⟩,⟨⟨(R Z790 u72 72),Z3372,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨(R u91 Z1406 91),(R (R Z4129 u43 43) u107 107),(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u71 Z2002 71),Z2630⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2768,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z3619,Z986,Z986⟩,Z1531,Z2276⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R Z2883 u64 64),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨(R u7 Z1129 7),Z3811,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1685 65),Z2379⟩,⟨⟨(R u70 Z674 70),Z3204,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1286,Z4049,Z1286,Z1286⟩,Z1886,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z834 65),Z3417,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1427,Z4148,Z1427,Z1427⟩,(R u100 Z2048 100),Z2656⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2792,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1019,Z3670,Z1019,Z1019⟩,(R u91 Z1572 91),Z2313⟩,⟨⟨Z564,Z2905,Z564,Z564⟩,⟨Z1172,Z3839,Z1172,Z1172⟩,(R u100 Z1730 100),(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R u71 Z720 71),Z3303,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u91 Z1354 91),Z4082,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u6 Z1923 6),(R Z2562 u58 58)⟩,⟨⟨Z876,Z3489,Z876,Z876⟩,Z1462,(R u121 Z2109 121),Z2684⟩⟩,⟨⟨⟨Z425,Z2813,Z425,Z425⟩,⟨(R Z1056 u69 69),Z3735,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1624,Z2336⟩,⟨⟨(R Z601 u5 5),(R u121 Z2944 121),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1202,Z3876,Z1202,Z1202⟩,(R u100 Z1829 100),Z2463⟩,⟨⟨Z758,Z3320,Z758,Z758⟩,⟨Z1386,Z4100,Z1386,Z1386⟩,(R u7 Z1962 7),(R Z2591 u122 122)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3546,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1487,Z2145,Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,Z3602,Z964,Z964⟩,Z1516,(R (R Z2247 u36 36) u43 43)⟩,⟨⟨(R Z468 u66 66),(R Z2856 u127 127),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1100 70),Z3780,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1655 1),Z2363⟩,⟨⟨(R u6 Z644 6),(R Z3101 u122 122),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4034,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1857,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z798 1),Z3378,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u91 Z1410 91),Z4134,(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2011,Z2641⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2777,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z993,Z3633,Z993,Z993⟩,(R u63 Z1538 63),Z2287⟩,⟨⟨Z548,Z2888,Z548,Z548⟩,⟨(R u71 Z1144 71),Z3823,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1699,(R u63 Z2385 63)⟩,⟨⟨Z682,(R Z3208 u125 125),Z682,Z682⟩,⟨(R Z1294 u58 58),Z4054,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1895,(R u121 Z2529 121)⟩,⟨⟨Z847,Z3433,Z847,Z847⟩,⟨Z1434,Z4153,Z1434,Z1434⟩,(R Z2061 u72 72),Z2665⟩⟩,⟨⟨⟨Z391,Z2797,Z391,Z391⟩,⟨Z1032,Z3696,Z1032,Z1032⟩,Z1592,(R Z2323 u125 125)⟩,⟨⟨Z569,Z2909,Z569,Z569⟩,⟨Z1181,Z3858,Z1181,Z1181⟩,(R Z1744 u66 66),Z2439⟩,⟨⟨(R u71 Z727 71),Z3307,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u91 Z1358 91),Z4086,(R u91 Z1358 91),(R u91 Z1358 91)⟩,(R u70 Z1935 70),(R Z2567 u58 58)⟩,⟨⟨Z884,Z3500,Z884,Z884⟩,Z1471,Z2122,Z2688⟩⟩,⟨⟨⟨Z433,Z2818,Z433,Z433⟩,⟨(R u6 Z1065 6),Z3749,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1628,Z2341⟩,⟨⟨Z610,(R u121 (R u91 Z3040 91) 121),Z610,Z610⟩,⟨(R Z1212 u72 72),Z3881,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u100 Z1833 100),Z2468⟩,⟨⟨Z768,Z3327,Z768,Z768⟩,⟨Z1390,Z4116,Z1390,Z1390⟩,(R u7 Z1973 7),Z2595⟩,⟨⟨Z928,Z3555,Z928,Z928⟩,Z1492,Z2154,(R Z2724 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z2759,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z974,Z3610,Z974,Z974⟩,Z1520,(R u100 Z2263 100)⟩,⟨⟨(R Z473 u66 66),Z2860,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1113 7),Z3787,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1670 65),Z2368⟩,⟨⟨(R u6 Z651 6),Z3178,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1269,Z4039,Z1269,Z1269⟩,Z1869,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z806 1),Z3385,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1414,Z4138,Z1414,Z1414⟩,(R (R Z2033 u8 8) u36 36),Z2645⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2783,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z999,Z3644,Z999,Z999⟩,(R u63 Z1550 63),(R Z2301 u61 61)⟩,⟨⟨Z554,Z2893,Z554,Z554⟩,⟨(R u71 Z1152 71),Z3827,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1716 u2 2) u36 36),(R u63 Z2396 63)⟩,⟨⟨(R u7 Z695 7),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1312,Z4058,Z1312,Z1312⟩,Z1905,Z2541⟩,⟨⟨Z858,Z3443,Z858,Z858⟩,⟨(R Z1451 u61 61),Z4158,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2074 57),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2803,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1039,Z3710,Z1039,Z1039⟩,(R Z1610 u64 64),(R Z2328 u125 125)⟩,⟨⟨Z576,(R u57 Z2927 57),Z576,Z576⟩,⟨(R Z1189 u8 8),Z3862,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R u100 Z1773 100),Z2446⟩,⟨⟨Z735,(R Z3311 u127 127),Z735,Z735⟩,⟨(R u91 Z1368 91),(R (R Z4092 u43 43) u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R u70 Z1944 70),Z2574⟩,⟨⟨(R Z894 u66 66),Z3512,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1479 u125 125),Z2130,(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u63 Z2823 63),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1073 6),Z3758,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1634,Z2346⟩,⟨⟨Z618,(R (R (R Z3075 u58 58) u59 59) u64 64),Z618,Z618⟩,⟨Z1216,Z4019,Z1216,Z1216⟩,(R u100 Z1839 100),Z2472⟩,⟨⟨Z775,Z3335,Z775,Z775⟩,⟨Z1394,Z4120,Z1394,Z1394⟩,(R u7 Z1978 7),(R Z2618 u59 59)⟩,⟨⟨(R u91 Z935 91),Z3566,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1497,(R Z2164 u122 122),Z2730⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2764,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z3615,Z978,Z978⟩,Z1526,(R u100 Z2267 100)⟩,⟨⟨Z501,Z2875,Z501,Z501⟩,⟨(R u7 Z1122 7),Z3803,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),Z2374⟩,⟨⟨(R u70 Z667 70),(R (R Z3183 u58 58) u61 61),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1274,Z4043,Z1274,Z1274⟩,Z1880,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z824 65),Z3408,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1418,Z4143,Z1418,Z1418⟩,Z2040,Z2649⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2787,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1003,Z3663,Z1003,Z1003⟩,Z1563,Z2306⟩,⟨⟨Z558,Z2900,Z558,Z558⟩,⟨Z1158,Z3832,Z1158,Z1158⟩,(R u100 Z1722 100),Z2412⟩,⟨⟨(R u7 Z704 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1320 u122 122),Z4077,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1915 6),Z2548⟩,⟨⟨(R Z868 u2 2),Z3470,(R Z868 u2 2),(R Z868 u2 2)⟩,⟨Z1456,Z4163,Z1456,Z1456⟩,(R u121 Z2096 121),Z2680⟩⟩,⟨⟨⟨(R u65 Z412 65),Z2807,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1048,Z3725,Z1048,Z1048⟩,Z1617,Z2332⟩,⟨⟨Z580,(R u121 Z2937 121),Z580,Z580⟩,⟨Z1194,Z3868,Z1194,Z1194⟩,(R (R Z1798 u67 67) u107 107),(R Z2459 u64 64)⟩,⟨⟨Z749,(R Z3315 u127 127),Z749,Z749⟩,⟨(R u91 Z1372 91),Z4096,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u70 Z1950 70),Z2583⟩,⟨⟨Z898,Z3522,Z898,Z898⟩,Z1483,(R Z2140 u58 58),Z2703⟩⟩,⟨⟨⟨Z451,Z2835,Z451,Z451⟩,⟨Z1079,Z3763,Z1079,Z1079⟩,Z1638,Z2355⟩,⟨⟨(R Z627 u69 69),Z3085,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u57 Z1234 57),Z4024,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1843 100),Z2476⟩,⟨⟨Z784,Z3351,Z784,Z784⟩,⟨(R u91 Z1402 91),(R (R Z4125 u43 43) u107 107),(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u71 Z1994 71),Z2625⟩,⟨⟨(R Z947 u67 67),Z3581,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1505,(R Z2168 u122 122),Z2742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z2751 u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z957,Z3591,Z957,Z957⟩,Z1512,Z2239⟩,⟨⟨Z460,Z2845,Z460,Z460⟩,⟨(R u70 Z1095 70),Z3775,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1649 1),Z2360⟩,⟨⟨(R u6 Z635 6),Z3098,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u121 Z1251 121),Z4029,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u100 Z1850 100),Z2486⟩,⟨⟨(R Z791 u72 72),Z3373,(R Z791 u72 72),(R Z791 u72 72)⟩,⟨(R u91 Z1407 91),(R (R Z4130 u43 43) u107 107),(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u71 Z2003 71),Z2632⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2770,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z3620,Z988,Z988⟩,Z1532,Z2278⟩,⟨⟨Z527,(R Z2884 u64 64),Z527,Z527⟩,⟨(R u7 Z1130 7),Z3816,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1687,Z2380⟩,⟨⟨(R u70 Z676 70),(R (R Z3205 u122 122) u125 125),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1291 u58 58),Z4050,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1889,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z837 65),Z3424,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1428,Z4149,Z1428,Z1428⟩,(R u100 Z2049 100),Z2658⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2793,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1022,Z3675,Z1022,Z1022⟩,(R Z1584 u127 127),Z2315⟩,⟨⟨Z565,Z2906,Z565,Z565⟩,⟨Z1174,Z3840,Z1174,Z1174⟩,(R u100 Z1731 100),Z2435⟩,⟨⟨(R u71 Z721 71),Z3304,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u91 Z1355 91),Z4083,(R u91 Z1355 91),(R u91 Z1355 91)⟩,(R u6 Z1924 6),(R Z2563 u58 58)⟩,⟨⟨Z878,Z3491,Z878,Z878⟩,Z1465,(R Z2112 u107 107),(R u100 Z2685 100)⟩⟩,⟨⟨⟨Z427,(R u63 Z2814 63),Z427,Z427⟩,⟨Z1057,Z3737,Z1057,Z1057⟩,Z1625,Z2337⟩,⟨⟨(R Z602 u5 5),(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1204,Z3877,Z1204,Z1204⟩,(R u100 Z1830 100),Z2464⟩,⟨⟨(R Z760 u8 8),Z3321,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1387,(R (R Z4113 u43 43) u107 107),Z1387,Z1387⟩,(R u7 Z1965 7),(R Z2592 u122 122)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3547,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1488,Z2147,Z2719⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2755,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z966,Z3603,Z966,Z966⟩,Z1517,(R u100 Z2260 100)⟩,⟨⟨(R Z469 u66 66),(R Z2857 u127 127),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1102 70),Z3782,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1658 1),Z2365⟩,⟨⟨(R u6 Z647 6),(R Z3102 u122 122),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4035,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1858,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z800 1),Z3380,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R u91 Z1411 91),Z4135,(R u91 Z1411 91),(R u91 Z1411 91)⟩,Z2013,Z2642⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2780,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z994,Z3635,Z994,Z994⟩,(R u63 Z1543 63),(R Z2297 u61 61)⟩,⟨⟨Z550,Z2890,Z550,Z550⟩,⟨(R u71 Z1146 71),Z3824,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1701,Z2386⟩,⟨⟨Z686,(R (R Z3209 u122 122) u125 125),Z686,Z686⟩,⟨(R Z1295 u58 58),Z4055,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1900 u69 69),(R u121 Z2531 121)⟩,⟨⟨Z849,Z3434,Z849,Z849⟩,⟨Z1439,Z4154,Z1439,Z1439⟩,Z2064,(R Z2668 u36 36)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2800,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1034,Z3703,Z1034,Z1034⟩,Z1593,(R Z2325 u125 125)⟩,⟨⟨Z570,Z2910,Z570,Z570⟩,⟨(R Z1184 u8 8),Z3859,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1746,Z2440⟩,⟨⟨(R u71 Z729 71),Z3308,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u91 Z1360 91),Z4087,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u70 Z1938 70),Z2568⟩,⟨⟨Z886,Z3501,Z886,Z886⟩,(R Z1476 u125 125),Z2124,(R u100 Z2689 100)⟩⟩,⟨⟨⟨Z434,Z2819,Z434,Z434⟩,⟨(R u6 Z1067 6),Z3752,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1629,Z2342⟩,⟨⟨Z612,Z3052,Z612,Z612⟩,⟨(R Z1213 u72 72),Z4015,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u100 Z1834 100),Z2469⟩,⟨⟨Z769,Z3328,Z769,Z769⟩,⟨Z1391,Z4117,Z1391,Z1391⟩,(R u7 Z1974 7),Z2607⟩,⟨⟨(R u91 Z929 91),Z3560,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1493,Z2156,(R Z2725 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z2760,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z975,Z3611,Z975,Z975⟩,Z1522,(R u100 Z2264 100)⟩,⟨⟨Z474,Z2862,Z474,Z474⟩,⟨(R u7 Z1116 7),Z3789,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1673 65),Z2369⟩,⟨⟨(R u6 Z653 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1270,Z4040,Z1270,Z1270⟩,(R Z1874 u5 5),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z811 1),Z3386,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1415,Z4140,Z1415,Z1415⟩,(R (R Z2034 u8 8) u36 36),Z2646⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2784,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1000,Z3645,Z1000,Z1000⟩,(R Z1555 u27 27),(R Z2302 u61 61)⟩,⟨⟨Z555,Z2896,Z555,Z555⟩,⟨(R u71 Z1153 71),Z3828,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1717 u2 2) u36 36),(R u63 Z2398 63)⟩,⟨⟨(R u7 Z700 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1317 u122 122),Z4059,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1909 6),Z2544⟩,⟨⟨Z860,Z3445,Z860,Z860⟩,⟨(R Z1453 u61 61),Z4159,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2081 57),Z2677⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2804,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1041,Z3712,Z1041,Z1041⟩,(R Z1612 u64 64),Z2329⟩,⟨⟨Z577,(R u57 Z2928 57),Z577,Z577⟩,⟨Z1190,Z3863,Z1190,Z1190⟩,(R u100 Z1775 100),Z2448⟩,⟨⟨Z739,(R Z3312 u127 127),Z739,Z739⟩,⟨(R u91 Z1369 91),Z4093,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u70 Z1946 70),Z2577⟩,⟨⟨(R Z895 u66 66),Z3517,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1480 u125 125),Z2132,(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u63 Z2824 63),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1074 6),Z3759,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1635,Z2348⟩,⟨⟨Z619,(R (R Z3076 u58 58) u59 59),Z619,Z619⟩,⟨(R u57 Z1223 57),Z4021,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1840 100),Z2473⟩,⟨⟨Z777,Z3337,Z777,Z777⟩,⟨Z1395,Z4121,Z1395,Z1395⟩,(R u71 Z1988 71),(R Z2619 u59 59)⟩,⟨⟨Z937,Z3568,Z937,Z937⟩,Z1499,Z2165,Z2733⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2765,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z3616,Z979,Z979⟩,Z1528,Z2268⟩,⟨⟨(R u91 Z503 91),(R Z2880 u64 64),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u7 Z1124 7),Z3805,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1681 65),Z2376⟩,⟨⟨(R u70 Z668 70),Z3198,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1275,Z4044,Z1275,Z1275⟩,Z1881,Z2511⟩,⟨⟨(R u65 Z828 65),Z3412,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1419,Z4144,Z1419,Z1419⟩,(R u100 Z2042 100),Z2651⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2788,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1004,Z3665,Z1004,Z1004⟩,(R u91 Z1565 91),Z2307⟩,⟨⟨Z560,Z2901,Z560,Z560⟩,⟨Z1163,Z3833,Z1163,Z1163⟩,Z1724,(R (R Z2429 u107 107) u127 127)⟩,⟨⟨(R u7 Z706 7),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1321 u122 122),Z4079,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1918 6),Z2551⟩,⟨⟨Z872,Z3472,Z872,Z872⟩,⟨Z1457,Z4165,Z1457,Z1457⟩,(R u121 Z2098 121),(R u100 Z2681 100)⟩⟩,⟨⟨⟨Z417,(R u63 Z2808 63),Z417,Z417⟩,⟨(R Z1051 u69 69),Z3727,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1620,Z2333⟩,⟨⟨Z590,(R u121 Z2938 121),Z590,Z590⟩,⟨Z1196,Z3873,Z1196,Z1196⟩,(R u100 Z1826 100),(R Z2460 u64 64)⟩,⟨⟨Z751,Z3317,Z751,Z751⟩,⟨(R u91 Z1373 91),Z4097,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u70 Z1951 70),Z2586⟩,⟨⟨Z902,Z3524,Z902,Z902⟩,Z1484,(R Z2141 u58 58),Z2704⟩⟩,⟨⟨⟨Z453,Z2836,Z453,Z453⟩,⟨(R u70 Z1086 70),Z3764,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1639,Z2356⟩,⟨⟨(R Z628 u69 69),Z3088,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u57 Z1235 57),Z4025,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1846 100),Z2482⟩,⟨⟨(R Z786 u72 72),Z3352,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨(R u91 Z1403 91),(R (R Z4126 u43 43) u107 107),(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u71 Z1997 71),Z2626⟩,⟨⟨Z951,Z3582,Z951,Z951⟩,Z1508,(R Z2169 u122 122),Z2745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438192 ok2438192)
