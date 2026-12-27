import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2458733 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309867) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 109962437656616) (lf 11208532131) (lf 11208532131)) (lf 21475328048) (lf 141302345474265)) (node (node (lf 1679533) (lf 3490133) (lf 1679533) (lf 1679533)) (node (lf 10920688686960707141640) (lf 128657222615126) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8486430125394151096454) (lf 66527500738633)) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3154468903) (lf 15101206735) (lf 17248919761)) (node (node (lf 981871590655615122) (lf 14228185172) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465886920854) (lf 123709622395033) (lf 3416479))) (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 123157382692916) (lf 95119098552483) (lf 95119098552483)) (lf 1613893) (lf 6913024067)) (node (node (lf 1695919) (lf 3277151) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 136354743648356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128107132035269) (lf 15638241449)) (node (node (lf 118208171548823) (lf 1089553) (lf 118208171548823) (lf 118208171548823)) (lf 11879686313) (lf 1744981) (lf 25233924200)) (node (node (lf 10805813397) (lf 16912539772) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 68725987057755) (lf 3211535))) (node (node (node (lf 319495) (lf 3473729) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 138550679928886) (lf 56627600613411) (lf 56627600613411)) (lf 117111747289283) (lf 13134568226422340206628)) (node (node (lf 1812127763) (lf 3359079) (lf 1812127763) (lf 1812127763)) (lf 129204361715875) (lf 120410282221763) (lf 13355929156955920744490)) (node (node (lf 1261025489527685140) (lf 14362001413) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33538661720085) (lf 120960776315028) (lf 2072763)) (node (node (lf 12819112095) (lf 14362484822) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 123709890977997) (lf 3473689))) (node (node (node (lf 630801) (lf 3408201) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 126457259802696) (lf 127005338427555) (lf 127005338427555)) (lf 56630687883331) (lf 6912794663)) (node (node (lf 83417800140907063963435012) (lf 3342703) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7315234853) (lf 13758980293) (lf 130307900350637)) (node (node (lf 1269787) (lf 1187847) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 119311441764553) (lf 1153060608667254972)) (node (node (lf 123705863954585) (lf 98966247473176) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021021) (lf 9298167940976408625308) (lf 3227941)))) (node (node (node (node (lf 286727) (lf 3211569) (lf 286727) (lf 286727)) (node (lf 1351717) (lf 123156577386536) (lf 1351717) (lf 1351717)) (lf 175925887369248) (lf 123709622460577)) (node (node (lf 253959) (lf 3424599) (lf 253959) (lf 253959)) (node (lf 10920940892388331913224) (lf 125358956118106) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 44535120453641) (lf 15638257893)) (node (node (lf 30238650343447) (lf 3416479) (lf 30238650343447) (lf 30238650343447)) (lf 11879702695) (lf 15101206729) (lf 140753327947984)) (node (node (lf 6241361947) (lf 14630838362) (lf 6241361947) (lf 6241361947)) (lf 101717107875993) (lf 9150562459341049888920) (lf 3547567))) (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 136351522422836) (lf 125905692565667) (lf 125905692565667)) (lf 55530505150531) (lf 106993846205060452603936802)) (node (node (lf 270353) (lf 3440993) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 138553901154406) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7969930299079227113608) (lf 16712016073)) (node (node (lf 118209782145171) (lf 11274616837) (lf 118209782145171) (lf 118209782145171)) (lf 3557187619) (lf 51132995510293) (lf 141303956185305)) (node (node (lf 14832345237) (lf 11275477032) (lf 14832345237) (lf 14832345237)) (lf 1414163272303001626) (lf 68725718605901) (lf 3326223))) (node (node (node (lf 1368199) (lf 3457347) (lf 1368199) (lf 1368199)) (node (lf 56628540137507) (lf 119859250413626) (lf 56628540137507) (lf 56628540137507)) (lf 125907840344261) (lf 130307766132933)) (node (node (lf 10403094675) (lf 3506535) (lf 10403094675) (lf 10403094675)) (lf 1053944579064430763) (lf 1053962173398221003) (lf 59930565189709)) (node (node (lf 101715094462613) (lf 15033171973) (lf 101715094462613) (lf 101715094462613)) (lf 1387137825643986964) (lf 1761367) (lf 138554170359994)) (node (node (lf 855771900802187414) (lf 15033573472) (lf 855771900802187414) (lf 855771900802187414)) (lf 4094074925) (lf 139103053766869) (lf 3195163))) (node (node (node (lf 368669) (lf 3539273) (lf 368669) (lf 368669)) (node (lf 8486285992611741450374) (lf 117661971955796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12027736550504384708614) (lf 15571148966)) (node (node (lf 99516071190675) (lf 3424627) (lf 99516071190675) (lf 99516071190675)) (lf 11611234469) (lf 15906513101) (lf 16980484301)) (node (node (lf 10404224882845128286226) (lf 10201653272) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 170427993702422) (lf 136904298930391) (lf 17249018081)) (node (node (lf 1008894837821472912) (lf 116558433779736) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1135011022429913260) (lf 794655) (lf 3227943)))) (node (node (node (node (lf 548899) (lf 3309875) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 136350717116456) (lf 29140078370853) (lf 29140078370853)) (lf 5570601027) (lf 1153045214430625952)) (node (node (lf 1302673) (lf 3391835) (lf 1302673) (lf 1302673)) (node (lf 101716168335497) (lf 138553095848026) (lf 101716168335497) (lf 101716168335497)) (lf 12101532526851584983048) (lf 16712016103)) (node (node (lf 47832447049751) (lf 3539325) (lf 47832447049751) (lf 47832447049751)) (lf 12819226791) (lf 5704933443) (lf 140753059315888)) (node (node (lf 4093878293) (lf 15301927012) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 6241869907) (lf 3227913))) (node (node (node (lf 565253) (lf 3506491) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 116560447045686) (lf 125906229469349) (lf 125906229469349)) (lf 55531042054213) (lf 59930162520133)) (node (node (lf 1319057) (lf 3260771) (lf 1319057) (lf 1319057)) (lf 58827831894059) (lf 8560262142083443753096) (lf 9150634525732254580904)) (node (node (lf 7896026205551489900678) (lf 12214255621) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3691405331) (lf 12544200348022960848916) (lf 140754200363224)) (node (node (lf 2214846491) (lf 12215001142) (lf 2214846491) (lf 2214846491)) (lf 12819341499) (lf 53332555767837) (lf 3277077))) (node (node (node (lf 79791760533807327459983364) (lf 3227973) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811120685952352403462) (lf 128655343566906) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8412634141899923931268) (lf 129757943210148)) (node (node (lf 29138736029715) (lf 3539307) (lf 29138736029715) (lf 29138736029715)) (lf 3288703019) (lf 7315497035) (lf 68726792429645)) (node (node (lf 101715631349897) (lf 15435874309) (lf 101715631349897) (lf 101715631349897)) (lf 103916265447573) (lf 1540278906820018198) (lf 208915598770236)) (node (node (lf 6509830175) (lf 15436226662) (lf 6509830175) (lf 6509830175)) (lf 8389107741) (lf 123709890928797) (lf 3178785))) (node (node (node (lf 1286289) (lf 3178833) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 126458065109076) (lf 26940786663461) (lf 26940786663461)) (lf 118211393167559) (lf 15503769766)) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (lf 15906250925) (lf 14027448519) (lf 9298226494919463764140)) (node (node (lf 120407194837147) (lf 12080701492) (lf 120407194837147) (lf 120407194837147)) (lf 105015777091751) (lf 136903762043033) (lf 3195139)) (node (node (lf 2885984291) (lf 125354526933016) (lf 2885984291) (lf 2885984291)) (lf 105015911309487) (lf 1576312652178309150) (lf 3408169)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 109963242962996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 13356277955) (lf 7181475939)) (node (node (lf 1433735) (lf 3277149) (lf 1433735) (lf 1433735)) (node (lf 128104984289445) (lf 136354475212896) (lf 128104984289445) (lf 128104984289445)) (lf 119310502125765) (lf 136904835915945)) (node (node (lf 87421443301523) (lf 1089543) (lf 87421443301523) (lf 87421443301523)) (lf 3288703017) (lf 5839151123) (lf 679987)) (node (node (lf 10805813403) (lf 15704580202) (lf 10805813403) (lf 10805813403)) (lf 1116994424628740264) (lf 12765561280206010400794) (lf 3260685))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 125356540198966) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 97926681115943859833552900) (lf 59930430971941)) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (lf 10994736881380318609451) (lf 1486237360156401730) (lf 7315742763)) (node (node (lf 13745439023113) (lf 13422362629) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 119311307415701) (lf 1153058409375531192)) (node (node (lf 253979) (lf 13422960712) (lf 253979) (lf 253979)) (lf 4094124077) (lf 68725718556701) (lf 3277079))) (node (node (node (lf 7379382255801213173892) (lf 3227975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 117661166649416) (lf 100617059377319) (lf 100617059377319)) (lf 1630279) (lf 1892455)) (node (node (lf 29139004497941) (lf 3309933) (lf 29139004497941) (lf 29139004497941)) (lf 3288703013) (lf 6241755205) (lf 15906726117)) (node (node (lf 7969822190145161576596) (lf 16643981317) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442524836) (lf 118761685827734) (lf 1711436585126035516)) (node (node (lf 6509830169) (lf 16644186232) (lf 6509830169) (lf 6509830169)) (lf 103916399665325) (lf 139103053717661) (lf 3457315))) (node (node (node (lf 1417349) (lf 3375445) (lf 1417349) (lf 1417349)) (node (lf 26940786647049) (lf 119861129461846) (lf 26940786647049) (lf 26940786647049)) (lf 127007486173379) (lf 57731273498665)) (node (node (lf 117110136348821) (lf 3449251) (lf 117110136348821) (lf 117110136348821)) (lf 8707709976289488486564) (lf 53331750395977) (lf 843823)) (node (node (lf 120407194820755) (lf 12483354682) (lf 120407194820755) (lf 120407194820755)) (lf 104465954168998) (lf 136903762026697) (lf 3260675)) (node (node (lf 6644097059) (lf 138548666662936) (lf 6644097059) (lf 6644097059)) (lf 105015844126878) (lf 6510223393) (lf 3522857))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 116559507521576) (lf 11476967587) (lf 11476967587)) (lf 21475328032) (lf 141302345474257)) (node (node (lf 918828892453732484) (lf 3539285) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920940892388331929636) (lf 136353804124246) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8486466157489704943750) (lf 66527500738601)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 385067) (lf 123709085556937) (lf 17248886993)) (node (node (lf 1286173) (lf 14362001415) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 136904298930329) (lf 3449251))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 125356405981236) (lf 99517145063587) (lf 99517145063587)) (lf 46734143692867) (lf 6913024035)) (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 138553766936676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 128107668906181) (lf 136904835899593)) (node (node (lf 118209782161559) (lf 1187973) (lf 118209782161559) (lf 118209782161559)) (lf 797232803100295312) (lf 51132995625029) (lf 3080313)) (node (node (lf 12684894365) (lf 10200743953) (lf 12684894365) (lf 12684894365)) (lf 33539064422427) (lf 51133398294605) (lf 3244303))) (node (node (node (lf 581639) (lf 3506497) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 109963645616186) (lf 30239724216359) (lf 30239724216359)) (lf 125907840311491) (lf 13134550210374361710628)) (node (node (lf 5570224147) (lf 3408231) (lf 5570224147) (lf 5570224147)) (lf 129205167022243) (lf 120410416439491) (lf 129758144315562)) (node (node (lf 1261021641035644936) (lf 14362386518) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11363464594523139899412) (lf 118761551593620) (lf 1925339)) (node (node (lf 10671579287) (lf 14630469649) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 139103322218715) (lf 3490073))) (node (node (node (lf 237573) (lf 3424585) (lf 237573) (lf 237573)) (node (lf 127005875298467) (lf 128656283091016) (lf 127005875298467) (lf 127005875298467)) (lf 12027664485213765386246) (lf 13208337187768711561254)) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7315365933) (lf 14832738507) (lf 16980484325)) (node (node (lf 50031738724379) (lf 1105937) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 136903762043093) (lf 17249050873)) (node (node (lf 123705863938201) (lf 100065759117336) (lf 123705863938201) (lf 123705863938201)) (lf 139100905971885) (lf 6510305367) (lf 3309861)))) (node (node (node (node (lf 548871) (lf 3244337) (lf 548871) (lf 548871)) (node (lf 29139809902627) (lf 125355600674856) (lf 29139809902627) (lf 29139809902627)) (lf 1597507) (lf 1153045214430691536)) (node (node (lf 385031) (lf 3473751) (lf 385031) (lf 385031)) (node (lf 97318121824421) (lf 126458467762266) (lf 97318121824421) (lf 97318121824421)) (lf 57729796874249) (lf 136904835916005)) (node (node (lf 47830836387863) (lf 3441021) (lf 47830836387863) (lf 47830836387863)) (lf 12819243183) (lf 8265082710607389065360) (lf 140753327947952)) (node (node (lf 2214830101) (lf 15033171975) (lf 2214830101) (lf 2214830101)) (lf 136901614297257) (lf 9150593986187843141784) (lf 3383707))) (node (node (node (lf 73733) (lf 3359035) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 138550545711156) (lf 125906229436579) (lf 125906229436579)) (lf 55531042021443) (lf 1876069)) (node (node (lf 401425) (lf 3490145) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 136355146301546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8560226109437932765320) (lf 16712016041)) (node (node (lf 118209782210711) (lf 11275378728) (lf 118209782210711) (lf 118209782210711)) (lf 3557187603) (lf 1531274456545771588) (lf 141303956185273)) (node (node (lf 14832607389) (lf 12080021521) (lf 14832607389) (lf 14832607389)) (lf 1414163272302936090) (lf 68725718605853) (lf 3178773))) (node (node (node (lf 1630343) (lf 3490115) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 123157785346106) (lf 56628540203047) (lf 56628540203047)) (lf 125908377215173) (lf 128108474179749)) (node (node (lf 10403111059) (lf 3539303) (lf 10403111059) (lf 10403111059)) (lf 1053944578930204834) (lf 1053962173263995074) (lf 59930565189677)) (node (node (lf 119307280507029) (lf 15033475168) (lf 119307280507029) (lf 119307280507029)) (lf 11363464594523139899412) (lf 5839151175) (lf 2072701)) (node (node (lf 1318945) (lf 15301640209) (lf 1318945) (lf 1318945)) (lf 4094074909) (lf 121510733455517) (lf 3244315))) (node (node (node (lf 630813) (lf 3195211) (lf 630813) (lf 630813)) (node (lf 8486322021408760414342) (lf 119860995244116) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 113812943986883) (lf 127558852591782)) (node (node (lf 117108257235091) (lf 3473779) (lf 117108257235091) (lf 117108257235091)) (lf 12684992683) (lf 14832738501) (lf 16980484269)) (node (node (lf 10404368998033204142098) (lf 11274616839) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396146124410372118) (lf 123709622509721) (lf 141304157634784)) (node (node (lf 1008894837687255184) (lf 117657945423896) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1135011022429913244) (lf 745559) (lf 3260711)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375413) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 138549740404776) (lf 55528357437477) (lf 55528357437477)) (lf 6644342851) (lf 1153045214162190496)) (node (node (lf 1433745) (lf 3440987) (lf 1433745) (lf 1433745)) (node (lf 128105521160359) (lf 125359358771296) (lf 128105521160359) (lf 128105521160359)) (lf 12101532530700077023240) (lf 15638257865)) (node (node (lf 84022336846697872777953286) (lf 3383707) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855780697969082534) (lf 5704933395) (lf 1153051262549885104)) (node (node (lf 6241361941) (lf 15435874311) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 6241869851) (lf 3178765))) (node (node (node (lf 1122437) (lf 3522875) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 117659958689846) (lf 125906229502117) (lf 125906229502117)) (lf 55531042086981) (lf 59930162520101)) (node (node (lf 1450129) (lf 3309923) (lf 1450129) (lf 1450129)) (lf 58827831861283) (lf 1663051) (lf 1925227)) (node (node (lf 7896026205551422750854) (lf 12214902838) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959840803) (lf 1531274456545656852) (lf 140754200363192)) (node (node (lf 2214846487) (lf 12482723857) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 68725987057741) (lf 3162391))) (node (node (node (lf 79791760605864921497911300) (lf 3342661) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 136351925076026) (lf 96218610196643) (lf 96218610196643)) (lf 8412670170696942895236) (lf 127558718357668)) (node (node (lf 46730922074131) (lf 3178861) (lf 46730922074131) (lf 46730922074131)) (lf 3020251173) (lf 5436448837) (lf 68726792429613)) (node (node (lf 119309428072601) (lf 15436128358) (lf 119309428072601) (lf 119309428072601)) (lf 101716973625493) (lf 119311441649815) (lf 208915598639164)) (node (node (lf 2214830105) (lf 15704342545) (lf 2214830105) (lf 2214830105)) (lf 68723570810925) (lf 139103322218701) (lf 3211553))) (node (node (node (lf 1417361) (lf 3211601) (lf 1417361) (lf 1417361)) (node (lf 22542605918217) (lf 128657088397396) (lf 22542605918217) (lf 22542605918217)) (lf 127007486189767) (lf 1908841)) (node (node (lf 99516339658901) (lf 3375481) (lf 99516339658901) (lf 99516339658901)) (lf 12684992677) (lf 13893198023) (lf 876647)) (node (node (lf 102814874558611) (lf 12214255623) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091735) (lf 123709622493385) (lf 3219847)) (node (node (lf 3422855203) (lf 126454038577176) (lf 3422855203) (lf 3422855203)) (lf 105015911309471) (lf 1843297) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 116560312827956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13624713411) (lf 6778806339)) (node (node (lf 1695879) (lf 3342685) (lf 1695879) (lf 1695879)) (node (lf 128105521160357) (lf 138553498501216) (lf 128105521160357) (lf 128105521160357)) (lf 128106595147973) (lf 128108608430249)) (node (node (lf 100615582834835) (lf 1106053) (lf 100615582834835) (lf 100615582834835)) (lf 11215841098488869093392) (lf 6107586627) (lf 203416228479026)) (node (node (lf 10537361557) (lf 16643981319) (lf 10537361557) (lf 10537361557)) (lf 1116994424628740248) (lf 120960977551514) (lf 3293453))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 126456051843126) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 112713432342723) (lf 57731139018789)) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (lf 102815948431523) (lf 1486246156249423938) (lf 59930565173323)) (node (node (lf 18143619768329) (lf 13422862408) (lf 18143619768329) (lf 18143619768329)) (lf 33538661834789) (lf 121510330671253) (lf 1153058409375531192)) (node (node (lf 253975) (lf 14227767313) (lf 253975) (lf 253975)) (lf 4094124061) (lf 105180088500219139439820828) (lf 3375385))) (node (node (node (lf 7379454313395251101828) (lf 3260743) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338443943) (lf 119860189937736) (lf 127005338443943) (lf 127005338443943)) (lf 47833655337027) (lf 7047274595)) (node (node (lf 46731190542357) (lf 3342701) (lf 46731190542357) (lf 46731190542357)) (lf 4094042157) (lf 7315497029) (lf 16980484331)) (node (node (lf 7969822186296669536392) (lf 16644087928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524820) (lf 118761685827734) (lf 17249050845)) (node (node (lf 87046200935750735069642768) (lf 16912449553) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399665309) (lf 8265136760400524181660) (lf 3522851))) (node (node (node (lf 1679493) (lf 3391829) (lf 1679493) (lf 1679493)) (node (lf 57727649128485) (lf 123159664394326) (lf 57727649128485) (lf 57727649128485)) (lf 127008023044291) (lf 66527500755017)) (node (node (lf 6641530511650192507012) (lf 3473785) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1433647) (lf 1513254010118275088) (lf 201217742258222)) (node (node (lf 120409073901723) (lf 13422362631) (lf 120409073901723) (lf 120409073901723)) (lf 104465954168982) (lf 119311307448473) (lf 3285391)) (node (node (lf 3422904355) (lf 98967321215016) (lf 3422904355) (lf 3422904355)) (lf 105015575691422) (lf 53332555735073) (lf 3162411))))) (node (node (node (node (node (lf 548869) (lf 3522861) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 117659019165736) (lf 11476983971) (lf 11476983971)) (lf 175925887369248) (lf 141302345474209)) (node (node (lf 253969) (lf 3359063) (lf 253969) (lf 253969)) (node (lf 10920940888539839889416) (lf 138552827412566) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1646665) (lf 57731139051561)) (node (node (lf 30238247673875) (lf 3375485) (lf 30238247673875) (lf 30238247673875)) (lf 385063) (lf 14027432137) (lf 17248886961)) (node (node (lf 2214830107) (lf 14362402902) (lf 2214830107) (lf 2214830107)) (lf 101717107974297) (lf 136903761928345) (lf 3482023))) (node (node (node (lf 1597603) (lf 3473719) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 126455917625396) (lf 125905424130211) (lf 125905424130211)) (lf 55530236715075) (lf 7181459523)) (node (node (lf 1187857) (lf 3342687) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 128658296356966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128106595131529) (lf 136904835899561)) (node (node (lf 100615985488019) (lf 10200743941) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 51132995624981) (lf 25233924200)) (node (node (lf 14832378013) (lf 10201735192) (lf 14832378013) (lf 14832378013)) (lf 32439015923739) (lf 68725718605909) (lf 3260687))) (node (node (node (lf 1122439) (lf 3522881) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 116560715481146) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182403) (lf 13134568224772871192612)) (node (node (lf 5570256915) (lf 3424615) (lf 5570256915) (lf 5570256915)) (lf 837765199746654370) (lf 981897982156300482) (lf 1941613)) (node (node (lf 1261025489527685128) (lf 14630469637) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387141674136125476) (lf 120960574849172) (lf 1925307)) (node (node (lf 12819095707) (lf 14630920282) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 123709890977949) (lf 3522841))) (node (node (node (lf 368645) (lf 3457353) (lf 368645) (lf 368645)) (node (lf 127005875364007) (lf 136352864600136) (lf 127005875364007) (lf 127005875364007)) (lf 12027736542807803314182) (lf 128108608413863)) (node (node (lf 83418980840616371454885892) (lf 3359091) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 90673421238059478307651620) (lf 14027432133) (lf 15906676941)) (node (node (lf 50031738740763) (lf 1187975) (lf 50031738740763) (lf 50031738740763)) (lf 30239992635415) (lf 119311441764505) (lf 141304224751841)) (node (node (lf 725166411895472272) (lf 102264782405656) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100905971869) (lf 794715) (lf 3162407)))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 126455112319016) (lf 55528088969251) (lf 55528088969251)) (lf 4765294659) (lf 1013430876934635680)) (node (node (lf 385055) (lf 3490135) (lf 385055) (lf 385055)) (node (lf 101716168335525) (lf 128657491050586) (lf 101716168335525) (lf 101716168335525)) (lf 12101532530700077023300) (lf 128108608659657)) (node (node (lf 47832447000599) (lf 3473789) (lf 47832447000599) (lf 47832447000599)) (lf 11745452199) (lf 5839167571) (lf 129757943038128)) (node (node (lf 4093911069) (lf 15033491552) (lf 4093911069) (lf 4093911069)) (lf 136901614297241) (lf 9150593986187708924056) (lf 3178761))) (node (node (node (lf 172037) (lf 3391803) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 102266795671606) (lf 99517413531813) (lf 99517413531813)) (lf 46734412161093) (lf 59930430972003)) (node (node (lf 663569) (lf 3514795) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 138554169589866) (lf 1400875) (lf 1400875)) (lf 8560262138234951729288) (lf 15638012073)) (node (node (lf 6715326495144419672198) (lf 12080021509) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959873587) (lf 1531274456545771540) (lf 141303956054201)) (node (node (lf 8117414157133615939732) (lf 12080783412) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584825526706189451290) (lf 53332555767885) (lf 3195157))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 125356808634426) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 125908377247941) (lf 130307497435301)) (node (node (lf 84672462880915) (lf 3391851) (lf 84672462880915) (lf 84672462880915)) (lf 1053944579064422562) (lf 1679437) (lf 68726792478797)) (node (node (lf 119307817394327) (lf 15301640197) (lf 119307817394327) (lf 119307817394327)) (lf 1387141674136010772) (lf 5839151127) (lf 68726792364093)) (node (node (lf 2214846489) (lf 15302008932) (lf 2214846489) (lf 2214846489)) (lf 8389107765) (lf 123709890928845) (lf 3277083))) (node (node (node (lf 630829) (lf 3244363) (lf 630829) (lf 630829)) (node (lf 8486322024707362447494) (lf 123159530176596) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 118210990497987) (lf 127558852591782)) (node (node (lf 99516339626131) (lf 3506547) (lf 99516339626131) (lf 99516339626131)) (lf 11879686309) (lf 15906480325) (lf 139104127590605)) (node (node (lf 87421711769747) (lf 11275395112) (lf 87421711769747) (lf 87421711769747)) (lf 170427993604118) (lf 136903762043081) (lf 3162371)) (node (node (lf 1335331) (lf 119856968712216) (lf 1335331) (lf 1335331)) (lf 1135011022429847708) (lf 745503) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 100067638165556) (lf 55528894308389) (lf 55528894308389)) (lf 6644359235) (lf 9445746396616225063072)) (node (node (lf 1695889) (lf 3178845) (lf 1695889) (lf 1695889)) (node (lf 101716705222821) (lf 126458870415456) (lf 101716705222821) (lf 101716705222821)) (lf 12101532530700077006856) (lf 15638257833)) (node (node (lf 84023517438318590189256710) (lf 57349) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1450033) (lf 6107619411) (lf 811091)) (node (node (lf 6241624093) (lf 15436144742) (lf 6241624093) (lf 6241624093)) (lf 136901614182553) (lf 51133398278171) (lf 3195149))) (node (node (node (lf 1220741) (lf 3178813) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 119858981978166) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 97926090784102505085681668) (lf 55531981545509)) (node (node (lf 1712273) (lf 3375461) (lf 1712273) (lf 1712273)) (lf 10994520702001000833058) (lf 50032947060803) (lf 7315742819)) (node (node (lf 1253401) (lf 12482723845) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 121510599237829) (lf 140754200232120)) (node (node (lf 270367) (lf 12483436602) (lf 270367) (lf 270367)) (lf 1548349) (lf 68725987057693) (lf 3211543))) (node (node (node (lf 110512261243017) (lf 3162439) (lf 110512261243017) (lf 110512261243017)) (node (lf 100616656707747) (lf 138550948364346) (lf 100616656707747) (lf 100616656707747)) (lf 8412670172895966150788) (lf 129757741613220)) (node (node (lf 46731190509587) (lf 3195245) (lf 46731190509587) (lf 46731190509587)) (lf 4094009387) (lf 6241787981) (lf 13429720636300764741676)) (node (node (lf 6789122479188201341064) (lf 15704342533) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 14497276102) (lf 1711436585126035516)) (node (node (lf 53328528777241) (lf 15704662122) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810909) (lf 139103322218653) (lf 3277089))) (node (node (node (lf 1679505) (lf 3342673) (lf 1679505) (lf 1679505)) (node (lf 26940786663433) (lf 136353669906516) (lf 26940786663433) (lf 26940786663433)) (lf 127008023060679) (lf 66527500755045)) (node (node (lf 117108525703317) (lf 3408249) (lf 117108525703317) (lf 117108525703317)) (lf 15906218149) (lf 114363102478534) (lf 7181492271)) (node (node (lf 120407060603027) (lf 12214919222) (lf 120407060603027) (lf 120407060603027)) (lf 101717107859607) (lf 136904298930389) (lf 3227907)) (node (node (lf 6644080675) (lf 128653061865496) (lf 6644080675) (lf 6644080675)) (lf 105015844192430) (lf 6510321745) (lf 3457321)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 117659824472116) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 13624729795) (lf 6778806307)) (node (node (lf 1433759) (lf 3162463) (lf 1433759) (lf 1433759)) (node (lf 101716705222793) (lf 126459138850916) (lf 101716705222793) (lf 101716705222793)) (lf 119311039013063) (lf 16712016101)) (node (node (lf 118207768879251) (lf 139269) (lf 118207768879251) (lf 118207768879251)) (lf 11879702701) (lf 6107586579) (lf 2039929)) (node (node (lf 12684861595) (lf 16644104312) (lf 12684861595) (lf 12684861595)) (lf 1116994424628641944) (lf 1810525) (lf 3326221))) (node (node (node (lf 73735) (lf 3408193) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 128655075131446) (lf 1368103) (lf 1368103)) (lf 117111478853827) (lf 59930162274341)) (node (node (lf 3422724115) (lf 3506533) (lf 3422724115) (lf 3422724115)) (lf 129204227498147) (lf 1486246157188956235) (lf 59930565173291)) (node (node (lf 18143619751945) (lf 14227767301) (lf 18143619751945) (lf 18143619751945)) (lf 33538661834773) (lf 120960776315076) (lf 2072811)) (node (node (lf 10805829787) (lf 14228267092) (lf 10805829787) (lf 10805829787)) (lf 8389107771) (lf 105181121531399715726917660) (lf 3408153))) (node (node (node (lf 237585) (lf 3342663) (lf 237585) (lf 237585)) (node (lf 127005875314855) (lf 123158724870216) (lf 127005875314855) (lf 127005875314855)) (lf 56629748359235) (lf 7047274535)) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (lf 7315267629) (lf 7315628109) (lf 15906726093)) (node (node (lf 7969822190145161576584) (lf 16912449541) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167217803412) (lf 14430027926) (lf 16980484285)) (node (node (lf 88521357631641) (lf 16912621692) (lf 88521357631641) (lf 88521357631641)) (lf 139100906021045) (lf 9298167940976811278492) (lf 3178789))) (node (node (node (lf 1417373) (lf 3424597) (lf 1417373) (lf 1417373)) (node (lf 57727112224777) (lf 125358687682646) (lf 57727112224777) (lf 57727112224777)) (lf 127008023109831) (lf 66527500754985)) (node (node (lf 7822122132367603810436) (lf 3506553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719399) (lf 1513262256791060496) (lf 17248919785)) (node (node (lf 120409073868947) (lf 13422878792) (lf 120409073868947) (lf 120409073868947)) (lf 101167352037526) (lf 136903762026649) (lf 3326211)) (node (node (lf 6644129827) (lf 100066832859176) (lf 6644129827) (lf 6644129827)) (lf 4094042145) (lf 1585320401323032608) (lf 3195179))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 155655) (lf 155655)) (node (lf 93469629776035) (lf 119858042454056) (lf 93469629776035) (lf 93469629776035)) (lf 21475229728) (lf 141302345441489)) (node (node (lf 385041) (lf 3408215) (lf 385041) (lf 385041)) (node (lf 10920940892388331929608) (lf 123159932829786) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 40136939708425) (lf 66527500509225)) (node (node (lf 47830433718291) (lf 3391869) (lf 47830433718291) (lf 47830433718291)) (lf 11879702699) (lf 15101206733) (lf 15638077617)) (node (node (lf 1946378261) (lf 14630469639) (lf 1946378261) (lf 1946378261)) (lf 136901614297269) (lf 8265118743802991411352) (lf 3514795))) (node (node (node (lf 873787397950718084) (lf 3506487) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 128654940913716) (lf 99517413499043) (lf 99517413499043)) (lf 46734412128323) (lf 7181459491)) (node (node (lf 139273) (lf 3408225) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 136354877866086) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8560262142083443769540) (lf 128108474212521)) (node (node (lf 118208171532435) (lf 10201636888) (lf 118208171532435) (lf 118208171532435)) (lf 3959857203) (lf 46734814781461) (lf 25233924200)) (node (node (lf 12684861589) (lf 11274616849) (lf 12684861589) (lf 12684861589)) (lf 1414163272303001642) (lf 51133398294557) (lf 3293455))) (node (node (node (lf 1237127) (lf 3547567) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 117660227125306) (lf 56628540153895) (lf 56628540153895)) (lf 117111747322053) (lf 13134568226422339960868)) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (lf 1053937981860438178) (lf 1053955576194228418) (lf 68726792478821)) (node (node (lf 1261025489527668744) (lf 14630821978) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136125460) (lf 990910679573102740) (lf 1794235)) (node (node (lf 12819095703) (lf 15033171985) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 121510733455565) (lf 3162395))) (node (node (node (lf 630789) (lf 3490121) (lf 630789) (lf 630789)) (node (lf 6715398561535624495238) (lf 138551887888456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12027736550504451858438) (lf 15571148998)) (node (node (lf 86321931657363) (lf 3391859) (lf 86321931657363) (lf 86321931657363)) (lf 11879686315) (lf 14832771277) (lf 15906676909)) (node (node (lf 50031738707987) (lf 10200743943) (lf 50031738707987) (lf 50031738707987)) (lf 170427993702438) (lf 123709622509769) (lf 17249050849)) (node (node (lf 1008894837821505680) (lf 109961363914776) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 851282596235411612) (lf 794711) (lf 3211559)))) (node (node (node (node (lf 548883) (lf 3277107) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 128654135607336) (lf 55528894275619) (lf 55528894275619)) (lf 5033730115) (lf 1153045214430691488)) (node (node (lf 1215997190170869766) (lf 3539287) (lf 1215997190170869766) (lf 1215997190170869766)) (node (lf 101716705222823) (lf 136354072559706) (lf 101716705222823) (lf 101716705222823)) (lf 12101424440460528091144) (lf 128108608659625)) (node (node (lf 47832446984211) (lf 3506557) (lf 47832446984211) (lf 47832446984211)) (lf 12819226795) (lf 6107603027) (lf 140753327751344)) (node (node (lf 6241394717) (lf 15301640199) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 1794139) (lf 3211529))) (node (node (node (lf 303109) (lf 3440955) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 109963377180726) (lf 125905692598437) (lf 125905692598437)) (lf 55530505183301) (lf 57731139264549)) (node (node (lf 1187977) (lf 3539297) (lf 1187977) (lf 1187977)) (node (lf 58827831877675) (lf 138555109113976) (lf 58827831877675) (lf 58827831877675)) (lf 8560262142083443769480) (lf 136904835670185)) (node (node (lf 7895918115861830975622) (lf 12080685108) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691405347) (lf 1531270608053633044) (lf 136904835801273)) (node (node (lf 1302559) (lf 12214255633) (lf 1302559) (lf 1302559)) (lf 1414162721943142426) (lf 68725987057749) (lf 3227925))) (node (node (node (lf 79790579942186610048679940) (lf 3195205) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 126456320278586) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7822338331541218279556) (lf 129757943210180)) (node (node (lf 1220629) (lf 3457387) (lf 1220629) (lf 1220629)) (lf 1417261) (lf 5167996997) (lf 68726792478765)) (node (node (lf 119309428007061) (lf 15301910628) (lf 119309428007061) (lf 119309428007061)) (lf 103916265447589) (lf 5839052823) (lf 208915598770268)) (node (node (lf 53328528793625) (lf 15435874321) (lf 53328528793625) (lf 53328528793625)) (lf 8389107757) (lf 139103322218709) (lf 3522845))) (node (node (node (lf 9887797121271134814212) (lf 3342667) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 125358553464916) (lf 1384489) (lf 1384489)) (lf 127007083520195) (lf 127558852591782)) (node (node (lf 117108525670547) (lf 3539315) (lf 117108525670547) (lf 117108525670547)) (lf 12685025453) (lf 15906611405) (lf 139104127590573)) (node (node (lf 102815008792731) (lf 12080021511) (lf 102815008792731) (lf 102815008792731)) (lf 1396146124410372118) (lf 119311441666201) (lf 3187075)) (node (node (lf 2617548835) (lf 123155503644696) (lf 2617548835) (lf 2617548835)) (lf 1135011022027194524) (lf 712735) (lf 3375401)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 102266661453876) (lf 55528894341157) (lf 55528894341157)) (lf 97322144410151951708749891) (lf 6913040483)) (node (node (lf 1302663) (lf 3195229) (lf 1302663) (lf 1302663)) (node (lf 97318121808009) (lf 128657893703776) (lf 97318121808009) (lf 97318121808009)) (lf 114912455614661) (lf 136904835915977)) (node (node (lf 84023517546408279781031942) (lf 1105925) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3288719401) (lf 5839151171) (lf 811059)) (node (node (lf 85837127663781805736280084) (lf 15704342535) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 833265998702641304) (lf 6107586587) (lf 3244301))) (node (node (node (lf 1351813) (lf 3277117) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 123157516910646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97926681079912863791333380) (lf 59930430971973)) (node (node (lf 1204243) (lf 3391845) (lf 1204243) (lf 1204243)) (lf 10994736874783114616866) (lf 58829979607107) (lf 7315742795)) (node (node (lf 18143619768341) (lf 12483338298) (lf 18143619768341) (lf 18143619768341)) (lf 92484965266054652776169490) (lf 121510599237781) (lf 136904768684216)) (node (node (lf 2080595991) (lf 13422362641) (lf 2080595991) (lf 2080595991)) (lf 4094124085) (lf 68725718556749) (lf 3227927))) (node (node (node (lf 6198790635083801870468) (lf 3211591) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 116561655005256) (lf 127004935774371) (lf 127004935774371)) (lf 8412670172896167501956) (lf 1062977070777794724)) (node (node (lf 46732801122323) (lf 3244397) (lf 46732801122323) (lf 46732801122323)) (lf 7315234859) (lf 7315529805) (lf 13429788191944845393964)) (node (node (lf 7969714099905612644488) (lf 15704563818) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 14497276054) (lf 1711436585126035516)) (node (node (lf 6509830173) (lf 16643981329) (lf 6509830173) (lf 6509830173)) (lf 95509714816837451367415836) (lf 139103053717709) (lf 3326241))) (node (node (node (lf 1286277) (lf 3227987) (lf 1286277) (lf 1286277)) (node (lf 57727649128487) (lf 138552693194836) (lf 57727649128487) (lf 57727649128487)) (lf 118211393151171) (lf 57731273498697)) (node (node (lf 117110136316053) (lf 3424633) (lf 117110136316053) (lf 117110136316053)) (lf 15906349229) (lf 1712209) (lf 876591)) (node (node (lf 102815008776339) (lf 12482723847) (lf 102815008776339) (lf 102815008776339)) (lf 105015642742935) (lf 123709622493337) (lf 3252619)) (node (node (lf 3422871587) (lf 136349643374616) (lf 3422871587) (lf 3422871587)) (lf 105015844192414) (lf 6510321697) (lf 3506473)))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044227608580) (lf 119858847760436) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 111063963566275) (lf 7181492323)) (node (node (lf 1695903) (lf 3244383) (lf 1695903) (lf 1695903)) (node (lf 128105521225897) (lf 128658162139236) (lf 128105521225897) (lf 128105521225897)) (lf 119311039013061) (lf 15638241481)) (node (node (lf 100615985504407) (lf 1187845) (lf 100615985504407) (lf 100615985504407)) (lf 11879702697) (lf 102157552558725185994768402) (lf 25233924200)) (node (node (lf 14832345243) (lf 16912449543) (lf 14832345243) (lf 14832345243)) (lf 1116994424494424216) (lf 53332555817045) (lf 3162383))) (node (node (node (lf 188423) (lf 3440961) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 136351656640566) (lf 30239321546787) (lf 30239321546787)) (lf 125907571876035) (lf 13134568226422340206660)) (node (node (lf 5570207763) (lf 3539301) (lf 5570207763) (lf 5570207763)) (lf 102816082649251) (lf 120410416455883) (lf 7181459499)) (node (node (lf 10330320810210796666888) (lf 14228168788) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 29140480991253) (lf 990910679573102740) (lf 2072795)) (node (node (lf 10805829783) (lf 14362001425) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 123709890978005) (lf 3424537))) (node (node (node (lf 368657) (lf 3375433) (lf 368657) (lf 368657)) (node (lf 100617059360931) (lf 125357748158536) (lf 100617059360931) (lf 100617059360931)) (lf 56630687899719) (lf 6913024039)) (node (node (lf 46732801187861) (lf 3309935) (lf 46732801187861) (lf 46732801187861)) (lf 4094009381) (lf 14027432139) (lf 15906726061)) (node (node (lf 7969822190145161560200) (lf 16912523388) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366241058964) (lf 123709622509781) (lf 16980353213)) (node (node (lf 123705863954589) (lf 92369177608216) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021037) (lf 9298154428528259072156) (lf 3195173))) (node (node (node (lf 1679517) (lf 3473749) (lf 1679517) (lf 1679517)) (node (lf 57727649128457) (lf 126458199326806) (lf 57727649128457) (lf 57727649128457)) (lf 7896134315035445444742) (lf 57731273269289)) (node (node (lf 7822230220957683957892) (lf 3539321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 401455) (lf 14027448521) (lf 15906709713)) (node (node (lf 837756402579759250) (lf 14227767303) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552431766) (lf 136904298930377) (lf 3350935)) (node (node (lf 87650737709102135901454371) (lf 102265856147496) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 175925887369248) (lf 123709890961617) (lf 3260715))))))
set_option maxRecDepth 524288 in
private def p2458733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19cc5bf4b7590f62d9e3c087eb91ea1c8a3bdc65d12a219cc180c23d0cd1000e0028929047a06dc08180630006000448a8b751262045c3da87b90ee61dec3e487eb02d209341808b9916ce24b25cdc8f5121220541a44b9987060df25bac941000a24a40db810306ca2dd44ac86ab16fd2e5e3c38880972b00c4017802b0c8622dc3c0886109222e4e22c8558972314bc5c7c8bb11c621fa5c6c349171722045c4c8ad10352e1e484887a970b0e4439b4b838692190c5c0caf510312dfe0ec894916fb15a45914b7983b225225bac92912822dd411e8b7712a2092c4a08b7712a22dc44a6892900c62474017802d0002245439288f311ea1e2c3c0882b102a0d24496823116f2023c3d087730f9205a41d383bd12ba2dee371865096f325045bb895100ca24740018915011e1e843b987fd0de60ada5bbc3a3127200c4015866d08b22cfc2484b758d2a25445ba8b718c2e2dc25bac6a112992dce58b88f296e300c40178b6f8c862db6582872496bf16843a94b558c2e190a597c8650687238c47d4005836e040c1a1800516be04344988b2f12b208f4031891d000224545aa8b5c96cb1d044ae4b55965624b45aa832716c92cbe339823d0cfa2cba5b5c78b16d323cc39147e991e21fa25afc005068608f40db810300c6000448a894110b225645af8931022e2cac3da892d0ee61f240b48b67864e2d245b2c8130f1620ac5b1c3b7074d2d8633f893903b215b4591894896bf08f43398b5b848e2cbe334895090b319f45ad8950800b0d0c11e81b70206018c48e802f0056000448a8005021a24c442c8959165e0a243f88781102a2d545aec1690f921dcc3d08305011d2d565958b4912592cbe11e893105fa2cac4968063123a000448a808f0f421dcc3e48b2f02d12ce61d38b318f1620aa42cc02f00562ce40db8063123a000448a82fd10b22b06560816890b7247c48b83f307e2028a42cc2fd000a0d0c09a8917123e00a41378057036e019c031891d006200bc016802b00022454047879f0f421dbc3b988710f921c9c0b588f311ea23ec28a878b0f021e14415887b116e21941fe81d9074e252427e8717092a14bc3218939127a25342848573166100160db81030002245442c81170f6e1ee43bb877b0f461fac42d800496930c9c5a0c02f005a0d22597c32707fa2d543c58b2e967b11d45a04005923a24540028245011d2ce61448b35967a1fd2598c69f04a3112c2584005928208f4018802f00560014001891512a209441d182fd127211a41448491074a1fda42cc24710b22cd44ac4b2f90560ff41d34b2d869224b258fc68b0e61216608181b7047a090c123895112820e8c49c891d006200ac0028915011e1e8c3bb88590e4e11a447e8491074b1e1c43343a3806200bc0168b2d08ea23d45a08781127a21ec45b852f0e2a190c59c4343847a06dc081802f005a0c0458f83a507462cc45a4824712622cbc33e8959165624b41a188150f0220f42004b4d8af21cc2597c931036e2c7c1d183a502062cba5a4cb31036e0c0448e8003122a2d345a44b2f805e00b401582890fe21fd43c08785102a23ec5974b4d92a208f40868b4d0ce619a25adc6730d0e24e45a9c4750cd92d364a08951123a00c4017802b000a245414487f50fee1e143c388fb10ce2cb449c8491011e11a43d18b4591e22162596cb2116592cc60db8301163e0e8c1d2823d02060194031891d0006000448a8277166205ac5a28931169a250428a8b5316aa1e2c472808f0f421dcc3fe82b716b3187c38d4b5788be12425aac02f005a204c4798b2f86862cbc4964b5386022d4648e8003122a2d261288b490fd12d3e22c866c969b0c0448e8001122a152408b8b4b8f6e2d263bb8b478f46023a5a2c063036e00041808b3102d609dc081891d006200b40158005122a0434123894112a22cd44ac808f0f461ddc42c872708d223d447d87810f0a21ec4328491127211d45a0893d1687143c2974b418ac2156259fc865167b1e1447d872496771e2c479872496732534346866c966f1c94581cb0310292cd64a08b2996522542599c50f12792cc6180891d122a2b0656087c8965f2cac596c72712b12cae1c3837c965307644a48b278ad22c963488b238ed21cc2590c4750d2e19b258fc06500c6000c0008169056a2c763e687ff91ba1ffa58dc32707860d1258cc325048e0d243318813162f244c4604b158862190a589c6170c812c46287871a961f158c2ab4b0d8ca6194427686e701052c2e329865109da113a584c2570d3219b2583c9130fdd2c1645b8b03921223d2580c9ef01ba288257fc825118f238c4634afd8492092c561cac300252bee067852c95f3082432a4af7885618fa57ac78511752bce086836895e310c42954aef848e0d9a576c781102a0d1a575c78110f614b2574c78b10f12b9e339873095af004c10b8ad695cb15bc2ac4ae380de076c3ca89030fa52b863d08adf80de1dcc3ca4add8ede035c3b6c76d00252b6e06f8ad980262b5e037876d12021e4a56ac36715a723cc568c913103d2b2e565879e959f1bac0414acd8dd2020a565c90110e12b261e68750958f11d42aa4ac588622972561c08f0ee2240c3d04ac18ee62afe3d0808e957b1d3c55dc78312152ae6472891311e52ade0918558956b09743364ab381ee150a558c0350192066c0bf80910105) (q (ReplayFast.packedGroup 6 0x207c43d87c3028e07644a48c1d0abe24f42978b430e32247448a83670be20c143d4c8a50eff023c3bf87a890cf1fd44328bc68fef0f0c1d4461582062cb408689310216309c30a802f005a1fdc0ec89490aea24f45e4892d178222043c3881b0ee70d341e687728fef00b401581470f821e143fa8865178e24b45608c250ee70edc3b9461592622d440ec894903962fc44968031005e00b401587350e622f7c1c58673127224a461482890fe21fdc3c08787102a21ec433834d092a0f3427b895d0c2a16742e78533127930a6339802f005a0ff41a688190d221a743c28951129a22ec5aa4b51805600b40a387c10f0a21943fa8931006200bc39a873117be0e2c3398939125212441428289062e117c5a84c278bce2f2a612c3cd15812fde5fb8532965b25045968c1e9847205443d834918431c6429747778fe200bc015867317aa1dda596c5691292158c596893c983f040c60ec55712812cb6018802d005607640a387bd0f0221ec29985af0b3e2cb44ae4c1b8832120260cc4590ab9305e1c38736982b040c5874c1397f62d52608c6e50105303e47f82850ff31e243fc4c0d8db21c323f9c8f90fe5302e1c58c098d561cda603c34d180b2d943a94c0397222c525aac031005e2d52600c44b0c9d2b3e3748ace96cb2aec40b477396ca24d2031cabb10f9000e0db800300c61dca5ffc6170cc52ff65e0893c979b09743344bc7806200bc0158b2b070e08f43998673179a0a145e3893880c700ac01681470f7e1e0c41f806297932cac11e8bc880c7101c031891d000224542f582ff17a12fee5f287f08ee71dcc001802d0056051c5f9c7c30f0e23f43914ac1805e00b40158147069a1f265f687bc8ee7256403181b7000224545608363022e1ed43b987c902d605a44a0800317e52fe618880a297ef21f42fe8bf58f0622a25f9c031005a00ac0a387bd0f7e1e043c1881510f620fc5a4892d17e62fc42b48563129224f42cf853297e7100c1de895d0eca17944a44bf1870e1cd25f7cbed10792f36017802b0ce61abc5e64bed921220525f5c67b0e492fa6355873297cf21845f2c909116d1fbe56887ee97c723f45f0c8ad0f852b06560894097bf1aa43984bdd888e14f25edc81f122620ea5ecc78311ed1f1e48087c697af0ed42014bd58d221aac4a8824712512ee63578b84958324c4001802d00562b040a34b2d8e7e2512560c7c30f0e23f43de878110f61eec3c5881f020600c40168ac106ce1c8c38c89590a5e2c3c49e4ac1836e0d94596895d0f7e1e0c41f8063123a000448a8403080e0ef417e8ac0965b1f0c3c388fd0f7e1e0c41f8063123a000448a8bb90e46256459685691292101c17e8bd38bca2f46047816b0f422f3e48187c8965b1ef43c08815005e00b439a8731177a24a41c88b2c977b091c34889509773101c17e8063123a000448a808f0f421dcc3e4816b0bca1d9c4a44777850a1aac494400383b225243bb810d1262000c081802f005a2ee44ac8bbd12ba2f2c5e4892d179e0f341a64bcf805e00ac40a881b0f021e1c3f88881178224f42ba87350e620e2c3398bcd850a24a25e5c76912912f06018802d177d2ef6081802f005a2ef45e58bc112592f2e3b28bc9806200bc016802b16560e1c39a87330aea15fc339893d12721434297887b0f021fc44308285178f1244494845f04ba25425e2c69d0e612f0e226808297830d341db874112692ef63b28031005a206c3c38881177a24a41c587350aea24f45dfc50d0a5d2ef640d8787110220543c087f10eca00c4017802d00560a1433987310a9a15d4297893c97770e1c1bd4bb98eee07640db806700c600c401680010e4623d43c0887b120e15342f5852f128a05ac3e3876f0e8e1cfc44a893512ba16ec5dbc3bd0ea52ed63c287f497671c6c409891311c92ec6220853c975f1bbc0414bad8b5e14ca5d5c47b0ab92de63a98ae791ea1e8e48489068eef25043bb8959000606dc0818063000224543d18931022e1ed43b987c915ce05a25b0c5630e6d2b9e5b0892915ce2de25d2c5630e692b9e017802d005615a4594892d064e0d2440a87810fe21da4573828496530e1c5944b43806200b45a14b61871607644a4856916531da439a48c18d221cc23d1c7a312522ca4460867316c12306018802f005a00ac14287ef0fe21e2c3c0881f118221ec1b387170e32198c2978459127a158c2ac4b958ada1cc23d1cb7f125a1e8c4a88699170a15a45bc4b7f805e00b4192834906ce2dae56888128f472de42b487a3064a24b440ec6ab17091e8e017802d06ce207c3c58813069224b45c28b7f0d5e1a9449c894d0c2e2e523bbc941000606dc0818063000224545b58931022e1ed43db87730eee1f243d18169103a25445d28929173e19cc3438939175311d43334ba584ba2e644968327005e00b412e8ba4974f19f45cfc02f00562cd659a828486870d0c3fa481d923a245440e4b6b96d61c640ec89490e4600c401688f50f0221ec297800512792dae1b38b5d96d6207a002c55f0aad000e0818005000604344988929047a2e7c08181b7000a000c086893112522e9c11e8063123a000448a8b99125a0c9c5ae4ba7800a000c0868931125208f4081802f005a2e965cc892d17470d245d0cb6710292e7e4ac838b06f92e763d0881d8df2023a3bdc7891039000e3bd800296ff) (ReplayFast.packedGroup 6 0x1c9447d87850fea00c4432849108b22d5c4a88c2905091dce2b2855887471ddc1d1892d005e00b43b98722874720544948777000224941d18941116e2544612893d0af603dc48e48b78eee0004492867d16e230bc4a6893d089615ec55943a38746000449281030ade22dc4a88b5188ea156245bc81512521ddc33e88b6967f1a4c33448b7902a24a43bb8103005e00ac45b8721126223ec3c28b3f06f90e8e3bb881512520004492802f00560e1449883a31282309449e857b01ee304c39288fb0f0a1fd4142824712a224763498b5087471ddc0008925070a24c440a8929020600bc015891d0e4a22dc47d89510f0a0e8c59fc7f5047a0a1248ec81512521ddc339867d1752254245bc777102a24a4017802b048e2cd242cc6950e2520563bb8815125a2f1c4988001124a0e2448e4815800224941c7885b1282205449c88590eee309449e80f7006200bc0158723167e23d447d89510f021e1445b88650d2a2e7c4a686810c8e12545e0c6c509ee1c225cfc23106b9247640a89390eee216c4a08c2d167e254242dc001124a24745bb48158eee00044928bc1128220542bd885a902b2f044a08777102a216e612893c902b307c4968777005e00b442d87210ee723d43c088150ee5216e000892500aa040c60f892d186605740ad81a110b619cc00089250206015460f892d186605743bb81e1173e254461a891f122e11cc0518c3784b619a242dc777123e079c5e3809f0e4624c447f877b10b530ce3bb80011866249261ac509095d2e7e2848b9e98670e24618cbc71261307e0008925186215ec60f4c31800224940818055071e056c07b8c1f927a2f044a08c250eed307647a871e9783000449281030ade155a5dec25d06f92e9e5ec871e96cf238c4324b3f96ae19ec59f48598eee21644968ba7127a2d9c60e485b8206216a5d3c77710b224b4017802d174e250439188f50f0220541a683cd12ba1d9c5de4ba78002249408185650aad2e7e33986750962112c4a6487b8d8a193a42cc8590ce61ddc0008925006200ac5d3872711ea23ec3c0878510f6219460f8bc1127a15ec49c8b570922254422c869512522e7c614c23d0ce1307e6148ba790b219cc3bb8ba7127a307c617c78717812e9e42c86730eee00044928103123e245c01480f716ee250439088fb0f0a21945d3815b0a86129449c805b16ae1a544a84ba78ce61ddc39088fb0f0a21940008925006200ac1c2838f126224a45d38b9f12a208f4349893909221164338485990b21ddc000892518521c8c47a878110f62f0449e8577177930b63bb810306fa08f412e89290d0e2e7a615c9550d8e25325abc031005619ec5ab4c29800224944a0891d8ade15ac2b289391292247449e4c2785fe101a48ec777020600c4016802b0e4623d447d87810f0a21ec43285330bea24742ae4c258e462f045ebcb8711e91e1e44087210f0e23f242cc8590eee0004492810316ee250439188f511ee1e043c1887b107e2f0449e80f702b20d6c0e58bd696ef040c2ab48598eee0004492803100560e141c78931125221645d3872312a223d447d87810f0a21ec4328b7712822f0449e857b18492dde3bb8001124a15bc5bb8687127121663bb8001124a0e3c4948385126200c40158ba70e46254447a88fb0f021e1443d87f510ca21644a08bc1127a03dc5a88c2592721a1c2488b9f08b2308e11e866e96a3301c4a6868306022e7a42cc77702062ddc42c823d16a215625bbc77702062e7c11e8b7698271a0c4a68c078896150a5fec3930e692f2e1c9873296b72f044a04acd847a0df245dc5710e6d1dde4ac8b5b000224943bb892d1796250456687330e6a22ec5fe4acd805e00b41c68395126224a41928349102a206c3c087870fe22204566873117fb15f45fe4bcb800224942b88735000224942b88777125a00bc016838d072a24c44948325069220543c087f10e622b36017802b0ce62b325adc95917961ddc4968001124a2d6c2be8c0696b72d6c3bb892d0e6e1d8c6094b7f8d521cda5adc777125a0004492838d072a1cac498892916fe08f45ad4c07927a1d8c603895c983b00c4017802d1845301e1e685af180d216e5a4893510b60dea609c02f005a25741e68bd517020d32603c02f005a301a444c3cd16bd2216017802b048e19fc142486791f22222415c91311091dde4158001124a0e4c0818c130e661cd42be893d178221ec43f87810f0a1ddc4338930917721fc3c288bb17a9304e613882a977b179c4a44acd977a0a12415c941000224941c985710e6e040c5668931165608f4339802f00561aac415892897ab19cc348869d0f171e2c4a84acd8d5624a4339802f00562f54415c6910d3a0a144a88c1312991e2e5aa894c8c2b08c4350865080070f941f18acc800318544ac80010e4623d43c0890711e61e2c41580030bd6251439f87470e86257449a8955077a1d445e4c6b907552f1e017802d17470c945d14b2d84621a8436c8650923b116424740018c2a256459689410206019c48e8031005a00ac00089150e4623ec47e87850f0e21943e181470366076408b89490f661dbc43885570ace24e42ae845909fa123a44ec90111392eb6018802d17592e9e1238ba696a300bc0158ba7050a2544343847512712cb630a8109020625644a08031005a00ac39188f311ea23f43c587810f0e))) (q (q (ReplayFast.packedGroup 6 0x190a636c5db18da2d5c2e18d2c98db176c6418caf0d3a274405a80b30e1a1b646364caf816a02cc03980750e8627543788caf0e1934c6363874e9907176c3a18c82981b02d40598c0c84a315e41284cc380c614aa43ec8f910f9320e3488c8316ae1cc43b48d2c9907330c5ab8c830c0234b62f389c8917323e445c4b578bb61cfc5ab47bf91f21efa5abcb571a6227644e0807100ea158c2b485e096af16744ee8b57136227042ab81031a5a34dc4d64d2d8bb634b42df89c91a6227644e08b571a1226942ab810313ba26c40ec8747136a0ef4196840317b60da2696cd3113b202d4058807100ea34b42f04d37864a34746264b579a62276469b85f30ed22d5a69bc9c11a6227642ed807100ea167469b85e09a771a7439b4d3793ba158c67a89a51392076469b4d398c2e19e46704d378e8e26d45db83bd1a17241c4848d0a90c723e44314d319a1a34c2699c561158d34c639189dd0b3a23d448489070bb62edc6924d298e862752692c747136934764858d1790460da2686c73f0bb520a6423882898d31164634475b83b217f22edc0b5016201c403a8d170eb6176c68e85de8f87231c445475b8eb6173c686475b816a345c058807100ea1774309876913b21f0c33980b51a2e27143ad89cd015e1a0433a89b913a212bc23a8d269a4702d40598d328f8702d468b80b100e201d42ee86130f86346a690c2570cd11f0e3ad89cd13ba167439088f51212241c3a78bb70d8e34944da475b9a2e1d6c03880750bba177c4ee8d290b3a34bc4ec8d3113a22cec3e189ad1a0a1c823e1c59d0f852cee339867b1a411f0e69889d113b227744b280950aaa155c08187c31a4612023e1c41908da150c4dc80cf01ee19ec4d2872111ea23f448488ad120e1f0c3a781430d8a013459d864e9a6327644ee85550aae11d44dc8c5d135a1a2408189dd13b202d40598d3113521a1c39088f51212241c69ac74f1a671b143864d31816602bc118865105560a943628383047a1d3c4d8890b10460db2697c0b5016234b63b486129a571a2c3344d29938a349e2f589c09a4b1d144ea42518d460942691c69f04a1348612889b89a371da44ec475b8eb6346a128c0b5015e094268fc69f180134763b386129a2f271403880750b3a34342f986011a2e27045ab855f0ace27644de85df1372143c68c8d1b13992e26118868f0ca522064408b89068d346e37180b501661c3a68cc68108621e1e3c3852a9a2f17ac4e24d158c32190255ecabd0e3d344e22f85509a232b9c38f4d0f8d12193a686c9c50bca272259dc6a11351207e59d881e915722b44554d0b907a100a684c0b1015e0e4c2be8cfa9a0f1b143284d0591ea1e063c089071899340e627874e9a0319cc3924b078e360a1458388e499ff02444b28149018e04b267ec753042a24443bd834499f703dc0af4cf98e46276267bc7a3114d33d605880af024633ce1c6815c9727040c5c94cf1864a0d12677c0cf19cd33b61ce835c99d7048c3b94ce9873203dc1ce4ce78842150a672c2151625338e2b889a499c308543214cdf8ae22ff266ec6c50c7d336e23a86970ada12ba66cc56d0e6d335e06e8348904723e441148c591f2231266ac215068a2e0458a4cd381ba31443924cd1819e14c25fac88d115a209a47bcbf511ed333e1da8752999b08541a64ccb905623ca664c6870e49331e06780dd06b626b2662c1370805330e65789d4998314342954cbf96d60da261dc0b3015e0e2c61d4b6d8d022db458a4cbd87221cca65dc50d0a592ae638d8ab90e4932e61318670996f098c3364cb593921cfc2f289c499672e841a64cb196da1902422c4030f131e244224caf8de61a444e84cad83b222da655c20906b932a6192836695d3143c588852f15d2239255dcabb1171329e33a871e994b09c42004ca38d923286217863e993f109422d8490993b16bc3a74c9b8ece1d8264cc1d90805325e3638750992b14442898ad899271c94648cad306d1323e30c86c9086618fa646c6910ec61cca645c1451913207c48987ba990f033c1ae4c8592c2247c05280d301b62b62641c0b501661c42640c551090e050a63fc1d301b205023b8c9030ee131f60ec840895c32b840474c7b88b2154263cc10d0aa131de16f82d9081131d6192836898e70e441554c718d8a1c3a637c0d9068d2efe06e8bbe98db1bcc4ea4c6b876e100a634c1030ab9319e0ec814498cb0c9c1db834498c71a541524c6184ba0e023c9c79300dd317e31d852e98bb0f3462dcc4f0ea52af655e88f698b3143462bc0dd0a5931563408c53886218fa3b7cb910c7d1db63b7876c98a323f45cb852c989f242c3c1c78311ee1c8a626c3cd0ea5312e1938c4981ba0d1a623c4310c7e311655e88b8988710c431f8c41971e14aa61fc08f0df61e9c45188de95cb048c5724c3d970219021f5c41b09c211521f4c3eb00fa0fa261dc25d055130e627484e50c9d30ce1308668985f11f43334c2d82e2166a614c4eb089d309623d8666983f2a4c2b48a7c9827304c52e856914b1304e2b6857f14f52f1e33f86790a12297a5cfc4eb08a92d5e05880b5138227242b48612923b19cc01b803912761a14329894e916f01340a3486590b629843428a0c90b719dc33c8a00902b1cfc2f28a8e8feb1604309478588e6199a1d1c81507461ddc49489390d0e216c4a0802f0056) (ReplayFast.packedGroup 6 0x12c02486709227080c489497193c20e3450a496d842a2c6a4b4ca39071a27c24b2c0f112c70d741ad82f3046d257e2bc89478d2e1cda48dc327042a0d1248bc6a30e6d244e174823492130cb4123836717b61002481c2131625240633c8d4891f319d45b840279286009a478c93f11e123be49988ee91db257c47648eb929623aa474c95b11d123964ab88e491c724ec47148dd925e237246ac92711a922ce4a988b29163253c45848ad925622b2451c9371145225e4a388968147248c051489192462242446c9211119011601980448077246401d4839805220e202dc03300b5015e019805680b300cc02c4051814e0142027c0a7009d014e053805280a300f4028404f807a013a029c03d00a5028e48d80a2803f007c051401d803a028a00dc01b0145009e4c2802691e3260401348ef92ea009a476c9a1004d23ae4c6802691d3267401348e59332009a471c97d004d23764b8802691ab25a401348b3932a009a458c991004d22b64b68026914725e401348979312009a448c965004d22364b18026813302640134097812e009a025c04b004d01260248026808b0114013403b8076009a41cc917004d026e04d8026808f011c013406f907201ba009c83900251f5e41c87d6811f228c047462991ba18a23ccc8dd0f311df646e877c8ef323743bc451f91e2147a3bac8f10ee91f8647887e08f6f23c43db47af91e21eba3c8c8f10f2121de48188d490d7240c44b484b920621aa3fec9030ff91f7e48187de8f5b240c3d647fb92021fea3f2c9010fc91ece48087b2900b23e440248499212356a423c909112120b6484882c9007244c40142e5908e0b923cec8470f39065e42381969067211c41947c5908e1f123e7c8ad0f9d2046456888c882f238c20b47a591c61e920ffc8e303fd1c6e477871a901f23b438d480591d21c6a401c8e50e351f6e475871a8c5322c431447d9916618a228fc8770a3d105e42484168f9f212c20b4337901e0cda3d3c811066d0b9640282e48f4b200c17241ff8fb207fa3cec7db03fd065e3e78196811f1e9c04747998f4a023a037c79d00dd1e5e3cb806e8efb1e6403740138efa004a3bcc77900251dd63ba80129b6f18645884cd58d0a3352621c67718852bf60208afc9b6b1c8c54c4d6d809635b25b9c61716e5000e371800299cb19e46724115807e045218dc0ab0635076e05481da81c700b407140e5805a039210ec02f043908660178218843f00bc10f421b805e086a08bc03f022d093e020824e849b010412644638086118a234c04308d1119e021846688cb010c2324437806210da21ac031086901460158050809f00ac02744fd815a13f227dc0ad09f5014e015805281c300b40704db38d4633626b0c0b51ac133d62b88cf4981b1a246064c1b8096306a614c039185130ee34c8c3a973f00e45cf44838096120a23fc04b08fd1206025848088a700e4229405b808a016a285c0b50a1503ee01a80fa81fb00d407e432381660c8a0f2c0b103c907a605881e880af011402b41eb816207aa02cc04500b104b6023812c825f011c0974131808e04c2136c04904d9099e02482668267011c099444f8072113a080c035020108ee01b823a83cf02c40f3426b809209aa134c04904d1115601c845488a300e422844578072115a11bc037046d08e601b8238846b00dc11a40ff806a03fa6a0c4e11a810fae01c83ea9b631a9439b4c7b86da0da411e87190cdf31ec3374b5981020fba473c90911ce2d626d7c4190cd9233e47188ce9b5b36943914dab989e325a6d4c05502bd365e1a2881791f2205a466c5eb14d51e8648488cc8f2b366c04787a112061e546cb86cf0d9a01ba6d3c4490cad369648388f49b4714545344da18dba1b7c0414d9f83261d4a6cec47d09e91e7e3cf808e8873124c24a840d0871366e2da8d9987aa1d4a6cbc7510e9e0f541e985b300dd365618283669b2703641ea83469b23064c1a3479b80de228c3cd4d8f8e2a18fa6c6c5a114d513a638584e90e211dc63b8801290a323c44284d8b85fa0d9a6c4c0cf068d213e481884e81ff03240cd80fe9b0f16843a74d85821a27a26c1c0550961241e48489070ea136062c287369aff140c30647398d5e15b439c4acb9596023a6bec6a50e6535ee28a8a6a9af311243274c118dce304242ac90110a935de12e83789aeb0cb41d44d7384c60e026b8c4730cd90fde0e38b0e87eb0fdc04e83f49adf050c0a081d91412013452e4d6d88fe13c43864d6b8bb2175c0414d698ba617540414d6780fe02041f34b738cea1c845b986629acb0d741ac81a701f9358e1de8a5096172c2c01c86529ac313a42854c438c2e310a6afc32d06cd35763558cbc9ab7239c38d4d59844a19425f3cbe709212fe60248bf89aaf00d401c854295e3143c5784d558ada2f7a6a9c4311905354634e86569a9f0bbc1f347c98f920d1a6a6c327064a28b26a5c5630a812c462188b110c7e2bd44754d49842a350c6724d478c2e18645524d4597f60a123cfc9010f3d350e5c083449a83106c2634d3d951e15e452d4003929e000c5114d23806a00e42a24d0d93a234344ee8c6d13b227345ab85db0b3a34f44e485bf137a14346a086731a46340a6a0c71f0f0e23d421889091372241c3a78d3f8d26348a69ec5e716ad044e04781130f4a23743dc4caf864e0d12641c52b171e)) (q (ReplayFast.packedGroup 6 0x2a142f48e6d0e4219f43438aa91ce334cc5334def8c321bdc6f74e6f8e4639b647a88ff17da20b43c48ddf864e0edc6ef4e6b842a1a0c59b8cae9cd308543234e6783aa1cfc53b8a130bce2a142b18e45161e040c733869d1545399e39a832712360edc4098bed15a220f41b48c9914820e344fc4e65830e37f61818bd09bbf0d1c1d484011932100c05d8185062e038c3d78b469baf02ec6fe41d583aa3742572c47515c9374672a8a2083ab377c0ea8a9b1ba22a645d08a6d150e143c6eb8e6518a331443914e65950e17b4536850f01ae399270cc5ed1c623862732c9c71292262c193872311ea2e1c424852b0826375470cc6270ee21bdc55f4dd794122e344e389491316168c2d38adf0bda375a6fac5a31b9937466ef81d514da2a1c2878a0915360c9c6e48dd1152639844f780dd1c32204c40d8803172e14bc210873d152e187c54a868b1be9386628783270692082439e8a971c3214b443c88030c3e2a543458b7a9c330c9c1a383c10bda168c4e3894913160c9c1a4821115be375e39e8abf0dee2a5a6e8ca09064e246c4098dd710052e0e371865483ab0c9c6ef8dc91c8e07542f285e914d625144c389c315221c8c47a8b8717da398c55f8b47170621245c68bc50a5614b420980d70eea07d46324bc58b6216b456f4b8d864e38625c1ca6b130e251428885130eea082c632484f8692105638a85270c8507560ea83bf8bca2a420eac3270a9217942f48a6b128a261c4e18a8f17062a247318abf168e1e7c42787b7168a39844f680dd03aa0efc5c68c57042221e443f888310062d9c3bd834707821e4c5e2856d14b6013421684f9092a123c33f841508d10efe06e83270bee16c42d68793077e08441a688131036200c5cb8be10a5e22dc209843683ab17a42f283270e2a14442898dd103a939862b88bc483ab261c4a2877104162f3c4e183270a9203741a48e611026206c2b68b31172e2f8452d8533116e013421681d502862b7c0b58117077e35d2731c6f71cb539864e18987128a1cc42ab85550ce61a8c345810308b2296c545804d1c56198c0a187c51195374638a89c3130e25142fa85f70a4a16c42d685231cba37444f685710e621cd42aa86730d160e3422c8a8b163228d26e8cdd1069215b440d8a5b17c222da72ec20b042232526e8c7310aae1554351810308b2296c0a0804d091e1f065b387c0970717944e18987128a17a41938215170637445c689ed0ae21cd41c68a3512360edc4098ad11662200c1b48d950752186c30e8abf01821dc26e8cb83042a17944e18987128a17dc6e8883d18d52e0e2f28327170639744f685710e6a155c1c68103146a0da45b5891a9cbb085406e834910362e5c29984311aaa296a5c1c715042a17dc29285231cba27b42b887310ce62e0a72fcb810691397610a83491032206c57a8be10c8622dc3398b9514b52e3606e8b8d18ad396e39e8a8c9cb31444289876c9caf1a1458a4e4d8e7a265a719c0dd13bd377e6e48e331c9a2a6c5048a931442377c6f68a989bbf39146ea86f31bbd39367268e558bca287a729c51d0ee939367198dc91c8e39346f68e4e9ca31b5c03788da9c9b3934727c5e51511393619385e5151e158c39a8b0f0206246c1db881317da2b4441e8369193228d41c689ec9c97158c4604e49881a11a2723c5e5140d39162b187309c87273c4c98ae09c83085471a4e3f8d0e297a71ec04d18cd38d65f28bed0c8633bc1a44e339b92385471a898b153625244e38a09150e2a64510873d0bda2a5c71e8d331c662a5271eca99138e25244c58a5d0d0e1c8447a88fb17da38b47118a949c77159471cc1230aad38d670a85e5143e2a4471a8a8e9c6f1bcc5454e358e7a2a3439188f517da1bcc7118a8a9c6719f439088f51c5a23ea718c6251c5f146c4244e2d864e187c424851d0a3638ac37a8b470eea0acc10581fe9c5709141208ac29c530edc1a34e238d12388a713c5650a7938961048c649c470edc3718caf04121942710c6530c9e387e17a82349c3b30e42854e1b82460dea70cc3bf1c2f08441a24e159b92384e2b18bc49c23147428d81651585383e7058cae9c1b357c51b4e0b884208243294e0984ce381e01282011615381606e859f0a59380e54d8e018bce2a126ffc69d0ca137f60b580e31bf71ebc3e54df98d16199a6fbc723151d37d6371864e9be7111420f4df18d12199a6f7c641157e1b2456f4ded9742246a3d2c21307720c6415787a49bd715f46f4c38d0e69379e34887329bcb13743c94de38d2e1cc26f0c6910ccd377e3488a94938b271400f801b003a225a6eec82906cd376e19388488f4b1b2c3d24dd9871a1cca6ebc6191bab1cf454b4dd3864e1c6c3bd891a8027004c42e4dd1864e2e1c5f68849069232bc30d861d01be035c1df876d0f26373e2d68dcd886614aa6e5cabf0f5a038248dc3b7123537266e28a871b8f17ac53d4dc58bca179c53c4815902a2a626e1c3bd0801370651e86c7147136fe02682889b7b3044041844d0ca936ee13086709b731a4c3334d5b8096011c2ac4d499a8e2dc6363863e93430ef464b499d8c3218fa4ccca4f14760cb41d34995806e00d41ae405b815e016a4c8ca930b422a224c6ca3912da28524c4c9ed021a28d24c2c9810bba14f24c0c543035214f24bec8970b4223aa4b2c02112c925e603f817e92eb) (ReplayFast.packedGroup 6 0x38ec6a58b0f1346033c08187c902893c9e62685f70bce17a41e18751167216cc79283271e361df4003803f007a260c3e68e3b02d6259c1d481450f7e20ba792c327078639f2781c58f064e0f0c7938f031216241440b8bd916622d046578b8d068e0ea41d385e7041602ec18185e902d61f2c3e687af0ffe038c15b86bf100a147c0058f1f0e46275a781c58f189a16747818f2518622562793c58f064e0f0c1b18f27121624143df881716622d046578b8d068e0ea41d385e7041602ec18185e902d61f2c3e687af0f6e1ffc0718117056e1afc402851f00163c7c05480a702893c9e2c78c4d0b3a3c0c62683c30bce17dc7928ac19582250471d89249e4b3bd478d8f198e46266a784cf19064e0f0c7848a311e4639f66cd890b120a205c5988e7c9e4725fc4dd893d0b1e0c9c2f38f1b1e3e29a43d189e90ae23b02784c97f137624f42c783271e123c7c790cd9b16ca364a78fc5e9064e0f0c78d890b120a205c598834707523c761d380d11bf93c6e2f483c3189a1d442d98b3915be1e6c55f88d9064e0f0c37b8303074e1b54417881712d92ce61938b389e13179c7844f19937624f42c78a750e463bd619383c311ea1e8c5f6882d189a366c1d485b30bd23bd278bc5e71c76281278ac6f3154d3c4e2f38e3b15053c460678d4a9e1f158c2be89ea9e1b1af415b4001805a00ac00081429e1728c4784c9e91dc229a2783c44b0cad3c16091815a9e070c9c1e189d7137639ac4e580a7015a1c8c47a88fb17da2d9c1a380cf0a8a108422589b70d0e1252780c81b17c2050a77fc44b0a793bf66578b8d1df7082c56c4ef9888a14f277ac327171a0d1c3be80bb0f9a05aa769cba1171936d60ea8ed3141236d477a8327078606e42f783a914f620bc40b834712da03745498ef79cc227ba77acdb514123bd4683c32707861be41818a95074e1a444178833102e2444657896d0ea208246838a929deb28244e389491316163c7734ef3864e242c4828817100a2cc41d483a703fa1afc15b8069042205ac778c0d706953b9e19383c30f321e7c3e68ee7189a1d442db85b90f262ce65c682d71672204a773c3271216241440b8b311dd60ea26dac327078636d447a87a3105a1d441d386b90e862a5a769c327078616bc626890516620e9c1818ed31dcd3bbe35f82b69da716bc62689050bd20f0c1938b31074e0c0c1d4890b102e21f43d1858f175a3ba476989a712d61e6455f87cd02d6037c1a5852d03e23b32776c0df06953b862b88e389da721f477485e90606179c40b858f064e32bc7418b8d068e3bac10580dd0f961f347698ee10ffe15c415b8ec10aae3a2c09189730ee93b9e2f485af189a242c5ec8ee70e462842775c3271d060d1c06b816a9dd3144c06b852c9dcf16bc626890b10fa2eb45ec8817064e0f0c3918caf1d062e341a3899b13ae082c06b8e669dcb231c3ed4ee38c2e3352770c983137e399a769c9a312ce399e3cf8ed3157d07560ea8e670e7e28aa76fc43315c13b7630c8a269db7036c0a340d58f3e2afc5e28ecd18a214ac219842b0f2603543b84ed98862124276bc69317513b562188ecd0f0d3b4e3c984270ee13b4630e861b0ee1399e0ea8e671d9f1cfc54d4ebd8de62a5a75dc3b7064e204c40d8bed16622e5c41e83a9074e100c20081b90606061418c879f157e1dfc3e88793179e22940ed816b0be2037428c8cbb09b214ba733c32703aa399c75d8ebd1d6e27e2766c5110a261dc2765c81b17c22e5c40c8b6715ea037402684311d5222dc2fd84949d9337e423d8b0a9d8f1e7c55f8b470eea1e4c5e284269d8b08141624ebd94260c9c2c78ebd155e3b0c48d8aa31cc23802761cbed0bce2a142b885571d82048c5204ec190423afe5bb83689d7b276c4cf84138e4623d45f6841318c93aee39f81d49d73037c06b87930f2e1db43c8824100a20a1275bc3b71d113a462c28e909d6b200c45a86409d6715c46f44eb184c611f473f4eaf886214ba756c0a701560a22754c4310d0a14ac38a8b149d430bfc18282829cbb0c0c57047d98e4623d45c38ea088271c8c2f488f517da3a0c4168b87041600bc1938ea9105a2e1c108820b042a00bc19385ad178a39743cd8abf10921bdc37c83030fb2104c1d383410a5d3aa674f8ea90a2214ac755c41310913aa63bc87750f9a2d1c0b58ea786060eba752c72311ea2e1c62885331cb210cc3c94ea38f3e2afc3c98bc5086614ca750c79f168e2afc3c98bc5084e1dd474fc51301ae3142213c511084e14aa74ecbd9105d149e193899b13ae149c4098ad116620da474dcb4b01820ea2293c3271d060d1c06b899b13ae2d2c293882096970da46ca8b4b02293a664fb89a312ce1c8c47a8527905a0ea46fe83a684fb085443e886317b21c8c4cd89d715422a0c091855d0aae11642b78a6504fa14ac210865484fb00bc72e852709f2123c13e848c99eb26c44d28cf513813a5e21886469bc715b46f14e958c322a02749c4310a653a4635187309d1f16146f14e8d8dc6253a745c5110c4a2012744c0dd19322fbc1a34e87821a277a742c50d10093a0e19383c11d03037c1a34e6783aa399c39f8e729cff007c00d80489cfb0d1c0c383a89cf701341434e73942639cc5574e1f8ca6193c1008e1e9cf31b6473a46e18dc2195273bc04d092939d634486509ce7276c4cf8a770bce)))) (q (q (q (ReplayFast.packedGroup 6 0x7547118a929e8f01342484f458f321f527a1c2650ce13c6e0cd80c901f539b67368815155d3a9e19383b719320ea4739c82d107939b600385211ce61794736873f140d39b639185e90bca001c290873f130e270c7364e49809a124c72484949c3319f4123872115a6357a6feca5b1a662a2a6c8c3271b21075610a86831bdd001e0038a9b153229b450489c71292262c1938dfd150e17b40ea8ed30e46386447a85a30b2620b456f8ea7157d39be3468ba89c33143c4e3894913160c9c3918e9f11ea212470c8dd49bfb29b44e3898b0b1e075439188f517da20b41db827c8827187430d84dd15b109f6193834707520e9c06b81b91bf9001e00385e5130e270c5038a6b08262a3a003c00704f936461e08d90800f001c39f8a128a4f2f1455f40078bd23c6c2f48e6f0bee163c00385270156275c39188ff0f12101a75fc4590925149e2f385e90a4d001e2fa85e71d7e1c8c00388fb014e268c4df8b670246155c2ae856f08b226dc3438492800f16b42d885e90b1e0c9c769872311ea2fb44168b490f261f1c209800702d623de1db83a884fb09f419385e90bce23dc4d3892912d6284450189fd0e463a7c47a88f3170e2fb45688b4b1abe365406e8c57157e0d240f78ecc91ef17a478d85e91cde23dc2f385e90b1e149e7a18a3f076e149a7a1c3270e4623cc5688413007e01041b7897284fb09f41938f431422280c714c72301ba23d45f68e289e8717a478dceb71cdd31be19383c118dd3ade1938eb69d3302b405480a70bfa051c3df88a884fb09f45088a0312d624a44d383270bd20edc74f872311ea2e1c5f6882d18ca3a0c1d381f105a60c0c733427d8bd209f4737c9bb12fe39bc53a427d84fa23de05680a913ae17f447b872284fb3a6440b8e831d322f6439189f7155e205c2f38327076e246c657834715420824371827c9d333a640ea8ebf8e7e2aba74cc5e90b1e0c9c75f89f71d3e0edc74c4ebf907e20bc2f385e90b1e0c9c1db840108060e9c1d48317063217e475f899b157e2f3c0b58eeb17163ba275fc58f1d3e1c8c0b588f511f61f345f68b670ffe1e646578043001200f44c1827b056e124c379897b15ca264a0eac72316063a0a005c00b03aa3742730c3c50ea20b5c1d341d58016075478d8a1b1cc2288475f859d0bce17dc2fa8a1d0ac62c3c7228d4b0aaa1cd429e81030ce6033c22c81490842126c4f08a1902821f042464ebf94423afc4f08f41976e3cfe4888f378f123ce2798c6d312053cb619683689d7f28842f38f2d143a1e8c79b4e61801628a40ea8f1b1436288475f89fb0e4623ec5da88f5105a1e8c2c789ab12de24b42f485e7143a39842d985b51e622afc5e78adf078a1d4416b8f3d874e0eac19a816a9e631be47988a250d0e34cc50c4f3185fe1be41828a25050e34cc0268a189d7f27845148f1b143628842f38a1d0aca38ec50a832d0e4623cc5688ebe9e5b1d4c3a783c5078e3cc278dca211e3628a479689110f461e242f38a1d1e773cdc4f08f39877a326279bcee10ae2285479ac32d1d813cce4d6801b003e007446e4f31944217a44d5896f125a3cc455f8adf0d9a3cba796cf2d14413cc637b8f2f8e86289a796c5af176d3c6e5108ef58b5e39863918e1591ea36d63d18bb69b1b16bc6c6400b801636d47238a089b6b002c19381d5078636d45438e1510261dec59889110752164c6264e159cc23bd4536896d1c2a2a4a77bce451b913bd6543832707861694626890b102e0d1c4b680dd15263bdc6e44e61950e2a6477a890b17b21c84339867d0d0e39846e44ef587860c9c626872311ea20b42c983a89cc329745d48a949b6b002c0ea8f250bca25144c389c31dea1c8c5478db50ef6244478d4db58bca270c4c389451e4a25b45448db51e3e27b26dac5e50bce398453c4bd1834a057a59cc6170cf2190a005cdb50b1e07540058a090c53271c4a4898b064e0f0c3148a991672242c482881716620d1c1d481870176341c0dc8bd09e572f3c0b54b39864e0f0c626875109ba2ce4789818903260ea4794c3471e4f205c4174629938e252419383c30c523c9c4828b3103720ea2793c327078631343a884dd16721e0c789882f03120ea2789c5bb0efa2262314cc4f078639ac4e38949064e31343a88783105e18a40c98e5d97420d1a314c4dd064e0f0c2dd8895113622643e3806f171a0b5c36788130ef60eb447f816b0e42003400780c50cfa18a4401400b9b6a163c0ea800b1cba280a784c01d11593976792896b134e0c9c1e185e91cba242c482881716620d1c1d483a7017637f272ec5e7140a17a4792896b1252269c19383c3189a1d442ce85b30bea39743918a110ac6352c722853d0aaa033c339842108b2126c1a38a0110322d9c2464e5d864e23d45f6882d195e0e9c1708e5c9e0702ec0714ac1803a23a228fca3f1e2627da005cf090b1e0c9c1e18f251e061f244858905102e2cc45a08caf171a0d1c4b683a9074e179c10580bb060617a40b587cb0f9a1ebc3ff80e3056e1bcc35f88050a3e002c78f89bf1396273c3458e448f9331342ce871d064e0f0c2f387c91e4e2b044d789bf0ac6352c76080cf15d93c9e3bb8b41197e24c2560c5e907861d4459c8c4d0b663c941938f1b0efa001c01f89730f9a0da40b58821105a0ea23e4cc4d0bee179c2ce832707862b0479380a7137e) (ReplayFast.packedGroup 6 0x3dc62188b1506921c547b84d398032005c00a86910d5622cc69c88ac9ff722042994ff9872a1cd26a1cd431cd13c1601a80331e093fde38a852e9feb117c4078ff3902231e27f8c57f17bd3fbe1c989269e43057c0ad81bf03cd3a367468f209fdb2e2c2954feb81be3fa6219842b15b13f9e40189049fcb1cfc44b4fe38da60f3c3ac4fe18abe150268ac2171a293f7e123862106d6043c3ba4fdd81ee0d6a7edc07f00fa1bc27ecc3b506bd1f0e2a887c30cc53f5e123810d08be31e47eac88f10520db27e9c6a909613f462308ac287cb0f8c1f280829f9f3f1c1b44e058a1e38127e6c90b0ea13f2e2868fc981ba220429744838832120a7e3c84910412bb657688209f8b0f341a34fc3846219427e0c3cd042a3efa68ec3251a3a2b227dfc8b9102e3ef63208fbb8e2e0d127dccf6f0c7d23ae4e4801d003623aa7dbc61d065220127dac3cd069a3e7c56bc20f15ad3ece1e98fb18da61d427d7c61d065221227d6c38706f13eae568880306d20d9c310810502122bf27d4c3c30b4a3e9e1a38b8b0a593e960e1812c9f47145c22d85509f4309741c582a69f3f034419583469f3b0f3440b88b9069a0d1406c80d10e2e0ca432086430da21b4c2128ad8978715042a181ab17853e6e34187208c53111c3144f99803a007c0234f97806a00e42a34f958d6a1b527c9c69d0c9d3e461a48b8116713e3e2268d0e9f1b02b40538495136d3e2e2f58a7c9f1310642274f878b9e16fc5484f8585a60e9a72ec0dd1cb92c0e581834685a707c416982b683eb07d410d4c6f98de2afa7c1c1891e253e0606e81429e0320bc7bf4777805a00ac3bb8b411e0224927bfc6b9074d3df641989109ef714bc7bccb97101d3dde24d841908a13dd62df85408f831f0473b4eaf81ba3aba3d4c7a90be13dce30c8cd49ee32e2c2974f6f95ea1f6a7b6c03d0082263c7b5c21505092ebe3768bae9ed33ab410a89ca9ecf10b42464f65806a00e449f85cf0a8d3d8e2e785409ec318644014f5f816202d43094f3b808600fc2a84add95ba1e4a797c799157e22842f8850f15be10b42d1852a9e5315cc2df8efe958f159c563400b8742001c5108f29001617942f38a1f143a3cbc7af8bb712221e8c3c48f3a9ebf16742d78a1b0ac6352c587853d0aaa031c767812101ea05240bf8f5d0b3613cc60d4f2f8ada155423a8a250de63cba7aec6910e6d3d6e2da8f59878e1d4a005cf290e961dac0054f5785fe0c141434f5583b2101a7a9c56f1c713d461238d5e9e53001c7948a2a9e9f14f47a6c41b09c21142794c0071e2d3c9639f8a1e9e2f288439f8e5499ef33dc2fe4f0d95be074418b8abe9de7117c2464ef18f221e5a776c1d901c53b9e287852a9a0f112c314c5610a790d2e05c811484f715942a04007864e002c003834b131625244e38a090ec62a6c1e1827b14da341c773862912162414488881716621e2474183a9080606e4775cf4503b518a64a489c70786262c62687510b4a1b1475d891b16362a4c1048dfe84f70f0c19385210c52163c6e485630aaa3bac22c8c4d1216244440b88630f12246c1a38b1b08022a4c067827b04f2150c210844b09222972773c3c3064e3124409877b166224441d48c4d0372169477341fd83fa3c32775c3270b3a164c6a583a9019e3ca26ebc817068d31be10a8ef11da11f262c2891686970c9c63783c30696269c4b587c9140616bc626890b120a205c59885e507520e9c0dc8303157e2f3c77547c9869631bc1e18007064e179450385e7140a2c3c08187c913be3c5c4fe83691a6e2b442fb883b08051f262b18555026a3ce4767883d0b3a1e021a5cc6f0786001c19387c90bca375c77985af189a242c482891110462cc43c483a90bce06e4776834b1e4702ac2004ef39bae17945358f250bce3c8c7854dd787860c9c78f8dd69ddb00fc020896713060dbc770897286970c9c4828b31074e0c0c1d4890b102e0d2c0478799157e20043e68ef30a263b340b5820b1dd93c8632886550d46113a78fc5af18922d965b28c4c9baf375c1938f210bca24f44bf8f1e9d332d941a34dd7937616bc06e8e988f9331bc1e18007064e14842f285e91e9a3c943e4890b120a205c59883471bae0ea27a6c5e51e7e1f227a5c7a31d810d2e016802f06953b3e5878d4b018e3b3a78ec82b10bd3b0e3698ade98df31bc00580070ec6284a637c007064e002c6378763133e276c53b83b71d6e27e42f285e7150a3b0c7a585711d062904760882d04f93a9e0268ea6928f16144a34cf3824615c46794ea79cee124c21184689bbf15b45634c6f98de3d341df4c6f800e3d344ed899f0a420c9c2f385e9150a158c587810318de27e471d8a4106d23b047618ad1105a20ec6ef4c6f8bd2276c4cf858f064e0edc0ea8ea7107e20f440b882d18de3c741a34f4d800e1d8c0054f4b8bce3b4a7a4c5791dfd3b4e7708a849d9f158c6a5853d1e3603ec20c859b00fe1d0c736c4f3098d001e00580070e961daa716c6d90c9d388e22c8cea96f71a245bd4dd5955618645504c938f1207561db8c98800f0c9c0038e6d1536282454c81d513de3b3c6e48e3b0aca28dc6ea8d330aae297408186871925375670c8a9483ab1cfc54385ed1532271c4a4898b03aa2a5433e872111ea23ec7168dd483ab2a644e3894913161c8c76988f517ca2fb4637873d152e)) (q (ReplayFast.packedGroup 6 0x1f7e00a801700321f7c476807b129617947f24e9f8a92249c19289211232006400b80150ae223a43918e9f11e62b442f48b4a8fbf24cc03d807703ce0f3464087531a6e24443c487de9bbb3bc40274d8b8aca355a3efc07b129624cc20181d1080215244408927064a0ce448c80350066006400b8029002a040c0ab81550ae215bc2b2839911d224ec49f826f0e463a7c47a88f3022a2fb456887b5068a0d9c3ef82d903de3d1476a821a90ef16bc682407b802a005c00c887711da0f34440892700f6009c2b58933064a248448c80350066362c1b4810302ae072c201883f102e0d1c82680b91695362e1e68921123200a441088230f462fb441f8ac9189a0d1480c840305c231be26e818f17070bfc0da8ae091bf1c6c1238ddc90ef24cc44089271eca005400c801700f6009c2b583250e7a1cfc2ab8957112e040c2878fcf0c3200e401b8b8280f741ec00c8017002a22044938d8b0a92160c8158395115a41c449f850d12660c9403d88ed0bde21dc46f836690ef248448c8abf10ee0f3401488210f462fb44248ac90ea60d1435a8c6f05c216dc36a48df8032005c00a8881124e15248158395115a24cc123823f124224642f7808f11be2afc1e68325006a00cc014836920e6043c0ab87710396100c41f8e8b0df53a3640b88230f120d141b38271203101ee4998019002e005444089271b1615242c1902b072a22b4838893f0a1a0c9403d80370eca2304459824706ce208442486171d1a253a83dc019002e005444089271b1615242c1902b072a22b44998325062e090c1b38823107e406447690638bd63f9280cc3cd08013bee1088efa9d030f2c7404f45862a08f401980370ce609dc152892a9b172204838893f0032005c00a88e9126617cc192892112321c8c47a88f311fe2e1c568878906d2407c0889019080610040ed8d8b1e894066499872311e6005400b801911ea1e8c5f68ad1170e23fc3c4901f064a0da4088901920c541e61928d94a0ef1d9c476501992660c94490891900520f345648c4d068a36542db9018a0eb201c18d507392660c9408183688827248448c80291982191c2098642a0e3220449385771aad40ae01a8033002a056c0af9015837e04ca78fc6990e6d22064998f1f002a006400b8325110223a480a88ed20ca40aa837c039006a157c29f505f88561dd280ac0150032005c499888111d23c7c2ce905f2029419e49089190f5140561928019002e005472e90149e3f006400b8015110223a478f893f01ba419c44b906d8a1e3142834c2a71255419e00a8017003224cc192888111d23c7c49f90650e7e23b2832c3cd1cb93c7e78f894b0032005c00a8039006a419444b85bf0a89419678f894b0032005c00a85eb004e157c6ab4f1f8032005c00a888111d224cc19c813507360c94019803703b21c8c47988fd11fe2b445f087891e3e23b41b38407047a0c5415088ad04ea051c06e88f120bb404c2f288969e3f006400b8015110223a439188ff0f120f3464c4e89879a3c7a640d0171295220600a80170032320447683cd1102252c0ec8933064a3a2420188f1107e40dc4118af31285320600a8019002e32040138881129640dc49f8cbf9d6e4172640c8811296006400b8015190223c480985e3112d3206499810d03b20c9406e814120d21eea440c933064a006400b801520ce250c0868cbf0eca40c406e906511020d1c640859d1036238c5f0857f0282072c3074cbf9266419c4a1810d064a006400b801511da0f3465f85750afe24fc49d8c8181ba14347e583471026206c4158be1190132fe00a8017003223b41e6893320ce250c1928039006a32fc2ce88810a8623c2835c7350e621aac1cb488181ba220462c4cbf879a24cc8338943021a0c9401c80350a8e24fc06e8cbf068d41a65688368a0cf15a46ab893f01ba24cc1929065068e2fb476050658032005c00a83cd20c70edc82e88ec96cb2d941a350619216313282fc3b720bb1d044514ecb81ba3b2a82dc14319120daa82cc6a90e753dc610a86851ee13a6674c8750a0af0b1c82ac30d0cd1414e3448652a0a300e401b86730ca5413e426878d00a2037421a504d83760da2825c4d90e9d412605d8168821304241b45047885e135424650458e46410e6658550a08300e401985090ace12c281fc039006e1a8432b463b901e1c6c4248b970ef623d429783490c761c92809c039006a404a41bc77d106d40f65c3850f0a5e18d4424503b807200cc339900b12393d9600a8019002e23c42bb8f64a07323c481bc5631aad40d600c8017002a15a42c1857f1286235449d903388623f2a818c019002e005447885751ec940be20784b8a05b20a41b54ff39fe6209a7d4c50f1f5140ae47890298b3a348a813c05302853ea606e8fa8a04b200c4795023880e0634200502189a61354660501fa03a100c0c7818b197540760ca81911975406e10b83c9068940661708ae0a02f006400b80150b3a16bc80acd2311e1404e2e4854497072e0c4a7500f8f46403c3a750118a520d22807cb87109218c4295500d8e4623a2805c5090961402634182151961401e0e58154a00b07643c1c4030f0620fa801c617048e357c410882517ca2ed45b3863f050e1254362831509ee1c3a800c04d086220fc43184949fff057c0ad812103cd3ff630d861d0ed93b2e10a8ecb0691) (ReplayFast.packedGroup 6 0xdc39188f311fe2b443c4907d0802100c18a85fb11c6424c4a187df0d5a202c155823d071e423a3efc019002e00545e388e90fbe1c8c47f878920fa100c2fd88e32126250c4798ad1210a100467682dd11ea2e1c4908919115a318c18b893f1e8a37944938581129607445a38019002e00545e388e912661c8c47a8b8711e62b4447f878920fa100c676840105ba17ec47190852126250c456831718c624fc7a28de50a1a1a0c47d8bb500f6246401487910f5e0144070852f0c7a10ac142823f0ee937964998921123200a408681cd06da08fc3cf8de51ccd424e3ef8019002e00542b7856711aa07644a550859266006400b80150fbe0cc41b48105021e249c2b780269e8b006400b8015178e23a43ef872311fe1e2447a8b8703ae407c4a58567004d3a5e1988513109133b600c8015002e17ec4718933178e23a43ef872311fe1e2483e8401062a23d45f29095047a3d1440588ad04e2091c32089530c321a4c4728dad0cd623b424e86db0e19318e5e387df00f624bc01a80370af633b2405c033006e1ab415245fb8032005c00a8bc711d21c8c47f878920fa100447a8be50d0217ec84a82fd18c63a5c21786470c7e07bc1388617049e0c6c3f4880a98c7006400b8015178e23a483e85fb212a08f4340872311fe1e24200831511ea2f94019803705b20c64589892b18c6254a74bc019002e00545e388e90e4623fc3c4907d080217ec84a82fd0d02100c47a8be5124200a4842818f15be2024849831b127e09c474b50959266006400b8015178e23a439188f315a201ec4978d5f114636b484a45fb8032005c00a8bc711d21a04499872311fe1e2483e8403080223cc56888f517ca01ec490891900520b7484c818f09ba1e5c3c987e10bf60db41b381b30e2e0cc41978775084a190c10c83170f3d17ee490909909ba00a400c8017002a2f1c474872311fe1e2483e840105ba100c0c78adf10e6202434088fb16ce0bf4849831b127e09d421884950bf613f284cc9330032005c00a8bc711d21c8c47f878920fa100416e8681080623cc56888fb16ce01ec4978035006e425c842842f09ae1b4424a88ed04ea4244495835d126e0e3c19688d502760da2842c019002e00545e388e920fa425c39188ff0f12100c2009085212623c284bc9330032005c00a8bc711d21c8c4798ad111ea1e8c03d892f1abe228c3a99095a12223b2849c9210052425456f8809006a00dc03d892f06ba2f1c3ef82fd063609bc1ce8577212607444a550958fbe075c0e9894b0aee249a849c921123200a457050858032005c00a8bc711d21a04499872311fe1e2483e840311e62b4447a8b8717ca248448c8029086214cc295818b0e32144c28884150f2e0d9c0f78774a0fb01ec831c92f006a00dc7ec4ff789f617f27f7c42315b131ee2188ff718a92f4e3628dac978f006400a8017178e23b45e9906312852f4e03d892f006a00dc1af8015002e00645e388ed07ba24dc499832d06ba0e4c46a8391115a0ed43ef8921123240dc2b4856d127e252c49d81d9009a326441f883d0f7e208c4168145028e357c82683a9020a036c1218bd2978f006400a801700f624bc01a803706ba0e4c46a835f076a1f7c5e380270ad231ec4a54bc79266006400a801700f624bc01a803706ba0e4c46a8391115a1f7c397872d1242246401c8029021a179c2f7894b0aea15fc49f893b123a0134329894f08622f1c1b68369047e090c1988b470eea327c78e8fa298f707648428402978f01344108825104e2e1c5b38be1198239dc0a2859d09ee072c30848819046219c63d47df802a005c00c807b125e24cc440832d114642444768035006e1f7c4a5835d06be32041da8753121624445ec87890e46100c4ad81d91fdd1f7e03d892f006a00dc1af83b506ba24cc00a80170032220419688a3212223b419783310e2e248448c80290fbe1d4c4858911118a2f643c48723080610044ad82ff036a072c1c887691182420c83e8abf0c2622b44598771178e1424331845d12751f7e03d892f1266005400b801911020cb4451909111da16747cb893f0b4a225c00c8015002e24cc19687dea12300d401b83dd06bd423e46a9081821a0db281dc42b0a55220603d892f006a006400b8015006e4204410882310522f945c3883f11fe1c8c4ad835d06be0e441c983b5115a23542018401062e0c640e681d903a6252c3b4903b118222cc841894f0c2e2204846c921123200a455f8adf08662ce431f820d09ba3b342955083807200dc34e8652a103006400b8015210620fc5ec900d12660da4081807b125e00d400c8017002a00dc1ae839311aa0434840508b8b4a1d4a844c8ed210f1d8c4605085907a1e8c6408752a10724cc1b4810300f624bc01a80330032005c00a803706be0ed420181cb02ae235408680150032005c840c557004d41fe28785a50a5941f603d892f126600d400c8017002a00dc1ae8391115a091c59289528fbf1d1c451407b8fbe250c03d907b8bce252a70bc3c91c2d41ce1e483451d3f0b6420048819aae23c23efc019002e005444089270fbe15c44748d8b127e3a7c39147df9102249c3ef90718242155a76ac5650a853a7e499807b1296152444085e91daa3a7a815c5af18993b5649988f315a20c946ca88f517da01ec4a58881124224640148b4b157e035c5e283c9068d))) (q (q (ReplayFast.packedGroup 6 0x416440d8bed172e23d4393895b071a40dc46a893f01ba41fc83e504f802a006400b8923129e424447686c7209d416600c8017002a22b40518923129e000c19c821520b20e3481b88d5127e03741a69085879a41f63a088eca0f7248c4a789210052136c830c42b06ae1e4a82cc923129e006400b801511d2185c46e88ad20124164476873d0de6255a82cc923129e006400b801512da1b1c451904f8e8a2392820c12b07012b764788add11c5401e08581071fa13ae61ea80d906992b762b08d56959b16943c34995842a3dc438b8b1492fb1a045b984870509116e491894f042a39a459c86c512a6199c3348459047a123414184f7084f0c5438643ef884a186c3214357923200a419583290ed9028e0518937002e005400c899511ba0edc213845b11d2248c4a78033006e1c8c73588ff12561e2415583150801028e2138039006a00cc00c8017002a00dc1f7835711ba2b340138add11c641044a5897d014613fc23884aa92fb006400b801508b623a44be893f0006426c1bd88fd17c23ae2051c00307e60fc40514add884e006400b801508b623a44be893f1246253c0018033006e1a04218872711ea23fc5f28b8717da1e2456e892b054e097415588b3062a185c62a8b15041e085c7da80dd0682249c8039084959b0fbc00b8015003200dc01a835711ba109c22d88e91246253c4be893f000600cc286872311ea23cc5f28b8717da20ac827893b0d022b7449582a704ba22cc22f8acca09f25f449f8019002e005422d88e90e4623cc415850d084e000c82784590aa22b34081895306f60df4132847307e6028a827c039006612ac284907a959b248c4a780030aa22dcc0818acc9de7248c4a784f70a1224ec2188ef287df1d041f74eb98006006400b80150206048c67688d487df00d401b807900ee0d741f74427806a00dc83e8019002e005422d88e90ce61c9c47d8b67176a23d45f68b8717ca248c4a7897d127e24640148eb912561ab434a893b116610c430b863f162a0b841078fb501ae037406f904f09ae137421384950eda1e34027504f924224640148adf0f261e3c3b6804f206b11742484fb597da2e1c4908919005214bc29987191cb2137474087929d7319cc491894f1242246400c80170052005410a8add11c61a4c4598ce5167210cc2158cbf06560ca43b687751a720d341e483cb0f2d34e6491894f085610cc10a8921123200a406e904f1d720b741444cbf9246253c10a8921123200a41a48e1701ba3ae256ec923129e08544908919005210c458a8ea91cd21c5438b861d0c3613742978e811c2e2b7222dc923129e25f449f8019002e00544ca88dd197e252c22d88ed0eca1cd439985830afe15a446a893b12860374218850d0a5e21fc57a8d3888b732fc4a58769197e252c00c8017002a116c471857f20b1116e4be893f197e252c00b80150032265446e83cd1246253c4908919005210c439a90350b0615a438c88d512860374297887f110621f45b3877b12160d346268ac91f6618e42db85b900de3ed443a845b09fa123282ec5af198240a643e90609e0b16bc8144cbf802e005400c899511ba25f449f905d11da3c1446a80150032005c65f4f059e0a41a62f38942a0bb005c00a8019132a23744be893f0b5e3134485887d0bce009c78288d520533a2438c8c5692fb25f481b894320521da483d50298e6a15d481b907b128525f600c8015002e25f44768019002e0054474872311ea1e8c00b80150032265446e9029189925f64be8039006a173c2a2497d8032005400b88e9212a23544a5897d002e005400c899511ba248c4a7800306fa417447683cd193220fc5ec8727194e1a0c4a9825d125525f64a58019002a005c84a88d5132a2374491894f000600cc01b897d06ee417447683cd193220fc5ec87270ce61a0c834505d8032005c00a905c92fb005400c8017132a252c84d897d20ba23b24bec8f50f46005c00a801911ba425c4be8c4ca137248c4a780030e4e329c34189531aee24aa84bc3cd1246253c00c8017002a23d43d19096a133167462650959246253c00b80150032265446e90950aee15944a589430e4623d43d185e3112e404c47683cd212f325c3a188e4a12b005c00a8019132a23742908077006a00cc0af815b1f2e06fc2ce81e70e463d9447a878111d9424e62688ec9e0b000c2b88f04a11f1aac15350859246253c33b861700060dec1bc8103024608f44a1850d08be1f0a841c003006600dc7d0c6991f4141f61ae892ea00f000c01a803306ee401c20250518a1a154281fc1231e8b15ac2ab4e67989e2b226f2c31104d1318e00c8017002a318c02688e30afe15e44a5893f19db076406e814098c7050c0a280dd03b240c44a549239246420c4ad4bc78ea224ce3d1883c9247006400b801520a200e401a80370caa1b1437188ed0e4223d43d1875115920ed41af892e90170e0c1ae45fb83ee07bc1a2407b85fa1002001c923006a006400b8015006e01ec4978bc711d217ec4a7835f076a202c495903f0d8a000c6d688ec9017006400a8017101622cc03d892f006a00dc2fd894f06be0ed44998bc711d2248448c802920a21c9c47988ff15a21e24200840306320c5c123836d0366425c84a818f09ba2b82405c5fb129e00e401b90528fbf2fd42a845fb8032005c00a8bc711d224cc03d892f0066) (ReplayFast.packedGroup 6 0x250c62c8cbf0afe252c640859f1fca23b265fc923129e0d5c09c895301460ce409a826f073e006400a80170862238c34b8039006612c4284894b1e0a422249fc697007200cc23a856d095924ae2bf87309133248c4a7892100522e1c5f68349069a1c641e5852f086641821abc13912a6028c0018019002e0054495838b11d212a447a88fd17c20d5a254c019002e005400180a3071640321abc92b01ba248c4a78921007200cc00c8017005200545c38bed06ae0d24740820f095210cc218842b15be238c65f878f0d36009c0298475028e12b40ec8567129512a65c38be500060974491894f0032005c00a852f1f6a1c54286863f18aa009c3398b5311c504e60518923129e000c00c8017002a04e4137838b07120e0c47488d511ba329c47a88fd170e2fb45f084a9127e03744be83570692005400c80170006028c09c838311ba0e2c474838911aa12a449f8923129e09bc65388f5170e23f45f08bed01ba25f41ab8e8120ca2f9433a861712422464014820f1d4a22647da863e9133248c4a78921005210cc2188adf0efa1e3c44c8053028e076481e85bc86af0374491894f124200a438c852f086610c421583570f1a1e4c02981d3028d32fe490891900521e4c56f876d0f1e041c813497d8792085c1a644a9802a006400b897d112e12a42f2894a92fb12a44a58923129e006400b80150006028c09c838b11d2329c47a87a30706237480988ed202e3132435c12b0aad12a6491894f0032005c00a8003014604e41c588e9194e23cc41588f517da1e8c1c188dd07122354137836312422464014841320de3e5c4a185731276117c5b983050bd6225c80988ed079a3e7c2fd824d0fce1fb43b88fa30376023a209c019002e00542ce85cf212504e609c894b095241a2139c5e3129504e600c8017002a04e444b84a9048b17ac4a141399246253c00c8017002a22b433c86170146000c691893f02720e341c288e911ba329c804821511ea23ec5f28bed12fa2ed459c8b15197d04e625489431246253c2c785f30032005c00a88ad0cf2028c00188d51d760e1c4748ca711ea23ec5f28b87176a2d9c82c82450826042c08386f9200e0834589828505061b1409c831504e632ec2dc8ef320ee1c3a209c923129e006400b8015115a19e405180031d760e1c4748ca711f62ed42f9858f11aa091443584a91286185c47f878911fa2f8447a8b8717ca17bc20981d30df24232435c31904260a0a209c4a91286248c4a78019002e005445686790282051406d80d3080e09ce491894f124224640148319062e09e476f8412848b416425489431246253c00c8017002a22b465388fb11fe1e2447e8be1176a23d45c38be5048a09048038273039a051413a840684e7091412090070a1a248c4a78679124224640148abf1fa221ac0698cbb0a5e413c0a0843304e6074c2de8ec31625401e49089190052401a82cc4a912861434491894f0032005c00a88ad0cf2185c65388f3105623d45f288fd12422464014855116e6042c08382451c562afc21587cf109618fc26886b70979413e491894f0a1a14bc21586790c2e248448c80290286051c085810703a638ac142828704260c5c8464ebb8032005400b88d50952250c45680a31246253c46e839f01ba25f4430903911c615fc75d50398cf2117c81ac4311e8d3aee00c8017002a22b446e88d501ba25f443080a3073e12a44a18923129e19e401c80331de63f4a69cc5091fa5348e2df8d22997f136c2158d3906ae32fa652cbe5162925f6491894f042a2f945f68ce516720d341a482e3079641ea254c4a90e8e12a42c780030a92248c4a78019002e005445680a3126e25f44978387070a23a446a8ca711fe1e244808c9908061be40e6906692fb24dc491894f0cf2246c5f688f50e4e256c00c8015002e240481b893f0006028c1c688d5107a163c49089190052326475d44a9a09e24dc2548901876e418a254c019002e00544568897209e24dc4808923129e185c0518003207224bc1c384a911d20b7465388ff0ebf1e2420044a98032005c00a88ad112e413c4be89371202248c4a786790146000c4908919007200cc0148387070a23a446a8ca711ea23ec47f8be5170e2d9c3c48b39041a1d7c49f850f0a5e1e1c06d80d309ba167c3c9894b0eda2b744718567194a116428484a8994b248c4a78ca516e52b7602690348ebf01e403b8039006a00dc3af497d926e2404491894f0c2e028c0018019002e005431e9039125e0e1c82c88e90666090465388f511f621245da850f12fa2b7281cc923129e006400b801512360c9c73588131006256c2879038a0b324dc0018923129e185c051807900ee00e401a8019002e005401b8387070a23a446a8ca711e623fc82c88f10ebf15141af875f07d94166491894f12422464014850f086610ac40183350eea1e5c2d38163032f074c06d81969203248c4a78019002e00540518003120224bc1c388e9124224642f686f30df2239455f90590e7a23b2480c3b7064e240284bc3d10b561d4a82cc923129e329c47a87a317ca19e430b8921005236b4481863f0e9e0f4426c8adea09f005400c80170146000c01a8037209e41644978387212223a447690959fb236b282cc019002e00544568923129e41645c08ce4a09f005400c8017112e248c4a788ad0cf2028c001904f11ba)) (q (ReplayFast.packedGroup 6 0x176a837c35d018e2462610ce5d01ba3082834c2dd0801419e1c0829306f5418e05a80af089612aa70ace150e3d41863638640a0b31b443a7504f8b521d3a6cfcbed0f460f546cf834ca07b16943a750378b5e311a7afc5691ebd40c63628e66a04f11643335017816602bc12e83890551404e23f8666a0171084327487ba04e26f480b900b10f61c8a686c15f02ba031c099487b8a1a024c048809511ea2e1c3d185eb0bce404c4e289c90b3a34342e1852b13ba108443d874ea04f404c2ed85bf1a59405e80589d10d12402c6869013816a02c42f3860d139140365ba852aa01715248058659016a02bc04a86730cf63e644dc500b8bce27240488093012a17ac4e280b1016a18342df89bd0a1a170c4ee859d0bde2584052891f0e3e1e1c47a8b870f4614b43a787530322136c171900795be2e727f2c0f70a813ed6321871706913e66257848309613e5e1de8a2c987b1a1410a8c3d12353dc63798a509ecb0df46f2837a9de706a46148edf804603f2739c32d080239cc1d34ea586ba0d640d38ea49d870d6475dc3d907b6020a758c35d06b2194432981a709da3a9617b80829cff1a645c24e538ac614f26dec4ef0356020a28dc51b1ca536862cd8747037a06640bf4d8b86121c326b5c50f157135a63b085450c9a0d7a6b2c8b9102e356e7dd86429aaf14242b9860a9a47157c2aa4cbf8d2a30da650c6d1194132066f38a3a91df26c400e801b003e23ba468c6190d960abc36083ab1066234263ec5bf1fc1318e6278753182317dc3c14bd7836a0bfc55f4bc3806200bc3234baf8cd2199c237826300952c3603788db0da92b5e3198fba91ab269400e801f00362352567c1c7025d25d64ad836706d2091c08689f292b729fc7a88a4687cb10c43b7400380060f924abc0031f31254e0018bae929f000c5e1494b80063ac24a1c0031cfd24ee0018dbc8133000c04c40978006025a023c003008d026e001809a8093000c02449378006356a025c003009524be0018974924f000c6b5492380063042490c0031ad124760018da09233000c6b2490380062b3a480c0031619020e001808291d313b422848dd89c2131244cc19d02fd1d6630f8804858b0ba416244a986b60d7c1c8823688b70f343ac4415886610ac56b4245814601dc75082448827142434984aa80ef2c4c4818076848b38ac55f828305ba2b7a09cc1b50281028e1098077841a2b6201cc20f06520d2201bc10d028100d65eb852e80670e2c5f440298a1a006606e8b90802f0e2c00ac6ab0e75000e491894f0006006400b8015014600a4493838d070a0e2447488dd115a0854341872711ea00cc4ab861920121b1c36588ed006a23c47b290131b16372201acbe51246253c3218899082a037c83d88488067005400c80171246253c00180a30052249c1c288dd071222b410a838d11d21a0c39388f517da31943a288a28053028c0018033125e01dc0e981cd006e424449b89010072006400b8015070e23a4491894f070622b4341872711fe1e2447a8be50272248448c802908020bfc3bf8abf11c21bec56f8c8f00ee07644a580370032005c00a803511e2404c2e78fe1048a225a03bc0a3000600cc4978037212224dc4808019002e00541c388e91246253c1c188ad0d061c9c42288fe806f00cc4978035006e3f6403b435790e601e627e8e7680ef006400b801511da028c0018033125e0e1c4748923129e0e0c45686830e4e23d43d18c9711ca01e403b8035006e0d7c3a283ec8073006400b80150146000c019892f070e23a4491894f070622b4341872711ea1e8c01c88ed05fb1b4c139c3cf0ea100e600c8017002a000c0518033125e0e0c456838711d2248c4a786830e4e23ec84889370f4a1cf44724033826a04e44a98019002e00541ab88f104e600e441f84a9079223b40198019002e00548419031115a252c18c8c7c80732f6400a8019002e0d5c4788135095223b480988970e4600e44ad4273802a006400b835711e204d409c8953095223b413988b90f7e1fcc4318bd9201a005400c801711e240c44a581d91246253c00c8017002a420c4568215206e250c490891900521a44843857918c624ec48e810b009a22dc22d82850512036421782fd15c109ce00a8019002e0d5c4788135095223b48098897006600e681b903104e6250a019c019002e005401983b71146005400b8019026a0d5c47884a920f900ce485883f002a006400b835711e204d419c80030272254c0518039006a00cc01b839f04ba1a541528315081207644a584130a8912a619c813912a6028c2548c8112162b22640c0a30272254c19c84a90032005c00a8bd9201a248c4a78019002e005484188ad1f8224742bc8d568953000c36284a9127f1a545e644a9800601e400c839f206e1a44333866904ca0c8c3868d6d093a355a1abc0dd1246253c19c81350272254c05180390066006400b801506ae0f244be8bed107a23d425488ad073e0c6449f8c7d1722252c471857f0d2e402a1abc0dd1246253c00c8017002a0d5c10a8c8111061dec48d834d210a228a640c13912a603741ab80a3067204d4137839f127e32042974b918d0a10c45c88994927f248c4a782150032005c00a87190a1a0d240138819127e2bd47b8893a9903248c4a7835701460ce409a826f073e04e44a98019002e005421888e3127e) (ReplayFast.packedGroup 6 0x27348578db0935b27544e686a5016602bc4d64251989e0254049809104a2431a584c0f713a30e3c1ae425193aa27342ed89c9161209444e88b3b0e3e23d43d18b578126024404a874f0b42346c4e24b0993aa273403a8231161214e484a4b0993aa273403a82310d42194a128c07513aa27343478251136a21ec4ec8c3b21b526b61188c7291230f0c3a8487b877a36b2128c5db04a201d44ea89cd0d1e02cc05880af0126024404a90d116ae270444889d910f6162c80b89b1026626b41558155041208c40678ba31e6526b60498091012a0e3c4d6489193aa273404a8c6d19fe1514222889108fe2c2267fc9d5139a01c467f857d0a722e2407d4cff93aa273434780711a122e141ca80fa96af01d44ea89cd0d1e176c4e48093012202542a48b570e8e27142d08d0313b230ec67f50d18bb627240498091012a40b42a48b570e8e27142d090d11a062762868cd4b20c7031c5874c0d8afa2ac61ca873684a301d44ea89cd0126024404a8251089627645c489ad9cce3cca03ac9d5139a176c4e480930122025403a89a921a219cc86c89d1135a276434389b90896418c606846f098e1c8c47a87a30e9e16742d08545138a01cc03a87471562166a857c563215d436e63685db1392179c4e08cff9a96158c39b8cff161d43664ea89cd0cfa19fc4ec82511371435e16f82db050543464d689d921a226d486ac71f11ea434e3d1908ca1a3176c4e48093012202543a389c50b422af2867c6890cd126b64d68563205b34b44e04d25a05a232a4d6c9d5139a26b469d4d098d161cda4d6cd090bb627244d489d5139a09444dc89a5009a024c048809503b2433c4d68387136243443df883f0bca3ce469289c4a1a331b40a38145019e04346a589c0a19f26942ed89c903b227544e68251137226a40268c6d1592242c3df8147214f033c2a04d0998da27544e6809301220254684857d1e661a7456483cd1216205c39b838d1362150419290a6a06f185c81b50cd84f212525f4c39517d120de41b83d6a19708dc1af50c98a66033c1b050c795923cca6d2cda50e3d43161e68fc11f99363e5c38be51b1d3ef65f28bed1f79430e4868750a183008410089189b1f363c29550bf864a0daa85ec61d03de190285dcbe50c7d1fbe1b587ef050942e61928af2a16f008c07d50b588b23782859c12f1ec942c62be8f5c89073f4c24184aea15f179c4e050ad88661e1a855c2dd05c61022852c4dd09ae17f283bc2db063534b62ed8d2c9a5f18646584d278d8e186464b8641076a08241ac4cb5840208da4eacc271a4e32d44ea85db016a02cc379870d0e1e2744348876a9a4f18ac03980750de232d62ed89c90122024c04a85e50e862712613ccb50bb734bc4ec907713ba349c4da83bd184e26f42f980a5123e176c85289c0a153063c20150a7819e0d1c07b89ac9a5f1da469750a590f615dc3c18dad0e4626940e988f511fe1e8c3c48bb70bd6100426e82dd1e25428e1e690a1864a0d1a83dc8b70635349e0498091012a1d1c4e28d270bb7176c61389bd016a02c42af860c9a5f02d405886110bb7309c4de85bf0bb531c62868786984f41dc4ee8c7120f615ac2c089c11372143469788f50f46427c5c3909d184d427e1e88c858b721d4a613cd2f11fe1e24638907713ba321409a85f312c2029448f909f21421df43cf87d503b6309a697cd2f19f142861e78961014a23d43d187510f3e1b4c36789cd13aa303437c89d0a13f31c469789d9190a41dc4ee81350be6029448f87d10f26076c1e787231b5a23fc16e8789081142762db842d0a5541ee69789d9016a02c443d8b570c1934be63885831a5d34fe1c68736990b31c42f789c116ae15ac83d4437a01e10da638cc85016a02c463886109a37346c3a84c71990a31b483b89dd19f2167405a80b311ea1e8c638874e9a370ef46924c85990a346a694c0dd079a0c94576caed15e53216642907713ba024404980951a7e16944e28961014a17bc84e8abf0dee34a284ed07713ba1c8c47f87891a7e16dc2dc80a5123e2b7c84dc3cf20d236b2849c0dd06993d7e115835e9a7f321428689a50a9241dc4ee8521014a247c3b489d910f61c8c2c48c5111ea036c5c387a30a561d4c3a784db05c62b7c2f78f5f1a7e27427afc961014a2e72642c9c1190a27643b48f5ea10b018c83f4c85934a42144e68b57138241dc4ee80b50162024c04880950c1a159c4dc868108621c9c47a8be5170e1e8c6429093138a16947735093a0ee27743638d28990b10c43408c5518f61d443a786470c3618742db82df190942165ab89c1016a02c484285670c1942164dc89a5213602440498095212642744e2907713ba1c8c47e8be111ea1e8c5c385f312c2029448f87470e8626d44ea8bb7077a1bdc2dc8dad0d9e4214797509da0ee277428785a50e46314447a88fb11e603745c387a3176a26b4295908b0e9e1084216842305c6193c32a8c850ce6082411889a9009a0a140fc81f71005426e1da907713ba024c048807300e2025439188f50f46422c4e2874707d9424e362907713ba024c04880951b5a1c8c1de88f5136a1e8c3a785a521231d1c4e2508d877a1d42844c3cf080142160dd81b50282051406780dd009a26b44d4823106bd41de3b39076a1071a3c55a5077a0ee02d40588610a0fb1f440ed507b816a02c430650778b86))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45a63478668a2cf0c441334cc38862330a8b2c68d2129458e1e1889122c33df41d4515f819e3f82798c5611e6145762a1898101f5456e12e8b52a2b311ec0255157879a100a8aac38900b6055a8a9c47d07e20fcc4d6515188f619c28a7c30b0e1d453674f831905113b6e0e98eda85e31c4438482f10645452e3f08796a293248c386475f8ebe24426bbc3831aed451e23d847d0036012a8a2c1a303c9450e00f801b003a009a8a0c383177944fe132894b0ab944f605c8116a22b0ef479c9115107944ee27e8494a273020c226853c9233246407e807d046d2f8e026872717c6050a59ac04d166944de33482650f0944d6278847ea2670c8c6b651318aee43442a0512f88e2156a896c31f0e19408637b879e9ecf40847b350438a1a410c38f512b8b4a1662894c7050dfa0be2893c23d048e024c51c51259a96394c0d384ed01053b261e6807b08020d148398271049e3b2410d4c6f879a20fc485901908062b2462682dd18dd448e2008bef068944861c6838b00ad447e2b18554a23b1abc2bc838b0e6d446e17582c8a23309941bc5117844a194a88ac7a316bd444e48d861717652e0e1de8bb7211a100c20085a90b5641a45c151118e2e0e9a160c2c10039443e381860ea21b1a343c243e187c20f7c0414ce986b233a41af506985c641a274fc2df1d3d442e197823f06cd44268848a0b0cfa2a72884c6750d0628326decaa30d06284a038c0711b793b0e0388ec29d6301c4758400380e2000a4a9c07112a5253e038894e929701c44a5493b80e224ea00ec0710039006e038801a803f01c400f492780e2249a491c071124524860388920923b01c448e490380e2240a480c0711201015e038805680b301c402c408380e2020a883c50d204b40943914ad58cfa091c56a8720962719d410b8b1305c60d126b8c6931ae144162f58a90a207185c33a863ea203265c4c790ff8db21b0a87ec0710b96171c04150fb83463f72877c38501ee43ba830c61920c143e617a835e958301c400f8ac0a1ef1b1c5bc4ea580e208c47e1865309da3a9287acb1715a2424438b836aa1e728dc1238a94a1e31da46aa4ebb80e23aea877cfdd06ba43b617990eb83560fb2874c2f705ea0d82873cf3921cb24cc84650e38f5a1f4a870c5af1a613c26038801f1e11437e2ab90dd818e04b26a2cd451671436e12386790c2e085432188b515a20d9a86cc5410a8a15cc22850d180e217342e88082a18f00845958387018e258a857c071003a006c00f88a2a12b01c42258eff0c9e194c4c084ef05ea020a848c2470cfe198a824c4f3083a131281bc6990cd12d4e34d8b5298e7070c639502d8c1e1c04306501788fa140427a4fd1834207927d4c68d0cd13e9633a8a249f1f0c2c3864f3188e2155277ec6ad095d3b2e3798a269d931f943ee4ec58b3206e48244e438d5a1c4a715c619157136be09380968907120c14ec071053a015a6a4c933176d0dbe196836e9a5b046404b4d1b8016285a68ac2e7064533fe12b82a699f315a42aa42b784ca19a20fdc1fb056d2dc630c8b7099eb285c1968a1499c714347f3874e998f293410a89fe931b26344fe4c73819605fa636c9e11e72285a4abc0710036255a623cd8d14da16945434adb8a22083c56d4c3b80e2007400f801b11d9250e038894296f319dc5bc4c278cee40da003c339000d273634589cc97f31acc6a44ba38d9634525bcc617188d2656342899496af1a1476540a3805e028a20ac02f082927760218fd093b3010471549d5864e3ea24e6ce6f1d9127264a88e4293831b947c749bd8cf23cc216bc55f1ec507f616b81fc93730c3476242c584060b124dac0cb1f4922ce038801d0036007c45947858f0a26b24d8c4731b7126b6038801b003e007449749a99422097455349a580e22fe24a1c01d128525862d7891f96f21c9a2edc7c5110502d61c687c88167108432b40a5879a33c2038c0a513b201c405980b513aa273434e870c816336bc22740af8b422eda052c5db184e1c7403880b5016602563b5870e8127048c1c2837c8123008407d407193aa273436286e300e101d648c906f00423d92038c07113b901ce2d78d0280e302bc4858bd919f202bc48587bf014a01d44de874b012240b44d88387135a26a44ea89cd0bb6272403980710a9236cc67a89b903b201340a38145198e040c1f683b1177502462ed89c9015e24443c487a30126024404a8d2d138217944e28747136a0cb41de8c9919c63b02057c5db16ae2722052c0a5012a024c0488f3300ea26f42ed89c90b5e21f405740a5812a024c0488f3300ea26f42ed89c90b5e0294057c90b08b5029605289b5015e176c4e487471b8902be05289b5012a024c0488f3300ea26f405780dd20fe4242057c549102e2e8c4ec80950126024479980b1015e269467a8571064a0f341a380cf02ae040c68e40a59746276404a809301223ccc03a89bd0bb627242d780b1015e0f0c1938757121621f440b8347019e03744d280a50a1a27042b8815f072a001a052c32707860d1c06b8b1b04123a0c2ed89c90b5e27544e68961014a247c29584210ca61a8c35289b9135242742118efc9747025404980911e66176c4e48075137a16bc39188f50f46116a59dc3c31d3109463528c0c80eb01d412889d9167627544e686a50716436a59dc5db139201d412889d913aa) (ReplayFast.packedGroup 6 0xd7c1da9004a41f291c08689e4a41b025404c92058d3e30a28f5ca4523761e1a8eac38506b902563a18094a3a3071c0e280cd012d3df67be83a6a35f29545208aa9155e386450950b3976e29326f2c555094613ac22b85350aa9025685986a92166025404c84eb23aa17242df859d0842114401286730d561a446f283f907ea071c595800b14a2293452a86c7240942ce04c91d50b9216fc04a90fd0a7642cc8d791eaa16719cc3b58d2f8e1e0bb4177832106be0dce0058a51149a295452991f50d8e34ba04ac09909d63ddc8ea85cb0a6a15542e4853b0b7e028404e8311061647ac8e88023004a10f4338809507ea079c355870f00b61cac1b990b2a3a302648ea85bf014247ac27585c908a21aa48e8520b8d521142904c6c723ae2bd45fc50058e3e23d43d18753153640144fc51d58e7e4752900c32d1f714756210809909d6475422b84a30d5215542ce8673240219cc3498f15240a1c8447a87a30ea6358c903c6c7233548168c9874f121622e4901c63f2335480653b8a8518e22aba04cc743013147fe75d835e81331d1c04c4ec98bf63b225ccca63141e2a945408b9913e947f63798a4f064e0f0c7808890a2c70c9c8b147f79e2a1c8447a882d23e635348e287f7234d47be270841b089d474e20c8554a33b31cc2cd518f983615724adca3312b62812880ceb713f138a607680cc9733117c7a3430fa0de0df204cd10107f202846a0919d06160c3c18883f51732192c21086730b1e166c39f91c91c5215042908445089611348c78099019605d41be8083059e0be41f4838523de474c2c586710be63c548d391fb876a1c9c6d688f511f623f447f87a316ce2f843c48ccf1f1a13748fc90a91e2547e60008924a3df31f48f751b5a376291c5168a43149e27fc7eb89e4a203027c6a091ca9c532e648ce83f901420c446a0859b02c247247148023019644048e986710d3a192c33991f706be476c8da51f79e2a1c8447a8bd9105a47cc47b893512ee26cc6378a5491ef0c9c47b51018aba126c34484809c530fe40508d410b36472418783110c96108404c817f083210fc0ce867106be38a434e8f15220229545568a77150a2aa4515832723ed44061fc830f0c5619cc88051f78c3e441a1b9c15706e6057a714c67107ea18ac2ae81230d3a19cc8fb8a5514ee2abc4fc8a2b064e38a28fbcf1522031c7c47a88fb17b22fb45b38f8d23e644046378b49969224d2880d1010de6264a5ccc7470e7e2e628faccc7142d11de2af8476a3e347c42cd51f39d9628928f8d1c90a8111de2ab855512ae04a423b804aa3a7126c8d44b99a3a62e641fc51df8d26477a8e9c09f23a52e660508d411732166a8efc6712353106423f518f9a9615f4397837d019604ba865c00b14a2293452a8a5313fe285c363918e9733477c04e91c90a82128c185831101424674210867307ea47bc2ba855f173246a420c90caa353028423f90cb8ce23c548d4871e973302748e485410aee157c2ba84a32196008c20c812f0ce22e6435850cb813a472404c90d902ea02048ed90caa3df47ac38787290ed547b61c7835aa3d71284272850aa3cb0c8c38751df8e8e477c8f291e9838a0fe28f2c3eb0b35472606491c8a3bf477c04e83eb0d5247928efd1d5062219c404e91df23cf19cc210873f07d6478c35691e592f2166a8f1cf150e4223d45f28bed233646ac52a8a2b1236284a4bcc45308ae008c4bc51e18942139422b51df87ea0c4439f830b013a0fac8ce91df00fe02048ed859b219705fc63980c91732432a8efc73f07d6115422b802309461284387876b23bb368430651db80fe02041f651d589361064229519d8e8e46728d9c3cd144546768d991d3003a0c3c4d2919d0c96081a8e9c1c50b361d0c6a0519d8e86474c3548311061e081c8ea84210ce608248ce51d9a0c21b1c57a91d7921a42328ead1d3093636ea8e9d1b31a820274012802108a201fc0bf859aa3a30c2c04a42bf857e081a8e7c6f3153d47367cd8a04a39707142cd51c9833605fa767cecf223d471e00591c59ee2293a8e1c3270fed470601a871ea37f2a545278a2503aa27ca8deca730c3e29c2879d0f3141146ee523850d148946e601280210b3605fc03f844f236f128c24d8554a36b1a7c227518ba31629ba8d9c747236302848d7c09f07f146b645c919b2357464c3218bf9144e085450751a991ea2f645f291a5234f2ab43798aa8a34b46748cd802f17f2274c4cb91a398de289a8cfc8ff0f12467c8d0c6f32329467e54b8f5513e946768c9919b16de3c5678a8aaaa3372a7c3798a9ca3330c8c04a519795462aa45098a411456436e19290daa31b463453e5195952a179c53f51939a8e2a7c30f8a9ca3232a0c2f38a98a31f1864804518d8bce2a4a8c5c5af1525462630c8b6ea30f1e2445f5185864a2b528c1c49f0137139422740278132026c04b89ad11661bcc472804b008e15743a180270bd6225a26ac4d51e2546062df85730a123dd47e8860ca2ff172c6a5517d95521694545517b88be143424683a5101d073e0e781bb02892b6e58a8ee90a662b6c2955179998214ac2878a78887710ec25584df083d45de1118cfe8feb14243fa51758d423a928b9c335100545c61128b0aa2df15947f2516d8aca3b5407b854109d6249c001916b845a0d826eec1d703b2377276ac0f71da9)) (q (ReplayFast.packedGroup 6 0x25c2ce826b0c9619cc34f86a1185214ec2df90ef14a62a9c54c8a11155e2edc485891110461e247a88f390a3d43be2df859d21de002c38f8a5511ea1e8c14f50ef8b3a0d7c1da872111ea23fc3d187890ea62a6c8d790ef059332644fc429f8ea60ef46268a1684bf0ef41e68a16812f1cfc13586730e86025c34f86890d42097c14f8f15084247f416491c722de38645278aa9154a28ec5308a0d152a27cc38f832d11ea23ec47987a3105a2d9c5688f5b1cc239dc82684f9242147f68658f15247a477439088f517b21e8c8d38e19154a47f45124e198de6386291ec71f11f623cc5b38ad1173247143798a7f247728ec4f99239821a3cb270cca51141e386451e5237947624ee3798a3c84bf09ac34486a10d3e025c3a1809504be24ec16491c704d61d0c3448f150ce61d0c135869f0d121a8412f8095012e24ec164916f0e3e1a2447f8789237248d43798a4f15523ce44f952358de62a528dcca51155a2a5c79c89f49277113c03f91ef2372166c639855d07021204050826884bf09ac34480970e86025414f87030d123c5433984210d3e1a24350858f246e17cc29086a10d121a7c21086730b1e0fa491a864b0aee150407a80eb1276009c91c825f040a250c89485010c1548e61bc8149070148de2f985211e2a477491ac71f11ea23ec47f87a316ce1e247c68b990de6254452789f3155247ee1de908d176e100c83486cd03a63c4a8eec5771fc92cbe0c78408853f09ac34f844f23de1a2404b87430c960a7c8f786730b3605848fb429f853e47242cd47f7965e39da164c55f23e2350427985548197293c4488a248133032c023409784d61a843448743013e3504917869f09021574339864b01320b242cd809d04da05840bc8097040e446c67487f68593027434486a1013e35049178095070209a401082050c9610841648703a3424852164c5210d121a8434f86730b1e17cc6168da112760b3c8ee87070e060be4164860ea3bb0b3c2f985210ce6163c91691dd22520b262bb8f150e4e23ec5b38b990de647ec5544099813e350404e844f01020b2404c826d040e025c0bc859aa467295452585af1489026603f91db0b3605840bc809923ed48c62f38a32a45f070c2cd522d8b3606f4308522b81ea44c2914ca4b244b179c52351e787060d628f1d1310739477e5a0892ca3af29ec2d78a68a33f452c10c5199a382064c3c34dbb865a28fa497c9ad1b7624ba581cb030e4146060638046a02b0e744b14d4d8b5e2a5267aca8514ee28ac5df89f892c30884103470582f2025a27ac22d06b112864488a20893714347dc426b8e8609aa1d6c3c307590fae2ac80c7126d0c4e8e4835e8597353467a426b8e7e09aa14fd1db06bd0a4e0af8965202a056a135c095053e4884210867305262584251849b09421a4c356860d0c161c148c0845507d602042cd8da109ea06f4010801b04d60b2c1894961a44210843398f4d08a2114c2cd84e523b605844b085390aee263434a8f150e3e23d45f287a3105a466c69791a6931b0e741ad898d11ea1c7c5298aa119c32aac5328a11155e28a430c86c7187926365f29199131a3a745568a13145618646705199949a29448fa86190c8526364168bed131a0ef46ba49618b3618340de91f0852719cc21082930946128434986ad0c1a25848c0d1e3192715040788fe51b42475c8c0496185261a4c22a83eb00fe166c63981bd06f607941c291e685273d34228859b00fe1394639838106f60a4c3588d730cca099402484f502f2006a14fc673053e258464986930d5a432e78a872111e62b448ca895b0bce3af2649c961053e19cc2108f4d08a2114c03f808109ca13ac8ed859b02c2324c34a8f150e3e23d45f287a3105a466c7018d2fa32618fc6e0921f17f21d346ba8a5099273d342cd90cb0d62324c29c835f046e0804010817f013e477a649d1f1013a46624b0c09512c2485c03f84e109d6166c639906692c30a7c339876b1926128c250869306e625845cf853b1a5e43f24b0cf150ed625847f2871f0e1e0c548cf4961884225848d351a58de62ab2649c0951e9a1144358807f01021394275859b18e60e041329198853f19cc210876b012a46dc7a6845108a601fc27284eb23b6166c63985570a7248942b292290d2a1c3c14c829f06b23c5438f91a511fe295454d89f9192628aa8d2c71f11ea2f645f291a4a453432c913c39d06b548968db845100fe3d34275859b18e6419c7a684510d6201fc275859b18e615743328380a447085451552218b7e2e7a8ebc09f1a813a765268aa1144623dc74e871e92c325848eb8aa114de29f48c58c7092c32aac6b18a7312c22a5a8ebc6c717f22bd447d91d70e3e294a90fd0b30ea634c46b1521d945607544fc521b98da288290cc6a908ad482e34e920aa42f1a843568450a42b2a042f38a969d2b3a5453e52138de61b34908c6f7139147ae5428a2b148242e44fc40958e8e1d0c04a4f7d877a3df4626500594ee143454245e1a42229ca04cc35f06b20e1407e4095a00a026439f8095088a106432584eb084219cc35086890d3a17842ce91eb0bfe1804688914f0aba071c1fc51eb8aaa344678a8d1123d62edc53b8c71150948463798a708bc317848e3920d835206ac1af50058132483404a864b0ce61a84344869d07ea16fc29d8f15238e17242df859d21de) (ReplayFast.packedGroup 6 0x1bdc1de82b49a4f2f943d18d269927324c29e4e198796100a0dec741149d06660de819903c9379639f8de49b4316fc6ab40d581aa1ea2639c21520c119260818144812f025c260c7431e29025e91a873f0e8e1d0c32486730d421a7c70c84c10caa1b9c4919129012d1306119822b0e8e025c87e91290a8a020c1a98f6518e64604260859a812f1cfc3a387430e3e471447a88fb11fe2e1c3d18b670f1217846d08aa9154a0ef4846909f0d9e025c2014da18de61be46d089d3132e25545568d6314c615248468bb7213e41a42d78403036a3cba70cce19234d48d639f87431bcb19cc6f241b7865a23dc1b481b701822bf208dc11b008d48be079836095f32fb43d1889116361b1457c512981f244a2909c77f10ea484a90cc1bb243148b61e18327074d3f7e3118fdea43b04d408a5219836a0512909c4910926134c27e52058326063c45b51fb83a62b828fbc5bf23b9386638f88f517b21e8c8e28e19154a28ec19683bd1e021d42324c6490a6947868108792a3b3299c52b85af14b9471e533845f1509468e1928aff06cd46163799214a25343f42a24ac180362b02887c6cf04e5426e29e854501ee162a7b3c23323fd37963938bd91a21368637986f913a6265c4aa8aad14c62a0484f845f0bde3d9c3cf909b0f2534468f9898d0de6273c4c9895118de2aa24c6c9d3132e25546378aac86e72aa45098aaf148246145154097836a484a04ac5350d22025404b85c90a6a13ac4c68d10812f14d404a84eb084219cc3a18747012e10643448de51a2216fc1b94d118d26115a4c6c6890a6b1cfc29a809509d6263404a84eb0a6a368422b91b70b3a108433987470e863442865c3cd14513a762f38a689b43368404a84eb0a6a26326d0c73f0e8614d43a392050c9602542ce84210ce6344420c80230aaa3a746d091a69d3b242c5ec92609b43167414f8ccf241a0d7c92780fc9a5f06443c94c7d9406091c51845358a6a02542df84eb0d3a3ddc88f924296e325d45064535812a14d42758c7d16e233867bb855498fb02542df85c90b3a19cc5b887431e2a469c38f88f50f461d3c8cd86c724292dc62229250931b1a7490c4979948628045308f51145d16263d1921e812b494404a87430e7e16220bfc17f2392226403e84a88b13106c01287470b36008c20c869d0d521aac2c4897908ae47840b8922f0102157411b898d23b609ac923498d8ed248b22c4c6910836008c6d08419223e1c0c2ba9066894728dc2d78a308883493454b402994c6283c5408a2714e600a44fa431380162952166c6f314fd0256928873f0e8602542108673059a0c4c34f91b706e50c4e20d873f004a1d0c3a3859b0046106421086730882128c34a8313245e15741b9d1910e3e380c47a8be5242a2dc48c6431382fe01f411b831306e5128e33984210e7e166c0b086b1094648bc69744a38842058444c91c912f21504251855d0aca04b43838f150b121c7a383c38306b5162647f878911ea2f9474e91b917f248d490e8a5489473c548d3871f11ea2f948cd8bf92429110620d80250e861d1c2cd8419004619cc32586890d42471c189809d245e09a42ae838121950c4e44c8312859b4944011841b1b42419c25192510046106c6d090670e7e44a42cd8161004a1d0c3a38419012a1084339858f18fa02740d78171245e0b342ae910f0cb21a5422084570b1202048ed8237249e3a743838ce114a51c1e38f88f511f62f645f28b6724ae3e344cb895523462ab2220d0670be6009421086730a42110429c857701061c1c1da83e912c60e741c0823d131a2abc5558aa10d8e18649088c96931b1c7c8fb88f511f623fc0178be50f4620b45b387891f1a26348fd86190c7e325c35c83ab14a926364cb8c3f05fe1002383c5f30ce61c1c4c68209070208f48fb8a53155e2aac8ec8aa0a3ef1c7c47a88fb11fa23fc3d18b6717c21e247c691f923ee46248fdca4d154647ec4f851f794c6283c59a89f4a21f48bc2cd81610e7e10846975067a21e183263ec59b02c21cfc3a384210ce622648e4817f12f231f403e9131241634bc34a8237131a0d7c1cf837a9a5f19cc3588f15234e419c38f88f517ca1e8c4168d2f233544a604a92510046009420d87430e8e192c22186890d421cfc2cd81611b4219cc8fb809d02e248bc166826901060e048d38f150e0e0ed438f88f50f4620b43a891c5075635d435c8a3c8e0f0be48948706a3ef0584339889923920d7c8fb47078e0e1842932ca750a1a2a0a931c4dd0ea1498638f8f14a4bf286c10a8a02a4bb0f3466a525b941a49663798a0ea4af46244ce86c72445495615f82610039494e15d8206a447488c50952518e8e025a927c35f029e0d62926c5af14e5492e1048646a4932fe455d8c96a48b29fc920c6f31501436e3798a72857f0afc00e40978e7e025a229ca4d13fe293c86d8a2c812f025c3488452a41748bc0974453a482025c22992050d56482c9225247801648a2922c743238d482e354920b09d601fc7a691db248a14e4397835aa48b4674921c7430e05490604b84530aea4814910920b0ed21394305523f996a476c1ac519da33a155a91eca9d141a246c5125211957618fa229c097240a1aa422952058d3a025a8fecd4d14e143be8eb8a849a9b3534554426b86be0d641c980fc812f09ac04b90ef0b924812877c26b0d12))) (q (q (ReplayFast.packedGroup 6 0x2aa436384312007438455d899c9dcb1bfc8d28d11812e1a7435490db232619cc4d0890b117223145ea8de5239e49fc3798a5113a6358c6138a96994b013480146ff812e32942df85750c1614f437f8094994b025c34e86a90ce632945278a9d154a29c45308aa908624822652c0970d3a464c35586a90ce63b945cc856917e2436c6528a5514ce2a8c5098a2b064e0edc66a4ca5994a473c8d5927e994b22e46884b99a34e49fc8cd90db232610c43798955132e274c8d6838717e2160c03a8b990412329443051ada35a31bc8f94ee5812e1a7435586a91dca33e422c927f23261bcc96aca51141e2bfc51e4ee59dca49028d5c43123554b4e011812c9dcb464c86d927f238a1bcc286845f141e3b9451e52c394aa299c50992c314813b961968ee52121338e2d78ce2a2c30cb41de916121193a167428a82a5a308cc32a52cf954a28f47a88a0ea59b2a5c0ec89f4a59708c440552c985e606740414b1d963a05aa82cc4d920b14b1e511861714494b1611691e6a57f4afc55352c388be2bfe7a88aff21214b062d78a70a527291463e8d5f1461309e30b85af0ea6242c45c9235120a2cc443e8431162a309c29585330da61c6428883a9074e061c0f89292a57f3d4451f52bd865a212295dcc95136d4ae600e801f11614ade2a2896306ba089c87e43658cc60d94401444188822ab295aca5714b22864286928ca5670c5494349a1a43e48cc8c589a108814ac65058f5114714abe90c92ad809a0c6a955cb1b24354aa61de83a6a25301f4894527394ce476493952a7a11a48ca877ca8521de4a965db8a46a547047402352a1976e292a94fc1b303b54a7638c8e80a53703d47ba4da98b020e3c07981e31b5143a687490fc8b7b01bc44d85bc85870b0c10341a38342068c1ad529993ca2edc4fc40bf817e038a94bc51301c114fe626859d0a7d4a562bd8fe4a5271e4c8b9ce5922e61db2948c59d0ea54a3e3218b8119e14a36193880291bf0cb446f528b8a1a28c2475c01f11d5213e5f28bed109e212204bc73f012d4a2619f91c0a50f0edc2005283948e0c9c50e527d94960c9c510526f94b2179c52e524f938e1ea27acc0ad015217f26cdc6c51591325605680a7137e117c2494adb99421c5484e44f5867e14ba260c5b91eb1025e04b84c086832e8c55d8fb2843310c430b85e924ce16bc61382190da6242c45c887d15b508667d98c85200d0356299852b01be3252065c3251d81025e04b874323361d0c8d382190e86025c06a867301961c7a09cc3d909e9032e8c988f517ca0ad43d1858f0e8e04e41a086c70de6032a1a0c8f50f4629442c48340827323d43d18d9b11ea1e8c52881390b131b4c1e28750868323d43d189d3132e25545528a27203a1be42c486730681366e363908d238904e647a87a313a6265c4aa8aa514a2407437c8139250a17a47ad8ae0827309bc8fb85bf0a8a033c09c434192aa274c47a87a30a420d022c4d2850bd2366a1a0c5f324dd04e647f878911fa2f8447a89d3132e255455289f5203a493c0dd813884331d0c04b919b012e1d0c06a86ad0ce61d1c38f91a7232609bc47a88fb0bc22f945c387a316ce0d0419c88f50f462f942f0919304de16248308c971a620b7c10c458991ea2f942f0919314c62db462a82e10b110d061a092830b5e298c5138c551f6649f2942cebd15294a0e3638c550de629822c4c339232609bc47a85890bc2086647a8be504323154940ca6124ff1bcc53142198b7223d45f29235105a1b1c3a689d312aa2a945318a510f261e5c37c8b150ff61f84169821906660e9a93ec6c70da21d344e9895514c629cc21885b918422b7c3c78873009e44ea1a0cbe5170e1e8c698875314c629cc5138b1508620d04299527ba31642ca93cc1b90f5149de5db8a4ea4eb2edc5225273976e290a938c1a9010549be5648c4d0da21c848258f1281ab0354260526d95762b22935c0db028149a640b8c6e95830fcc1f88ac0a4cf1b4491a8abb193949864de8abb05f907ee5f2882d137a1e6c56f8801157e06e41d581fb0751366e6cd8ae0a4af1be48db5251815202ac2034f0980363c22927c6f9157e1e7c56f88070636408a926c8fd115623d45f281d9214a17f42699102a48f040c0a051b78bd22afc56f90898b6a0f443a9505989ba18fa825c8ff0f1223d43d183d121521d4a80ec7a317ca1b4482591029bcb010c020866281ab1d0c06a4cdd86324222649c4db0e9d32161ea8c848a6b16cc82c42b58ce6108466e853481ab0ad45528097153e37948c986b10e7e19cc38f88f5155a283c33980d519262a5c2f3901d1501324e2b985bf1926419a80ec8ff0f12283c3398561203a28f471d91b70a7a16fc3a391b8a03b23cc56888fb118e091c3318b9397260db206ac339090a035219bc5b9203a1d4a06acbe514e648d447d88c70df223fc3c488fd17c223cc56889bd0f462e1c4aa899713a6163c84f806f15be217455f80d50bde2a0419b80110482118c331523588661b4431f4337947a1e8c84f8955132e274c3be8adf0f262afc72c81b50bd206ec4248403152e0ef481f833713ea02f40a040d5848e442c331836d0a9e06ec06a42b5812e1bcc5068a9d232619cc2c7871f11ea0ad439f8aa8856b1b1c4a889cf17ca1e8c3d0906117f234c464b82df041a13640ca879b00de2004437902f0d82) (ReplayFast.packedGroup 6 0x4b6c398861723fa1ca41c383bd0716086474485f303f646ac60941fba3fa1ca41c582190afe21941c383bd071a3a243b4871d25b61ddc5cc892d12de26ac4f08a1913f61acc81c90f710c21be42dc85b703f51ca610c91fd1d124b6c3948a4f149a46ec51686170fea160c1c9839502a2285c16589ff24ba290a3faca47149e4b6c4f287f5148615fc24147f58862117c7eb8c7913fe221c1c88b87177e285a394c21923fa3a243948a9d147629fc196850d0fea2bcc4f98393072a48223fac82110921d0c6a34729843247f474492db0e5225344c789cb14720cb43fa8393072a288c5058f5110b7208c63747f594fa14343fa89f1021a2bcc41388110aa2117c2418a5e8feb15fc2c18a5f13e2117c7f98af28e5308648fe8e8925b6185c42d8729077a1fd41c9839502a246ac52c47f594660cb41de8983137e25043b492db13d6120c52c84310cee4be46528a1d07222812394c6171d121da496d850d0e520e4c1ca82cb109220840a88bc112f105463b485090fea182c0a88fd3095e106491047298ed24b6c39484838ed21424309860b034a079404f84830e21216e10c91fd1d121da42f992db0afe160c7c1885b128226fc4c18c1314660ef433b832d256a4be41c88a1c90b71da42bf85830e533e0c97682cb065a0e4451789fd10b61ca2976c50d0c2e21244108af3178228ba744ca451d1243863b492db0e613a2653785f30afe15a42c18e89070e0e2c8704e898b1e3a2295acc13146634445024f8393c60cb47c14777864e1dda8fec21925b63cda8bdc50d25dd1dde1de86170eee3e0c06e83471026205c95a8bc1137e260c6374f8393ce2f044f54f378ed21cca744ca71127a26ec53789e91462295c5348617077a0cb433b8af310422f943d1882d19422edc7308f8307512c765278a71152a289458e89f2998f0cb479c89e284333cdc6638c2704321d0c75e4c27955247f493b8f3f0f463b842b883930596309a10cc21925ad24ce51583131d6e0e544fc4219998e3cdc8bd8e890b5e0a7c48887891216208c10c8557020624cc50b8f391e5a25c28bdc38707220e4c8bd92ed25f71d0c8e252ed8b5e2edc485891110461e2479c89e31ea2277a8bdd2ed1489331e79b9195198e2a6c4a4898b138e2a4c5368a4b14f6185c286917b144249f497bc80518dd45ee1c38393146e4bbc4f74cc79c0645ec74485af198e002c9124cc7872a331a8bdc38707220e4c66392330b5e4bb279bcf3725ee45ea68bcd1718dd4be606e8dd79bae31ba97bc5491536292c1de8a9514da2a4c96d87370e86304c54b84310cee49228bdcf3722f62a52977c32d1092208457950f78a1a185c5db890b0df217bc43e8805168e14ac199833520bd309e7608a3a843316bc14f890b10fa15b42b88bad25ba08644b789ab142e309c50c4f37a5b63cdc8fe85e714fe4bbc39b4f37a5b645ec39b856d0e8646944d0890b10fa473c86d85af175a3cdc52190f714a13cde1de86f31e6d4b26064835b06ba476c96452f585e6020a8bdc74323092f0628686170fb62bd4218867722f62f0431f40c98192066c07e52f3875220140dc850d0f514bc62b88ab0a5df15c479f4c27877a309a972c1d9107e22a464c84070bfa17a41dc83bb05fe13e457052d78e86469a79bd27f132e274c613c677184d2bee38c8afb06b53a263a190da998f3cdc9124b1d864e3a22499c58f12662c7452a829f079a242c43e88171e0a279477083950596331c1a24b1d9266002c1ca838b25ba185c58e4933948a4b941ca8932843308645228a5513ca4aae14f910180c63c1210cc93322020c9c14f890b10fa2eb4744896713ce268c33b82189e7f293c5548a9513e63cfc93b4b1da5ae0b2c14f83bd121624144888817100a2cc43c485130de617a41d383a918da4aac37c82d31d062c72499ca7713d2286c14f893303a94bb653b89e925262f6c79c52eb8bce292a79bce03176e179c4888f3713d54ba630b84311ef14b9e27784e70e254b960058a44a5c719fc50552e196ce125296fc1291ec94b765268a2314de2a4c75b89f09ef33de429552db8e7e1bfa96cca5514ee2a6c96bc9f91d6e28aa96ac5bf0aea14f295cc2ed05de0d7a900c431240149a600d92b8990f082464346ff8e861bfa904ca25139e264c4a88a4f24d248f2149c0f7072615f414951ad9c6a230a7eacc79021a3f528d5ca05143a0c9c66a4de98b0637a2870c93d137625fc5018a1b24d2246a394c43108be185c8709039194a218442f886912622f945c38b170f124984650901f0bde1ca2870caff13c53b9610a8803116a2c52688c4311949300e218835b06b2033c1048c02987b080402447298c2e379437c872908be26fc57047299bca42444d78ae08dff025c355869d0d5219cc8c986ff0e521bf43b480951a22293c5068a9d152a2a945308aa90d8e0ef461e908d2492289448884310f1229c479c8ab313e534468d386ff0dfa025404b87690e521a748c986ab0d52344429e859d230a447c22c921f12221e2437991b914c638ec96a46ff812e1a7435586730dfe3b948708a4f141a2a7454a8aa515521b1c8ca8563235628941e1821511223efc48551ab97fa439c4f950e1812e1aa434e86ab0dfe3b948c991850ac6447c22c86f314a2002c5f892d514c53b9637f80970d3a1aa43398ee5153a2a545528a7114c2)) (q (ReplayFast.packedGroup 6 0x39d29acc583249d4d5e1848668a6ab11f467c53539172191419f880496b301fc5ac5351934a19a29a7c049009619b299dc01f003a4cea9a6ca23064a28e2279c4f30ccd2dc63b486ab16e14d2e2bf876917bd4d2645c899ca5c721949718a5e805300a454f52e3a5c62a729a3c81319e14a2e9458a32a68b0c946245343836a100a9a0c32516c9493e1ca8db0a15f493c85788e311de3c2446a88b31a2249a299fc955132e274c570533d929a263c4e58ae0a677012c023855ca673335c4fc42a9863e09641544f3f9e7e292a997caa91546185c99741518e8e054299bc6ab25e13e767ce8c6ea20316bc88053358d8e289a999c12b12ad4cc63a9875108821b1c8c5532f8cee2c5294dc325079a3b043d18bed10924a6c3a95101a2023132996cabb0c894cae1c988baa653292c53689ef14420edc6245327965626945dd5325871635f2991c6490ab9416e06e905aa643011c024837ca63f185c33b8c02a63b21f462c48458bd22afc8db8adf1222075c1e88844a0bf21f4402852b06620cbc82f531b86621dd208cc0e9023203326bcc6e51af14c6603e823312014c5e1c99312a62b1a9487b53139d763b0c1ad823301e6020a988c655012a1942987c42109214c36531867f141d4c2e34e8e2ca5fb0c9497e92f699ef28c463e8ca888b733dc22d4ab18b0a1abc558446188c210d297bc32525ed4c26088810f1585245e2bf8916a60f1b1c3a18a80806f076491c8c89006d333e43e852c95f72e1c3d18849199e2bea982c7ab01c14c0e79c89eaa6030e4c6c0c6a91b014bfe39e9192a5fb197c1b352f98a121c22976cc4913e14b7e38892c39ac21c2a95ac0630e9d493e00d801f249d4a6e292834691c7006c00f801d11c549761ca8d7ca49f007447851ab94b20edc8d55243876e0c9c624891b13bd2fa63b18be8a443037c2d8852ca413037c29640778cf201da3cac6f70f2924ae192892aa3fb008496f4ddd8152377259ac687166946d62f98006a2db0e3c8b6512b8a1e44aa779c0711de5091633c824480ef2f0c03b4bd781562f5a7bec3271ef9351633c8d44a2ab262c9274ddd805637725f1c68717c543d612390f495bb19fc56e5125a2aa056259dc327167540be2bb929a875b0c9c1d64ef385ee44924a5c2651295133e267902e91bb14ec779441b88362372038c2f700e143867f38c4c9b0b3f9c14f4d4981ba3142613d19310912c7653489e9247228c20a8c73f02a124ce1a387f5a51a204a3e4ca9f14c6335450747599b0a29a20a8d2db0eb22df496d81510f9235241c387590e8647141c990e1184d1f266a487430f921cb43fa47c9a5b61d0c3ac87310ae24b6458e87c921b51fd63fa8a5514ee24cc54d47f59a921d642ab81030fea3b841c58d1b000e1f2452247f58fea0e5468d800b246634dc51647f58f92291449e89bb12fe286c3fa8a309a931d0c8d387431a924a1279fca371ea228226a4c743238a4b6c3ac87370ae21d0c2f085af1e7e4b6c3ac87370ae21d0c2f085af0de635248dc50e1a1ee1bcc9678bdb23711f2658e90e114961f244f750e18b5e0a7c488878920731bcc8dc4ff384563ac2576c4eb0c9d24ae06e8aec8eb3054496d92430eb229dc542850d1fe62a14554876912561ddc7078a67148227e487b8fd714253fce3ac8a5514560edc1938a77150a1434554924325b63fcc47389f918921d0c4098aad0c3e200a7f9d2430ed21d645158a8514ee2aa496d892b0e8629541db850d155a3fcc30f89f925862dc62c18f828eb3490c0a8875925b61da449587770e86383c87b91b50eee43dc81c882321c228ec1968b70a1ef08c41c88eb0a1c340e441186f3259d40e61de883f1216100484683150d8a1c2a707c58307261cea705c0dd10fa205c5df8e0b0699239e2c18d3e8eb3490c0a892db0ed224ac4738dd900661d0c7078759149e25444c989cf14e2289439489f29c1f29a45238941137e260c50e872913d51d668e283bd1c1e14341de875923e63fce1938c491026205c401861f13191d664f083270eb1383e49e89bb12fe295c50d89e9140631bc22f867f009a205c4318e0f0921239e96d876905963fcc4738a4f12a2264c4e78a71144a0ef497c89f30b061cc27f9c2cb14d2291c4a089bf130628741de92f918de27ac411858312b63e0e1ca873a9d131b9c32748e78ed21cc42c187430596239c6a3ca45142e28b469489e491cf0ef46a388e7126226bc4b98a1525f2278a473c50d0eb248e44108bed11ce3124513475993c224944b389a313ea1d646374d47927a26ec4bf8a1b146227a408687f492571da44954d3985da1c4a68bc23113a12e661158b0a92d33a7453647c9a4fa0ef44a4898b138e4be451044838bce27aa10cc3930f9107ee5368a69146227a479c8bdb2471054610c81510ad243820a8c1fb14ee295410c92db150a2a8c554876902a2299c5e0832d064e29043bb8a2a82a31da42bf873b02a2120a3fac32d1a2d1dde1c387328e530ef43bb41fb84321da496d81fb0ad21cc20fdc21923fa3a243b492db0e520e1c1c5838d03f629348dd8a1713fe279400c892b148507ee8fe872922420e341c5838704323a241de81fb153a29fc5128a0d13e6143419380191f962984210857f1a7107ee8fe8729070e0ef41b182191d1207ec4a6898f139625a45118777864e4be20fdc2190ed2) (ReplayFast.packedGroup 6 0x4942a9c2670cd11316098809f024e1a4498c89230106193c22490128263049c3489315263237c433481311246020c3278449235235b410cc0a1064504c6348934f01da01fc3b18127262a08641c3839304ce04c40509055019a05cc0ba84c521fe1d2210cc0ed00fe1d8c98a869126320d6c75d819d21d603342a982190f0a04c418891188aa711fc05084f30b360c8c3a486d91ad9049e348934f185e50cc093866700364d4423a935720aa452436286e312461b6437280ed27ea2df496f8c2d0e5a154c1ad819d019930b63488b7d01da11d44a5823d2656155c08189b5286a1d248bf8c2d0b3a50dc1b68821104e208c3d18be1107e4944a1c8a4b148a327452a54398eaa267c53389f9153647e49724755877a1d52a1bca371482278c7a08a2ca86b0f6c1d951498e1a1c2c3b48e1c824f1a44617931526320274093832303ba38a47378e1d229150ce34886689c5305b471441dd8ad2155a0aac11f03ba03cc0aa5431847a29ec1b18691004a10642378b890c9e282413386e312461b9417d8a9b28620db4706810d262e27baa18c18314ba29ec4e3898b129220844118b87107e33742f78dc9157e44a456f8a6d0a1a4272a15c7310ed2421c39b8c1707264dc2440c9ef14f604344e3898b129229b4440883f121633742f78dc90e8e292c95083bd0b6e47ea9b8cdc915262a6c3a18747152e1b1c9b850dd961e306c04f90dca84f0f3474c4b6b85962c3c081942b053e16746a58ecf019e2daca168fc5946e179451a4b6ba84e2dac7e2542b921650ac488542f953627e45208a2b14aa50b40ea40fb8ac603ec2a0854309d6474c22840fb8ac6447c58780c722ba03ec20c807f08a13f161658fc4a85b20fc4118c1506d150ae4118789284d50a6a0f90dca84b509451b54278596508c1b49425942a278c0ea8a2ca837158c831941b161d508e5108c75146d50862ce8e52a837158ca0d941f813e507660d911ea837437409685410046175c22854198d561d8c72250638a86418c8ae53738afa4dcaa0bcfbb162907a60df81e8a82b15d459154138466020aa08c2010cd1503e3718d1ea81b08241a6540b88ba2b0aa04c40d08c5501e5378a890b3e2a4aa02cc4715222a6c2cf8a769ad71a046b554038eda0f2c3c94ffd9ffa189436a54019f5e0ca436a93ff8c4e21226ebc3cd1bad4ff634c8bcc990f321c29753fb9466458452353f98932113c23f85391fc130b62cd8c2d02ea26b4130934ea7ef10749fac4f3098d4fce1de90d3107a10042018bd703a62b7a8fdc40108060c5c8fd44ab88de10fc25553f18c2e32c29f6d3ef27da14b29f7c50f0a1a29e29f6cc470b3e2a429f5c22304aa0a9a21dc46f08754fa618b8f54a7cf0cac0688348a7cb2f94830820f17461e8c30c8d31192e416419d83d510921e5c28d8f1295b302f40c88ad8a1f7112c4c0415f81f20e4c2be90fb02bd127e32780a10e12127c70e4ddd90fe2e1c5b388a7092a37742fe53e38aae048499d53e1882a14ba746c3cd189a31bc7468910a7bf0ce414f53dd90b62bca59dca53167628a26abc7671aad06ce0d98368a7b74ee453a4eeb846619426dac59d1b6906c63478fc2830b06c40c28eeaa7b327949a28a16a7af1b34367879691cb007c00d801d11c94f560ed8406a7a70c041b353d18c323f9a9e7c67d0e494f3640b8cf0a797007c8094b1d8d3232f23efca69148a28c43ac87df163937ee6fd80e0a7931b9c38653c79e7e2a529e2cc1b0c9d4cee00d933a840b081413353c394da286c0ea89e8821f1e5c3ba810f06d14c8600d9320a7830b643658cb085d30ba416353bf864a441a9dec25d22d14c8e08f9322a0a3010c01f90511305410e021803f2086260a9ddc43123814ee6532843115412b165368ac515254ede5258a9b146e2a5c54986c722c14ed6480822f01054ece1dc8ade822700fc08953b18b5e0a7a9d7ca950cf629729d6d38714c24eae3408a9ca75329140fdc1fb14ed36ae53a8a7314de36ac53b53a78c32441a8d5d1ab14394e9652191f50c322db29b8d371153538367068a4aa74729b465d8a7aa7430c54204539fa2121c829cec05505494e6e3498096a7330c74356825304420a8a7b4c9ab1ed2269a9cbd2b114994e5602a8f98a1f301c487c51178d4e445a744c68d1d114e0e9c18a4ea7272ab430c8aa2883f11bc20f4307860e0b129c8d3870cf619f436c8fc314014c8e1c2837a89131164244932285570c8411682aaa71f016c0aa538d8e9a10029c5d37f14554e261148650a70f19d433d8a5ea70b0e3c7525383944a0f0c5545381954628ac8048a1289431284525537f91ee29529becaab15421b1c557537b8d021a0c500537988de129a9bbc41d0ccd4d061e6934083cf079c0d081a50a8146b630b8325212208548d653758c2e4daa9b9c0eb0a8543a62be8fe501ee0e4c874857d07262acc04a8736a6e329ec51b8a4b13de4dbe91c8907877a241c41053698596242c48888170f124da490d4fc59f8a486a9b6c57d1ff12f6e1b48bdb22ad4dae69287191fad00de54989f11472293401b8a7ca47b48f45275369879a0d125a6c6a316994d9e692845f0e2a31e2692c45f048e04346929090a6cb2c2c71082350102113a3b2c7650e61246648c8962a6c70e4c4a341a38346079a9b0c4790ccd4d7e4118c74a6bb30cc00e535b8d8a)))) (q (q (q (ReplayFast.packedGroup 6 0x409c2484acb99b622bc293c5e5130e251451a8a89138629245038a5b065a4b94218887d104614ac6af910b1d3512260fd8acb0a4e0efc348932b0912336e2f289ec89131a4499580fd280a049c02b8489115f1794535448983b217944c389451512270c50384890bfa229c45787a30f121d3c7f184070da20bfc4224489938625144c381d909ee336c52d804d0d0a10c427c8489121e210c7f191b7062e101a244cbe1074a1224248452795961a4407e812703f64cac3a385270e8638344859299243e276c4ae899f14aa4b946ef92729c1b208c70689db12ba267c4fc8a13148229dc52a939322160cb44028d5f1d3704247668243157d3836411887d164238344d08a4d126a28b44bb89b313fe279488581d912221e242f48f550806337418b83d1108a3b1c2898dce9c1b208c2a483bd176e50dc7a08905065a3cb44b389a3166206ec74d4b2193d23d0452245278d221d1c56580fd024e07ec99592330a4e208c4318b21198620f41de87a30e864cc2590cacb0d2203f409381fb265627e45098a4114ee2a8c6af823d164247643b7804d0d0a17d424a4527907e330c53b89f914264fa44cf895d13b60b242f483b90a4d330e2d78f3913d12b2e34880fd024e07ec99585491292262c4e38a0913de28dc5368a931536330c2c7874714960cb41de8f1d0b6e2b2c417883f075233740dc91fa959728dc525832d13de2a4c4e3898b1046218c7068109047a090c5908a5d158a01343428acb22753c7651b832d0aa6242c41181091b2a4552661c0fd1536049c5498a6d280a2a1c2878553121621f476b872d94da2b142954553a54234c424ec745152d07ee07e815501fa07ec135c73f1b9107ee07e81fb093a4d8c135869101fa07ec24e93630aa507ee6bd91bb0e7e40143ef872d026a07ec2d78f408fbf29ec2868a6c8e5b4a2c4b487190a1a144c4df898321de242c2f488231695127607e8127093a04d41c98c8d098a179c4c589c7141228dc54d8a6d15262b1452583bd065a1cb4417883f074e0ea4201830303091cb651b8a4b065a271c4c5894910fa208c402852f1c1a442c796861b0172090c3ba8111168d13165428a7d23ae29a452c8cc321dd127607e81270d22161c843942b04d7179c54291d7026327ac7a08a4681fb049c34887691c1e2df43bb8cbd0e621ccc2bf8575226a008c012866708b2452409887410e7e1cf46bd80fd0fbe1b14375875d0952033c262872d0bd629f45028a3314b23a54342920082631a445be87690eee32f489a80250cce116439885750afe383c093826b0cd208f413393570e161b143a18745026228cc2f58a34826335ec78e8131093a242c84644e98d8a1d42135c1270ed21a443bb8cbd0e6215d489a80252292008c334826726ae13a438586f11fb60bdc1354f1d94ce27e45098a4114ee2a14551876f009a31e43428f1d0921452689a86910ed232f40128733024e0d4c11b92b905ea1c2a7cbcf97148144d63488769197a2df4398857f0cce11fc89a80a105e135ee6bd93ef14d143fe5268a55192e2942797cdc1148133166af920f06d932765448a910d8e2a325d7c98914f1220683f852f0edf299c2188aa28eb328c43ac836c898b2a245358a07151a131452d40fd81fa0d7c00187558a0e1c2207ec35101fa06a43b0472d949a290c4ff8a51098b186421886850edd049e6f88459024e1da426241278d22049c1158653262a30cc012873109322c2c722913505e11316093822b1cea1b8c36286911fe60e4c1c38901241a1cb4867823d098a273407c8d4a898b483426280f90a81131698a84c50aa7282451b8881153513163aa81558e8e3722093c691024e008c2a987691e5e131460b8387179a37e48678baf08f6106423c82650b0e016c32793cb02aa248a262c1271be211ec0938df10832154c348864f219e08f4362876308b23cbc3b484c51eba0e4c662874721fe1d5664e8754a1ff154c0938df1219e1da4a188a368eab29043aa8a84993b4ea42d78c9d286e04c44854cc5998a29ec2f28a78898b154c3b48691024e3f54797858700462e24327892301e6433c133809d026613126bdd3ef1af53f562378df09e5f154c09386912632270422280830c9e260407c872d0c131514038835a8aa7049c3488cbd0e6237c423784790aa615d470e8e288aa71a4433481270d2232f43bb8df108de2f2c3988c250b0e17cc39984190ca6193c49181830dc61b141a7835304124c2c22c823d04ce0bec61685ff0c1206b40b085530e8e33145428a69137e260c4a08a0514b229e481e890b122217b443e878919ba3cba662c5eb146a29ac4f693ef1fa91d564fc8a770a1a3f522a9d0ff0aa61d54098882f093a357c6ba8827102233142a8810d077a27e2662c50d22c229da3aac973126226bc5188a3d13fa29044f18a2d0b6e0ef43a893f312220c6415782e48aa7154c5188a4113c628b49458755077a242c488887d10ce1e2465d8cc50aa1154e098890b093a357c41388110aa61d544fc50ffa7f62a122a9c10d0aa214343a78a76893b279452391bb1fa904c641188671abe279452391bb18f1049e3489315024e04c43bb87311be2154c2bc857f0939154e89a8c2d0aa512763489315026237c43988bcb024e161c24e8e2985e230b69ab8710898b0e4c9b181a3271d04c6348934f262a04c404e84c51c52) (ReplayFast.packedGroup 6 0x12cc24441318ac63722024c0c701fa049c3488f5d191a05fc61e8049026237241df932b0bca27b45628a48826304c43a18691018e32340bf8127187a03f47ae8049265615b426285ad15461dbc9c982c915590ac615883a6859327e40ec8a5514ce267c4ae89db0bd21bdc8108abf100e0b245fb853309f221fc4418af50f8a1e242fa826f05b2101425cc3bb27650b6618d82dd05b21912164cbcf13f2076452a899f12ba276c2c780cf01a6036c0b584b90a56220c3c4835b076a0b2225cc84b0e32144476682b3075e20c445585fd09f22b7c25c83b911a116b60938c8d02fe1a440638c3d02621d0c90f890b10fa03f47ae8049265615b42628b2113ca290c52681d91d26033c2d68cab9a161d4a590cc8d187a1a4409380fd018e3d740bf80490bd204c4995856d098a163c5db83bd12162414487887d166222ac7ac8ac512ce27c44f384310a5614cc38c8513075239941d34ac5824e32340bf8691018e2edc4888789187a03f47ae8f39009113165908a7682631a4409380fd018e3d74646817f187a012474e8c3d191a03f47018691024e031c7ae817f00920ce4098813526c646342f485e724de26fc4c190ef148e1314218890b120a0ef438c851310fa2cc41d483a70a66061c1818dca8263323407e8691024e031c7ae817f187a01242f380fd1eba05fc6468e030d22049c0638c3d0262012654d8a6d2542292c4858905077a21f44118b311956163c6988a7b274633040678ac526c607ec1ae92c906b60bcc8758bcd0b36258c01080489a6321f453689c7131615b439687150e320e9c18192f2995729b46e48a870ada143c3964c3d82fe32347ae80c701fa049c3a38dc90ada1d146558a9b187a29b2655ccc3077e1d3c48588b910fa17945358a5b15122a3474984310c32033c65586449987179464e4cad8e8a291261ec0fd024e2a4c0bf80c70e8e1d145438a970a1e34c4031872c977729544b2c7471521233e6b889569133098c334417f9eba323407e81272162158c0bf93711eba158c64680c701fa372470185e71e1e16c67a08747148d16b61da835a82ff4ff47ae856301fa05fc6e441fb946e27bc91c8a4a82ff3d748588691024e07ec4b2856312be05fc3348667187a11fc1ac809f06ba1d1c44c85370b3505fe01286670cd210642d68965256e14dc3a3817f0b3516b64b28563013a099c2d88537256d07ee7ae856312be1a440a5d37709e6404a063c1270d2216740098c17070e031c8588563029625940fd85ad0b620126334866704c6107402445f593f2284c54d8cad14cd16c690591cb177516b600980c70d22305c259c56301fa3722241cd6f13dd07ee0098387024e031c0a589650d22305c2b190b1025e4c9c1be826326c201220a5d3fd002504660fd8a7a818f004c1c38c8d0d2203f409380c7179a50143a38387182e120c0a5837d1776046413291e889070e1c1ae941112c50466a028747070e16741be8bbb04ca098c1fc859b02324ddc02440c78d2203f42ce8013070e3234a02874725922f34093859b0e8613cc063837d04c6246401193f5010248fa063c387024e1a4401b935d04c6071c7d6403792c6031c48c401381fa049c348801307222e14646803725e2158c241918b280a1d1c919858f0a921674964859b0e8612cc22089a10c321b1c4868911119e1e243608cc30562262c4e39279276d120e07e8013072232343488b85006e158c24194050e8e48cc19692f113b625744cf89f9153629dc2d685b10bd240dc11e8367104617d4609c743155917d641f8c990772478201bc0130722323407e8e030d22004c5c280370afa049c07e918b07223234a0287472466120c19685f50fbe1d0c22093d1134117d60098691170a00dc2be80fd0b5e25a2241c4a3148100de09380fd00260e446469371006e179c0fdca850b421d1c53c4037824e03f40098391191a4dc41c88c8d024e120c91285e714fa2a142d090e7260e29e2009c59d03f6304c09380131c5200dc7008d4b1ca603e46998f4d1d360efa01bc0fd1c1a37242ce81fb002638a470685f51eba0e4c34880fd024e150429e80cf087a111c3a193f50e8e00dc0b0859a806f00dc2f38ec795021b1c9fd45f58d22150429e85f501e235849a745f5824e1a440128c330bea14f2706c59d03f6004c34881271c193a6e3a3919c9c531a44093942b1c1b30946a58e5301e224dc6998c330beb23a4228808109ca0c8c386401381fa16740fd8c13024e158c70180130ac615f49b840138ac6196491885b30af2158c2f38a7d137e260c4a08a051e1e296434285f5002620fc4858cdd1eaa0c5c8db4013809a07643df882310c6051488584931cee3924082840d0025358620c86669827049c3488c8d210e1d8c2bc84a906a21d74001870909ca1512254c7630ec21bac48186e901f21514254802508a107ee2ce80fd024e1a4460981fb09124cac39f90870ec6501c2b68c2f1ac21d841da870909ee22bc2cf89ed140e296c64c8685200135866b08e28982703f40938a9314da28dc50489c712921a440fd84890a924cac39f90870e821cf44f78a870ada304c5258a970a1e168c2d38ac5009a1a1419686191b6e203c36583a500de21d489d4acb83f61224843856d024e1d0439f86912656152407e8acb141227bc5368a93150e304c562850f009a1a14396887f16ce)) (q (ReplayFast.packedGroup 6 0x239441288270db22ed440886510aa20824750930891d7007400f801b00960bc49348df1116609146799143125e23bc4758f0911db4dac38a8fd685e324bc477801b003a007c1228cf322860bc446a88eb1e124dd46bf88b291d7007c00e801b11d623b439f8d6e91d71aac122892f11de007c00e801b111a20e401d85e711d61da42ba873b07223ccc478c32527b90bc6122801f003a006c2be893722860bc43b488b18bce23aa178c2450afa230445986170036007400f82450afa24dc8a188c11166117c49788ef26da2ff47848f33048e468c8484245803a007c00d88f105e21a440a889c50a1e30ec45888b30c2e24bc47786ab1e120914476874111be228a122c50f0c2e10c400f801d0036223441c803b0b4a310c29592e90da221e443f887d06622c5c57a8bb51216424484f85ed08ba0912178c01d003e006c025894305e21da447585e51a16225a178c2f1178235747994bc19a62271400f801d003630ec45888f10862356c4598617125e23bc28783251ef22f042cf914316fa23aa6adc01d003e006c02589430cd934c600e801f0036012c4a18d0b8cda0542178c01f003a006c02582f1112e199c0a842f19a16007400f801b11e2143c61d88b11e121a14242892f05e223b43a088a31a623ccc07e8e0f215d34c649788ef065a007c00e801b187622c44788019076e23547718583118222ca178c01d003e006c478850f187622c4784868508621694295887f11062bd43bd82f11e6608541e68d5a85e321fc5b3801f003a006c61d88b11e121a1447884311c1e235473b84f705e130ee00e801f0036121449788ef009637c434e88b302a2271461d8f3321ee3c246d8930b11ca187c6988dcb1c1e23549b58b7d2285372e24281fa9b63007400f801b009637c40a889c50d3a113c27284ed0e1234c63b48d0b8bca23aa61dc01d003e006c0258df102a2271434e88f1067230ec2ce85a511da1d8c37187410ec2359c227864e9877007400f801b11e2012c6f88151138a143c49788ef11661a7461d88ed0dc634c4192900b1ef130ee00e801f003623c40258df102a22714287892f11de22cc34e83cd1876187c58588e504124c2c67884211fd930ee49788ef064a43825fac247064a04349b38bf5217d24be4ab894316563ccc00e801f0036012c4468045107200ec68588d5125e36c43b48c350aea00cc47187311e1219cc34e88b1042a372c3a08f9d1875372e4ab894307f20e026d8c8eb0036007400f892f19e6179c8a14cf38ac624da497cd0b11aa255c4a18b2b1e66007c00e801b11e224bc3b1876918764404475492f803a007c00d88f119e60e2c4ab894316563ccc68588d501ba24bc8a18db102a2355400e801f003623c44e2850f1e12255c4a18b2b1e66238c5c892690d3a4d926d8c01d003e006c6bfc04b12861a44336492f803a007c00d804b125e05446b7c5eb138930d62bf8c349a63187c39e88e49a170e34679c01f003a4c8266dc3251bad30d63548c34987b145c312884889130e4402440138026304c0a8874725b239fc0098c130e8e4b64244815098270efc54d40139826336c3488f5d187a004c2a04c2d8e8a2ab2609cc1315523c7c1ca8c2c98272a6c2f286f318262a4266dd1a715361d0c1df4cc78a8613ac6a54c3d953638042b18737185a30f41cb8c250a86049c2758d3308a130b63488391185a2fde5fb8c8d8aea380a61ec69100260e44616cb7d153630b43a383be985b29045158325285d2fde4608e010ed22a6a009ca1313f2033c4ed899f12ba0e5c00980fd153638040ec8d3314ce01340a387bf25ca17945dd4b518ace2d42590c5cd1afd2b1648180f905ad07ee96f81fb05e1243e090811d26ba011a468cc2d26ae4b0a429c0db0a59212e1da908a90630124063838715951aee2b1839302be03dc7ff41a3872633cc70d81c1034519268728dc28beb1c641a345b19f3216b604f81a58c16184c0d281e48aa70da4192832f06da090c8cf4437871636c2007c7a3170e143c845874f0a560b8c0c884db0f261df403787b110a6236c2d6800f01c20cf42a98ffd1091003e00780bd086d16b65c3850f0a56136c423843108461b542a980e1017a02ec42486bb2255154e5c3852b09b63ba4a00876c898b352c2a1844d0bb912ce2be815f21d23b547f284eb0bb910167df8fcc85b315d47ba41fb8a160204191417f8e9601241c88387018e12240bf81fb072617942f38d3314f216c44f542c980fa17720fdc04907220e1c3a5848902fe15e409386911a6650aa0bfc04907220e1c3a584890726031c07e812702fe1d1c0fd89491316271c5498a37141227bc52e8a870aa60134342890b12221e8c45c87f310461e248a68dc90bda2c3c2b181031d820db438b824319422afc8fd83d115bd07ee09380c700920e1c1c8874b091205fc3a3839301fa1d1466d874b0bca296c5038c9d03b201343a7890b1b921efc3248b0e82ff01241c883870e9612241c980c701fa049c0bf858f03f60b644878911059222ac3c489e5148626cc4bb893513fe07647aa8cdd0bfa0bfc27c884485b3031c0938743243d0b2648887a30f12179c6638f3913d63c3c76089e283f72a4c9508a4b13de242c78e882303f505fe02483870e960e4c06380fd02fe372416492a1149628dc3d18f348593336c2f28f41149105fe0248391070e) (ReplayFast.packedGroup 6 0xe1c6ae88310bc220c45ab8d1113c628dc2cf85269a233444792c5e514953446287919321ca0cb4879859f22b12d5e9718a8914b6281c4f68a4914d628d46888a8a824b1d8c39885870ad249bc39e87410e7e127c79281250e3246ac9728a89150e296c50389ed16ae29aa972c50f25ca29ba91dc51b0f2d049672792e524762a1c52d8a07143e27b40928b56a5cb286c5368a03148a27a45f7c91b17de075291dc5e5141229744f7801914413c9601982cb1c9e3c944f489ed13ea27bc458850f0c32167c7bc4f259e4a46ac457850f150e3adc52448af915e29b28d5ca1f0a1e286a792ce4f1e4a3742819c5e514413c9616588e51e4a186491d4f25900a200c41f881303aa4ca2472ca4b0feb179452445878b0e1cfc6bd87630e7a1d0424f87f500660b2c90090331e4a29a45238e9501ba0edc4724f259af617ac5468f25146940ce39f89eb1dcb17ac4f647f58b0e1cfc6bd926f0e7a1d0424f80290fea27844f489f113be279c09286190d0a3b92792caf31042212430c85eb15111fd624f874124de1cfc6bd858725861cf40148f2514be286452b86190fe93c9624f873f2306127c3a0926f0e7e35ec2c392c31e4a27ec93483b720653c962c3849f0e7a49bc01486190e821cfc6bd92c31e4a374c50d4f25893e1d04937873f1af6161c961873d0052186400c8f2523554b0e50b8a45256f29344ff80191485161e39f8d7b24de1d8c39885870e661cf43a0849f070e03f46ae8943232649cc93c8a47149a27fc5219375149d49e619692ef109220844ad527393ea1bcc4f9526f8ec61cc439f856d1fe23722921cedd0c32001c52847f58fea490a934c9ff064e27ea819c9df1406281481989fa819b0334013523f945a4f645224edd9dba288a092c327148a00644f24047824a011a8acd193101e1c6c5cb88290e5a17947e29159151548ee54b85e5151948be1c8835aa41729fc2f58a8aa3073e2c54448e38596205c471923ca2873314a12449f8d3a1d8c398914324161a7437186510ec61ccc14ac295093d450e905869d0dc61944176864f0ec615d48a18733052a08d438480252305482e371869d0ec61c2a900cd1d143d47a6184870a893f1c2c24f8650a3b326cc4bb808ea3af2934859875f877a1d7a6bcc69f1af1472e50786c71415468e2228654a33b00e44be9403069922c645889e8959f3eb45678b2a9937173c64d517f871e48ba8aec5e714393c962f58f2497a303cc5e8515995de281a5ccc025173145563528cbc893f127c8a4c2ed0645450e69886e30ec61a74398931922721c2c24f8322a1b71cf486d513581e644d289cc76712421c243b08507000544d61c2835a81db03b401346ef8dde3baa61ccc390e11026e24b809a9d1f388439983971d1e37e49b28479235144aea098358a22f1b646ff5113872a42c2882c53d1a82166a20dc145028e02e407243078e121c2c280841b060e1b0a87bc97d069200e41a6832b07963fa2877c1c1037e0e02459c09f116534762f58a1c9313262468e8a3488531dc42148adea1d719d440f50e5865a3f1c6af5093879a424a870c0f50356150285fc57d072603dc0ad50af917221f44028b15067e14c2843c6af172903be0778026a04f0c9466b4fefa10a40f2717c50f20fe14ac84e80db01a63fba4b0c74320921b0a310c6211c5d0bc62259116844308841788960a01711bc253c43d094d400623d85549fff020415d8ebb07653ff686891389fdb155c7f1c1bf0c193f6e328864f046611340414fcd81f217442a04f998d1e3a927c8c5e514d93d562f28a5c9c9f393c5494f33978625322c6c55d0aae11d42c64f1d905617ac4c485509e1f23d43d1874f1dfb441454246dd81021b7438684df1df9241e4838d5e9dfb1d1477e86c29e13169462e4efd937219a2771c0dd042a0c9466b8b8113293a6e2c18b248a9b285450b82cb0a9a200a732cabf0efe2b7c470901d0df538a691d8a4e9c1f291c1968a329c1b0e1470d4e018a7a15042238dcb81f2020a6d8c5731dfd047661785550aae0474090935d22b11536568854d1e5935fe5bb8f2c848b160402a82449adf120460d8d5b80464572698c6e30c29342e100826699e708f48674c3b81ee2f062bb8f6295671a9c9c249c58d021c7a4d6c03f008242fc4b94957842a173c7b1853d019e10847c849438e7a48da254c351095124de3798a3a925f011450a43ff86360ffa3b2c5690ec923ae19c83b7068a23ac921925e91df281c48d8a8891d74bb453748e597660d1a471c823100a185c9cb48d589da14f2459c0a107f522c621889e6915b0e1c1ad48a38d0631ca44bc5b7003f1b343a7401b803626b4459401d809a484a00dc01f0036007437988e52676450c2f58743112d2256194832b0eea1be45a3488d8b3213443a74839912a13743c985bb05c2424a178c2e7054900d65f580dd006909162848efc80971a543354045864e444a01dc03b008a450a01dc03b11c6007400f801b0096255c2b6855a808b007400f801b0096011401d88e3186a22c201dc01f003a006c12282f124d223ac46a803b04a222b201dc24511d623542be801b003a007c679914300960bc49348df11166117c34e892f11de091c01d8aff2122228c465882919523ccc559844d262d00ee123867f08be007c00e801b111a20e401d87150e2e188c30f862106ce))) (q (q (ReplayFast.packedGroup 6 0x291463e861721c90dae3a081b70e7e04943548691093e0dac538941b24150dae16583f9036e042c09286a90d5619cc30b836b14ae280c4f4925f18fa1d721b5c3f902160494355836b13fa24bc516436b824a1a44354849f28360fe430b82cb02161aac1b58a01140a3fd44ef436b824a1a44354849f28360fe430b82cb0216091c3bc8a5913ce04347e3836a8ef304943548691093e506c1fc861705961de44f08d2514391de609283f90c2e0b2c0858673042a1de402289e48ef3091c3aec04d160d0fe60db81250d521a44355849f1446282c52f8a9d14de28e44f8941b17ea29f21bfceaf13bd05360a6837e836f049435481b70d221cf494041b78e7e1d8c0db877907f21d7466f880f106729e43edc5e7150d1d7639f8741024a1a4454586ab140e10c4290810b0d52127c3b189ed16ae0e1c5f888e300ea4c7c2b48209076a2a1c59c918719310fe629081b70ef210c43a0810b024a1a443558673093e1d8c41988eb0fb60e1c5f8807523fa15a4104891904022cac7d6812b07f21cf48c98c031906190c3ae859f117a453c4f78a09074a13dc73b47db906606dc3bc87410672042c09286910d5619cc24f876325fe250c39e87db13e6277c46f89e48fb710c44ab8a0d149e2a9419690e510923de43ed82431042169c2d187a5021227224abc9571252269c4ff8a0f065a43949748803162209242d385a3116a1b2c8cf8b1492af10c465291c491d720cc0db8779024a1a4424f88e325fe049435587410d22042c4a1873d24e649e44ff8a4f1fae291a471c5210216049434886ab0ce6127c1c380750e7a464c60183e3196a431c5674833836e1cfc3b18cdf1b92203e3b187c98b062ff23bcc7410216049434886ab093e1f243b1849f0e7e2a243bc91828f932a745268a3925620cb4410873d184d1de62a48bf10bca307a0dbc5210216049435486910d56127c3b181b70f923acc4078a2313e21d04961832722b21de2407c763036e1f24759810b024a1a44355880f144a283400c89f2901f049408586ab0ec606dc3e48eb30862185c40789fb13be0374297887910061d04934480f82161d8c0db87c91d66344400c80450e8227923e4c1b702161cfc09286ab093e1d8c3e48a89140e287c00c89ed1bd237223e4c741024a1a4408586ab093e114a3bcc32711d506de085873f024a1a443558673093e2e040db874108a717ac5f441b7893e049433986ab0d221cfc5c0810b0ec606dc4a88a25153a264c51d8a0d064a10c43a082150bda179422988e3247a0edc4178813251e0ea4568861b02ce1de20dbc49f024a19cc35586910e7e2e0490e81250d22042c355849f086206dc4fe8a150e82011422941b78c2e049408586ab036e27ec12390e525e506de09286ab0c2e10c4348810b0d5219cc24f832512ae24a44d3871b101e20a4419874106ce114c1db81b70e7a1f2422e84b70f9d2e065448a07146a2a2c50f8957864a091c9b3410b8e7e049435486910d5619cc24f87630e32042c6bd8957235a48ec98b8b812676143c51a824726c2337c8d59367a4de0d9a9b0d33b0a1e2e0409286a90e7e042c34886ab093e1d8c3a08b5697030494348873f02164c5c6bd8763170246ac5f885690e7a22bc287934f8de62a325c0c73f02161d8c6bd8eb310360494354923b093e46b435589570e321c54339821526762c545c08cd6a677049439f810b0d22436c98bca8b0a1e29c291dca5b0a1e295a8d6ca890a1e29ba4abca070a1e280a40dc9e90a1e27b2085d1ad0216158c3b1849f024a1aac34886a91bd62fc428cd0630aaa35bc7bb80a109e2020437491e482171d8c8d6873f0216145e2938bf082171d8c8d68deb0e821c5439f81250d521a443558673093e255c2ba810b128229f453c89bf130629645028a7f148e27ac50e8a7b009a085448d81d91032206c57a8bb517c2190c7b58dbf028e10bc120831901b248ea085c5150a2e14645448a5b140e251450f89ed138629245458a87123601340ec881910362ed45f0810a92af1d8c8d68deb0e821c6438a873f024a1aa434886ab0ce6127c98b85150a2e14645448a5b140e251450f89ed13862a2c10a804d12ae38d454387bd0fe20764085c1451ed6042c4ec53178e321c5453e8a59140a29fc52389eb143a255c10a891b14f638d440c81d90f7a2bd445b8cef0c8546b639f81250d521aac02d86910ce6127c98b857d26524c2414985151512296c5038a1f146a2a2c2a591aca65315f4092849f0ec61cd45878555029215042a185d71eed4c5e3b181250d521a4424f86ab0e7e4c1c984941b0e7a158c39a855508b212a491b931715164c862f28a94a62f4c5c94044a9824a1aa424f85cf09520b5a98bc7190e2a391c57792589c8f209446390911c8e3af2984ca7f0e7a4902983c7190e2a145452d8a0713da28d46928a8aa43b1bcc39e8a9e8ef315248858c75278e15a439a8779072e1ee490e52f38e82285a972c741059549be41288c7176a20845f28617048e424410a8f6b090e2ce28acc81325fe200a688c1250d221cf48f94be994fa291c50e8a05008a29fa472ca5f1432290c500804514c1161e5378a45140629c40228a1a824b1cfc3b18731024a158c293c5751b9104963b187310e661d0439f81250b060e4c5f4800b11c904963b187310e661cf43a0873f093e49bc2c38569024a) (ReplayFast.packedGroup 6 0xac45a34fc7a71203aa7d0c04702db05b40664f798aee150477c80ea84fb3a0c13e4f4d8e964a9a24fc0db093d3cfe29093ec97b70c945ed4ad9805a2b62565c68524dd20c62448aca8b5b00942d641818b9e355a078c4891061009e078802682e705cc013416d82da009a0bbc177004d04a6094802681cf039c01340eb81d6009a074c0e9004d05f60be8026816f02dc013402380460602010c021030104b6010812c825f00840974f1194262cd45334f0d93d227b484589f89d8f072c3064eb58a1e168c21687869d5f03d42e8844b0a8d3a46067907e9d1f17ac5424e7f953607644fc4e478456081a720ca7714d629144f4911514d938ae2f5895a9c0f45f45384dc18b5e315a0bac175004d365e7f980ed06b5361612f8dac9ab72f646374d258a1a4032688c43f26f133f62b3912e99c71c543a785230c7d18163418e2a852723ec47988c715a243d484881110e2e3f7c6ca8b46826703dc1c9805b02be04cc3028293089a3f7497a835c8c0b181466f4133a17e0e4c2be8cfb037e4dcc76a8132994b03dc8ea4c278b661d3a60fc3250c2e19e47204c05848e19e47b54bf58ea6242c48888b90f1226f4201840103ae3c3242dc85b19512fa6192821512d12e065c78e68960f0c9410a8803268d2bae19282151d692b3e3458dd9163e49743458e910afa2f2c7478e070cd11a5e2c286970e751aee1e6832519f918161c985711fca1aec3028cfa934330141a2496998de0f346cb4957989a336c2ce8f10928f11ec6fc49438cd20ddc89f493b84123e82497c0f71e4124662bc8b7e91d715d4474c6ab1645238e35581790ef201148d386f312a2273c4c988e3152a15d416c8769019e00cc39d8a3b0722336c8f948e382f2466c02291a70d8e1bcc35587790bce29fc2b1854d0e6e47cc1c58ac914761e8c06547df8ac64cdc831854d8ac62072250c459223d05e624486990cd205e43bc823d04ba15d42b1825b008a158c2ba8e0303d615d42b180451952208441187a3079a1d444c686c72319096e50e85e7144107ae9188a3682f31de478f838b1cfe1a64889854d04b61f7c00d8ba90cd2199c11e8257051e11bc013817903d616fc88241eb808a004c0f584970e1a1b143a388e30942423491248e3921624444118789228507ae01381790a8626048c081eb0e8e0fd40e447df88e619ac14884af89fe12ba2a6c7790fbe096c2a647df9cfe444c07d454d8ef21a6478f838b008a39fc88987df002619a4333828f0a9a027c23f91a91ab5153600d84f308f235b43a386c511d20b2c8f885430b3a033c14f9427120a3b742a68a1c8fbf0b6496a85bf1e363d342cd477982a21de41ca894702a21a6412d8bcd0fbd096e12d90368fbf054434c87790e8e23ac00d891909120114617866909e6238c11e87de92330e542c18f1e91d71de45b881510ef2203c34c8747008a122404f86690cce08f423f841d11c61f7e0b0859b0b3a0b2c90a918d0c32380c4d08d8512164a2c3ef882319524572471d3b7231a179c7638e02901f15c4838477982a2203c6ef874702a21de44078699008a238c18a8b7d25b2268448887892032486a471c05911c61d1c3bc8151101e4ff434c8045054a08245be92d926d22682471c74702a21de440793fd05961a64022823d16fa4b644d0890b1222208c3c483672849203e3bc81510d321d1c02288e3179a0b2c407893d137625fc53b8a6913d2246450d480f901e285c4f08edd143a45ec50a480f8596203c475893d137625fc53489e912334f7451848eb8596246406e88eb1b82509a48cc967134624944fa89e713e227ac6378dd70c321b1c218850d26a523ae1e680dd189234a4a13881715023c0452348e3808a1de40a8874711c623962bf8b24901f203c4fc48e3a5ba4b644d0890b242a186436388e312d2239453d91011439239628688050bce49f2471c9e913ca27bc4f089eb064e338a407d39314aa401454292ef14811de624481508ec70e2c78f4355834e0bcc1aa83e684db0c44136475d864a3a322d6c6a522e1161e6238519a10a313228bcc4d01ba4212278ca45256e2792229c9f914ee114c533449f9db6169c57587bc88a728ac509801915450dae24084f10b5906de06792ca824b095c5a9410b8d221da42b480fd072e1cea022c36b036e1cfc3b1804502162fc42b18569115d042e3a0876306d6011475981b70216049435486910d56127c2c385630a3101163a0873f008a29241fcc5eb148d01160db81250d22011486d8a70808b042c39f81250d221aac24f83f908a62a245038a8b008a287a229c49f024a1aac348810b08a60fe63b1836b0e7e145a1b5c10b024a1aa4355805b0d22127c1b583f90e821d7414988e507f20494355849f0d52016c1b5875d05261a4439f8673261217ac5c044a98bd6281a1fcc3f9036e04943488a7109521d76994836a89530494348873f24150dae39f81250d221d74905875d024a1a443b1836b036e29c439f8a8b0ac61cd425493208ebb1cf449d81250e7a1aa493f8741024a1a4424f873d02161cfc355875d0ef2091c8c99273101e117c8728a46901f464c84888c31192309c4088c791c1d1de650385eb14091d760928691093e1d8c1b583f90e7a464c3a0873f0d56158c39a8555095211647238f3f24b2091c6af87f487f31d040db810b024a1aac24f8a6f1462)) (q (ReplayFast.packedGroup 6 0x37ac0af87691e4143fe99a8a22a1b727d436389f089ff0cb430240998d2613fc384402392162f643918a8f0bca2a62010c02303860082011c0990386008a863d0cf243d40462af847d0aa93fae27584509f3b23fc3c490c711e93dc621886810e2a2dbc62a8215042e083c72c878d0f26137426b8533092a03740274ecf8e3e2b9c6424ab78ad62ada65dc325209924ee1e6908a8d7718d480844f1997614ac7748fea83d303742c340b583d202d449a89b312ee011452a84f10d76049c5a68a171ee22794767924f0eba27fa35dc04514aa02d435d817f142d1aee05a893b13ca3b3c52684f1008a29540f486bb13fe3c7e1ca8f1e9d9f13c405a86911a7e28b249dc4f1016a2c947b844f189e216144f2857f1ee113c627885830ae248a2278c04514aa3b3c52281e9016a279402c8f9d01fa15a450b8a4723763164441877b21b613c412f9093127648fa86dc0b51f3a03f450b81e913ca3b3c5228569148e316443e890b11061dec0228a5504be424c3ab820926b53e764f28f719496011452a8ecf148a07a405a817f2556285a767c0451ee227947678a1703d2295412f8f9d14964f7c85cc9110f1232627cecc8b01693dc605a8f71071a42c27b8c0b5222627fc7678a17145a07a449a89b312ee01143ae8a549d9f02d4022817f14a9351e1c380488943071c09741e9816a128452281e9191715d459247c1884201342a0860b019e13dc3e0814283d3128452280b5018e07a46a385631915351e0f48a2d008a29542508a45016a031c50b859d126a26cc4bb8541019e336a645ca47145a285c0228a55126a26cc4bb857d11e227920f4ca4b008a29542d08a49016a031c2508a450b3a07a47708ece83d3128452280b50d22292c0228a55018e285c2ce8bcd13fe07a42a2853d019e15f42bc89e51486076445b87bf107e455a0f4c0b50d221284522859d018e292c0228a550b4229245e6874307d21084645866904c6351c222857d0a723dc40ba81ad03d203327b8c445089a3d2434889231202020c1768d6d1be1351e05a84a1148a1a442ce8a4b008a29547a480c7179a19a41318a43142e27fc12f85410e6e033c1c689e503b23be445b80ef0f7a24045f6940c9917294452a825f149a490c87f91f50d8e4cb2447c2010469128629084a10be6011491944a1816a292c07e84a08ecb041c06985db8a5e176c0a144a1816a1a4450b8a4b016a24d44d989770942291c2b48765200229542ab93550206223c516935f18dd223e05a87f5825204ac9ae44a19646160c3fa918713ca285c02c8521126a26cc4bb8d4718de285c05a8817094224ec84947f591ca02d2250ca1710fa205c5df90930842082432991f4816b128405a8151227e2922250c88f016a05445248a450942011434e8a550b4a1fd4525876916fa239c3bb8a4713ca285c8148c58911f223c52587f5816a05443fa488f911e160c5a684a0911f12844478bf98ad22d32447ca2d13ca290c05a8a45149e0544524850f0942291c907845f11da15444ff888f262a20a485c8a16816b128405a8b9d8aea2d3634e8b22816b322c25080b50d3a2fe460b40b594962e740228a55142e128434e8f9d13fe02d45218a4b191624d44d989770e6e0e344f2804d03b2179c5238b0f020605143df8c6e816b322c7ce84a1016a15e45a6844b0d46015c25887011801322e2508a4f1916112c9858f7099173e744ff8a2d21b6285c8a187691496293c1238a4302662794912804d03b22c3c0818c8b06d9450e250869d149e3e744ff8a2d1c8a2d345238a43026623b44f250db808a29545278f9d13fe28b41238a2d126a26cc4bb885a9f3b3e7486d8a4728322dac52a50db9f3a436c1c88a17072a28b44f28935136625dc02288f114a9436e25086a521b62d848a18a46a1b735f42504f9d894210dc5fcc57514962e762b1922489433e7451684a1148e011452a8b9d126a26cc4bb91ad149615d43b48bf90d562dc439d89e5072223c450b4bf9a35a292c4ff90db149e293433c8b9d1f3a28b42508a47008a295430b8a4308be42444618be50bd6292496a84210e862fe452850dba35a292c3b48b9d0942291c2f590daa35b12849124f9d8942291c5ce8f9d0aea4baa7cec4a1148e2e747ce91438ed24baa677ccef06993e760228a55149a24d44d9897717e237ac0198731142e47d44f286730d523e7452144a1808a29545ce8a4d126a26cc4bb856325f629242508f250ed243c45f88deb0066290c9718a1723ea3e744f244a1949a011452a8b9d149e2dac4ff867909412dae2b19337103a1aac5be8b6a894328b45ce8a4f149a091c8a184a117fd450e4658829182b30541b64b9d949e05445248a4d148a24d44d98977008a29542d291430e9e427c17e86d115be17b45ce5187808a29528bec57d0e6d45ee2be8c08a2e3083c8428fae972f22f45cb8cc0a15b4164856515985fe1e7a8a1ca450b4a143c485887d0a5610c4521913f8bca292c87883f8960b1a044e28b05133944be2dc910581b63142649c72311ea1e8c2db8c931a4943d684f889723c1436e6d08a48a18f42a4803d01d200d003e5c3800f20fd42fe19580d70691421638a8719109d40de3f6824ea01b3b44320863f041e10a27e3c0f512a6193c22684451f8e020a7fac6511fb608cc07c85410bb243f43a44fdf8ac24252158c32d0eea) (ReplayFast.packedGroup 6 0x46ec9128cc28a2f1d2c173937d0a2e1f944c69225280a1d2c173937d131a450c3488bcb21fe07147979233118126362be88c08fcb1d2c173937d0fca46ec3a582e726fa071419c85e5193a05e41cb8de68a2f1d2c173937d131a02d464580fd22861d1c87f8c9d0b4a2adc28b90da956f1d2c1738e9b26f926363a582e726fa26348dd8ab71d36436a55bc74b05ce4df407e90ff0786322c8a18691038a3cbc4958b7d230d26363a582e726fa490c3f2c17f21fd0b9e17387c7a0961c8a206c31b080d0b9e3fa82e7010a021c8f842e78e460b9c47f878920d10b9e3fa82e718562b7c43984fd0fa61e4c44e87c70e96071479791bb0e4623d447d88f311fe211c5b38ad10f121034046808b1b2a1bdc18282ff0e320cb4198832f153e0db420084070eda05a4081874d03b604ec08691870be22d442cc913f081e1a0424a440d8e960714797872311fe1e244798ad111f62d9c17391bb0cb230ac3fa91f10bde06d40dd904d230e101c1b68331065e1034563913e881b01043c98adf0fca1db4439824f09fa1a1c13a8493081a1252173c98d0be60b9a4c6c74b0d2f179495342e78e9607147978665065a46ec32c872311ea23cc3d18ad11b2a0b9a261c50f08622b32173c7f50bd247c402e8f5b09860b9a332ca5109871b1c52642e7932e30fa0e2c1c5230e1d2c17387f5127e472c261937d0d0e33248ea88fb11fe17cc5da87890bde199487f8697010e0c5c203904b19ba0c1437b828712aa013457146978bde1a1c3fa869723e20f4448f47f58da21b3454f4697999217bc47e8be111ea1e8c8ea874b09ba1a5c64e91f1213e063c0c9914323ee22dc86d4665999217bc332469789ba16ac8f8466591ea1e8c62684dd17b21d2c825898d0dee47c2261c93f239607148c386c51a8e1a4487f83cd098602d400583270ed2322c3859143062a143480c9123107e085440286b5153d130e0e291870e961d1c2f58c9c83bb1da48ea41c5838a130c23e845905ce1d2c0ee894b00360e0417d81030fea048c33986910d2a436c9be91cb009a33245f188fb11fa2d9c5f08493028a135c90c818b23e10776095874b0cca3b846a381dd21b643fc8dd83cd2486326405a8747107a32743d188888ccb130c23d81c502560e0412e91cb1ae602dc173874b0cca1d1c0bb8c9d019a179406791d7237519963a5937d038a04ac1c0825d23960b9c66481af0d2d0716261847d05ce1d2c80b801b07e6071434886950cca4df48e58de119920c5c47a88ff0f461e249c690c6838b130c3a5847d202e006c0e283f3025611ec17384850cd2097413191cb016e033406791d7237607ec55b876aa3af04ac2ab81af0a920d8c3a585f3207e07742af90db26fa450c3918be311ea045c5c387b720fe227c2f8501785f609941f886691bc31d2c34a8de10d224df26f0d1cb05ce332447a88ff20961e8c3c490c70e9a13749a191f0956f351c05a924321fd130e2ae8ab523960b9c3a58de123762c9c9be8cc911fa2f8447d8bb511ea1e8c65c8ab721b61a1c0268103025604a40a286711e8608f400d828708ee405c1fe91430986422c64e4de18e96475c6f0937ca3af475c55ac6951569475e17391cb199223f45f0855d0206048c71e90da9f1f04ac2ae42e7a27e26c489f869305ce36e6237866685cf44fc1738db88d2f23d43d1921f09ba1d3447f87892096100418b91f085cf44fc93c921b230e1d2c49f91cb0d261b1493f92310a121a5c9be92ab070a43fc7c78d73070202dc132801b0e1a0c5419182e705de475c95bc1770765475e1e691d70d8e39ac52851d7879a2a7c4c7894d139629348eb86cd18de0c9c80c8817224620f46c88c3d1df53e3e3a5869726fa1604284893f0d261b147c783f3256d3e3e7c7801aa56f43fc1e691cb03c218342ce829f123e24143418b31153e293435c922ca5571d2c918869726fa16042849279127e472c34986c506f60df413189a50e1a07841f983150c1a05642ce80e923ae097c341891e8d2f1da41c68696a4ff44fc90d918724fe4752918d21b24614a9e3a38c9ca4ff142449f805721b6116490d91870e961a4c36292ab26fa1c3418a872311fe1e2493f91430ae617ac2038c9d039616fc306527f8e4623fc3c4850d208a101c20081370e9a314293cd21b230e1d2c49f86931b721164239846f24fe015c93c937d1a8e43fc95392ab8afe14243b48c8b1fa62e7c30552a7a30e1d2c8dd9243016a1d1c2f18c9ca4f3040c822927923a949fe08f935d023549e628486930e96143428a9143193a15cc2df860d037e4d748c08f74a4371a4c23a8cb7243611d42ae5273a4f21b1c4cb89d324e62a9293cc98f13962a74939c6f90f5149be9c393aaa4d32a743638aa4a48746d43a583a10d5649a48c39243193a48fc3bc52698be64752921c6ab07424cdc86d89d5228648fe2b1873707162daa91dc87d100a0cbc71752338e964d0462e80dd26fa48cc86d400f8b4a003a919c5830ae248c68dd85e7230d48960a880f10e8e1de490ec00b0169486e61281288feb11ec23e87f4a41f0cbc9ff51fd871247f2487c47b08fa243a8fec123177946ee8dd8a92a3e3478454f86d3267d478636786c7267947562a485e7231a46ee3638a96a35b1b1c36989d3200e2a928c3ca810d8e29f28a1ca730d8e29ba89fca630d8e297a790c0f70afa)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x205c2d8ccef0c8916168588a3b156219e44fe45199b0204d41ca839313fa43144b841dd838a28e409a80a5145e07741ca839313fa25c434290c483bb071451e90b1126d07162be838d21621cdc6c086ab00b63c848f980a5233615f41c687370ce6431492d40a58e96029489f842726fa077486d85190e96109c9be81c503ba436c8cd86c713a6265c052913f1856161487f8be91562472a2c2c74b084e4df40ee90db014a4c0489f45198b0a1aa469f8f2e83bb029489f874b084e4df43548519228615e42d887692376179464e87c70e96109c9be8519228616c43b491bb03ba179464e8f2f0e8e02d4196942d1e711f1e88e901683bb1d2c213937d0a32450c2d881dd230d16c63a5842726fa029489f857917bd1466052913f0e96109c9be86a90d8a14643b492f88a331d2c213937d038a14840a88b9319390a7635485090afe1c4c39d829d0b61129e1c7892e884f1c740e2874b0e4623d447d87a3118e109c3398097193a17b484b88c0884f029489f85192376142439188ff0f1223ec46388f5038a1b1425391090f8e23040da8427080d146628b87230df223d43d187f50bd242248f844a784de145c39186f911fe1e2461587f524a2412c8348adf23e22024206c1b508190dae1e885b5123d0b9e23684a6814b1d2c1738485038a02949be926f0a2e464c615871f11ea23ec47f8bd9170e231c3c48de50a3202140da8c6f233643fc2f685e9193a46ec1b590db23ee450c20184310ccb1d34295436b838a466c36985170de6412c1b545198a2e1d2c052937d0df212140e2926f232623ec4638de511ea1e8c28c85490fea47c402e83d10ea616ac2da87a888af0c1433142e7838a464c28b874b014a4df4242926f0a321c7c47d88c71bca23d43d18c2b0fea115c37c82e70ea60b8c1e891f1010a1bcc1b591b721b640fc8dd42e78e9602949be8485038a49bc28c82e70e3e23d43d1874d0cca17cc4c685b526621b1c369856506d6436a332c74b014a4df428b8485038a49bc8c985190e3e23ec46385910e9a1be46f288ff0f12152479193430f51146624281c50e9602949be926f0a2e464c61591870e3e23d447d87a316ce231c64a8de5233617bc369900707a23e743a944578e9602949be8485038a49bc797872511fe1e244798ad10e32145c3fa86f3209a36548259069267d0b9e173874d0a92115c332874b014a4df424281c524de1c8447f87891e46464c28b88fb118e379447a87a318562e0c631934324e5115e3a582e70b224a9a173c74b05ce115c7974487870a3f7222bc485038a1d2c052937d24de247c28b82e307a238e486d86f306d7145c24281c50e9602949be926f23261c9c47d88c71bca23fc3c488fd17c223d461587f513a62a7c56f90070df220240e692af080d0b9e38c8485038a1d2c052937d24de145c8c98c2b0e4a23d447d88f3123e231c56883d11bca1bcc82691ad153d0296242874b15c6461c4228c9d06d63cbc052845721fe0f3419282e70a1e450c2b18519090d0b9e3a58f2f21fe0c941e690db038a464c17388052286242c28c8c4c88af1d2c4228c9d15c6461c889881d08ad121e3a58f2f1e961d4a22bc48515c6461c3a58845193a0dac05284570a32436c24383d10d6f074c6554519838a16742d08d4b1ca646ec86e8cf8890f1d2c28b8845193a1fd42438a9f0da61be42f6933e890f071490344578e96211464e91430b4a145c1b58f2f1856143c05290db0fea472c026849f08ae272c0e29193131e2a7c367923b11261bd435b91f10372166222bc6c70da610c4974899713a61e4c295832f066221fc3b68b6715b902963a58845193a2b8c8c38571014a43fc6cc8bfc814b145c0e2919b0cee2b8c8c385710e960dac797919308ae1084218863d228602943ef85431032472c0678bb51632121c6024457879a145c0e2919b0cee2b8c8c3874b06d63cbc8c9928f042a4cdc8e5436b95c6461c8ea8e3923aa2b8c8c384850a32071466191bb0ed2475c1b58456a3af141c275860a86d7447c20c836a99871d2c4228cc2a3ab1d2c4228c9d15c6461c889c5691725146657191871c72444c87f874b108a3274571918721b6418c8a180dd0b4a1462889c74b108a32745f88d998ed22e4e2f291ba908b2b8c8c381c50d8a05442b18d99237621143ef85432396033c5c98e3921b6076402681470f7e20fc79c8de0a18f158c1c6838720c52e4e0e2815115c6461c4228e5321fa0b3c3628d992376145c61587f517261bcc485899713a6495a422c6c515c6461c0e281511b3246ec28b8c2b0fea431c5c986f3107e265c4e986f920d22112863c1c502a2158c36280951b32302c80bcc171c87002c6f0c747016936665be8bb3812a4b525c9c1c502a22b8c8c3848501f61d2c79788c51046145c5719187038a05442b191932396091c5c9909081f7153499b80fa95c71d2c2f58c9d038a054436285e72376077496a8575012a1cc2566c76900652ade3b48de8931b07148cd48c1838a464c28b8de518561fd48f891ad0dea2a7a3f2c5091c851a5e2d58d988a2f071493442e7864a2ecc9a241c58e960b9c9be85170ed246ec661874b05ce4df434887e50a2e1da48dd81c50d2e179c8c385630e6e05e40bf83968d2f1d2c173937d0fca145c3b491bb0d22444c8be839300161a5c05a47e58e960b9c9be85170ed2) (ReplayFast.packedGroup 6 0x1b743158bed064e0ce41d088ef15f248f236ec3a10d561b74a0a8dc88dbb1aac91f44df8e960e8434886690cce1b0c3a1841d12c213cc04086dd09be0c2438483230ed224fc147940516d6257c23f478197da1e8c1e183270a4240ac624908b0e862fb43d183c30e9623bc5438b711e1916ee3d18c4d105a470c0c48ac909ba1b141938e6103fa2fb43a58b4116361e6c10488d90daa1acc0528e750b7614840a886f31c0d16ee3d18ac9064e20b47308c4d09ba07f48e1818917da2d043cd88d90daa2c6c91686bd0fc607c410d826f00de226c3d18c4d105a470c0c48ac909ba0c9c00388490be616542dd41fd83fa26ec3c089d717da1e8c1e18327189a16746c48d4b137e179c2f589c705b2270a3c0cbed07860c9c6c4878095f3185c3ffc59510911e061e187a30ffe270c5af89c717da018402e808700be02143c0933d03fa26ec1938b1b15f2212428a89bf21323f8257cc63311211ffe3c087a311221d0c213478197da1e8c3c089c311221b1458d820926211e063d188910d8a1e042ce85a1138e07f44dd8d1f136e029c043808500c2017402f8bed07860c9c58d834715f208240678421089a11143288e751fc2485c33989c9137e269c390845f11f62d9c69f41fd8f4607f462641f58c6607d20fec7a30b4a2244043808500ba20b45f683c3064e0d1c91691c301ae14940b588490f9a1ffc0fe4d3f8d0e1242208c4111d5534be2d5891e82f31d0c0bc446584620ed48f3410785be467c3c980a310aa041c232904492a71d846b480f912a5345630e8cef8666200a207c77d0f2e1f343ba840f1d8906360c68191028d330e17981a7010531163688c452469140e54685a514e511262818449096123364668a68972b1a8c5ca416d9b5e05b264ac69d12463f6a643c24319030c8c0408960986b08a40414c2b9c3e19a2602c0f70bb12f9e6a5814982922c3a5efc0b507862d925c9c0f102a12e0e3a280b496ff34240938396967b141c59e4b518cfe2f9c59c4b3d8b9a182a58cc57f16992b8e2bc9164939f0e348be49cd8f46422a4c6c13722ad25c60e69156925f2f945c38c870c85079e2be81e701d6055a0afc3930afa057c497494f9326273c4a88be9147516b62b18569188e0544063856d1c86311c0a8859d0d321d0c0bc85ad185e38743a18179197e1a64617801b219e30944e687050516166c38686e527e924de2158642922f03b406642bf8142094c15f46fd8bda1e7a2ecc35d0466253c1ad44b5967a11d41ba866a8487415468a870c8217388432982011a55025649383e3124e08cc1af8927046617644a9853b0ca900164fd809514520014512867d142a278439088f315a2091c08590811439042e51488fb118e23cc568810b020619f412383670e2e3064331410b848e0db2002c0951452278450a89fb135624b44b7810b0dfa245c515872311ea23fc5c387a3108e1e242f58a1d22162e0c2f285ed20963374510800502060da41b687190662090c3cc8abf0f9a2b7c3b881690b5212d42cc4005935624b44b78b51143216140028a1a922f1bf40858095145227ec50a89171446442c32c89ab125a25bc2f68937060a2d1c61f851b25ca181249bcd5f25e5245e8678741047a1f0e6af8a168dfb02545ae8a288217025451489fb143e042c5ae8a1513c2043451489ab125a25bc579910b06da1c64198823d060a1c8c479882b0bde154455f84590ee219ac7d1939b1431042e04a8a1f13c21d0c50e8a290cb227ec4d5892d12de289c37b8ed714320134343872711f623f447f8bb516ce2f843c4914d243240843bf87a910ba07647248147080613e46974095812a1bf450e87c3143e042c72147c3812a1bf450e810b20651bf64f086fd1436179c6458a208dfb2854086850d0bd6287c3a380b51e5a209c40890b50aa102561cb809502a2287c3e18937143236cc50e89170df924de3e18a2513c227ec50a88ed143a24dc5fc8a20926f02540a88e548f8702540a88a1f13f62854512839713c21f0c50c88ed143a24dc2b49032926f054439a87691ba11f0e1cb87c3143a23062b68b7e8f8728944fd8a230cf24b1c04a81512356287c50a824700ae278408687c308b230d437ec5e3144102561cb8919142a27ec1cb8a2513c228644768a1d0ac6418c39b87350dfa1da404a8dd08443095c1104845a16e02441f54819864a3d2c56447f591da27d2309c613037e155a3efd2d309011f1e8d4865284c319a43e380a104c2404c6fc84191c411f1e70486688b0b1694717451988621b1c8bc8b8f1339116e4f680dd14d504c651e81c50262116c1cb817f126d122e5f287a30c7e1d3c210942088b704c40e289e3014a1aac1c88a1508b6505451b445b879a42e45644131826248da0eec7690aea1cea098c0a51472077422d8c8b1eba05e4098445b93fa431491b8049142907760ee867308b615e439b445b83ba19cc51c8a2f0cee320439b87690ac607aa0eeca39038a278c05281dd0722285428c8a2f0cee28ec6458179146e28d40ec85a11b0e116c485848b0f7e05140818b0f03d514660e28a3903ba0e4450a80a50a32355451985eb03d636844c44519814a0e4450a8ac912221e241e689e30ed2326451b41dd872e27f433c817f1475071605281350afa071451c8a3d0c32077428c8585072a0e4c4fe8971079a2b2410a890b1172)) (q (ReplayFast.packedGroup 6 0x17c02e80611392029c05480ad08be123c43487c5028d26be00a89b2935700542f589be9347210c59189d6915300544df884313ae21044d188a902a217ac4e148a99086275c05589a705030e548bd40159086275c68080ab134e210c4eb8015072226ac1c589af064a0e544d183cd050220fc41e88170f460d1c62480cf13764a446a540159086275c05589a7002a229e3558b60802b00544e388411086275c05589a7137605444e1859f1eb222a4453804510fa1e8c4ed907f2116313406783b5245e26aa00ac01510861da44eb40159086275c042808700be017403088410156269c39c8d7d174a26dc99e89bb02a2270c4e589c70ad200524e5c431010a021c02f805d00c221044e48677015602b42cf8ddd15e1210605589a71086275c4208489135526ce5a089be9083272c4df884113b6210c4eb80a922ae20f426f89b30bd630724e5c84313ae02ac4d389cb138e15a43b189af0d322e144d5884113b602a42ab810317b5272e42089db0156269c42189d70d3202a44e58763170a26bc4d5832505020f3441f8cab102e16742d7889b1375272e4ed884313ae15c42b189a3137603c488089aa9083210c42048a38ac243ea444c0950a8a1134001835e90c703143f5484395f21c8a21ecbf3028908e61c182388687097434d866884731a9c752413f81ee2c24116913081570214043805f00ba018411c89c9015604fc4eb867d0e4223fc3c480a9080d04fe09f8d0085030f34791413fa4a210f44d58085010e017c02e80610472272405580a7107e210c3f988ab027e19cc33f8679136e272c9a5834310c6305c10489af048e0a02431c085010e017c02e80610472272488b86f3267d19361c38eb0827f218c3f987bf13560214043805f00ba018411c89c90156029c0548ead050e082411e8247135e0e1c595835d0206033c09f89a31b02024c95d443d810a021c02f805d00c208e44e4826f06720f34791883f0fe610f499e86791ed110f632689d3079a3c8c41e87a3107e1fcc3a58085010e017c02e80610472272488b82091d5a19fc4db843d189919361e68f23107a1e8c41f88630fe61d2c042808700be0174030823913922f1c36291e1189a10f44db867f1d5a08243268d50887b16749a58f4902a2501211dc43d0a7908e6444823913ae08ec104805f00c20214043805d1a4a4cf211cc23900be0184042808700ba222499f804513b6478402289db02fe2f1c4d548899146275c3458045024e276c4d588891d36322c5be89a3137626fc1e68e0b107e3c8a444c8a313ae08ec10481271356222405580a7050208f46954889938e01144ed87f10f46137c4d987471112270a5fdc10301992d062f389c6914708ec10480ab014e1c8c47d8bb519e60a0211dc05f00c2021c02e808504724cfc11d89ab1682275c6aa89db114635a44e548a3842a1a0c4518bfb1d5935a65a089d7047626ac6aa89db206239d26aac23b13562d044eb805f00c2021c02e808516f64cf410a8d258d063ab45da88fb1f352d065a08d01808a276a5a0c239047626ac02f8061010e0174042933f16822f1a60ec74713852f1e1e68bc71e452d06043808500c2017436291e10d161942420c04513ad08ee42089d7008a08ea420c05f00c20214043805d1682210406780a701521a2439188fd17c224040a380f313452d0699e8f9b15f323fc3c4925090831c8c47f87891fb23c8a326c4211f190d0e4e38f590bce16b44df423995f21cf44ed823913ae19344e586d91c5a39d4210820906861a1c4db8ed71a3e26fc4dd8d250b4a1d0c4e1434386861c82326c0ab0472275c053868315f22d047cd423b82fe276a11cc73d13b605fc11c823b1cf2272a11dc9ab0e7a276c57c8669047a08ec1e68bb510823c8a11dc2150156029c140423995f209bc489864d047208ec100808105ea25843354bdd8db21384716464d84de244c57c8e2d15f21934270c7430d861384824866686870d0c7564b4191f62ed4180828695f32be434889d695f319cc05580a71a0223ec5da8b67050e08f433980a7015a1a4c3388ebf136d2b0e0628c1c92db09042318bfe912322442d585a90f3522463a9874f07a21b443cd47f7810643445ee47e1901a0c6a2cac9230dce48aa0fec7f7199107d62108546818b03143d183c30ea62fb48da800712da2be2062c7a307861d4c5f6826f1b221e8c44883c30ea613745a0802f03fa0c9c0fa88490f460f0c3a98b41105a48b48e181f10b2a031210dc5770ad64992062cb410f46224417083c30ea613740fe802f0f3620043cb87e10efa1f3441683270436325c1d480c502d602345614af99b220c9c0fe8b41005e1e8c1e18753112213740fa884905c217cc4168bed068e14947898595075125b65a087a311220b841e1875309ba00bc0fe882d17da0c9c4b691c3068e36445868af90a4a16547894b4197da2c6a57cc7a3112220b419388490d7a48b2561c2d32459140e30f86170a061b64477ca6f0b4a2a2246cc61714f91ffe2b590708f03266c4ac8ac28dbb112c2a241f585c2452c0fa45bb87860c9c1a38b1b067225b4719925e89bf20b43d1832715923134362922d23860ab42dd862b014a1e0426f86dd14e2054430b87ff14d51b763d18ac90b7618ac05287430db9226e6c485408dbb1e8c6268ac90d8a20b491682ad0b7618ac05284df2386) (ReplayFast.packedGroup 6 0x25ac342843d12fe10c424888690f8a319c593898a887b00244c981791c950a560db89670012264c0bc8041007a00fc58e869927fa25bc7228973052a25fa1b7c0dd132906de004899302f2378c4bd80a9131e010401e803f1dc215c466f897312de0c941b781b712d50dbe34c8f82836f1a1410a87ee82f30114054899f0012264c37f8987036e05e44b541b78152263c0048993036e1a146ef897a836f02a44c78009132605fc4b786ff130e43143a1851681530dbc24780a9036e0e1c4b78ee112ce00f401f8c670f7a1e8c022899f189a137c2d0884101690dbe05481b7070e25bc00489931dc2259c345803f163e39142b4897f131633b43de8b871e0a1caa0dbc43d130e00244c9868b036e25bc4d6882717c20dbc39886ff8ed217944c5443d8012264c0938045133e25bc4d6882109be37821b7c03d007e15a42b8898b18ce259a054c0091326025c00489930d162d8405489870e8e25dc6848569131622ec4b3897f01ba0c9c022899f0b5e2f7a054c009132634242b4898b0d1622ec4b38b6112fe00f401f80a911061f140db8f8112dd06de0048127132502a600489931c0a025e093896e801306dc0048097130602a41b7898f0cee19e44bd908712d50dbe04b8983036e002405486731c8a25fc020803d007e2e54398897b0ae219fc4b3896b264a45544b9896f052b0c9482d40a9812e260c0db80090152187c30b8997131e1b6434e911716fa1c2c39982950e6102a6020803d1bca232c3fc836f131e10f4054843d1bca0dbc4c788cb105223241d281b70012025c4c1803d00861bfc5d2873912fe3b644bd46ff871626b221ecde506de263c46483a5012e260c0db8009007a010c4b7843d210e0e444bd8ba51db225fa21ec1b712de37941b7898f11862f944658009012e260c32c86ff12e60e1c5f8843d174a15b4104897f162a25ea37fc8290927010401f836c86df232c41487f9012e260c0db80090cb2010401e803f06de25bc8aa896b050a0824045843d99be0e1c5d2807486df232c41488c917c20dbc4bf89ad036e002404b8983007a00fc7598f8112cd0dbe0db8009012e384c4c14307807a00fc0ec843c836f266c02081b70dfe25ca0dbc307036e25ec33d8009008200f4021871f11f62d9c46384930de62ffc27b8997131e1b643508708836f06dc04b8f53130506de0db830792d619f40048041007a010c39288fb176a2d9c46382870de62ffc18a8997131e1b64385870f0d3e25ec27b8492836f259c0db896f008200f401f804316e61c8c4c788fb11fa2d9c5f086f30286265c06e86a10db225fc68f897b1c5a19ec98741b78e4623f45f08041007a00fc0218b73028606dc4c742b58dca369a004c009060e267a004c2b5133601040218b73002a0dbc4b7898f113625cc004897f056a266c3a58041007a24543b588a90e4223d447d8b870f462ed4463909f1bca1bcc38a89970db21d0c30a898712d61694845903d050a435c1da8b0d04120d7c26d8cd091530dbc4b7809713060ad44cd867b0cfa25ec4b5856704620e0c81f906f0aad226e15a87dd9336010437fc03f16ba0db2004c041007e1bfc4798ad10012022e1b68972811315846034009856a266c021804116e6263c37f88fd17c223ec4638bb5113620bc1b7896f011600f40048089115225ac33e8287050a379418c87170c3e08744cb87dd0fc61d143fd91d905a64aa2454c03d007e08c49658b09019e050c4b3489b97b21bfa421c5a118b90dbe1b7898b0ece210c37989969087267c37f88f5018a1d144bb46ff856a3c621b7c2b50be61dac183c6f31c990ad618382b5131e01143b4898b133e025c4c18041007a010c1b78bff1186232c3d187f9105231347b58ca90b5a25ac605897286df025c4c1803f0ce619dc33c897b12d63364558838b12ce25cc0ec8bda860f0ad44c7809713060104021896f0ed2262c3798997060e2ffc33b867912f625ac2b68bb8860f01144cf809713061964020803f1186232c3d188290e8a25dc2f28bb706de261c2d689730dfe305a15ac307056a025c4c1869d16fa002c05a86f30e8a265a420c747130d0c1e183872b808a267a183c307091f1da44c54307812e260c32c85e5130e0544874856312ce0c1c3958d3a860f025c4c18563008200fc60b897306da208c41f86f31e722e0c4cb42b5856a4c544b742b5812e260c022899f0cb20ad44bf8151130e169415a897f008a267c35292f112ce00fc8808d37131625cc2b48436856b01144cf803f0ac610dc4b989ad064a34dc41083cd0b3a2fb444d4097812e17ac4c340ad8ed21b6498591170e8a0c1a04bc2d9012e266c01f8043056a25ec056897f0a1a411215ac041007e010c33d871f11f623cc463882b0cc61c5468940ad812e266c02080431e522dcc4c74097812e196416c941502a1025e32c8041008619cc04b899b015a263c30b8bff118623245f28811015625fc2f58987056a4b5416cc5e7131502b604b869d133502ae2a4905081533dac4b540978cb21c7404b89870a2a19cc053c72519963cea043c32f263502160228a8e80c3194c20c8b0a80bf16dc6e6402b802a00ac778805280bb0054015803d15c1005605589a71086275c42089ab138605444d78575002a26dc35789a2802b26ac4e1884313ae21040a889af25aa108416c80cf115200544df8085010e))) (q (q (ReplayFast.packedGroup 6 0x2d062ce8b23989e2c3258ed10915792c36052874e95fb3e844a54af98d9e1b342ed4ae5a546155a570c2fd213e176a56fcc1f10412b663ba879691b338a453f489b91b229fa254c26f1af612a44a08a79143a27ac2d2832501ba14b444d8878895317ac2548a5b1fae27b255fc8cb104625aa4eec76d0bb5276e2188b150c7e0b844bf48c99a5223224ecc7950bb523be477848e887b10f454e48c98bd6287a0eec6ab07220772408c617260e117c84888c9102231e47724891808a021c77e85eb128a264c50f408792822a144c98a1c801300240434015802a22423c0c0150f01275e00a8b0c820f002400a8106881f002400a840e93a7002400a8f7089ab005426a400f8012005400746fd8012005437e44f1802a002427849cb802a00246ad42b18012005415849c7802a002480649c3802a00248ac49bf802a002480349bb802a00245f4485b8012005442d4969802a00244b4475d801200543ae49b7802a00245fa42938012005414949b38012005487a4957801200544ab44b9802a12e2214c015001210a24d7c015001246724d6c01500123bea4d5c009002a502a4d3c015001243da4d1c009002a39922c2c009002a16124cfc009002a2b6244ac015001222522a9c0150aa5266e00480151fd1265e00a800927c1264e004801519b5263e00480151bad20e600a88389317002400a91fa930f002400a8e8c9307005400493e4803b002400a801c91e3005400488f0830b002400a818492ff00548cf410f80120054087497b802a4f5a089c015022525de00a8e5092e7002482f496f802a002497b496b8012005497e4729801200543944967801245ca2dec0150b791ea600a80090f51253e00a8009236d250e00a80092425035600a800901a9245600a8009187d232e00a800918dd22a600480152041226e00a8faa906f005441b451b8012146a445c00917ad028e0048015014510560048015082901de00a800900ed21a600a89dc90830024766482980123962413c01517891fe600a80091bdd1fbe0048ed084fb0054004827c8fb3002400a87d88fbb00540048ea28f8b0054789479f801200545a5477180121dc23cdc009002a38423bac0090ee91db6004876c8f33002400a8abe8f2f002400a8b468f2b0054004879e8eff002400a877e8f27002400a8798811f002400a808e8efb00543be4739802a1e6a037c01500dd1cae00a87968dff005456f45db802a1e4a28bc01513b1138e00a80090f29128600a8afc892700540048941143a2814542875d1465124600a80091432299c49c8a010eba28ba247c0150012288c51c934d129a282c7468aa2887b2894506894f15510c1e7a6874e85b34dec71f8a0a80872a8453a8aa70c2e143c02142d5a0c22a8c53b93930ede190a14ac6c309c625820dbc37d09420de20bcd0d11b964362053c0a70a79031e86885731c0103065488aa314ee143c3b78c82815343447f040a7a3ae114204bcb2b1f5a37a4250408b808a2902021ca531422237c51f40419b76294a01fc0e92546056201ec015001220b41968f2d1b2a41345a5808f0186030440088491aea0ebc16a8eee8013025c4cd8b5d0012124c4b940098116025c4cd803d007e010c054896b0082260c053898b0abe031c4b3800912f61a1c5f18727019e23ec5b38ce71a7d002604580091a66264a063c08b0abe21ac4b58009132633ac063812312960e043448942814f025c4cd80a7060e259a053c097133601044c180a912d600244c9803d0086031c572897b199210f414a404185b2025c4cd80a912d6022c01e803f008601044c780c71f361a0c4b388fb11fa029c5b38be10a2a050c4c380cf0b7e3dd42a28573084234fc4bd4041811605e44b3804112f615cc0db40418012264c04b899b008200f40218cc9166a10f647d820916ce34fc210905282f3022c0048993012e266c01e80430aee05e44bd8cc9052a23ec1048b671a7e10843448981120105e6045857702f10a5604b899b008200f43438c0f199106de0458179801245944c940c78116025c4cd8041007a263c7cd868311f62ed47b6828512de082465240a9801224fc4c9408b812e266c0048993007a00fc4bf80c712d6022c4b3872311f623cc47e8b6710562f84828814302f2033c4b781b712e60974965898f01522d4c4bd41b7812e1f72045c1b7018e25ac4bf80091326010401f88f315a220ac82891fd011502a604b899b007a010c05441b7812e3c62063c09713362da404b899b018e1a0c4c7868712f625fc0048993105639bc82840c792fe025c4cd9043012e266c063872482f300f401f8f80818f00f402088fb176a0a141048b670012264c4bf80971336010c76b897b1a7e10c44c78df10d120182055c4750ade1552054c6811db1025e04b81791315025e04b934b12f5025e0548983012e00244c98c8b05b1025e0548983007a010c4bf809712ce031c4c7843102f2262c055888b16ce12443428b7112d505e605485e71305031e04b89670152260c0048993159e1da416c40978152260c4bf80091326031c4c780970a1a00f401f80dd02861eec4158f3a818f02a44c1897f0a1a00244c9803d007e10c42ed80dd12de031c244896a818f25fc21880a9130600244c9803d00861a142488861170e031c66040a98012264c01e803f008602a44c781791bc625ec0db8967052a) (ReplayFast.packedGroup 6 0xbcc4b18cb50ed22fc42b480968e770a7454381dd0e670e1c3b480fd1a7e1f2403a45b18d221c2a2d6ca79146a0a7454381dd140e10dc54480fd26962a2c4088a5a8a4f1d14293457f8ed21f22293c527143e2a3414e8a870de603f454545279b7610dc64e8a8d15220a7454381dd140e2a24293926d18e5149e0ee8a07086e2a24342867914b62394545429d8be6077414e80b50016012453585f303ba149c4f683931a25149e21b8a890e3a0214548817f15160a7405a81dd140e251493086f909133d042f485b30b6a276214ec71d010a2a4421b8a89009229ac0ee8a07053a287c10a83cd0e8a2a3464e8619192e431448586851172205c69e85b0853b1c740428a9102fe0a72024c71d010a2a4429085f3280a012451a84371512077450389450eba287c4188a8b0c2e19e493386f3136e2a3422dc3bd170501262f985211b8a36ec5488ee113da50142938f41143e02d41c38049053b2f2c54541dd8e3a021414e8a8b0d321ccc0ee9405152229ac2448b71143e27b422d85ad14f22f346948a3488b70a745458489143e1ccc0ee940516e21da434c8a910ec6116c51a429d8e660774a028a9114d62514355876916e232f44f68a1f01ba0a7453c85ad0e760e2c3ed429d8e660774a028a910ed21aac65e8a1f16e219642a48bfb14b615fc14e873b0d8a0e2c4c44bfb8e6629ac0ee9405152210dc5448b7113da1da43558cbd143e25142188bbf163f21f446547338e662c7c50f854d1b892ee67298d511a952c7e58f8dc50e652c7e0ee859d128a50642b18d4b1522033c60587db932628d2399c8eb150d07763998a6b03ba1aac722873114f215d43ed41dd83ba287c3998a6b008a1aac3b48a91150e0f3462689110f12303464c89ec95c7158c72989810bb907763998a6b0a9a1ccc53581dd1b9123b61e886fe8e6723b439989ed163e2a2c5718a5b01563722571cdbb15222c7c5458489143e3134485887d0e6627b421b8a89086245e429585711dc21c545714b1f8d5636ec54888ed0e6627b421b8a89128a185c58f8a5b16f219dc36986d11772287c9958dc8977310c4626890b117221f458a820f01a92c7e3998ab113d92b8e94d8a3491db1ccc5b889ec8e671ccc6dd8a908e671ccc50f88ed14b62ee42b6857f1b9123b63998a1f086e2a244a28d5d09121da45458a8716f21b4c33b861724ce10c42f488ed0a66036c2ed89578df21e52476c87d12161dde37c894e8e671c746d9852781ba40a42968719079a2d9221bc733128a36ec54884370a4e1a743b48a870eee049c50f810b084222ec51a89cf1dc229ac82e8a78917733cc42d47778d3a149c21b8a071b762a445458777265622ec50f838d12ad1dde39987691065149e3998769086e281c4f68dbb15222a1c0ec869d0a4e23b40938ae3143e042c52d8777088a013456786c50db2248c56487490cd2242c13187bf01de05cc5fd8144959f1a7457181271cea244c6c887491b32049c73a8913046a0bcc1768acf07e64ada567c69d1be22f5c6b648ed8a4e27b454588ed086e002c6e54957928a28d4123885a91db2a2c34e8a8711da28d421b8a0712ae208c7a88dca92af36ec548883f1e72372a476c38716c23722293c9ed150e36ec53594051522440450f80f1151636ec6eb8a90886f23b43528437249e4bc42c18dc8886f10dc5358dbb15221ccc4f691010ed22a1a21bc6a512ae0e2c21b8b610a4d255e1288dbb15221ddc476d315143d1dde4f68a35128a0c944788a790ac63d2c4ab47338e3a021458f8a8b159e27b43bb8a910d3a1ccc22d8a1f0722281c6ec8a790fb623b49a58a5a9bb31a745678a910e622c7c54589ed0ad216b45438dd79e82372e05a8bcb8de6373222dc9ed128a23c44c98a791c8a116a58fcacf13da1ddc58f8bcb14f2179c543857514d636ec548817f11912f2e38e8085163e15a4543868b1c8a29ac56789ed152244040bf8a1e959f2f2c5678a8a979749745038777128a091c6dd8a9110b6287c34e8bca8eef1c746d98a35264a281c4a2869d1bb21ddc4f68a1f079a372c543934b173a2df452d8a6b1af629e402685ef0e5202d46eb890b10fa1efc40b8bbf213a3b6c7cf9093084626b26ebca6b143e2514564909f1b9a374637b879515f137363a28a8c9b971a742f991011dee29aa567cb1f0ae22b3a6ddc71d010936ce0428a908fd31e5c3f4824c9b43078469681569b3350443284d918d122f726c4c9c30bb52b165628c9a9afb1ba43b04d698dd6326a633c1d918ce44f40a34d5b8af21a8c84a4d559fa207040df837a9aa350a45874d3f8aea2ca269dc1291ec934ae6a580cf248e2c3a692c3bd1ce5345e2be83931809344e6c0805b02bd0b2604082c89a130e3c8b54d01804e1502673c0a12025337e1cb8b6099b711f43354ccb93de29ec51b810d2845320e23d8df298f303dc68b42198e121c2c10c850a970b11345c247e1811e1f82637ca5d0cfe2a5261fc7310ed2004a60fc3750199307603e93c905da2402607d2a302ad176607b83850aca1762603c3831d492fd61c1917497e706142014be981f24b440414be38ab22f7e0818f2c97b70d5432a4bd7985e0adc00d4bc78d3e3c1a17ac2f5004a08da5e2c57b0a8d2e56542855f15350ad61188383056a3b0a5c2c6e50cad2d764a886f312a92d4e26c8b4696970b7c5a3c1950f89)) (q (ReplayFast.packedGroup 6 0x91c6a2885f093e028c2d1852b188621fc26b92e090bf2b7422e885f162e42424afc1e7002629dc3b78a4113f20efc4af8a2b103a284a4b2c1e7002629dc3b78a6712be0544042850f15462aa433b861712ba024442492e91006036c41085a3116a0d9c577824913b5257e0098a7701ba0c9404849478bd602121dfc013077e1a8e0788a2a877f29044fc8a67002629dc0f38aa31dc6284c34c8c3e8123004c53b81e715462aa40a8861715d20212009c013077e1a8c2bc86a9187d004e1df86a314ce251c2b18c3f0d560efc0488a411426004c1968a550e8a469a009c3bf1482024455482470d46299c4a3856303ce2a8c30b801306ce209467c88c708b242424a3c3bf1482079c55180911552185c35189f9150a251c9b58a12928f0efc35186ab191a30fa1dfc1e71546024455486a313f20efc54d87691a7e3fc4019922314ce284c0268947238e2d4421092d51df9251e1df8a9b0ed2079c69f85750d461cc4495d063114b475c67043bf877e4b5c048c6a303ce2a8c3488c8b114a284c048868514ce15e44af8c3f096a380a471c8a90bb522969fe88a48123322c54d86910d4627e40f38aa312ba09bc4718a411a8e39fc515922317de29545fb856316c224ac25a8a67128e0fbc3218421085e150c4c080cf216e024445b80b70f7a2fb44d749478d4627e46458a9b11c629045fb85630d222d8425a8a67117a2f845bb8e3c9257079c3a2939291c70d8c452cc8b0d221a8c61f85631c0520c63c987d48ff701bc43a46a385021a8c6f587fb114a1d1c41848a58ed20c4a418c6a30afa38e477e47fb8d460e340f390e901ee32944b1820101263bf2351c7fb0d4620c444fc6a9026520c65098a411552091c0f38aa3145632a43548acb14cd1fee34886a39482284c2be81e7154645f41c98a2b24460c943518a850ff62aa46ef8a670d0a3b045f68e3512364e4c407c74514a91fee1928adf15dd1a8e8be83930afa1cc43b4800b14aa17ac4b241e78d462e743fd86a30ed23a6c4fc80fd145629dc34581e7150a203c3a380b5076e0c9c4958fcb148210849928c2a901f079c77e47fb8d462e748d386a302a21a7405647d782e60332085c10b0cd2098c9b284191bf11a8e70181e7913e049c0f389f914561a745be8a9b10621a8c2b18c3f10d62f5a351c7fb14ed079e44f86a30fae251c2b8869d185e049c02d8b7d101e15549ae890f03ce4d9244fcaa910621d0c8d248318d3a2df460947d78d3a2df454d93370fae20c41c58b6102a20efa418cb7d187e158c408c15118251f5e34e8b7d266e049c9de8c3f0ac64b643a38c128d471f5c3518b7d1536356c1df87fd8d462ea40a847fb8e8e3adc05a47db9246347a3ebcb191c050816186820484d30804134473b8dca2bb22a3c69d1c4114fe3fe8798894b12942a34007800e372212dc0d701be2772003c747016a001c0f5853f0d561cec0bf825b09be20841808ca88e7714fc35580070e8e02d40a88c0d0e76096c26f8821107a332c2f393028e7714fc98a874311c6485229fc747016a001c0f5874b0a7e002c0bf8151232a43a47a88823107e1d0c81c46df8dbe3baa003c0070e864852003d1a10e761d1c05a8d47000e096a3b1d3fd02a11cee3a1921527fa468238ed08d22c2242c2cb88048a7f28242f38a0488e701349f4847318cd141610a8b9b1f35140e35685050961129e02a838f17a2129a257c739101911ce3db8796857311cc257427f879a0d347dd80cf0c86108429f42778bca371453589ed1c7628d20ffc71d028b0214547872311fe1e244798ad10bde06d40a2840708061d340dd81ff06da0da411e8277048e09c438b8a8b1962433c54441ff810a2a3c39188ff0f1233744a288f50f46427c2f781450b6e1df43d886ff10ae06d420183bd0e72101c18a81bb17b2232c3a68a7911fa2f8447d88c717ca148451a81ff207e27b490c814104fe013413c85290ec6296c32388490a123b5c5448a8b0d3e140c38641ff8a4a40fc0a089ec828b0214547872311fe1e2466e894511ea1e8c84f8a7917b2232c0dd81b508060ef4524873b0efa1ec42ed87fb080e023447e8be111f61d3c0a28a350fae1c5438c8829207e27b490c827904ea07fc35c82b88faf25143be87b100de236c37f88570e720214547872311fa2f8447d88c711ea31443b1900f1f2a21223b1ca79010a2a3c38b80bd0f4e038400881f703e6486459a827f14b6118c3318ed71515051639188ff0f12101c47e8be111e62b44885836d06d220a413a833118a20514070473b810a2a3c39188f50f4616b238ec085151e1c8c47a87a3213e17cc47f878911f62d9c53c89450be21ea4452889f062e1be43eb8b4515163374203806f03b616dc76b874f14b6135c3438ea68b5b225c6e64527879e42ac6d6443793961c8a14ec0511ead0776042871f151d021629380b503ba281c21b8a890e3a25140428a91053a287c10a832712d10a7614e8a8703ba4d2c52d87690a4e02d4503843715121f2407e8a8b0c2e1cec5358d3f146a1d8c2d6473b853a2a1c07e8a8b0ed21f240ee934b14b61cec2938437151214845ab8bf1070e15a46bd931e8e771c7404281dd140e1cec51a8527016a0a74543843715120fa43b480fd26961f245458a5b0b5a185c3b1caff08b233e239dcdbb0a4e0a7454381dd086e0fa41c3873b06aa) (ReplayFast.packedGroup 6 0x40a44404091895200a404285a50a1e0dfc02487690066103c1df8583121622e443e8817012208542c3909313cd161e10a8ea88b0724ec04244a9805202142d2850f06fe01243b48033081e042c1df85f3125a288c50c89e113f610c4342804d0a5621fc43e8b67121639dc81e908b09ae1b4c89d88ed10e500a61bf80490ed200cc207810b077e14840a88747164a02d42b4874304be0294014908d121622e440b84a9144627ec50c856d88621a144ce44a98a420c9c2dd92ec881f0dfc55b804886ff01241bf8769081e01243b484a902160efc3a585210b063a6c7fc815125c610f447780850c2e143c2d283cd0ea612444858431215d12a60248a1502160dfc29087690952160c74d8ff902a2289496389fb2356237c5c144a980921da41bf840fa0d615a4207874301090dfe02484a906fe3a6c8f9437f809212a42c1810b014a0efc3a585210ed23a6c7fc815123264a0497188ef010a43141bf8b108953042c29080490952103c04281510ef20e5c3488f36895301242b482618ed241aa085c04917f2042c04285eb00922d342c18521077e15b408580850b0e09845198a05095229fa2c3c04926b2103a2b6c69d00922df402488e70216021468e80850b4a143c49d890b10fa315c229410b877e14840a8868b0ada042c02483bf0a4205442b6868b16fa098634582608adb01242908151077e1da46f3868b22d237e41468060881f163c2078a1d13c2232450a440f881e114e2f589ea881f169406e893b2682242c98e8a3287ff0c9c39480311f9625021dfd34b00910e36018802d0a610dfe19289fc861f0ef405a41e7976e02d2078c74523e5012629081e7061e01243a380b502a216bc078800b053e097c003890b120a244499b881716621e2413e8c6c861f17940f342878176061c0b4416b82d62f3c3cc428581ba003a141c745014907a63a28b0c824f1ff40a8812722b9079e0f38521000e07a46ef815083d3079c003856d0d5207a46058a0919b20e1c510838d160227bc89087310a420214623850f1276242c43e88170a62424c2108209042a3f4c54987010cad07a651b8283065a02d40f48a210a4203c454a87451d790a0e29081e70d52001c0f48a2101e205446238cd90722282454a8a3715de3af441087a30e8a4a820f4c1e7000e28dc4a483391326216c5808ab11bbe43ca0f3c94903ce28840f489ef16020a143a38282850b14842c3808483d3001c2b881e91dc228da0f4c1e714422524192929b10b625a440c865f0c662a5454981e7144225240f480071dc222ec51b41e983ce27bc5108521050a1d1c0f48084850b28844f7894905071ca405a41e783ce049c0f3852102a2021434e850f188e2a5452e8949050627bc1438387050a2e1c3d1884715f6427483f852b0e9e427c3a98bb70c46034c171840e850b0e1c2908151010a371c4f78b9914ba1ef43f885ed262a28247b28103090601340698387152a25241378c6f0c9a34ec104840b0a2e0a12143c69d152a0a0c29089ef02a202142878c470c5629744a48a37262a43cc5048c6f009a127c18787f1104221841438367221617b418b833113560072187c50f170e1e8c84e874f0ea60b8c16ac6f313ad0a0e995800683cf14840f38151152a02146238a9314ba19dc30b8c450a1e14844a4872d10fa242c2f6895715c1079e29080f082870114009409186fe280203ac3691912050a009c01300ea239403a80131bbe380a03ac01326962042009c2830ec6004c53b82d5010a143c14181e70ede299c551895d13f2016403a8a2b08a6006406e852f10f221fc4418b1715ea1e249fe8aa901224cbc33b83290656082410b833b061e08f45ff845d0df21dc44d58809039a0ffa187c38b211d01d61418d4705060e1c533801314ee0b54042850f03ce1dbc5518aa90c2e19dc49788c30bd62a1403a830f20de030611e8c1917fd01d603a82d5010a299c0098aa903ce2a8c33b86170bd61a8c542407585aa0214533801315520a0c0f38aa30cee0e1c30b85eb150a01d410480c1077e50123b1ced305aa251a351c209018250142b4881c8b6329dca028af0877f15a459442d58506299c0098a7703ce2a8c3a380b5077e28ac19387631426488c3428743155a0b5445f877b0b623b8499c45b1a00a16c21dfc2830026351c0a8428385060efc0f38aa314ce1a8c50982831482004c53b89f91dc628ac4128569150a40147eb80f1155120960f38aa314ce004c53b8a410d46284c4fc8ee314562e4c60946a392be304c00986a312be20943a380f125b1257e14181e7002615a47478a910e861de2412c283002605444088569128e2a12408c01310211a8e14183bf8b0615c47014283877e257c1418f1f14250a0e4af8a4103ce004c53b876f14ce2a8c34286a312ca1d1c04285e515361da43488669047a0a0a2d8caa3155a4e4c7b782d48507079c5518215064a0d9c410882517ca2ed473482830d8a0c542d849658d46257c52080b503ce2a8c48d881315a2357c11e94328d47257c00986a2906320c40ed495f877e29044af8a1312ca20745154965802629dc0a880850a1e079c5518aa914ce0c949748b712809257e0098a7703ce0efc3b7826f232e004c0a8808517fa1da442fc5e515350efe52081e7002629dc3b78a67154627e41df8aa902a2185c33b80850a1e2594198895f009a)))) (q (q (q (ReplayFast.packedGroup 6 0x21bc54681f1099e1b02351c085151e29ac06e852f0e324192326c68108621c9447a8b870a5e3a4c2dc86810e4a23d447d8be516ce274a319c6c50db61b8c546840f151115662b385588c27090c5ee45f991fe1e242ddc5db0dfe270c3e993d48b0f19f4123872115a60db22c2c3d1165d156623a8693196e400409485588b0727b45249239065a146608487a8892713e42fc84b9080506f60de8519154d06f61379109166e09bc88481bd153a0ce491e84930e822aa2249c4dd1f3623fc3c488f517da2f9410a8951079a1b4c1a28fbb069a0ca419586430326266c3958a710f5e1dd4071842514c2124c64c8a948a3312a40228a95155216840428519102e242c5648743014914660228aa909522a542d0808504de0ce43a3923c837b2a7410a81bd1f7e242c2c18bed11ea1d4439385188b0708547dd9009218a14665538045155106f61e683b7037a2aa2254c0330285124e2b98493153a085439088f517ca1e8c5f6827e8927124c68f422f8d3e112c2b98509092a12c4117805689270ce436286e7281e2aa424a84931b5a2a2c3a39382892b15cc8688efe89272aa454a8c4f1b0d1246079890088b71c8c47f878911ea2e1c2f78cc10e9a270c2004411970e1c548de852b0a5a1044216825b0c4e188c552423f91e62b4447a8d5f047e00f2207c43116090efe33a90691d3e4fc21bfc06d06350c3e019802918160dfc18780070aae2ee4081859d1a6e02e605c8fc486ff0544457430f8066001c3578c0b16d61d147ef80a5103204c2085c22f1e0d007e2d9801e81731d1c5b54033802e15d419c874b061e02e401988e9087900ce05c8951061e0ce40858769006648f4130c8171195042e3a283be81730efc187837f0e8602e45c18085064e17ac8c18a05128208544b440b98ed2005c05c8de90aea1cc41878339125502e61bf830f26964b8c00b85750ed21cd439883bf067209842078085021602e42ce8be681730f3419c874b189a1244247890b0f4622e40658bd513fa085405c410b802e0efc19c857504c2103c042837f061e4d2c971874b08b6042c2ce85eb0925116e1e68a3913fa24c45179261218a1be410a86d1017231342d580fc821715d419c810b005a2242207c5750ed21cc45d9902f12390efe00b857511d20efc18780a51592242c45c919b19ca49621dfc30f014a2b244858a9d06fe28347e0934b25c50dfe00b857506721da45b8803304c10c3e5ce801682bb0f344858c4d0ea21bf42d58af88217429c4c9401782a2042c00b412f946231f442d410b8d3a00a4056cb7d1199005e056802914e20544535893d14de185c0858017146216444b740178ed2005c2b488cc821700a4537815114d602b42d485ab14e224f450186f924c203f637e85da8173242c45c881707de0d142f68894815b00a4538815114d60f3449e8339189a242c45c85ed015a1da49a58a570cee025c05c801724be26841f788948173313448887891216208c014893d146233dc4b58d3726822dc44c6881a815b00a4537815114d62d3404bc56900ef17ac534405d944e03744fa404981720da2014c0290a42012407e8151010a01745a6869d0ad202b42f5924124150176097804900521da43e48d5d01fa148402e856900ee1ccc1c382691656025c01b4077809200a407e85690a42054404285a50a1e1da46ae83bf02161d1405a8bb7121617ac411895a80bb04bc1df802900921da46ae80fd25c61cc45f8815d0a02006c0d7807711722f54187805d0e8a464c8cd8c53250101760248521005203f40a880850ed22fc40ae812f0a02006c0d7873109ee017403b88b917aa0c3c81e87a3120a208c43e87c91aba0efc05a89791e6a143c51c89e313fa28ec68a89bd0b090c3e0528745016a00a402480fd061e1be417f83031a4a28ea187c0a50d6601dc02480290ed21f246ae80fd0f2e1dfc47086fb06fe2414187437f904621f42908151010a143c1df80b512f24ac468a86d30c2e1614402832d13c50c3e014804901fa14840a880850b4a143c3a5908b0e8a42cc7cb861712e501de014804901fa14840a880850b4a242c845845b16190176014804901fa14840a880850ed21f246ae83bf00ee017437c920a82bb00a402480fd0ed22fc4398852102a202142d2850f0f9235741df815d021601dc1bf890b0e8a0c3c845415d8c260692097c09d014200a402480fd0ed21f241df812f0ad22fc467c87df0aad04be04e80a1009200a43b487c91aba14840ae840f070e4c9c0978036881f0efc02480290ed21f2429080fd02a20bec04e80851aba01dc02e84a909ee069202ec049005203f41df87691aba4b8c2908151010a16943e4837f1216422c17191830da2103c218917910fe2d9c24a909f0bda0172254c049005203f41df87691aba4b8c2908151010a1f24397837f1216422c1da91830a1e103c60185eb1135103e2f58a5886ff02142d2850f077e148445c887d17aa14b42959183116218c421886d301a6036c4028a2f065e266a0aec5210052012407e8151010a169428787690f9235741df810b00ee1b1438583150e8a02d43af8bb680ef16942878521207a3fbc48588b910fa14ac8c188b1085610cc21880d301b6280403b8a6082174b8c05292812336310c28c8aa48123078408f815c80530efc3a5810b081e00a4042850f0b4a12a404889f101ba) (ReplayFast.packedGroup 6 0x1a9e0428c5b151d154e0428a8f0276296c53585f314920cec1de8bb7143e247c48286810d82160c5448c79140d042e353810a827704ec5458a6b0aa62a2434f844b1c5a4d3a2a9ca6b03022a440428a8f02762a2c2f989450cea1c8447a87a30aa61d4448f86d30da2412c3e245538be60214535818115222a3c09d8a8b0cea185c39983bd0aa51cce0428a8f0e4223d43d18be50c5625145468b0d20c2325c82c8b4a827704ec3498bcd0e65109e0428a8f151217cc39088f517ca1e8c17e84268e6729ac0c08a910d261424042813b00e22a242f98a8f140e1b047cd88f517ca1e8c17e84270cce0adc39986c5190e1c32399c085151e3e6c47a87a3211a154e3a28a48884f02145478a89128a2a342138b0d192e2d4c4ce413b8d2602145478a3514d601c45448d3314f219642f989450e66281c360818115223e6c47a88fb11e623fc28487a3176a2b443c485ef05fa412c3af86c50da21b1c386877d122a0c543ea8ea11eae101c0ed813b0aa51d7e0428a8f140e2a447cd8bd9128a232c50f88f50f460bf45f28a6b0d8217cc7878751168e0ed426c924b19d11cce399818115211cce51a8d3314f2251430488f317b22b444658a1f027e27b45d78af306da1c6411e8b4f1e391cbe0428a8f14f2251484f841e84ff085413f423b84763402396ca07010a2a3c33986870d06296c54485090dc61c22380cbd90c111bee1e6885b064a3b22084cf2d0212041425046dd8a121a7c38444c98e822a4222dc45f0df20072083c085151e251422d820d0992041c30d8af68d83021454786870cfa1a0c52d8a8b00e22a22351c6d10dfd160e5248ad10b060cb46ca452397623402253c57b094e4a52231d0bd065e0d9a19dc3b7064e0e840b58403080206d44e182ff0f561e4c450860911ea087c5f6882d0be20d1c13e88f703ae0764781416b876e0c9c41f883d102e20b41a383a711ee0c0c0dc80bb030e05aa10fca49064e0edc47a8bed068e23fc3c4882d0bde100420188f70316222c05d8f2a843b021454786830cea281c49f8a8a8167021454789ed0e4623d43d18b870a42082410e833b079a2b2452d8c210d8a1a7c059421d8c5616b42a48085151e27b439188f50f46427c47d88c716ce251410e82df0e721f8c0ff821e843b18ac3d185f30412021454789450ea636b436282e11cea176c37f873913ae2a2c42a88730fc6187c10f821d0cfa00440f981ef0cc62124291807908c51a3e4a282e10bb60214547863d0a421c8c47a8b8712fe20a429584c9188e07fc22dc085151e36b417089450bb6143422d84210412021454789451b5a1b14170863d0e72275c54487e30cae087433981f30c4e2ae2332c6230ee918260428df68b5b02145478c4f0b6e2edc2d68a48899318f4332448982220da221dc52f2332038220fcc9313b10e561928c910e450d4e53b8c5d14e901c63468c010db201c2178d057076501c63468c0106a6248c038844b0dc627041788e8920ae32fc88683951be211bc07786dd0b961d221cac74706ee107c0778173019a071c1d9437789e61322038c1a700e21b721a9c68d0896194c1a982011f510d4e1a9868d1802248c84a857b0af2112c71080f90a8a01c491343538d1a300436c89230dc6112c744835306ee388407c91290a8a1d240cf9057286a0dc486743778d1a42542bd85790896194c115839e86a71a34334844b1d121a343298c0104ba098c44790950af6015c30480f9004e10ec04141eb86ee19a20e2c2250d1e33fa098c61717fe115c3f440b98b521a8a045c08b03d61b04098874306a60e5451d81eb0ed23fc40e286c1091216745dc8a33017227f451c86f924c224c451a85a90b561aae2f789d889130d4c1ca8a3b03d61d2c3b48ff1145e1b040988a39017227f433c8617038a278c49892610e8a28b47cb8bb71956242c48881b511721e24650898a86a707ac3608395147604c451c80b913fa07144f18931146e498437c8489170507ae1a981eb173a1b021a9c69d0d82071405c8b61072e1b041ca81c51ab60d4c5dc88dd0d5643e477546ab8d82434487e8fc486a72d842b190630a860d4c3294395872a02e40e280450d222904014817f19be28c21cac6ab03d502e61ca81eb072a01145208029017228c21cac3950d57050c0148c8b14610e56360839511d628da1cac045148217cc36081c5000e158c1878c09072228520e2c395038a28521cac3950d82227c3558394838b0e5435583950d3a27f419c83950ce6071451c80451482431479787690e010e56360857d072a1cda0e2c08b0d8215f4398869d0d8215f45fe936d038a1bec380c00b17051bee360857d17fa2854398869109511b06518802901150e562be87310d821da41ca46db9f8e15021cac39507261d1c0058a2c8d8301145208029146215f439887691f891abe3718b7b0d1208cc89c46a39126242c446464d9666146a125c24b06cd133e26785a90b4a24f437f44cf928a29ac2db86fe885b23fc3c488f315a206cc201433b94d603740428a8f170e10b4296852f08460cec38b9064867729ac2dc8b871b822fb43d18945109207cc19d832b0eda20e43a8442d8f422fb44a28a6b010a2a3c06e864d15121c5438c85110a2617d46c9834907a61a8c21684cf135a1a8450346a3970e1a8a267c209128a108421686570e5601bc36286d90eea)) (q (ReplayFast.packedGroup 6 0x41c39088f502762fb40f7802b15121a8481f89ed0166424c6038a1e820f07bc0158a89011a28d40428a8f020e2a2c2ac8a5b0d0e4ef450341ef83de2a3410f813b128a29e430488f50f4617bc88789b2820f19cc0158a89043e02140468a35151e251433d867d14b6281c10e8609086e041c15a8a1e83df07bc10ec701121507be0158a890db2087c0428a8f128a07bc30a8437143d07be5038085151e00ac54480d3151619f43908745020f23fc3c4821f0276427c2908a49077a0dfa069c6d9219e36441868745058a39d2015c21f010a023451a8a8f027617cc4a2872311ea23ec5c387a3176a427c01585490a1a017c17e8ae10bde041c3978a8b060a270c2fc821d127e281c73d80d2828b029484641078bde26fa069c085151e281c341821f02761c8c47a8b870056143402f85490f46427c47d8bb517ca10342f989450cb2051417e872f1d42041c2fc402b810a2a3c0468a35043e04ec39188fb16ce17cc4a28a790b5a133c4f6802b1516156452d84310d0207bc38a91c101a624fc3f78357140d07be0428a8f011a28d453c802b1516156452d821f027616b439188f50f46427c5f2840d16da3154347893f041a281a015ca79099e087c09d85ad011a28d40428a8f0e4623d43d1909f17ca103450f85210c2e07bc22c802b14b62db462a82090d1e0834503855d070641ba015c085151e29e426789ed043e04ec2d6872311ea1e8c84f88fd17c2251424282fd15c21be401541ef8c2e0214547867514f2133c4f6821f027616b439188f50f46427c47e8be111f6231c206894516e6115c0f782fd15c200ae3ca81ff005648620f7c085151e1c8c47a8be516da31540f7868e899f023481f8a34881b087c1e68085011a28d4547813b128a1c8c62e8dad11ea16e42db86d317ca2fb42ed821d15ae45c44148ab90656266c8e0833f0c85087e54885f3043e29e473187a9036a10342a944c98de6396a206c08d146a1d9c0428a8f0276156452d86330e4623d447d88ff17ca2e1c5b38789080e100c18a83b50e1e1c2c3b084f70ce61a2434a859d1512281c75484312199087e731813b010a2a3c0468a350e4623d45c388ff0f12407c5f288fb0ece17bc4a28795043e1d0439e8a49151a1bcc545893f140e1cb43578a890f4a323c2ed421f810a2a3c3918a1f0e82087a046c085151e04ec2f9872311e62b440468a910e821cf45248a8d065a357c37986f7209a08f454587a9219e441c30c8a88811b0214547813b0e4623fc3c488f315a223d43d185210be6251484f837f079e02342a485ef19261cbc2fc8305210102360428a8f0276148439188f50f4623fc3c4909f06fe0f3c2f9894503fe16b42ed86ff113a20242f8808d08190dfe201875108021d4c83484cf111507f650f833b14921d0454889451396182209dc37f1512153c51a813b140e2fd450f8085151e0cec524874115220f342f989450e461d7c62e413b86fe2a242a78a35010a2a3c09d8a5b14d61a1c2648a1f09aa27b439388f511fa1e8c5f08733152207f41e892050ea51cce35785538e7a4d3c54544d58aee0e1460241fd810a2a3c09d8a5b0d0e1c8447d8b6711ea1e8c2a78a350992287c1bf8a6b0be6251426a87530e9e0ed41e7848713da01340fe872b00de214443a84fd087107f634384d709b607f226ac085151e04ec52d86870e4223d43d1854f146a29ac2f989450aa61d441da83cf168e121c26a84d903fa27b22a9c6870e421d343af44c9810a2a3c09d8a5b0d0e251419d872114922f643a088cb1521109e4d5866286ff0dfc524813b14b602145478681099218ac21344c986fe1324524437f8276296c0428a8f0d02153c51a8a6b0be6251419d8a1f0e4223d447e88ff17ca2f843c4855306fe0ed41de83b9090e2a447c389ed0e661a9c2ed842f19361cf4362899d15191cce2f781b5037629e48af81408d4f22a472d437f8d021c8447f878911ea20b45f28403080206d444582ff0f2a1ea43e8880703b61a9c1bf85db1d3e41a416891110c810dfe17f837e8d4f1a0439088fb16ce23d45f2845b0632245437f85838c32328a2a9c54f146a0cec50f8a6b02760eec20181cb03a627b42bb8385027e016c67d454f810a2a3c53585f30a9e2a443a08a490676287c61d858316d1153e0428a8f0276296c53589450e66182447a88fb11e62f648258be50f462d9c56888cb143e1a9c2a7874f0d8a154c340867b0ec62a2473a8a8a8aa729ac39985530c1223d43d1904b17ca23ec5b388f315a225145ec88cb143e1a9c2a7874f079e0ed42138363010a2514315877901f2020c26689c11c6e275a3bcc35f06b608c48f1454f879e0ed453590d10276296c2f989450e9a2d1c26a84cd09b2020c07c8fe106be29e410487630c8e1234544845908be153c545836d0d12308a3b1c085151e1a043608a890462281a353c5f3128a1a9c3afc8f511fe1d8c3d1878920d21d422a9c085151e04ec52d8a6b0be62514524855306760cb41de8a1f0ebe1c8447a87630f4620b4730475f810a2a3c33986810d822a245038bd31f851cce3af83bd0e6629223afc75f059e021454785f3128a1c8c3b1c8f520961e8c93187c48e67021454783630276296c3998a6a8ebf021454783630276296c53585530d4e1cce1da83cd143e1ccc5448681084f1d14213473380fa248c119861519d1) (ReplayFast.packedGroup 6 0xec92d80250042011400980a5058a464c04582470cf2122c4108c14804b1d140228013005200ec2f040178042005c3a29419002602942b1881d0159005e01d81fd004a050c2b48017103a286a010cbf9004100963a38045067500860a18021005209da010c021004a11140448d1704a2151a044c563004211142a18981192a42da010c03b058a02246ad8021262a04cc587812d013e120488f40218112356c2b1803b058a00848318b0f283e04b2010c08902aa08a492982bb004200ec162825104da0ecc17b8dfe82ab05542b18083089a0ddc7c9415581121d04009803b058a356c010856313022c3ca0f812d21c2507445983b3040602b43628dfe815b00ec16285630e8a022c40c91f2811300842b1803b0e8a0b1458791811b5e02242a18541015a01f40d5941d01420b1c1fd83b2815b2c3c8c0837101063d9c58791810e8e4a8c16280ad0d3a337a056c56328321a945be84c48043066c3a38021161d00ee01d80ad078a1a2c16281550ac604745bf43c5878a0f5e3a38022878b0f14022801309260f5c01d82c50116123c2f2840c8927163c022801307ae0f1401d82c5011626442d0840d929228844dd8a0887af322c05643c58e8203ee0bf8012807701140aa8ddf015a322c05686990ac603ec4e08c2f0e8e32fc4c2803b088a4ed41e2825722d10f16077816c82ab02b46458154877317946e340ad83fa1d1c0118f910e8e1a44056437f88521e621bec20522ce0eca1bbc4ef11a90dc62b18cc6858b1d1c16281428337066c0cf8d4a86af179494242c58e8a0d5c16292850593179401142c586ae1d2c1648007058a1a2c3a289c106ee2f341b88bd71906410456782630dce3bcc0bb82f085931d141ab8d470e96001c16483718d220b145b083f307e20dc466d803a85931a4461282c516c212d45eb866904c605dc164845101020df2164c2c51ca62b8c164837d96b20bc21abc745058a322c0198d3f23e50b1602280130e8e0b1419d8569069700a43b48b2517e200cc50d433b80260b6e01488ae858b1d1c02280130052233215ac20b0ee109de3a388ae83fb00a40a141dd805a00bc1a6414f816a294a08bc37d21823d92011c02303f9030e061879e810b0f2c63f8f9f022d00fe0918e390aba11ec8a98e1b070235cc0a78c1f02ee252a015c5270511008e0158a870bd200fc4f6827700460774548402380562a1c0ec8085151e25143918c63004623f447f83cf11561e2420382ff0513253c8528c2683bb00ac54381d9010a2a3c19c874b0e4623f447f8be111561e24203840305fe270c16d8807106a21c41eb806b032206542fe907b09f500fe13b8a490e8200fa024c0bd0091041e3d9879506960c141b6403f810a2a3c19c802b150e2514548810714d650143918073004616b42f4904b007e1d4c1e78288820f0214547802b150e2a4408382771492251407b916f1daa16742758ebb23fe08741048a070d82077448f88f511f60f3c3d18bb51d42253c00f8dcc851326cc4eb403f952200aca02803f0ea509de15a8085151e00ac543833b143e0a24548894504ee29ac39188f511e623f447f85e9170e20b456888ab0f12179c162835713da00f451a838506fe075c1e284cd05a210041dc86a70bb50b4644583fd179e1bfc1688f3c878b0e14001913522550dfe20184070bfa0ed41dc83bb13860d6c2ed80cf09a614ca1abc02b150e25140ec8c99080e17f41dc83bb062a270c27b85db09f21b8c52d869f0e190b160428a8f00562a1c13b872311fe1e2447e88ab056a17a447a8a6b128a2a2416281d91932101c1dc83bb05fe270c2ed88070866429418d86831b1d0b16544802b010a2a3c543872311e637242f38ad10bd223d419d8a1f05122a444f6803d146a048c04982c5070a1324545830d84c6258c5d580e8858b024c11e8123010a2a3c8a08a8b18322dca01ec32d007a00343cf4277856a0a245488085151e00ac543833b143e148439188fd11fe17a445587890bce37241628a89061a27b413b916d047e281a186c02b010a2a3c5438dc911fe1e2447e88ab128a076464c84070bfa0ee41dd82ff13861e642ed8493249a37f2162c02b150e0cec50f8945012a341c8b78a5b13da07643ad840709260bfc3cc42b5810a2a3c0158a8718220eec1dc859d0676287c4a28dc90bce17a42fb872311ea23ec47e88ff17ca2d9c5f08789080e0bfc4e187990f2e1eac40385db104e2d1426e84d914d645bc4f6841b056a2a248818a8b1a66296c3409059208e186c23442b59a0e4ab452d4289810a2a3c0158a87043f0ef463140518e2a18d48e0403f826a0214547802b14d625146238723079e0f4447a8b870f461d3c368872b0f5e00fc29592970a6500fe50f8135010a2a3c0158a870e4623d43d1874f00a2281c1c783cf128a0f44368806f10ea1cac3d785db11fa22ac5c3874b084210c42158a5b1fee015435681cb043e07b400680e11e7e15bc01f846d0959087e3d1874f0da220a4807899f18a101461e7894507a21b4403788750e561e440428a8f00562a1c39188fd115623ec5da88f5170e2f943418051041a1a3a028cea91fee01441fe8288843b03dc8f641ff86561dd20f7c6cf078a36b209dc22b20a5041e01588328167365448a408d8f2e0cd43ba402b8056281c10f81ef0a9207fc09d402b811a28d40428a8f043e))) (q (q (ReplayFast.packedGroup 6 0x24f44a0867518e1049e25d8598822f009c6808feb0a8503ee0038aaf14aa2a8c6f68a128087001c02140e7800e2a645578a53222a27da06dd08d1b0e292a01dc03b22dd032e30d861d021d02d63569394815f001c5578aab1542432c92440ad814a36b204bc4212175022e07380cc808b14ac29680db133500ee76a84eb043a2c248b68ebb21d900ce50b8a5518ba053a014c32d1f9d00967a786c2802f02544a94013944e246c5074007802e02d40128033001600cc02280130052005c05a8025012e00ec50d80c5107a4f0c0ea85e7000e3c2c2b880ca807700ec9fe8017008a004c5b5815e8077005c0228013004a025c056803b050202bc04582cb02be158ca16830f18d902be01980131816158c003403b8066009401d40ad812e05441644025812e03ec0568393008a360400981330052054401185e314d24cdc01240ad822e02b407d8033008a1534009815105b502b60228013006603ec09680ad0672025c0228d5b024e02ba056c14902aa03ec00b80b502a201142bc8013123202941c3808b015a0cb48698ec082bf00cc00341558e86052616480968267011400980fb026602b4453802482872d7c09bc743004504ce07d8033072204b60128006815f004c0148033002e390204bc0af012e00cc0968a091292005c05a8045002600a41de8a6d022e04cc54a802500160e1c0458d5b21e60cb4484942d15260c642018907039a1b444c54133802e00cc0968117015e025c504813501f649f451083970d2201140098017016a0ef46128133102e246c1a38b1b1526033c10490cf1be224041318afc82671a4400b80b5008a004c0148a6d077a20bc48583a71592313415686b90d8a167454b84e11ca503ee02280fa815b00cc05640af806602bc096813311820092099c033008a1a440098b61005229b2096c045025a00cc08b80130052229c536412d828600cc1c58117002e00a45b58a6c822f00cc057c045015b001c0094097808a00cc4f78013005229b40578097152a00ec9b180ad026502be01989ef002600a41408a6c812f00cc4f78013005229b432c8017012e20849e38e3b000d02b64e7857d0066005c0af80f7194a016c45690ed0949025e01989ef005229b42be8017016a0314510839302be1cdc354805a804b016c0198017016a01140098029012e1a740568a9514e228344a88b61015e022c012832d0b3a50b44c38f39144a12cc4f940af805229c42b18033002e02d47708c17144a46fc062883c815b011400980af012e1a7400b80b516c200cc056800a815f00a42a48033002e02d45368a0302a2295c6c68bb7121624443df88230f123d440458ee113d201340e78472812f0114009802900b600cc00b80b5012e29b4501815114e2295c5378d8d176e242c3df88171046246c7a88a1b0116068c1c3811713d2040c71e4097808a004c02d8033012e12cc0578a9513e6076400b80b51e723d0441f859d0f7e34aa057c04500b600cc04b84b3002e02d4009812d16c202bc41e86f323721d0c0118e4f0bca252450489ef24c20ef42f6898b223e13347bb8ae2815f1e8c01992e3002e02d400981370d661d0c0118e4f015e005c05a861709161b443d1858917ca2d54011882d00664a8437c83bd002a16742d588011ca6176c210864305a61e540b283aa826f02948c9848b239d04b604b8033015b0e1c056808a812f00cc01dc017243900ce0a18029006600ec0968a1b02fe050c01481510046025c474412d8286005c05a84df107a208401d8029006624f45668b71011627a47968993026e31aa01dc143005200cc01d8a1b095204b474d89e8825b050c0148033002e02d4501803b1436137c41e934b14ae0ef420083170806221c19384a9127a25c45938a6912d2263c3cb820b01a204dc7d18774807700cc0a18029140600ec2bf89e90ad2005c05a83bd127a05fc5a6834b02a229c4537808b00464a4c12392611046241c41f86d10bda262a01dc14302fe00cc0a1802914d205442f580228067005c05a81430aea322c5ce876911d61cc439a8ff10ce600cc69f8393011600ec096882110462f943d1883f25b6008c8c1920b0bd617b42c48617140a250452c89eb19420ef44c5412d802e02d4045832d12ea3cb4743895a806715d43b487310286322c0198017025a4b6c900412d8ad22df45ce8769174a00ec04588a5218d00ee3b48ba521e2322c00b80b5028615a41b1832d1d8200943d1859d007502b600b80b506c602b4099800a815b005c05a832d0ac63b043d183631772167402280130077005c0f340258ac615040a48bb88043080c1744017804a005c3a2802101123af200bc0450026008400b803b0e8a0b14045857500661da4474934b250249143798a27141e2ff43fa4021802e00ec53f80210e8a0b140458045002602b42ba80330ed223a45128ff110ca28345fe928113e604342f580230b7e1f0496a40ad8076005c8ca4021828600a401d80170e8a17848cd8b9d000d005e01d87450042466c3a2803b002e19cc5be9285011317941eb4017802e1d1401d925b058a022c0448aa50dee0114010843d16ba004c0128563014a464c2458821107a3b048858cdd06622c3c88f810306da02b457a890d0e9e16746a58e531fca03e486e90df136a111c11d83f71ffe020a056c6410c7e09c42039023036a0dfa044c0170e8a) (ReplayFast.packedGroup 6 0x173c2e890d1072e08bc35e8e3b0abe348c43585430d871a245eb45438902306c8d18543046642da35ec22f000e1a2e68791a91be1162e2c5859b010501d66cc91a905e6420c11a402980520f5c01480750d151ae606f8fa680eb01d40e785a5058a029428782c70d8a001c68784210d522be484f83d1121632ac43e818b0a611aa637b86fc8d3302ec298456382e2124a20ec41d1cd900a601481ab029e0b142b18397043a18ac062883d0c6b087413682c711961bcc40b86fa8ac715f40a7802903560edc0208075039e0b1428785630336187c314456380ea073c287814f005206ac1db8041058a158c314c8051e01158e0a7802903560edc1368041058a0f1435e8b7b074e08249e6882e80870b6c0e7850f029e0edc136817f078a2c1a014c26d029e010403a81cf0bc60b143628029072e05fc1e287670afa143c4028849100620bc41088b510f23dfc1da87610b3a248408782db0086357c11e856304120bb472b820b0a121a4c38945638a1e0d7c0678531167e0e6a087c1cf064208b43f2835f073a3342014c2c50d8a18d41628629045608cc136814f00ea073c2f185f3058a0b1c357821d0d9e1b341de8699021e082c6bc8083030603b437f87d3158e079c28680290206043494f80cd195616940ba410f858a01d40e7814f008208c42f186af0d3208741de86cd0d9e0b6c115826d058e158c074810f03ce4a8c7a2410f8a1a00a408180cd02c235d4417882d10fa208c745883d2216407c08746998d8a1aa2014c6b50051158e24286c51a1e10842f182310d5e087434482db0466053c03a81cf04da0b1416381a3009a1a642058443184a020c0f381830a1a04342b18af90052189c3b646998d5e0bdc9648d0f23de30a40cfc5c3092501d613685e3058a0b1c3628521033e082c35c86bb043a1a6419c800713821a2473a81b10d3a3f6c98c822b05b6009c0c180b7015211cc898897b03ce3aec0d187af021a010402680e500e91a6616286c50bc61ae435d821d0d3206aa360c4211a1d1a661368325058e1b1434c89688d77326c3a0857d0b1e3d8c1aa8b7b0c511ae60cf85e30d8a0e5c1e285dd8afa326c2e7858f09d614f22c7c55f0d3513ae3a085cf0ece150406784eb167a000a275c14f076a09b40d58d670be2177422888130a2a10645688be303cd067e2f1819f03020e5a0cfc22f0bc5022e76a84450aca3b547f284eb0b1e48340cf822b01151ac61ad835f04620bda354c6891ac2193a353c9d503451a963508d58840739d4344938904064d74041816f07651a76222864e8d3717ac0f34699841218d2348cf390d1f0f5c0a7468d809a3fda345c741043918d673a862882fb05f406646338b420f5a2f1c5e3061e0872314c6f30335178e21e85e30d8a1d2c128817f000e39bc3448709185e38721f8c6f70bd21e621bcccbf07e2099417483788c2706ac16386130dee074470c85da8c2717a445446098a420b240d183fb020633b22fecd7722821a5412e91b102564d748a88128861b0e140498123061917e6287857c8be306ac850826c83a3075c0e889d88aa70e9c1d784b90aa5178e315830f072d154e0b28798899f179416444958aa627e2117c22f099e1f6a117c22f092a1b9c5e345df8a1e3f9c84545dd864e24ca2e5c6812775172634a825d19b50c4604983111c19171e0f1859b0c1915ee33c857a8af31a242bc445f8e2e1aea149c45f0525171628788808b1f163c2ee45c38b1e1d222e0c58f0bbd132e2c784ca80471c14011417d82fa008a0bac175004516fe2e380228b63172c011417182e2008a0bdc17b004516b62e480228b371714011458d8b86008a2c5c5c1004515fe2df8022897f12fc011457d8e7e008a065c717019515ee008896c86cb2c5c1b245798db2184a1ffc3b707fd127e287849e8aeb2f0c4e345718062269a2b7c0a111a105560aa814e8ad3163c2d845638a261d922a9cf110439153e2b2811c8a9b10649fc45478d8e400a28fd381043913ee32f885a825b04b416344f98ae61fda277c6a12769096e016825a885300c421444e18062266a26fc02f12fd13668e681e685731a4c15c42bf813a0afa173c56105cd134e1c193ea899f15ec75744c98d1a3442262c573164112ae34684aa897719cc9c844b598620b1a259c5d70c5112b6242926e89534ebc16444a59b7a0872154c8f9058d026e20c809a812301542c0809104ba015415444938b36008a154c69b177a0aa4467448f8e8a285a245cd1f089615ec4c0892281174a8c045430b86160e02003c0071e2911ce003877886a7001c1a9443d800e4642206c00720290106003804087f7001c2c643f7800e1e0210dc00704350f160038dd4873f001c59d439d800e4f6a1cdc00727710e660038daa872f001c9be4393800e2b021c8c007257d0e2e0038e8486e7001c1b94387800e432a1bfc00721350dde00391ae86e3001c674434b800e26a219dc0070a3d0c3e003881485ef001c1ce42e9800e0e7a16dc00714210b260038a98858f001c4ac42c5800e2aaa140c007073509de003839884db001c51f4251800e1daa10ec007155d082e0038a6483fb001c2c541e7800e2a0a0e7c00714e906ae0038a288347001c4fb419b800e2a9a0bfc0071541057e00386b082ab293c5b98a4c82a3001c54c81498bca04da099c745029d04b6018894d12a2)) (q (ReplayFast.packedGroup 6 0xbdc146829b0cda1c8c4798ad10bd6490446c458f84d60ace56284ad22de163c3a0857d0bca25245498a9714ba292c51b86190d020cb43908ab911ea17b42cb86f7105a0ebc3cb82b30a35163e25687410dc615f469886b101f23f6c33986890e4e23cc56885e5278d0a6607b829887bb000c1ee86ed089a2f6c2a245238a46020a256c30f095a1d9c2be82f50006163c59e42f58ece326c00b86eb12061ba407c817906be1c1c17a458d83ce15362f5857c895b1cf425683c5061e173c3b3857d0b1e3f3430589030a121772256c73d058a1b8c35d830e87c719cc5e684ac8533111c5e2415f8e121c3c14c815e86970f8c684431d813e437a153c1cf0a1e1acc00381cf0d660f140bf80290cb215641ce831d05b60d2c34a91fd03460164295887f15ea191410482a7070606ac19383b701ba3e9a18ec39d0416073c359817f00520c72021c6b3005216742c685cf039e143c379819b0a9a05fc02186950d260b6c105839d063b31042b640438d66153402186f30336248437587670ba60c7416d83210e15174e49086eb0ece1c2218ec9210dd6173c2ce85090a02132c18e81e68a9b1bcc0cd858d0b9e248437587671a1e195404d85ff0aaa1a6a021c6f30336248437585cf0ece010c3448d0f0caa043e04d866680871d0402086f3033616342e781cf0a1e2484375859d0ece1acc014817f078a200c45a8879008606ac1f1810f05b615b4105869325f1010e0e7850f0d660f140bf826d0052153437587670e160c84021454d8ce61a5457582da89ef4a0c1d48a46899700a4162820b02fe073c1ce8b970ad90a8e2d292b50b890a8615082a30d5a016223fc2b3075d11f629a8abb19410f862b593e2872f17ac0f3819f8ad6067c57243618c7e191c30e82df09bd070e7fe80f50151067e2b59000829b15fc6d84099a2324ccc1bd4075a07e08bc2af8fe110d63be42aa8fd1090214043064029800e01d41cb819f06c21a2417680810d8a178c01481b70132053404f86891a1e153420c886b08fe1424386414d8d8a178c014809900ea0e5c344819f036e0d8498c821d029a0274010809f1a1e35040d582090386053c2e18b1b0926204c0b08b3111ed0f7e01181770b850d860cf86c50bc600a403a81c1072d070e1eb83f3076617ac0e1855d03cd0d3e04d8d0e846f027c095855d0a9a183a0e0c689036e027404f893f06461c2c38685090c0e21ac34541b7927e0adc00d850122921c320cfc07526b60e5a0a6c075072e1b140a68e7482a71a246f882b70f0a3e220a6c075072e00a404c85e30d8a1a246878153185e1b0c095886b0aba05342a641539a1e0bcc34480b1013e35040a984430832020c841866d033a223c75d819e82a70bcc68780b101421a240a98d791986020c44c8fa082a7027ca08844f008e05368ed8b5907260d3c1bd40b18d1224fc6f882b70f0a46a423c913281431a2411789c10d3a39d41798cc3010602a4a08866919ce3e8412e8323003614043864075805202642f186c50ece1d8405080b1039e05340e0807500060f8c06385071382054c0db83510a8a46a415282370ea90a967a1801a846f1a5404e91e4836f0d746aa861082a70f8c1a791390d2a32d40db823680eb178c36280b1039e15f401480990ece1d840508741029a079c28a814f076a054c3448b7b045e01d4687415383560c9c0a982c48383178c36280b1039e15f401480990ece1d840508741029a079c28a814f058a0ed45e080f706aa06ac5bd832702a70f14314414d8abe3b5c435801b0d8609948a880a6816317e404c86c50bc61d9c3b080290cb202c41ef82f307c60bbc0a78b7b035605fc1e28dd305b60d2c3f2869505460a941c480588163148436280990bc61d9c3b082c500520ed40a685090a0e082c1f08003029e06ac193893f05b63dcc0bf868916f6343c44780b0829b1b142f187670e1e1b142f1876701321d840508029029a0c7c00d8611037e0704630414d8d8a178c3b380990ec200a4191809d229e0994308860b228a054c0a640a181421404387870905de1a5419140998052178c36284f70a021b3c3b385cf0b1a24842e985d5000e1af404c870f02fe082c19082ef05da0b6c34d81cf0a1e367423e84cb22a240fc2ae81a31dbe0dd400c836103551b3e2f184f70a0200a43628397000e1af60508689277a1c3460e83228d6b0e1498946558d1234e473a460199de259a2a1c08100fa170227bc54309ee1954300821d03ce073c2ce85e30bd6162c35a8bb70d1d1ad616285eb0a1a24141eb814f0d6a001c9468689263206aa300c1e70c02178a32ac4f703ce178c1cb86018bd6163227bc5430052178c3628601072e001c18ec1cf0b1a143c490876702fe16742ac820b073a40fc32a81a3003614ac18e887f0e1e1c2c5b384f70ce61a5473b82da8cab04ac2ac820b039e167481f886b0aba068c2ff84590a5621fc5b3865505b60c8442c46558d0a3d1a300c5430052178c36286010d7a195434485591a1e30946144655803604ac49087670dba195438785ff10d51956176918f0ca91af6014809d0d79180601486010d791b36301870a8c03001c01481af0a86178c362821d058a0b1c30081831ba1180634486010b161cec2e046018d7a04ac435855d0c0217fc2b380070d1211ec3898c2905da195a35ec6c3000d150e01485e30d8a) (ReplayFast.packedGroup 6 0x53c1638b7b0d5e08240d58caf10262cc494681651aea189c312816705610e8e0fc800703f2000c3a0814f008215340f3857d078a0b140e7850f02fe00a41368ac7041636dc339830121c907e639e81f884fb2b4405985ed0df20da41b387970492198432f865d0c9a0d92059cad10bda02ca0fcc3a3246e1364371827d074615f43a08549000613ac0fc872289ef1b7494041f991ea07e45f686a10ca2471471291f289d71364371827d074615f43a08549000634c40fc87210ce612ce377913883f323d447984b315a21c5c2f6836906ce36548e28b5d007a07e43cb92cf020a18943ba44d9874648dc1d191930e82000c2be84cd8e4612ce47a85e10a1e4af48e243a38e8209f41d18b7b0d5e0824165872311ea23cc5f6847f142a3194516447f95a233cc1b343a38afa000c23f82cb07463b5c51c8a31147a28bc30c8d6a87471c8c76b83a288ff15f40018ac708fe28e45188a3d145a28bc28786190d022db468c85cb0e3e08242c980cf11ea0d7c5f2882d076a2f2462a447f8e460e8e32c88f511e623fc4168ad10f1217b423f871727a60da46ca86730746245430c86bf14de293452f8eb50aa511fe23f850f10920cb45288a43149a24d437b84310d023ad45b6879923323a7c37f447f905a29cc52286f7065a1e5c424864d0b2e11fa256cd671af9120e7d28a2284fb1cf425684830e82000c39188f511e62fb441685e1238a12cc0c0827d23e512ce56887411a6238ac2be44ad89061d04344857d0e4623cc56885eb1466383c9e944a989b229f213ec3b704f9120e001857d0e82120c0c044898bd629fa241c4830d2a17ac5348a7d14662a045238a050a1e13fa241c669047a17ac5348e951466291c28790e488a30154607441991ea2fb4416827c881b076c85543dd880e41dc20143a99d022e2c80f424d83ee09321aac32b203e13821a5cfc903450c7e5f28b87109213d458a430f8be61ea217ac5a70316314216bc50f1be90ace24480b2851b1c5c192832f20b2276a0ffc5a72209028621180e48007000c050830e8007000c2be80a10e7a0d5a072c32903fd000e05080e516f6082400187410afa3c945d08c648007000c0508f1682cb059447b423f863e4b7a072c0a1061e000c05080e50e8208fc146857c85371164098428d8bca34cc93e8a931496288454a86750c2e1c8447a882d1092165c47b426b9dae289211fc0a104d503962be80e50142133a110d1fd0345039600180a10e8215f42f2894924fa2a4c5258a21014e0edc39088f511fe20b43c483a9250e100c0b3859711161fbc6ed40a795261a0452e40a18142029c81f85cf0142157c053886b05ae1d9c7e8860e81431cf405380e50dc6326c050857d030317ac92240e58b1a15f4001872311e623d441687410e7a34742f58a471d2a0edc946859709ed029e0c080a70aee173c39e857d01ca0b142f581e704f6389c07a890319361aec1e284ea81cb029c2e7822104f603d44818c9b0e82000c1aa83b5019e15dc39e82cb01ca1b6c5bd8673160647ca072c0030e82173c13d80f51206326c6b38e2708a2039420c8a23142a286450b87730d02040c3908ad31e59088605380030afa15dc2e78d1d0a8203963a0800305961d9c06780f51206326c1da8d4f160619cc38540a78b9e355c39e8741014e03942c640a78ece173c00182d70abe2cf405386e30ec2069c661860b108a2dec2808d6e814f157c2e7853d0ece474c05340e580060b2c39188f511e62fb456891df0afa17ac22985ed143a28cc5408a4720f231d46548e31076e1e5c08285fb0ee9005e19a87708007005c00185d7044245bc072826a844315f407280170006088425983b88443005c2be873d01ca12b400185d707ba1c8c26683b511fa23fc5f0878923f2100420192cd0bda17944f78a9314ba270c0e986810c324f042ed417991ea23f447f882d17c21e248fc8401080606d417f87a903b2075c16889e481cb005c00183b5095a1d9c37485070e4623fc3c48401062a1c3a00bc73d002e03940bc857d1dae0d5a0bcc26b01cb173c00b85731ad2380204ac7190b31005e39e8017012a249c2d685cf095a039409a80f7090e0d2c1dc85490e8217945498a371412292c11f8f9a81cb005c2e784ad012a249c07292c505b21c9c47e8be123f20b3c2d6817906be08243a088ff0f1223d45f282d90bca2a5c4f78a931412292c15986190bda32c426d898b07761fe20bcc0170b9e16b406783b901ca005c2e784ad012a249c96282d90e4e0a6c2d640e5802e025449380e506be089c0bc40e5802e173c2d680e5124e14dc1ab80590aaa11ec013822706e21a54110417986be08b420640e5802e173c1dc85ac802f1cf42568723002e1d042be8179095a0a3417a86e301ca19cc3278ff51fb6194434e8539045605b436185e5095103962be84ad002e0a340bc82f50bda1b8c24383390a420a6c06788891ebe151432584451fb605b405b81830d8603943d585e50f2a2a5c37a8a9485eb120c39382f5090719cc16c83e3a70e2f341f18a6085eb121c14d80cf0a8a0d7c21082090bca0ace54b918915250a6e2f688fd17c223ec5b385e51eaa2a5c4f792850dee24fc504848318d20072146c57d077205e617a80178b1e05e43b3801682f30acc2c791dd0e8215f42568c9b12061ba437580f902f20d6c2a2835f0832))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6946ed458d81ba18ea24dc17f039e0e7424d457d8ae612c2188c7970a361ea2134c31104d2024a02eca9f14c6017463d457b949a291462a8a42846f152411b45539cba278a2a6c7970f321dd437f85a31dd114e64f089fb206a286229bc1950b79141e50d850d143913fe18f88f489ef143c6d144f58cf6295a08ac7b5022a31d2275c6210cca21221a4c25b069201463178050850f085c1e48cf0824f0e0c7cc40098a1e2e1c295842b0a5a2d0c16b884710920cb400487cb10da0a1c09344b58f720452106c1df0c2e19d439188f517ca45c410687970fb2039410b893685531e543d5872311ea2e1c5f282a90cea185c3ee85db215a493494b43fb83ae0eec201420d8c2e19d439188f522e22ae4420879883a317a40e8403f8af608345b640098e3240ec0044013a09a1ea2001c73d07f615f401f86e30026000c7c884b50b3e1c8c28788f5170e14ac3608356896b1c8c009874114962a5c2be8003007e12d47c8850f0dc623d45c38bed06ae17b41dc8b7b0d12343c454820908422f343348e6f184a1eac632852b0a5e282411e826314ba02dc2d38b3501c112d62be803f00261d041ab85e5146e292c256c32d0e4611fc479403f807e0fee2be8013099d08860d582c900163adc110439b835609b40e7850d03ce144c38c817f059217a41fd81351dae0e6c256820f0c8a22d4568879e895b0b1c42083f087f7073c30483fb0f76040c5688c7488cf3b5c8fe820b0ada0b6a21dcbed170e335c06e8c5e87cf1b2c63b8640812b2f9404a8ba3170e18648b8882910920cac270852f067e46221a5c5130a2223ec46388f517ca176c051885510522c542bd42e5906e100a153c6190d96084c320403f802615f41ab857d0bca004c0018a970bca29b42878a930c3217ac53d85ed0dee22a43bf87970f5621c442e803f146e0a9c1929024807f2a4c53682e5007e1c7a172ca930d06029c8ad8a08807f23d45c382d711fe1e245f2850f0c32252426c81f91496176c01f85a710a627ba153c65914da2524391850f0c3223d447d88fd11fe2f945c38849241e3a5c5b38789001210ac25b87cf08ce1a0475a8b6d087646640fc807909bd074604781d1101a0f72060c0930246030204acc8f012908de47a88f315a23cb401e8103026a0fea0fcc6cb1d3e19020efd29d2441054e018802d005e3ed44964043896a24b2009c73d0026001c0098741029e0b140218003039e07e43b3857d0a1e0a9c19c84ad05ca0d2c0bf86e316f6343c0a9876105e608dc0ef83e68697156410583b7064e13ac21882db23fa0d2a172c0130d350a9e3a0857d0026053c16280290006073c16381f90be606ac357817f127e0b6c27a8559061a0a9c105839b0346169c2d186850ada22f445f83a500f221cc37f84b9055e084c18c82e489eb004c2c644eb8c32374a24fc9371129104619383b71f0a31920e0c0dd1f3e265c65940138e7a004a0d2cc8f17463a0c41485da83030cac27084f50c85011610a850f0c321c9430288f506520cac5f28b871746190c01b84e080271d9c00986e30afa07e40228741000606940c081c10e4619cc47f8789082247cc959870a8823293c33d86dd14850706287871f11ea23fc5c38bed105a1e245a191c523e613dc1938ddb11ee41cc2c98410830306940fc8013008a1d0437187671a6215f40e086730e3e23d447d88ff170e2ed43c48b430bda060481f91c509ee496c75a849f0de61be44fa8799009a12e48a6898a893f2a944f986f7009a1e6424f84b3a29a1bfa0e0c6e3096506960fc8013008a000c2f040458d121d9c3718d0f0afa000c3a086af16f60824022850f08421c8c47a8b870a5616743b082f3038101165228a1b064e0edc89183150e15004e3a0857d002607e43b380030bc2060402293ad207e14242b3886b0349011628791930e3e2ae447a88ff17ca2e1c3c4878b0bda40fc2758a9f14a22a944fa90ad077e0ccc19a86f9008a169c99f44eb8de61c7c47a8be50f162a7426c8a4e856329f433a8a7e812b2e8c2ed40378a1e169c904401383f2000c3a0857d012a00dc2ac85f30562143c49f82d90e4e23d447d88f3105a2d9c0098a9f149a288c1db83271bb60e8e35f83a680272fb428784eb0026186437b928d074513ae9d28a5086eb0edc62542b1927a29cc5378a451436295c30c86810e4223d437b8bed105a376c63288f7041e1e6a01bc1f9012a15642be8741000624fc18685490cb217cc2f6803705b21c942f688fd17c247e447d8b67176a23d45f282b106ea1bdc454879710e22d1426c8a0b14be27c475a84fd1d4d136628787250bda23d45c382d705b90dd650789f5122a298c0268f5685bb1c944798d1511fe1e2447a8be50c321bdc4548ab90f2e1e6419a8775097210ac2009199133a0b742ed42b194a229344ff8a4313ca22a464782b0806f0b6439288fb16ce17cc5398a57140627a437b801d08b215743388cb906ea00da04ac1f90afa3e2c00187410afa24fc03b85eb0a1e25045408e95140a291c254868311ea23ec4798be5108e21243d28d15191e0cd42f686f711521e5c2ed877502c6169c25b809487472f9416c850f1446289c76e89fb1432323c37e88490862172c3d58871233202f403c80e0856310c4438807883f31cf40fc826d058a0e8c0038003039e1d9c37180430afa143c3b083b50e82) (ReplayFast.packedGroup 6 0x1c7c47a8be50f161c7c47a87a31f662e1c7679171034a1c5438b861700be403c0e089f2834b1c7c47a87a31f662f9476792350bb620a455c832b09c24a245b740cb800625744fc900515522a1430b8ca70b1a23d45c38cf50bde10ac44a405d8006288c00c8483144a28ac49687210df223d43d1901d23e604dc845903d05c6427c07e4045834a1c7a00cc045039e06ac00c805d1dae0e7481f826d064a15ac1f780cb05b50fbe0018ed7041606ac0bf821d08be0fbc207c50f026d0fbe34283ef042a2e44234861d0c36103a234cf6f1cad117e001817f0356087416283871ee5103e12d86d11702017a1f7c2150da60f4c6a1405d80ba01142e781e6872b000c136821d058e26ea02ec003008a0f141628029039e079c28681ab02fe0874163801900ba0fbc16d893f07290fbe001820b078a0b1401481cf0a1a05fc10e86850ada2e4424d8af5067a430a02ec00303ce143410e82c700ba02441cac96f04d901760f382db00060854286821d0bde1bdc564890b1172205c7db8645217e10ac1fb404580060114028ca771436021c39188f5018a32b2022c051008a006402e8ed707320b6439288f5072a031404a80510032017476b804507320b6439288f5072a03145f68be51dae0e643a28a4323ea097ca0b439580062fb45c38be51546299c3b7917107290e6634a8d21033d0e560018a13244626547348b151d520fbc7dd84dd05c6096a151c5ef083d02563a28a4c80bb017402880451e1204da02ec003150a173c0224051800628ac4968045003204d439188f5001e04da022c01900a2017404a804484271c8c02181a5801e23d2022c0030ad62ab402280cb8d2a0472022c003154625742528a13034a01145dd405d80ba014404ac0a51ccd0176001805100322a145569393200a000c55185f300ba02543b78a670d0213fc4e2409580064efc52080918712024202ec003154625742528a1324461c9402290090c0a23d436486cb06522f945c38bed09e2190c2de8529032a3332028c72311ea2f940288a1d000628ac5138a23125a23d43d185ac80971a0452b40198006012c02e82c7043a06ac0e781a301ba025406580031dae082c0d5817f043a24fc3a282db029e006419383c30e2a335204ac00300ba0b1c0e781ab0346037410e8029012a032e4c9826c812b01740d181cf009615640d580dd0006087415183d7073d017600180cb00ba24f421b8a76810f000c1cc405d8006032c043805d154627c49a6906480bb012c02e8ed701960254109892513ce272c4e2421381ba1c8c47a8b8720fe04da04ac0031dae27e453380dd138a23d45c385c5026d017600180cb010e01744a68aa3153e28e405287231b5a23d447983d307aa1e8c56888971976238a02ec0cb010e012c10980a500861c8c6d688f507a60f545f28b870f462c342db85db158e117c02e89e70d020252109c0030be625745208aad272627e419280dd0b1a143c5638a670d02271447a8be5170e2fb46478ba31d2614dc9a240cb8006021c02585f31456288c50d8a150e4623d447d88f317ca2e1c5b38ad100a23b5c50c868115b6032c34a8669047a1d143e140cb943210c434089e1125a152432c89fb0a7201e422c887110e619c442a823d08d22cd4288821323321bfa028c051158e2862043c003009617cc2ac8087019624f45378a7714ae1c8c340836f91ea260c0628cad14e5032e2ac80cb127e0b6439288f50e8a000c1b78a4d018a2a8a1b7cbe506de03148fa89ff13ca290c842801886df000c4fc8a6706de284a065c0030ab2032c55180a506ab46cc6d640cb819602941aa89f5081e279a1aac0a50e4636b447a88fd07a60f545f28b870f462f8402e8897161a47e40e0c45f0bb5032e001895d155a27e453380dd0d0227140d288f514aa2e1c2e283d6810f000c02585590a9219642f98a2b1446286c4f08a190d0210c438f88f511f62f945c38b6715b624fc4fd853900f211644388cb910aa1574234840b025101460018a231456029476e8c548097000c1aa804b043a06ac0e781a303ce34a4136404b80060d54025859f00960d542b8800300960d541ca80430e4623d447987a317da2b446428fb3019603740e08325204e021c028910683831c8c47a87a3190a2fb45c3928b0381032e4f589e31926032c9df439580062a14520839513f1012e1aa89e1143a141c50a810d208a1c8c22c88f315a20014025823d06d9167e49e89e914ee29a44788a308ae327c453e8a39072b04341ca445f8e4623d45f68b8701ba00e4414852f08be167a1aac00306aa0b1c10e817f0356073c0d181e70e52053c2b885d38e8a00a22b8c0dd079a2b2474c890b06520cac43e881718b22efc4be85b909c10d56001872311fa2f645f091f906aa174c2b888cb14ed15c61aa85710ba507061e681c08ae31c8c47a8b8717da24fc2b888fd17c247e44e54571800615c455145d3943a173e2f5813686ab000c2e78355073329dc1e6839886ab1c8c47a87a30ba6000c39188f50f46175447f878917da2e1c542939313f2401467a884901ba3ebc4be83548bab000c55185d3814a2b222b8c00313f2488c67a80dd0ae1173e001872311fa2f848fc88f50f4628ac5118a27143628742d6c2fd0bde26ca2d1c00314563fbc50d459f8b1a163e8978329065613820d2c6190e4a23d45f28bed22e2)) (q (ReplayFast.packedGroup 6 0x4044435801b05f62452027c1950c82416416f87c48033013c00c8151000e000c0278019059208740d581cf0b5e3134485887d1e0a068c45c8151078a0b14014817f00a20e74295843d08ce0e6a028ced70879013e0018051000600640278aa323163174511404f8032013c043872311ea1e8c05180632056029a051c0030e4623ec5b388f517da2e1c5f2895d14ce1dbc54d868103be45c44e985cb1b9e0c7c38b861b2036096a031c72311ea2e1c5f687a31f66018c5f2815301b9018e38b8062810f000c515892d144228642d7872300e61a042188d1911ea23cc2f486d30da2247c38a87190a2614445c38ad116da14cc0c889bf0dfe028c512879913f6365449f8a14809f000c0278a77003229b450d808706a6168409b404f8006006402780d51546462c62e40d580321c8c47a8bed0f462e1c0278113022a3ecc06a91df00c6037433a902b15290456001872311ea2fb45c3895d15522a6c37c85e90419044e00c804f02261c8c47a8b871dae2d6c4e541138032037e76b80ae81bb093439140d580061c8c47a87a3190a3ecc5c387170e320ca4195811509c219d46a6852a80c71c5430e8062815f000c70140638c36017c1a4404f800628ac4968a21144601cc2d787230bd21b4c47a87a30ea60f442f389bf04d6287200cc04f02fe00640cd81cf0356018c105839d015e000c0cd86770c2e087416385f301aa144c28880dd01be083c3ba8113042e06942db872a82270f542dc8ffa81bf397c58a40dd800617cc163821d01aa14340f385110cee037429281a3043638e41368b790da61b4412d9171049220841b340d58cee185c18f92e90302200c7dc8f7b10c216dc45a86d301ae2c541078112815f000c33b8617039e1c6418f8861043a0b1c130800306560ca438c86770c2e073c10e82c70be6037c19f833d1aa635942db890b1f62044a031c063009e00640bf81cf015e000c0cd8617039e06ac10e82c701aa04b44c780030a1e152410e85f301ba14940d18c4d207e242c1368823209a092c3d4412d800606ac10e8803120a204c1c387510c720d1206ac003043a066c30b82c70716232a031c003009e00640cd817f039e02bc33c82db0ce6142430b81ab043a018c36983d3042e3ecc48588b9102e19141a6842101ba068c2c08d8280c7000c02781ab064a09b419583290e3200640cd817f039e02bc33c821d058e018c270838701aa40fc0d180dd0a5e220c43e877b12160d3431c875081ab000c163821d02fe073c06a806386521c640358c850b72037c096806281ab000c19583290e320b6c0bf81cf043a0b1c27080d504c32c7c29740d58006079c192826d0e32073c10e82c7019e03740d1858100aa09141c4815b08b2040c2a88867119502be0cd817f015e03520d2c513105213842ed8533171e48d206ac0030356087406a8003043a185c14d81ab031a0b1c1c381a50a2614443958775041e09841a2429b8b6e31120d2c617100a232a0c6c3d50b72037c5b2412d87aa16e4096852c815f000c0d5817f043a02bc06ac6d307a6085c20240af800605fc10e81ab0e320cac19482c7015e10ac21984e104b6232c2dc8cce815f000c0d58327029e1d14057406380c603520c0c3d50b721ae2096c88310fa1dec485834d0c7a1d5a08acbe5170e1e8c8b888491f6632140c0411380de176c43a876d09fa109422e848c819719d438f88f50f463ecc06587190bde044c4df404f809e29bc00c8a711436000c53b8675127a17cc1b7871e82270f5448f81931605032e33a871f11f6231c47986f911ea1e8c7d9882b17da2ae47d785ef064a0cac43489bf0aa204c408982151d7101762d2812d0089013e001805d009e2a8c39188f50f46031404a85d4816b16941eb40538412424a027c5f30032017402993ad016a013c38f8617275a23d45f2878b0349013e4a88a6108621c7c02788f50e2a187430d8be5170e1e8c2e58adb1f66096a05ac003275a17cc4ae8a670ede2aa430b804f8e3e2db447a88fb042a083c10b8be5170e0c7c5b3871913a620a4035878d10e2035489d81951cba013a029c05d0032014c05a80cb022a19d44a88436822b006402e8053016a032c00c818c8197000c55480030c2e19d44ae8549026a1c8447a88f322e22b4406588490a2621047a98a4119760452065c0030b020c9471c8a40816b017402985810a120064065818d0ce6442402a8245016a12c42358455173e1c8c276860d11fe1c341e681cb0f124e82126c8f5034b45c40d2418d8e4223d45ec8be50f16232a065c00300322aa430b8675150a4014029805d194e23d447d8be522e2212446385ef064a032c137829b0489032e001861712ba488c24f4053890a017400c80cb049a014c0c6867513e6254451d81c181ba264a0c6c4850382014e001895d13f22aa452080dd0cea185c653832511ea23f42c6884f17ca2e1c5f691711d2e2f8428885f51052085410b87750f1a014c0c6872b082a4164299424d849a070433a89f301ba1c8c47a8b87018a41fc1eb8a4e849b000c4fc800315520d8c2a4848507de1acc2078003194e23ec463867511ea45c45f68b8717ca185c06e895d0b1a42b4297832b085603943b888d70fce215ca048bff08ae09348048ccd05c61b5a1f7c003234d032e06581c10cea27cc53f87230a1a23d45c387a308762efc7d9858e8383) (ReplayFast.packedGroup 6 0x290210ec003043908fe0018a2a8437000c4fc4211800629da107c003155107de0018a9a83af000c533418780062a12098c00307d1038e00183ec81b3000c37840d180062a8a065c003142502fe0018a54812b000c30b81ab043a0b1c0a7832707861be42f48797011e1e643d78801012a032c3a8839f080a242c48282d3100a2cc41d68187017d032e1e183271cfa030a04ac003043a06ac0a783c3058e02540618751073e101448580d1042e22e42ba40c38da61a8a04ac3c3064e16d406c8b64802b000c5518d8715250036006801523361fac001800d1546288c0628094807312841b3400d819600540068a95144a1fac0018aa90f4603146268633149d00360658015003219d439088f517ca1e2c00186750e4223d43d18be50c2e00345158a21037a17a41b589be801b000c0fb8a9b0072003405740398cea1c8447f87890796075c201400d8cea1c8437c85e90f321eb447f878911ea2fb45f28521001a0f2410b8b1312fa3ef41958eed2155003633a87210df2185c2f487990f5a23d45f68be50a421bfc82c924d0186003407180388187000c4fc85490cea1c8447988fb118e1be430b87990f5a1e5c56888fd11ea14841078719017e141409880c318e904c60018a411c4604c2107c0030dfe2f944248325065603945208575085233ac26884590f9d028e37980a283ef19d406ac9cb0e41032e06a80cb002a07dc33a872111ea2f943c5826f036b19d439086f911ea407430b8be50f4606f447f8789041a06d482584af07b9083633a89bf07a242a448f41f781aa1fac00a8a25079a1e8c0628c97149e1d1455241bd8da61d4416f8640834b19d439088f503320f1c69741998f4616240bdc5ed137d0356001801515520fbc33a872111ea04dc00186b30df220b45f68a2b0bda023c40087450145032e0bd81a5033200549cf88f50f4644245f2878b11fe1e240628019037a032c06a855f03ed032e37c87a31f66083410a81f70aee367c4df80cb12e227aa065c617019508363d18fb3140a17bc62689bf0f2a41d42c241f797da1e8c5f2827e837b28340de8c4c834b06640d2848e83eb1bf42ed81df87a234ba0d2c17b002a442451287210df227ec47a8be5137a23fc3c4892d03321acc1d0825f2686412c4d1419982f600542f980190a420664052919322124e7c80488f51252260c5074199802a47ca0bdc003002a2aa430b939f0a3e23d45f28bed07de000c3598aa91426488c59c84db1456203c001895d02f62e344bb4191864e2d8a0bdc3c11cd5028e001841114a901ae5688d7e802b028c00a806a816f1a5412e80b70b9208fc00d4015802a24fc0a9c7230086272a056c137015904b62bf860d0332124c09b84f31a8214f2035c0a304de01ac00a80fb87ae01a205bc17b02560fcc87781c880db000c8f540698006257452a8327076e05ac943934308060bfc4e18807063601a403690731e4e0b42051c06b002a028c06e8e668147000c00a83d701f501ae001801500d6028c55180b710862a4a05bc01902263e2a051c723014601ac00a88f517b202da089c55f0d2a40043338c371a42451c6d78556816f2fb449f88cb005a428c49840a380d6005400c80a30e46000c47a88f311fa2b445f085eb150a02dc3408e70816f000c42f80030bda2fb45f286950abe4044800811d0aae27e40818c7f022604b43cc8575065614749f38f9f016e212410483b704ae4e4c1618a54825b000c17d9079003604ac520411397da2f941e48112814701ac00a80190006217c00180a30d02299c5638e8e8147000c2f986950e4223d447d88fd17da2d9c5f080a30bd62a145ca8ac714ce155408e855708b227e40818c7f010e136c26b848c8147000c143893f148101ae001801500d62a8c0518354822b01a410883191c2e0d34204832b03b6438c07140a381460b6476b8f8a8147000c55180a515860252035c01500d6399c0514113859e085c4be90d11f76033c0fa86448147000c03580150a3e4e4c3a280fa80d7005403580a501461a0c39188f5018a03563a289fe81471c8447a8bd917ca2fb40a988ca80d7000c00a895d094a284c911872101f623d41d08be517da211c03580d5014501ae03584db09ba13443218fb50e2a187430d8ec50b321f2c05d877481ab000c3658c2c81471c8447f878911ea2fb404383cb199a062c2014087800617b44ae88e312ed014634985090af9005600a80870e46000c51588f50f460142043c00301ba28aa028d08d01450056043826f00a2288c00c80150d0228646998d1c802b000c50a892d14561964390903311ea23cc3d18ad105fa347400a855f0fda155c081836d06d20c140fb824e810f000c51189fb1f3623d43d18a2b01aa0374043875081bb04dc05240d58006288c4fd8f9b11ea1e8c5f2868300a224b451586590032347400282fd206617b4808904b1dae0f8450c82fb122a1e5430c8ca10bb5014651180510d0624fc4fd40a387ae285a043c3d704bd014649f8a2300a2288468d80870e8a000c515872111ea1e8c17e8535125a2af42da86ff07e2289a043c003050628aa028c0030e4223d43d18a23145600640288abd0ea2097c1eb8003032a28ac17e892d0b52176c2f58a1d0abe4044435801b05f61bf2028c0031456288c00c80a50d8e014409b40638a121a4c12140518cb217b42f58a1d0abe))) (q (q (ReplayFast.packedGroup 6 0x285c034825f01f614843918dad11ea23fc82587a30f120a7c834815389ba1f1207dca1d047e24b450d8c930e4636b447a88ff20962e1c3d1878901f641a44eb40fb847e07bc50e892d14360cdc2f786f7083d01a611f800d0d1217cc2a4811d13c21c8c47988ff15a21e2403486c3035e097c200809585fe1ea2034c2cb142a365428c405380321964005800d00a602541278187017e01a41db85ef064e05ac9438403062e270c44589150fa203ec10d872311ea2fb461e8caf1f3e0ad207dc1870be604d407a81db0752084207ac9c10afe15dc2ca85411cea3de407a8c3480a7002c00c800d0d122b1c08e8053043602fc03481d7076e0c9c3438e5d16060844067857f1fc1014e0058019001a054c344811d158e1b0c435812b0abe157439180fb08f623d45f680c513ca014c585411d8ad6047207dc3010fd500661eb80fb001617cc00c81ab0336073c0a78297843a031441e83c3064e0b1c0c6872926860a5c2014019803203ec16a823f042202fc39183b708310b5612f8095125a286c5128a1d0e46412c6d688ff0f121be483482a2812b218c04a42978df220c200cc0fb0016006414b42d1a0d20b5214bc23f042202fc0348327076e09bc72e826b207e086a00cc019026e47ca130c59d1d8d088621686f90f51006609b80190e45085652793cf13fd03ee07d81a1826e001a07dc3d701f505c633e867b140103ee005800d045e17cc07d872311ea23fc3d1882d0f1205c4496823f142e287412f829f0ea217bc3c184dd20960b44200417191fe1e2447d8b6711ea2fb40b8820f03ae061c05f8069067a1be42f792870cf6319413c894282e323d45f68b49139505762ca86a51ef103ee005857f001a157c7f08075059603ec0ae86a502e228944fd8ad5142905c60a9825c82bb248c0d0902c81f715fc2af8ef91fc246042ab401991ea03148e2400b80160b242f2800b059206ac163821d00321964006862b01f6073c2d78c4d1216244440b87890df609b421e82210d1d03ee00582c903560574347400b801625240fb84371441007e496800f1435002e2f2801f01f6002c1eb80be81f7007c00583d7012a346a00fc01f02e208fc13780fa82e31c8c47a83d70f460a7c10a85af0601007e137801f01f608fa00fc019003e0f5c39188f50f4608540629228803f00344e084ef0b621a246178cbf003605c4249813727ee420c00f41d595f2413c2ed40999b22244c73c401f8306179409b83d70e4623d43d180430132285c51385e903de007c471409991ea031404c8a5080330a5c00581d5052e002c00c834104c22a5451081f7149628241e6867d016a247a130c019052e0d041b9808904c10e562d2850f19a6003a14bc297070f0544003429780320a5c1c381f714da288405a8c5c870f0064044829686e71c8c47e88ab11ea1e8c5c3800d0c5616bc0398bad0bd21d4c1718877144a427c37c89b30f2a275c3d584db214a14ac29981d9252d0d0650d8211127a10da14bc29704de1c8c47a87a3042a0c042f293b100d10c0610880c514890a5e51081f710c6292a00cc019068107561bb814e82bb179c0ea409991ea1e8c1b940198032002c04c8297152a28840fb894914124f3c5ec86f907ae057424e42978032002c044809882871bcc1264099817e097c5278a4b13fe19f448f85a10de604dc52840198e4623d43d1801901e2085200cc019015e1c8c47a87a3018a050c04c42178e8a1c0a0a1c745250a18cc626409984be292c0a191c48033092c0068019013228645108a2517d623d43d18089042b288411f825f18220a7a04cc00d0496006404c81f7041e075c5f588f517da20b437c85e9011e200404480a282171d141f7409982a60034125872311ea1e8c43180950e8a4a1404c844d088a042c3628d8707ad042e3508d590e1604a4190808301de1f5a04cc6a10e4623d43d18d9b0c9d025649a843680331a8422585611a0e228c491810b1e0e020c281829725cd003600681ab02fe085c00c826d072a0b6c34a82c7043a0c0442d4019801a006404a82c7043a05fc0d58387042a053c10b809903ce0e262f583d68133157c808903f10d60e4c04c801b197e0ba210bc00d02fe06ac10e82c7070e08540a78745001a001a10ac327018a20f480c89692686270c17f8215042e41d205bc3b31e363f8204ac019001a05fc04a8341087a0b242f4824b043a0e1c0d5854903aa053c2e98ac91216244440b88230f121794699820b0d0a0b6c05b826d0be20c940248c990f3d0d0621e800703560b242a481d502650256006843d001a0b2404a8549035605fc10e801903aa053c3a28029058a0f14564834112221e24699820b08fa184a0eac5e9043a0b1c19380c5104220f40ea898f067601243cf4095801a05fc00c8521033602541bbc745000d0256379809486e717a427140038006150a1b7c00307bd0dae00186348117000c0454369800612521aac0030b850d4e00185c081cf000c0734033800600ca1a4c0030ad10d160018352867f000c5ca433d8006471a195c0031cfd0ca600185c4863f000c3b743138006401217dc0031f2d0466001811885bf000c9c942d380064dfa161c00327150a1e001929884ff000c220426b80060dca130c00306250976001837684b7000c8ed425180061292127c00312b909360018aac8497000c12842438006) (ReplayFast.packedGroup 6 0xf2431186f90a99035e005800d045e1a7c284808500a6006406b812f0ffe0014098c2e901e904be50d850f0b4a24b4315800313c21c8c89788f5170e1e8c29587530e9e1bcc082c4db079e275a06bc00b001a08bc042805300320f3406b87ff05d203d409785a50a1e247c6a4813081eb04ac1f9837a81af159c117869f0a12000c43580d701ea16942878d49124a2afc4f140f5927a28c432e885a81af0f34390891f0b4a03d2001c56703c2048402a860d000611249388156810b014c07880d7010a04144a8820f14c228344e58cc8820b021406b8053021605c407fc72111ea2fb45ec83cd03ba232a072c6f903e902160428951086e083a042c0d70a920064005800d027a093c0eb867b0e4223d447988fd11fe2fb45688be10f121be42f686fd0f2e1f4440387b702ce086c01c836301fe0214108850f1d6a00d42ed84230792039472e40398bda093c1218c75064a0414310803882cf09bc2f98135207e050c121821107ba0c9474081da827b17cc006862b02ca059c39188f511f623f447f87a317da2d9c5f0878923f201a44f48a57068a25c41e68ac90df219ec2d4879503ea2134438852705c213f41a6813d0871059e006855f01fe0f340b38939145e232c5ec885b0cba1c820b3c6a10cf6247c6d6859d0d8a3be42a0853d1ab203bc22684ee81ff03fc03a4165801a04d481f81430426035652b80d50cf62e9a0a1c15d01ff17342e884ee81af035c51280530e8a3b2a06bc00b001a08bc029801901ae03fc08a41318cfa277a097c93d025d04561078f0914e103fe3a281430e8a03fc2d2850f1a92044637989f481ff142411785670e4603d649e88f511fe1e8c3c48697189a2b2437c86fd0b3a16a42ed8ec72155035e0058567001a08bc00c80d701ea25441078a71141a16943ae8e39147503d6006800b0032035c2b380f51c7209aa07ac00d0016006406b81350ace08bc2f980f50a1e03fc390867d12522afc71c89fc81ff169468240f5927a280c1e6867d279e247c47a88ff0b522fb43c486f90bda04540fa40d7826a08bc34f85090a9240fc1228471003603d407f8951041e29c451d85a5079a232c19289931956208c06b81b30f3d03fe0a1872311ea2f643d1893b01a903d636c912c81ab24f446540c5928229a4034cb87050a41fa029c019001617cc0348053043a0b1c0d5819b029e0c9c06283c3104220f414b8969039e1be420085eb1d3e1bf40f388070abe0c6c435839080a701a40d7801901aa0444127823f041e0c9c02981d70cf61c8447a8bed105a1884632819105a61be40f8816715b1014e088823f01aa0edc193820f049e01a400c800b001a08bc108850f1cba01ec029821b0ace100420181e10242059433e80cb207e01541fa815701fe072206ac019001602fc50b893501ea05ac06a40698032002c2f9800d00d2087416381ab0336053c19380c5078620f409882970bda073c2f5898f12d2455c2008e9f000e079c067820903160c544e185db0db202a417c85a9055a3df2051c1cf0d4e0872034c01900d2044411f820f03ae19ec39088f517da20b437c80a30bda14fa0c0c5d1120105ae527867b148501a600c806900f601a4005800d045e0b52034c00b0ace0034117869f00d20064088824f047e083c05f8211064e143c1db80530806100472e81cb062a086c0b2867d0196091402a847108da112400d83530352114412982252739059628783270e422c0c47a80d71bb61884311877111150446034859d189e0a7a07dc553146103d6006822f006501a600c80691a3a01ec43183f880d301a400c800d0c5603d4496823f144a285c50c867b0e42385447a88ff209616a43d1878905a2423207ac069003203d4127820f017e075c193867b0e4223d441682c302ca1be42cb816709d61e5a07ac069003203d412f8019001600347f080cf00ea0b2c1a38b6510261dec59885930b22470c38d8a4f126a13ec51640f590c6293c49a8a4514862fac33d839511e901a6034800b001a08bc00c82d500f717ac0c340698016003411785090032159c034823f1436097c2d28ec7195501a6005856700320034117803310c601a2019c0bf148a16940194069864e08bc284820f04220edc28780531d8e100a029c83f17b2201432d872080330f5c00c8053043a06ac0a780f50346002c03d80fb001a01a404f8327058e1a244b482090f8e199a07dc21d0356053c0628821058e03ec2af8729039d03ee435855717be09b207ac053001a002c00c81ab00f606bc10e814f018a20f419386890be604d408e80f503ce073c286818102224062034c21d029e031441e86890a1201a42c59019062a4f22034c071039e2b1c10e806907fe068a03dc053043a06ac0a780c5107a0f0c19382c7001a006400585f300f603ec2bf81cf031a4d0c80c87290223455c4e1907c81f70064029821d03560314410800d0d12002c07d81a3022209b415b801b043a06ac0628821001a1a242808c2f03ce48e41368669277a052c3338263092611e40ba8c1d046a240207dc0530356002c09a80fa822333cc6af40fb843a031441e85f3026e0b14014915722c61bdc0c2407b843a053c062883d10420f0c34486590c5639bc0f3913704da3cb46af811106d601ec48a40698a120874062883d0b023b1c8ab405387ae006400585f3001a18ac029892d047e)) (q (ReplayFast.packedGroup 6 0xfbc2aa8557123a116433182410a36212419a8517081604a404c801d03ad026627c84c5057a2582034c09f000a442439088f517ca1e2c4798ad1105a1e8c023854900d2026401e8a3b24ee0ef42c98d7480d34424034409f808e014c00291090e4223d45f2878b11fe1e243d18099077a027c70a4099a21223d45f2878b149e27fc526901d0df226f40fa40538abe15fc2a080530a7900160238005041e034430b8675017e093c2f985490e4223d44798ad10df20264121832d1abe413442482490621026600180d10cea1c8437c88ff0f12157c7e6808504de479c1da80e32686100416787e0810b000c116822321a2148a002c0030142011c2af8099010a3f3405493ad09f20b3c0518a9d1472001448588230cba357a002c94d176e42342d585a9000a0292051c3bd0cea28ec196872311ea23cc3d180a281531c8447a8be50f1623cc56887a3014202640428549007a2a7451d832d077a028e64b80b2807b17b40d28a39065a357c01e86210211028600180470abe02640428fcd10d60e0c0508673275a13e42848f31045a0b9c00d880b2732009a050c72111ea2f943c588ff0f1223d43d183bd176e027e8468401080616ac2d490690dfe222a04cc26f0071021600180470abe3f342bf91dd010a4eb4284860d1fda0792042c72111ea2f94034c55f0afe14f42108137014a464c901405390d615548e48493026e350425f841c808f011c0fb814907dd011e029939f221223d404283bd00d2014c884939f11ea011c042cbe50f161e8c5278a4b149a1be480e807f85fa253a03ec00304d23292029c26f00a64eb439088f50f4600e484683bd014a01a409b4053800609bc2538039077a014c034806d0cea2a5488a89f280db179454940698e42247c47a85a10b562a544a481991525014e1de80ac808f1e8c021c0dd211900e65278935036a2932019c339000500866c3874f0b4a29b200fc7a31eb617a44df40198b4229b2006c9231b4e020a005caa512aa2a0451e8a63261a283c1498724800b1acc4eb40038006001400c800b0bd613dc0f38187143a27ac53485a51a91002e0018005003204d434d872311ea01ec00f85eb0189000e002800d000600640058033008609dc01c807100b60082021c033001a000c4e080050032002c27785d102ba00e60218039043a06ac0d181e711e209b201cc0430e4623cc5ec8ad11a3a232c03640378d520752010c03703c2008201bc9c10d1215dc68681e312462404041938905da30743668f78806700340018689001600cc01b803907e64ef4174889906f63884222804680730034001800b000a00cc01b83790d121d144e08019003619a49de8df10a02098c23c8c1d1c42415c04180b102e603bc36280cd03d60ecc1da869b1b5a01ea01bc00d0006006449f809906a900ce34480710aee165434e8e751b32046c0db80eb03c24492010c09d0d1200846858668804315dc01b4005801a002c0018019004200e40298033000a0ba43448c2501ea2b1c04e86691a162c2a019c00d0016000c00c80210072014c9de8033008609b410e81ab034607040e74033801a002c0018019004200e40298689158e016400293bd0502071439188fd17c247e401986c5124605bc39188f315a22f6461286691b5e033411e80cf0b4632a4465824280671a246128d2102ee36bc066810100fe113c6874005801a002c0018019004200e40298689158e027c019872311ea30945f690cf000a1b146c2823f04220dd410d40058e4623cc568808505d208f46af807d059601a4002407d8256098c1bd91d1020201fc03e844f046a195a04fc1ab0146053a042c72311e62b443348bcd047a0b2c1b38a1500d30bec07d40538d123b5c2b58121033e156c0308201219d00e60068689185e006c333935d1cde309465f9357001a1a2401c86e5089e388201cc00d006b1a241a7870c80431a2461789c100e2157c8008035013a21ac1f0855700b20a040e381bf1b5e071404c8037004208a486880a901060d540d380b6806f1a2473a8181205900d6344855f200230bc00d935126ba32fc04c8355006a00dc49186e701de02a201bc68920aa4d5c65f866923d239d4386823505e6180c05b40358d12153a001c05306ee0064005800300f6347424485f30e4623f401a8be10002272a01ac3cd11ea23fc3d18bed0f121a5c6268ac903ba17b437c86fd0b521f4420685da800700640018039006a24b411f8a251432286c33d85a51d6a247c1e780e4806b00e400c81150072000c04281af0032002c0068069049e075c108867b0a1e3ad439188f511fe2e1c5f68789006e1be437e87970fa2201c2ed83c9006a086c2b5816710d609aa01ac03501423122034c06902e21c8447a87a312760352034c1650e4623d447e8be123f201a406a403980a603c400580850abe21ac006803912a2083c51d88cb064a264c5ec8969019e1c8410485410ce6060201cc00b010a157c4358003007205c407f826a8073002c042855f10d6000c04f8019001a050c06b81d704362fac47a88f315a200e206bc00d0d420f3462e8dad0b3a1b1477c85410d4a4f141f540038032002c006822f00060454512400380160034117869f0a120214029801901ae08fc00187ff026209aa001c2110a1e093c2b381af000621ac10d82430e46352419288f50b4e39744248621170e) (ReplayFast.packedGroup 6 0x29c484585df120a2cc405986bf1331019619683bd045e29840328aa50e4636b45ec8f0080cb000c3598b2d016628344798cc8807f00e400f8005007e01941de806700e61c84066890521161782033c003077a18ac3598b2d00ce4f3c4fe8a03065a422c13e890480cb000c002801f007200fc5168065165a294430f84cc807f00e400f8005007e02b4001862b0db22cb468f809f0e42026447d8931127224a45da8884807f47140018039145a24d400f80050db22cb468f821513fe027c52188f315aa161c38b8719065e0cc41b286f90bda26aa01cc01f000a00e452780a9077a00fc53885a518b500fe0018bf5045e027c2f58e1514fe167403a4039803e00e401f80ad80e61c8a046ccfd134900fe0018005003e023452280650b4a00fa046c0030072007c0028bf5238a17940398721279e05c41178a0880e723d447f904b0f461e248468bb70de617b437c906909ba4cfa01cc003003e001431586b3165a00e4032872300cf0ef447a88ff20961e8c3c4908b211a2edc49e807280cb007c49a8a45042a27fc2d2850f11ea2f6433e891f157a2e1c1e783d10bda1be40fa87930172136c3e6869902d100e600180050db21acc00f862b1a3e12ec39088f511f623f43d18b6717c217b437c877f11b600e404c908d00ca019c36a403980061e4c3dc86d91a3e2cb41b183f913fe290c2a485d913ca0134633894314961164691401f803e02b45278a7100722a940468a7f0e46324c2f786f7209607bc4e4408d815a030405885f30a9202345b44039800602b452780c114760cb400f8a71016217cc002862b0d662cb4506803915a20acc0464039949e2544482883b24ee13048468cdd007102b60608137015a2da4066cad10de619748e28d5f147903060608a4f077a254409b8aa50e4636b447f904b0f122be49a188a8818b301c00140c1800a04dc060867b0cfa4a0400181370472496a060c0050c561bcc5288955013102c600f80a9016219f40608a0313fe3bd450440c1800a1c8c47a87a3060e1b1405bc615000500fe2328c5a803f000c05b857f23ba00140a6801f0e4623cc568852101822fd459688d90de649048e28a3d007e27d2060c72311fa2f848fc88ff0f1223d43d185f3000a18ac04f80c1149e283493b908d209633740a940c18e4623f45f091f911f62d9c04c85f313fe27945218a470bde116a05bc005015202c433980b71fbe112c7169184816f000c054867b09764a02058c0a9015b00143158137238a2d7404c40a9949e087c54a40a38bca07da050cb5b1279027e0b88a610d0e283200fc55f00a615fc77c85410aaa0c742404005800a007c03d807d826e0fba00fc01f153a1c8c4a68a4d11ea23fc82587a30f1201f485940998e42385447a88ff20961e8c3c4807da11a1bcc039d069007313744eb401f803e254452783bd0e461e0c6d688ff2096030c3c4888b0801007e00286170cea1c8447a88ff17ca1e8c3c4878b037a1be401c801f00d3291c522909f054500e633a87210c2e1be447a8be50f4606f43c588ff0f12001401c801f834a007c03485ef209626fa034ca7b077a4d0c18740398006148433a87210c2e1be447a8be50f4606f43c588ff0f1223f45f0901d000a291c01c85ef0f2e26fc42883d1123e16742da81930b0a063c52591dd13ca051c45b827904ea190c2308154808f207c91c403f8e462b4c91c403d800615cc11d4005807e00142a48073007a2a745268a3914de0ef41968c630e4623d44e68220807b00fc0398005013200f44a88a3b14e201a49d680470ace142405185f3077a15240098905107649dc1308402808f2544023403d807e01cc04c80050a9219d439088f511e62f943d18ad10f16162437c803d003e01a403e4099949e24d4516867500721c84930858711ea412c0dd89be811b293c51d8013865a2b446ca801280fb28c41968012807f00fc039c0d1041e19d430b8005042202fc127872111ea23cc5f286f907de01cc881842b026e143c2f68d15011a2122039c0d1041e19d439083ef0de61be447f878911ea2e1c1089069026e1bf446982d70dad00fe002803f149a01cc537403f800a00fc5278a7100e70ef462d8dad0b4a0372034c3bd0e42385447a88ff209616dc3d187890b124d0c6c48400807f01a42f986750e4223d45f2901d0f1600fc0d28073014a069409b403f8066185c33a872111f6231c37c88f517ca1e8c0de878b11fa2f8480e80690be60d8c0028549148a00e40fa909f207e1ea43958739069627940e681bb168a21240a0803f017a1e9a039c6750e4223d45f286170f4606f44798abd0ea2440c1e38b470856176c671860080d300cc0028069049e083c05f80d103ee084433a871f11fe1e2437c85e90f320fec1df8827055101a6002807322124e7c47a8be50f461e2c034927b000623d43d183070da21b4c47d88c70a921be403e81a501820ef40bc407d929e292a039c00504de1c8c47a87a300d249ec33a87a324f601a45f2878b036901a654a92c124ed011e39188f50f462e1c47f8675149e2a54538858900e616bc7ad85e90a6a1bfc2ed86370c7218b43cc852b0e3220a418183050f3900160238005221201a410780bf01a2032c03e824321d63d4203ec0cb017e01f402980030436157c435820f0c2e093c7e685f30e4223d447d8b67118e1be42f6879703ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1a245cc8d0f23de03aa089c003076a1a2409381b10462248c58580610cd60bec612823d22fe3312081cc4f060d026e00180010086035c00286891732002409686c50362343c8f780db01d6000c68781b10d12199c867809b1b16099a075c689025a162c73a8d0f036e03bc249808308860dba06dc24b1872086206bc0d700020014004835481af000c00280010d1204b400489c1010603e42d88545088a1c8c47a87a3025e08ac7af8e75076a13a2059ca570d0e280a004c689025a36444dc90ce8003000402180090fd602945f287a30ea2358c1de8a4d0c3215ea004c001014a010c00480b3000202943908abd11ea16ac5f287a31e661d446b180c78d520f3c0ea40b38002029402180b3001321ec00440b38a4200040528721157a23d45f287a31e661d446b180c7149a02cc30c85f3009d031e00080a521a902ce5268a4b05fa16cc37b894e8013290c3408a4c800304dc00080090e4623d43d181148013010c09b800100120b6439088ff0f1223f45f088f50f460ee41fc8e150bda16742d4807308a647e42f58a7d140a0ef408d40098d66001449f8b69000a196456885eb01ae291a000c1370086002416c872111ea1e8c00080b3211a23fc3c486b3000a19645db85ed0e9a100417f89148167290c52284c3149900260008005026e1acc49f8695197e30bc00d81af0e4623d447987a315a2031c28785a5211640f409490b305f618c40044001800a04dc35980430cb2000406d82d90e4223cc47f8ad10f1202cc2af85ed122a155c18282ff02060db417d840081671acc2f280b281b7000c34a8113185e19a46908c2504964b7c013828f05160d72000c0030086001449f830d000200e6001855f20223f34435891d054a11ec08b82c1052a0092000c04305b21c8447e8be111ea1e8c09b80db0072000479285ed01d6385447f878911ea1e8c2d085a90e9a2a4c08dc2fd131503ae2f28a0881af027451940c98006247434a8cbf185e3484612801b01da05b2063c0050cb2291404e8a308033169400c40b38e4223cc56880050cb228dc525809d865a365482689148087010c2848005013a032408f86c5018e015c17b87231b5a23d41da811b0166000c34989230956365a063c11f0d8a00140638ed701ae1c8c47a87a301821d3a06bc0030086142406380c9000a047c76b858101ae1b1407589230992078c079859b1b5a0ed40d68f5f02e9035e36286d90262030406b874e8263171c48e411f800a0324021806306aa047a059c7a3014a4234059411f80060014063811f013a032417b80570086018c2848693158e03ac6bc812d09563fcc041858b025f05d49fa8492823f001402180c900c6031c3498ed7023e03ac096d3190005047e0218581000a3b5c0648063018e14240758d791a1e020c21085c709ee047c2ce81298e4623d45c387a30a5649d208fc1e30c19035e4858bd90bd612a2031c5090d261c34333806326ae3202064c0c7013a010c0028693023e1b1408d81210e4636b447a88f3076a358c17d87a315a21d3c06b80030b3a2b1c5c48cc5018208f46b886b11a8203242494121800614242c08ab3071e015415584b109da036208fc003000a06c408d80a51b5a358c06bc005018e010c56380d681f7000c28486930b020e3c02a824522ee0ae423780fb01d2368208dc0c7000a3b5c39188f50f4604dc08ac5eb01824a9206ac00321a20a6404140c7800a010c04e80d5018e0d540804109800603dc95c91308203000c28486930ae615fc8ee812c818f000c284869302021c3406382ef05da0dc2080c0030ae63f3448e40d58006001406a804281ff1a4c690803c81f744b400d40f1800614243498573027e04b206ac5090d2615cc8058d21007a009c86892b9015343e4386409d8006010c28480050d2615641a180910152015c39188f50f4603542bc93191af212ac89b89b10106131c04e832301de030469a40ef8b16158a06ac0050086024439188f50f46156406a80eb814a36b46b180d78e4623d45c380a10f4642345228a470b5a293206ac0910686156428486930cce0adc09b80c10e9e1b143868063190103062d280768153000c00280430d2616041c291371132078408f81591b7203a2048c09101520d5406040cd8ae61424349803d04c64d74877860c818315cc2848693025902a600185090d2615cc8058669226e098c01e80271f42434448e92b90e19024600180710d26024405440b3800629444ff8a4d0d06349a058c723015b2b9c0104043800a1a4c02180ad0e4623d43d183070d8a48a447f878904961c2c18a8dc2808702b4002807124521c8c47a87a30772010a056ced7000902a607b83851132258a04cc1630b4e0eec0cb4073a3ba000a032c2310d4212444e8403993de1684143401f800603dc652848705e644c2002c00300ca007c05f800500e600e410885eb030e143c107824f007e032c33e93cf014623fc3c486f30bda1be412687950f321b6403e81d71d6a12e4201840106320bd42ed407d80061a7c2848e2d0dbe1944386843f04560c8c1848129061501ce0018065003e083c0028073007300e412e407380062fd4065867d0bd64f3c0c388fb0bb22d9c10d85ed0df217940fb833f045e15540eb806788b20072032c01f00f900fe0018039965a0fba00fc01f000a00e401f8a4f147602a41de832d00ca) (ReplayFast.packedGroup 6 0x4d42d285ab0b5224f453782fd0bda16ea046c00300aa001416c872111ea1e8c04e800101924772039c0030afe4772002c09d00aa02bc0468073090a001476b80c101c6340a002c003026a44249cf80e5000a23d447d88f3163a15245f28bb515a202943c586b30126282c54e8a39224e17b437c836706da02a63c983310969024e48f82e3026a17b41e880c3137e1e3c506829d122901ce0018055013a160407b8093000603dc04e85090d26042403980a921a1024e000939f11ea1e8c0648540811b02bc04e8055000202ac06a808d000b442409a8004811b000c1c280931c36048c07a808c81cb44242d285a9127a280c5378a7124c2039206ac003194a121c17983db01a9038e362806301490366501868314dd02ae0558002813b015400080e305b202bc06c828301390366057805501c60b6400080d90e3d03a6001859d0b4245bc6e340e380aa000405780e3050602c2071c0e31dae0ee2071c001273e036647a87a30772035e00180f704f603262ce81e881571a4c89b806d87e64c8a02ac003026a09bc0578055049e0344036813f0422143c05581d7063e1a0468c919923821c7c47a88f317ca2b442f680c9048617ac024828d0f3d032681f807a81570004036805501c61d14126406d80aa01760fb85e5015d0156057805d00aa000c09f813500da012c28785a50e46314447a802d001d01b6001813f026a01b405580bf8b4a00c2055c0030d2a04fc2f5811d14d1015602e80af0156000c35685090b0201542588421010e04fc02285a516ea3b9a055c003027e021c036c1350e3e23d447f8be50f461e243c5800f14de29c42f682fd0419017603680af00ba1794053405d80da02bc02e80ab04de00043a280d88157000c1c780131fba0ed405580a70b42316a055c001123e17ac08c405d80da092c0578135127e035c02e80190062032202ec00301ae000449f8ca5090e004c1da8ebb1b4a0174362815e80db02bc05f806d01d202ac1dc40e98cea4c8205fc003094e006409a80bf0063143c01840e3810e1bcc107404b809629ba06cc033014a1c7c6d288f511e62f943d18ad1161a0f441e7918b094609fc231861920c2416426f40d78ce60f8a064d3ad0e3e23d45f2878b0f4629bc5368a7105fa14d43bb40bf8006129c137893d14de29b40da8a7101563a72057c3d7000102b653781b514e1014e0018c2500a603a40be404594e219d453740318f0e00c4022409d815a1c7a04dc55f1ff9021e00186951b5203ec48e812080df000c34a8c251a4203a4037825b23d901be34a806f0e221c2419080c901b101be617850a80d3000c0748d2d02b1017600184e709ca0dfa02cc9170005014e4878666807717f4001401d827e000a00bc003027e157c4358fcd010a0d6407183210542095412c8476802700ec00140098e3e23d45c380a1008a01da002c05d00ed0006002801300120d540008005002602fc00e8003000a004c00b80090002075c344812d024e032c34380470e4223ec47e8bb517c20adc3348df1047a0184104836900b203ac2c58053022a248c0a5819d09250166344824b015e30bc0fd404780060024344812d1382020c07c85b10a8a111409782631ebe30cc88d8e46802f00140008069000202fc0028013002e00762568242802f1a240968d79010604dc89b8017030e179c0fb80ef083a37c200bc4751f1d004e00080bf049e001432c80d1008e075c340872111ea23ec47988ff17ca20b45da8ad10f12005c108831f00263ad42f6850f09b234648cc809d122a164c121830505fe0c0c49f8401075e032c86b8717010e3152009c005000202fc068804703ae1a0400b8211063e00742f9872111e62b4432c805904860cb404e93a7002501660028001017e034402381d70d02005c108831f003a1c8447e8be111f62ed447a8be5049e014c0c383130bde04dc1268c8f05b9014e00185f303ae152481f821b00b2010c0658695156a35dc8a08c3709a6071c8a34043809a48647ab87a8803b084439088ff0f1223ec5da88f5170e2f94068824f03ee02bc2f483fb046e090c00e824d05be0fc464781f90dfd007600185e90cb21acc49f891501960c5c75093e90802101c104821b076a17dc1c290c8802f000405f80d1008e075c340872111e623fc3c488f517ca0014037801700f6157c035824300720d5200bc0030be6000405f80d103ae1a0439088f3026e15fc16f91dd0436010c00180010afe477410d80bf0d021c84479824d0dee17cc47d8b67049e001402981870bde1e6449f80cb009a007464f854b1a2a005c55c406f81a2093c0fb85e50bd20fec09b824d05be07e42c188e2808f011c000800500d33b5c03d40478002034405f80050cb2011c1088069158e0c4c39188f315a201bc121832d1ec20272037cac7030e1c8c2f788f517ca03441278343026e094412682df215a0b72034c00101be0012023c001000a040406f40438486011c0094001800a000400483550002010c06b80050d12002404d81030e4636b447a88f3076a358c5c387a315a2044c037811d0142045417d86f7219e08f46af83cf00d1045600180eb226a248a037cdad0e4623d43d1874f11fa2f8447d8b67176a00140218001020617cc8fc908d032a1a245218a4513fe27941e785b70d0e01bc43a8079084214a432988b704120ff46df40eb8006)) (q (ReplayFast.packedGroup 6 0xf5c1ab822f0abe041c03a89230136173402e80e311ba000a017c11d0a89006628781fe80230044068802f04221c8c47a8be5023e0934647824f0066032c153803d0032176a01ec0430022047c454824c803300140198011019600f400c802f0422086c39188ff0f1223f45f088f5170e3b6c02681d7158e407c0c34043802200cc065803d0be60064002821b0e4623f45f088fb176a17b42f7818700862b1c0eb4033802200bc108800504361c8c08f824d0dee034447a8be5191e0b7c47f878911fa2f841278001074209bc0fc80330f2a201c2ed81d307b900ce12781cd037649ac019403d802200bc108800504361c8c08f824d0dee034447a8be5191e0b7c47f878911fa22ac5f0824f03ee0cac2f483e7007a032c3ca879910e2176c413868d1db500f6127826f0dee0742017c011015e01ec008811f049a02bc002821b0e42006401780cb007a17cc2f688fb16ce157c76b81d70dee019c2aa403d8022028a017c6950bd617940c3833f03ee3094563803c803302ac008c11f014a004438f8da511ea2f943d18f33161a065405785a90b4a0f3c53980158d52176a008c11f014a1c8455e88f517ca1e8c7998751032a02bc2d480ad002a047c0528019157a02bc2d4872111ea1e8c3a88195076a2f94799859d0022157c29e8421005e038410483cf0c8e176c3548a9e805f157c083800510d62f5c0f29066802b047c0528019157a02bc2d0872111ea1e8c3a8819517ca3ccc00a8a09152e0a9c01b4019823e029400880af005e0064027871f11ea36945f287a31e662c342d585a9015b0f3c04bc5db0d5217ac540404f8d2a157c800803d9a42045200cc0010e422af447a859d0f4600f43a8801904ae0ed40499253015213e2017c0af023e029438f8da511ea2f943d18f33161a361c2d580c7152d0046057811f23260294008919b0e4a2c746d68cb111ea16a42d583cf005e176c0bd86a91549004608f801104de000438f88f517ca1e8c3c58b0d016a02b2008c123024209bc08f91930a421c8455e88f511e62f943d1878b0ea206548cd9059037a190407b81f3100600442f9804f0a2a4912008c72111ea2f943c587a3157a464c94285b3231a2af43a881950a4200140de811b0c82025c39580f703fa214400884850869048e090811f232602bc8cd8abd012e16842af9284812f2af4390859d11ea025c29e4121814a047e3a28000823b16fc2d880e300ba020a019c03305c9046e019836080072fa400141198d62000a08bd16f0005045608b800282272cb4001410b8276000a084cd97000503b60768002804f009c00141079f9a000a081c033083504067ed800281f72e6400140f98362000a07bc03309bd03ce693800281d304e400140e5a41a000a071d1ff000503861b8800281ab3b5400140c99aee000a060cebb000502fe761800281773fcc00140b99712000a054c0f9000502861a8800281270d7c001408d86b6000a045c03301c101b61ec800280cb0f6c001405d8466000a02dc227000501261158002806308c400140198446000a005c383000500261c28002800b000c00080050012002c05780190d12016c03d8ed71732067a00cc0010012042a005c05d0013000c0188001000a012409a80090ce6027c005805b1732067c39188f5170e028404983d680170014000804900620024339812d01b61b141eb80b101d2340a004c003006200040028135015e002c344801900b62e640cf800880b7000c02d8689263203dc4e08ebb08e5016e0018689070a1ad475886e500da06da00cc003000a002c3449319015e00c402480db0d8a02c40748abc801702bc0188001000a012400c805b011601943a2800b0bd60b32045c72111e62b4447d88c7011624f45018a57146229c42f686f9048e442c57787170662109a045c135017d0196001856b01ee3b540e1844d1ecd016e0018019015e00040028049026a0e1426a800904d2386c1d883588033000c0578001000a006404582168093019400140318006000400280310b02142402480af09162acc315805b0119012600180490d3e2acc09684c91af23aec04180f31ebe05cc1be8fa880b704d404e8723006616942878001074223d45ec8b870f46211c02d409d940619f4538408d815e001424581350e4223d45c3808d0142024e0078076811b000c0028ab30002012439088f315a202bc245862b026a152476b808d140628c453885ed0df22bbc0548586811b00cc39088f5108e1e8c5c38bd9026a00041d0850f0b4a016e1c6903d21160b8c2f6909f1366275c05c84db09a214c476280bb1bf500c6000800507ae122c09a80310e4623d45c380a1001e3e42018c031000200141eb8003156617947378055941219f454a4031800a122c00083d70033006409a80311f2101260018d790d690016019813500aa001406580d104a23e6c47a88f3170e2b4404682110126016c18f80c1013a090c05785ed0a1e0ca42f591990092041c982409d842202bc19480cf013a15ac03d40c183ae0d2405740ab82160002046c003000a034402a80cb1f3623d45f28251000203dc046857700e617ac0c385411daa173421091ff04121d1416f8642813b000c1c2815b024601ea049c00500020f5c2f581871dae042a046c00107ae028c002c08d00aa001416c872111fe1e2447a87a3013a17cc00080af03d2) (ReplayFast.packedGroup 6 0x174370855f00ea14ec04982eb052a1552008c001099d002e00083770002002c0f385eb001d002e0008003000a005c0d1817f0336002c16d92610cf200440a7800d077a185c01081cf0536003c84589110bda00ae3c4898a804f000c908908c804300040018005034605fc37c8679029e0ef430b855f026e00845db8cab0bda242c48881d30aaa1e6445c88c50f12030c22c84010c8209c43314021800a000c37c92610b5616a407e40178002002c16d80110be6053c0bf8135002e40fc0f3801f039e17ac00180050002079c286819b0cf2185c14d86f9029e00343598021176e17bc485890d120a1dfc1c58d1510de0cd443483f7097a10ac20b40218002000c002819b0cf2185c14d81e70df249842dc86aa802f000c000819b05b61be41de826d07222084411882d107e2fcc6ba400b8002066c0bf800b0342000c00081cf029e0ef430b85df0b4a143c84583350666242c37c85ed10fa40ec1fb400b8002003c34d8001000a000c007814f002200740d183bd033605fc30b800b04da010437c871d0bda1e6406185ab0d6d002e0058016802300041c3400f826e00360008006800b00041634003843a0006002800f001a000c3398011015e01ec007800d00060004038803303ae1a1c0654011801e003400180d10d02075c00880210bd62b1c0c340218022003c006800304a2034434081d70686090c002821b0ce603c4563818706261c8c08688f315a220ac00ac09b06d90046006800f0006034434080df03ad003e010800f000a0054008872311ea2e1c3d1802b015d003e013800f0166000a010c0030ce60044006812d1af2020c00080c1002a003c00282f71faa042200ac011001a009c000803d07ae1c8c47a8b870f46008405080150e9e1b1468784211dce01da00ac00500221c8c47e8be123f223d43d18b87004e18ac2d580148043008400880270002003c1eb80030ce604b405886c501b50086008800d004e000401e872311ea1e8c1eb80030ce604b46bc91371362030404183f302de0bc40248cb70216080c6b980e5092e12643628fe30041009e0028001001a004439188fd17c247e447a87a307ae047c0514011801e000c08f801101b22c8c2d280ae8023003c00182d9000a015c0068673000200b417b80110ae61424028900b088e030405f808d0152009c02d84f8805b003c002811f00060b6402b800d002215cc15c8b4101990046057800f023e000c59185a115261a0c504400f801e0034001867300620004019801100c2199a008c001001e003407c86c5277a1c8c4798ad100621b9407180cf000619cc48080b9022600cc137843f01da04940168fef015d003e00880af001e02943918b231b5a23d42d285ab079e1e8c49e803714e5003e057800d0022000c01f8ed7001e012a01fc00f00ed00be2f788a8805b0014006865913d229cc5348a310dee17bc5798759011e0cbc81b40118022047c5914011815e003400180050b5616842d48011014e013c08f80a50e4636b447e83cf17c247e404b40118b4216740068ed701fe371a006c01100060034107867d007e032a006c02f002218ac001800d013a02bc28785a5023e1c8c6288c5b11ea00b41e88b870f460052006c02f00220014057800d008a143c2d280550e46314447a80cf0f46212c08c4055800619cc0628010808b000c27a8a70801b02bc0088031001a024c067804520da0044089802f0bc1011600880af022600bc2d285e0801b000c339800100da0194006402f8022000c33980010066027c225822f00aa00642f2802e803302a449181008023000c0338011008a000439188f50f46003c052903d07ad003e002872311fa2f848fc88f50f462e1c00180010d660f5c2d2800f1dce422c81e801909b618dc17189d680cf000c0688675041d0046001800100220e241584011823e000c9d691090ce600042b080110a12041c17384f9010a020407480e3004e0aec10382bf1e620a4400d84b10a763fb2008c0030e4623d43d1919b0cea25445528a950dee14d403f4003800a000c033801101561a24057807b8bca01ec0fb8ac7184a433c585823d041200c41b440a18d1204b4361855907e604ac07a80fb070230941b78c1f01420bc2033c0110156019c00180ab023e09340028011277a1c9c00083d70dee1bf43d588fd17c201c40eb821b019601342908689138204b4041818302060cac021807a815702ac001c003015e047c002872111fa2f8400891f911ea1e8c5c3862b03be0056056801514e5000e057811f000a1c8447e8be10022000c8fc88f50f46028e344812d1382020c0c180a3015b1aa40ea8af904e5028e2f585e51502010c54b409b847a19ba033c00500021a2401989c1025a0bdc06080830152023201ed3bd0d1215e40878e2c802b1694845903d020a3b9a001c00300020f5c39088f50f462e1c008862b0b4a143c845903d071a0b8c84f8ee709b600544eb402ba1160ed474881188007000c08f924507120002001c11f0022001400080030bc200cc17b803d0056010e2af8107013500f6040805d017d00ae00080110066001439088fd17c247e447f8789115623d43d19285005627cc5068aa503b2337437b82888057001439088fd17c247e447f8789115623d43d181110df20764015403380621a8405b8b85124602a40714003823e178400880050002))) (q (q (ReplayFast.packedGroup 5 0xb140e7850d02fe2c3448586f70bde25cc3cb401b8002000c1e2814f00823f9c0a24019800e021c2c085090262018a004c0070d2616040048899226e07846dc8068802f0004008817f0016001c76b839904160e7416d8685026e00a41e280270d1d004600180010592002c0a881cf0b5e2c340098011034624443c486908027000421e4011800600040058151039e0b242d78b0d121622e401482c5049605fc0038ed704160e742b6854705b619cc690805300dd002e000800b000e1a2409680130086079c2f5800b000e1a24096801321a22704041801900e6004400b8545088a04bc05d8d2105ed004e00082c90bca0004001801304da001c005801700520f5c0a7804108fe24148464017800e034c005401380020b242f28011800e002c1eb80468017000400e869b0006000400f81ed0036002c136801d002e00440bf80070abe3b5c009874504160b6c17b82c500520f1434280f31d8217b438c83310dee0fdc2aa84b7084a11644ce87cf1179007e000801d0d36005c003855f1dae400408a401b8002007434d801f000e005c008800b2022157c43581070036079413282b722a20454833925500b6434200fc001003a001c76b869a803b0f5c008401780020b2404480118002000c002800b034605fc290814f002217cc1de801704da010400e81e7247220843d1882d211a0bf45db8d750bd61b440c487c4803b0004001826d077a001c2af8ed71d821e8c416908d028a2edc1d386c50b3a0ab401240178002053c00b82db0022002c0d180070122082c00e81e70b9e0004001800502fe1a141de82c500520f140a28027121a24442f7842f0f4a00aa00ec00102fe005c16d8007002202441058685029e00e42af8029078a009c210853d06aa15fa00bc001000600440a7800b03460034136801303ce48e441087a30b9e0512009c007158e013a008c0010006053c00581a30592439c07380dc801f04dc014400d927e001a005c001001a01cc34d80030002003c00582db02fe001c76b80d501ae1d14105842112160b1401486852691003e000800d0aee01cc0a7800f04da010434d8003022e36d4760400f803e003600082c90bca0f5c00082c90bca000c000800d04da053c06e908d120a10f42b2806a801b0004164813506c60cea005c01d0002004c21e40078002001c3a2800100060014007800b0336053c00881cf0a1e16940068bb70df21b640898151121624442f685eb0f320b6c43e87f310461e240f38391207e01f40d1820b009a026484e867f09650046000800f0d360004003800b02261b6400780110abe010c040805d002e038417589610aa9005e00586d90086) (ReplayFast.packedGroup 4 0x248a008c00f158e001a007c007001a1a24125800b0026003c2b78c2f1c3a433c6f8871103f60a2c030400f800e3b5c009400d8002003434d80030002002c0e7800d0b4a001c008874f12163b5c43e800e8023000c00080070016073c00685a500523b5c1ce8ee710fa242c5db8132801f0e74773400d800200440f3801703460034136800f00321a3a00ac00104da242c4118867002900669b78002801f0004007400d8002002c00881e70bde003416d81370d1e00040018005058a073c286817f028a242c486891110fa1e943c4901f00be238a008c001003209b40088549003717cc09b80290d1e000c8b086490372025200cc001000600140058011000e2b1c1ce820b002e068c2f9817f039e04dc1628029078a006416d804d0d0a15b414d88bd15ea2f841d2890d1db601e417e87fa8033000400380c9007617241c940178002002c09a801703ce00641ce801b026e0004001826d039e14340bf82c5078a00742db85b9003e0bf4485887d100a14bc198802f0f56022a00fc005005e176a00dc0010006001400b81e70016073c00c820b073a143409a817f026e0b1401483c5001a0b6c34284cb0ada3ee414d83e50b722bd405e808b121a1ec417e877c8033000400581cf002e079c2868011001200641eb801a803b00040018005078a)) (q (ReplayFast.packedGroup 3 0x52c84e88e309260abc0b083aa8013000c000800d000e1a2400581cf0022079c286800904da004c0d1810d002e00a400a908d0d1d005e007800d000e1b640898062802700340038689025a35e4041800f0a1216042e34009801a001c344812d1af2020c007800b277a00f489b89b101de002420e8d4100ae104a008c0010006001c00686890016073c0088013002e00648678df100c200c4685820526ae364401483551fde00d4067892300ca046200cc0010016004c00b8007001a1a2400880fb072e003a00bc00104da152400d800e8027002c003800d0d12004407d800f007a0284361812b06aa3094075802300b2) (ReplayFast.packedGroup 2 0x200440f385eb07ae0004001800700520b14002800b039e00440f3850d029e01041de908d121624144028b310745001e00380d3001900160008003000a00440f3800b039e0024105800d000e1a24096800f0b16143401e83d701d60b14014814f12460ef48468183121624142f7887d1662)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458733 : (runProg 6 (evenMask 217) (s2458733,get4 s2458733 0) p2458733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h44 h58 h59 h61 h63 h64 h120 h122 h125 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u55 := (R (R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u47 := (R (R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u5 := Z3893
  have u69 := Z3894
  have u39 := (R u55 (R u47 (R u7 Z1978 7) 47) 55)
  have u111 := (R u47 Z2382 47)
  have u119 := (R u55 Z2806 55)
  have good : Claims4 f s2458733 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z821 65),Z4036,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),Z2473⟩,⟨⟨(R u70 Z279 70),Z3713,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z972 u28 28),Z4127,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1795,Z2661⟩,⟨⟨Z473,Z3866,Z473,Z473⟩,(R u7 Z1122 7),(R u120 Z2045 120),(R u120 Z2899 120)⟩,⟨⟨(R Z628 u69 69),Z3958,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1374 u89 89) u123 123),Z2267,Z3331⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z4055,Z872,Z872⟩,Z1693,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z313 71),Z3754,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z4150,Z998,Z998⟩,Z1837,(R u120 Z2686 120)⟩,⟨⟨Z507,Z3901,Z507,Z507⟩,(R u120 Z1202 120),Z2117,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z670 70),Z3976,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,Z2332,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3617,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z4075,Z902,Z902⟩,Z1724,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3784,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1043,Z1883,(R Z2725 u61 61)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3919,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1286,(R (R Z2166 u105 105) u122 122),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u71 Z720 71),Z3996,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,Z2357,Z3436⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3653,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,Z4107,Z937,Z937⟩,Z1760,(R u55 Z2613 55)⟩,⟨⟨Z442,Z3825,Z442,Z442⟩,(R u6 Z1076 6),(R u70 Z1938 70),Z2786⟩,⟨⟨Z580,Z3940,Z580,Z580⟩,(R Z1321 u122 122),Z2251,(R Z3210 u122 122)⟩,⟨⟨Z772,Z4016,Z772,Z772⟩,Z1517,Z2381,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3546,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z845,Z4040,Z845,Z845⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2479⟩,⟨⟨(R u7 Z292 7),Z3719,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z977 u28 28),Z4133,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1806,(R u120 Z2674 120)⟩,⟨⟨Z480,Z3875,Z480,Z480⟩,(R u71 Z1142 71),(R u120 Z2054 120),(R u120 (R Z2906 u119 119) 120)⟩,⟨⟨(R u6 Z642 6),Z3962,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1409,Z2273,Z3339⟩⟩,⟨⟨⟨Z35,Z3579,Z35,Z35⟩,⟨Z878,Z4060,Z878,Z878⟩,Z1699,Z2511⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3760,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z4156,Z1002,Z1002⟩,Z1847,(R u120 Z2690 120)⟩,⟨⟨Z516,Z3905,Z516,Z516⟩,(R u57 Z1225 57),Z2135,Z3095⟩,⟨⟨(R u70 Z677 70),Z3982,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1451 u31 31) u61 61),Z2337,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3627,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z913,Z4081,Z913,Z913⟩,Z1731,Z2579⟩,⟨⟨(R u65 Z399 65),Z3791,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1054 u69 69),(R Z1902 u69 69),Z2759⟩,⟨⟨Z556,Z3923,Z556,Z556⟩,(R (R Z1293 u28 28) u58 58),Z2170,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R Z735 u111 111),Z4000,(R Z735 u111 111),(R Z735 u111 111)⟩,(R u32 Z1492 32),Z2361,Z3443⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3660,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z947,Z4113,Z947,Z947⟩,(R Z1772 u39 39),(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z450,Z3837,Z450,Z450⟩,(R u70 Z1089 70),(R u70 Z1947 70),(R u120 Z2793 120)⟩,⟨⟨(R Z601 u5 5),Z3944,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R Z1345 u28 28) u31 31) u59 59),Z2255,(R u120 Z3307 120)⟩,⟨⟨(R Z790 u96 96),Z4021,(R Z790 u96 96),(R Z790 u96 96)⟩,(R Z1529 u96 96),(R u63 (R u47 Z2392 47) 63),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3560,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z856,Z4045,Z856,Z856⟩,(R u1 Z1649 1),(R Z2485 u111 111)⟩,⟨⟨(R u71 Z301 71),Z3735,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z985,Z4138,Z985,Z985⟩,(R Z1823 u44 44),(R u120 Z2678 120)⟩,⟨⟨Z493,Z3879,Z493,Z493⟩,(R u71 Z1153 71),(R u57 Z2072 57),(R u120 (R Z2910 u119 119) 120)⟩,⟨⟨(R u6 Z650 6),Z3966,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,(R u47 Z2277 47),Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3595,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z4066,Z886,Z886⟩,Z1707,Z2547⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3771,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1019,Z1851,Z2697⟩,⟨⟨Z525,Z3909,Z525,Z525⟩,(R u57 Z1232 57),(R Z2142 u58 58),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3986,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u125 Z1458 125),Z2342,Z3417⟩⟩,⟨⟨⟨Z163,Z3635,Z163,Z163⟩,⟨Z924,Z4085,Z924,Z924⟩,Z1742,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z424,Z3809,Z424,Z424⟩,(R u6 Z1060 6),(R u6 Z1915 6),Z2770⟩,⟨⟨Z570,Z3927,Z570,Z570⟩,Z1307,(R (R Z2194 u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u32 Z749 32),Z4004,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1497 32),Z2368,Z3469⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3689,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z4117,Z952,Z952⟩,Z1777,(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨Z457,Z3854,Z457,Z457⟩,(R u70 Z1099 70),(R u71 Z1991 71),Z2804⟩,⟨⟨Z610,Z3948,Z610,Z610⟩,Z1353,Z2259,Z3319⟩,⟨⟨(R u1 Z798 1),Z4025,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1571,(R u47 (R Z2404 u39 39) 47),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z4051,Z866,Z866⟩,(R u65 Z1670 65),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z309 71),Z3746,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z990,Z4144,Z990,Z990⟩,Z1827,Z2682⟩,⟨⟨Z501,Z3897,Z501,Z501⟩,(R u32 Z1174 32),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨(R u70 Z661 70),Z3970,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1423 u96 96),(R Z2301 u61 61),Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3613,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z4070,Z895,Z895⟩,Z1718,Z2554⟩,⟨⟨(R u1 Z370 1),Z3778,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1028 u5 5),(R (R Z1874 u5 5) u39 39),(R u55 Z2704 55)⟩,⟨⟨Z529,Z3915,Z529,Z529⟩,Z1269,Z2158,(R Z3103 u123 123)⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z3992,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,(R u32 Z1483 32),Z2348,Z3427⟩⟩,⟨⟨⟨Z189,Z3645,Z189,Z189⟩,⟨Z929,Z4103,Z929,Z929⟩,Z1746,Z2594⟩,⟨⟨Z433,Z3816,Z433,Z433⟩,(R u6 Z1069 6),(R u6 Z1923 6),(R u120 Z2780 120)⟩,⟨⟨Z576,Z3933,Z576,Z576⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2220 u105 105) u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u32 Z758 32),Z4010,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1512,Z2374,Z3483⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3707,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z963,Z4123,Z963,Z963⟩,Z1784,Z2651⟩,⟨⟨Z466,Z3861,Z466,Z466⟩,Z1105,Z2022,(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z619,Z3952,Z619,Z619⟩,(R (R Z1370 u89 89) u123 123),Z2263,Z3323⟩,⟨⟨(R u1 Z808 1),Z4030,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1584 u96 96) u127 127),(R u47 Z2444 47),Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z4037,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),Z2475⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3715,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z973 u28 28),Z4129,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1798,Z2662⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,(R u55 (R u7 Z1126 7) 55),Z2048,(R u120 Z2902 120)⟩,⟨⟨Z633,Z3959,Z633,Z633⟩,Z1403,Z2268,Z3333⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z4056,Z873,Z873⟩,Z1695,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3756,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,Z4151,Z999,Z999⟩,Z1839,Z2687⟩,⟨⟨Z510,Z3902,Z510,Z510⟩,(R Z1210 u96 96),Z2122,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3979,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1436,Z2334,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3618,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,Z4078,Z903,Z903⟩,Z1725,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z383 1),Z3786,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1048,Z1889,(R (R Z2749 u113 113) u119 119)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3920,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1290 u28 28),(R (R Z2167 u105 105) u122 122),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u71 Z723 71),Z3997,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,Z2358,Z3437⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3654,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z939,Z4108,Z939,Z939⟩,(R Z1768 u39 39),(R Z2618 u59 59)⟩,⟨⟨Z443,Z3830,Z443,Z443⟩,(R u6 Z1077 6),(R u70 Z1940 70),(R u120 Z2790 120)⟩,⟨⟨Z590,Z3941,Z590,Z590⟩,Z1322,Z2252,(R u120 Z3301 120)⟩,⟨⟨Z778,Z4017,Z778,Z778⟩,Z1525,(R u47 Z2383 47),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3547,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z847,Z4041,Z847,Z847⟩,Z1640,(R Z2482 u111 111)⟩,⟨⟨(R u7 Z293 7),Z3721,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z978,Z4134,Z978,Z978⟩,Z1818,Z2675⟩,⟨⟨Z481,Z3876,Z481,Z481⟩,(R u71 Z1144 71),Z2059,(R u120 (R Z2907 u119 119) 120)⟩,⟨⟨(R u6 Z644 6),Z3963,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1410,Z2274,Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3589,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z4061,Z880,Z880⟩,Z1701,Z2541⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3762,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z4159,Z1003,Z1003⟩,Z1848,(R u120 Z2691 120)⟩,⟨⟨Z519,Z3906,Z519,Z519⟩,(R u57 Z1226 57),(R (R Z2138 u44 44) u58 58),Z3096⟩,⟨⟨(R u70 Z679 70),Z3983,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1452 u31 31) u61 61),Z2339,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3629,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z916,Z4082,Z916,Z916⟩,Z1733,Z2583⟩,⟨⟨(R u65 Z405 65),Z3792,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1055 u69 69),(R Z1903 u69 69),Z2760⟩,⟨⟨Z557,Z3924,Z557,Z557⟩,(R Z1294 u58 58),(R u47 Z2181 47),Z3158⟩,⟨⟨Z739,Z4001,Z739,Z739⟩,(R u32 Z1493 32),Z2362,Z3445⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3663,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z948,Z4114,Z948,Z948⟩,Z1773,(R (R Z2643 u113 113) u119 119)⟩,⟨⟨Z451,Z3839,Z451,Z451⟩,(R u70 Z1091 70),(R u70 Z1949 70),(R u120 Z2794 120)⟩,⟨⟨(R Z602 u5 5),Z3945,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1346 u28 28) u59 59),Z2256,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R Z791 u96 96),Z4022,(R Z791 u96 96),(R Z791 u96 96)⟩,(R Z1530 u96 96),(R u63 (R u47 Z2394 47) 63),Z3503⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3563,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z4046,Z858,Z858⟩,(R u1 Z1650 1),(R Z2486 u111 111)⟩,⟨⟨(R u71 Z302 71),Z3737,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z986,Z4140,Z986,Z986⟩,(R Z1824 u44 44),(R u120 Z2679 120)⟩,⟨⟨Z495,Z3881,Z495,Z495⟩,(R Z1158 u119 119),(R u57 Z2074 57),(R u120 Z2911 120)⟩,⟨⟨(R u6 Z651 6),Z3967,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,(R u47 Z2280 47),Z3372⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3596,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z4067,Z889,Z889⟩,Z1710,Z2548⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3773,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1022,Z1852,Z2700⟩,⟨⟨Z526,Z3910,Z526,Z526⟩,(R u57 Z1234 57),(R (R Z2143 u44 44) u58 58),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z691 7),Z3987,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1475 u89 89),Z2343,Z3422⟩⟩,⟨⟨⟨Z164,Z3641,Z164,Z164⟩,⟨Z925,Z4087,Z925,Z925⟩,Z1743,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z425,Z3810,Z425,Z425⟩,(R u6 Z1063 6),(R u6 Z1918 6),Z2771⟩,⟨⟨Z572,Z3928,Z572,Z572⟩,Z1309,Z2205,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u32 Z751 32),Z4005,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1499,Z2369,Z3470⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3690,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z954,Z4118,Z954,Z954⟩,Z1778,Z2647⟩,⟨⟨Z459,Z3858,Z459,Z459⟩,(R u70 Z1100 70),(R u71 Z1997 71),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z612,Z3949,Z612,Z612⟩,Z1354,Z2260,Z3320⟩,⟨⟨(R u1 Z800 1),Z4026,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1572,Z2435,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z4052,Z868,Z868⟩,(R u65 Z1673 65),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z310 71),Z3749,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z992,Z4145,Z992,Z992⟩,Z1828,Z2683⟩,⟨⟨Z503,Z3898,Z503,Z503⟩,(R Z1186 u56 56),(R u57 Z2081 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z664 70),Z3973,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1424 u96 96),(R (R Z2324 u105 105) u111 111),Z3378⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨Z897,Z4071,Z897,Z897⟩,Z1720,Z2557⟩,⟨⟨(R u1 Z373 1),Z3780,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1035,(R (R Z1875 u5 5) u39 39),Z2706⟩,⟨⟨Z532,Z3916,Z532,Z532⟩,Z1274,Z2161,(R Z3104 u122 122)⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z3993,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,(R u32 Z1484 32),Z2351,Z3432⟩⟩,⟨⟨⟨Z190,Z3647,Z190,Z190⟩,⟨Z931,Z4104,Z931,Z931⟩,Z1748,(R u55 Z2595 55)⟩,⟨⟨Z434,Z3817,Z434,Z434⟩,(R u6 Z1071 6),(R u6 Z1924 6),(R u120 Z2781 120)⟩,⟨⟨Z577,Z3934,Z577,Z577⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2221 u111 111) u123 123),(R u125 Z3187 125)⟩,⟨⟨Z761,Z4011,Z761,Z761⟩,Z1513,Z2377,Z3486⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3708,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z964,Z4124,Z964,Z964⟩,Z1786,Z2655⟩,⟨⟨Z468,Z3862,Z468,Z468⟩,Z1110,(R (R Z2034 u39 39) u56 56),(R (R u55 (R Z2829 u39 39) 55) u56 56)⟩,⟨⟨Z622,Z3955,Z622,Z622⟩,(R (R Z1371 u89 89) u123 123),Z2264,Z3324⟩,⟨⟨(R u1 Z809 1),Z4032,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1585 u96 96) u127 127),Z2450,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3534,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z830 65),Z4038,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 (R Z1611 u31 31) 32) u64 64),Z2477⟩,⟨⟨(R u7 Z285 7),Z3716,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z975 u28 28),Z4130,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1799,Z2663⟩,⟨⟨Z477,Z3873,Z477,Z477⟩,(R u55 (R u7 Z1129 7) 55),(R u120 Z2049 120),(R u120 Z2903 120)⟩,⟨⟨(R u6 Z635 6),Z3960,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1404,Z2269,Z3335⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3577,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z4057,Z875,Z875⟩,Z1696,(R u57 Z2505 57)⟩,⟨⟨Z315,Z3757,Z315,Z315⟩,⟨Z1000,Z4153,Z1000,Z1000⟩,Z1841,Z2688⟩,⟨⟨Z512,Z3903,Z512,Z512⟩,(R u57 Z1220 57),Z2124,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u70 Z674 70),Z3980,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1445,Z2335,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3619,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z4079,Z905,Z905⟩,Z1727,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z386 1),Z3787,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1051 u69 69),(R Z1900 u69 69),Z2753⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3921,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u71 Z726 71),Z3998,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,Z2359,Z3439⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3656,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z942,Z4110,Z942,Z942⟩,(R Z1769 u39 39),Z2630⟩,⟨⟨Z446,Z3833,Z446,Z446⟩,Z1079,(R u70 Z1944 70),(R u120 Z2791 120)⟩,⟨⟨Z596,Z3942,Z596,Z596⟩,Z1336,Z2253,Z3302⟩,⟨⟨(R Z786 u96 96),Z4018,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1526,(R u63 (R u47 Z2385 47) 63),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z4042,Z849,Z849⟩,(R u1 Z1644 1),(R Z2483 u111 111)⟩,⟨⟨(R u7 Z295 7),Z3722,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z979,Z4135,Z979,Z979⟩,(R Z1820 u44 44),Z2676⟩,⟨⟨Z484,Z3877,Z484,Z484⟩,(R u71 Z1148 71),(R u57 Z2067 57),(R u120 (R Z2908 u119 119) 120)⟩,⟨⟨(R u6 Z647 6),Z3964,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1411,Z2275,Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3591,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z4063,Z882,Z882⟩,Z1704,Z2542⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3763,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z4160,Z1004,Z1004⟩,Z1849,(R u120 Z2692 120)⟩,⟨⟨Z521,Z3907,Z521,Z521⟩,(R u57 Z1229 57),(R (R Z2140 u44 44) u58 58),Z3097⟩,⟨⟨Z682,Z3984,Z682,Z682⟩,(R Z1453 u61 61),Z2340,Z3413⟩⟩,⟨⟨⟨Z161,Z3632,Z161,Z161⟩,⟨Z919,Z4083,Z919,Z919⟩,Z1736,Z2586⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3803,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1056 u69 69),Z1905,Z2761⟩,⟨⟨Z560,Z3925,Z560,Z560⟩,(R (R Z1295 u28 28) u58 58),(R u47 Z2183 47),Z3178⟩,⟨⟨(R u32 Z745 32),Z4002,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1494 32),Z2366,Z3446⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3665,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z949,Z4115,Z949,Z949⟩,Z1774,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z453,Z3840,Z453,Z453⟩,(R u70 Z1095 70),(R u70 Z1950 70),Z2796⟩,⟨⟨Z607,Z3946,Z607,Z607⟩,(R (R (R Z1347 u28 28) u31 31) u59 59),Z2257,Z3317⟩,⟨⟨Z792,Z4023,Z792,Z792⟩,(R Z1531 u96 96),(R u63 (R u47 Z2398 47) 63),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z4048,Z860,Z860⟩,(R u1 Z1656 1),Z2487⟩,⟨⟨(R u71 Z303 71),Z3742,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z988,Z4141,Z988,Z988⟩,(R Z1825 u44 44),(R u120 Z2680 120)⟩,⟨⟨Z496,Z3895,Z496,Z496⟩,Z1163,(R u57 Z2076 57),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z653 6),Z3968,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1421,Z2283,Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3598,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z4068,Z892,Z892⟩,Z1715,Z2551⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3775,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1025 u5 5),Z1857,(R u55 Z2701 55)⟩,⟨⟨Z527,Z3911,Z527,Z527⟩,(R u57 Z1235 57),Z2154,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z3988,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,Z1481,Z2345,Z3424⟩⟩,⟨⟨⟨Z187,Z3642,Z187,Z187⟩,⟨Z926,Z4088,Z926,Z926⟩,Z1744,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z428,Z3811,Z428,Z428⟩,(R u6 Z1065 6),(R u6 Z1920 6),(R Z2776 u56 56)⟩,⟨⟨Z574,Z3929,Z574,Z574⟩,Z1312,(R (R (R Z2217 u105 105) u111 111) u123 123),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z752,Z4006,Z752,Z752⟩,Z1500,Z2371,Z3472⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3696,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z957,Z4120,Z957,Z957⟩,Z1780,Z2649⟩,⟨⟨Z460,Z3859,Z460,Z460⟩,(R u70 Z1102 70),(R (R Z2005 u111 111) u119 119),(R u55 Z2819 55)⟩,⟨⟨Z613,Z3950,Z613,Z613⟩,Z1356,Z2261,Z3321⟩,⟨⟨(R u1 Z802 1),Z4027,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1582 u96 96) u127 127),(R u47 Z2437 47),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z870,Z4053,Z870,Z870⟩,(R u65 Z1679 65),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z311 71),Z3750,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z994,Z4147,Z994,Z994⟩,Z1830,(R u120 Z2684 120)⟩,⟨⟨Z504,Z3899,Z504,Z504⟩,(R u120 Z1193 120),(R u57 Z2083 57),Z3052⟩,⟨⟨(R u70 Z667 70),Z3974,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1426 u96 96),Z2329,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3615,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z4072,Z898,Z898⟩,Z1721,Z2560⟩,⟨⟨(R u1 Z376 1),Z3782,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1037,(R (R Z1876 u5 5) u39 39),Z2707⟩,⟨⟨Z538,Z3917,Z538,Z538⟩,Z1275,(R (R Z2164 u105 105) u122 122),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u71 Z714 71),Z3994,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1485 32),Z2353,Z3433⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3651,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z933,Z4105,Z933,Z933⟩,Z1749,(R u55 Z2601 55)⟩,⟨⟨Z437,Z3823,Z437,Z437⟩,(R u6 Z1073 6),(R u6 Z1925 6),(R u120 Z2782 120)⟩,⟨⟨Z578,Z3935,Z578,Z578⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z2222 u105 105) u111 111) u123 123),(R u125 Z3193 125)⟩,⟨⟨Z766,Z4012,Z766,Z766⟩,Z1514,Z2379,Z3488⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3710,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z967,Z4125,Z967,Z967⟩,Z1789,Z2656⟩,⟨⟨Z469,Z3863,Z469,Z469⟩,(R u7 Z1116 7),(R (R Z2035 u39 39) u56 56),(R u120 Z2896 120)⟩,⟨⟨Z625,Z3956,Z625,Z625⟩,(R (R Z1372 u89 89) u123 123),Z2265,Z3327⟩,⟨⟨(R u1 Z811 1),Z4033,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1601 32),(R (R Z2461 u44 44) u64 64),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4039,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),Z2478⟩,⟨⟨(R u7 Z286 7),Z3718,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z976 u28 28),Z4132,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1803,Z2667⟩,⟨⟨Z478,Z3874,Z478,Z478⟩,(R u71 Z1139 71),(R u120 Z2051 120),(R u120 Z2904 120)⟩,⟨⟨(R u6 Z638 6),Z3961,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1405,Z2271,Z3337⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3578,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z4058,Z876,Z876⟩,Z1698,(R u57 Z2506 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3759,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z4155,Z1001,Z1001⟩,Z1846,Z2689⟩,⟨⟨Z513,Z3904,Z513,Z513⟩,(R u57 Z1223 57),Z2126,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3981,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1450 u31 31) u61 61),Z2336,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3620,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z4080,Z907,Z907⟩,Z1730,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z396 65),Z3789,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1053 u69 69),(R Z1901 u69 69),Z2758⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3922,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1292 u28 28) u58 58),(R Z2169 u122 122),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u71 Z729 71),Z3999,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,Z2360,Z3441⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3658,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z945,Z4111,Z945,Z945⟩,(R Z1771 u39 39),(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨Z448,Z3835,Z448,Z448⟩,(R u70 Z1086 70),(R u70 Z1946 70),(R u120 Z2792 120)⟩,⟨⟨Z599,Z3943,Z599,Z599⟩,(R (R (R Z1344 u28 28) u31 31) u59 59),Z2254,(R u120 Z3304 120)⟩,⟨⟨(R Z789 u96 96),Z4020,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1528 u96 96),(R u63 (R u47 Z2388 47) 63),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3559,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z854,Z4043,Z854,Z854⟩,(R u1 Z1647 1),(R Z2484 u111 111)⟩,⟨⟨(R (R u7 (R Z298 u5 5) 7) u39 39),Z3724,(R (R u7 (R Z298 u5 5) 7) u39 39),(R (R u7 (R Z298 u5 5) 7) u39 39)⟩,⟨Z982,Z4137,Z982,Z982⟩,(R Z1821 u44 44),Z2677⟩,⟨⟨Z490,Z3878,Z490,Z490⟩,(R u71 Z1150 71),(R u57 Z2070 57),(R u120 (R Z2909 u119 119) 120)⟩,⟨⟨(R u6 Z648 6),Z3965,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,Z2276,Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3593,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z4065,Z884,Z884⟩,Z1705,Z2545⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3764,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1013,Z4165,Z1013,Z1013⟩,Z1850,Z2693⟩,⟨⟨Z522,Z3908,Z522,Z522⟩,(R u57 Z1231 57),(R (R Z2141 u44 44) u58 58),Z3098⟩,⟨⟨Z686,Z3985,Z686,Z686⟩,(R (R Z1454 u31 31) u61 61),Z2341,Z3415⟩⟩,⟨⟨⟨Z162,Z3633,Z162,Z162⟩,⟨Z921,Z4084,Z921,Z921⟩,Z1741,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z421,Z3806,Z421,Z421⟩,Z1057,(R u6 Z1912 6),Z2762⟩,⟨⟨Z569,Z3926,Z569,Z569⟩,Z1306,(R u47 Z2188 47),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z746,Z4003,Z746,Z746⟩,(R u32 Z1496 32),Z2367,Z3458⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3670,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z4116,Z951,Z951⟩,Z1775,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z454,Z3841,Z454,Z454⟩,(R u70 Z1097 70),(R u70 Z1951 70),Z2797⟩,⟨⟨Z609,Z3947,Z609,Z609⟩,(R (R Z1348 u31 31) u59 59),Z2258,Z3318⟩,⟨⟨(R u1 Z795 1),Z4024,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1533 u96 96),(R u63 (R u47 Z2401 47) 63),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z4049,Z863,Z863⟩,Z1661,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z308 71),Z3743,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z989,Z4142,Z989,Z989⟩,Z1826,Z2681⟩,⟨⟨Z500,Z3896,Z500,Z500⟩,(R u32 Z1168 32),(R u57 Z2078 57),(R u57 Z2927 57)⟩,⟨⟨Z656,Z3969,Z656,Z656⟩,(R Z1422 u96 96),(R u47 Z2289 47),Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3602,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z4069,Z894,Z894⟩,Z1716,Z2553⟩,⟨⟨Z368,Z3776,Z368,Z368⟩,(R Z1027 u5 5),Z1869,(R u55 Z2703 55)⟩,⟨⟨Z528,Z3912,Z528,Z528⟩,Z1237,Z2156,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3991,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1482 32),Z2346,Z3425⟩⟩,⟨⟨⟨Z188,Z3644,Z188,Z188⟩,⟨Z928,Z4102,Z928,Z928⟩,Z1745,(R Z2593 u122 122)⟩,⟨⟨Z431,Z3813,Z431,Z431⟩,(R u6 Z1067 6),(R u6 Z1921 6),(R Z2777 u56 56)⟩,⟨⟨Z575,Z3930,Z575,Z575⟩,(R Z1316 u89 89),(R (R (R Z2219 u105 105) u111 111) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u32 Z755 32),Z4009,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1506,Z2372,Z3475⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3701,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z958,Z4121,Z958,Z958⟩,Z1783,Z2650⟩,⟨⟨Z463,Z3860,Z463,Z463⟩,(R u70 Z1103 70),Z2011,(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z618,Z3951,Z618,Z618⟩,Z1365,Z2262,Z3322⟩,⟨⟨(R u1 Z806 1),Z4029,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1583 u96 96) u127 127),(R u47 Z2439 47),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z871,Z4054,Z871,Z871⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z312 71),Z3753,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z995,Z4148,Z995,Z995⟩,Z1836,(R u120 Z2685 120)⟩,⟨⟨Z506,Z3900,Z506,Z506⟩,(R u120 Z1196 120),Z2086,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z668 70),Z3975,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1427 u96 96),Z2330,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3616,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,Z4074,Z900,Z900⟩,Z1722,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z377 1),Z3783,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1041,Z1880,(R u55 Z2713 55)⟩,⟨⟨(R Z548 u28 28),Z3918,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1277,(R Z2165 u105 105),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u71 Z717 71),Z3995,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,Z2356,Z3434⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3652,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z935,Z4106,Z935,Z935⟩,Z1754,(R u55 Z2607 55)⟩,⟨⟨Z440,Z3824,Z440,Z440⟩,(R u6 Z1074 6),(R u70 Z1935 70),(R u120 Z2783 120)⟩,⟨⟨Z579,Z3936,Z579,Z579⟩,(R (R Z1320 u89 89) u122 122),Z2250,(R u125 Z3194 125)⟩,⟨⟨Z769,Z4015,Z769,Z769⟩,Z1516,Z2380,Z3489⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3712,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z970,Z4126,Z970,Z970⟩,Z1794,Z2657⟩,⟨⟨Z472,Z3864,Z472,Z472⟩,(R u55 (R u7 Z1120 7) 55),(R u120 Z2043 120),(R u120 Z2897 120)⟩,⟨⟨(R Z627 u69 69),Z3957,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1373 u123 123),Z2266,Z3328⟩,⟨⟨Z814,Z4034,Z814,Z814⟩,(R u32 (R (R Z1608 u28 28) u31 31) 32),Z2472,Z3522⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458733 ok2458733)
