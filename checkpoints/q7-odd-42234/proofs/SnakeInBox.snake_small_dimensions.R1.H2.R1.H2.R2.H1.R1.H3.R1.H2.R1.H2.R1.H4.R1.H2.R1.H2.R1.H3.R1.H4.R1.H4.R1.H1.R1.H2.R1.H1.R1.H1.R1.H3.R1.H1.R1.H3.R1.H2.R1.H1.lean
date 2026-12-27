import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2453679 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1711438235534458940) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 10201653272) (lf 125906229502117) (lf 125906229502117)) (lf 68723570810925) (lf 68725987057693)) (node (node (lf 1433745) (lf 3227913) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 10201251864) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 13134568226422340206660)) (node (node (lf 711652314142883974) (lf 3309887) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1466419) (lf 14630469718) (lf 1466419) (lf 1466419)) (lf 1053962173398212802) (lf 1925227)) (node (node (lf 4228128799) (lf 3539315) (lf 4228128799) (lf 4228128799)) (lf 66524279136297) (lf 51132995624981) (lf 17114718439))) (node (node (node (lf 873787397950718084) (lf 1720445434923434046) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100616656707747) (lf 1106016) (lf 100616656707747) (lf 100616656707747)) (lf 4228341815) (lf 1135028616360984732)) (node (node (lf 1712273) (lf 3277077) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 125355600674856) (lf 3288703013) (lf 3288703013)) (lf 125907840311491) (lf 61029942616135)) (node (node (lf 828746454143238280) (lf 3342667) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12282388643) (lf 15435874400) (lf 12282388643) (lf 12282388643)) (lf 15906480325) (lf 131407411962027)) (node (node (lf 14966841503) (lf 3506557) (lf 14966841503) (lf 14966841503)) (lf 136901614297257) (lf 6376054855) (lf 16040960177))) (node (node (node (lf 1237127) (lf 1148553160883421374) (lf 1237127) (lf 1237127)) (node (lf 31338833174565) (lf 11275477032) (lf 31338833174565) (lf 31338833174565)) (lf 105015911309471) (lf 122610177917086)) (node (node (lf 14161240211) (lf 3309863) (lf 14161240211) (lf 14161240211)) (node (lf 15906349229) (lf 138550545711156) (lf 15906349229) (lf 15906349229)) (lf 14027382981) (lf 9076870068535266394278)) (node (node (lf 120409073885339) (lf 3318163) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973625493) (lf 139653681234026) (lf 101716973625493) (lf 101716973625493)) (lf 13893198023) (lf 13429720636300764741676)) (node (node (lf 6644129827) (lf 11274616837) (lf 6644129827) (lf 6644129827)) (lf 11584834534455804051482) (lf 8120967193) (lf 1153051262549885104))) (node (node (node (lf 1679505) (lf 141304291885304) (lf 1679505) (lf 1679505)) (node (lf 97318121808009) (lf 15302008932) (lf 97318121808009) (lf 97318121808009)) (lf 11806492702015303909424) (lf 7181459523)) (node (node (lf 117110136316053) (lf 3309873) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 12483035194) (lf 16040468655) (lf 16040468655)) (lf 58829979607107) (lf 16712016103)) (node (node (lf 6241361941) (lf 3211625) (lf 6241361941) (lf 6241361941)) (lf 105015642742935) (lf 5704933395) (lf 139104127590605)) (node (node (lf 55528894275619) (lf 15301640197) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844155546) (lf 120410684874907) (lf 17114783927)))) (node (node (node (node (lf 286739) (lf 14020102025498287898684) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 12080701492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665309) (lf 121510733455565)) (node (node (lf 1695879) (lf 3260685) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 126454038577176) (lf 129205167038635) (lf 129205167038635)) (lf 15235375299) (lf 13134568226422339960868)) (node (node (lf 1253401) (lf 3440961) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 15704342614) (lf 3557187603) (lf 3557187603)) (lf 7315497035) (lf 59930565173291)) (node (node (lf 6375596059) (lf 3424633) (lf 6375596059) (lf 6375596059)) (lf 8120639541) (lf 51132995510293) (lf 17114718383))) (node (node (node (lf 303109) (lf 141304358953183) (lf 303109) (lf 303109)) (node (lf 127005875314855) (lf 15436144742) (lf 127005875314855) (lf 127005875314855)) (lf 4228309039) (lf 69825498701911)) (node (node (lf 1812127763) (lf 3162395) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 138549740404776) (lf 7315234853) (lf 7315234853)) (lf 15369674949) (lf 13208364209916567371846)) (node (node (lf 50029859676187) (lf 3227987) (lf 50029859676187) (lf 50029859676187)) (node (lf 6863008549520194945170) (lf 17046683744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5436465227) (lf 1071986469458690218)) (node (node (lf 6509830173) (lf 3408255) (lf 6509830173) (lf 6509830173)) (lf 136901614280857) (lf 52232641470487) (lf 17248936113))) (node (node (node (lf 9739988966106397196292) (lf 8658083965) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 89462576903014139050622984) (lf 12215001142) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551833775) (lf 53332690051105)) (node (node (lf 46732801122323) (lf 3522857) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 12214517814) (lf 3288719399) (lf 3288719399)) (lf 15638077637) (lf 9076870067985174806694)) (node (node (lf 120409073868947) (lf 3490145) (lf 120409073868947) (lf 120409073868947)) (lf 828761849185206420) (lf 16040714439) (lf 15906726093)) (node (node (lf 12013838499) (lf 12214255621) (lf 12013838499) (lf 12013838499)) (lf 105016045559987) (lf 51133398278171) (lf 203416228479026))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 15704662122) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806492700915523780640) (lf 15369789603)) (node (node (lf 7822230220957683957892) (lf 3424565) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 136351925076026) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 136904835915945)) (node (node (lf 12684861595) (lf 3178861) (lf 12684861595) (lf 12684861595)) (lf 9076653869361651925142) (lf 6107586627) (lf 69826438324327)) (node (node (lf 55528894341157) (lf 15704342533) (lf 55528894341157) (lf 55528894341157)) (lf 4094124085) (lf 990912328639266970) (lf 1693423836756508728)))) (node (node (node (node (lf 1335429) (lf 140754468831452) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 12483354682) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971885) (lf 139103053766813)) (node (node (lf 927837191354318982) (lf 3211535) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 139648178307096) (lf 129205167022243) (lf 129205167022243)) (lf 55531042021443) (lf 128108474179749)) (node (node (lf 3825410069) (lf 3424579) (lf 3825410069) (lf 3825410069)) (node (lf 3959840803) (lf 14630518874) (lf 3959840803) (lf 3959840803)) (lf 14027432139) (lf 13355938164705535475754)) (node (node (lf 10805829783) (lf 3539321) (lf 10805829783) (lf 10805829783)) (lf 3825541145) (lf 121510330671253) (lf 140203773485263))) (node (node (node (lf 1351813) (lf 140204310388959) (lf 1351813) (lf 1351813)) (node (lf 127005875364007) (lf 16644104312) (lf 127005875364007) (lf 127005875364007)) (lf 8523341855) (lf 69825364451407)) (node (node (lf 10134659219) (lf 3178785) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 116560312827956) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 13208364209366475784230)) (node (node (lf 50031738707987) (lf 3424599) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661720085) (lf 138553766936676) (lf 33538661720085) (lf 33538661720085)) (lf 7449731147) (lf 1941613)) (node (node (lf 88521156264080) (lf 3539327) (lf 88521156264080) (lf 88521156264080)) (lf 1116994424628740248) (lf 8120885333) (lf 17248886993))) (node (node (node (lf 368657) (lf 70926889590881) (lf 368657) (lf 368657)) (node (lf 89464347826477860678565896) (lf 14228267092) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1144019321196298398) (lf 1859683)) (node (node (lf 83417800140907063963435012) (lf 3260715) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 126456051843126) (lf 4228243499) (lf 4228243499)) (lf 114362498449544) (lf 66527500754985)) (node (node (lf 1286173) (lf 3424613) (lf 1286173) (lf 1286173)) (lf 11437260579666835947558) (lf 1513254010252525584) (lf 130307900350637)) (node (node (lf 15235080355) (lf 14227767301) (lf 15235080355) (lf 15235080355)) (lf 103916399648923) (lf 12765570287955625000986) (lf 1859795))) (node (node (node (lf 253969) (lf 3326211) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 16912621692) (lf 58827831877675) (lf 58827831877675)) (lf 5570601027) (lf 15772442819)) (node (node (lf 47832446984211) (lf 3408183) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 119860995244116) (lf 1450033) (lf 1450033)) (lf 129207314784459) (lf 15638241449)) (node (node (lf 14832378013) (lf 3285391) (lf 14832378013) (lf 14832378013)) (lf 1515577) (lf 14295916739) (lf 69826438324271)) (node (node (lf 99517145063587) (lf 16912449541) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860085) (lf 53332555817037) (lf 140754200477928)))) (node (node (node (node (lf 1597575) (lf 139104060407996) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 1106006) (lf 56628540203047) (lf 56628540203047)) (lf 1135011022429913244) (lf 995415378645057692)) (node (node (lf 663569) (lf 3326223) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 116559507521576) (lf 1417261) (lf 1417261)) (lf 13758931139) (lf 1044961022799544484)) (node (node (lf 101715094462601) (lf 3342661) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550840499) (lf 136354072559706) (lf 12550840499) (lf 12550840499)) (lf 14027432133) (lf 131407546245291)) (node (node (lf 12819095707) (lf 3391869) (lf 12819095707) (lf 12819095707)) (lf 101717107974313) (lf 117112082825364) (lf 9372022478413690945710))) (node (node (node (lf 188423) (lf 1153061708850118878) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 17046757502) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216672815) (lf 105784551419033653416149022)) (node (node (lf 10403111059) (lf 3227941) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 125356405981236) (lf 12685025453) (lf 12685025453)) (lf 15503777987) (lf 127008828350631)) (node (node (lf 102815008792731) (lf 3440987) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 138553901154406) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448523) (lf 68726792478797)) (node (node (lf 6644080675) (lf 1089553) (lf 6644080675) (lf 6644080675)) (lf 34638710399027) (lf 8120885273) (lf 1153052362330144944))) (node (node (node (lf 630829) (lf 141304359002361) (lf 630829) (lf 630829)) (node (lf 97318121824393) (lf 14630920282) (lf 97318121824393) (lf 97318121824393)) (lf 4228358193) (lf 6778806307)) (node (node (lf 117108525670547) (lf 3178801) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 139650191573046) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 15638257893)) (node (node (lf 6241361947) (lf 3408231) (lf 6241361947) (lf 6241361947)) (lf 11437260579116744491030) (lf 1728595) (lf 15906676941)) (node (node (lf 1351717) (lf 14630469637) (lf 1351717) (lf 1351717)) (lf 105015911211163) (lf 122610379350219) (lf 17114800375))) (node (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 98966247473176) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13356277955) (lf 57731139264549)) (node (node (lf 87421443301523) (lf 3391803) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702701) (lf 128657088397396) (lf 11879702701) (lf 11879702701)) (lf 129207314768067) (lf 2040041)) (node (node (lf 8117414157133615939732) (lf 3391859) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136309) (lf 981901281160872082) (lf 16040943847)) (node (node (lf 125906229436579) (lf 139271) (lf 125906229436579) (lf 125906229436579)) (lf 4094074909) (lf 68725718605901) (lf 140754200363192))))) (node (node (node (node (node (lf 155655) (lf 1711438235534327868) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 11274616839) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723570810909) (lf 68725718556749)) (node (node (lf 1695889) (lf 3178765) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 119856968712216) (lf 129204361732267) (lf 129204361732267)) (lf 14161600707) (lf 13134568226422340206628)) (node (node (lf 819738705199775878) (lf 3350935) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3691421747) (lf 786518) (lf 3691421747) (lf 3691421747)) (lf 1679437) (lf 61030211084363)) (node (node (lf 6375612447) (lf 3252619) (lf 6375612447) (lf 6375612447)) (lf 66524279136281) (lf 46734814781461) (lf 16040911055))) (node (node (node (lf 1089541) (lf 1720445434923302974) (lf 1089541) (lf 1089541)) (node (lf 127004935774371) (lf 15301640199) (lf 127004935774371) (lf 127004935774371)) (lf 4228341807) (lf 1826911)) (node (node (lf 1543675923) (lf 3293461) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 126455112319016) (lf 4094042157) (lf 4094042157)) (lf 125908377182403) (lf 61029808365639)) (node (node (lf 828750302635278472) (lf 3178833) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12282388627) (lf 15704342624) (lf 12282388627) (lf 12282388627)) (lf 15906611405) (lf 131407411765419)) (node (node (lf 8191210140627843104918) (lf 3539325) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297241) (lf 6376054807) (lf 17248936169))) (node (node (node (lf 1368199) (lf 2105473) (lf 1368199) (lf 1368199)) (node (lf 57727112241189) (lf 12080021521) (lf 57727112241189) (lf 57727112241189)) (lf 140200551866551) (lf 139652943790238)) (node (node (lf 7748434236364146507923) (lf 3408169) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15637995717) (lf 8781695141208057757862)) (node (node (lf 102815008776339) (lf 3342687) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 138555109113976) (lf 103915996881045) (lf 103915996881045)) (lf 14966972619) (lf 13429788191944845393964)) (node (node (lf 87650737709102135901454371) (lf 11275378728) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11584834534455803985946) (lf 1794139) (lf 811091))) (node (node (node (lf 1286277) (lf 3162371) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 15435874321) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806492702015303909408) (lf 15504023779)) (node (node (lf 117110136348821) (lf 3195187) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 125356808634426) (lf 11745452199) (lf 11745452199)) (lf 12175256455500821782594) (lf 1908967)) (node (node (lf 6241624093) (lf 3359083) (lf 6241624093) (lf 6241624093)) (lf 135802505322663) (lf 6107619411) (lf 139104127590573)) (node (node (lf 29140078370853) (lf 15301910628) (lf 29140078370853) (lf 29140078370853)) (lf 846779546229620890) (lf 999920078253867210) (lf 16577781943)))) (node (node (node (node (lf 548883) (lf 141304224653533) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 12214255623) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021045) (lf 139103053766869)) (node (node (lf 1433759) (lf 3293453) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 128653061865496) (lf 102816082649251) (lf 102816082649251)) (lf 8338874188302428700867) (lf 128108474425541)) (node (node (lf 18143619768341) (lf 3473729) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959873587) (lf 16643981398) (lf 3959873587) (lf 3959873587)) (lf 6241755205) (lf 59930564976683)) (node (node (lf 4228112407) (lf 3449251) (lf 4228112407) (lf 4228112407)) (lf 31339638497305) (lf 12544200348022960848916) (lf 140203773485287))) (node (node (node (lf 565253) (lf 141304358953151) (lf 565253) (lf 565253)) (node (lf 100617059360931) (lf 15704342535) (lf 100617059360931) (lf 100617059360931)) (lf 4228309023) (lf 69825498701903)) (node (node (lf 5570224147) (lf 3195163) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 139649252048936) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 13208364209916567371814)) (node (node (lf 50029725442067) (lf 3424597) (lf 50029725442067) (lf 50029725442067)) (node (lf 1482805) (lf 126459138850916) (lf 1482805) (lf 1482805)) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 6509830169) (lf 3441023) (lf 6509830169) (lf 6509830169)) (lf 136901614182553) (lf 47834326425623) (lf 17248919785))) (node (node (node (lf 11342651529) (lf 70927023808609) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826477860678582308) (lf 12482723857) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551833759) (lf 6510338081)) (node (node (lf 29139004497941) (lf 3162411) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 119858981978166) (lf 4228259887) (lf 4228259887)) (lf 14027366537) (lf 1908841)) (node (node (lf 837756402579759250) (lf 3514795) (lf 837756402579759250) (lf 837756402579759250)) (lf 846776247694688404) (lf 16040845519) (lf 15906726061)) (node (node (lf 15235063971) (lf 12214902838) (lf 15235063971) (lf 15235063971)) (lf 105016045559979) (lf 51133398212635) (lf 2023651))) (node (node (node (lf 1679517) (lf 3227907) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 16643981329) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1597507) (lf 15772475619)) (node (node (lf 7822230220957885309060) (lf 3473717) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 138550948364346) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 15638257833)) (node (node (lf 14832345243) (lf 3195245) (lf 14832345243) (lf 14832345243)) (lf 9076626847213796245654) (lf 6107586579) (lf 61030076833871)) (node (node (lf 88253503491431971867082756) (lf 15704563818) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8389107771) (lf 999919527894007962) (lf 141303956299961)))) (node (node (node (node (lf 1597573) (lf 140754468831420) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 14227767303) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971869) (lf 139103053717709)) (node (node (lf 139273) (lf 3244303) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 98967321215016) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 84122774184073) (lf 3178821) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959840787) (lf 125358956118106) (lf 3959840787) (lf 3959840787)) (lf 13758980293) (lf 13355929156955920744490)) (node (node (lf 12819112095) (lf 3187075) (lf 12819112095) (lf 12819112095)) (lf 8120639529) (lf 120960574963908) (lf 140203773485231))) (node (node (node (lf 1613957) (lf 140204310388927) (lf 1613957) (lf 1613957)) (node (lf 6715398561535624495238) (lf 16912449543) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705591) (lf 69825364451359)) (node (node (lf 10403094675) (lf 3277089) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 12080300084) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 128108608643239)) (node (node (lf 10404224882845128286226) (lf 3473751) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782372) (lf 139653278580836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6375989319) (lf 68726792478821)) (node (node (lf 1335331) (lf 57349) (lf 1335331) (lf 1335331)) (lf 1116994424628641944) (lf 5839167513) (lf 17248886961))) (node (node (node (lf 630801) (lf 8658067577) (lf 630801) (lf 630801)) (node (lf 97318121824421) (lf 704529) (lf 97318121824421) (lf 97318121824421)) (lf 1144019321196232862) (lf 6913040483)) (node (node (lf 83418980732527781374738436) (lf 3309867) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 128655075131446) (lf 7449468971) (lf 7449468971)) (lf 127556637982856) (lf 66527500738601)) (node (node (lf 2214830107) (lf 3457381) (lf 2214830107) (lf 2214830107)) (lf 11437260579666835947542) (lf 14027448525) (lf 139104127639757)) (node (node (lf 12013887651) (lf 14228168788) (lf 12013887651) (lf 12013887651)) (lf 103916399583387) (lf 12765570287955624935450) (lf 1859763))) (node (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (node (lf 58827026554915) (lf 17046683665) (lf 58827026554915) (lf 58827026554915)) (lf 5570617411) (lf 15772442787)) (node (node (lf 47832447049751) (lf 3424567) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719401) (lf 14227865684) (lf 3288719401) (lf 3288719401)) (lf 120410416439491) (lf 16712016101)) (node (node (lf 12684861589) (lf 3309935) (lf 12684861589) (lf 12684861589)) (lf 3825655861) (lf 14295916691) (lf 69826438291535)) (node (node (lf 125905424130211) (lf 16912523388) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860077) (lf 68725987057755) (lf 1153058410315186360)))) (node (node (node (node (lf 1335443) (lf 2089087) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 14630469639) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1135011022429847708) (lf 1135028616763703452)) (node (node (lf 1187977) (lf 3178773) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 11274993704) (lf 3288703019) (lf 3288703019)) (lf 14295802051) (lf 1062975421309026468)) (node (node (lf 101715094446217) (lf 3227975) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148170915) (lf 138553095848026) (lf 12148170915) (lf 12148170915)) (lf 14832771277) (lf 130307900334251)) (node (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (lf 101717107974297) (lf 990909030104334484) (lf 16040960233))) (node (node (node (lf 319495) (lf 1153061708850118846) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 10200743953) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216672799) (lf 140202699612367)) (node (node (lf 12013723795) (lf 3309861) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 126455917625396) (lf 15906250925) (lf 15906250925)) (lf 15503843527) (lf 135805726941383)) (node (node (lf 120407194837147) (lf 3490139) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608667668) (lf 139653412798566) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448519) (lf 68726792478765)) (node (node (lf 2886000675) (lf 1187973) (lf 2886000675) (lf 2886000675)) (lf 33539064422427) (lf 8120967253) (lf 1071986469257216176))) (node (node (node (lf 9887797121271134814212) (lf 17249067261) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335497) (lf 786449) (lf 101716168335497) (lf 101716168335497)) (lf 4228325409) (lf 7181492323)) (node (node (lf 117110136283283) (lf 3211569) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (lf 50032947060803) (lf 136904835916005)) (node (node (lf 4093911069) (lf 3424615) (lf 4093911069) (lf 4093911069)) (lf 101717107957927) (lf 5839167571) (lf 15906676909)) (node (node (lf 29139809902627) (lf 14630821978) (lf 29139809902627) (lf 29139809902627)) (lf 102816351084699) (lf 122610379350171) (lf 16712130791))) (node (node (node (lf 647215) (lf 3547567) (lf 647215) (lf 647215)) (node (lf 10994736874783114616866) (lf 100065759117336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624713411) (lf 59930162520101)) (node (node (lf 100615582834835) (lf 3440955) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702697) (lf 136353669906516) (lf 11879702697) (lf 11879702697)) (lf 981897982156300482) (lf 16712016041)) (node (node (lf 1302559) (lf 3424627) (lf 1302559) (lf 1302559)) (lf 3825655849) (lf 1744981) (lf 17114718443)) (node (node (lf 99517413531813) (lf 1105937) (lf 99517413531813) (lf 99517413531813)) (lf 8389107765) (lf 68725718605853) (lf 2072701))))) (node (node (node (node (node (lf 286727) (lf 14020102025498287898684) (lf 286727) (lf 286727)) (node (lf 8412490009117514285188) (lf 11275395112) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 95509714816837451367415836) (lf 68725718556701)) (node (node (lf 1302663) (lf 3195149) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 10201333784) (lf 102815948431523) (lf 102815948431523)) (lf 15235342531) (lf 13134550210374361710628)) (node (node (lf 819742003801809030) (lf 3375425) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3959857203) (lf 15301640278) (lf 3959857203) (lf 3959857203)) (lf 5436448843) (lf 61030211084331)) (node (node (lf 2080595991) (lf 3375481) (lf 2080595991) (lf 2080595991)) (lf 3825639465) (lf 6241820741) (lf 16040911023))) (node (node (node (lf 73733) (lf 14093889002892771967038) (lf 73733) (lf 73733)) (node (lf 100617059377319) (lf 15301927012) (lf 100617059377319) (lf 100617059377319)) (lf 4228341791) (lf 53332690034775)) (node (node (lf 1812111379) (lf 3227927) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 128654135607336) (lf 7315267629) (lf 7315267629)) (lf 14295867589) (lf 61029808365607)) (node (node (lf 828750302635262088) (lf 3211601) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12550824099) (lf 16643981408) (lf 12550824099) (lf 12550824099)) (lf 8707854109071898132676) (lf 129207851638955)) (node (node (lf 1318945) (lf 3359103) (lf 1318945) (lf 1318945)) (lf 101716973658265) (lf 5839052823) (lf 16040927409))) (node (node (node (lf 1630343) (lf 70927023841401) (lf 1630343) (lf 1630343)) (node (lf 31339370061861) (lf 12080783412) (lf 31339370061861) (lf 31339370061861)) (lf 140200551866543) (lf 139652943691934)) (node (node (lf 1220629) (lf 3424553) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 102266795671606) (lf 1433647) (lf 1433647)) (lf 13356277897) (lf 9076843046387410583718)) (node (node (lf 120407194820755) (lf 3375457) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571364) (lf 139654620758136) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040714443) (lf 15906726117)) (node (node (lf 11208532131) (lf 12080021509) (lf 11208532131) (lf 11208532131)) (lf 11584825526706189451290) (lf 52233044189211) (lf 811059))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123428) (lf 15436226662) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806492702015303843872) (lf 15772459235)) (node (node (lf 6641530511650192507012) (lf 3375413) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 126456320278586) (lf 12819226795) (lf 12819226795)) (lf 12175328513094859710530) (lf 15638257833)) (node (node (lf 10805813403) (lf 3391851) (lf 10805813403) (lf 10805813403)) (lf 7010591510958326464662) (lf 5839151171) (lf 9298226494919463764140)) (node (node (lf 55528357437477) (lf 15435874309) (lf 55528357437477) (lf 55528357437477)) (lf 855786745484361882) (lf 999920078253867162) (lf 1144050661371723958)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224653501) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 12214919222) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 121510733455517)) (node (node (lf 1695903) (lf 3326221) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 136349643374616) (lf 129204361715875) (lf 129204361715875)) (lf 1613893) (lf 130307497681093)) (node (node (lf 1677910037) (lf 3522881) (lf 1677910037) (lf 1677910037)) (node (lf 3691405347) (lf 16912449622) (lf 3691405347) (lf 3691405347)) (lf 7315497029) (lf 61030076801067)) (node (node (lf 6375858207) (lf 3473785) (lf 6375858207) (lf 6375858207)) (lf 66524279119913) (lf 121510330785989) (lf 131407411994831))) (node (node (node (lf 1122437) (lf 141304358887615) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 15704580202) (lf 127005338427555) (lf 127005338427555)) (lf 8523341879) (lf 69825498701855)) (node (node (lf 3422773267) (lf 3244315) (lf 3422773267) (lf 3422773267)) (node (lf 90673421238059478307651620) (lf 100067638165556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8412670172895966150788) (lf 13208337187768711561254)) (node (node (lf 50031738724379) (lf 3359063) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638579237) (lf 128658162139236) (lf 31339638579237) (lf 31339638579237)) (lf 7449747535) (lf 1062978719843958954)) (node (node (lf 87046200935750735069642768) (lf 3473791) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 833265998702641304) (lf 12617996332616565440534) (lf 17248919761))) (node (node (node (lf 6198790635083801870468) (lf 8658083961) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826474012186542088) (lf 12483436602) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 860289795624386718) (lf 8657838173)) (node (node (lf 46732801155093) (lf 3195179) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 12214599734) (lf 7449485359) (lf 7449485359)) (lf 15637979273) (lf 66527500755045)) (node (node (lf 981871590655615122) (lf 3375461) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 139104127639781)) (node (node (lf 11476983971) (lf 12482723845) (lf 11476983971) (lf 11476983971)) (lf 105016045559963) (lf 50033349713947) (lf 2023635))) (node (node (node (lf 1679533) (lf 3260675) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 16644186232) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4765294659) (lf 15504007363)) (node (node (lf 1237015) (lf 3522869) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 139650460008506) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 16712016101)) (node (node (lf 10805813397) (lf 3309933) (lf 10805813397) (lf 10805813397)) (lf 9076653869361651826838) (lf 102157552558725185994768402) (lf 61030076833839)) (node (node (lf 88255274378863047984037892) (lf 16643981317) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 33539064504365) (lf 1810525) (lf 136905775456441)))) (node (node (node (node (lf 1204359) (lf 140754468700348) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 14228185172) (lf 56628540153895) (lf 56628540153895)) (lf 851282596235411612) (lf 139103053717661)) (node (node (lf 270353) (lf 3260687) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 100066832859176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11953868503918561476612) (lf 1062977070778040516)) (node (node (lf 101715094462613) (lf 3195205) (lf 101715094462613) (lf 101715094462613)) (node (lf 92484965266054652776169490) (lf 126458467762266) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14832738507) (lf 13355938164155175485482)) (node (node (lf 14966595743) (lf 3219847) (lf 14966595743) (lf 14966595743)) (lf 8120639513) (lf 990909030104334484) (lf 140203773452495))) (node (node (node (lf 1105927) (lf 140204310257855) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 16912539772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705583) (lf 69825364418639)) (node (node (lf 12013707411) (lf 3424547) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 119858847760436) (lf 15906218155) (lf 15906218155)) (lf 12027664488512300269574) (lf 131407143526599)) (node (node (lf 10404368998033204142098) (lf 3359067) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782356) (lf 128658296356966) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731143) (lf 59930565189709)) (node (node (lf 2617548835) (lf 1089543) (lf 2617548835) (lf 2617548835)) (lf 1116994424494424216) (lf 8120967255) (lf 17248690353))) (node (node (node (lf 368669) (lf 8658067553) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 1187926) (lf 101716168335525) (lf 101716168335525)) (lf 1144019320927797406) (lf 7181475939)) (node (node (lf 99516071190675) (lf 3326251) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (lf 127557309087880) (lf 1621361843598311464)) (node (node (lf 1946378261) (lf 3539301) (lf 1946378261) (lf 1946378261)) (lf 11437233557518980268054) (lf 1712335) (lf 139104127639725)) (node (node (lf 15235113123) (lf 704517) (lf 15235113123) (lf 15235113123)) (lf 105015911276715) (lf 12765570287405265141786) (lf 1728691))) (node (node (node (lf 647185) (lf 3416479) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 17046839422) (lf 58827831894059) (lf 58827831894059)) (lf 6644392003) (lf 8634112179769926238370)) (node (node (lf 84022336846697872777953286) (lf 3522871) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3288703017) (lf 125358553464916) (lf 3288703017) (lf 3288703017)) (lf 129206509461699) (lf 136904835899561)) (node (node (lf 14832345237) (lf 3482023) (lf 14832345237) (lf 14832345237)) (lf 31339772813353) (lf 14698569923) (lf 69826438291503)) (node (node (lf 99517413499043) (lf 17046683653) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860061) (lf 53332555816989) (lf 140754200477880)))) (node (node (node (node (lf 1597587) (lf 69826438225983) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 14630838362) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1135011022027194524) (lf 1135028616763637916)) (node (node (lf 1319057) (lf 3195157) (lf 1319057) (lf 1319057)) (node (lf 3020251173) (lf 119858042454056) (lf 3020251173) (lf 3020251173)) (lf 15369543875) (lf 1062977070777794724)) (node (node (lf 720660063086346376) (lf 3162443) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12148170899) (lf 139652607492186) (lf 12148170899) (lf 12148170899)) (lf 15906513101) (lf 130307900137643)) (node (node (lf 12819095703) (lf 3441021) (lf 12819095703) (lf 12819095703)) (lf 136901614297269) (lf 120960574849172) (lf 17248936173))) (node (node (node (lf 581639) (lf 1153061708849987774) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 10201735192) (lf 1384489) (lf 1384489)) (lf 96114251522628260181950494) (lf 140202699612319)) (node (node (lf 14161207443) (lf 3162407) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 128654940913716) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 131407143297191)) (node (node (lf 102814874558611) (lf 3539291) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995749) (lf 136355146301546) (lf 103915996995749) (lf 103915996995749)) (lf 14966989007) (lf 68726792429645)) (node (node (lf 3422871587) (lf 10200743941) (lf 3422871587) (lf 3422871587)) (lf 34638576115739) (lf 6510256153) (lf 1153052362329948336))) (node (node (node (lf 1286289) (lf 17249067257) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 1187936) (lf 128105521160359) (lf 128105521160359)) (lf 8657559601) (lf 6913024067)) (node (node (lf 99516339658901) (lf 3244337) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 12482953274) (lf 11879702695) (lf 11879702695)) (lf 58829979623499) (lf 15638257893)) (node (node (lf 6241394717) (lf 3457383) (lf 6241394717) (lf 6241394717)) (lf 105015777091735) (lf 6107603027) (lf 16980484301)) (node (node (lf 55528088969251) (lf 786437) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844221098) (lf 121510733373595) (lf 16712130743))) (node (node (node (lf 9961593105864873607174) (lf 3383707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736881380318609451) (lf 102264782405656) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14161584323) (lf 59930430971941)) (node (node (lf 100615985504407) (lf 3522875) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879686313) (lf 138552693194836) (lf 11879686313) (lf 11879686313)) (lf 1053955576194228418) (lf 1908905)) (node (node (lf 2214846491) (lf 3473779) (lf 2214846491) (lf 2214846491)) (lf 3825655833) (lf 5704933397) (lf 16040943823)) (node (node (lf 125905692598437) (lf 1187975) (lf 125905692598437) (lf 125905692598437)) (lf 8389107757) (lf 68725987057749) (lf 68726792364093))))) (node (node (node (node (node (lf 548871) (lf 1711436585126035516) (lf 548871) (lf 548871)) (node (lf 8412526037914533249156) (lf 12080021511) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 103916399665325) (lf 105180088500219139439820828)) (node (node (lf 1433735) (lf 3244301) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 125354526933016) (lf 129204227498147) (lf 129204227498147)) (lf 14161633475) (lf 13134568224772871192612)) (node (node (lf 819742003734659206) (lf 3408193) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557187619) (lf 15435874390) (lf 3557187619) (lf 3557187619)) (lf 5167996997) (lf 59930565173323)) (node (node (lf 4228112411) (lf 3408249) (lf 4228112411) (lf 4228112411)) (lf 3825639449) (lf 6241820693) (lf 17114718415))) (node (node (node (lf 172037) (lf 1720444884026638398) (lf 172037) (lf 172037)) (node (lf 127005338443943) (lf 15435874311) (lf 127005338443943) (lf 127005338443943)) (lf 8523341883) (lf 69825498701915)) (node (node (lf 5570207763) (lf 3277079) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 136350717116456) (lf 4094009381) (lf 4094009381)) (lf 15369609413) (lf 56631493189671)) (node (node (lf 1269787) (lf 3342673) (lf 1269787) (lf 1269787)) (node (lf 12550824083) (lf 16912449632) (lf 12550824083) (lf 12550824083)) (lf 1695823) (lf 1071986469458690250)) (node (node (lf 6509830175) (lf 3383707) (lf 6509830175) (lf 6509830175)) (lf 136901614280873) (lf 52232641470535) (lf 17248936145))) (node (node (node (lf 1122313) (lf 70927023841377) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 12214255633) (lf 57727649128485) (lf 57727649128485)) (lf 140200551866527) (lf 6510338141)) (node (node (lf 29138736029715) (lf 3457321) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 116560447045686) (lf 3288719403) (lf 3288719403)) (lf 14027382921) (lf 9076870068535266164902)) (node (node (lf 120409073901723) (lf 3408225) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571348) (lf 139654889193596) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966972615) (lf 16980484331)) (node (node (lf 11476967587) (lf 12080685108) (lf 11476967587) (lf 11476967587)) (lf 11584834533905444192282) (lf 51133398278219) (lf 679987))) (node (node (node (lf 1679493) (lf 3195139) (lf 1679493) (lf 1679493)) (node (lf 8560081976655523119240) (lf 15704342545) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806492702015035408416) (lf 15369789635)) (node (node (lf 7822122132367603810436) (lf 3391797) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 128655343566906) (lf 16040452267) (lf 16040452267)) (lf 12175328519692063703115) (lf 16712016103)) (node (node (lf 10537361557) (lf 3457387) (lf 10537361557) (lf 10537361557)) (lf 9076653869361651925158) (lf 5839151123) (lf 1957999)) (node (node (lf 55528894308389) (lf 15436128358) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 999920078253801626) (lf 2039929)))) (node (node (node (node (lf 1204357) (lf 141304224522429) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 12482723847) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021021) (lf 139103053766861)) (node (node (lf 1695919) (lf 3162383) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 138548666662936) (lf 129205167055019) (lf 129205167055019)) (lf 55530505150531) (lf 130307766132933)) (node (node (lf 2214797335) (lf 3547567) (lf 2214797335) (lf 2214797335)) (node (lf 3691405331) (lf 17046683734) (lf 3691405331) (lf 3691405331)) (lf 7315628109) (lf 13355938164705535475786)) (node (node (lf 10805829787) (lf 3506553) (lf 10805829787) (lf 10805829787)) (lf 66524279119897) (lf 121510330785941) (lf 131407411994799))) (node (node (node (lf 1220741) (lf 141304358756543) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 16643981319) (lf 127005875298467) (lf 127005875298467)) (lf 8523341871) (lf 69825364451415)) (node (node (lf 5570256915) (lf 3277083) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 102266661453876) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 13208364209916567142438)) (node (node (lf 50031738740763) (lf 3408215) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 136354743648356) (lf 33538661834789) (lf 33538661834789)) (lf 5302214727) (lf 1071985919098699946)) (node (node (lf 88521290514576) (lf 3506559) (lf 88521290514576) (lf 88521290514576)) (lf 1116994424628740264) (lf 6510272597) (lf 17248919729))) (node (node (node (lf 237585) (lf 8658083937) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582280) (lf 14227767313) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1144019321196298414) (lf 106390194929471084095471648)) (node (node (lf 46732801187861) (lf 3244331) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 125356540198966) (lf 3154468903) (lf 3154468903)) (lf 127557309087940) (lf 57731273498665)) (node (node (lf 981886983818403986) (lf 3391845) (lf 981886983818403986) (lf 981886983818403986)) (lf 1499191) (lf 1712209) (lf 130307900350669)) (node (node (lf 12013854883) (lf 12483338298) (lf 12013854883) (lf 12013854883)) (lf 103916399648939) (lf 12765570287955625001034) (lf 2023603))) (node (node (node (lf 918828892453732484) (lf 3293443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 16912449553) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 15504007331)) (node (node (lf 47832447000599) (lf 3359031) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 14227783764) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206375243971) (lf 1908965)) (node (node (lf 12684894365) (lf 3342701) (lf 12684894365) (lf 12684894365)) (lf 9076653868811560468630) (lf 14698586323) (lf 69826438324303)) (node (node (lf 95119098552483) (lf 16644087928) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504349) (lf 53332555817045) (lf 141303956185273)))) (node (node (node (node (lf 1335431) (lf 1153060608667254972) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 704519) (lf 56628540137507) (lf 56628540137507)) (lf 1135011022429913260) (lf 1135028616763703500)) (node (node (lf 401425) (lf 3293455) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 102265856147496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11953940561512599404548) (lf 1062977070778040484)) (node (node (lf 101715631349911) (lf 3227973) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282405043) (lf 128657491050586) (lf 12282405043) (lf 12282405043)) (lf 15906480331) (lf 131407546245323)) (node (node (lf 10671579287) (lf 3375485) (lf 10671579287) (lf 10671579287)) (lf 66524279021593) (lf 120960574963860) (lf 140203773452463))) (node (node (node (lf 73735) (lf 140203773386943) (lf 73735) (lf 73735)) (node (lf 8486322021408760414342) (lf 17046683655) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216705567) (lf 69825364418591)) (node (node (lf 14161191059) (lf 3178789) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 12080382004) (lf 11879686309) (lf 11879686309)) (lf 13893165251) (lf 131407143526567)) (node (node (lf 87421711769747) (lf 3391835) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363446580124630417428) (lf 136354877866086) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449862223) (lf 59930565189677)) (node (node (lf 2885984291) (lf 1187845) (lf 2885984291) (lf 2885984291)) (lf 1531963) (lf 6510272537) (lf 1153052362330144976))) (node (node (node (lf 630813) (lf 8658034785) (lf 630813) (lf 630813)) (node (lf 101716705222823) (lf 14630469649) (lf 101716705222823) (lf 101716705222823)) (lf 9371806279240076607646) (lf 6778806339)) (node (node (lf 117108257235091) (lf 3522861) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 138550679928886) (lf 7449468967) (lf 7449468967)) (lf 127557309071496) (lf 1621361843598295080)) (node (node (lf 4093878299) (lf 3359079) (lf 4093878299) (lf 4093878299)) (lf 11437260579666835849238) (lf 1712333) (lf 16980484325)) (node (node (lf 8338730055520019054755) (lf 1089622) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911276699) (lf 122610379350227) (lf 135255098540210))) (node (node (node (lf 647175) (lf 3449251) (lf 647175) (lf 647175)) (node (lf 58827831861283) (lf 92369177608216) (lf 58827831861283) (lf 58827831861283)) (lf 97322144410151951708749891) (lf 1876069)) (node (node (lf 84023517438318590189256710) (lf 3359035) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215841098488869093392) (lf 126458065109076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129207314800843) (lf 15638241449)) (node (node (lf 14832607389) (lf 3359091) (lf 14832607389) (lf 14832607389)) (lf 31339772813337) (lf 14698569875) (lf 13503516619794991923246)) (node (node (lf 125905692565667) (lf 17046741118) (lf 125905692565667) (lf 125905692565667)) (lf 4094074925) (lf 68725718605909) (lf 136905708339384)))) (node (node (node (node (lf 1597603) (lf 1720445434923434078) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 786439) (lf 96218610196643) (lf 96218610196643)) (lf 1564735) (lf 9298154428528259072156)) (node (node (lf 1450129) (lf 3227925) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 11275075624) (lf 7315234859) (lf 7315234859)) (lf 117111747289283) (lf 1892455)) (node (node (lf 828750302635278484) (lf 3195211) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550856883) (lf 15301640288) (lf 12550856883) (lf 12550856883)) (lf 14832738501) (lf 131407411962059)) (node (node (lf 14966579351) (lf 3473789) (lf 14966579351) (lf 14966579351)) (lf 101717107875993) (lf 5839151127) (lf 16040960209))) (node (node (node (lf 1122439) (lf 1153061708313116862) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 11274616849) (lf 26940786663461) (lf 26940786663461)) (lf 105015911309487) (lf 139652943790286)) (node (node (lf 12013756563) (lf 3227943) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 136351522422836) (lf 15906218149) (lf 15906218149)) (lf 1035941177349128326) (lf 9076870068535266394310)) (node (node (lf 120407060603027) (lf 3277149) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447573) (lf 138554169589866) (lf 103916265447573) (lf 103916265447573)) (lf 16040730831) (lf 68726792429613)) (node (node (lf 3422904355) (lf 10201636888) (lf 3422904355) (lf 3422904355)) (lf 11584834534455804051498) (lf 8120868889) (lf 1153052362061512880))) (node (node (node (lf 1417361) (lf 17249050873) (lf 1417361) (lf 1417361)) (node (lf 101716705222821) (lf 15301640209) (lf 101716705222821) (lf 101716705222821)) (lf 11806195463340117327904) (lf 6913024035)) (node (node (lf 117108525703317) (lf 3260721) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 119859250413626) (lf 12819243183) (lf 12819243183)) (lf 58829979639883) (lf 128108608659625)) (node (node (lf 4093878293) (lf 3178857) (lf 4093878293) (lf 4093878293)) (lf 135802102669479) (lf 5704933443) (lf 16980484269)) (node (node (lf 29140078338083) (lf 1089632) (lf 29140078338083) (lf 29140078338083)) (lf 855787295844221082) (lf 122610245001371) (lf 17114783975))) (node (node (node (lf 1302673) (lf 3178761) (lf 1302673) (lf 1302673)) (node (lf 96218878664867) (lf 116558433779736) (lf 96218878664867) (lf 96218878664867)) (lf 15235326147) (lf 59930162274341)) (node (node (lf 100615985488019) (lf 3309885) (lf 100615985488019) (lf 100615985488019)) (node (lf 797232803100295312) (lf 139652204838996) (lf 797232803100295312) (lf 797232803100295312)) (lf 1053962173263995074) (lf 16712016041)) (node (node (lf 2214846487) (lf 3506547) (lf 2214846487) (lf 2214846487)) (lf 8120639543) (lf 51132995625029) (lf 16040943791)) (node (node (lf 125906229469349) (lf 10200743943) (lf 125906229469349) (lf 125906229469349)) (lf 8389107741) (lf 68725987057741) (lf 1711438235534458972))))))
set_option maxRecDepth 524288 in
private def p2453679 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1afa653c7d10b31329637186c0992f038408f48ed91da325c3f44c9b857e01ba634c6e50d81310e3c086c0983b27a439989e097df0af40374be1885a20824dbc651041a1b02473c3a90fe916a61d487f2804716a44f6802311ce1f741b989c891cf239c1c28c4292a721e43ff48e786e21fda43ccc07132d008e2d4837118d226f44e28879004627444db89d490f327b42d48371193d16a64f685a917c2271463489bd0052009c4738bef0fba1f6c4e489e506060cdc475887912a61fe43658c010de627825f7cc69137a2f844e287f511cf00a401383a3075627244e08303066e239c43a88c317de1fc43ed87d913ca27d410a842d183931163bd8bc497df00a401286cb188916a64f689d513ba2fbc4e487dd0b522f844e287f710be326a651c87d134a31aa650c7dd193f1be43fb4bef90862f844e28029004e0c0c19b88e510fa269464e8bee8b53210c5f089c518d226f4014802707460eac3f587ef13922704181833711ca21f44bb89a510ba27d461d842d0b52307441087c9041a08543b386510d82279264ec6291875326e014802713e20fec64d8c0b067531264d3894c987710b44114931931624c2496c9a712592f8663489bd075203b46248be113ea1f643fb8c190dce30ec4e089e5041a08545f589c898930ea43fa87f90fba1f6c4e489e50dfe312461d4be198d226f41d480ed17c227243ee8beb0fee083461d4be1908627542d1842d1046269443e894d19362f82622cc4504992f8663489bd07521fdc01189d1136f16bc4ee40238f9e26dc01180e117c20d1c644c2bd069130ee36586f30dce322461d4c9b8d961b843768c9b13c932264f28c8913c1326e60089e099331f2c0ff86f10d2d14b61f583c08a5714ac2964c9790f6264264ac943113301f4439889899270fc41e04c918ac618942e84c8f8fa61ca2646c773103d322e1ce87f698d331a44ea4c8998c63002643c14907c932163ac806e919321ec46448c593162312641cc07129932061d08c7f8df61fda63ecc75100531ee4a68684980300ac0148c0098f31d5c63bc4a90d292dc63ae8b7098eb2d8c4744c738ca61aa2638c6530d5931be11486c098db0c7c22183de98d718a44114c698b6e2772633c90708d131963ee8c5298c7253c4614c618f2a20e24a2c81f180e251262fc2e9012131761ce87f498b7315c4834c598b162742296c52d103d30ee01480250d961bfc61d4c579336239a4a7c99b129d315662587e898a71be43f84c5189521a62627c7690d6131362528592931323bc4d3890490ef21dc4c448a9932622a2625c98913162422624c2151381311e41185371041224603e8135112222ae4ca88aa988b085437089e498871bec4e04c419812208a61fc87d134a208a61ec40b07bd30ee12689c098731bb43f84c37895601ba61ac7dd062e0e741b44c3387d6200a463c879118d30c63e488e5134e25da617c7810f7130b63b1806e98571e0441d4c299006309e4c38c2593362662611cc0711c9308637087f0983f21743f84c1d8052009c181833706a2306e5b988e498331bec606484b9096189c4114bff97fe231a60bc7670d81305627c85ea982721ec4764c118f0220e2607c9871336239c19b4c0d874e1fda605cba111d530264c28c07934e2692602cbe31309300e2f988029803194c3424bff92ea26325fec3230642008245fc983117d2fee37687f297f30efc47bc87d11ed2fde0148027066d2fd625484d697e71d344094bf190be1fc25f7c85d13e9246e4c1891a97db196c3e44bb19762239a5f5c3170fba0e741b548d192e223425f4c30507e20cca5f3c8450fd12f961818375042a0cdc35688e517c7269c4ab4be18f9e1f342cb8599068e05dc5efc51f00dd2f76329868297b705dc30e85150a461cb25dec5151779042e18189a5135621f443b88e5120a23cc19a846302160d4a5ecc2c704f12f5e34c86970a421d6c0374bc78a922f1a5eac2910e5d2f4e3bc872e97a31f6c3eb4bcf908a20825e6c6550e661c3a5e5c6550e662f043878bc9932e258e4d38962978f0bb40484bc58fb2217441c4bc38cde00825e0c3fb109220025dfc6550e292ef628b881087a31f541e885e49777216c41e4bb98ebe204a5dbc85b176b1e1c41c4bb3929e2ec64cd8986975f03cc0788bac92bb25d44ae4bad842e08645b3cb6700192eae42d88389753216c41d4ba782ee0f7a5d2c3df034217925d1c1490bc92e8643c8952973f03bc1a94b9d842a0d425cdc3df0f9e20ea5ccc87511ce0cd25cbc7df172b19ac3eb4b938f961c9a5c8c77b0e4d2e3e34d86950dea080a5c6c60f00dd2e2e207875297130c941938020970f1ca439782c10a2e01ba5c2c85b10252e0e3a38818970308340ec81d696ff216c4084885912221a602d88691109218e431800c96fb19c427c872c96f7033c5bcc00d00b6218c4c9888296ef0d445bac98516e7269c4774b718ebe01ba3a9c7550ea601ba5b7c4f70c76178a5aec7d30f9e2d725b6c43310412dae1fd880096d313cc2454b6780fa219c4ca889096cb224403e4b6390ee26725b0c47f08f61c9a5afc39f02452d7611486c496b703842cc4b5987262a525abcb4f16ab12a42c94b5386fe0e245564b51960a16d458f4b4f96962d3457785b515e52d362dd85b116052d2e57d8b0b0b5e2c925a4c02f0166059c0a5807f00dd) (q (ReplayFast.packedGroup 6 0x25c44534cd5860a0cca4d2c44306dd187e30f8cd5134a360462ec6f918b9340e39987fe934b187c4d28cd58c16341264eca5517fb16bc5284b89937627f466a49a594ba1b8464e866b0c3e1f6c52a887500ba26ec4fe80610bda29c4310856f0fae354c5c48bfd1a221fc44218d0314ea18a44d24d898ef21afa6a9c66b09f217ac68883db17a5340e64e87db10ea1e2c6a988389257262c4954cad8f1620e264ec6e10fb6295430f805d00c217b45f88a710fe2210c52e86210ade32744d4899b133235c45228cad0b6e28f264eca5d10ba29d431488430fb631ac64e8d03084e29243318a4d1b0f0c7c3eb4951931625426c2c42d1af1360e39285ea9b03017403086209af30c0c6b883731af135fe37687f69a4f194c3678d269afb196c3b48d1a9af32674479835291eb243c47a4d6f803a02e46784d518e4a0f92688c07f00ba342605f814a97fb26ec4fe8bfc99fb0c5c3eb4c658ece1ca2608c85b1821187e30f8d4e98bb028404d89fd0106135426b849b097d3026604881e91df35bc411480b8142027c3b387690f7a1d1c534461f9af2187c530887500be01746be880b14ea1f6441e87f50fe220e41b886cb0f02354437d879b14ca290440983e718ba1054522844303ce29241818215066633f4477480b9af2297452c8627103635f430f8a611afe30845328653109e207c4d5898b12b6202c6848c651491202e050809f0102020c4058d110f81342636586fb1a1130863ed8c209aff028404f87670f7a34843a38a650ed229a26bec85f1af135ee68a881e9af30174030861c9aef028404f87310e661eec3bc8a689aeb309c3f44d738cca1f5a6b2c6db0d81187e6b2806100ba35cc30f4bf58de62fd26b9c6ef17e935c61fd88029a47107c21684271a4535966b286ef101535be60487e89a1334243554d6d89f61cb26b2c05d00c21d5c6b286650c3235ae3778c769acb1d5c02e80611aca198c36c8695095218626b2c7570142027c04080830f32216c6b24d698cc607fc36f86989acf109c41045798036007c2bc4d658dde1f026b1c6550d0530463ef8c10975f0d4c5d783509127224c03e4d618db21a524a4c94b1291357e00e814919e1350e6a18a5c97932f243884d598faa13e45be83db0bd5354e42e8d4f94ba35365368d438b6a2952656c09d01360ea46a1495787ce200a43ec3f1100520c6418872690eb352c52a887510ba29742da8a6c90eb35346a78d4b1a0a17b443e8a4910ea29b437c87e10fe121d6538809f10ea1dec5348957195a2fd6050809b17e9255e6a9895690eb1f84050809f0f7e255c4c388751332200c1f58a4d1aaf110c41d49578d961fa41c98d5690fb17b46828d4b1a9e353453880a1013e21f453689570f7e1ef46ac8731130e21d44cc87fe92af29c43bd8a6912ae35646a9c98710ea26646a987fe92af028404f809b17ea32b243eca710fb235743b387810ef635445328a6910fa290437d87f090fb08543f886cb0dda1aac53089570e6621f44cb87fe9abb028404f8d5b8df21efa6acc6cb0fd20e046abc6fd14813556534877b0f7935366a78a711a9a214c5364d538e661bbc5304d518f021dec532865b14d135366a587d91a99353e682808300fe182c3204d4d9086314a6a5c08300fe191266bc65319ad352640181e71a8f268c6098332934b292453a808100fe115461d89a510fa265c40183e707f60fac5228a4d1a8b0c641ef4d4381c204926a0c879100534fe3ff8d3d90f2207a69dc6cb09ad34e661289469a6f0c0c1994d35824e1742680c4af1a0134b60628d2c91df23bc4ab83510d56107c699c767107534c606d834a9a5f0ebc07083b29a5b12342cc4d2b9a161f5a694c1e717b9312662488ee9a4f079c3424d258e420f92691ca4d14920c7c1ef480b8142027c3df880b0f753486050809f10be347e37087be9a3b1cc43404d1b842a1aaa68cc3511a2f26ac479c98b11e534564d58d139316256a688c7470f31343e33587269a1b1d5c34b4d0b8036007433a4d09842a29025e1c9fd137619b45e14d0783ce0cea682ca5514a216bc52e40b780ba26ec05b80e898bb020403f840b18ba1132681c0a1013e018402f884310be207c3b287670f7534063b386a899ff213c64e4cfd934e239267dc3e7103133e61d387f299ef2ecc3414cf5845e1b22679c22f0d8933c627e85ea99df19d43eb4ced93622436231887b90f62432675c7690d5133a6314881e96c72d8c4a84ce7873a0c5c1a24ce58ed21aaa671c351047e1182670c56510c5337e0778cdd88420d4a66dc85319b31ccc4004cd7842a1ab266ac31b063a0082669c6550e6a124c3404867932a219a46ac1ab08d12216442807c90e723542718873124133461818352999f1c54388850909c52f863b48be0999b032c19a4ccb87d2118a664c389198f0c141f48332998b1bac35f48839106016a432c7990f75218e43288629987027c6564cc187f6214c4014973819a0cd23bbc07d0eee225c4a0897284e309c413b85d10b9e04b409884e109ba2de265fcc0b0d0524764c9891c883311ec28984ac882f10640348416997b15bc2f24cbb902a204c30a8b709973194c32a8b370ef22cf265bc51d0a321a5265ac785045a1b02659cbbd09f532c628f84ac995f1e143df4cad80be018405087650f8132ae3318698971b18445c64ca98976) (ReplayFast.packedGroup 6 0x12942684a3199d228c270cc19f020d385e33686be9c2b385454a837d14ed38561c8837b14f5384e58f85c1150d384658f85f3162538365678a111559362e2f98b0299d333a458185b9150926d64da8d8b0ffd37666d08dbd8c3a164a6d0c59902ea164a504c31d0ae61f5a43ac8750c1228226c5c80107e22adc2f98ab49a570abc3944ce98b6a17045404a39930216d40104a35926e17cc4c04a0580360c745024a31964a2c2c2db8a8c945b2adc55985b5157d28a6035814a944b011402186c89443194c50ec21512221ab450cc5ab06a926ee0e389ba942b29e41d18aac9423079c5f44a0d959e0e8c5434a098bb218344f5806e940b036c500c349068e0af410249b5936a1ffa4fec6e70fed27ee182838513e7079c19949eb8e4e0ad439749cf83560e4423449bb8562080a4dcc98908c126d657085f315bd269e0f28bdc93371b3c6c54995908e33a2010c9d70041264e4e989929317272c4c5498393e6260a4c0c9df130125fe4f7897e92fb27dc4be497b93d625ea4bbc9c712ed25c64df897092d7279c4b5494b93c6252a4a0c9c3128124ee4e7893a926f276c49b49358fc636f2481c9bb126902464dc8902807f00b401f4035936a00d2026c0311bb100de016804c804b024c01b8024803300640484017802e024200ac0150121008650c802093272854010498b941a00824c1ca3500412606510802092ff28c4010497d947200824bdca2d004125de504802092e32804010496b945200824a5ca25004125065028020927728440104937943a008249ac9fd0041240e4fd8020810f021c0104085810a0082022c0450041010e0218020807f00fc0104035806a0082044c08900410106020802080b7240c02d400d9206003203ec94100f921be4a0886e91472504451488992e22222438c97110e121b64b8886c91bf25c446f456d930615b2435c98310d522e64c188b8914b260c452489f9306227a440c98311010c564ca8314925326544b5491f932a247a466c995119922764ca889c9197264c46548bd932622f244bc98b112d11de4c584768387262c0e1491193363682487c99b126d23e64cd88f8912b269c44a48fd934e24d2156c90f0559238e48788fc91af252c49d47c993021f2245ac97f0f91225e4bd87c8912b25dc3e4488d92fa1f222b6c9290ad911de4888476862b238c18a42ad91ae0ab20e1c8b5038501f644b807c9113225403e405b911a016a443c88700b521c6444805a801b21c4006486f90de0032436c86d001921ae435800c97ab19cc5ea410b86ee042a5d6c03b175902fe05f8d2a9adf15dc6b74d5f8aee357a5abc7e716ad36ae3298daa989f196c6274dd58756376a615c7df185536ce0228db288a31b742284dbd864236f26e0c3ab1ba934a63f18e0c996b1f8c6e04c3d863230f25e9c6cf1a5115463378cb481ef00e407b44b58cd62f4a17bc09705ed06b604a81ac81a7009c06941eb805207aa0f6c02903d903d601c80f4843b00ec10e421b8076086a24bc03d096912560158496809300ac24a4025804a012204cc0990aa1034601380d09bb30ac46ec4cb1806632c225fc045097d039601780e481cf00bc07340e9805e03a217fc09f05fd013601f804c836302740d84bd985362f625e3c045178d04060208100820b010408241038082040a11cc043047108ce0218232820f010408340eb805e03aa105c031041506be04e81ae846f010c11b423b808608ea11ac043046912b601984ac841300c4104420580620812103c031040d080e01882029b03144c6c0441980661062707c6f50fed383618f8dc09c1706ac1c384629c1305dc3108e0780da1072702c4f70bc52fb627b872c92f3266c4bc8bec8a7f1ee429f87c09c0713dc2a6497586ee2e7a4b3c97512cd380602581249bff0ccc474c98b11d125964cd89649bfb1f7c41d4dfb8fb220ea6fcc19b07bd37de3a4874b00dd37d614483dc911f223c03e4df3856a0a526f8c6010806200a6f7c2d905ae0d4221dc43b1bdb18b44114deb82c20cd2445c05b1282222a6f4c5f315e1379e6f38a7e90cf219c0064de78b722bba647cc8f07b9379602d8495110e245e4c189169bc70b2c16483509bc30a3c1ee4ddf87ce0f726eec0c5066924564ca89149bb71bfc3fc4dd9838e08226ebc1cf039a0f726eac04b0245374e2f987fe9333266c4cc88009ba30ac41ee4dcf8ece21026e6c2170cbe1aaa6e5c769103d372614883dc9b8f158c5784dc5894e1a526e1c3e507ba05a45c34c858eb63212695c0c11a553706114836692b7262c4ad86aa9b7f0c2c21983c09b7b08bc1b74dbb8ade182c40a8cbd1b73178c1608169177a01ba228c663089f12ec362436d88a2022c227436586da1f3c1b24c6f8fc631ba6dbc43b1b6b18dc4114cf38cde1f8c6794db388822f1a6d8cbb1066536be30a861300dd36b60d08452983f1f6460f4dab8d9a1fa460286ac9b530fac5734da790aa35c26d2c37b1b470c2c210835099f31bec67c4da192f21f226cfc85d1841317e0218c5e9b3b1e24222883a9b3700bc01985989b331bb434e4d97860a0c0c5624d958f361fc26c5c1e71b1634a26c9ca31012136463ec8b0a9b1f17942f3848709f9363632986551669223e4c9888e9b17302c1994d8188f613f26a9c02f02e62dc2688c02f0066166a682c1730b2d229e03e80f5112a))) (q (ReplayFast.packedGroup 6 0x170c21383e9070a3b3c4114ecb814a3b2a785c75310253c1e1db8f071b753c262a18d809e0f182c40a881105820edc02e84149e0b3bfc1e04dbb8c16205440882c10ade34446dd8f0302e601bc5de85e9016638da781c56f0c16165a780c92301313bfe47189b09dc316ec5a247c3860a3b822c1c3370f86160c3424c1b983627ea77ec55f0ac2218a77dc6d311dd3be62b5886a91df109c1c988ee9def1d0c02d896e9deb09ec46888a09de7298c51388849de3079c7764eef8fd2261c776c94f18ae1a1469683369dcf3b9c34b4eeb8cc215a44884ee9842608445b34ee783b23322604cc090fd13b96664824708c13b8e34c8695057e080a770c3ed1d07078c1994c79923a220a14dce8305363a6c5a78c791dbf2ca476ecb0f1db716bc57f4ce391f624e413883be98f339bc6718aef16022acc2ae83050dda31e45848ec513b62c1a671c6ed19c62ac476cc5af156d338e63c8e6f060a3084671855b0b5e2c8c7628b2099c72bc457b8af90ac63b1264dc371060a0edc1d18acb1c56109c1f489ab136223a4479887b19c6335263cc6650e9a204440986950a3e05dc30c429b9d0639bc63c829b15822aa45a386f318423b4459c8c9b15ad3b5e6358e0b1dab21ec4d84c9b9c4e10cc1ba82151da90a6e14d89f714ea326a14dce6f076e0a6c5498ab7156616dc53c86f318421fe455d83710746285410a8e2b084e3b5668b8e6c853739bc182829b153e2c445818563084e0fa41c28823135623a444b8cd50ca20764769c75714b31bb434b49db8fb61fc214dc3051cde0a6c54d8e3b135626c447488f310f6109c1f4838508c2335411f8ed2853716dc14d89db14b2326e25486f30fe21f2c3e686990d2a36843b08c9a85370c142bd8563084e0fa463589ab135226c447488f3112e23e443d83bf0782070409681311daa1bb43fc837108c20cd4163829b01a62284468865b04f53b561f483050de61fe43f883710fb61f742308cd515462b4411f83509da70d443768ac91da31f743f84ecf935626a44d888e911f221ec766c3350782382c2318153014a05f4765c13501a6227c4564ec788660d4a762c65b0ed224444d4881e98f33a0c7588a2d18f23b0e5a28b291d7716d45874c799cde31e45858a9b071a38ec4d588770fd21b2c36884a91d862c1a63ccebb1cde3b1c3288e3b135621dc63c8ecb1d8931e6592838d0fd21b2c63c4ecb8b6a26c443d8eb911f2315c182857b13da28bc213838507d2382c19a83c1077e3354230812d026206dc0f182f301a6226c46588630cc209ea764c6d90d7d3aee75d8a9e9d8f0c1475c89110ac62c44762c5b516313b0e3ab8ec18cc61a52755c6d90cc631da741ce6f1d062a8458f8ab916660c145a88b2f1c7626ac4d888e911e621ec213838507d2382c66a8461047e0d445678a0d1d431f743fa4e83876e3a0c7558ea09d632c9c5a185b516193a867378eb11d413afe3418b650e6a21a2758ceb114593af621b843511093aee2da8aa69cc70e347314eb19d6239bc75d85b516893aee73b8aa71ce6398c2138ca313093ac67378eb09d5739bc7508eab163a2a7473b8ab49d6f034c43688a09d57158c7558ab70b6e29e46108abb0ca63abc5618aad1d660c2c73f4eab8ac60c147588eb715563aac4888eb9935238ea75bc3051cee27ec47288950ca6308459d4eb58df21fe2759c3b71c553ac65948e77153d3abe3ee83a30fe93ab60988b789d57280c4e083050af6194c32b865915461f6c21383e918d626ac4d489b111d223e443d83c11c1604b4098886311361fd4069837106693aa644f88869d4f1b843f94ea58e8e2042741cea51d0539f673e8af0926f296400c8015002e24da752cb4f0fb2314a751c30512213a865878a9b1cee2aca74fc5af163d3a763ec883c9d372bf474ccb271d2f16bc586496391fa258c13887109d073a0c74acae11d272b6c748c5af15b93a3e73a81329d1b0e8c3f94e839d063a2e5588e89956e16bc5594e839cde3a0c57f8af51cee2a62741ce831d0f2c7c2d78b049d0b22944494e839d062a7c2d78a9a9d0739bc7418e77161d3a0e2d78e7716513a067138e7f922226a273ecb110b5e2c0273dc9110ca62c1a73ccab50c4a2aca73bc42713f6308c4114e7591562d92739c39307122a4a738ce7107020e345564e7195260de454a49fb87d227ea737ce6f1ce22c443178b029ce3189c3148b009cdf2ca45878625163939b618583509cd70a0c3954e69964a17cc58c4e678a7a151c26a4e6588420fac2304dc38522370a731c7e916a21b4c730ca9f1cbf16d454d438387062a541cb8a7a87070e0c1c08a769cbb1f342c8847b0bd1396e5698733159d39660cd814c9caf2ca42f98b1c9cab2ccc3698aaa9ca732140378e5189561a6a727c2e705d6075a726c22d0d91392e1488df70e5139266fb87269c8f023c2a18e458e5e27ac1494e438dc61afa720c19f020938fe0d5864e9c7b151c25f4ce58cb63392715ce2b1c77109c4114e359c6a38e65a08733166538de0cd814a9c6b2d047148b329c673634718c7330d0138be5a08b331c5b0fac66c4e2b98762b12714c6550d01389e219882299af2ccc5558b3b19ae2b62712c08b0c89388e018802f0691190e339831b0fad18fe321808d0c7d388604480850c89387e3d187ab0e4d38762b886710fad386e0cf810089a3) (q (ReplayFast.packedGroup 6 0x1fd42cb85930f961f3c3ed87dd1cba031406b8cbd0bd2250446883389ebb005c4a04f0f938228fc18283f11e3a3c3c41189ab135223a461288f919aa0cd443e83c1077e0a740db80a50bfe221c44588711172234c45781ed026a336403c827a9e1f3c745018a3f060a0fc4316862b1eca26744cb88e911ee301c19a83c1077e20840528f0e8adb0e142b648d18a86076432281d7011608e2386c01712fd15b67ae856f0b860c141f88f1d1e2226744cb88e911ee301c5fb8cd50f860cd41e083bf18d6208441181db014a0b4c3168135115a22bc44f88d101a609ec38688970ada001c5298f609e230c141f8887d0bda3d9478888229e3b0c141f88f1c9ecb191c43e4f5d969e3d941b883751eb93c766f8899d132e23a447b8f1c9ecb170c7b1cecd18d62bba7b0c62b0c5a0c141f88f5f133a265c47488f7180e0cd41e083bf1042031c7874f5f8c5618b418283f110fa20042ff8bf910d2222c5b2896d1ebe20844d589a911d223e42be83c09ebf0c141f8877105a60efc3a088fb11d228425fcc30517f13aa675480d29ebb3a845634f5b96c620027acc769166d3d5e3148b0a9eab1f746bf4f538e1209ea7a8c5b514a53d3e254869c9e9b12a42cc4f4b95f63d1e2b785969e8716d45174f2f8946164a2bec3050f860cd443880a5115e04d214dc29b07db3cbc594429b860a01941f884270afa277452d829b00f22c0c2ad86371e8e208a14dc3ed153e170c7a1838514b6277418283f11e920a6c4104f49860a0fc43b8877505a62c8c59083bf0cd61b8447d88e311d2268c66a8a111002076458f87310d2d3d0e54f85c31e853d1e4d589a9112e309447c887d10020efc30186050e12070414f888b11a609ea7a1ca1f13ba296c1c28f429e8b0c144ce899711d2225c47b83c1077e0704386827b00aa078c09a80c906713d0e18283f11e82311c14dc9ab135223a461288f91e421f0c43e83c10c060a6c45488829e830c141f88889111e22bc7a0887d1002180c302888317f31f0c14f8bf911c93d06182899d132e23a447b829b078115f618283f10bfa21f44cb88f7180e0f041df8821104631ac3168a9b133a170c1f8838505a623a41828cd50f860cd414d81db0afa22bc44b88d10e1a09ea744c0cf06710a6e1828f21066a032409a4065876e0a6c0328a4515823a246dd8ab09e7f195455e4f3d8b7a29e2769c6590cae219a032c29b076e01945938a5d1da636ec5794ed396522a7c52d8a1f060a170c21383e9070a0fb445889fb19aa2c7c0ec8b030ab63cf441089ab112e19447694f3d8dda3434767c6630cca2c84746c7691645250e3ee8e8c91630e141f48427060a239462b88f7180e241c1e083bf1042208c231818905a614dc0a9888f113222c44a181ad0b6618e2032cecf00ca3a5a79dc55f0ac2219a79cc6650d2d3cde0e682929e6b230c12540659d9e0a6c0328f2e9e4b0fa47924f338ab62c3a797c5af161d3cb62108ad89d0b0c84191897c84a3024c04b82509ceb0f04663c1270bc92fee16682d70495019603283ec8cc30d4c6f78e8501ed0fb62bd8b4e80cb0fb41c283ed1cea01941db8f2f0cc218a440e8f33198e24245fd881507ce192e325846297f73cb439883050c220fa44cd8bfb16e13cce1db876710262044308841505721be43dc466187da019466389ab1c75019603281e71c7618a479686609e5f017402f861f082a2052796c757160919861db88131022184420a862910260ae40f38767160a1bb43dc406580ca10dc79740658b86198431580649ceb39d47968d669e6319545844f2d9356331e4748cc69ceb359c1f68f2d0c5618b4032c427135623a479081e70b8601944d8887b07d2118c04a8e750eae288a032c9ab11d23c844d488f903c6076c0f383050b860edc409881107ce187c308833507820efc20a80c9026a019445788ab11a226c443d89ab1a2607642318461012a0bcc11f824716ca09ec6728a23144e198c36d8bd69e5b207c4d8887b1e5a10dc7944f2f936221ec7944f2d8b860fb440f8661935626a447c89b110f619825fdcc2113cd19864748f21060a2fdc479842707d239dc705846119aa0cd41e083bf05e60bd411f81db019204d473688ad115e234413d866110d6282c4ff8a230fba0e8c5fd46618abe198444b43ed87da3cae3148a9a9e4b03347058c5b0669237e33982870e510fb621388231e4a26c443d89a911f226ac47483e9084e280c51f85c319aa3ca41f688de9e530fa40d3846287db0fb4182829d084e0efa793c0ef14ed237e4d588e91e4226c443d89a911f20c1421383e91cea11841e0833500f6029409a88af11be0bda792c37106e63c8e7508a949e430c141f780cf066939d64d8887b135223e44d588e9060a109c1f483c1077e0cd423080a5026a0b1c73a4f1f803200540214f1d866a05541e04f178cc61d1478b4f1b8cca1d4434d4f198cc63c5e36c86969e2b31ac5864f138caa1cd43884ebf8caa1dc475f4f0d860a109c1f48f0c91db079c36988ed19a93c464d588e91e0f0cd406285969d9f0a6c2e18ecf168e3c1c3148b0c9e0f2aa41c28e3b1d9b26c443d89a911f226ac4748305084e0fa47664ecf876e3b3c53a8dbb15fd3b3e7838a991d9e18a45774f0f85a62242786c335078211847058463014a054c17980d3113e224a6dcc815102236e42f24ecf860a) (ReplayFast.packedGroup 6 0x3b9674b8afc93e30c142bd8ee71dca28cc4f88b1b0c4e109c1f48385104626ac4d489b111d223e443d8cd5066a1f0c1df83c1114611840ed812d02620bcc7754ef58fb627f2775c0d31136232c4318eeb04f50d6e33587dd0fde1b041ad822f0fae38742b980429dcf15ec2e184271dca397c78a4ee5848e217c0324e639eda178a5abc7450d29091e12380650ff621825a4cc6b1535091e5a489ab11d221dc1238b27153e2c941c687e90d961b4c3688b1f1642198c3ab8ee6848f091c5a742c78aee0c8c3eb4247969215ec1238627058e398a123cb4916ae0b1c5538b4316323b947bc8b37070a29ac517857b136221ec4d488f91356344c47483050f86109c1f48f291e1a0f041df846119aa0cd403d812d0262076c123823f01a6339477a4f79954e26ac47483e9070a39dc66a8b2f03b2343636c86631a193dce2fa8f729ecf2cf432a8b2e9dcb26c443d88a3884e0fa470542c796922d5c2e0857b1dca2a744d8887b135223e44d588e9060a39cc21383e919920f041df8461066a0a840968131058e0bdc06988a311c13b965a489ab10ee26c443d88e9071a1fa41c6842707d23b925abc5c30af62d245ab8e63954e397e1c28ecc96af397c2e1857b071a3b325a4cb4f16922c9471d8e6f164e2a7c305856f071a2d5c7b38e629eef0c847bac6730fad3dce09685d096932d2471d40f581ea16b27b8c90f0ba93dbe0cd80c29edb066c2f448b3911222ca7b5c2310d913da60b380b301c92d265a48f569ecb059c2cd4b498c522d3c5a48b0c96eb1b4410a87e916ea39b25a4c6291536188c1c684271cde0c141db856f0c163d946888cbd0bc6164c2cb88e5024e144c0b388f707822d241f3805f16e220627b3c623060a0edc4c38c571cde3d962b7860b1a22164c2cb8cbd0bc603140b380b3029611ec2898335011a01fc1f384fd0ea620621f7c30507dd3d863af88189bd71d3440c43ef87de37aa792c50f10d1333618283ef199914b61828f24821b09bc394406580ca04345618ab70a5a2ad42f98f611eca26a27b0cab7156a39863138e3a8a5b04340328ac3156e2a4c2e18e611ec226ac4d489b111e6344c61288f91eca3d9c556830b086637342968ab29b9b0fcc400829f077d14b6219830b0c0217fc5218a07138a21a444188a9119614b43fa87f90fb61b2c55d821506b2339407980a9078e16946e687750d5d14b6185837106a602a42964dcd96ca09ec3b98dcc9ecf21ec3ee8eaf14f21fd41b88eba9ecb30946194f61821a2b0c55b829b1c753d7e39f89a69d8f0c2c7634ebb884e37a2730c10d145937a61f585c58356118a1f6ca45002a006400b8976853718a455941859cda2ab2086c06505361714555818515560fc472b887d132e23dc1828de9163a0f04096813107da2bfc47e899d10ee23cc4748cd50f860cd450881d903b62ccc7508b451cde3aec7308ad9021a0d4a75dca73146e27d4069889b11422c3c43188710ac6136c2e74ea18fd21b2c3688f23167537a65948ebb168a37a454885b7161d39863ee8c389bd33abc79645c5853601942e283711bd22a7c54e8f0708662a547308ea1154d37a61c285c4993717f46f445c5853601942e28a9f153a109c78345c585360c1403283f119362c442138f5f11ca304c47b8c0713460f0441185c510f93d7e2138f5f07e233543e18a1103b2076c58f8f65136b2c4452d89dd143e0c141f883b7136a21f4398850f0bf6221c7378b031046158c4d589a9112e23e432883c10d2e04c436d886b0cba2c827afcb11060a0fc459288ed163e2d3c7b2887d1ec2239447b8f5e9ecb265c6038e6f10453d861f88305066a031466a81d9076e26d443e87310bda3d845f386cb0b2e1f4434b4f61930e261447c8f5f980e0f042e288229e4712a46554f0f9d9e1a5a64dc29b00ca109c78e8f0713b2286c52b8f231632326c4728c13180e268c7af882299373c1c52b8a1b13b23c74787830507e20edc66a87c303b6326c5418f61104626ac4d48c2511f226d443e8f1107820efc2878559111615f444b88d300f23d4a64dcf071936265c6038c6b1601326e7838a571436276478e8f111ebe1f3464d87f49e5705c40924f238b6a2c02787c30507e2109c78389d91436295c57885fd10fa265c47b8c07077e20844118c4705a618b47a04f078be6189c43e89f990f2208a2b6c4e51242016c4fc800c853715b4555829b030b0dd41c6838b15b22d147578a9081530614054813497f317b42cb429b853615b457f856f15560c1403283f117f22674474833514222ccc0628f4d15fd2fe657f8aab0ade23445a283f110fa2fe44758ba10bda2bfc2c9848d16aa30845998d271675397632986cf0d092fe62f68bf891a32bfc18283f111da2ccc78783f111da2ccc4688afe97f30c14783456d8536170c032856d153e2bcc2b78427070a224652d89dd143e0c141f88e5d164a24fc4ce899711d223dc6038335078220844118c4702aa02947a48189112124fe18283f110fa20042878bf90c0e05640b083c1066a23a447d46078c0e21c449f4e5d95e60c141f888ed163e3974787c99d11d20cd40628f4c9cbb2bcc1f888ed163e234643e85ed16a915b614d85c3060a01941f884270ada2a6478783711e56208c4d589a911d2309447c887d07820efc2f6812704de397c55388d114ee0ddc79148d18ade)))) (q (q (ReplayFast.packedGroup 6 0x12cc6f780f301de09123f6c7dd15b20c0c19587db16761fb43f587cf0f960dc476d8b471f160eac55582151f120fec19988eb11ca231c4ae8b7306a2107c2108aed1f0a2ccc329899b0d9e1cc412586ab05e21d9c3dc4f858d323b8c0fb89bb07ba0f940b4841c9db71f7456c83030fb62cec3f687eb0f960dc47c28aab1db62bb47c687310eae2ccc1f4899a9f1b2aac7c48b3b15b2085418188130d2a0f9c59983330d9e23ac463895d1f1d011e0238cd69db72c3c3f58a7513ee3e344098811081a36bc76d8b289f1b3e1455587dd15b20c0c3ed8b3b06e229d44fb87311f1a0f9c207899b06b62cca7c6cf850f961fb43ed87eb0fba1f3c1b88f8d10293e163ee8ad9161e1fac3e787cd06e20eac7c24f8d8e622b641958b3b14ea27dc55582151f123e3459986cf17a625344aa8be311923e3e66b804704993e3634c835b137605ac1f14f8983b2079c7c64f8586060cac53a89f7152203bc7c28f8f15da3e444788353083e3e247c94f9195223e141958a7513ee315c19a83e7102620547c88f938b662bfa7c8c5991b5e3da415a83e29f1f0c0c21083e906a62e665cc88f09f1b1a645994f8b8f9a2a447c28b0f0fba2b64077830306560dc45a38f8b11ca16cc5b98aff06a616646d0841f1ed23e342108aec9f1b1f3c1ef83e5056610727c5c7dd15b20c0c1b883fb0669011e257804709a53e262cc85931ed236bc7c3c3df05660f927c2c0c5019a166457f42cf859e06ec13c4f839a8a0f8c1728df29f0307fc34b4f7f87f60e140f38f7d92a223a43418f7b8f8a0cca7b6c39d073628c27b1c44307b93d4e283804890ff21fc3404f4994ba005c00a89809e8b196418388969b1319ac6c4440188021cfc4004f418cb20c1c4884f21873a0d9a4bdc66d0cde25ea788c533031a2d92787c0c706120cd261bc5970b3205dc61b4f0d8096134a722c7d31c893c1e36987e89d9b005c00c804091db0e344764ea18ef21b02744c02f00661672742c4ab1ac138be341850d0d092ec65d88334853b06dc14e827a9a7306e40f64cfb91f626ac1df8705104132564cb88fd0b9d30b647189a292e70e1c4b94b958ab62a6231ccc950c7121fe5d0888c8b8b079c126435b8ec230b214dc25103ce297a123c65511290916447887f004906162858b7880cb01941238ac3156e2e542e2829b084e2adc5498185104509061c88eba830b26a46128c330be62ad42fe8ab10ade17fc2f683eb10020fd44d8887b1356344c4798951084e290c4e286f916aa2ae42c98cd90e7e123455e8869048a061455d86cf0ca63974355823f048211820c2c6f90ef20612122c4271486281c3b3818515761dcc3ba8e5d16ca069c231824508c906164e387db1dea19ac360837106b608340c243f58c020fd44014b95848e0194560885f0b892d262f68cfa936b085473648d18cbe084435545c5848e28b22bec4270b89091e0be8aab048e0e142be48919a72193a2becaab0afa2d141f88b2911a22ccc0f38a1111d6304c62b8ba11346241c43e88011c5e17b472b85fd0e622bfc2b78891152237a42108ad90b261f74246849b1cba3a145ca8b3a9123395c59485fd15fe15bc2f689f71122164c06b848d1cba2cec3ed87790cd61f5c5b0872903a62892468cb2911a2304c4d1887d0bda395c2fe8aff127f15bc5aa48d196523b74555857d168a2fa40ec83f1060a22ce19a80c50f8522c643481a705e62d92448c5ed1e8e395a3e1c6f30952329c34c457d87e22ca41c688ed0b762ccc57f857d10fa2674474887717d20764750457d96520e342dd8aff1cae15bc468424782fa01945a3885f048d0e2e0d580d285a716ec57f424782fa3b0a0d6c0a301ed05f61828065048e0b4c50f89dd14b62a7c42f8b2707e2109c1c287c315e605f44118c4710423d241c5857d133a265c4d188e911ee21ec79083c108c6062445981ac8afb109c4ee8a5b02fa20841c283f1143e21f440085f70e6222c44fd8be9163e07643768f0e82fb0e141f88305135626a44d888e9184a23e443d8f2110fa0f0423185f70c0605f42be47c3870a109c2bd87c31ef222442e18e6e8f8715ec1c2842714b627744118e77135626a458f88e9184a2fa43e1893f03b2076c2e189b487170fc4182838b1e22239460988f713460f0443e81890bee3d020e0c1c11ea527c6474833485a727c41698e89153217f443e8997180e109c5a44e8985a627c43fd824700ca0edc2138f07082e2d2454e856f0af6270c52083f1060a26ac4d48ecd11d2309447c8371070e0dcc43e880107820efc53b8a950bda1cc4093826f0fba165c2c987f7018a037c3d9833903b20b0c0378e5f8a2617a2444cc2511e10b4e4f883f1060a397c2138f07111217f443e899711ee301c1e0882318d6311c4108189142e294c16948899e0e0e147b142d3860a265c47b83bf05a60f044ce88e91e1a01f44448b6511a622bc7a285611e7604d40ed8e889e3b31d443e4f11871625ca765cc750669397e4f883f1060a15ec72f86270c5a109c7bc8f6d070a3c74788899d132e23a447b83351d960f027b6c38b1eda3c427bcc56f1cdd3db61c589a310f637a2794c7dd1e2b0e8c64f4e5f8af6109c7838e5f10452fe60628bf89e1b009c01483389dd717cc43e4ee78fb61f74568452d870e14b24f8c9f100ca091c42f8aa893e3091c03289f110be) (q (ReplayFast.packedGroup 6 0x1d42785c00f1e152fbe0078bee986f003c61b4db9801e36e278fc00f1e3d394e0078e529c97003c7254dc3801e370a043c00f010d38860078e209c93003c7244875801e21d2042c00f0109010600780408113003c0444043801e010a022c00f008928960078a249b5f003c6d74c85801e32126fbc00f1bed32ee0078cba96e3003c5b84b8d801e2e325ebc00f17ad2e3e0078b8e80df003c0374b87801e2e1a3a9c00f0ea52e2e0078b8a9bcb05dc0b583e088e3309448887ff1be211c42ff85fd1bc9400628984fa9f8b0acc7e24f1d8cb6225a6edc2b1052536c60b5814c97f70de41818db10fd127be1a3834b074e08124f3c637086220924ebc3fb1011077632989d703ba277c4f341dd97ba269c0ee49e79dd22d9412582a510d1277e1098bfb0d55275e0f281dd83ba2de24dfc00f008601041808303060a262c49d87e1134900b60f08307066d004e1d08dda8023279c4bf400f802600440078a3913ae00b44f740319e3a2fa2016c03113be16dc4df83a300593ffe335878f1f853ff63c5883a9f7f18bc4774fbd832e04027ddc19702993a263728c6e87ef0fdc0f4833a9c470fa4182899a8197100c065833a9b3718d46464d118ed2208251ac4af1b55018e2188884805f18bc411402d80c600bc0168faa8307178c2a58726830306040c1882293ef21043d1883c93c70ba411a49d39002272e6128906938f0c2448842c985aa0b220dec1bd036a0cca164c2c908c1270e18785611221043e0518b78806708341ab403193ee271c4e580130022003c087830b127600c44c18d11001e004400989f7138e272c087830b127600c44c18a35006500c66cd802f0062102c1a540338026004400787fb138600cc4c949c393be003c009801113c627dc4e38d9b005e00c44e9899d10ee270c4f78e230691274e4fb89c71b3600bc018880307ce0d2a087c9f7138e272c6cd802f002600440078031021e108449d89df06960f9c205898310aa28d440189f7138e003c00980111396043c210893b1b3600bc018834b081600cc4e9898313be21541a489e3133a21dc4e189ef1c470ea42de89709a2321544ef410f8026003c0088d9b005e00c44fb89c70692043c4f783a91d1225c2087c9e31f7e043a4f1c9f7138e366c1b88e22821f27dc4e38d9b005e004c008800f0062043c47988f5121226444e189ef06920d2c1d483e712e2118c0d589de9387366c017803113ee271c1a480130022003c3f489e313860e944f3cd1112e1043e4e580130022003c1a9810f121221dc7de897f13ee271c6cd802f00260044007803106923eec4df83a512821fa44f1c6d313ce278a7ddc9cb002600440078fba9f7b272c1a989f7138e366c01780130022003c018834907523ef27f1c5f710053e8e42f8c20821f272c1a989f7138e366c017803106960f9c08749f79396277c7d189f7109e10b47fe8fff136221ec7f14fff9396275c7d189f719fe277a7fec9d713be3e8c4fb89cb1fd723cc4d58cfe9fc7272c74489bf06060dcc031802f005a0d4c0768fe302393a0e1fb8e8285430fdc19982a108c13f8e0d281af0326063c7f14fa3801e004c0088ffd1326275c4ef8fa30b6a25fa7d1ce89137e018c017802d001e1f6401988591f463faa7fec9d70b5e277a7fdc8550bfa21f27f1c9cb06e6366c0098011001e118c66583e71fc53fe614783e4821f043c2314ff785da11527fac28f088a0f927f9c3fb085a0c0c1b989ab13623fc647488f310f60ccc1a8823f1fd93fbe42485f70c5e27e46b84fed87f621242304feb823a041c70c819d10793fa614a83e29fcf0c0c1b9842b01e60d4a665c3730842332a7f2c88f11b20bda7f1c3df12753f8633c87e89fbf1ba43fb4d118b72008251ac9df002600440078d1114693a260078013002200842db89de80cf1fd43f886fb075900ce0318033005e019c2cc8e890ade18727eec7cb0fe13f6e76588009fb31e1417186c09faf1dbc44749e7806600c436586d113cd3f5628587fe9fa715bc2cd4fd18c4e208c2e8841f024e0f7a688c0130022003c2fe8d110ade264a7e7c5c112e13f362988fcb88de138a4abc95707bd3f263e6883893cf32ac4f34fc78c7a178a0adc46702b611827e2c3cf052510e621c8def10413f0e14787289a23004c008800f0bda17f468889929f8328e44bf4fbf90ae277a7dec9711f7703bc010410f834a03b4017802d021e04744df4fb9885a0d4267bc6d303ce33dc3f44fb78342066c1f04fa39f423e8c0d74fb58b6200827d9c6bf1f631b143c282329f5f195c32c88629f5b0eac3fa4fab824a04840c881ae9b37275c3ea8d9b13be16bc4e94fa9819e124c2488b789f4f22544cb4fa58a8617a27d1c19310793e860ca81ae9ac707a46b147518ea21d3c0374f9f87523e7607083469f3701ac03487649f331be426b4f97890614ec25f4f95896212cc5b34f938822104c0374bdf90262044208841317bd2fbe40988110d2e05dc5f74f8f881a103c7c74f918842335c1a94f8f9b5e01bc29088109f1b05042f447ed8b662a42122c7ed048a2ccc2548ede9f17215459442458fda12343ee87db161e0dc412283ab1f0a2a427c4c479097d3e162db8b289db72c742b1889699af244447842459676194c33b8ad9060629cc51b8aab042a079c3678e5d129a25545f18b731192335c3558355049a) (ReplayFast.packedGroup 6 0x1741b9809f0829098e6a7806114ea21745388d550106020403f83ed214629241808d4f00c229d433b805f06e60fec1318a4d013f0c94104809f1482266c68f8a64813f353c52a8a3d013e026c04083ab210609b2131c3fb14ba21548518a4906e60c046a78a55147a027c04d808120da267447489fb066629040ec83ab04da098c37481cf0475428e6a78a55147a3abc6a7806110ba29d2850c1c70409427e2058818a13b0a44394509b81c20d2a84cc0c50b29425e1fd8f7f212b2674400509384420d9a848c3a501c238026aac0611aaa29d2847c1ab07f6330e231846905960bda52aca5d0b6e2952050c06114ea19dc050809f0f7e1dec661508d8936164a844c30306a9421e4ce88f306a942163208fc89a3f217468f4e45818a3f4a6adc7df0f0232926a5c88f1a431dd45e782d514d125d6181897498bb00740724a519a8220824fec5fd0ffd01860308d4f0fba297452a85b70b5e28f452883a313fa31725fec2a5055611a25c4c7dd191529a632986aa948b0c5c7904937873a3bd2481c7330caa336434183e703b20d123f5c3931e0d018652e884f14922ff4520837b0fd6202c532806114da3c1c4c28c07210d202e21686530d9e085482b86aa80c33e8c03047eb80c229245fe8a4106f6297442787670fd626ac43b8f0714da202c6908a649017217c40547eb9492352c52e406194922ff4520842d14ba213c40d80a1013e29c403089030e661fac534490380c229c45fe8a41149210b4040881b00fe115452e884f126e29144818a690caa2e2441089a9184a2594400871107ce0fac137903f14992e2640d80a1013e1d9c3b487bb0f7a29943708860920729745248bfd14820184216884f1036028404f87eb92061eec3de86f910c10186538867700be01843b28d4f14922ff45208731126e291452e884f085a240c03f80811036115433b80a1013e1fac6ad493786f6079c18183fb1a8e2f023f5c07f0102020c52e8731211624dc427881b0fd60c6c5c48801132e301c6a5ccff14a92e261f383eb1b922932481c7670ef2208453289ab0ca61b3c10a895a8fd742343468d4b1712240c3f587d69a97187c27c8d4b0bc5240e52e8903140a32725feca490cee297434680a1013e026c040807f00be020c0308bfd0ece350c53686fb0f7e1eec42f87310eca29c48428a45074e09ac844823b1c8a422c49b8bd1211b15dc2ba8902a117213c2f989531a9942162169085133a2f02844c09f013609b40e2826a9a9b213c3138c3a97fb29745fe8d4ca10f29242168a5d109e20943148a5497fb29242168a5d109e208437d8a49085a26ac5fe9085181a2912842c8f314aa027c04d83730606401c5cf820d147a0eac1354bfd94ba1f6c52a8c5d17f9420e374823b04c542061fd907f86060cd283ec149197941ee1ff86058c0a200a83cc3a30fed347e050809f0f02347a83bc6db0fe541d60e683e4a0e715d43eb4ba38aee2e8a838c1f9069541be4d5881ea0db0fac400506b87fa1182834c42d173d419e27c85e288fb11f43eb5065890a12fa831c2a508c141761b7825d06d141565d98684a0a305241f14d778e661a0a6aec5cf0e06207a691c92501311a363468d4e9787344c354486587ce0cea346c7d10c3e4174528859320a2028404f8081010621745e18a610cc61994345868d10c92f0e8288a5d10ba29d442f8a710fa2187c82e8a510b2e1f2c37c87f706e235745e18d771a45357682e90549a4729c46ae808100fe017c02e80830166035c06d8a3d07da10740d583fb16d6348c830c9cb08c54176050809b00c215ec82e8f9920bf11fc256505d8cca29a43318a6520a23574050809f0102020c42f885d0dda29c453a87990f7629743b487310bfa1ffc4cb8c07132a295282dc1490bd1415e68a8820a0a31f2c6294d558142027c39887331aa936561ba899a9abb210c82b8a7120a229b430f88110f9636548288a6d1086357282cc91111e22e7a82bc85514b9415662e8a50a0a7158c73f802e817b02f4083505190ae2972827c229073e09aa826c3fb1fb5412e09281230162041a363c7cb0d8d41263f187d6a08f03842cb504587120fb27c4c4d51f12135a821c3eb15894106205903f86320f727fec7df1ff928663e38a18a07b2b145768d7d15cd278e1b589e306d140ee148872ca0670d241a28173206540e618c8345206f101c204806ea06b0c6c3348349068a1a5c34c81730a4240ce160806ea0630c94193898aa05f21043e58728a05b1f3c1ef83e502ee0acc037502b874e0ea401b502991ae26ba813c52302ee01ba77cc5691df140962068812a04717542e7818702b23a3a810c8151022103c5b8501f8ea6104c40a501d92a223a47bd8684a0371b9480cc2270d81405e5248017002a00644c54647a02e191c4015017934621ec32542cd9042311c0c082cd16c94056429884d168d391618e866b0f9e0c6c51283170632391424086bf0d921b941195013937a28ec44550118fc61b0435f84b9045e0112807c9c3061a21aa4b7c05b12de1d02806c67b1ef53e962b78fa51979402e05e8e1aa01328f400b8019002a25c2803c30306e60d42802c7d50f9a0d9c1b5819d02013e5e26b8f9709a5400e5ef835106a608540778a8897bf2c1c4da8adc801f003c5ef4f8f801e3e3a7c9c00f1f253b360078ecc86b7003c1ad4751801e))) (q (ReplayFast.packedGroup 6 0x1f543e88e4f214e03f451851598d9615cc2b880210fa21b443668a9b160a07cc6285157a2a61fa28aac7cd0fa21e5442085470d91454e8a9837f1591454e8a983891565454e1b885730ae200843ea87cd22aa0dac80280e12262454a8aac22122a70e4c54d47779042311c3bb50638556418a107c37b061a083c7dc5151829a01bc0cc840d050a0f728a7c371069239c28a6c77d0efe00528a5d14b0ce219cc4a0514b8e4e1cb4173877d1eb9452606b8596a04f409c55086d11655409e36686d31545017602e9026a0570174815502d80ba40b2819c05d206540e602e9038a0430174810503580ba40d2007c05d001d3e3e02e8f8e9f2701747c94ecd80ba3b321adc05d06b51d4602e87509e1701747854bef80ba2fba61bc05d186d36e602e8db89b7701746dd4e5380ba394a725c05d1c95370e02e8dc29c930174724401780ba005a00ac05d0029006602e80189b5f01746d74c8580ba32126d9c05d1b6537de02e8df69aa701746a94cbb80ba32ea5b8c05d16e12e3602e8b8c97af01745eb403780ba00da5e3c05d178d01be02e806e970f01745c3475380ba1d4a5c5c05d171536c61f18db107b9451e00d81c707c636c60cc8db0a28b157c2b08bac96ef1b4410a8b770fd1450e36681e917ba0aac19951418dc61e0c89fc4bb0c3544f658d802f168d44ee02e8a4d002a006400b80450c3544e63c087df1ab61afc25d8a54a26f194c3668680a26b1d1c395513380ba1834304806ea2631f542b88573069207c4020512f81c205bc0b88f9d0faa165a896c39b225703848894d778caa35da894c2bd0411449e1c38f0ea24b01747c9881322470afc1a5470d80ba00643864d9380ba18ec31e8d92a243188c3128d911079447e4338869060e3a0a88ec83b1f7a0dba88dc7d10a42148c2cd511980ba07fc7c086990a4240ca88bcacd042a2c8288ac7cb0f9a43ca81bc05d206d444e7ce834922230af4887c1770835443616082bf0699442e4e5906ca21317f4681510780ba1d4c3945105908e27f27aec05d00323d727e2c05d0fc60dac3628fc50d8137e60ff8348919305ac8564459834237e2125c375042a1b3c32981e70d0a25344aa8b731192304c1a8824b08b20cca881c7cf0fa61b1470b82eb046544064128d1514d143fe396872705ce0a4a87ec05d002e005400c893aa1ef1c9c87b872a90671f2c4198726a1f71f2c41d50f980ba1dec724872b107643de33982e50525407e02e901f102143d60ba8346a02b40545a150f380ba12a45aa86950d32368429182bf00dd3f7e3ed8fde9edf1f4c3e8819f1edd43c62a0848109f543be00f84f5052943b63ed86e90d8143ae3cb8840a15b065c85650e983b20b0a873c14107c5439617e826a9f7f1da455e48bd8dfa3efa45bc8bd116d438e0ce80c2a1c310cc1858358a1bf03e404250dd8ffe436e43c8c3aa1b30abc17f50d784de1c4286acd6721a721e483650d184621b02867c9111352209a69ecd3d1a05433615e83dca197220c4658278a19341b4863c8791c7543163b4880aa187301c47e8823103e173c16c85310eed38c632a8e30a1831be426750bf955e0c2c55650bd8a2a13f285dc55b21733e9c3ff50b795c6079c54b4e0d9c1a2a5285ac373070a2a52859c19d089942c62f585e302d6052a857c0690c4142b605c814aa1572ab453c8aaf21530df42108de8a14f017400a8ecc9937326c57985f71621429626284c70a49428e20c85eb0bc605ac28f86209a4f12346935085844a0d9a841c173083941a61d083e5039a08d281dc4490f2620ea5cccb99173d406e02e8017003200544c1500f89a6135428c84ac9f8b06745e34fbf809609aa7dec2eb14993e562de8a80949b01745264f638e661dec5844a218d9e28820bec32b02f938ce1be90689ac71c0471946c78e6e358a361c05d02ce01ba30dc6c70d85185e30b806b0c353d7e3e2900e9ea721347df4f37807a3e520bec81b02f93ba601d8ee899ef0e3467b4241909e09022bec84f0af93aee42a8eba9bd321546f44ef393ca3bca711c3851c453a0e1c28e829d0b1d6474248a3909e228a4d3c6cf134d391e2a58e4699d7196c6754f1f8d9e3d7a788c7852035393601e8f109bb721246b84d558cde39326a7c6732075350e2378f529a6f0c7c7b142458fb209120e0c29f0381347e1718f369953074c7e24c9d838e376a4bdc66b12f5317e269853b09ad2fd602e8017002a00644b54a7599522992538c4bb1c8529b605c8fbc94cb017400a8019002e2892530caa704522cda52ec0d70185295602e8c5e949b005c78f4a498fba0e8c6bf405d80ba298452e8d4314da2fd464e4a4187f628f61b98d368d4710b410a90068d1b0c943eb461f8612034a131c7e1063e110c1b340bd8036039205bc8470ffd02863518994813f1bb460f409d885a042c61d409b8c563232041c5ed0b2502061f8880080ff10b480340618db21b0202fc1cf046501760308a751a9e21746a7805d0df2028202ec06114ea353c3ec8a55147a239c6a7806114ea01743ec868d0fae295451e809d013601fc02f8eaf017a047202fcd4f00c229d430f881100ba1f6434687d700fe020c05b87f10ade1e6c842405d80ba018453a8d4f0fb2295451e885d11cd01761318d4f0c3e018453a8859102a0f9c40887310106020403f83ed21462924180867700be) (q (ReplayFast.packedGroup 6 0x2b742b980211d5612a43988699010207e45594ba9a2a6163458688530c622b741f5856f16022c0c6018d750f9a1f44365915918a2310c583428d851a005a2c6c58d1703215c581484b84de075a2c6c58d160a15bc3188add0ae615c4010884b0eba2dc430a8b8115663e4c7dd881503e2216c7378a9b1df62c3a5c0c58d160a212c3a38b090caa1d7c398863115ba15cc2b880210ab20c146528c510da62ea454d8c311701329656e83e907122c2432a85591b162ea40ec8cbf19912ea656e83e9060a1f542ac87d103ae09bc14b8e4f05ca2ea45878427194a23ec1df4ba98f9a2ea2425c58d160a15bc580863115ba15cc2b880210faa15643e88cf31b5e163c5818d4b15660e241f4884b161e2e1415982bd03ae31446c5c30511da1fa454d8987044639ea425c427109632944d54d4b8faa07d4208834a99e71634582856f160218c456e85730ae200843ea855916fe206458783e7084e2c0c42589ab136223a443b887b0fd62a6c5c08ca5156633cc1b88395069203845404cf39606109c2be8463150206948484ca590ee23a4182838919923f8444b4b8183b207c46648ab28b1b18c456e85730ae200842c681f303ee07e46d787571701163665287570fa220642c6869a994b18c456e841315661f4465281770eae2dfc34b8b0f0de205f2652c4130c622b743e8835b0d361a5c2c686f117032dfc0324413970210442098ca497031f541a58fbb0b1e0d6c40c46318c622134587884310a6456c58646318ade2c045298a1713aa1f446798987130a30944878c070c622c145c08b0f1a960f9c6c5841f07962084623882322be1d9c3198b0d1002200c398850f0bf61ca4584873b0ee222126c5ccf3130e243c4c28c070c622c145c08b0f1a960f9c4c6895d184a15cc2b8802114a627543ea87d11b1605442078169161a0f9440088030522071c398850f16121a5c78c873b0d961bc4583886915361da46728ceb1a22207c1098e4c9b1733cc4c3890f130a301c3188b051702352c1f3856f160230942b985710042362c8af8e589b171f440e382851ca5352e5878d4b0ade2c042b9857100421f541ee81c71b9e2c346c58b029b9f1d5c8b14d8b8faa15642f98fd0970318c45828cf3130e243c2b98571004215bc58087d50f9a15647428b8122d201bc6e783dd07be0a2c093816b0272455c00b8b0d0f0e21043118d8b0ba1373e3188b051d0a1f542b785730ae200845c0916900de33cc4c38c57130a107c2218447088a2b2400b87871b9e07640fc91471566455c51e83fb1619373e5b985730ae200843ea87cd0ab21f446e78291039a2c247dd8ab30606225432d8061160d3eee3ea80e30695373e1f181d702ce08348b54b818c622c147428cf3130a2dcc4c38c570ae615c401087d50fa20f9c81b8ab31b9e107c22183cb159228f45c090069b9f0f9c3188b051d0a33cc4c6895d130e30942b985710ade2c043ea87cd0fa2373c2078e59961a362c4014dcf80423214037916503ee0acc58486971e32075c1f286cb160e083472c865b1b9e1aaa742c5730ae200842b787d50f9a1f44035806d1d0a394c58381d9038a071c0fc915922ce2acc1f38bfb1592110c1b78fbb07c945ae1a59007156545a6034828522cf0f741f184470299459614887291a9e1e4427d51638fa21a6c255858d103245862078e51881a01ba6efc4dd110932963e8806f06b63942318cddf161e15bc5808ca519e62614603898d12ba261c61287d50fa2457c586863107ce0f746a5c41f1ef2208a318ca53142e275466c880110062c24398873f0e7a17ec39488830ece1de4410881f160e063431886cd1a95457e587856f160215cc2b880210faa1f445818e6f1876212c40f8ac9083e1d9c1ee83e51b86103c584814d0ed2065c49a8b069bbf377c586915d90b6456e8ab8cbb1ec710346d74ddf994a33cc4c38c250ae615c4010856f0faa456c3c387891ec6005c40084471bbd456e58087d122ba2c24394873122b532966798987184a15cc2b880210ade2c041488b09194a2c348aec73322b7374c5814ca5994a2c3c2b9857100420a146d7915790b640826d9c3451a5e0d2a652ccf3130a301c6d987d10ece15cc2b88021039a1f341488b090ed232945834db390363de440f4cf3a2a61f9c2b98571004215bc3ea87cd0ab21f448ab86cb22b22c1c6798ac918a21b043628db30a92456c5828f0715363c443bc80171612140432a915d03ae09bc142915f07be04e403784a50aae135c0258a30a2bf1d9c1f38bc9161a103c5b88daf102201bc85287a7094a135a5e4c65519b21ccc5e4515d83b2071c0f883dd15660f9c181889511ca0cca8add1570d96456458387d118a215c46d9857300421f542548eab0d32071c1ee83e502d23212628d159160e1b2c2b9857100421f440e2822315361b4c6284db3883e33cc564915722b22c1c36585730ae200843ea87cd0fa21b043628767178e111c0cc8b0f104226ac4d488e912ca36cc0eb826f05220a14584915b18a33144582515b8ab2195444b871106061cc43998ab3161a36bc84f4db383b2071c1f183e7147a2acc0f881f915361b4c5824cf3a2ae456458386cb0ae615c401087cd0fa208bc67986c11b66455c36585730ae200848ac8b0719e61f4411787cd0d8215243f3856f0faa24d48ad81c707ba0f940b48fbaa2b7) (ReplayFast.packedGroup 6 0x47d60d08199197947868f58519011615bc00d91e1231947ce76a8240a3d719cc8fb45198dde14628e9c32505d2467614581d6a2b7111422380168a3347ac1b1801f091a12b420c806d0a32130c8ce86e30df2068400b843f05be11141458a55064a456c84f91d323ea075a8f7ce850fd1474e3e88819079a17a28adc6fd0d96107c6a790151906456c311832523e607640eb87d10bd20f348e98823135621dc8ed87e906e20d128e9cb471666474c8fd519d9a9e0c9420f919d0bce178c0a383d90fa21f3400b8a5505da11140eb8d5503b21be48f751f195422cac5968acf1a2234546be51ef8d961bf480a8c83235a47c4342894d1742301c5f1898d23f6208c8fe91ef0b422be46758af6a3fb1fac54d51fb8fd62aaa8f5c6ef23d547e603291db15d147de17682e50e5147ae1b184c9003e12b420c91e700d6006c0a585e723d619128fac6fd0415320e6418b44a3e746b431186cb0f7a210c8f88685129a2e84603898d10462aac3f58b44a3e32bd45828b3323df16c464151ed929a2e84603898d10461fa45a251eb8036052c2f3801723d30b7c176882f0f79479e0d081990bcd47962258449002d475e0be8aeb152e2b8c8eb8ae6a3c7059c0a54363a39615bc1b1808d00363e948f0c14b02ce165a649c3051925477e3eb81d70fc208e2074c121024605b407451dd95f2196c57b5117a22e2a7a8d2cadd0ab62b6a5a8d1a515e90d8e047832523963e942b783d916a219a434886f10db2075c3eb836304712d4637c8b50a3a346b48ccc6851ac62af40f38aa496a31bf48e58fa5079a47442a18d4f233215bc5a851db9ce21fa28eacb3d165e38c45a14b51891a1b2c3718b50a3a3472c7d283cd233215bc36585e309ee1b8c37e91d4a38746b48ec8c831ce6470c5988b3f23a22ce28e1d1ad17ce261c4c2894f180e1a148e691c2a3b32d145558b41168e2ccc56191d78e6633da8eac48d16a3206420f859716a240568c3901496a33b0c8d68c8323aa39cc5168b510fd2261c43b894f0d0a00a40f38a03147e057455451d581c228c2641cb3d165e2cdc5a18d111906358a8e9cbb31c6947463428c831a213d667ac8b3ca39b2cb43b48b2aa3333e940a0856f011a007c8cc84e9099a1bf4221806f035e47328e7c11d146147362cb8d2f20963da40fa9038a3971be45a751c9968a471e8c88afea38b2c342da8b26a387461c41051bba3762d1a8ccc63b0f0e46628e0c2ff237f21843de51bd8fae075c1b187e4a3772ca45a28aab166638e4561885119ed31461d38c50a3730e9c1a251b796622ce45548ad71582092e181824aa36b2d1c5868629164d469e8d38b04a3672c843148b06a36319bc5e851af8472075a8d6cd8d165a196c59551ab961618a459251a996a22cba8d3c629163d46962fe8b1ea33f467c8d18a7f0b6e2bca8d1c5af234316cc542519f96063e54577519d8bce0f3440c519b86062dda630c7df18c146662f1856f095a1464261854ca32f01bc2788e48a1cf0c6439487491bee40dc8735195833a065c1f25193832e02e40834c058d9a29a460287e8a32316c458750678aea419a8c7c2130eda1aaa8afc01722bd2ee62088bb8a31b15bc7d28d810bd1462e3be877f214d46263de87b705b60abc37882fea30f214c4248b44a30b1e2c42051838fa60d22480c1fb069910f6480843ca303198c36f86c09d5b04b4756517f8cde19b44c5517d90b630c28bdc0fb076945e633186dd21e545de0cd831f07ca11641598294a2eb010c1b75173985a0f028b8c883115204ca8b7c22506dd45b6224844b003144fe2cc8da101c92d7637584b916b9212e42583be8f2b1e5489f516b81fa0d92634c78118d145a627c8726a2cf3ef4362516585be1ef28b1c4d90b9d457e00a801912f9456e2a581a105da005a8acc7830f0a429a15dc7bf0f6e0aec17f51539172221a8a3c4f921fd435e86b83dca10b006400a80170041331e61983c10bda331a65fc3eb1bd232fc4835005862e0e648424fed8d8208c453a4fe183f20d224a2c4431081073e4a2864e8393073c0e482669faf1cac39381d505253eee3b88fd69e4b367441d8787214d22de06e83468d4b08a43f1836a859b16c458242a58f661eac161423f847e1792150c56f197a08fe2f1814109e201ba10ec3fb0592118419982a1047e087445b81ec821f212421686a50cba043a0aec3fb109224244ce89ab1fda118c5e08d71054a0b340ae8f249df70e8c1d080369beb10346fa4eeb87421fda742c39506fe29ea73dd0050442010a618ccbb1862362a72cc6f9183d373e42a8eea9b17204c40886131f25043e1fd8373060620844d589a9136223a44798c2510f60d441a98d7116d60a8419a81bd02c2143c087429785660a5a6bdc1f30d3133ce3b48d7b19c932fe6128c0298a307c41a24c43902a2044618c75d1f252ea64fd8653186118c60fc869a8b1b454c621899110f626146038987184a2ea4587884d0b1a2c343188add0ade2c045298a1713aa0fac2138c3320da118c23085f90bf6418c43482cc98872ea4587884d0b1a2c343188add0f9a1f448a98be70d9645646288b070d821d9c6218ca5932e301c6b34c4397522c3c2c68b0d22a62f9c3e686cb22b22c1c3e88c510d821de4584884d0c622b746218e2d1609310e8ac8b070fa21b2c2b88ba9161e21342c68b0d0c62))))) (q (q (q (ReplayFast.packedGroup 6 0x490e18c92429fd30b9416f82c28baf10fc18f8fe888ff11fc23d85750e5a47dc5b083d90bd606842eb524b959e0de455c40bf969e126c05f5237863e4122917c2890e5946f62228447003218ec3c3854c817f1bf405f4f31834248da1e4cf311609087659a8aa523362b4a05fd24b0952087428f86e3099213348de924b2266182c2c8860d0ade02fc43082ed249e48bc3f28455033a051c0d092370f4a1f5c1e49243864a081a3d2c7d30ce6490a1e4c2890fae1ca43d283c8a45f1104917518ba14e462c27b872aa4a31cb439484f70ece2f3c8af524fa2660c6481b834706c60ac41f181471eda1152926d24d164e215c5a151bd843a492c05f860d088e06bc22191330b22147c266924f057a0ac437e91bd06320d1c1f183b323260472927c44306c646f2701c63b0f22380a8dec6fd075e46f2926c85310aa2c921b1c31906c5492e10e86ef196149261ec85ea87930f541e482c2a48f265456e52458fca48aa41bc5d9106e1c9a72fc5751cbd48ae3eb8643063a02128b2c7e119f9397e00e84f91cbd417e0328aeca08b0d2c1a2839b01cd3f3e0ba817706952fb656e80ef14f902fe37780be8b7f16fc2d88a80936b2bec58585b31519115e1cd9216817f087405f89b503421764915845716c2175e2a5801888af02fc10e89b50bb248ac0d090452266164430685db0bae13340d08bed0df23f3c32284571c4248e406180fb14613f3e0d0863b1f9e1132822c51f1962417c00f8e47003126d605f821d099a13248228591093626d48b24bed850e005c3398beca2cb44cc305856f0df21b8c37e916506d946f60928a30a2cb40548b28193248a487414383210ce646f40fa806515c229f42e08ae8a48b06740cc80850646030a921c0c3010926d610e80bf0992133428f84c30bda12343bd8b61095a18342c8860b2266380c3bd8bc51f9e26d422690b3248526d637e86e30ef6107c36582e505be47dc3de86510fa619cc4218087241228141b889b5133a49145bacaeb15ae2ce45a18b751551491640183e70696076491e8685174226343f48c3315d148f66198ae2936b23cc43b87e915d22a9c59b89b515a93f3e225844923ca06bc00a8f490e1a48747e75165a47a114a176c2ed22c902fe37c80bea48321244278b26817f472c26680bf043a49042c88453033a490e0c991cea48308748e584c9017e182c37c923ca47f412c518523d85be0bb48df40bf817e132437c863b106e20bc0d091652477364c918c019245b005c91640bfa39615bc91b821d0b22183426680bf0df248c291cc32106460222918d231089948de04681991b0217aa918c44b245f06bc90e8a30817f08748e584c90c1a15bc047808b05da0b7c6c085eb029648bc37180bea45f20ac3de504588324112906caf90b622c228f4cafd161a16c45a15045996215d400e8e5f8bd605ac0cc814a92e31e94161421d8dde08721b1d037069508768f4821d0ade0d8c40c840d081e0f3472f806e86c7483410e91f523d248bc91b905b06c6107c365849b00421be44be89830112188c2b7870d202a208c4d5887717ce16e44b890472089483610e91f523d248bc91b905b241a0d8c41b8b61147248c291bd22f043a47d48f4808f088a191291acb0f0b722a42917c21d23ea47a4906836320ce2e8c04380890df248bc386523386fe1fa210ed1e9241a0d8c20c91e71f6a48cc91a92370a96006437c821ca46f1c9c39587d107b217a291ac2ed16c2021a919c5e30bce1f441ec872ca3d31bbc8f45203833202142bb85e4a3d347a41b1920d240647d42298363241a480c8fa91e90ade2dbc00c8015245e48c637c897ea45f0064916c015147148562b792150bc947a61b1920d240647d42b7808f0992165c8ff8cbd23d21912901c41923ce48ac51492030bc6391c2a5905f00da43da514c419145200642f484ad0fa201b487f522b85da39ac87b5229974648642f1505b802a150c7dac57720b508764bf8fb5132506f60de821c9a630c746985227967e2b5c59c8d7d155140f6572903d152d2f7e5648bdf1535489673987e8a4472ba455f8305078148862968a8ea41b1bbc906521f860a0fa41e0521d823a0d74092521b811e1132906d1cb0ade48341b1918d029248642f183d723ea486c90e84550936021a90ec56f0bc61114902883500321f5c33a8a390dc2364a90dc4430936388290ccd8108f6022290bc317069142de85b8aae9f7f3efc55d5215a3fe165a909c59723fe46328f9d1f31c75484659f87691671483e1d28346a41b472c8c68199241747fc7a352098f661bf410384170585361e3ee8d86a40f01044f151ed87120dcc56a51d5a3da38d441189ab10ee1fa48ea52058c76178c901c5750aee0222514c019002a28a42565201811e19128ffc0b323c547ae8ed8b2ea3c3238c3e451c38aea15dc04350e995b62b842de8a7c9d0b2bf42d88b0c9c6b38d45a34c3f95d62b044fd8aa8859b0b3457a451980d601b420d436386c614648fa801723c23a148f58c3e9d0b19a434891d2987f1be461f4c4187f62ae261fd1e10a3246341e688190ade0d8c6c085e30c4605048fa8017087e111416f82e5083e123436590150dc6320c61f90470d96123480a84a50dfa01bc87491c2987f405461f8c41168d30fe74291ef23da261461f8e34988331048f751e186c614648fa91e1002d) (q (ReplayFast.packedGroup 6 0x494c18e80c29c0719cc143872c99bb191c43090150986237c3de8085055e0adc15c87290fa61e941a580ed01fe01945ba8cdd15d1191e43090151c061dfc8a6877d002e25f44c18941127625fc4c091f907d60e4c21386469c07237c3de82af056e0be415c87290e561f4c27b834b23b5039637e80e49a5f1ecc2cb45199cc613c404584c3197a067c061903d2381130e09d8145207a01ba11bc36f06ce45ec02040e5876a0e0c37184cd0d96130c11b85190ece398c20c871f0b2e34bc0728623248a494a072c5e502ce02cc856818f02461f9491580e48a3308dc1c186e309920ed428c84a5246a165a28cc08b095a01b48e0423789860e0c37183b5202a08dc3b3877f229a1df400b8f5d17ea1c3480b894b07260854602423787061b8c1da901509862dd426680bf0d9614642528597242a1ecc31184f71c0638dc339872522ea475411b806f05f20bba28cd01516ea12b420c806b0bc617a43d987270c46049c68490ad0ca219cc28c91c9075e42fc7158121135626a470a889724b24692261c3b507061b8c05f84c3094a165c91a87672479494e80a806515d22bb491fce73181148f680a86cb24be01945748add15c22bb47398629181148d680a848d0d9646ec3118e0300ca2ba45718a97216e2b9473987e924132ecc72e51f9a02a1dfc8a6915f1eba43f4477870c9c6f40543948e03051a38dc14191dba3aa406a71bc06f052603640434e03a02a038c06d806f11be25f44a0893b11de25fa3d9c5e3190617a2261c4ad083201ac03685e30bd2066c71b8d09215a006c8a690ff0e561f2c68f836e876b0e0c1da84c30992380c05f86e30ef632c489988df0dfa164492687b316ea476c31e88750bb21f4c3958e6b05620acc1a591d4a3b70e0c26184c91c0602fc3bd8cb12266237c37e859113ee20fc3e587cf1c3e1ca42ee828305620acc1a591d5010a030c07c8a30a3ab00547ae90fd0e1a0fb4514c94b07d623b23d9c77b0fc228a44fb863d0bb239ac3d94cdda17e39c48ed8987130a253c62b8b7319ba2b8c54b90b71cba2b9266eccdd1c190ed637e84c907061dec1da87cb0e4e1ca427884190b2e46ec41487bd05b643628ddc5e5242a1b0c059903d91be02121dad24d076a1bf405f83830dc61dec41d91bb0fa60c0470f87290832074c2cb80b512d6250449d897f13160dfc81e51bb817e0e0c4fb863d0dfa1b8c1da924d099a1f5c33991751f4246ec1d7923ea377497c28cc4ad083201b428c85e9040a47fc1a5517580d612b42cb80df01c6036470a90bf12d6250449d897f131640f62108b76876b1bf49268a2907693b3600a8ecd06dd28a618b8321064625dc4c18941129624ec1f588ed12fd0ed605f83830fc227dc31e877b10761bf45b787d70ce60ed451484a50b2e01bc8ff85e9207a1c94904503da08e036c70d917494531064514872b0bd20b8c856836e876b01ac256859701be038c06c83b5207942fe6cb90be8707495c1c1512d8faa1f341b783670736402a889cb0916464974635503d86d20d9c020822b214d0e0e1c1924f24a62d3c8c68f031907066c8ff4be397c62dcc50cca190d59281658685b9151d1ece00a8ecd149a0dba1c1d03d0c461ecc05f848d0d96405426684c90dc61bf48d68c83070644b48dd925b24c647e43f4904701c20dc48898a0502420c6c02051bba02a38d42f691baa25b12343118383235a405465884ad083246ec03585e924b6498c71b90ad0fd202cc1b88120990746b4311848d246a3b0c6419265247a475c89690469907320c80a91d4a4cb3b0c91e91d7140a388470d8365038a0d242c880e31c6e46328eac37123aa1fa44c38985129e301c40f91cd24ca497291accb1095a10642f4806d03361914047854b238146ee5a291bb208e471a1c1d015070648d45a24383a4b6498c1c187e8a4cb1da46b18b38a4c7261c4c2894f180e499c411926308664992934c367038a280271acb3316822d1c71a8b631a05475e80a91d6a4cf2bac59c8b3f15ae1da45b65265a4ca2b8a931d263159d49967188ae6a4c72b4c72d8e28a3af28b403291d715d1494e2f192530831496647c8c571c1a0fac6df514f884e2b8a81ec7b3202a123436590a30dc61bf48d6926316ea3b0c3f28c8323ae40f4516904701c217b48a787d324b1498e37191ad21461bf43d99015091a1b2c761923d1906475c516926324a540f61c191ef131a26144ae8c0716e640f4715842723662f7c6358d111645498e8968a30a4c3109c575525fa08e28c2641d01515d2109c641525d884e2b9a92dcae915aa10cc64147b38f66495e2b78b4ea4ab079c56047b38f662dfc927c60b19611ece92786fd017e1eca909c63b0c7a48ea8f5c01502951ece37186cb24ae18f431d92130f6647aa909d24d16ea12343e78b4f24aa484a8f5d24d16ea12345a792130bda36a43eb899d12a221dc92c91d123d54966504831b1f81495e9268b75091a1b2c85189f70f9e494c92ac5ed0b22453a5bacaeb16862aa456b838108422dd28a7d24d235a36a44ce895110ee46a46b18685167a2a940ec914f1e0d494e2f19215011a3602927c0bf0dc61f844fb863d0c761ecc927522da45a364a3d9c67503aa005c0e8878910761ecc177524f8fc21f5c91ed23906420c8c4bf8087010a48c26d4d23d1006340c6d450aba1562ada05fc6f9017d) (ReplayFast.packedGroup 6 0x21746ce40358df200d44da925701ca02fc26484190bca4aa41e980912029106605f80e524ae26d401a84c91086146420c85e907a61cac408877b2029106642184191f1e493228cc0bf01ca495c4da80350992210c408868b202913264218dc9102e13245d1823f12fe260c1448845012225f2264cdc909923ed44bf898310a22602264c8430bbe0f843918b9b202900d637e8e4f017e03944da80351aa21bbc371925700221b2c26485189aa3353c2ef86f08a330f9c28c87cb0fa625c47da897f12ee010c020894112960dbc0f38bfb131525c63e985df1aa1146624689710a2610648b08e7112e2177c31183cf07ca0a24147872300de05cc348851920b5393e4da80e5017e372437e8e4e9b930c946e44e4f936a039405f8e4f0fa60f741ef828902824aba727c6e30dde00d44da925701ca004405f86cb091a393c738c3d10d21393e311848d1c9e177c1ef83270d21393e7da8e630e4e452c4bf897712fa1d9c9534dd182e6030a1e7c327063e0f3c4bf897d1ce24a7c3944ca99a0a01ba4b8c5e907a61cb2345d2570d16060c072877b0c7a0f44394828d0992021c6548d7310524622378c3251ba10f4631e832702923fd482d40358dfa00d400889b501ca495c11f82890bca051c2f184f70dc602fc24686cb07a20f74647924312e10f465d183d1057a1a443398dc31c9e005a348c97f12ee252c4b58941244a079c90440918ef640ba01ac6f101ca26d492b823f05121a2c394869112e226d407292570bc613dc2f28147047e0a2434587291f7a1a4400892a905322e8c37186cb07a24a8c4bf8983244a261c4c28c25180e25ac0438091006a00444bb897f0d161ca43b386770e021dec4be9251085e376c5e0881f031a143c3a08969111e366c01049b59f82210c4088fc1136a40527e0c6fd1f82039492b91bf1e1217a40a086e3136a1bbc00886cb1032188c24683e7081a01bc25291c923b22afc59e8aa7165e41bc59b51d9a44a261c4a791ad247e4a647df868503ce2a8c3b48aa49f831bf44da86ef0022039492b91bf1e1217a40a086e31f820c9405f86cb23b20f7414292af80de12945a751d9a35a4764311848d07ce4a647e38b3d25362d0a8dfc9b501ca3f041929257017e178c95784c907060a141ee840d057246fa7e3d225130e253c8d69299233238de92a8684936b1bf407292571f821b8c00880bf099238dc5bf89b502820c94909878905160f7420e82f905de1ef40e888290fad38de072832524ae02fc71b92af0f960a148668fc6a52f2cf45a1929b165d3f1e0729257064a1f5c7e392b10c7620a42649296a5630c942f192af1b020a1404791dea55f178c2f28513028201ba956c42d15a53f0692b80e524523c247da8fc0a557051c1f252a9a4ae039411f840d10314a9e1c68c08a54b2cf45968abd154a2b4c0f38bfa8d93151c2a586c8a5470a140eb52578df2495a837c1e7070a1da480e906ea4ab495455452a1885a2b428e5c9650e21374614883e48023039405f83192396004428f8591226640dc6e88362a3e32b3c21691f080231be4008529f8ece3022008c0e5239615bc05f90470b2e038c06d84a5063240dc03783dd050a004294ec5fd15f14a6e6b18b6319b14a365a18aa916721da49465299965e2a848e6928ca52f005c8ce8e4f05ba1ef294acb3d0fd62a92949cb0715362c248628ac8a5232bdc54c8af9218a2b1a947c42d15a946768ce8016a51b0e4c604528b8ef6465a712c08f1c4934be2b78d2ea513345c1ac47b38ade1ecc8c68d81250f02348ff528596562a8c4fd8abaa5073694940c8891865485e18b839d242e1f5c0e58a0081cb1be407251f9a3f22bda929d253161947e68fc8b38a4ff0e8c1b4527d86960d141d480e6a4f72a646d28ac6a18f431c6194ca5994a30ca93cc80307d62bb46ed8aae9b4b08546d2527790060fac5708da7155d49d61f583fb155d49ce3f48393153616c454c411586ce04541b75271949a429c1b2526f81720102796cf2d15d949b65758ae10bfa2b6a935c42715c9499e8d58b449e673ccc57f5189a3121ca2923cd6715d6491c570418389ee060a6f3c389158526d62f285e90c7636022dfc9b50b7e379a13dc3c507820b4413d526595ba494c43e4fc78c7a023405f89f70f9a3f1c2f285131b021dec2615263a07a01ba92ecbf71389496e88f8b64a4b32b74564842117bd039637780e4a4a72c0c2fe8aee906320c42f1524591e623ea91ed15303d548d62108ac6a4570c2c56a4d5594ca35545124bb197621fa2900c0b1008147e62fe8b20a3771c9c173872ca34b1e4c7355185959e2ae41bc8334a2f707bc0eb5175835e047281ec79305061ca27ebc7df230938de42083830bc5387e0fd83448c8f020455b43838a8a3602072c38301ca493c32387d10ade3a9420c8e1e8c8f0e0c072924f16fe3a9440c87a30c8e12947818f93237605cc20a88df1c42035c5184cdd885a2b12323d24f095a106403685e31cc648047eb40e5a4ae03921dad01500c90a36339828d0e5103961da8383091a1b2c072851f1962164489986fd09921b8c323808b19ba1d9c71b85dd0e3e1c8c81e922b06be1f3c04280c3140203fc07c83b286bf0c6c1af503da02a01945748ae3152e42dc5758ae515da39cc9048be686bf07d40eb834906be08e271bce03010a05142f58623033e))) (q (ReplayFast.packedGroup 6 0xb363f48987184a253c3b48afd149e358c681850b122907763778aa10ed21b2c1c991a7181106d637791ad0d9606d43fd82cd14ce28ac4f48b2d166a2af45528cf703ce0e3439887e91c6a261c62b84e315f2079c1c687e9130e253c342849119ee14344c6895d118e277c4c8887b130a301c62b83150ee60774218858883bb0e3444789690e8601548a1830903b91626831874312d225b4447888b03020fe4231431583ce0e343f48987129e1a14248898d12ba231c4ef838d0fd226344ae88d10d521aac4c28c07130e30244108533031a39347748f3b138d0b3637781b5235a1b2c1668aa315762cac67b81e7071a1cc439b87e91c6a261c62b84e315ee2aec551838d1656079c18a44e38c163f4c40c80c510c90c563f48985180e261c62b894f13ca289c53184e30ede0c5441184311d7e033c1fc833a862b1dbc3b885c30b1216c418a45898c5a2c82271d1b318110c565138a631c610b363b481b50dde1b2c91f8623059a15bc3058db90f560b5671a8592859b48944c6895d19ca26146038d1105aa1da491f8ceb0a6600ec463898712ca315c4a78e73235a170c1668c010b12290c5498ab11c9a35f4468842719a6233448f8f3b1222002e18a800b09c61c3c38a8737059d162616a818d0a6600ec3638589147e2a64447807d085a334c44188c1019e00b410d45898d8e0b54299829b084e33dc0f38588979f2464024491597ce2614603898d12ba30243548bcf1c9a11b448a804888e31ccc4a78c250d8e46646bb8d0319b2142c0b1832f08e2181a718c5bb0c7134860f38d76977f2a8468d8ace836b1bbc8d686cb0b8648249128987131a253c4b2895d036a29bc59c8b31167e4984554928d24222b046728ceb24aa0edc21786c719ee14cc2c4ce4d0d0a1cd4466891f08da0b3c2718bbe836b1b2c3779225130e315c612894f1ce646b40da856f0b122cb455e8aa5006a46641fd81e70bda1234439d099067516260da86cb0dde48944c38c25043a1da491f86230ade469c2bfc965184a340c9578bcc836b1b2c3779225130a301c4c38c57184a253c7398589043a1da46b386ef0d9648944c38c251ce6253c62b8589043a170c0da920910e630944a78301063e25e46d48e310afe2b6a439c6cb0dde39cc9128987129e309462b8589043a1da491f89652412107c8d691d7234e336439992a68b1346b45968abd154a2be401a919907f6079c2c4833a843b2aec59583fb19b506d69128985180e26344ae898712ca30944a79209235a47c410e8427255a4a8491391991a4235dc40e873319ca33ac6818cd908da142c15381b5179a1c44299887304f143fe06d8fd29bd743fc1008b8d1bd543fe15e874d0cca07e47c984f121fd26b64b389aca58717ac0b58750a58303ec02052bf969e28c45adc56f16b54ace0b585ea98cb15bc07192b291f723ec4d583bf104209bc63252bd87e20c141df528fa51e2d1295dd133197948163068b4e8e1b111c2218445002a1c3282dc14108392dde82d8ba28e1b107c22284470e1913ce27992048e1b405c5fa870d1eba0fb480d838106062dda5dac63b17692dde4298b7696b3110421f8016843b39cc5ac92ad04394ae619283e505de051c00b5051864e414295bd09f04022e3210ec21d15794ad64a98820a56744cc2cd5213863205249098ba2a56315d42f285e3028213b403752af8bda13642f152a982922e8c7c383df0bd644cc0bb85150c414a9e1f390d6a3d326ec8f48202a53f00543865031863e40c27e1c77f1f8537868fb8de0a53b13dc3be8726a53315bc2c952579f0e44ca928c2bd226513ce2798088a48713cc00c50af80da42ba90cc629130141167e79044a41339cc912898510ee301c90452138bd6145481b8d459a8a0f8c1728294a41320847df92091a22298c51389e502ba2ce2904ca67145627a40ae8b3e8d17375c345519b96722aa45a18ad723362b024c5c2bd083925ae4bb898b12d625fc4a0919b8702466a8f4c2bd07c1476633386690081452e59b8ceb16793f1e2ba8019028e17aa71bcff319fd38d637180118df200445a7469187f62afa345c68b04690f3e2138f2c81cb200c8f440bf9532085456340359682376c55e40118df2126c00880bf229627dc3f080350a3e164430680e5205a13340a39193035e473a008c49b006a182c2549015226615bc8a585ed017e123436580e500221bf41e791ad1c6a47640a48691064a0a141ee83e7252e3f1c91291a7130e253c8e88e36a3b317ac8a78f87064e48621e7c60b202a44cc14483cf0fa619cc7c381490d210f3e305901522661cb42ee914f1f0e0f8419383cf00422604314897ca2971be48a551bf964e431c570468b85c61a2a8c4cb631aed452e5a7849b006a02fc072851f22961bbc256514b8bb644cc8a78f87064e452a8a7c325050a0f928a5c08724263882522c7dd148941be18c87d6a05f2b342fe8ac69f834a745914f8f80ca2baa7c5d2411f162d1a01ac6f900693dae40f8769083138c68a78e3124c139c62108ae29ca31f8c7b54e4f909a2d144278b24909b213442b8b289aa32ac40f38a989737206424f8e5096b31fa44c28c071812208c3b492a08d170b7416140358d1600d24dacc3b159d205e11282ee8d17126c5a7451986fe2d62264c53d0a961ef220ccc3b15a5060e2ba8e63030646ec00c40918fb2) (q (ReplayFast.packedGroup 6 0x23a40ae46499c6a4afa30fc77309661aa2302c5bd01a2162a0f2cf1f0e7e07922d3c441087e4a7a273cb650132069c32744779a9e05244bf43138e7a07740f2cb6313f9078e2138a6b145e311c410877516ca18dc585418d9e3e2d8c4d3405595d20fac380865314d628bc4f686cb0b86200c652899d132e14dc3ba895103ba2c2c31b855b16ca225448f83130622139c4338f37092211da005c6ef0d96002c5a780551542063439887470e9637dc598849315720e343f48987184a2daa0c6c0550dde002c5a782cd031a182c4ef8b831c610636377805515422cac5118a5f169e15ec00587010d962cc458f818d15720e343f48987130a26446128c57180e21ec6f881e518123234411877508622d945b583fb1bb6227449485ff0e82078c17a8e830676273c30f42a1a2660a820f2c6ef0d960154550818d15720e343f4899110f626146038987184a21dc0058b4f00ca2b8c58f8b311446297c4f082cd11822dac6ed842f0c9217fc5fe8902831b01543778b4f1c6a2d6c709405580162d3c2b780550c161d1c16a405580162d3c16686cb031a0794398874b1bee124c02a8aa31672425c55d40558dde124c365865300aa48945d984968a672abc67b8a96892744cc2b783f781c6165a0f2c18d00162d3c2b786cb1c6a07945518b3907ee019455d8ae503ce0e343f48c09130e26143b38c2518ae301c411841f0a660fec43943f7964238d45ad85c1151107960058b4f1c6a063437782cd0d96015602a89c1140628fc5548a9f0b8229dc5ad92251ce648fc549898710ee1dcc3ba815d184a219421889a71be2221202ac6530af6079403292251ce648fc4c3898d130a263c4c887730eea253c463895d180e252443d8c010b4e1814411841f18ae253c3298701187610c45b2888f113a24a44918493164e2bac560925515ae33dc72e8cd3063e143418488d10e860f9c02a82f507ee273c069449398ae30944a788651e3e21a424983ff156e200c0f38161067507965ad87eb130a301c411841f08e623bc0f28ae08a6717b4899880305120f9c6474473863240dc468418d80162d3c166818d23650b363a484f10aae12943048524831b002c5a786230ade06343a5913325761b0c2cb418d859a38d4365818d135621dc3f4838d257e28b20c6c18d0fd507962e08a7c831b38d40058b4f0d9606340f2881d248d07961c98653131a25743028987129e30044c8887b10ee20840f28767122a11cc0328f8f02ba2aba239c62316b614cc2f68472922b025404b84668a6732f483390ff1fa6130c8f14473931a257410986530c0a261c4a78c01140a30944328c3312062b820c6c393132221ec4c688c700161bbc365818d012a025c2d38467206e0c6420f88d0831b0e4c365898d12ba084c3298605130e253c6008c2510ee26140058b4f0af6230420f881d031a1aa42998893123611cc44a830111a240dc8da8f1f10ca24544818e5d03ce2ada460c00b169e188c4108767118231e4833907d0542237c4bb815d130531e62f6913305121ca43e98c7907ce200c8da48c18c4640dc18c8c7920ce41f415088df2432230263cd133051231e43954b83a2c22e0a718c06515c5347600a8f5c99a7194c67b83930fd6261c4a78c5706663a0c72e83f90a1a3bda63cc5dd07c52f9e0328ae094d3155c29249df9f2620624e3c3f51d7923461ef83dd028223424d3c73f07fa20024b4ca4f0b76296a481c62b0c5a2d94434860107fe200a109c2130eea29a20f2c99110f6261c4a781e491ff143c34048d1851201ba460c28911be2df40104865984a253c39e8fd5226d181601e803b0d59169e521838d0535162627885248b0b0bd483541b588061812005c6ef235a06d40058b2d241a4a544c3894f092e2d6c54585c11645125e365848d1a3a0042249c869013218040d4864e862b0ac48504063a0f6018a0f2d063134d0776249873d0d01002e0da86ef0d96002c5518b2b23660c540f28b3903ba208c4d588770fd50c564c387ea83cb27945138a63129e30946bb8d631a0633640f2848d0a16058c18a89ab10ee1fa42c2839715ee2d6c54443159106207c41184311f75077620f92a124d60c5c2059041187a05240a08b71213e2e3430582b12089002e0da86ef0d96170c3b481dd0016270451f82cd103e30244d58d1310ee33ac2028aa9072a0c5453b4405903e26a44b28c251356254469e8d771ac633645e6850b054e058c2978c791f950c56939856f0c16411a166ca9b0c522a7a108c0590faa15fa005d1ad0726002a02cc94f184a240a005c7690656170c3f48c051812261c4c6898513220854463895d180e21ec67580590ff6002c028804f012a014c04b8a4704a211a418b8d6703b20f9c202834511fe0e6c52d85c12025002e688818d0a6625941088215042600ec3b48e4d1126233448d8d6708e6002c48840598fd226146038d11131a25746758987132221ec3b48c05042208541098c0906561624166856f0c46170c02c857f14dd01660c6853312ca309401d8e4d1126233448d847312220c54005c00b00b209e478944738a66169c23984968b1334440c68533129e3004108821504261da4669841f12ca00ec19585c30b122d9404a8097148e29bc23483171ace1ccc1f390d7149516264b28c2500763cec488800b062b0edc1dc8cd924c1002e48f88cd0015) (ReplayFast.packedGroup 6 0x2d3c41985951bee002c3d587470e620fdc365856f16de21cc31e86fd244a261c612853320da2dd480d89418fc240ea299cae315ca194c29948738ade179409d9214906716549028df69063005487e83ed14523d722cacb4f10e634044a0800b07ee2d3c439883312ee060c31e828d0c7638d437e91db051a081c0c1856f010e20c42ca90989063105c3bd88311fd220ea4bbc63d051a1dec30586fd1fa520ce0058873207a1dec5a7856f107220fc3e587cf0fc247dc4198729089a42cc27c907d098644cc46f808514ba33a2439c00b10b60fdc4bb8417169e38d43bd86fd10e618ec31e828d040e3f4c0c191db22870b342b78087228601bc2cac0d90b29450e14182a49fa718f431d91330bb221d48d2867123b521ce5a782cd12ee15bc71a800b0ef621cc83385e51277130c8ff8fd290e71b2c1fb86fd244a26145b98987184a39cc4bb800b10b617b449d89f70fc22dd492c85b510e524ee5a791330016216c1fb8977082e1bf43bd88df040e0a9414185ed0d9648944c28b73130e3094739841f1cbe24ec4df801508962dd44398bdf8b6a2f7a4dfc56f1c6a13dc2f580b30b3125de005885b12831bf45a7856f07ee002c36592251ce646ac4c39133047e315c1e881830c7a0a344bb894b1282260c1fd89bea07b01ac0369098830719c427c81829b071f440a48d8320a126fe4df89f290631dec46f806d0f961f343f08831253a1ca481e8b7509f241f48a191d4a357002c3bd88df05122df4394872b09ee45a420f84450886111c00a896aa2d31f2c4b889f687ef2d3c2b791691bee18341fb4c6580d23192249c49300dd45a65a78e3516b633a249dc93b1305452e3e78346a28f1f8441d8bb523c94266945909900dd450e31e883ea1f32d4459850e3961a494c86bcc3315b924ee619893aa0fb1f3441a87e120fa1792865c44722b60064850c015132542663e584f121f1424e6198ae0a0fb130c1ec844ca0d7037c7a3506382920222822c4f122c1404e21383e9060a23ea7eac9eb05413f2e88691329e272c842da8b069cf715d42bb8e7a9d070e2453c400b8dfa002c3778b451d062aac5998b3b0ca61b2c72783930fd2261c4a78497103a3c4a741c6fd0dde002c5558b4716662cec3298b45202a3a0c8fd8393133a261c4a78c57092e2ca48e3856f0b822a445ad8ac307f6079c19d80c5198217b42ca41e58e9207927c7c28503ea0a927a4c20d18093cee19292a29e27002c8e44ef7878a109409a4ebf836e432a75ecdf705193a0e80a86ef00162ccc5a288770dfa47ea73bc32507c535f637e8aa698171a146058a3c8017393c00545838606194c0f383751afa160c4ac4e6b85ca0f7a726c305112938c614083dc9b8723c41a84d018c1632ec752881116e2354c0b4918d1fa5334e3af881098f300647a44c099bee1dfc7354583929e315c2c1891097fb1034144922f0fa60f8a5c1cae1060a2ada5bdc32121252816072856f0c6a25fc3a58df709f244cc7c64a039c762aba4e3c3a515190fce1f989c680171bf400549fd8d8e2d8c20049c18bfe1cf43ff40558e96015223bc4770bd5263e20381fb06320d121f9c73f07e62002494c08909f9246e2008882851b19cc94e828d002d23be00f8671228d0a363bf828c918319c427c848b1a023922439cae110fa2ada432c1ef050e0b0a31bc67109f227aa202cc3315c907962788d4e83c705d40374181932617f44c040cf864e4aa4871801480c719c427c929d1f863f1a02ac40705fa0a240fd82c280171bbc0058b37165e2a9c03187310f5601543a3875f0eba2cf45c68769019e207c4d5895117a62afc7c98814819f002c933405580161bbc59786cb0b862d0c02a92670809015600580cf15d22d0c37780630e622cbc59b874b1bee43240a88ae9154e015424983b480ab2d0c57d8ae914d627b40c6906d00aa265c3018c0710d2078a067c00b16861bbc597863700162d0c0318731154e1bbc5978b370e9637dc067849303022afa067c6ef166e2cbc5538b4310ca0544398865314d628bc4f686cb15f62c944fe85fd062607944ce8997134221a46898c07129224941098c8d019d21960a081510e62194c5358a2f13da1b2c31192bb15f62c94315862d13fa0c4c0f2899d10d2344c1098b6480c738d40318b4f103b15bc30585928e870e442be44e7924a139a031c00b0dde2cbc5a180630c6f170c36591ab080b2cdc59e876914d627b4202881f1a2a452a0c0cbd316c62f02031c6ef001619245538b2f157e079c0319267168638d434883851cee1d0c574831f0302389431b86450342051c22c8f87226610740b98fd28c6f218427b877d0aaa132439582af2381060618f856f0302077431a877d0efe4a7c0a38f87257518d6072897f0ce245a20c0c441087e4a7c27b877d24921caa072c673064a370a067cb650132060432740638c921bbc0058b37019e1bbc0058aa7165e2afc0f38b43166e1b2c3488385031a2bec5a1865314d628bc4f68b0b0ab60394329863513563234031463591d240747a28897067612441848b7a83bb0c9c95440cf954e2cbc57d8abf1686194c5358a2f13da1b2c3488385161618d431b855b019e039630181dd16c60392067c18d03ce194c03188e91a26407444b833b0426124418480cf24b5018e4ce815d085e018a3a1ca6b145e27b456a928f147a)))) (q (q (ReplayFast.packedGroup 6 0x2672051c73315aa2cdc3298a6b13da1b2c2f680a308ee340c85c842b157e26742b28567175a47b44798d131431018e10e800b01060fdc5a18b2f083e1114223929f0f0e018c5da8fc916161f2c3e7825d15f60a9459e867f15aa2cdc32986cb1a0626744798d130dfa2a9c1bd82150d5a16941ab467f8bfa2c92152c4f711824acc5b7425d9616002c2228447253e2b545a18b2f02fe2cf41528303157e11dc5d18cbd0bc613cc0a083cd09d201bc0fa83451b6609749514477966e194c2f68d03133a254424b92be854b2cf40058445088e4a7c293841f16862cbc59b86cb01462e8c65e85e309e605041e683d909d201bc15281f523be4a8c12e8344854b2d0c5978b3d0e662afc34891ed252e3f6c2468e4482ff13dc7ea4063969e1eac71a800b10561ec410e8083088a111c94f83f715aa2d0c5978b370ade018c585817f06020c0c55f8c650fae0a9433a8477226601bc27485e288ef101c7c742a5891212148de417f888a111c94f87ab0ade018c59e87330a4e107c1fb86cb01462e8c65e85e309e605041e683d909d201bc1528f8f03de2afc3488aa723da266a051c73315aa194c5358a2f13da17b43048d03217226744d1856512a223a4479887b175e028c6bb837103b240e2051cad514d627b455f869123da35e48038463066a028c0bf8bac80c713dc03184768107020c005885b221916264fb87cd0ca620fc2c4877b0cfe2562471c30b07e23652460cdf7253919fe33f8b3c8107020c5a745959b4a2b522c4c6cb107e27dc3b387e10d562b5410a8d7c8107020c365821d16862cbc57483eb19b22674474929b091a1bf455389fb09274afc55f4083843a2d0c5748b3700162cf43bd84930b12020c41d87cb0fc22b54210830b0b2a04361f58c2511f241b41df87310219020e10e800b1b262cdc2248ad501061656478893a810708742b78b43166e2cbc329894f184a125c0418c328b131dec5748b4307d620fc41c8595083e1f2c3f08df70e521c9c8fb8ad5207a09bc27c907d06160efc2f688e31346200a249c00b043a2cf42b78b37165e194c36587ab1c6a28844ac85890c7a364c14686fd059a25fc63284931182469404385d921fd25fe3d5863d051a38d43bd8417040e3f4c0c191428b13002c10e8a2111e22ba459b858913ee1f8456a893b9b4a35f22c4c21d167a1eac0058a2111e238d43d8877b15d22cdc2c491331cbe237c4bf86fd154e26fc6d28ad50896112494f45898306162449d4a2195d22d0c6128c330bda1eac71a9298927724ec65e4a1d863e11c233fc57f0ece20fa324c38d1421087610e8b4e88e3110c3f08f252239087633f8471043914960798f3688e315bc67492bf208e038400885212266103615f836287ef110c7f4421d843a2d3a16ad157171a1d7c2068b84843b002c324863d0c761b2c37e9225130a2dcc4c6895d130e1494680857b0cfe0fdc2e1821d1662406c23887e11b39087636583f70dfa15ec91289871aa230942b785c305aa489410e89868c931b2c37e9225131a257400585251a0215bc33f83b707ee46b48cc87670f0e1c344fb87e123aa3afc5df8b2a85ab2ae46b88b6b0bda1cc416a45258cfe1924292868b169d0a9e6818d6319b21ccc6bb802b0a160f9c0b182a707ba220c137891d0e223f34389468b8632002c41787ab1c6a15bc2c985df8bb6495a292cb4f00161924414882f10b61eac71a87b10cfe0fdc8d686cb0b8615ec7ae8987131a26144a78c2512ba2dcc37e8e731aa2149450e84719aa239cc510821d984a253c8d6821d1aee3004516847103ce28fa292d1a9238a0c7c31e863b19b235dc68183e703b217b41ef8d370bbe0504292806f0d160a047664d51964616d458446498c921bf4005867f0f46251442d83f70d9647548cc8e2d21f2002c1fb867f10b61e8c37e86cb233225148ea9225130e30944a783b71d7e1f344fb841f23361ccc6bb8b6b1aa2442455b5199928a4754912898516e626344ae89871ce60edc8d6856f1d7e28765958aa1160a2ae4567830314393afe7169225130a2dcc4c6895d130e39cc51085ed0bc61364912898712ca30944a791ad2332087466c87331aee15fc8d5802b0a16058c38982a70eda290c75f4e2da44a26145b9898d12ba261c6128e731c5a30946818a2196722b045868ad715520c0c51051d5967e2af48e3c3fb254947067e08b3ea3570fec66c49458fc22512716cb311ae22ae233fce2d0cfe44366808b4ea1fb2edc3f0808d011e1e1c226883e99e347ac00c8cf08cff19fc5a75099889220ea33fc67f238940ee3c4844b203519fe1fb86cb0dfa19fc3f48f5d2076489233fc56f0af60fdc2e18987184a36a433f85ed208e33a281dcce906e2004429080e1221a1d927f4c7e113ed38b65a7800b10b61eac71a8f5d130e309471691c49ebb1b2c67486fd16b64892716c56f07ee1eac71a80831b5119fe8d686cb0dfa489473989872352315c4a791991c5a41b41f587330cfe335455e4e2d929e46640158aaf149611c45734a299b5249b45a88e2d1f8125de5508da5159d02c605881008c931eac3244873802e28e22cac60d10e50fde1fb8b4e8a673fd43e78d9c87ef16546fb85330282002c3bd874b0e8e1cc41fb86cb0ade18341508b6f0bd218f41e884f91066406c1f6801712961bf484b8f5c9067111407280868a67) (q (ReplayFast.packedGroup 6 0x36fc9228da491ef17f47c583eb1866265c47b85af1dbe36fc5644d919b221792748cf8b15b62bcc5778aff084e31ac4d588f3233e0ea43fb87cb0f9e1f7488c927a8cff19fc74a48899d222b8233fcbcd1f1606243b08065233e0eac0258dd50fee1f2c3e687dd111233ec3a2867f05aa1a5c25f81fd09aa1e9c3da87291a3e22f267dd0bf07d63e2c31c880124ee438c2fe902f1f82156c59484210cb6225c67d4639933a265c60386391e663c745a048899f162bcc5778fbf0bda222276acaf315de2bfc5588a7f084e228c76a8c6a9eff0ea46bf4f05a46a2b1c53f837d15e62bbc5638a7f1bd2262466f4ee58fba1fda10cc8f3061636fc44b83bf0152070410c90e09ceb1f741ce87f299bf0c2c1be8cde9b2317ac8578515221e43d4310418983122f363b08c1e8a6f2154514440595ea2f3457c408386e20e741d383a9010617f42028ad925062aaa202c5fd186626744d188f310f63aec53d8da514ed062620283710312364429b8b2713ba287c52d8b1f15e62b845948b030ca6109c2ad8e75156e2e0c751c89702b939d61ce83a9159a39d454245379f1614dc5758afd16622d1c58691b50ca6156c71d89ab1352225c751830b15820e7456b45379f163b9429b85fd1fa53b961d4919e93e327c40ae4405831210145708b29164e2c8458f865307d62bcc581855b1dca1d843fb4ee58f9a1f742f28acd024e0c2c8f08dbe9ceb0c2c48888f11c6536468fc8d9098cb156c71d8ea3135114de29b8adb15ea2bbc558830507d6109c3298c6b135626a444b88f90ab239d229bcaed15fe2ccc7998ac3060a17f46d386531f4d10167c5853716722cec8fc926b080a265c6038c6b160d30b615e806e8a6f3b940c487610a6e49b492987f70f9a1f74444c5e5024e098203dc07b05ed14de0c487610a6e1fda31ccf8b18c914de7c58fcd0f9a1f742f281270a6e3dfc57645379d223f241f58c33185a36fa130c5fd205e2bfc91a830b19fe0fac78240e78166059c07341899112210c2f687610b8640ec1308b27143e296c58f8af315c22ca48df90930ca60fac2138ca50a6e26744cb877511ee06245c1830b17122b320c4c3c1112e06242ad8638a07717b46c8502587561fda7f4c6cf1aed09868cf88890bda210c7e682611d213f563ee907884c32224421826107520eac03242619112210c85787610fee1f34851826100ca012c7cc84d30aaa1ed425f826d003e0822130c7cf0f9a1f2c857910f0ec2452c1a281750c42148c28a851b119217ac8ff808d0116063c64e81230e5a1e643dd826105fd3e3e5598f8f15813f4e7e68fd300ca3a427e6cfbf15b53e565a39261244135f693b899d112e156c7ca48898bda1d8444487f881072bf457f9235153229fc0418989048122267e68e951b223e2c7e98d7d164e2a7c5669093111236927e9c3ab233d35f67c58065075235f27e6cf8b073a0e840328e949eff3dfc5a34fc98b5e2b227dfcafd15fe2bbc7c7c629218d3a5e58f8b29153e2c8c8628acc9b233e2c5728b39167646cc8634d7d9f1635f474b8d911eff2ccc56c8f331866194c1858fa69b2316bc6c84d7d95fa2bfc54c8aef1afa29fa2c1cb1f15e62ca455b8a9f16462b3436785829ebb468458148ef803a15dc47785ea8a5b2b8c55c8b3315ea2c7c54384270a593c965718ab916662c7c790c84f02f93c6e57f884f15e53b3657c8b090b5e2c8a75fc85f17722e3462149b99372401a471cadb15622a644718ac69cbf079c1c280309c9b2bac57e8b47164e2a3c56092610a591fb657f87ed161d39160428089010e33c2716c04117d50ade15b82b906951d8637c87609b73211c0324d9598ea0cea6c8cb0315362b245408241131236926bec62923e535be68b83569ac71f746744d51838a010a5cacb95153533a61ce8643062e485c3eb89e30ce24802632d1130ed2491a108c7dd0ed20c5c108895913523394688820d083e3c82600c84921a92f0e2a088c8975f2c3c3b48b08975b3efc5614a21a39a2cca502caf90ed22bfa3b0c011108628145a7856f0c1636e2307c7610c1e204250ccb0d10a22c0a502d24d002123262f188c90bd526fe2fe90ba92ff0c2c1f5906d084245ca49dc76303ee1a6a47fcaa3154a196c54c8a9b1526156c72648ef8a8a13f241fc08d243520ae5668ac70f6316f453d47518a1623fa345cab90ca62aea05cc0b91ade17ac28a85e48cff419c85784f920ce4b0c47746358c1a44cc3a88f1b05621ca22cac4f713d516263f0903b1079106e5c382b3083514ce0c9819d0245004637780108927165459b447790b63402238cda119090fde223808503bb15dc0ee43d18eb632140a092ba85ab199494e421d8f1249c205fc18f02ca47aa051c5150bd5020e56d80bf1cda2b1a008c00b01060b540084063971a1d7c8124011843a002c04180631b260f442228b0b0c7a18ec1fb8319169e15bc3458471014600442908765206e38c21fbcb43165e2cf439986cb157e2dac4ce8f7f1af90f461e887ab1bee050429943d1851e1e242228fc322d21caa153cd930f12111450283d1054b0c9c2ef4063843a002c04183f716862cdc597806313ee1f346c881dd0b121eac3d18e350c6a2d3c051c21d15aa028c181849284bb253c6128965054d028e10e8b3d1686020c5978593166e194c36585ed0146340c259876b1786) (ReplayFast.packedGroup 6 0x38ec4d488f9184a26ac4e88af3149e170c4d3808310023efc1fa850f1116220c4698ca111520fac4798aff084e284c4e88af3158e0984185821901520efc67081bb21c1250e8028d6281d703ac5a7410f821e3ee210ec7f1048a1fe2075d143043a222474a89430ca60cac67d863910be46b479280130df603aa67dc32b1f160194632c941233d250e4a1885d0fb2194c61c8e86906f21743ec86510c7246b43bd8ea50e8e20dc41d49438c7a18ec329865123ba2bd4415844d8fb211344a1421d843a22225cacc790b5e4212415c015003220aa4b9c449128721743c4883a9283012c37f8e670c8a067c0ca8dc091ff0dcc471c38714f520ae00b89928b070dcc51e833503c23ada10ece95065608744218e591f16467c31c86f91d5e03ac2c1457da0fa2c3a226c74523ed08768a1844d043a188c1958e5900ca15f4415885f1ba920ae5868c65168d15f6182832b11c618e4032885f00260f3c37d80eb206a20ac40a8e2b07ce26ac4d8889710f6156c2be48e39f2a2c9a226c44d1cb23c6a226c21d15fa3964226919e8c73217c37690a2889b217c1958dd500c9087674a87fb0c460c1410e8f8b089a14dc2ad88971f4e26ac71d8b288a6f1fec92990c7161d11363fd8f8b060a188c2e18aff149e2bbc57989d1218e38ec86484270bda143c30089ab1352225c61288f90ab2159c6498dcd024e220c2f488a90a8604d40bd8644843b087419583050fb21dec31d863d10ba20ec20f844d0c7245242d985370df237543fc8371074630e42ad87c911ea22544728e0d06a216bc88b46398656113442e87d90ef620ec61c863911c6156c9328b05133a23a44fd8dd51729238e18288951f4e265c4728c79163e2dac4fd82df0e622a7c37d87b88c730c143fd832b0c72156c9298d7d160518e61f58305112a3e9c47288fe889b21743ec877b107618e4782844d05be30e457a86f90f721cc46ea88e28c731dec4a0914722da428210ec3050ff60cac10e86391f1628a403286ed233e0eac4a18cfb0fba383a4a1c7fb060a18e47c58a29065649dc8e085ed16d61cc4032862315fe281476289431c1e156409387cb0bd23c2434a421d8c7618f404f821c8a6f2154542421d90ba0c143fd821d11f645242ad8895132e23944b98537163e27ec6ea8a9ea2932154581497387d60c143fd899711ca14dc47fc973150923ee42a8af2843b217418287fb065628a44ce8997134623a4479889710f608742ad925316062c146be89fb1baa23fa10ec85d06560fac5798af513f623fc6ea885d0fb223ec53f83a11c16107c10e883aa28706245a7421988660862847c855211d44360259174829f006c0a74b9986062e625fec1a122191d563aa8bfc934f21244d347a58ce21e9267ac7e319e90fce42383f29207213c481508f870e423a067c149019d0d7e3e5835e821f00ec0874cbf90aa32fa89cc6d3212d26e61b989b88627211c1895125908e47ca0a7d151029d447633b91d0831b21240c64d4586323512652c8491949431e42490c6a21b022c8bb50c990924322881c06d2249437642490dc9f070c647c146358cca18d287ec85b21f9084e36782128f6716443d950ff8342480a3d2c7d10f4943e6192919ca1eb196c8c750ef803e440a875c6e3227141ae306906a981301a460448338f2620ca628c31b18a131a63ef8c68a1d315cc8a44cf58cde33d2030c66300c129762b98a5ca1c71f7c8754e4b8ce6392a1e7c3b7079d24ee334893a9fc30c6c7f050d58fba3202862c08f21dd400623d900080bb0b0402e4fa7860a17f47d3887ca177025404b84689e731d3479c4f5d885e1dd44124eff8c52372a768c2f708c90b563a282d49d77029413d4e939f4e49da4a1c4271ace3bfc90f457d96062b24540837d0af923ee5778a7f19be2b1a415cb0f15da2a447998ad90616335c66f460f8a8213520c4cebb03121d8442f8ebf1d26183c0758013128623ec874460f8cca183a075c74710be204c7528b8d05662df415c853f097e1ee43bf82bd249e03ac6ea82390fe21fe426987cb0f9a1f3c08c811b0e5a075c2ee80c3007d03ae42f8ea50e8e204c5c682b316fa493c75f90bf057214fc25f82bd07ce184407590e9079e1fc43e5872d0bba20ac47dcf5d00c920ae3e787cd0f962df43fc837109a6096c0eb803f01863d7407687ed11f623cc1a9882a9d27062442f87611da23a4a7aecf1b0fda213c7ae4e9383123afc42f8ebb0ec2467c3f887cb0c1e160e6ea85831d26375403287f10ff23f4c122884f0b07160c59050a39fba183a83ec84f160540d676a91ad0c222e345b882fd10261ee429f83e7057a1d9c3cc82eb04ca0dc481a903d95662adc81dc5b714f140d63f68821135623a444b83350ab603345404fd3956e213c5614ebb83121d843ec88590fe1183e307875717dd272e61989cb1d753f3656b8da515513f265668da5153d3f0628b869499c3159c6704cfd8cca33f278ec1f920691a9e3538358973303341bb8b989d231da44bc89a9104136fe57e85af164d36460ff83a7206a3266136826905f608ea5e6c75b0d2923de1b9837d14f106260c48e9a8f5f1ebc64c41898312222657b8b210b5e2c1a33fd1bb193a1cb20c4c1890ec22f3433f8e9111121d840c48bcd0cfe3a448cf83a90fee1f2c3e687cf0fba44646c8812711ee2ca45668a9f07d6))) (q (q (ReplayFast.packedGroup 6 0xe743ee82c713f21bb43a28f1d1f02481a2f0c6650e9a4adc0c0c69b1c6a1a5a055c083030202ac0c4c7d9012221745da882b210902ae0c08aef15662c0c58380ab1d0e2c3c7409253161a376c1fd899d11d216f45408189175e199437687450d2e07645248a3d1591062658692531bb6265c6038821085a1b5c564418183020fd405580830bc21d9c31c896103122ca43ec809110ba2f145da863d18f106263b386ed0ed23b3c591874505aa1a5c7e187270e5231e415881470312465c2bb8327043211640cf8dd09243293400c90a7202e40c44d245e1924226ac4ce81810156020c4b08ab70bc2210c74387d90122279a2f0c0830bc22ca43ec8b5693cf2ed47458c788bc3296c50f89dd0106279c40f88211b36188c20f842d085e2b345b287dd063e18e459381dd1bb62f0483d85ed0a1e1cc443482990e764ac459189811ae6353c2f086f09d473e1c14a4e8b8c7a111c74e4e878c723e2a740c639015539ee5248ad899d71f741d08e0e999f1f642d78b57812221745da882b18f124860c08ed91cb224824b0c5af0301027e376809e924302ac47981810ab6467c2d789dd143e296c5948639164e043c5248acc821f0c0c1b9810f16ad20ae31e8447107907ce1818896830302ac0418af715622bcc31c8afd11f603ac57f862903e626744d58ddb178233fc4ca85ed0e622b1c50281830fba19945ca82c7030107ce075863915fa0fec37688e903e61d9c50286650e8a0b547e186970e4e1ca441581d9031228f42bb8d87158d07ce57980eb15fe18e457e899503e62a647f98ac70daf29248cf41f38c722bf40758aff132a26a46128ddb0bfe17b46f88bc111d21bb452789d10cee1f9c11e892103e621a44b086d683e71cc41fd82a90e7628f457c8ac70cca060c3ee82c70d2e07cc4c949218c722bf40758aff132a26a46128ddb0bfe37c45e089651a2623a431483fb149e274433b83b70b862484154873b147a2be456386650742292473d8d869243222c02d88d312da24843a0865b19e633ac30f82cf0962333a075c7d9012221745da80eb105618f474e4e0d9a160b1a67ec44707ed1ebe3d7832702923fd21fbc1470de2022c31e883307ed328e37f9024906713e47e347af8f260a3c41986710b6713e439740eb888a432a055c0830156018e42f8063204102ae7458e9b1cb23e2c76f80eb13aa294c50b925301562bba075ce591dbe16cc075466189ee1df44fc8bd5011103ae72c8f8b1dbe03ac0418af715e62bd432987af19fa13dc3be87dd063e2f544fc80891f6a05242f68e091b4e0f7c4cb841f194503ae74580831cb2198471286450336067c0d0862301d63a6a6bec32708b23e1c84180c2906f1f7418f836920d20dba075cf8b1dbe03ac9298aef1606369c4cb8c070b7a30ec5408ac90fba0c7c93f40eb81d63a7c7c583f50ab6194c41b86f10b5e277450f8a5b16ae35f456640eb9f162bdc57a865301d61bc467e8d7d8fba0c7c1b4836f074208d267ec3fb15e6284c52789d11f162b1c086830319fe10b45ab810b0c0226ac2b28567111323a42c146619d163a6c72c8f8b1dbe222467e89d514a6285c92980ab960e2c0c5828da70ca626744cb88f3180e16f454080ab1e522b22055c303085a0dcc5ab843b06a6208462380ab0cc133f64448e591dbe16ce74f83f50ab6194c2d789dd143e296c5ab85b315992e56411881f083e1d9c07245b38fba16cc78a8a8496af0c0c21683731d45222672c8f8b1dbe020c5778af715e62bd432987af11121f7418f89f916ae26a46128b6b1b4e1cc42f68ba303020a34148844125552d5e6358995083e1d9c0ee80e5132527e6338907291132bbc57986291f162b1c086830319fe10b42f689ab11122e8c83388970e6206042ac828d064a0862444c9f916d503ae07587af106f0fec2d78b230d16372a3d7caf3140a2be41fd89950d1721e466c453795fe2ca47998b4715b238e42fe844d860642e2075d1a716a22cb40758dca84c32e5441542198116051c2f285eb0a2a3824857862107c605d4067818909fa007c14a418989f20a44042410d95de2bcc57e8ac715fe33fc075c8791bb5020e0418b4e81530c2c740409f8cca2d5a041c8891d2a02a407586530ca20624311809f1c4a36b40868ebf01060864376844d04c20e7418b8a451e3a446411a444d8a6e2c32130c65304321bb47c5865b0ca209847c085af16522b3454f87af1c7509863988745167e43245a0421996622ccc58f85fd218d043655882610c721a2a04fc65b031218ec31e8837089a086442e87d919f2027c3298b31163e215432987c50ca246b45988acf154239c43bd8da5021a23c2226c6510d162af422683ec815302a444443f58b5e2c82054ce9501d60fd40544cfb99fa358a501d0a915010fd60c486231cb20fd475f885f15862acc7e98a030ab601944d58013217e225a1fac26107ea25ce3ee8941873a327a1facf8b0c46467c4a083f5168e2b5c5548eb30f5f345c6d243f5879e3e2c1fa85370ab6225c4d588231dbd0fd61858ad9205e431a130cf8b15862adc56085fd1f1d08660dd90a7149a2faa0ddc7d912e502a60758ab11cb23afc041c18901062bd43768b890dda2bf457f86231e3638ec4d588f31c4a3c1456383a91b4a3c7454c823b03fe099470787af0ff1020e57e83eb15fe06243118aef1e36) (ReplayFast.packedGroup 6 0x21a643c327190d0f3681b83cd00ba145c2f34c47904621e44004a6d86de29b41f24b63885a396a54cc2ff055e0ae41ee4209857e0822502c3a70ff1270e15a80eb07c509161228ac2934b21246c24917979a1a5428b806e921b0c0c1b9808290671dcc0a381dd0de202123b9c08b011a20ca36bc20106951a8e5028af68d1b27a45158a67110918e64f08a2314be2212316c2fb044a09aa301cb470c0618ae68b8e2a8c0b3f2457046039f9a2baa2bec84f00c900d62fe80348ac319a4346455f9cd60f8a250cb3915822aa43518ad689232a647f98ab085c31f043db82e105fd11fe3998abc88e7200c40091c10e662d4221dc3251ee90d065b18686806b1ffc6ed80350e662ae2189cf6b2542208a174c3fb02150b5617182e907b909f656b82539b4e2ab211fc42d06a5085e37a8d90842317ac85e85e483c707441b741c386e60dec549418986e6334207bc611171a0d6c0fe869681d70b0420e40cf8082010c1b540ab9a322082041cecb1005015604180eb031203ac5818b0715de02ac2be8b0f00aa2c245d780cf161a03dc5829109132e301c410842d12e62b2207bc0eb15de033c5869253161e01545848b070cb615f45818a1714a6275404180ab06320cac4d28ac9085a34444d589a9125623cc6898c2513864414401907b0e721cec1f388871106227c07b8a9b042a083c627886b1dfa11b430240f783fe46e2067cebf015501560758b0f0afa2c0c5838aef142e294c4ea80ab01063afc9298b0d019e2c1432981e503c62b2402a8a9b0d9e0634405837b06261dcc3ba80f7135226bc612894920f6240c43484e681ef10b421d8c3b16ca240c43489a303520ffc4864055959210b45838b050ca62bbc3808b03142e294c4ea8319076e08f41d380550df6070c88290dd133a265c316862b12a223cc60388210eea224c45280f7112e0c3c186919f10d6012c2488c9903b21a1a07bc42d0f8e15848a283591f720df407b41c38ca61cf439f8211135626a44958c251386200c83d83e7110e220c4f78345119603140ec81c30b16225c2488f5e83872294479842d0f8e157c435821706b23ee40e1837d04fa01e407b4211885a2084623843b18761dd44818b6500fa268c43488e110f606a41ff8ed083c7020c0f283191ba21f441298d62819f03ac04180ab1d7e0c6433286390dda0b5404f874503ca3adc4f38697210a051c10880210aee078c7678341019d0846250847f08e503ae04180ab06321b5c11f8ebf0c06084457b8af315ea2be457e8a9901d623ec3678aff25223bfc1ce83f580b226a2108c083199e180c36b80ab1d7e08fc7c5821107ea245c5958b3b166a33a456849179f1616bc74b43f5968e4844782421181563afc11f86030dae020c18c83f51f160e7474f85af16522c8c5938a9f0d9e084402c86231352372a301c6d701563afc11f91ad01060c6461a8f8b0c062bdc4e88a4f15e62bd457f8a0515f22bf431489950e6634f44d589a90bfe18044a88c2512ca20044d3840507ce221c8dc891703b2360e6a18686986b1f6442e8cf88c0730d436b80ab1d7e08fc3018b2b16762cd45688b3919d347e48d98c658e664372301c0ab1d7e08fc7c58c350ab61b5c8d680830b5e277450f8a5b163e2ca45918acd164e10b43b4873310423a444d4830f061a30944b287ff100241ec4d3870f0bda180c1f3888709b23ed4628886b08d63a0261ac6fb01561f746064beb88862dea4a1c30f10d508fe04180ab03ca08fc3ec87af01d621746228bb50c7a16bc63c41e5863219cc1488eb721ce1df400b814707c6079481b423f8156020c18c8c650f963a1c11f8e25010602ac18c86d718ca1f2c3e8894319d23a1c5f5914d047e052422a801516ee3e1c1ef853d00ba0bfc37c87ba97d705243e883191db108fe0a487d11b0608fc2f54943815631943e58c188cc33e2c40f42538ce21f443e5808306321984129843f1285094e720914d074e19c418c801516ee13dc12991b923060174900872b079630d2129ce41002a05243e884f70bd614f48a686fb074e19c418c8e8b20a20d1c38d92010f76094c5f54e8b9c8200540a484f70bd614f45bb914d0df60c641a1805d0186462c3dd83cb04a62912720c44101fe30d2632c0ab01060c646e88c6506323adc7204c6598ca020c0558eb70632374475f8f8b0dae3a1c74087cd09f23a2c73190af040a3f3c8cb87671e2a2bdc57a8aff158e202c54c4f158b5e3b7c5908b1f159a202c54f4f0596722cc45a38aa910162b5a632c08301563adc18c8dd118ca39062bb81491c823b66767919e9c83052422a801516ee0f7c02e929c83c705242bb8319011a3b3c067834320a211640f140cf829215dc0618e41019d3b3e06a80f90185319604180ab1d6e0c646e88c651d013ade3bf828f21cd319627c80ab01063a2c0468c651f8d3a2e00c8455118201ac2394e81810e02247404e8793f2198633080871d03021413043f78f5e005c8ad83f69c5b0c5410282bd20a108fe278903683c705242bb8319047e07742f583cb09e2078c1a34dd18fba0b1c4fc80431c5937163ac8dc48daf1b5c8cf4b578632484c0a48e411a8a0cfc06149e780d208045eb46d7810602ac36b87590dda0ea46e287cb0fed26963768b888daf0ea436b49618dea0e9c88c46d7863240dc81c83470402037403746398cca)) (q (ReplayFast.packedGroup 6 0x17ac29c87bb055e0ae48284921869e1f8418f89451f0e1e243c3814712411ff662b8c25217e2dd461f8e990ffa3afa765c66903ee1a5a75fcb531c0e0cd423f4eb7864a005c145915b07b93a9e5988ac119ee2aa2751c145042135563ef808d1aa93a7e336866f01091a3e3478e34987f315c6128da9187e2cc274cd06d15c62a5c89c8aae9d17368c56646478c8e2b82740ce811a062af25b4c66d16d20062152c445054a021a6c2c663094615846c287d69d03340c8e344f38fbe13ca6c2c3271d0d13ce6c2866f09e5382659e8b2f0e662d0a703cb31188246126f4c3fb1761374656a8b43157e070c3488fda9b7f079c55f4d91919213f4108806b2159363e113861a9afb06a42314d5f86320d8c20382b107c535564208199042217ac2408e169a831f6442e8ea6990f1e045e24c65864a46c24ccc30307f626625dac98f209524a68589243178e24a25bbc31f0bbd2996224884094ab0e1453b49db8c7618f400c490d87f624324ebc3fb13ae0c0c1b98eca93333b2c4eb417f8ade18ec3c884f702fe17ac33890629327005400c803e931f06bc0b681710b2d25fe33290f29113035c2cc482b86e60fac0408fdb12fe26740aa88888f1f15bc82380e107523f2c1d48b5b1c6a1fda3c6cb03159a2b845428cdf07d62664478464b874e263a2f3cb9f131237a22ebd28515c9154618e8bd08a6f1e3c80c44e99b0a12046c8449180aa1f6c01a849110ba20aa248c03500aa1f6c370885d01222ed43c0913a80c70ea477a4043888a438a01ac055008600d4336866f0cd6018c0a381a104f9018e248806300aa1b8401a866b0cde19b43e980430c8a389471085470a7a152c0a48b770c360f34857822905fe175c02e87ba8923018c02a80350cd619bc3e980430c4612440a48e2508091246331866f0cda25ec8bf898112fa264c4a589830bfa3192239c8f30311101622a83cc84fb022c0428327079908666a0881e806b010c31180550fb61b8403184e9006a0c942a88017028e068422c83e50de237441f381c70ece3b7c7c586611352309474d847310021cc478c403580aa1f6c02186e109d2018c52a8e7f006a1de46c480e9232e050410c849109723a1a12ac42d15ad08664d68219227500d602a87db0dc2295473f80630086179c045814709223a1c01a84811cc642bc70482951f6d00d602a80430bce022c0a381a117fa018c3ed86e114aa39fc2488f8b09d2188c35f86c51d021d9c10682330bd2136478482550a6e19844d589a911e630944b2827d0c421014239803518822adc5e58b228c4301fc56045e78fb61b8432284e98a8e152c35f4491833e06846be43cd9d460f9210cc78f051e1cbc64384f9008904365828acf12ea2a1a081cb0f15862b644ba8a9081d30a243a5872880870154370806301d21f44337866b008605245d180a30bd642bc04784e91aa9028e0a480a3174503a602a86e10fb603a42a88103011a2992081c10d00aa1f6c37080e90aa2018c081841f135a051c10c864b1832179c3109037080e0f342ab82ff09221af43dd449187ce1f6c360876709211886192801b07c6071c93e806b1f9e363a2f3cdc50bce07e4310817506c5192e19286e10fb61afc3628767038a07341f183e708122f5c248cedf1f1620844d48c2508e63a6a10cc0e902062d64031832500aa1f6c37089ad1f16064c0ce8147021a107c32583e3038e073436087670f1a276c29b8219104226a4612827d1d3600d424849db8dc229643ce89da8f1b37048cf464b9c12363c25ec06b1c0d0436074832500c601543708103083e1f6c0f287790522392c3c686c10e5205045ac820d0e620f8c1f38edf1f16357c0868ef506e23a643ff8c47133a268c479887b0c9612f45664d5f9f16494c6df8801188e40bc4ce88f30c5212f68038ab684332b3454f8b27156e3fcc41040e980aa1b843ed8a5501d21e0c6c286bf0bd612f483140e980c6040c02a87db0dc226b40ce8441028e39fc10c85eb064e021424090ef01d2467a29bcac316822ccc32a853684ab1b843ed8cab0d2a09543ce87f29aab188414a817720a11e3627b878d17a92f1e2a2854119e929d614283e28147028c6af427d959a2b5c817827c8433015473f821894ab15d42bb8e86935b364452a8bc70d81077638789ad1041040e03181dd00aa1b843ed8043020602340478a658f0629d2021c66d0cde198c4bd897d1302264c0218021008a260c4a585fd0c52186c42387671a79040e03181dd00aa1b843ed8a65064a15446e880170ef2051c7c383df07ca0734081806b02ee363a081c41d148a327c1d481030362068a532c06303ba015437087db14ca3a1c2ba8d551d0212047e385eb0f0a0504360862105ba148c28d87ba9d0f010c02286c49aab178c2f281471b223056240804494cb07744198d550ef237dc5328a250282470c60a4e8180c642bc02a86e10fb61b1435f80430f0a3ef42ba8295028e39fc70483e096d312f45b44e7f86322f42735cab906062b3a6aac1dd10663ffc00c8017008a3552086c10d156135568b38d549c8312e48774dd18d8208b40e692ab227536463628fbd0d7d36162a285410d7d179e2f38d8f0a263f02471c8f711c5358e2a084ce81d3012c1d580e89a330c9495c83dd07ca0ae482d4ce981d60f72668c55f20a20c940434ccf860639fa64cc6670cd2) (ReplayFast.packedGroup 6 0x11dc0a587810f0e08aa0a5d2990c1218342f681f70172047c72c801108ee15bc0a5808d1aaa08ae10f8f0d009608aa116cfc70bd508ae94c91331cb211dc2f681f7043e0bf485f80b9002215bc25f801f0b3208ec062826b04ce08b41b881d9238a36a44ce88e9066e28b20a5c56f19e2052c44490b083ef047c1158e59002215bc1e892991d561a7463b91330c120ac40fe82bd03ee1f4c333892111de0f7420f896a8457396451880b9023e3964008856f045618242ed84d1028e111c14085eb205a20f47e387a7099d176e0518149029617aa268c11f1cb2004405c822b2266248430685ed08ee15bc152855509ae133c0838a2d2352012c25d825d23da031411691c5204e1fa46138e80854b006494f8fbf04210a060a38447205a2102115c56f0bc617945d181472486052c00b84fd008a264c2ab84d0829715546b140b99cb2047c2b7808f01161e2494c860d045629940a5801d017208448ff827f946209760d787fc829708ac94c86090c1a022c047811f1cb200442b790b109fa122448b8e5900221e2404792990c12022c08f856f045642c427e860d02963f1c12e85ed08ee087c7868a30843f3dac10f425d8fbe385a115d29922660be42f6811f0f12396400884770ade170c0218445128a0a0442082ef0f961f3c1068bcd1c620f9c5188599018a08b45a9825d009646a411584d2845b2afc5a18e0915aa47b44cc422b895e36aa10fce091a5d047e72c8a31043e047c06d831d1cb211dc13f84a90c7618f400a8789002215bc823898f0bda44cc2ed822d0456424417c9031018644ac3dd87b901da0dc426088291412342c5bb820d23520a9459e8ae916862b54681830b210d0a968e28da9133a21dc728411f9cb2047c518422ba2660be425487890fc2112470682310c360bbc26082b50f75047e115860d1f4211dc10f801b0c7618f400a801d054a44cc17c827f0b2217b4254848d0f123964008856f187e46b433a9019023e03b405d87d7105220d43df87b909961cc415a904b05de0dc41068e99157e2ba45a18ad5084235e274cd0bf2072397e8d48e198d9a3c4a61fce19187e2a9c55f8ae9165e397c5a14c3f9ce630fc8d44e1985f2089c70c861b057e13043dd4c3f987e261c728cf071f0247f270cc2271a33012c13340118dc6004208fc4a500de0be4254811d023e443426684c509960dc41d78e510f7646b43988d2f204e3a9c68c87e89a5f2afc5748b2f166e388c553422b8c7618f410f801504fe08ac6974d199d32261a13fc21f1cb215bc4448a308457007423b81491f6a0c9c22283df097a13f210fc63d0c76396491d8d19094a126c10f863d0c7639643c4808706363e9c3d98eb70c1a44cc17c827f206208ac71a87bb1f42386426591ce9d6f18ec31e84a50936021c7d38d2f9e1234ba68cc21f1933396495f4b778f021b8c30d482b990a35aa116c4451f29087e31e863b1cb248ec116849b1cb21e24043821f0c1a44cc2c882f904fe08ac7d0882b146108ae224822b05dd087e72c821f146121ce3f0844904560c841b7421f845a463424d80871e12087c697482b9c320ca608f811d00960eba10fc7890c7a18ec23b8e59088a3adc0a0828b01d610747d08d191c6a0be4115821f0f760ebc265904a845b18f431d8e59045a364c4ed8872845b15bc11686ef193243ca116c56f2532176411691ad1cb20044899860d0bda11dc31d857b1f422ddc19489ed145e2cf455f8ae9165e2d0c5858e09166e340c1828e930aca159c711899d154e23cc4158ad51c7a28c2415c30519be20aa194c22d05f217b43c48f6b06521f842248e3d044a205c70d804d04fe0ad47e58267010e1eec3e984c709150ca61948a309ed7409c9128c3f130d38f61cf804b0c590ca62f683288ffb44341d7811e86532d4c85f8599018a3dac3fe804b09a612bc71e90651b56007c106832904ce1f5c026883505dd3dae5988c411f7908b67b5822c96ef4a6489982f90bb2176c2f6878908ee39642b7844516ee0a042ef8f8f1c320f8417787d306023dd424583e700ba083400884af0f76131c89f8599024603141b88fbd1b562afc5a18e091fb53ef655c8083166136ae6d58f128ffb1ff48138987244909768139225131a231c4c38c57235a2d4c9528e070536097492a8fbc9c0f39ac703429b94860a6c51f422d9ce2356c1168086902f0bec40b497792ee2b8a82dc04b1f1140e63f48987130a253c5b9868106aa2b3a46acae111aa29f2086c10d157140d631e863b0ce6005c3c98874a063017489150198fc20b1a802c17f19fa00527fac3b104c93f4e25f84ce9f9b47b45a98abe9af71bdc6bd4fcb889245ba7e4c6dd0cc62f327e3c54109020842718c4451c613f0622381471f0d3efe2ee81471f8e21ca7decac117f62b5a5bbc44316ed3e9e81b8eb69f2b0c642ef4f8f8bb644cc8a782a49f0316d454f4f759ed639c259fcb3f0caa2cc2738c4b9091504365678e7102193a666128e989ed719b433780869e671bac1324f2593f62a9a78dc0e9054129963f08a649e2b419c2f185e509e204ec6fb84c29e0b19945e6417f8f2213dc5ea817e9dfb33844884ed98f8e0f02768c72b055e1eea767c39b06d1271e56a849319be271c55349218886248275fc609226618342f6856f1b52200c4f382010cd2199c1f38d311c8923be0a480a311de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x359c66e882091472ab453d88a31589266655b8acd085a06224c9c32514e922262b9888892fb0804037496b8b32135c3e885730f4e40447cb494d89522d542ce87d1018a1a640ec833a8fdb04243f6492992a244dc24685b50b1a164a490cc9b16362c9c2f78afc922f0fec4f848ef80ba362a363c19f0c8119163e987d50915190632080110c89002e008800a8c0f15742ad8b008807253c6bb81e10d8e309432a8d0319b21d4419784031222221c77c860691db198c6b048c981c612a43e18da103f215c42b9897c914f1bcc88a412581c60ea48978124906b0eac3f6483195b22bb45618a9107d210845cc87fd15fe210c6dd482999761e7440c47fd9586040c54888f31212382a3d7ce2b10f249e23cbc3fb085a376c0ae8ff113451e5642a83fb0656300c93c801115bd1e361c3842d1c661c36479815c8c7b09e4389463b8e9634ac3dc46358fbe32b2302c79314c9176e4bc8dc28a8307f45eb44f38e721cec44344d18fc2110c41e44c3922226dc1a844778fbe1e5c41c41e38f12078a1fbcfcf24f90f460a382108767198c7644383844631a21b0c60516410d7e0e6823286a70a243954329838a08ea17cc13507890b0e3378a00854f1ac41a884b11ebd0a5e18b8296854b08a48c0429781fa3b3a140cae708422b4a135c3eb198d08ae57084211599087e5eb81fd00dd081e01c88a6802300441038d9f00a9081e0088b4e83c71f8484c417f87d223b20a5c78d164d03e67458ae081731bac6c74011802211dc72c924c8023081c89980b90ef618346fb88df0c6e078c0a582cd08ee15bc07c801104d60214261831d01b6030c0ce88410f96106c3948c9d1a61004607c80b90ef639640088207226618346fb822b11be18dc0f1814b059a11dc67e9005043e264c022859109a503e6103913301721dec3068df711be18dc0f1814b1cb20044166817f04d6021426180f91082064c22590b31462035c19440f98f9e28c407c8a5c84d702e472c801103c6081c3bd91330c1a37dc0fb822b8aaa13dc768417fa2661dec3068df711be11dc72c817f1e3633f4144913b0f961f4c52689930e5621042ee870d07c60bf44c58266840f15bc05c8b6f1cb2078c0a5877b1e2a07de918929e83c7052c72c801101720b343bd84770ade022c3d78a6503c608ac2f6860d226637dc0d781f70c6e302414182f9051a1f2c3e986650bba021c420841f040e036c0618105212244ac5ba837104d62ba45859281138d09ae1408987130a30945b98bdf2125081e20b82c303b2081c51880d714ba3804076837104d60a0455f8ae900622d0a140ce5f0fd109ae85f8987130a30945b9835315ae2ab443e8ac4845715bc0a585e501721ebc045920a83c7022c04787df1fae19ac4d6414b8c7a18ec72c923b017208ac0a58e590ade497a0a5c0b90296078c115d1330bb230220a5c14b0936396431e863b245907de6fb926283c7052c24d863d0172396451890e920d63af4043414b8c7a18ec72c801101721dec23b814b2532183489990350c6a17646fb863718121cac6c98a4d2036264c64e82af04ce20c20a5c63b1cb202e423b82a70f5e0fdc80289db147102e623b8e59249a02e208fc87f17c6253205fc335152502e605c811f1cb200442b7814b0c1a44cc30481f70952126c2c8821f017e1f8418b916520620adc115878107061e1c33a88c923ca078a115c7e10ade299442087bb1e62155467840bf9cb228c408f80b902961834899860903ee126c2c8821f1cb211dc25480110ade08ac3c083830f121e1c2f588c9017e325c848837116ea3afc4ce88f310ee4964135827fa04e1fa2135c9c715d108ae08f80b902961834899860903ee126c2c8821f1cb200441158555107e21043e79031056e1eea115c11f0172052c30691330c1207dc24d8591043e3964008856f042208ac0458f311aaa05140c780851082424418d81f506be0a5c1a5422b8ade126c6c882110b221824899860d035e3424678811d20620be426587ba843f396418c903712420d8c6af8fc1068e07ec0fa8149035e0ecc01f8041023907de64c80b8829739642b7925f017302e4254811f08ee39642b781f70f6608ac3c083830f121e1c2f185eb119202fc2f6821f02960976025811c8457052c05c822b0c1a17b40fb87b3094a126c254811f1cb2004423b856f04d6210479881af04ba112490e8cf1098a132c02592390a9a087c2ee879512520d8452e425d8ade20fc6c8825c84d702e430685ed03ee1ecc24d84a9023e396400884770ade1f7c3f0821f009609ac046855504ba2f0c26a426b8ade08446c8825d031e0472115c0b903ee1ecc7a341f78172047c72c856f03ee0e0c3c487870bc617ac0518147054907de05c84a51cb2047c008894503ee18348998591050209fc4a284770ade464c0838327138623ba0fbc11f128a02e4254848d1cb211dc008856f0bc617945d18d810a8213cc0a381410aaa464c518825d09aa031402591b703ee2afc7048ad5060637420fbcb53204e1fa44c3894f18ae447470340b98172052e72c8a3081734a6430491330c1a07dc08f8e59002215bc05c8c851d962f3444486671c8902e694c86090c1a17b40fb80b9023e396400884770ade052c3f0822b19e2112c420883d0f021e9c82d821e8457155426b84cf009612ec10f414ba53217b40fb8e590022) (q (ReplayFast.packedGroup 6 0x204c40a852304c20c646d882b51b5e01bc1fb8175038e27ba042c089010e021400a42618632102c409881517e60d6c3b1816b1f9e07e46a2424b8da634820fbc7c5060e0c244358ee911261dd4355416d83c23be448840cf855e099a022c753103100fe1828ba880331be465187db0651005e181878c802b429c00c8017149a00540fb88ed201200fc3ee8eaf0746033c1b2885d063e114a01fc1f7007e39648af403f802a005c00c81f704c2421480b88ed2012011401f816d07520eac1f68d1d18f21be4269848d0952252c71b81f70032005c00a898304963e8c5fa416d91da402400c8017002a00fc8538123024205b40d748eda10a16dc63c4889885a0dcc18189168f6b229c6bf46218eae2dfa301c0690512441a0c8cb27069e0642261c3a71de912865478b268653012c1948ca283232a3c5868b470c52213c56b8e9b238a2d0c301819101be130c250804b19461bfc194cdd507561f345da808d01163e243da88bd065209b2250cad7168e3fac25044c3968e1b9c3ed84c30952321447644c389862b022cfcc0719fd064656b8b0d168e213c3148a8f1d3647145a18603158210b40c883ab0b3e16643e887cd0ade44f44d588f30c42128410686e718421b043ce8eab0985167e56b8b47109e18a43018ac1091a12a48db86e70fb6130e18183730c52213c2168cff08e626ac4d4859f11e6225c2618779167d064656b8ac1060610b45868ef51672222424684a91662194c8298b1b0ade46dc0258e01024206445da460381c20ea430188898b321f3464f46039112018c59c83a901c2126c252898306363e7c1a4903703e2180a444c3a901c20c7487488891f3e0d2428f81771859337e8858e6499bb00dc26b4cc797862b72656c58d0b2d326626f876b0e1d30a661487e8992f15c4251859b184f017434d4a5794ae00445394b9f8c52189456c801115952d5e03785150b2525ee28f861c82973df484a40218dc200840a58c1f1651179e56c8aed0616179a0a5c0210296367c587414b80423bd41d486e10b6e307c54840219dea0ea42a88243056e052c010897b173d008640d83a9074e0e741b88f790c4e18a45808a8113962b7418c8e7f236219ac3368021184e101c5ab497b82963bd41ce83a912f6302653d8a258b6e2b224bdc81b1dea0e740a587fb056e0ea41b885510dc21f6c86d88031a060f9c51289ab11e6322c33587790d8208344bd8a75130125ee6108ef520560ea41d382430dc21f6c4bd83190036036c2b98c270b32165c4f7851f173301a430e497b863225ec3608b99097235441a580e31812322a512c823103e38ac20c841f0ece0c6433580e51c3a28245124c8b961230fe2db8a8a984f38b46984c158c4e431a606cb470c4e2c6a604cd890ef2392c60a8e4897db2b345428cdf15c1179e53a8b2915b22d1c5878a9115da38542f345518dc21f6c645855097c7395c5a34bdf96062c342f98b008aa31b843ed8c0d0aa12f468178ad68aa31b8460f8fa31dea0ea40a58551151f2a3c2db8b0c8aa317b415b814b0be615425e1c5b714f92e7e54385b716092e6635f87a709a915460a58ef507521b843ed8b770ade165c2c98b9901b62d4c2a88e2124521eca5a9c66d16a52e662b7831b23612dde58085b71505052e370824302952dd62f98b1d05aa311a5b7cf8b159a2ca4593842d188d2d4e23c8fb28aa31b843ed8d890cd6190c2a8804495fb410c56b474387c60f740cc8ff68c0f1d0c3038aee94eb3cb41e78cdc94cb2b8c5768aeb15ce336452ec84915d528e672d8ad6930339b45f683568eb338e45a3440d96262c6c3998b1685ab10b456542439842090c0fc8f190eb21d5c39886e11e3a0ea41ce83710cc62f5c18d87db108621743ce8061041a3f3c3318961233e038c464859706960d8c7bc83e71c5626ac4d489b111e6309443d80f910020b52121c6e10fb6322c12187db0dc210323a1c6071b8d103624e84b91ad21032285cda100dd10363318fb107650b565478aa90e862baa15bc063233d090e37086630fb63a1c50481859efe467a0a5c1850fb6052c25c8e16830b1f6c3f88fa3164e322c56687f707522a1458180ef183e2ca42168c0d153e296c50f89dd06e2210c3b3879d0ef2208459189ab135226c44798c2510f6083c5cf8585061e0adc58f814b0486340c66c846b02c6061215bc6630d2a12a48cf414b8fb61fc47d18b2719162b343fb83a9150a2c0c0778c1f165210b46068a9f14b6287c4ee837110862c7c0a587670ef2090c4108b23135626a4399865511e6309495a81dd041e2e7c4d38cd902c6142c237830f16f1052e3ed87f11f461fdc6068c8b183e40ac1d483711086467c51c87d10cde260406d859905aa2b3454f8b27165210b45428b0301de2c7c24682430982129451c866b0cde0adc02287310eca036c206814a94732b345428b0301de2ca421687db0d8208341ab88f3135630ec7bc855117a20c6c4c042438ece1de44108b2313561ccc32a895111e638a4343824306ad0ade58f8b270fa619ac33786b5164601143dd873301b60adc0a5820506c50b5658f8b271086362480784d509a62c8c25287a70e661afc30d814b0fa619bc119903705a927c67c3908307bd276e7ec835e88e730ec21684731355271e56686271595270e5618ad921022d1a451c8a3159926de2af8454935b) (ReplayFast.packedGroup 6 0x46b41d6811d020e067481690bf14ea0b7444a89ab11ca209c76687690bad003e12f885f1022204c1f38177196e2fc43ec87db0fba02fc007851f00de458415982bd057242fc53a87c10f7214fc3b382e11a021644737900104761fe43968371048a132c3cc882704ce022c4d583ad035e23a4479811d130603b411f42e18a3e015430c40bf90be204440980bf00da184c28d88ed140a0b82476c85f02ee0b846e18414817f2fc442f8811102605dc1f3806f1f26458415c80be85bb42fc47488ed0bad08ee16e823b0f32007c6b640bf90be1ee43b387dd217e1f6453a87db0f9a097c4c086191cde1fe42cc8371048a031441389ab136223a4479887b017e0064451833514f238cc55940bfa17e175c4c18b9d017d260e5568acf13e62a524c0c7db10be340402a47f39302228a12fc85f0dda1d5c5f789830f961fcc408881302ee0ae4037851f0a36366412f82e093071d5c376885f130532de42f8fdc97df217c3768fdd0eae217c37687c1196e2fba16ec2eb05ba1ee26aac6ef1b892a965528733154133c6335904899a348bc3018545200109865598e790c52004456140dd81ba3caa07dc0fb23b209840424c9583421902624c2ff0f750c7618d831d010929662a5864092c31f2c3e78960916f0ea445b48318cca1d1452c41d399a2157c0e98327864e02121e7c563163a0edc1e784c315860fa44188c0d87563bd2418cb290ffa20c47c5420984521b9465a86a5033a3f148ac866f04521b9430d9141002a0bec3168f33098e08243dd4b6f8dca1f8c775499b873e45aa494c665087635cc771832709460212404cd851dc51e863be877f00291e6e64a87fe88fb023423e43b196662cec56c8aab06ea0ec2247c867091e21a238bc6fd18f109963a28df70e8e1cc420f87670efe1c643be87790f361e743d087170ef600540cc8809125209945988b3906da0f8c3e787f116dd0ec61818bd318922e721d7c31907c509963bd87790e8e37dc3a287170efe1df400a880912520ebc1b687470e8a1dfc38c87790f361e743d0877b0efa00540cc8df70e2e2024494826506e22cec59987311b160f8c11d83010632082456183fb13362aac10e8c7884cb2cec59986530e620db46c583e304761f3c18c87f304122b0c80a8b4504ca33dc55543af8ef61de43a38df70e8a1c5c3bf877d002a20244948193034206643d0879d0f361c643b38731083e30341b68d8b07c608ec3ea87cf063217ac10483af0fe6405441092b5135626a42f68877184a05e440089211cd2310406f86cd23dd0ebe3e787f1202a0ebc1d892b504ce17b408d817899af0c2c66b8e6c981b06643b38731083e0db41f18849063220847168aba9253107c39887670f361e743d08441181a33c46aa8b3b12522cca678c4410ece1cc420f8aed109233c44108aaf1c5b26a46128bc09253194c220841f0e621d9c3cd879d0f4230346aa8e2d1cea40545a2906d0d9a26744a88d1310ee2f7435587e923f6076410689289c5b2b0c7118aab002640545a2906d0d9a379c6ba4d558ece1cc420f8f8b21a62082678c19303321e743cd87670e62107c73a9015256a17b40bc91e701c6326a606cb3116722bac5b78e751582388c0098aa896df194c5a390151686208436689ab12a2344c43b8bdd0d561fac3f481d9041a2aa4494c37104c920263ce879b0ece1cc420f83e700ba479c40484411f16105c73a8b6f10022d1c5a18b2716622ce44108c0d135624a46784b6f932e301c4108ec290130f9c5b7880896eb26744cb88f3180e209c0814b6f88120db2404cf8b083e39bc5b7819116ea29444048d5516662b0c59d8ad9133a194c1818eda8323064456b4e298fa2388639485450e59385e394872f0a2e13ea667cccf1875367641c883b1b3a068400a4e0d8fa240dc19f85971c0f147c2cc4dd5887e3fe26e8c0df02ee165a2f7c5ef1639371e37f8dc71586217c10e4dc78dfe0e9c42f87f89b87124430b8dbb90be36aa6d8c3e307ba066422a4dab9baa467a6d4c447088a00526cbc8470c4e34fa6c9c60d00a9036606c80849747419c5d180849b23210c75a4d8f96762b645558da515d914863318cab0d2e14848194d8b852239da6bdc5730ae202143e884a91af5033e0f780cf22f535a625c849b099d16fe2df91790db2358c2df4d678d2e1a5410084ab00dd358e2b98571010a07e47914d61857e0812698c66b0a2e43c46984d5d8c4e2bca6aacb0f04322c326a8c7cf0689352e2bb8575010934c638b86be9a5f1de433587490f7634ae2888726827704ec2f4404d809a099a68ec7e304521b9467e4d0b8f0a1e0c00a4d0995c61fac54b4cfd8cd63a82678c92104323a1263ccd191fe930b64c28c07130e243c6ae4c238dde43ca5fac20d00c12fce899904682bf411c2cc851f02ee1872016c1e1001200b4199815f1d512ed647e8996975300e401d908914150b6640f82d9104529366cb89ad18460cca4c1c8110d2a147c5f74977968a2b543f0883a8897112c00a494b953a27ec58948ed91e6225c32989768f1b20fc41d854b10791d8e6d7858f1a95021e42f808688fb023c22a4453873a0d1a1fbc0e30ea50fb62c985970a421b0a130c47d0d29021e205881504c2021c008860b006909862058813102a148c130831900360224785806f1f0602cc881408980d205d44f740878816))) (q (ReplayFast.packedGroup 6 0x3cba190cb5d01b505362b8832281b70c840a6408581b6021209ec13d010904de09b80848287050c04240d781ae021206ac0d5010905260a480848183030404240bb81760212191c573010902ce0598084829b0c8c042401d803a053200dc01b0299040600d8100820f006c0834b5f9af62d52302c08f011619043024b1780962d7a55ec3271ae525fe6bd897e82cb05bc0b28d8a84ab09545a342ef85de2ab252ac1390de110862108cbe9413282470e8084945318bc2168ac8858f1f8c1638f77010904fe09f8084940b1cc427c871d064e0f941f1841f07ce311a36bc5910dae44ca193c325064d0dae3e587d306d607444f140fb81f6278a4f9c0e108ad270e2f98d96937f0c0c32983750d9e3bc22e2c21506ea1b3c2e248dd91ba330a3c2c37b0f0922c6329821506f6200c4ce89a312a2344c43d8f1f1a3631c423184610a6a06a4458470d8e1a401a292c653005e414c4d5830d061e23cc68983570a4a31c23f9c37b06061fca4c0cfa9067523de2e885cf02aa11bc5bc48b59352208a42fc8150c2a3c2a2d1c5a310451ff60168ce08fe7079c36247a98fb641da3c2c3fb060635223b5cc7d06651b160ae83fb1bfd1b0e2b791330b26165c8c684a50d851afe0708faa828b003c008869f1f1608f451085c3028a0dc41d583a7074212845d686bf14ae2d0451b875904b62a4456c876d0ed6268c0d5830307f621ec4718e0b08d207a42158fe48d7f1da4645414580221a7c02a86fb0fee2ebc0a284c50d7e1da461f46bf8d3e01542628011175e06462db8a90828b1a7c02a87dd003200445d78c3f0fba1a7c17d8011175a288400781911f1608f42e185770eda1dac3998a57146e051412d8a9115b210ac4d181ab06060fec03e887b11c6238423481e905ed191e590860f9d1a2ca22bbc04d0ed22c840268769160e01343b480350df64354194855b8b6e2a22262c3a70ade1e3c07090470f9e483c9288348879f360429c804b0c1d0db67ad868885f723dc53d838715590bbe2168ac2828b3e2c5618b4716520fec3fe40a3959a2e7c564404d806a01340a287850f06028a12dcac30eb22daa11fca911f0a2c3a0a2c04d0dd21f6c3f88fdf0f4e051412d86bd09a905163748035009a1f6c3f887a71ad21ea46858c0d09861b140a2856f0fae15dc042913f098a07220a2c6e9006a01343ed87f1001e00447ef87a71ad2342c1d08c0d09421d9c42184c30ade188c0d0819b028a17b411f8c6504f908fe53a8b7524f105162b780b5a31a164a026c0351fbe0e841b884c30dd21f6c606804d028a028c36086bf041a088c12b84b9010a00443f88843001e128405a84c10f761cc47cd80eb1be6414411f864720da331a11fca75133a268c479887b0fe6040a05ac0850ade166405a87d683470db40d141458976186c12d810d8aaa1352051c1450029013601a86e90fb61fc44218fdf07420dc42618c0d0ade003c008808f044e02e487687d310be128471282fb01460db408682ef098a0132086c5930b3217b40628f6913e249e485f899d132e268c47488f3180e21ec4e1810d222642ac399904c828b217c33787d30ca2003c00886e90fb61fc47ef83a1181a128442184c30ade05142bb8623034208fc1e690bf0f66164c2f687af1d262bb41e78b0e806b01546068055006a14b64218c20806b003c45a88ed002200d42968e4d145226744cb8c072226195439989810ab63b5456d455b8ab616f4581455b8ab6225c2de8b82930329fc53e8a8514f22a0418289be91db004476f45778aee00740468ea291c72dac1fd88e31a8d22d6261805490bf19b4337808488ef3a746308477088e0052413c3030f2f0e143cb47c18f82295453c47c1870e0e4454947938f221e4c00a479982720f922f7c5ef15fd18d626f8dde8c3319ac7fe878b0c6a0684320878d1c8e151c67a457d952e2aac2be8a9e8a7f0c1445a44ad86d20d9c70d801b04690ec62108cd685c33574578425f9626157457a400f8df2003a122cac90ac62b2a11dcb0f0ac62c72007c85f001e1fc2044c23b0caa2b9c7908b2280272a7c54d884f18d5003e009800f10be022440a8d53188640843a3825f0f9a165c3ee90bf0fb646b43ec8a7500aa181c44b87c9135623d41228d8e8027003c42f8089102a354c62190210e8e097c00990bf17e21f643ed8a75235a0b7402a8607112e26ac1228dc685bb1f342cb40c38186021211fcf6f1d3d08ee79f8ab88113217c04487f081ff20ec0d08838817f005432087891789010607f80408113003c5b881750ebe36bc12f805d0eba1f3c05f823f011222dc11d801f006e12b47cc423f801e1d7c6d78b8d04be1d1c5b8816b00ba1cc46dd823e817f003c3af8daf171a097c3a38b710eba217c05f800f0ebe36bc5c6825f0e8e1f6c3e78b7102d60174398885f0aaa36ac11f8089116e007c01b84bf09a508fe30387d91cde1f743ed87cf047e0f7c1f1841f04de0b741d88ac285bb1f6c8d687dd0fb209144d589a912a2225c4b28e6b05ba0b841818bd315290b8655e8bad0e210b763ed8abb06063b9a122c7d91cde1f743ed8827048a1da47738b211a9a2c52122cad31646353458b423fa35a42fc44b87c9135623d453a8d8f06c2213c411423b874e0d1a05fc6070fb239bc3ed87dd0f9e05d40b8816b00ba32c4265801d003e1fe404482451b56) (q (ReplayFast.packedGroup 6 0x210c02680210759176e0a480c28b531fec2798e0915be056c3ac828114721b843ed8c0d0fee2a941d4847f1fe633fc54b45658ff613cc6108e088843008423f415b8ff613cc70486e10fb61cc4008885d081a1edc56f84770112056c23f8d410b5210844e6447790ba1f6c23b853d1b3910861b887fb0502108451c44f395be16d454b44c78e7a1ce459642f38dca08a430d428185022a5c56d8adf0ff616d470442a7892215bc1084281939a097e54b85b715bd02e6114914106421b8c65a86a5033a005468582df0c5a02e426387ba82b71be460f815a841f2cac3998b3482b71fec107832b02b5083e3fd825f0eb2083c54b425f90aa217437d83f1060a0edc54b87fb00221034601899711fa26742f987310ac6189444b85cf0ca246b4383878118d21ee4744820d05e228e414089b8841f0fc418287fb108e2b8c86385f30bfa1804206804d235a435451c84330152389c2b38565135623a44798975141a1ccc51589e90b05056e56f8db90eb103ce3f38f2902b60eac56f80f314fa16bc54b415b954a1fec7048b2b1472056c10a83a908fe083c72c8758841f1fec51c8a5f13c2288c5b1870c82b71fec70480f300aa097c59591ad154a283c5968a39042a056c3ac885d0fb2239c3fc8e6b0d9625e42ed8959083e34cc5df415ba39a2cac55287fb1472085470480f314fa015420685f7235a283c52f89e114462cb45b188491a2229444d589a907fe23cc68984f3054e2a5a079cc9f152e3bd43ec8a210ff61d643ee8adf108e26544d589b111e6344c43d8019152e1fec51c8b2b14be27845118b2d141e2a9410a8c4f16c612cc2588fb9041e0d5c187886701e621ac5b284f305e6056a57ac065011128363fd80110eb2297c4f08a23139a1cc42f68b510ade164c2cb90471c6a031423f8889147228347724adf95be2c7a573c73b0e6618e2571c629234e2b7e3998b22952f2c243998b0494fb2be43998af4941f0dc453e8a0f155129f65528371141f0e4c1bd8e09194228e223fc47f157127365458733150d23de37185550f6d235646a819700352356937819700391e5654b8ae301122ba45758d092272261c5578c2501c21ffc40085ed07ce165c3ea814d03ea0d2a3adc75b1ad51b7e7e283668c671bac005452d8dbe002a256c6330862208a1a0c1d90ed5022674a83410a5a12b401b80890d0730842548eab0f5a3e621a0c00f095a022436d852d14fa23dc557834115d649d457086830f2a268c43d8e0b16de307c53a42f59af643ca044c8f7001e2bac93a8089155e14b453e834115c21a0c3ca89a310f6382c86a8e5914e9022629688f7095a02241d68ef481132f0c17a8adf0ade004447b90b70a5a00dc53e8aaf070e12b4609800f15d649d419d86e1018a30844b5848d09360224163c66b058d0bd647b90b70a5a2a5c5578a7d070e12b45e18c1310f6003c5758ae724ea032c4cb83330f8e308447e852d14fa23dc5578387068212b434f89cd1496283c421885d11aa2b8457682f305ea382c31384310b9e18d48614bc39346003c573c8f7155e0d042568aeb1bb6367c576452d895a14b456dc3a31de92996062876b0f8707643e1452d895a14b42568c0d152e23dc5578ac5068227345258a0f001e2bac3c2882715c62bb436d8c1e91ef12b45708683001e008457545518c8602121a0c341158a2b840078aeb0be62b7c0088aed11ee2b6c2b784ad0aa22abc2f689cd1496283c2cb80c511110d0625686e115ba2b843ed87f707462f0a044cae715d649d45768ae30112299485b8733068132de23d85928407071410148f78af6003c93644ad895a3a52477c6f318ed12b647b88ef095a2924572ca5d09521bcc01b84d709a614ec3d6906518ed23de25686ed183e23dc5578ae1095a1ed41d48cc691ef003c5758ae511de2a5c562821511ed29764538c3891ef2bb456289cd1496283c53a870c91df2b7447788f7074e2abc1d58ac514fa27345258a0f001e2bac00b8e5915d923de3da84ac91df33ac25648858cce02123b0c85f11de407a341c855196d12b672c8aed001e297457084ad158a2b745718ae515da3a543148683152e1b3c10a87611a2631c42d28cbe8ec32bb42568add0c5226ac71546838df22b741948bc2895b1f7467a8add15da2b945708629001e29743ee8aeb15c61b3c0c684ad15be250447b44ad847a2b9474a8aed15ba2b840078a5d0fba2bac2b786830f1e0e7418b8b890ec238946d684ac8d072b8c0c686cf047a27345258a0f155e42dc93a9097070a1cf434188e9203a34b419d46838c5226744d58df11b361a0c16c888499eb320454b48f7847a2bac57085f315c6292c5078aaf216e49d493b9097070a1dac4ce89970e7a1f1c184830711d2407447e88f7067532fe5728ac5042a2bb453a8e2b06f635ba65bc00f15d532c611487e306420dba64cc31d0695104e20981f90299322e06280c298fb17b42ce4683886236d2247ced30d061a040f0848e826f01bc76580d68083010409b80c298c305343eb48f7804e23da386c3730e19238e19588e28cc3206c330423781b608da4e5c84713952fce2bd919e96a7007c5a94bf190a637a25f7cd9120292ebe32d8c98973f213c730427d828609f25bccd4b24512da62b78bf28aeb15d45b44b75802246425aecd59064d1e2e18f8dd48ae71e2c68743238ae2) (ReplayFast.packedGroup 6 0x129e4c48da2893b2d44032425b8cca3ce43a6867f0d2a4004253849d011e32742a24047808e1bcc12d8ac31dbe12a43da88c92056321426b8d990aae25f212dc00f168e011c12d87ed152239ec1818a3884b7003c5a38b2910aa096c56c8303127d096e3da84a914ba1bcc77d868309a6135c2aa87ad20ca23ba023caab1666179c561825b16761b3c2f78b51001e1be45a380470fba41e401b875912d6417a3accb4716661d6484b496b8df21f7483c8ac3001e2d1c1fd821d070a2d4436781e70b8a123480e899d100617b44b88be28b8b0c7c4b584d71ed215544f8878b08820052023c3fb16662cec3298aab0d9e079c56c8a41181623ac24688c712ba011c2e245ef96a2096c5998aab0bce2b0c5068b2900aa17bc57f8b3b0d9e29cc4fa8a3703ce0e141fd8d71212e1dac4ce873f06120c1c47489812039096e76f85e71586003c5a383fb1f162aac1c286e71666079c77a8c2117862d043ac825b0caa26744a888e90d0e290419d848d15b2031477d896a9787003c7c58b470dce1f6c2f38ac316662aac67e8bc30ade05345f1822f0f0a2b625e1c6e70fb6362425c866b001e3e2c2f3905f177f0c9c3eb45e78bce018c11f4ba59f1600825b7c3171c820c722f3cb6f0f9e0c5c18c8b9b001e179a5cdc3a9193d2dbe555897315b22cec11f8b6904760ea41bd8b330ca6327c3e6828101123b7c0708f9d0b32129481b4b69875201545b480e119123e725b1c5710b2e164c06f875317352d460078f8a8a4b03842924ae3842a0dd40f389bf1e692b4606b859694cb1f746c3831f1c3a053414885451c522992552c2b30e552a5e0cc801a94fb0c643398e0d010a0d2a533c31914120a445c38d8a8a8b1ca4396854509f5299625e8a6387ba110421f801494731bcc60f800f1f162ca451c8ac31efe229c76e4a398de6307c0078edf127f28e42f6893f17c528e61fd837314ca2432510c3a71c1d1afe3ed86bf00c1283e25785ac8087023c0458641008528360078b468d7f45e4254814d038a32aa1bbcb03159a2c4455b8a850ac60ddc1819058824b0ea409286be92e31f7418f89f912e127f65138a6313ca2b4495087f292e315bc3ee8d871eee2e8c0a4878b0bd23e9400a90ff12e1273636d8ec093731de4394497591f2309442983eb186617241e248cb9196157c2f285e90a860052465c147174922c63ea8592910b3da44f845258a4a080461b8599068e128c18e4525869214941a647b781a6002475d47398f4e186a383c4910fb615bc3eb46a99fb243643dd463d9dc61a6434a81c50f3a3592229c31708a514963e98c970639123e6d78411091d131e3348884891f18546d7835b0402123c1a587d3063a128c34d448f9b5e080430a835b0b221a6c49d888488ff1d9c5fa43f58d9e08541098524875b072411180ce856b0ad41f042cb818233ba066ca83019a2bc2140c2150761097e3748c6e82b719ac18f8d871ffe05346a78291178e2d6400a9195126901665678ad30caa042c079815b00b2097c01b83ad159a21540108ad10df2396456c8281129e309434087ff091a17b47cb8592850326a4140425f80b20dc40ad810b14f6282c4e48a4715a62b3c079823d074e2ab456683fb0caa21540d589fd16d626744cf89a312a223a47be896710f61a0489381e11c16330c23488d911b60b2c4658863091e11bc666863c80b3056c5678ad301e60fd412f86fb1dea2b4456687f7183e1f3c56c8ac91dfe26a4612805916d62ab212fc25f15290fd642a8acc84bf2b4c3fd86f91cb23bd45f78ad90fee2b4484b87cf0ed22ab45648acd07ea26520adcacf02b6097c54a86cf1dea2b4212fc15b159e2b4c07987fb1cb23bd45f78ad915a22b243b48acd014630044ca8d3d011226a42f98c2515962dac361864b1559056e0858acf02b6396456c80f3074e2ab45e089a310f6265c603884907f629ec5698acd1c16097c140ceff1591097e2178431047a282c5238ad3159e1f9c56886d5009a257c5658fbb111e137c5e5415b8d960eb454a86cf1dce2b443f888430041042e2bd80f302123ca45678ad3148e282c32a8e5915b22124566810b02b60dc41d583a9152a28541fd8bc103ce26744cb895111d2301c34383330676159424687c7018a16642ce8ac9014615bc2f6899515961e6c7dd89131a85056e77a8ad100321b3c54a410b9cb22b644248acd0216327c3e7801915922a5484b8aad00b23b9c4d48efe821704241d583a9152a425c50a40f38ff613cc704825f139a03cc7948a3881e71fec2798e090d520a043ac810b04be2734079873314ce28ac60e834f085a056c23f87f300322a920adc7fb05021d64216834f09e63824354884902b6042c12f89cd01e61ccc5338a2b0df2307426380e107521fdc00c87cd22962a9482383e715be1b3c2f688b08d531fec2798e090216097c4e680f30e663b32140c7fb09e60a02316c46905e21ef22d4c3a50d7d15962188dec85af1ab416b86a888430e6c7ce440da0c2200a140ce591c11083e06b812082b7083c085c7fb02b61e043ac88490ff60a0451c815b0f021d643b384f31c1210b4410840d08fe0fec7f9810b154a30344e6440d8ff613cc0108e0882b71fec2798e09050228e40ad87590aca210c56f85a9081a17cc6a689a9184a369c21045a98ff613cc70486e10fb6159414085a90fee)))) (q (q (ReplayFast.packedGroup 6 0x200c05d8e69071200440b68c25162237c44ec83f110060204287839718ae2fa41548305066a03140ec87fb124238442f687311e3225bc58a897903ff15642cb416d802202ec1cb88f918ae30941f8830502da2c644ec8b110c9221446f880811006100466c850f0bfa21a4445888711b6234c44f838919920cd433e87b70fd2312c847416d81761fec926801101760e5c61283f10102200c2008c030a1e39a42fd8a1f13ba221c62b83f1060a0e24664900d02d902ee72c80ba817f02ec16988f9184a020439880bf01e505d6154915302e902fe3ec885d188a1dec41d841f03424af4137872b0a8602fa05dc0bb03fe30941f887fb0efe011c42186fb04390d3605d81ff184a0fc41a68047163a2bfc7f188430df620d43fc434d81760b4c47c8c2507e21fec3ec8921100e21f439880f3108631143bd883b083e068495e826f0e521cac3388543002a13ec28882ec817707fc47681ff0022011c1a686e90fb602ec62b83f1060a15bc2eb434d85a607fc0088b330176315c4a783f1060a2cec02a86530ade165c2c980c5092e0cd42eb87dd06990b4e37682d303fe33ac60f804685a707fc62b8c2507e21fec18282d30dda08743fb884306e202044018be9066a1cc42f681d9018a1a5c3e886630b2e15f602a892085a707fc62b8c250f961f640238ad90dea087442180810e621a5c0ec8a4084bf01e409a41ff91f2309418288491782109c6ed8731257a324c13781ff0cee03cc2dd854105a62bdc02a865304be2bc2169c1ff18ae27ec40d832b076e15f421388f9184a2f040ff867701e60b4c182856f1bb617b439892bd04de150462b83f10df617042ebc7f70b2e0dc46ee45c18df615bc1f883050fba165c06283290bad0b4e6128ddb17821cc447c8427257a09bc0ff867701e615042f68c9305a617043e587cd0e521cb43be90010b25175e47f833485a719dc62b830506560edc4a582d30bad170637d8c251bb6206c3fd8e6f17be32044248e3b135623cc0ff8c251bb623e42138c9302b22f0428792bd060a37341cb8c5707e21fdc1b88bf717d240345d48883036e3bf22ddcc2507e215ec7fd8fe3162201542a0c66b137107fe6128bc1060a23e421388491b9a376c28783971926056462b81ff17ee222c5f492bd117606dc0f68537847a21240be41ff86e20e140ff90b51eaa2a820ffcc251bb62f04398853706e60dc42f6830518ae0fc41db86fb1dca2b1c5678acd0fee373c3e681ff159514de1c38373184a1fec2bd8ffb150a2c7c5248bd0872f30941cb8a571b9e296a1cbc097012a0fc4424842708ca24146038a5318d6296a1a0cf5114b50b4e329825f8b9224420ffc597018a0ce40ec81810d3a19943d941b190a2300a0d1c85514b505d633d8d3881f731f466040f79aea1ffa05dc8ed0022011c37d80fb01ee15bc899860d02ea01343bc8c0d0fb61d2c46f866b13d6165443a8637036214dc3eb80e90bba005405d81a282eb03ec0ba4191893631742cc41758022011c59486fb161e0ca40c840fb8022435402340f78022097c07b8ceb008d03de07b8011168a05d4594839701f644cc0fe8f4e81f7004416940f78022472400880f7168e40542f680fb168a2aac59483970b76261c612880307ce05d412f91330a8207fc82f8317068107fe0ba83972266004407b8b4704be03ec2f6831f068207fc56145418da215022ddc7e90b761b4457f85419d562cea1cbc01116522d14642860d05a50cf61f58c2883ff2d148c388c881ef03dc0bac6d903fd03de4be8b8d127618441ad801102ea03dc10081fd05620af43e986671026210c82f814907c507fe008800b03fe011a12fc25f00220cf40238d9300aa321489981fd0952366219ec011067a19a433387d1168a2ca42dd85c115fe2a4425487588683080436b869c867b004412f833d15fe01541cb433d8eb644ca12fc01115b203ec2f6866304be2d14594884d0db203dc5a3833d158616ec18183fb15fe18341a08bd6872f2dd45a2425f8022011c33186f504be23b219ec011168a2ca433186d913ce44cc169425fa26618342a041ff8dea002a0bac97d06b61a7207dc01101f62b0c0ba8371067a07fc5a28c851b26198c3d4879d04be0d361b98ad8867b004407d8ac302ea0cf40c081fd226623b219ec01101f62b0c0ba83710f9607fc7078b4483ff004407d8de682eb011c555838d168903ee1b8801102ea3f841a6820103fe2e340238aab168a0e041cb893f1302262456c8a9100ba0cf428f86950f96198c07d434da3060d3402e818082eb00440ba8b45008e217e4b08a2082eb05d400887e7141a07e410081ff00de2aac291851f072e24fc548885f0d2928360ba8371141a0d143e98c8503012836008805d0302199c33480d5072a2a424c4c3710022260481b805d2222460c0c0498186e20d1c1a6831703fe2b641c08aaa92fb00443058b2915fe25f433180551dc125f634780f78022182c57f8b2901ee011c770496b9a962de478485e8927f1b6400548ef9cc619042f148c987f630a242fc66701a91fb632c831111291eb63d68f6310bd1eb64088b8b10291dfe5f18803168d04ee6a5817702e604ec27c80c28eb3035c2cc4683803e19cc2a2467f8c1620622f7cd4b029217a482288ca85071dfc3948283232d179e40f85e71041084e1098775085e415a2f3ca2905a9) (q (ReplayFast.packedGroup 6 0x25cc52341b5834601c4039805100ea013c02981611de608f4195838507f642ec48488c5036a18e4367829a836b0fec1c281a32176241c612890911d21fec0b08d710bda1bb44a6857c82c301d4039807100a6013c02881b50d1a058418081c105b6290c1a08a6b001e29bc10e83fb053a42ec11f890903b237fa16dc161047a09ee3718b6e838305840e08a6b06e23bd20e0c38d0702290c18b8a4682c30b6c1c78a6b02c2076413d805100a601c40398075009e18e4369839303810e3e0da805100a601c40398075009e0b6c346800f14de2b9c610800f14de210c010829d14850be62f98dda85b7294c1a08a6b14b6094414fc5af149d094636e8c210d7e1e74755416180a201d40298073009e01c40da868d02c2290c14f8a6b05b629bc12882f914bd09461c681e70da6092c631825085f30a7c53586d9195612a44b442db82c2290c14f8a6b071a014403a805300e6013c0388d0d0c72079c369827b03810a7e14f82a9801e29ba14fc161036a290c028807500a601cc02780710d1a08fc14e421d8dc2210c52d884704390a761fd83850346274c85d423f80ea01cc0388053009e1cc457386630db61a5a0b0c16114d6096c11f425f801e29aa12dc00f04b508fe0b08a6b001e097a0b0c23f06e205841a4423f82c208fc13dc85714b508fe3f38097047e1b2c3698a5f0cc616fc29086971aaa0e6c398875706c6291c5378cdf149508fe1a583e718aa42ea105c4a50b3906d6335820b14d606d452f87451ad625a20e0c23f0fd106d604b820b14d60e4c04986d30dc6070412d87eb131a231c127820d19fa06d43ef8a7284bf0084537420b838229bc105802104b7068c537420b8416096c78b8a5e84b7290c0e08a6f047a19dc12d87db0fbe29ac53986d3071a097c5ff829a84b71de40e08a6f0dc633f4106825b07f6231c4858097012a0e1485d845f1086212420f8dfd14e5097e1c688451e0d096e0f3809701260e14124420b8cd608f44dd825b04160afc4dc425b847a26ec3358745137108fe5ff82508383070452f86e30e9a003c535823f04b6427c247896884b73ce412d85e11bd508fe11e86e30382297c335874d1e7226ec4dc41ed8a2a1cb20e0c6e3047a003c53586d30362210c42d8a73036b0e4c3718097012602543f4898d1322231c43d824f08ce08342168cfd0fc6291a0d8c66b0ef21d1c0bac7290f7218ec16d82fe82db126c2cc416194a616e42d88a4f01c228ea0acc0850b2d04d60238ec2822304442fd85f91115044640187ff07fe1cf44454047808e3b7a063c3ab01c23e7482384c50b3237444bd4047847e011c37d8c0d075631fc3ee8328817313e419340af8fb6198c6c289cd0d321cc40ec88e2814f14e4800408181760cac3fd816d076a044411e816d017602e45a280a700520e5c47c8c2507e21fec1828b29202a06c404088030552143c4388175115e244406380af001206dc77b411182da02ec8c3816d017202ec5a28c57184a0fc419588031bce0fba063cc2507e2200c05388f9257a324c0db85c9015d02e661280bb02da461c04083f11006143c05382a900520e5c47c8305084e4af464981b702b2222c4b680b91222172429b80ae81730aa433d87090e8102be0538c2501020aa41f888030a1e0e5c014888b11a6221c45c8871115e23e418281ed19b209ec057813500f2061c14e40a782da02ec8c38c57060a0fc419c802719aa0e5c47c8c250102200c2878161018e19dc053811110e225bc45788a101720e3c4888709077e0f140c380a5036a04d205cc397184a0fc440180810a1e315c1828339004e031c33b8161022225bc053816d017623e45a280b915aa244421981c0817305b405d8b45072e30941f888030102143c62b83050672009c063867702c204444b780a70e6233541b88427070a3a4455380b9166d070638492bc8223315c18283f106723094401858718ae332405d8afb184a020439880c701761cec59e80c98cca35aa053cc57060a0fc419c8c25100605842f68081018a335405d839711f2160405380c9053e37341e281870b9204d4456889f01a60e3c7a58b188193029c2c0855902c217b428780c5004e21c445080d3071e165c57d40c798ae0c141f88339184a200c0b0802719aa031c2c080a70192044406940c9984a0fc440180810a1e05b41cb88f9060a226c45088a910e2100414f8dcd16660f1421b85c90269031e62b830507e20ce4612880302c20204287802719aa02ec1cb891101920e3c0638a2f165e3ebc48d40c9860a2444612808101e61c0462b83f10672200c0b0850f004e33540b680bb072e23e419580c9165e288c599896f24960a7c6e68e731a3a0f1459580a50cbe1974436886f115e228446981c1036b3f8c06940c9984a0fc440181610102143c013839711f20c142008f4110e2222c45788a111a61edc13d85f7184a06d41f88803010223e418285810192244409a818704bd070621a843703820be212fd2bd1926097c0e0429d853a4af22ebc14d0b25170658c85bb8ac62c2a24bc65316090b4e51789ed16cd05b605d87fb249a05b20ffc0c503fd05b600880bb184a0fc44018e6902da3844040850f0e620e5c62b830505a6300c2fd8a1f13ba125c5f481d90552221c4b78f19164225e44ba82771df1125e1f88c251006004405d83891cd10b4e0088c2507e2) (ReplayFast.packedGroup 6 0x8644d589a9112e30944878dd30ba21cfc056815722e10a4e3ee83c5086a016409f808904920a441448acd00ee2b2c2f987d9008e211c3e7829310060f9c1fd8aad01c627ba149c7dd159a01dc56585f3048a1f640238847078a1f3c3e68997180e23f47e881771a0909263e787cb0e5a1cbc6fb82650f321e8209fc7dd159a01dc56585f30fb2011c05190c680ef01c43ee8435078a01643ec8047159a211c3fd8ac90f9a1f2c1de80770ece26544d48c25027e23bc39685ed2266200c1448afc827f0f143ee843500ee01643d087cf0e4604fc8fa824925560222124c7dd00ee2b243b38acd0fb2011c4ca89a90fb61f3c0408aad16d216dc53d413f8fba0f1421a805900ee1c8c5648767159a1f6402389951352309442387fb0f9e17b42ee880307ce0f8c57e4077877a1f7421a83c500b21f640238acd108e028c3e787cb0e521c9c27884f900ee01bc46f82b105660a2409f82dd069617b43d7413f8112011c04280d7155a02ec48388a280ef013c00187dd078a10d402c87cb077a1c9c27c872900e23b9c56786530fb2011c5668847159227240a8860d0492022403b873d0e7e220c09f81b319c20b740718aad217e225c809413f8c1a01a4149813f1c4a32f2124c7cf0f963c6c14886c701b209221dec0710fba10d41e280590fb2011c566884701461f343988df70c1a23bc03b80890282281203bc7dd0fb2011c05190c880e31f741e2843500b21f343e5877d00e24a74460859509ee18341f685e880e3013c00187dd078a10d402c877d0a4e3b9c56786530fb2011c566884701462b243e58acb048a17cc0388e490e4e054439880b72172265c60388fd18d60b642e883bd015a061c74740718006013c3ee8acd159617cc12283c5086a01643be8527159e1f64023884701462b244e487cf0f96136427a84eb0b9e1e6c48788d70e7a26a44d08c6b1006107c1f983e7011203a403b8070886b229c1e244338dda32146b343ef8fb21f743e787cb1b62474c81f43c58fba0e5e5648ac70b5e2b321c9c04f000627545598a9b161a209c564438f809e000c55c8acf1cd62784550879716610e0655d8aa313fa2ce20f8c5ed03e2146415481f9039607140e3838101ee1cc41c74381803e409c6ad83811caa13cc3ff899d132e21dc60385191cde05b4411842d15290e3e07981ed8396071c0f68682870345043bc8e1686cf2a9c5978b371fd22cf21a0cd4f0a2a1a0a176c7bd05da0bfa154c2a905bf39645a842db801e2b5a154c843249a30c45a7429fa4562ba214ed1e506cd0a6e39785431c2d05b63f38f07235100f618e87d501c205b201dc4f31ba5000e50f8a1700063d0a01ccd0b1fd9000e14d892d142e00e401e8003146e004450d856305be16b2001c003144e3bd41b88a1f053624b45b986e7142e00ec01c803d0c5216b42db87c713fe0d547ea8a0a8537265c50b8003144e00ec01c829b1416287c2db89ff00c6281c181837306aa23cc4d58c21053a33fc51b429d8022216450d8a330be6369a14dc003144e1b9c50b87db20f227fc2db8a1e80ef1df40724007970e0a4420d4003942e000c51b82db10ba0b6c0018a370fb20a743f840059e9e07f46d7400385360a7c50d8563007600e401e862f0b5a24cc4ae8c4f1456000c51786cd144619943a28d6b0551000e01e803b053e286c2b180390c5e16b4499895d189e24bc4878c2500ee001c00280031366287c0078a33108e17cc2e785d10682374c401873f0e7a055c2b64341853e286c2b18039007a18bc2d6893312ba287c0078a330076313c497890f184a26cc1c0429b853e286c2b1803b007200f414d8a3305be16b44978933121e257463886ad0d5e288c328865b0ece28ac3a283408703013c42385f31ba6200c2e785d1055614240ab896e8683287c39385f322c50b7e3128a1e85370a6c0078a2e853f0a7c16dc29b145d0aa62d88a12853f004451b829d143e0a7c49889ab055216dc4ff42a99faa33fc505429f802228dc50f8629053a00e401e85ad0f8e16dc4ff8fd5141628dc01d803916a230ec2169288853b0a6c37c8a2e853716d450f425f8cd2199c3ac425b861a250a127c6e3195e0b7c61542499a9604fc061423f84c22ada10ec2910512050c09c84ef00dd0706045808d14c636c20d1c89518f505860078b18818f2db4051881e812f2c442db8b00812b2894566404f809e294c2db8a5a809f296c5298a3b053e0d04535804f147e025453987d9194502561a08a6b009e28fc1d580970df61fdc3e687cf0fba031c5238a43012e29bc1fd8161012a0dcc21681a3036b2fe420641a3812e29bc1fd816106e642ec62d908082c30d0412d8a6a812f0d0412f4093895235ec6d040758cde1d62039c48f0b3612ac2518f93193101c61ef8053827a01ba028c0db093622c2027c04f068229aa027c2a9009e0dc41bd8ca1148d013e0da8a430346058411e804f217624541f383eb083e292c18c8051148e10b453987d910ba20f441d845914b1014618c8ce7148a071411a808f05c6298a027c1b51486068c038807300a201d4027805302c23bcc04b8093121224144628c0703821b2c3678a5f183e29cc10e8b8903b2291c10a8248843b01c4039805100ea013c02981611de620c43468b8917c2291a0e0c8c5148601c4039805100ea013c02981611de6025c049824f042a))) (q (ReplayFast.packedGroup 6 0x27e07785630b6e27745908b1f085a30ec86e86530e661cf439f89ab1352414c4988c25121e0c3418785ad1006173c25984b107fe15b203dc7d9001e3e2c0388e6f00b2011c3ed89d516062c045838bdf161a10b461d89a9135e26c4612894910f6027c540837d035638fc8cf846708c6153c17882a307fe229c37c8b05016e013c39e873111c2031c3dd89250ece0264405807a813f003c58687d900e22f7c5818e6f1f16011c02c8c3b135230946d38ab30f9e1f3404f815f9f3e03840af409f801e2c343ec807117be2c0c7378f8b008e016461d89a9184a369c55983a9121e26ac4958b010fba1f3c3038aef1866200c2e8808907ce049c1ef855f07c6452c1a28455018a0ac40e3819d0326162c6a28dc1091a027c18a40a18ac61f640388e6f008e11d449789a9014216b223ac5630fb201c47378059008e1f3c612890f100617441f381271fa20f7c4d5841f11e624c423a4539937e23c229bc5af15e111d635385ac85bb11d416e88ae8a430fe46be4497892e2c1a0aec37302ba23cc087450f84e202aa1c0c2390155096e1c08b2a83e7275458684591565044659c8b3116362b04329856303e5000e001825a809f013c08842d3809e0b4a1fac04f07e9139e02780030c69133e02780030fe51316001804f0e1912de02780030d89117e001804f104d00b6027802c83ef013c00181f688b3000c0278888886f000c02789168807013c0018402802f013c0018016886b013c91e4207809e081a20dc00319c10fde0018582821f000c027810e87e7000c02784e687df013c001890287db013c0018776878b000c0278eac82bb013c001815c8783000c0278fba877b000c02790c28773013c001911e86b3000c027902286af000c02789628693000c77c4329809e3cda006c00300190b76001886c85b7000c4334293809e000c6714283800621aa138c00310c50926001804f16c90916001804f112508e60278003111d07ee001804f113101f6001804f00f906d60278870828b013c445405b809e016a09fc04f110d031e02788688157013c44140778006013c138407180e21f645a840718fb601543ee87cf0f9a1f2c038813f028a02ac03b85ed0b26165c24d80e3010a01bc6fb828703ea0a0c8d740778fb605143ec804700b2015445387cf16d201c409f81b50fba02ac70a84a1018e2c0c5838b0515022a6c4e580771015031e3ed81450fb2011c02c8055114e1f3c5b48071027e06d405584a1018e2a145438a8914ee18a440590c700ef1d9c03b8088818f016407787db0fb2011c02a88a70f9e05145b48071027e06d43ee80ab1c2a128421685b716422c7c54f911710160d5c3b388f100ee309484940ab8fb60154038813f028a06d43e787cb0dfe0e9c3fc80ab1b2644cc4608df70c96387c0fd841b05660d243d38b7d0b223f4a055c7db00aa05143ec8071027e011c3ee87cf16d2229c02c87cd0f96164c2cb849b01c602140378df7050e079462888df22f6022453a83e70ece083418580c7015626ac4d488f31a2623e41ac83c1024e32f4311837d15022a1c54486530d6216ac05441b58c16277c1fb8f02828b003c3ed87dd00aa051411c86ff0652128417d8003009e01643ec8047036a27745818017150906d6027800307f601643ec8047085a229c2bd87db0f9a09144ea8a81111206ac0da4245809e000c1fd842d060633fc31485b7135626a462389bd150e2a2447488f3184a1cf439f810f1be21ff444142398dfe2acc55b8329207505163ed8055028a44cc03887d90c16019404482891b2617b402387dd0f9e1f343e58df701d209247e18b7d0ece1e843a185d90bba08e48ca83e7131620cc79d841f0186035c52884a0828b1f343ed80550b2e01c43ec87cf001e019404480770f42051c8fa89f0827f1f343048c4c80e31f3c3ed807100aa229c12280f30d8601643ec80470fba04fc2f68293074e192c70f83e7100a265c6038313135a05148d9429381e6254c18991b3234e3a5c67f9292827f1f6c02a86c300da1f342c98597231a126c3d980b3206e0a140fa83ee80e31f6c02a88a7048a03cc37c86c3001e1f6402387dd0f9a01c4194849d0f2a0a4c16d85ed027e164a16dc0f30ffe0e4c4cb8c07062646cc3148e9685271be43ed80550fb21f743e787cb011e155423e823915323e1c14984cf0936052414290cd1e750a4e2aa84b70a9205243dd82bf1e7501c63ed8055114e091407986f9235a01643ec80470fba1f34038899d132e254460383130c4646cc8d382930b32123434086cf085a20840098145828a183a149c6c300d21f340c88f69197a17ac108822d0b2214e426740718f9e1f343ff88010bda0f9c93a80710b2d091637c800f0fb6015445380590fb2011c3ee87cf0f9a2ce48da8b312422207c4d48245158226fc5548329094109165b484a0827f360447740778fb601543e787cd0f963c6c0748875232e0504465817305b901c67b488ca80b31f7416d87dd15923b9c3ec80470f9a1f2c1e28acd0146211c21a8acf00b2194c0388077159609142f9813f09b240042e78939121e235c44b89a9134231ac4ca880307721d9c04480e91b422d5a09fc04f0fba2b3403b8acb0be609140388ee7086a2b3c32983c500b21f64023884701462b244e487cb027e02241248289051e00540bd82931c9201bc3b38503132a) (q (ReplayFast.packedGroup 6 0x794416882f0a99108e1d4844886b72a9487b42b589521ed45aa86f31f2e16746bd82b48127108c27340058dee024c1ad800489672dc440c444b81c236bc407844a89471d8c0a64499842a0a92245c08f0f0e312223ac2391e01119e0368b98889f0c5c210444b874a2402224c0e10a4a3f840a6405f811e1f5c02f844e886f40ec55940ef950a2c0c56680ef1331106607083a50096411c8988120880f19b473843d18c261d742528a6882231d9c088437d9c7e141429480c707e50ad608d8036854b353468b8fb8845b198c00b863c83cb112422541c38dde1a620c0c7d10c6205320afc6ef1e9d04ee0a4896a82231f8c15240b7863e04ec00a409f93ea27943b489e880e314f43dd40138ade00440458147013e002c00f815f00e20c641e6841f034211047988cbd257617ac11685ed0c16182420384891f16357c1d787d701c20ac400b8d5106e212840798013168a2b5402c90dc80e3057c005801f028e15bc038860b1cc632f44b584ed016e02d68b08f6080e3057c005801f013e051c045856f0022044403881810c4606845fe83cd0fa60c040e189a9184a02d47c585ed0152126c0b941c38022011c0388f8b08320c4c330857704661b8460b4181828e057c088801100e2027c005801f011a15bc65e85eb045a17b46c084891b0e3184180817300223e2c0548997180e03cc023856f0b3203140c080a303e633fc4eb8ab6830300440238071062601343708fb282e7011c7c591b51582128412a8ad71662208c1b989ab0b3223a4062833719464952088c11102bf002c2b7877309f219c47319133051248bc1608fb68223002c00f81470116044418f813b88820f32088c0111f16027c005801f028e022c2b78fcd0222057c1e6841f03423cc465e822d0bda4714009c0f3027602a407b899d0d9621dc0b68ec314623c34009415f8022027c7e68f8b0016051c046856f0602057c31191b5014632f42f585ed1b0202a44ce88e924ba3b0c5168599085a031421b415f822247147c5813b1d863e2c33083130ece1f3c3e984b91c8504ee4d48c25015217b484641119f162d1402c8b431c124a3c3488c46816b25ac2c940a981e61ffa005c0a9028e02d495d8289197a00441938f87038201740058441022200442a087e48017051c05a8cbd0c160c9c95d801102222184054828903820ae402e856f0bd61f5c335871f00161ee2088c147016a32f430592bb00220c9c7c380a90512070420383e71f1611040ce841f0bda15bc03880470876030c06280d70942200c4cb8c071046028c0f9890d19fe2ada05ac0a9064e15bc0d0819f0bbe044473140a98ade0c9c04683d10342177c0a380b481432d0c66c8b2e813f051c046856f013e0284054832701a23e1c1f287cb22664aec731819f022213f413e8517038e0602088c14707be3e1c27886f1027601ba054c0a90e8a2df40c18289226502a62518667003e027c050814701160f3418c80a9016e4aea054cbcd0a5a02a205bc01f011615bc89982951cc6166c7db84ed22c2420a04fc147011615bc0388561013e44cc95d8e63034202dc2cd80d109da13e4037829502e63eda068c561157a09f205bc56f09462af48c6409f80e2051c2b7809f09460c9c55e8f311f0d027e2b780710ac2051c04f8f870fa60c645e686f5015347a434d82c10569027e2b781a10dda027a050c56f014216640a381a1257606742b7868f1e62128c3a283271d96030a050c147034232f495d856f0b2224fc04fc08d179a3c1433383d0810b352c0a485e880f7079481b828902920eba02ccb251616499c3128011163100ce2ea85d3069217d409f402b968639a40418abe803315bc4654017801e005c74d800f002e1f6c593807b00e21f64023805919fe26ac01988a70221005e03d807100b21f6402387db003227745888b210ac610b400b803302ba2ada00bc7d900e239bc0078f8b008e016400c8c3b1352243c61289ab11e601ec58885630fb62c844ee80170fba1f3c3e687cb1242185c86e810f2126200c2e885cf0e622adc1f3812709b20ea445b83df0abe0f8c8a5834508aa0ac40e380d50a6601bc24c90a50915006600b807b0fb2003c7c58059008e1f743ed842d19fe26ac4d48d13184a00ac01980850be6369c4e28abb114e006455c8a9303860fd2042c0330fb2003c7c5807100b2011c3e689d9156a35c45fc84588067005c00780710f9e1f340af402b80b21f64023807b19fe26a4612800f1f1601c47378921218e43744018da707fa0ffc29b87d9001e3e2c03889a9184a248440183e70112181c48789ab1256005c0848e6f0fba1f3c2e885cf024e14241ef855f08aa05ec0198133115a22bc44f81b501a200ac62c403380e2003c4908607135201ec3ec8f8b00b21f6c18780f1122216bc0508af6802f467c3ec800f094201ec02c8047010a00cc2db89dd002e2ada042c7d9001e128403d8f8b00e239bc02c80470fb61f2c5418a89150a26f42b1842d19fe17cc4d48c25121e229c2e885cf150e136432989a71a06422c82990c7100630fc398873d061e0ffc39380ab0f4222a40bd8132806701ec3ec805900e202dc2b180ef001e3e2c73780470fb61f343e588a70546027c2f685f30b2e164c59080e309361294329842d18760df4042806f015226ac0fa808911e600cc79d42a38b6e2c7a05bc5b71621) (ReplayFast.packedGroup 6 0x28c4070803d004a16d428c807f208e3d1c2ce87d1029a15c424684a9094a2c7c36980cf238a3e4c40c881506961cc442181d902da2ecc34440cf963e1b4c11e851910a605b44c3894f019e076418a868901f31cc42a28ade819f26145b9898711f22b341a5836307ce03e41158ae1041a0c2c425407f8fce28c45a780e1007a00942da807f16b616643e884a3029a47140678b1f03f2309c1a540cf8fce49342f6823d0a321b4c61483e703e20d2a03fc5ed004a16d43f38a31047a14645a780e1007a123425484a509362c7c369807f238a3e4c7818daf069640c415881d9019e1a145d0898d0fd2044e4218c30819f194432a8545164501fe58f86d3047a214c0b68c2901ee261c1f3873115be253c1a581d9062a1a1472e865113722c82012c7e714622d3c2c68113170200945169047007a03842cc85ed091a12a4252849b160a01fc586818b153647f4067898703b230941b190d68317012c1d280dd81ba16a2067cb0515920dfc11e86d302da261c4a78c250d0a1a246198651092e0f243988add172e40dc6f08363062a36c203fcb050b1a03842cc848d208e3e4c7818daf0696483c81881d905622a6c8fe86d3130e253c34286510a8a0f22012cb81159216341818379044a2c1403f8a9b049a1b4c0f380c517f6033c5868f03004a32b47778daf0c2a19441e4875319a20fa456e40cf95922e04112807f15362c1436981e707f62fea03fc025019e031403f40cf8dfa12345648379044a2c145c08109019e2c1c24b86cd0fd2261c4a7868503b201fc65683310bda062c1068d1905fa36bc6148b0c83170de436687e9130a2dcc4c6895d06061ab46028351211237bc29a818b035a229412240cf970216342cb86eb0bda012c2528ac9019e01bc6d78171161a097407689a51af22c3c086841f0fbe1e043638840819f1bac025849b1592089419580cf05fa099c0ec82bf056207bc89481c90ece1e046858b0f21be10b408e88210326063c4d583e111d2332456e41c98f76130430d40cf89360de42c6822704460834375804b021a005486f811d034a063c061832715ba129c665407f959201fc583830306f21bf4025849b094a16345c083ad00de0bf4242859701ae0724111866f019d12162528ac906060de45c083ad00de0bf403f8b071606089437e804b09361634242875f249e2c0429484c10a660cd44728c071a9a2c3c29bc85b185d14ce18183e7170a2c3c1528813041a1ce2294cac906f20cac3f387bb09aa1d9c35d87810d6a1af43eb8b0f18f20c9c0ec8add07d22932086c4bb021912161958467002207cc58743ad81be32b42f68615161a0fec041407f86060de411286fd094a2c143668b8100fe01bc06f8cad0c2a2fc4586402595920c0c1bc8225160a16342cc80c5049a009437e804b1e1a317c242807520c90096564830306f20894582858d0b320314126804b0b2636840128f0d09ae146c03782fd170201fc3668b0709720eb43ac407f85fa012c1bc83030fd22ec44c3898507ce315c5b9833703b2099c10683fb00fe2c34587875f1709093654d86d303ce0cdc62b898717021fa2012c58d0b320314564830306f2089458281090d961bf43718a9b160e125c10a81e7137e2b8c5f288c311e225646f1824d173a422468d8025031614d429444e3831e065c09142258b1a046e254825f1845044e3f38b4f0b1a28c411284d3145a138c25491790dde166488a90f309da1f4c334811b0226278a271ca9b160a14cc5c091fd130e315c4fd8add22ba0c7c4c28c07130e243c62b894f160a079c369838d0b1a2c0c58785370e8e1eb46788b07092e3974776848d0f8e164c27185ed101e3f445804537961e261c62b894f160a079c369838d0b1a2c241e48cf70d0a3bb4398848d0f8e164c27185ed160239bc6164533960a079c369838d161a28643f480fb930e253c6128c5707f60cec7bd80c50d0a123407d44d3a08e3db4224803d01c23e7422b8a010b3205dc0fa84a500dd089637e85330fce2d3c2c68a3109a60892299c7e714622d3c06f824f02e232b2112c04b073e083c00a822521ca01bc25284d70a36164a269c7e71462012c1cf8b4f0a6603f4658899b02422c1c276820d0442038458280d7170228b424d8389146a134a107c04b073e14dc0378c5f0936439411092c1041d14de252855309ad0b5673386c70c820654091424f873e38020b0c6e30f02093c15d40078ce6001a04bce59012e2c42073c319068e0d1418a83af0382039c0b3801b003a0352066c8471381025e02387e702c22c6c29b8ab50a7603345898097153a276456582d5099d14ee00b8c9f07462dda29bc017193e0ea45bb4097812e2a0c296c6fb08fd14a6440824488ff005c8124243802e3062066c52d019a217402340cd8a5a210c00b89d90a522c6c0668a9d0a761bb42a4853704862ad423f8fd5159511fe7f984c508fe208229bcb151cfa1bb429d80cd153a14a458d8017084641e429b8ab48a933f5416a453b812e2a0a29bc9d915960b5410a84c4819b14a458d801713b2328c541885f156a0e1c6758acb05aa0c0c22c84b7018a1f0c066452d802e30e20ddc4431bf6152c0dd8a1d033e066c41b45298fce0582292c645064d145e047808b0c8114162bc86428437091445f821a89db12a426984d70a7641947cb90f28397072c18a872e89cf))))) (q (q (q (ReplayFast.packedGroup 6 0x19545908b230ef21b8c091816d130e26144a78c57180e2dcc3448f7b0e620f9c2a081710fc6362426086a882e31f9c002823d004a16d45908b2302461b8c3bc807f145a0e3456681711d8601946db843915c20fb41938fff0522107c119872711a243c430d41718dc61f7c4ed8d5a82471b8c42181b12499048600287e700fe28b401285b5169e16742548b1f03ce1b4c252848d071a1a145d0898d1e0e04845c1924d22c2002a090c0050fce01fc516838d004a16d45a7859d09522c7c24681e70da61a145d0898d1e0e25546098333022f0f9c00540a7912a158c588400b908632ec926400582e21f9c5a780250b6a2a7c0028a310016045c252806f01be05940538b5f163e2c8c246807f145a0e2437e81231622158c24d86550b2e05341c18b210d9a0484566830310fe1cc456f8b7f238904860a687d50f9a1bf402587e7073e048411082d517d60a7487e924c82e300942da87e7169e28c454f8005014e045c252800b00de2d7c58f8b23091a037c03f8a2d07121bf40918b110ac6126c32a8e4f0242063c56641658fa2165a090c6fd16be2c7c025839f00a2048410492c11642088436682690fd2076482a4117804a16d43f38b4f153e00140058a310096167406f806f020f1bf408b40a7804a16d43f38b4f153e0014518804b020e029c2c986fd1f2d029e01285b50fce28c405391c5169e002c252806f20d62c4454f800516be2c7c0838b210ca601fc3a38ea510322dfc42191611d862e0c07c8ae0820f1f9c5a780a7238a002c01285b5153e001403f8a310dd6041c252806f01be165c3e6814d023f088c67e41078dd6012c2ce859309ae037c0a6806f008a1d4c2888d4f0829029e00580250b6a1f9c5a78a9f000a28c402580a70b3a037c03785d7020e2c8437581178aae135a083c04b020e1a7c00f84bf0dfa3c32083c6fd18bd029e00580250b6a1f9c5a78a9f000a01fc5168a31094a01bc06f80a7023e1fec02587e7020e048408e839f034a05949268acd15c202044838cca820f1fec3f38107034a045c0b2924d24ea0e2457088bd01020bc46334107849e464c0838179033a295420b411f81be02d2053c7e714622d3c00584a500de037c0a8848d004a16d454f800516be2c7c03f8a2d014e02d60a68596814f08342da89dd0366088c1108b21159a1b34329830306f2029c39f873d0156106c3e4888d11ea25741aa85a518e1029e106822304422c8456686cd226e0c0c1bc811e801700942da8a9f016a47143f38b4f000a2d7c58f8a3100fe28b45a6800b1622158c0538b2302e2062c32a804b05fa0fec66d899d112e0c0c8278acc8317214c5af8b1f16421b3459189dd0806261c1c487e882e31bf454f40a78dfa002c03687e71462012c0b890f11e1a029c26a41718fce2d3c0c581710299062e3f38b4f000a42343f38a31169e05c406b87e7169e00142cb417180d237dc701400b80da00143f38a3100962d3c2b786330246002c7338e0480171f9c5a78a31000a01b43198123016a15bc03f88ef09f20bf43a58f4701ae2194146800b082d048e2b7812311de13f46c084811e19048e0258c5f1cce0f3c2f140b58fce2d3c0028a31009602d42b78633103a3c0c24d80d702460f3c4778e670bc5048e03487530ce60a1c46f8811118226e43d38f8881f3109c82940b58fce00942da8b4f000a2d7c58f8a3101f202d459140f980d201b4022875305661a0c0a685930b2e126c06b40b580fe00942da8b110ac6195405a89ab0fce03e403680250b6a1d7c5bf88191d8639bc8b08e3b15c102d60368897016a2e0a07cc84319a500163f3807f004a16d45188b4f01f20dc41cf8acd024601b40b880050c162c7c58885630316210c7278cbb0dfa0bf43af82bd22c21ee438b8ae104561e043bd820d1b1a335a0c5c0250b6a1f9c5a78a3101f20e7c566812302e2182c5888563000a2c7c03f8a2d0606062c44a898524661b2c3668b2105fa1d7c29b818f9d8639bc667418b80d201b432886530caa2c8459186eb009604343bc8e49200243c47864171804a17b43f3807f145a4714233924d002233047618997085a269460385a282471f9c03f8a2d004a16d451880f9073e2b3418183710bda2d3c8998daf16224714926856307f63304614876b133a1b2c44b86510cf20bd458f40f98fce2d3c51880dd0bda012c03f8a2d004a16d41c48fab018a163c2c880f90316048c0d7819309c61bf40c78f0d03b207f415881ef057e0af40b88b1f07c21d648e28b8315c212e45c283e91642393c3668bb083171f9c518804b169e03747d5859101f203142f6818b031f1bf417e826c831703b43f3807f145a0e2401285b514622d3c0ec82b1057e0af40b891c50cfe23540c5833706020f8c5c1418b8cfe2c442b188e5125a1bf45c28f0d1cde283a0b8c38907f6365466040f98fce01fc51683890bda2d3c6d7806f238a493428d83fb1a7630a206ec0df02e2380203fc0250b6a1f9c5188b4f00fe2a7c067c04b074a037420c407f8fce2d3c51880e1007a00942da823d00fe3db4210845709a6112450083e703b215bc58f86d3019e16742f6805d094607b48e28adf1646462440340cf804a16d43f38b4f146208f403f84d30ade3db42248b1f0da615c43e880e108ae0c540ec803d08420f9c24684a51f260aa48e280f906d901fe11e87e7169e) (q (ReplayFast.packedGroup 6 0x109c1f58017004a02c48d98d11135230940408cd9047e469c1ce8d7e81634354008804700f6022401280af926e05f411f407b892215bc0578d8700fe004c86a807b0fde1eac71a86e10b320dac79480b080f7004400b8047092201ec05790d501f615bc3119079006e04841ce823f0d8601a40c8814f18ca04340a48210829f00948d984ed234e03cc36790968243005c3fb40af802e0044023849100f615bc01280a3024246cc3708021047e0c0c0a7847f015e01320a7c23f00fe1b84023801701f6053c6c2822c829f0dcc18183fb085a00948d380f3099e009c7ed41218022011c051842d002e124403d80f70ade004c01286230ed234444d4857f234e1bb42b0812108460c6483781050cce131c2ed41218146005c11f81211fe61fdc1d580fa80f715bc00980250c460a843d0843b00da1d2c144863717462d74395807b029217b427b823f1f0e35c400a841f133a1e2c47980a3031224340768c8a8243028c2168025135623cc07780b904c20ba45404115964202e458340fb953e02e454d40f796462c2405cc6290c4a011c0088096814f0d841d58bec804b0b7c012407f802e314a012c00500b100662b7860b008a05047c680b9003100361588dae800b1f9c03f8a2d000a0e3401285b513ba28c45a68b4f014e11ac24d8571022a045c58f81e701ee166406280fb108600344aa8c1306760f9c65d400d800a1f9c03f8a2d004a16d45a78a31022a045c58f81e70da6029c23589dd169a04843e28e2f001904865a680250b6a27743f3807f145a0014053846b169e28c408a8117163e15c424d80f70b32031407d8843103a2c442b1859303ce0e3411e833711ca2254090865316462c8437181b0801b1f1418383090d0a00345e740fb83ce1b4c1c6816d02e2261c3e283070612253c67b868504e21434489804881ef053c00287e700fe28b401285b5169e28c408a8117163e079c36980a7071a471407b818b01f605b20c5c6710ae2126c80a80110ef61c9c2778dbc81ef2c7c3f38b2309e603da0a7c7e7169e029c2b881238936368208ac7e7169e029c2b8849b1b421cc400287e700fe28b401285b5190a37dc5b88b1f164603de32a924d19ed029e00287e700fe28b401285b514622d3c028811502f2471407b80a7190a37dc58f81231645029e0bc852300ba1cc42f6838d00d2037c306816b1622158c0538ae107e2201c4ce88e9112e0ccc508865103b22c7c25481c2814f08f4193814f163e029c3b2414f89521bbc2cc87d10d3226ec1f140f78fce2d3c028811502f2471402e87310bda01fc5168005071a00942da830106062e0c566924d029e03dc25486ef190a1b4488a816b1b422c840a6822f08a22d641ef41798c2a2dc208ac0510bda1f9c03f8a2d000a0e3401285b514622d3c08a83010f8a2e0c08b8b1f0da6079c0a786130c2a458408d814d00161d640b6848d20a9053e00287e700fe28b401285b5163e1b4c1c691c5249a232208dc6131b5e182c8b0814f1325045e2548d6b0fa2097a08ac051000a1f9c03f8a2d004a16d45a7811502362c8c08b91c502462c7c2548ca71ad5048e12589551826062a08bc38d0fce182c5888563024616643e88d6b163e079c32a889511ca261419981171e0d048e24684a9163e1b4c0f386550345046e02880050fce01fc51680250b6a28c45a7811b0c2636bc3058179162205342b18759091a12a458f86d303ce048c32881a282472c44668854515c20acc7a98b851651046e02880050fce01fc51680250b6a28c45a791c502460534053811b163d029e1c680a70317079c1c683fb0665048e1c686731ad62c7c0f380a7066628441f38ae11b1637246a7816b0bba2a5a053c23d0fce239462b89871e0e048c80a8b210022194c053411580a21f9c03f8a2d000a0e3401285b514622d3c06280df01ae045458f81e702e20cdc47588e517420484591924d02f3184c6d7860b050e1a0a090c0050da61f9c03f8a2d004a16d45a78d210caa471430580a680a31f9c03f8a2d000a0e3401285b514622d3c09080c501be035c0288115163e079c0c5833711d62e840bc80050fce01fc51680250b6a37dc5b88b23049647120c5c8431706408492641798fce2d3c518812101ae0144421881124990456334882a80a31f9c5188b4f01be0314002807f145a00942da8051159a0c0c08a817110562c7a0b8c38d03ce303c7834115871a08f432887d10cd219bc58f902703ce3bba028c7e700fe28b4002838d047a00942da8a31169e01440b88b210da21fa44c3894f031604543e8866902f1062e3e68b5502f3164c6938b1e822b1f9c03f8a2d000a0e3401285b5146208f45a7805102e22c8436887e9130e037c062817900222c442b1811517062b844bc8bb107e22c8c1f380452389045601285b50fce2d3c0288179002201fc5168005071a28c411e817116421b443f4898718ae3094062844322ae04548e28dd707ce0cec400880303ce1cc46b58e1082f31f9c03f8a2d000a0e3401285b5146208f40b88b210da21fa44c28c07131a25745a780df1d8601945708179083e04541068ce5164637dc7258b951ad61d9c2d08c73163d05e6688882116461d9c72541718cde1f8c11781152282356c5ac8be682431f9c03f8a2d000a0e3411e80250b6a2d3c2ce8165091a12a42528b1f0da6079c09087c50ca6) (ReplayFast.packedGroup 6 0x26c103848d03ee16642368f790b5a2b22005c843164a4934727801116322d2c618800b07ce06ec57480f71022188475287311ece2cf402c8abf060a27b45858563112e19341498425165e2afc29f88d7060a225c3e489ed052601dc049845d03d20ab207bcc3103762ba40088b1907ce2c942f6861502f236bc14c82b905660af407b8c2b22422cdc0d08b3d0cb6077c0af81e3002a05ec585856301272afc18289ed0a7e225c46b82931ee6024c2e741df899243f20afcc311856057c7e68ad500222c6455f8b2f03922a9c38b820d0b760ec20e4cc1b092506863bd90fb220d03de6d782b3057205e430a8c3103760f9c00881a1107e03dc3bd835b220e122465941a18fc207942648bb681ef2cf420f81790bda2ba47e6883f01ee00540d08c1103862cdc32d8abf15d20c140088b1913da225c02c8292838700442e040f795aa107c55f87890f721bf437786e3154e2cbc7b38b3701ee156414041bb9ec6455a0d8c447088a00543c3874703762edc2a181b10e5506ee3a387cb0e5206c61e58812835f2ff483a836e834b30443c08c2b05e6151c0f2409f965600d457b80170fea3eb408583a915461e1455d409d8026037c6fb82cd051a1e84037863701ad015e1078e3d002901560238ddb133a23a43fd8f8b103e30ec195805500ca022404e87c107f6025c04f80570c8d027e411841f0f82068c180831f0326260a02bc0471bb626844a4881f104610c416c8035013e06940d68057035206220d6c121113a22ac6ed89a11292265c47e899d11d2208c21882d907f6020c004830702660cd419985d301a6077c1be41a581361dbc59a40839bb6265c47e882308620b641fd8121048a22ac1a485d102a6020a0d1c8850b2e068c2cc409d86561f0402387fb1f160fec2ac87d50ade053404b806501120274411881f095a2e5420f86470be6376c4cb88fd0b9e3f442e88531024e04848a788ab083a054c0a88083810603be1848132813b0cac3fd8f8b00ca02242b780970fa2011c4d589a911e630946ed8bc10bda17cc39880ef14ca0ad40794055808e1fec7c583fb065600d400b8c81013a1f443ea805518c215bc7bc8097017602240d289ab135223cc61282f901dd06965ca8312813b011c3fd8f8b07f600d400b8c81034a015602a8a7f158e0b8404e41a58ff6005c6408c7f06e2011c7c5832b004a02ec04481a50bda376c4ce899711e6301c0778c3b181106961fd832b0ff6165c2c980c509360c9c442841f104626ac47488f3210203bc53d8ed71591068e28f861d02d62e9a05dc0470ff63e2c1958017076e019405d8c81135238aa086c31f002615bc00b843b0f4225c470e8d93021a44ca0c9c0170dda24a20c7c2911b9212f4341415d885a11640ff815c831719bc33680d5058505ce26c8d4e806f00dc8158df8806b396401a411190ba30aa073c85d0376134201ac0e7002e25040b980e7006a16f47948a78806b039c0b985fd008e00d404b8627218e022418f818a806b039c0b98047108e17f42bd805509220adc0448065194a044401a418b8c4e157442385fd0ff6376c1fd899d132e08644958c0711fa208c16c84ad0b9e17447e8841f0a62049c25e823904923e1c48988ab123e01bc0a981510b1604cc23785070612125412384e482a702940aa813281cf05cc02385fd0af6063c02a80970c4e431c0c58173031e011c2bd8055012e189c2ae88470bfa0224073899d132e268460388fd1292207c41182d9136a173c2e892a10a62061c3298249112e22ac056813300ae054c0c4c0fb0c9d039e0c581730312063c023857b00aa025c42387fb0bfa3f8c1f38bf30b5e0e4c1d480e6831705cc0c4857b233e011c3fd85fd002e3dfc0c5418f831205cc02387fb0af617f415b818b8b5e0e4a0c4c18b002e328c0c4418b802e328c0b982431e79062602381730bfa369c2de87b1132e167c540417382e6396459441738af605cc02a8c9b0df2277400b8bf31faa327c6518acd07522a7c22f8ab682e72c0c37c8173012e468c0318ab7183e011c7f7842d15b62b320b9c57b004a1fec0088491008e0adc0448ab7069a26a40b8cf8b1c7505b600780bf817e3a6a0a7c14307bd048625682d9049100d602a8d1d006902fe59380bf151d04366fb828902921cac3c584f7002903ee2958474817f14b479486f9017e2c3207bc303021902fe56b80170fee0ea45608303017e1fc442183711cb209545548b31168e2c9c07b8b1b0ade03ec59c810d8a722e7207dc0170fee0ea472c8b4715ae02fc3f88371093a2bac554825510862b041818b2701ee2c6c2b791b518ca05cc2398b5301da0c9c06b85da81ef126482982a516722cfc1068cfc817f3a6c12880bf1492128205fcb391cb22d1c00b8ad70942328c7bf8d7f15522b041b8821506062c9c1528b1b00aa41ac64281168173385c171835e8163022c22383cc815f0c6c83840a398ca005c33186db101101fe266859c804b009403f885d1cdd01ee0b488d4804b004405886fb015e028c03d8089008e009423f80f7047e02fc478890701de02e450140f7848602c603d8089015e028c1858011008e009407d80b1004201548d98da511e2309447c856f084e0094311826a8163009403240af8022011c03d8089004a435405880f7015e0044012806500aa15bc00b8cfa81630044023807b0112))) (q (ReplayFast.packedGroup 6 0x107c033915b0f220a6c6224067817e00940238f8b188d0116148805d068100be0078017005e38741ea8671008a1cbc132872c808b00bc0a6801909de11ec6ec402f829a024c00c8017064e2efc017872507c6003c07384bd09f6150c622402f808a21740228447088a005405e8017029a2efc1938093004e20e429e802f07c60a2438d8067018604147d682ec80cf005c06b8066805f01140858447017a0c9c0a68093004e0f2c39580eb00ba036401781050185042e42c87ac808b02f400b814d177e0c9c013847d01ce1d546d7810b002a06743d280d90ea601141e5872a82170b942af8b8b0e55039e0138017029a2efc32880930032107c05f8f8b01ce025c0128377020617cc6d3843681cf0c9c0a6802701ae00bc0618467033a032c4db40bd802e05345df8651064e024c00c841f004e1d9c39080a907c6111c0ce87a507ce011c06b800f017e025c7c583770be62942049c087017e005c18c8e1d004e024c3e8814d1b1640dc2048a67015202342238df71a9e144c2888f8b004212fc8604093802e0c6470e8027087641bc0f185510186067404980a9017a0a241e589ee817b0ebc395911b206d02a63c98ff681271c941d790370a2a144c2cd40198026004420f802708fa11547fb8019197a004c32040198022011c00b856f0876006405f85ed22663e2c31b81d307ce200c4cb8c070215009e00b831f035a009c2b780931c3a0b1c086409382223bec013831f035a005c2b787d70152198c04940a98152009c08881ad0746039c18f80170ade1f5c0ea81d114d902a6013800f017e004408881ad073a0e8c361806901ce02f47c5831f002e15bc3eb81650bda02a44cb8c07008e107c085c0251045039e088839d074606b4013856f0d8601a40c88efb063e005c3eb80130cea05243738f87087e0d7400a80c31f4a164462f40cb82ee107202ac0eb031d009e07380268063073403d8dd6804f009c0b6402f829a2b42013c02f004e06b41a78031021603cc3fd80472482025c00b8055135230944a081da80ab00943fd80472482005c40f86471282025c2f98047103e01545d64031835a00c425289730ff6032a090c54d0029032e0d68017193e1be41d18efb0b8a1fc2018c1ad12e61fec0188a650fa2005c18f86f9193e435483c8efb0346110421f87a1002a155426a87bb21e20d4c17f403192e61fec0239241012e1cc46fb81db132e301c0d68017063e38743fd8047248200945ca882318c204f420f871b07c900be01381ad0dda1ed477d84ec804f06b403081ad063e005c370802719fa19ac1178c60804f025c023815b126e1fec92081db132e23f4603899d11d225440d680170dc241e486a87c10af60edc0128225004e2adc4ee8b1f153e2a145818b2307f6079c7878563005e1dbc32a877100621a1c065812106b217e423783b8804f23f460387c1086e17cc1fd80270062089c5508b05165a158c095422783ce29dc2db8a9a844b1fec33041db9ba620041fd8ab682b706b4398815b01e506b6794919e8223005c64f40e788860444073412b9bb60fec1c289970432301c47e876f035a17442e78031024204ac27081db05b5088e338871b027a0f8a10ec01718fd086e01a816c842b069c2188462804f009c014833a84230224574420f898e01ca101c047168907fe27084dd0a1d07f66d780a280e7166c03984ab0d26277a0fcc0c71a4503263a280c883ef19cc84e41f181c2483a0f7c83b177a2e4a0d8c77b10b61d1c5c281b11076458420787cb177a39220f6c3090505078e18c8d728237185408d41bd9b921bc40cd81bb82d2006a058c19b016106be3c089448343050c3d040a3829a42340514193863e298c03dc07b07c9060e1fd84c5060606f2029c28f0512087400a84eb218a014a0bec51d1a55015e37e805682f310ac124415f8dee25fa0acc07b07b9025e04b8005163105463f08bbb21fa079209bc4430fc20c7c3c38a590d8e066c0d74103933a265c4798c071046040a030c6dd0cc643cc09b87cd1af612a47e486dd1956358c10180610ece26ec3318c770eae32141288d5b0b3a1f5439885ed00ba05ac7bc83b5202a0f8c5768d3f15d504de3e68d7b09523f2436e8cab1ac6080c030866318ee12a4642879f01be3372051c14d0b26165c25280d900dd02760a6815880331eb43058019064e17ba03ec07d087902563298c7105ae086a041c083012a29ea049c6f309d900663058019101a060a041c6f9072e005c3fb80170fe2210c0078ad7010602742f6809307522ab41fd8803132e301c0088ad90ade0eac03280890326028c05cc025062502762b7906b0b2e164c0078ad7013a0c8c64284ab026d027600883ab0752042c04e8065158900c66b88c750061020e0078ad70a5a2a54565801713921fdc3f88c1f06e20ea44218ad9155a2b344e385f304a626744cb88e9180e23f4018808303ce2b3a041c1db03b2003c56b89c910622b4c18986631e322f5c398815107f6432410c876f010500c61fd876b00620cec3e383070ba2173c10c81550a62020a049ce590ff600d4563801719462a540848acf159a2b6464f83710752285412983fb02fa079c4ce899701121dac4a888e91262344c60383010df2042c19d80c51c3a024c12d87790cd633f43838a710171024e56c8acd0aca0c243e381e70212272410986cf1cba) (q (ReplayFast.packedGroup 6 0xdc0794045803203cc01a80270106004c24889d115ee181c0878ab1002e0612001c003005d00de00980270632108c0268037042e2b92017c013004e006405c40039352309401a8027010610b440d801300321ffc400816307fa00bc24886a315e2274457c8aef23ba07742fc84e120a6000c09f402f9352309440087ff07ce17b45b5802f0089013607184c7086501162f68013056a2ae2017c3191f3e00bc191809d0cd202bc0718432805f2c141518a86802700bc0308013003203cc0b64013805e01840228b5100aa025c013802f009a004c2b786e1002e017c3368b5309d239c202fc027009a00bc009801700321b84022856f18ca017c00a81491c4a0a9a02fc08f00be1f4c33681490809015602a800f017e02143ff8997180e1b8402680270106307c023838f085a35344ee8ab7099e2a7a042c5c3001e02fc3708055009a009c0418e110be6277455b8a9f0606079c1ba8c1f008e10b425b406786060fda02ac087017e01145d2404d89861ba400b87f10dd200bc00c801700aa15bc009804d1b0a198c78887070aea0c9a02acc0d1086015481e80270106303400780bf0032025c07981db00ce08344cb8c07133a009437480170fce0c0c0428563112e194436087670cc2011410140858032009c041800f017e025c07983030dd22c0c5ef83c92172422c60f823a80cf006405f809701e6076c0128045133a23cc01382fb0106011c0818fb906060bba02ac061005f086c0b6802f008b005c3708781190e21740488d9d08ee0aec6a087bf0a8e095c30d402f8ff6124404b80270106011c57989211a9a26a461282b71b4e2ac2011c73109b21e6a00cc00f017e00d400c88fb13a2124404b8921004e020c1db8607004a2bbc0118ab1060635c41fd8373121a26744cb876b11e6225c47e8fe7037217442e780a505ba054a011c019001e02fc01a849115e62bbc2db8a7f002e0c6428283a9004603540178ca3140100be00b8d7e804700642488607012e003c49080bf004a00d447d802307ce200c4cb88fd0b9e1364204802f0ce237dc5c840238032003c05f80350922181c5798921004a2bbc2db8a7f0752005c2828319005e025c45b8347068a0354338906f0906121c022899711fa174409383e307be0a246d4802300de05f4393874f0a9a35844178cf8808b00bc00780bf006a006447d8af30922025c6e98731172100be00780bf006a006447d8af313a2124404b89210e02009c04183b7002e011c170908b187626ac4d48931184a243c4018d7107ce0ff41ff8ab10632181c2828aef0ba2173c2db81270a1229fc1ef855f01560ea422a88a9123a0d1c0bd80d5026611ac07884e50a5e16b2011c7911b51006e3e982228033009c00c802f0ece008c2ac856f012e05346e486f102d2049c00d87ad02161d4c42180471ef2353c2f384d91ee226a200dc019004605342b78055017e0094011856f012e00640a686f11b9205a409381bd0ab200bc3b38017003620f402386611352243c6fb81730ba9006e00c8023029a372437881691bee0064011814d0de215bc6a78dc902d2006c0469001008a00bc00b859d067e02a202ac6f11b9205a402a4023805e005c21d80230342008c00c80171c3a19c41ed80850e5a11ec0338de51ec9019e01180171c3a0f6c33880850e5a11ec27784d90876019c0938593012e00bc3b385ed0c3a1eb40858843008e39bc2e99029103d02166fb802f004604e43d04023802e00bc00c809300461c641f082c100ba164c24f8ca88047005c00c802f0126387405980230b32127c042806e8047005c21d8019005e024c03380970166387418c83010ce211ac01380c518ba02f405f8025016a039c144872300de140c24f85250b262e3c2f6877b095e1d9c02380830ac602fc3f3866116a226ac4d48d3f043224c444b890f055631042d685d10cb2008c07881570a1d039e33883e10e5a2f6c65b406780ce2df205ac019017a00bc3bd80b4817b1eb45b1880f1b5e0a241f040b5808e009c00b8e1d063207cc04140b3802e00640178123012502a63d187f681270c9c6928bbe810b1f4c193847b245d00be0178085064e1f4c00c80e505120534049872716c213bc2854093801e021419380a908f200bc3e9801700320394033814d012502a6017871d010a0c9c24d86448127164c6ec85230a2a1c9a042c01901ca00bc14480a3003202141ef80e5029a00bc144817700de147c2cc802f002e006407282891b5e02140a68e1d0aa227c2042c02f002e0064072814d1c3a0a2409e80b300de381c00b801901ca318470e80b302c9019e147828900260a8489980150a863e9404283db13f100be00c80e5002e00bc03387d30b660c9a033ce1d02920f92017c01901ca005c01780671c3a02cc1f2406780ce0064072814d0fa60c9c65b872e80cf00bc00c8de5012637dc0728c8f0e5240dc8b087d30ce202cc4f8402f80ce00bc049c5230a2a1caa017c01900ce379401740678032039405a402f80de03a400c806f0fa637d430e81648033009c00c83d9002e0f5c70e802f029a0524059813d033202a46fb872b00ce13ec80085150b35019e23e8543178900be00c83d9002e10ec2b783d71c3a19cc0cc80270152385c14d8c4508f9006600c8093005e0a446c580670d06003c25e4067805e362c5c5873107ce0a44339801f0032) (ReplayFast.packedGroup 6 0xe7c01d404580060dc41c28aa700771bf402582d4806b000c758403181e6076a00ec05508860c7c3f080110062022c01a836f10e60b8c11883dd07ca0b2c0b4801c806b00c4008808f0886020c0c94031807600c401a84d1033e2962018c003063e110c03d83df07ce00ec00880450fc2017c0ea87d700a609bc0188055108601445a18b2f1c122a9c03188010ece26744a289510d8e1b241b3912d1b7d014618f8011088600ec022803104c601ec1ef884307ce1f8402f81d50fae09bc02a80510736402c4a2876700e215e2028c31f0022110c01d804500f60f7c02f8285003e032c028407b863e0044221803b008a00c43f0805f03aa1f5c02981c7050a01540cb88d502d643e40358f9b02ce45541b18787128a00d429e88430af21674245848d0d9600140018b43167a2cbc348929a80a701ec0298c6c80f7110c3f08b7b073e402c2688843128a1d9c18f801100be09bc02a83e70af2018c038c58d0942384c2dc8bc91515018e0018b43167a2f24597405388861f845bd839f2016251418f80110062017c0ea81c7032e1e1c87c4045879a018c0ac403b80760c7c22180550fc20da41cc836f0442014c12b905d008a2ff409b80710c81014e7cd8df319d1011600187e1249a0c7c2218369073e0e641b7822906e201541db834f0022025c4a287670f0e00540bd804501e6076c4ce887700f61a44029407b8fd2386470940459662011459c405380064934008809710362d0c59e8b2f1c122cdc5928e69151a20045e481ab133e10344b382d1175e01f201dc31f08861f841b78011007601ec0e6805307ca066c4a2879d09a101ee3f0805500763e6c18f844306d237cc1ee8f6d01d500ee3f0831f08860dbc01d87d703a208d4359866d0d6e09f44a2913b0a7a01a654c87ba8077000c3f0831f08860da41b8836f041a0154008809700d208d48d681cd1bae014c1f283e7033625142688767108600ec59e8b2f166e2a9c05086cf12b6267201dd1ad04fe409c4c3898d184a25743558b3900762c82034c31f0886004449a83cd018201a414a83dd02d201ea034c443126a0c7c008806900f7007405881ae80ab015418f84430fc20dbc03d8dd71a6e0b8c6f9829500da01a4157831f08861f841b7808520ba087c3e8866701a200543c38071128901ee18f84430fc201541b7807b039a0b8c1e983cc80f70c7c22183e502d20154642807b0fc20c7c221836f010e0214175807e810f1f8418f844307ca0dbc0088669038a014c0cd89f70d2d02163f082350f020ecc36c89450a8e2ff489d407b80061f8418f844306d20e7c518405588860c7c008805500f60f7202ac011063e110c02a806301070b9c03fc5171289018e1e6829500d2235202ac443063e004402f828b00a9017e8ca805280ab0c7c22180110062098c02a894509a2000c5188b4f023201843d184ec80ab0c7c00884430062098c0cf8015020204643778e6680a70f740dd83e4809b0c240ff4047864e053a022c0030ece2d0c3f0858906d20dbc42183711e9100de39480530e4d00d63f08d5680530a3c21f8816804b000c4f68ae9167a04c409681fe8043000c00bc1f11b65004e1858f90801f0f140174003801e02fc72c804716a2008429690d5002e004c0018089004a10dc0148eb28067020475c40219cb22d4400b800315e9005e00b8b9b0041009e00880968043005c4a080171832008400780bf1cb200945a88047000629d470a862b004d00860078020805f00cc2f885d2804302fc6cf8b51004100663e9818a8027003c05f8025002626ac72c8003005e0222009c00f017e00d4579801900262a7c1c888e9000602240888109160623cc5f6839d156e2fa40ec89fb163e2e0c1f588b2805f05c4023401380260872014c0811351004e00780bf00522c0c001808907420e9c00980a6805300a43748c1e80532c0c00c810900060224023800f017e00940b889ab135223cc0408bed126e2ada00cc00f150a00a400c8b2100c6000c04486e1183e1272014c52d1509006654280bf006a2bcc34f80030112006401488f106c200bc55b802510ba02ea017c01720f2000c09280e113e6114c888807e80532a140018089002e02045cd8ab68033000c04480171d5e239c00c402780060224041830b20063b1c793925880330d84009cab7010223c2001c2df0436003c00c80030cee02fc079802900262be401784911b1a009c02386a305c2248469e4027817e12443038027010630d4490844d156100be72c80290032004c0018027008e086c94840298006004c00c80270fce00a401b9293005d00a601480378fce00bc296800f017e009400c80030cee03cc0138083002e10b46238c1907f640f2014c00f017e009400c80030cee03cc01b80131b1a009c0418e59008e3a5c2168cff21ba422c62389ab0bda17fc300809707f60ff44a8856f0b26123424d813b0d0e1a040d980290d9e10d201bc01900262cd4001800f017e1ccc58380270106005c08a8b21006e011c216908b188e16dc04b83fb15121e3c55d4037801e02fc0098b07000619dc00c8011012e21742ad85f3013d000e3f38003005f3964101400382da009c041842d005e26ac4d489b111d223cc612887b0006011401b804d060635c41b98bf7030617b40ae404d803203cc3988ab7022e10da01bc02f135623cc00180450032)))) (q (q (ReplayFast.packedGroup 6 0x17b42fa800f005e2064063846b025e0eec12480770a4e3e4c09d83d0825b243c47c86270ede1dc43828703025a17d40638249025e17543e383c6804b174401290ce82b31f1c2e683c682af1c542e782770ad2003a096c76f0ee21c0c2e9812f025a0e020a9c90f11f23dcc0968ed880ef080c10884270e6e1cd432a807f00fa0144182807702a623e41df921f0e0a17248674153840608440a7807e80ef109c03b814f93522e7a03bc30511f2243c1df921f00ee09dc2b483c4829319dc058873110b605240298cbb017a2dfa0a4c57b00410096108831100490066337866d062e0e6c96086a50031051e28c807106f6020a00cc6630031050e3f1866f045e1b7a000c307000100de0fb803680e7104c039414190b6069203ac66d00e904f62e184fe8277170c28041398b8618fa04bc5e9012d04de2f180968267179404b412b8292025a092c609012d048e30680968237050404b4119828e025a08ac60b012d044627b8096821f13e404b410d89e2025a016c56f012d0006000802c8217213c76b41078be6305206dc84f042901ce24780728083036c02040758fa201d2082c84f0ac9040e0368d5e82031e0c47b40f78fc64342078c78314e103ae37e8e3c80d301a401040e7864a046a06acd0b01a31b9411487e3230231bc3e982088197045c2548d7b08e10306560838900bd000e0018f588017000c00540bf8006072205ec00301ed02ee0018fcc80b3000c02c40a18006028205cc003053d02d600182d28167000c7b340b180063822054c0030b4d029e0018492814b000c947409f80061a4204ec00323d9024e00192228123000c6d9408f80062982045c0031ead02260018a2c810f000c5184085800632e2041c003154d01fe0018b2480fb000c4f6407b80062cf2038c00315a9018e001886080bf000c5a1405580062c2a029c00315f501460018abe8097000c546404580062cda011c003165d00860018b4e802f159416c82388023000c5a78023002e0154022877b0042001400186710e4e13d426c801f249a004404b8b43165e2cdc585803f00a639a432985631272235c01b8da9112e268418089568043000c011801700aa4934022877b00220084025800516862cbc5538abf1cd21e140288ad503ee1f843028443046a08da025c0031462000c11e80210022025c02280550046018c926877b000a2c945a18b2f16161a4455f8e690ca6158c401899d1346225c43d830500be08441cf86fd00960b544a24021808a015400b877b004201a600180cf14610086001831d002249340028b431cd228c4070802107ce200c4cb88fd007e1364393872b0ce6059418a82b3140229f48874021863a108401083150e521f44339820508ce411a031c003000a2cda02fc0030d22200c4ce88e9157e2cdc32989ed15aa3f341818a3d112e07840f4805f069206a446e40518006018c55f8ac1155e409c739805080c7000c926806324ee2674474887700d22cbc7928ae880d3409c912406380062d0c5758b3102fe2aa2011c01700463ffc3bd85730cd61f7c0088a711ab61b8c72184b91b52400487883271a5e14440348259020d008e00b85730ef619ac39487df0022008c68f806d21e2390a029c003249a00445a18ae91cd200fc5da8c32804719ac6ad401780221d2c00b80230fbe014c3d58d3119fa347c25a4023800628c40018011012e011402a8731002e018c002802280c7000c926800500062d0c5978b371cd22c2c14f86530057158c85c402380562ba200dd06d1ba62b8200bc00500061d2c0228b2f00c6005c3288653166e000c00880970ef601545a1924d1cd2016401187df00360c645048b4e80c7000c0e1405f80062b542b4856b0aba1f1c4f68691157e3f343c28a4107ee07840f481ab0692237200bc00300aa2d0c0228731249a004473490b90602025c5928dd3132e23f44ce8951165e1d2c3a4877b00b2008c2e88127002e25142218c6d07ca40dc38d8abf00362cdc5e98aa70087000c01d8a308037000c0218b4e802f000c02a8b43008a1cc492680111cd242e404b8b251ba6265c47e80590ba2049c3bd8023060226744a88b2f1bee1d2456a8303157e40dc1ef801b088e005c8758b36802f000c5858b250b6e2a3400b86cf154e07c45a7401780062f740ec8017169d01563a38b8510b63a9402a874703621dec0088177082a0ae415981df220e19c4659913480ab1d1c42d81b10ef62ee4409901f1f2607bc28a90f680a71f7c30c404789b2174a021c14d0fbe29c43718e43008636a489d84b91082050c0cf8047064e420c061402397aa008c0fb405190a60cf2022c0031462000c0288b4e807f000c00880971616158c02c8b431cd2173a015c0030212004404b877b164a002c3f0834f161601645a7856300a22cbc0158bab108220e45a181e51cd20fac60185270aaa26744cb89311a2623f42e785d109b204bc09884e7095e12ec59b86530b5a225c103830505ae2afc36780cf154d00ae0018011001600fc06280df01c237dc55f83e9060a0114015885b1d4a03dc5c2403f800600ec5538051165e004404b8b0b0ac60edc3bd8b2500161f841a7881b00a618644bb8b3703ca00fc2a18abf007a0e6c4f981cb1401014e0018aa7165e1f84008809710b620bc5a183eb1806267447489fb157e00f41cd926913e501463a281168077) (q (ReplayFast.packedGroup 6 0x243c03a8071063e01ac3d685ed1b5e203c2e8828900f101d63a38ccf0ca2021430181f703f9003e4118b95083e029418f8df503f90036002805900aa008c0128051076e000403d80b3001e26ac4d4890f12ca01d42b18f45112e0c24006842f0862028c27084df0169028e1ac876f0e1d00360128051001e26ac03d805500ea158c44b83090602016466780711e8a26c443d89a912ca2544000807d076e15ec00680030e221c3c270828304e2233c4898bd91a861a1c197832d08c10036007805500ea158c4d4890f00b248dc336866f010e028c00692c10bda34d40614075822a01ae0518086801f0164411881f083e02943b38003063e48dc336866f001e09f409c8087131e028c00692c100ea02dc08e84cb00d5028e626859722c2037c259400f822a003c08a84b302360f7a048c1150e8e20648b08073821a025c036c0a902321e82035c31f246e1f8c337827d25820dbc11886b90241011e101805100aa0844059830501f100f61ca8e82801b003491b402582260092017c02d005d0096002803d004a36bc208844f010d00f6012808701c2113c1058f92804b00f43b0807122fa1d1c03f8203004a038403685ed022a36bc30a880f089635343138083135626a4479890f008e0844053866b0ef2441c158827b0121011e18c828902061d0c09380472269009603f8025009500f606b8071085a01ac059807f007a17b408a8daf1a9a189c4d4890f00aa16dc2b190530096174405c80e1024e040a01ec07100fe015467f89ab12a216dc02580e1000201ac0118c4300e61d7c3d5880d0f3a00f482384190146426c3e887cd0b3a020c0ec81c5091a1a2436086cf008901ce03f80550b6e012c036c0e10416277a035c757091e104c4ef8073041e2064035806d0686394a06bd17d0405034e214817881a3126c20340cb822204da05bc515027902a608d80a91c9604aa058c0cb004102a608786710e4d02666f886011121023639380e9021a01ba015c02b00a900e63f1803880f3049c1f140578c5e212410c4053822e021a026c3030422007403840018042021c00080230e62045a012c5b700a90006000807f0b5e0152000c6770162014c3988001005a0454012802f8b2e00b4026802f0b25013609b8c83012d00be7848d81250e04ca012c115103200b4007cc4d22c10036337866d01ad00260288071017641fa000c00b0cee02c4029807b02921cdc39a807f0e62003c0128009001a026416280150406189c21788251352243c0298079136221ec4b289ab11d2084403d865500960004068909f08160c6484d8daf05620702000c04b058a0054108805300f601f405480d301fa01440008371070a0d9404180550442158c69a80b6801b01fc1018627001610bc41289a9121e26c443d8965135623a410880530caa01f4046809900960034069805100020dc41c2808300ae103c06e8818800323a432a80010a4206d409f88af0692013401740d3863e102c210400d8096014c101847d01a2427c20583192136003482040d180e2189c03e80510176333c0008521069204fa04cc109010d01e61018627085e20944d48965121e26ac108807b00fa17b42fa909f036a04fc02888af0bea195401785c71e8a01360268896805f01e438a8273069200bc07788968013009433b80b100a6003c108807f0292080c313800b00f61cdc39a865500fa1cc404c84df103e26ac4d488e912ca1c5406885ed0bea206484f81b5028a0f9c02888a111a609e40048307036e0ccc19c838701a5034603d84df0c4e207c4d4890f01a102660128053001e084403f81490406189c0058677016201ec39b87350e6204b40228dcb136221ec0a786271b9626a4487807d02aa073c0fc8099124604a411c41558352069c1c0414f80fa17b42fa8819213e051406383e700a223841248431034e036c232838505ed04b633b80b1001e084403f81490406189c005807b0e6e1cd4398812d029e06a40aa843103f6249c03f82030132073a0aac07f0352080c313800b104a26a44d7890f1292193c23a807f0406189c094c129013a17420a7c731025a189c03e80c7049210c441289af12920fca096c62700fa17b42fa8819213e031c1f3824902f610c40d38d0b104a01dc67640258cee02c4029800f042201fc0a482030c4e002c03d87370e6a01f439887670ede000c3b88703004a04b40a785d30bda17d44118819213e031c4d883e700ee092443d80da829f01fc313800b121e22d2096c70304061dc403f8627001601f421883c1015617d40d485d3121e251c4d48188804b01ec381814904061dc4001876f0ece19dc0588053001e084403f862700161cdc39a807d024e009420f8431187a0f04028807711b202ac2fa81a907f2055404e85cf127224f4474887b1a0e330a012c07f0406189c0058731104626ac4d489af136223a4487894910f6009484f85ed01a3173c04ec56300a90096313807d00a201dc2908025018e382c1f388190bda0fca03bc05106e202741c280d10105009631380010a42031c09f82490692036c5a485ce801f01fc0a48203029e05241018427076e01fc3138677016201ec39b87350caa01f439888f9121e04b4007870b02b200942f685cb10320f9c1e1400f8292080c213807f0c4e01f403d87350e6e04b44b2890f076e19dc05886550e621c540ab827504ee) (ReplayFast.packedGroup 6 0xfba016c035000a0844101807f020e00b402c90c70bda00f2023c005006a080c0008003180101060028035040601ec0018d3c8077001403e401f805a007a019c033008e3214020401f8b360494091803b003e01ba004c069001101460678008808f131c004404393e60022020cd67001100f6823800880770d8c00440399f3a002201bca01001100ce071800880630384004402f862e0022005c00b03d500a618c8008804b1024004401f8402002200dc39b0011006600486e30fc6006401c8441052d005e00480e1005a411c2cc8123024a126c037836303ea04ac081401580121e04012400f8026006a006c009095203847a6859d029a060402e80ae80170cac004c00b0176003434f8009001e014403b8385070e1d9c3bc87811a16020c047804b0002080c4cd844118020842007c00b0176003400f83211ce500360058089001a00141c28083070e02c4025400d801a02240088027001646b40028009002600c4021801713390036043800500aa01fc022820300a2017c033800b001a0e1404180290041003600280450046008402c805500fe080c028807d00be019c00580bb070a027c04180eb007600cc108800d00f61a2c77f400d801a26a46128d710bda17cc0168014801b194c00580bb020a3d744118c8d172a0924122841f08b600bc03a85f30ac626744cb89a1112e23f44a4800d0b9e193c26d80fa8017002c01b800500be027c0078011000201ec0448043004e011432d80550ac622544cb8013100100de0308020801f008400580610042019c005800500be0144101807f008a0154064800e8053057c007c07b0002003c77f4017813a225a007c87916d5002e002800b000a01fc02f800f004e17cc0288011000202cc021802a801f005c031800500be027c033820300fe014401180210052003c01080050046080c0338063002e00a4365805f013e01fc028807d0af6041402c8055187638ec16c881f00e208443b3804716d626744cf899713462544474893112ce21ec01b807b01661dbc1e08249048a244c4af88cd114a00f404181e70d0e0ccc6a187c7060e0c24006871317b211b44e780f4807b1a7c11e86d4806f207c3b38823083e1a7c380866b172a03dc039802e8053017c04f807f00a201f42bd80450d9e00a44d589a9136223a4612887b080203346f8880100ea06d433e88db11420ccc19d8cc306120e2a014c0450d9e020c329805f013e01fc028807d0136041402c8055187638ec41182d9103e01e40388211083e1d9c00186a116d60394014899d132e24c447e802f0be6158c64888970b5a02b42db8206805f053418f8037008201ac7c383df00de05dc00a8097021e0444017401780c6001402f809f00ce080c03f8051004601f4010805900aa005c0228085001f26a4612808100da20046b8821100f61cc42f9866b0ef2014c01e800e810b011402a805900c6019c101807f00be26546358e3b0ece107c0528211008e425c0418d29073e021a023c731000219ac68e8046802f194c00b89ab135226c46898c2510f6187c03a80db049210bc3ba82c92201005e329809b020a30ec16c8079002e091484b8b6b029623644ce89a303d2078417b8d1310f6025423484b10652055400685670bfe42e203cc73d0e7e1cc4082809b1eba207c00b815504921d9c05580750132268c2a7887b0c5901d620080cd1be2031a039c5f30ac623f41de81870ba1002600480c0807f002401f401d80120072003c009000d01b600480a080d700244f8406780123e2a031c00900c5017e004805e80cb372c67989a9059e472a01bc1250e9201ca007c00f0ef219ac0168101011a00dc0fb81230266036436380c280a71cc4079804d8cd61de4023c6e302e900d6004803480870024182804c8083046c6fb806c802b032c09981190029003e016800e807b1f3c19384b9198900be020864080130024010402580323a2200fc371007a39cc35280fd01a900260048013800a002a004c0090eae014a006c30703d9002601280090112003400280230422007c0228013002205440008e230086020a009c005003e01140128009011200341088023017e020c03880250176008c3298211004e216c65d80bd16fe2dc46a9816f00aa021c2b1825d01da004a00fc0090fbe003442d8c110f0203fc00f8641028214f40b0401f8fbe216c6158c110f1a3252006d15d001304d4006802500121f34016814d000a01440118211008e0154213830500ca414c32980450dd6047a004c025000a0144006821107d2109c182807f004601f42bd805900aa019471d810b135626a402588e911f2024c0938009008e414c0a981310ca6195c022806700e20c846784009804a014410883e9022a00bc04b81330b2e044432086c7018a065458b8008801f043c068400d826a00347bc814d005a15643e88025000a0144011800f172a0a444d4874700ea243c6a78e2100e213645ac85d5024e1bc2007c025001a3de4002802300a201f4016814d03661f542ac87d10af6000403d80b3199e01c400780450006372c76289ab13520c244a8896517a61c44387808304de138411081d704e207644898d82801f00940068f79000a1564028802d0166333c038814d01ce007c3e687d1045e03c4371813b0d820f448b08828801b04d40028023004a014402a8059001a02442b1800f1352))) (q (q (ReplayFast.packedGroup 4 0x2e00b8007800a00d4108806300fe014410180030116014c86440038006021c00680208007008401a803b000a000c0088001004e011403d807f0be6004c3ff899f12ce2ebc4d08949132e23f44ce8d130046196c003807100aa016401f802b0b6e1374270830d061e012c16d805107e6020c36790f4800f00d401d8005000600440008027008a01ec03f85f300261ffc4cf8967175e265c47e80230cb60074108805500b200fc2b18c9106ae13843f6812f02621db405a4003804200d40028003000e080c0128001138601fa003c0210016001c37784a90066007a012c0c9000d002e01080050422001c06480468007001410180070192000a003c021000a00d401d8055040600f43178563005a0edc03380450046194c2bd800700f6000400180411b963b142fd85f9135626a44a88c2512ca269c02787110e1e016c45d88d3037e138448c806500921b3c0058686800f002400280350046080c0418055005201fc2f9808700ba001c01c876707ce015a003c005010600a4011803100ba00e401b8025000d0176002803b00ce080c1b8801b00e2029467f8d1507e900f6010802d002e021a016c005007600d41088203084e0fac03380450046194c03f80210012020c367818d042600b40258241224a06ac1c88909120e10344a88c250ea2) (ReplayFast.packedGroup 2 0x1c00880b3000201ec013800300fe004c00785f3133a2544006800b000a00d40188023005e010c00d803703b2050c3658d76801b001401a8007004e01fc2f98013002202cc0008003002a002e05c802a800f00d400280510406000c03f8063001617cc313800700e24374398804d0001001e00380190005)) (q (ReplayFast.packedGroup 1 0x4059800b003a01fc00980710be6374c4cb89a311fa21ec0048083028e00ac01f830f061a137c27082db01a616140ff83ff03521032005c035000a) (ReplayFast.packedGroup 0 0x10800300c2021c002803b006a001c013801100f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453679 : (runProg 6 (evenMask 217) (s2453679,get4 s2453679 0) p2453679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h96 h100 h107 h112 h120 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2453679 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3180 u58 58) u61 61),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z889,Z3944,Z889,Z889⟩,Z1499,Z2345⟩,⟨⟨(R u71 Z302 71),Z3353,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,(R Z4022 u107 107),Z1032,Z1032⟩,(R u65 Z1679 65),(R Z2562 u58 58)⟩,⟨⟨(R Z522 u107 107),Z3611,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1216,(R Z4123 u107 107),Z1216,Z1216⟩,(R Z1904 u69 69),Z2700⟩,⟨⟨(R u7 Z694 7),Z3841,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1384,Z2124,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3233 u59 59) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z926,(R Z3964 u112 112),Z926,Z926⟩,(R u32 Z1535 32),(R Z2381 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3417,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4041,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1725,Z2600⟩,⟨⟨(R Z577 u108 108),Z3670,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1257 121),(R Z4141 u112 112),(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1950 70),Z2739⟩,⟨⟨(R u71 Z732 71),Z3878,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1410,(R u44 Z2175 44),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3263 u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z953,Z3982,Z953,Z953⟩,Z1572,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R u65 Z412 65),Z3505,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1103 70),Z4061,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1826 100),Z2642⟩,⟨⟨Z616,Z3756,Z616,Z616⟩,⟨Z1309,Z4161,Z1309,Z1309⟩,(R u71 Z1997 71),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z811 1),Z3905,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1451 u61 61),(R u44 Z2242 44),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3313 u96 96) u112 112),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z989,Z4002,Z989,Z989⟩,(R u32 Z1609 32),(R u57 Z2505 57)⟩,⟨⟨Z463,Z3550,Z463,Z463⟩,⟨(R u71 Z1146 71),(R Z4082 u112 112),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1869,(R u120 Z2678 120)⟩,⟨⟨(R u6 Z651 6),Z3794,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1365,(R u57 Z2074 57),Z2796⟩,⟨⟨Z854,Z3925,Z854,Z854⟩,(R Z1478 u125 125),Z2320,(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3184 u58 58),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z3948,Z896,Z896⟩,Z1513,Z2360⟩,⟨⟨(R u71 Z310 71),Z3376,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z4026,Z1039,Z1039⟩,(R u65 Z1685 65),(R Z2567 u58 58)⟩,⟨⟨Z527,Z3616,Z527,Z527⟩,⟨(R u57 Z1226 57),(R Z4127 u107 107),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1915 6),Z2707⟩,⟨⟨(R u7 Z701 7),Z3860,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1388 32),Z2135,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3243,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z933,Z3968,Z933,Z933⟩,(R u32 Z1539 32),Z2388⟩,⟨⟨(R u1 Z379 1),Z3441,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4046,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1733 100),(R Z2615 u59 59)⟩,⟨⟨Z584,Z3701,Z584,Z584⟩,⟨Z1263,(R Z4146 u112 112),Z1263,Z1263⟩,(R u7 Z1962 7),(R Z2748 u125 125)⟩,⟨⟨(R u32 Z755 32),Z3882,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1417,Z2183,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u32 Z3268 32),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z972,Z3986,Z972,Z972⟩,Z1578,Z2439⟩,⟨⟨Z431,Z3515,Z431,Z431⟩,⟨(R u7 Z1116 7),(R Z4067 u107 107),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1837 100),Z2646⟩,⟨⟨Z625,Z3762,Z625,Z625⟩,(R Z1319 u122 122),(R u71 Z2003 71),(R u120 Z2782 120)⟩,⟨⟨(R u65 Z826 65),Z3909,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1455,Z2283,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3320,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z4006,Z1001,Z1001⟩,(R u32 Z1613 32),(R u121 Z2523 121)⟩,⟨⟨Z472,Z3566,Z472,Z472⟩,⟨(R u71 Z1153 71),Z4087,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,Z2682⟩,⟨⟨(R u70 Z667 70),Z3810,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1371,(R u57 Z2081 57),Z2817⟩,⟨⟨Z863,Z3929,Z863,Z863⟩,(R u32 Z1482 32),(R Z2327 u125 125),(R (R Z3074 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3205 u122 122) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3952,Z902,Z902⟩,Z1525,Z2365⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3384,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z4031,Z1048,Z1048⟩,Z1701,Z2583⟩,⟨⟨(R u44 Z543 44),Z3625,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1234 57),(R Z4132 u112 112),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1935 70),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3864,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1392 32),Z2161,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3254,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z942,Z3974,Z942,Z942⟩,(R u32 Z1544 32),Z2396⟩,⟨⟨(R u65 Z396 65),Z3469,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4052,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,(R Z2620 u59 59)⟩,⟨⟨Z599,Z3719,Z599,Z599⟩,⟨Z1286,Z4151,Z1286,Z1286⟩,(R u7 Z1974 7),Z2753⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3886,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1424 u96 96),(R u44 Z2226 44),(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3276,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z977,Z3994,Z977,Z977⟩,(R Z1583 u96 96),Z2488⟩,⟨⟨Z442,Z3522,Z442,Z442⟩,⟨(R u7 Z1124 7),Z4071,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R u100 Z1847 100) u108 108),Z2656⟩,⟨⟨Z633,Z3778,Z633,Z633⟩,(R Z1344 u59 59),(R (R Z2034 u36 36) u56 56),Z2786⟩,⟨⟨(R u65 Z834 65),Z3917,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1460,(R Z2299 u61 61),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3327,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1013,Z4012,Z1013,Z1013⟩,(R u1 Z1649 1),(R u121 Z2531 121)⟩,⟨⟨Z490,Z3574,Z490,Z490⟩,⟨Z1163,Z4114,Z1163,Z1163⟩,Z1886,(R u120 Z2686 120)⟩,⟨⟨(R u70 Z674 70),Z3823,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1375,(R u121 Z2098 121),Z2821⟩,⟨⟨Z873,Z3935,Z873,Z873⟩,Z1488,Z2331,(R (R Z3099 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3209 u122 122) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,(R Z3960 u107 107),Z916,Z916⟩,(R Z1530 u96 96),(R Z2377 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3390,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z4037,Z1057,Z1057⟩,(R u100 Z1720 100),(R Z2591 u122 122)⟩,⟨⟨Z561,Z3641,Z561,Z561⟩,⟨(R u121 Z1249 121),Z4137,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1944 70),Z2730⟩,⟨⟨(R u71 Z726 71),Z3874,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1403,(R (R Z2167 u108 108) u122 122),Z2858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3258 u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z949,Z3978,Z949,Z949⟩,Z1552,Z2404⟩,⟨⟨(R u65 Z405 65),Z3491,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4056,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1775 100),Z2636⟩,⟨⟨Z609,Z3737,Z609,Z609⟩,⟨(R Z1294 u58 58),Z4156,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1988 71),Z2761⟩,⟨⟨(R u1 Z802 1),Z3901,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1429,(R u44 Z2233 44),(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3291,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z983,Z3998,Z983,Z983⟩,(R u32 Z1589 32),(R u57 Z2497 57)⟩,⟨⟨Z454,Z3545,Z454,Z454⟩,⟨(R u7 Z1130 7),Z4076,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,(R u120 Z2674 120)⟩,⟨⟨(R u6 Z642 6),Z3786,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1348 u59 59),Z2064,(R u120 Z2791 120)⟩,⟨⟨Z845,Z3921,Z845,Z845⟩,Z1468,Z2304,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3335,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z4016,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1670 65),Z2545⟩,⟨⟨Z501,Z3591,Z501,Z501⟩,⟨(R u120 Z1193 120),Z4118,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1895,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z682,Z3835,Z682,Z682⟩,Z1379,(R Z2112 u107 107),(R u120 Z2833 120)⟩,⟨⟨Z880,Z3939,Z880,Z880⟩,(R u32 Z1493 32),Z2337,(R (R Z3104 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3181 u58 58) u61 61),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z892,Z3945,Z892,Z892⟩,Z1500,Z2346⟩,⟨⟨(R u71 Z303 71),Z3372,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z4023,Z1034,Z1034⟩,(R u65 Z1681 65),(R Z2563 u58 58)⟩,⟨⟨(R Z524 u107 107),Z3613,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u57 Z1220 57),(R (R Z4124 u107 107) u112 112),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1905,Z2703⟩,⟨⟨(R u7 Z695 7),Z3854,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1385,Z2126,(R u120 Z2838 120)⟩⟩,⟨⟨⟨Z35,(R (R Z3234 u59 59) u61 61),Z35,Z35⟩,⟨Z928,Z3965,Z928,Z928⟩,(R u32 Z1536 32),Z2382⟩,⟨⟨(R u1 Z370 1),Z3418,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4042,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1727,Z2606⟩,⟨⟨(R Z578 u108 108),Z3689,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1258 121),(R Z4142 u112 112),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1951 70),Z2742⟩,⟨⟨Z735,Z3879,Z735,Z735⟩,Z1411,(R u44 Z2177 44),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3264,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z955,Z3983,Z955,Z955⟩,Z1573,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z417,Z3509,Z417,Z417⟩,⟨Z1105,Z4062,Z1105,Z1105⟩,(R u100 Z1828 100),Z2643⟩,⟨⟨Z618,Z3757,Z618,Z618⟩,⟨Z1312,Z4165,Z1312,Z1312⟩,(R u71 Z1999 71),(R Z2777 u56 56)⟩,⟨⟨Z814,Z3906,Z814,Z814⟩,(R Z1452 u61 61),Z2276,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3317,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,Z4003,Z998,Z998⟩,(R u32 Z1610 32),(R u121 Z2516 121)⟩,⟨⟨Z466,Z3555,Z466,Z466⟩,⟨(R u71 Z1148 71),Z4083,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1874 u5 5),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u6 Z653 6),Z3801,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1366,(R u57 Z2076 57),Z2797⟩,⟨⟨Z856,Z3926,Z856,Z856⟩,(R Z1479 u125 125),(R Z2323 u125 125),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3198,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z3949,Z897,Z897⟩,Z1514,Z2361⟩,⟨⟨(R u71 Z311 71),Z3378,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4027,Z1041,Z1041⟩,Z1687,Z2570⟩,⟨⟨Z528,Z3617,Z528,Z528⟩,⟨(R u57 Z1229 57),(R Z4129 u107 107),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1923 6),Z2710⟩,⟨⟨(R u7 Z703 7),Z3861,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1389,(R Z2142 u58 58),Z2843⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3244,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z935,Z3969,Z935,Z935⟩,(R u32 Z1540 32),Z2390⟩,⟨⟨(R u1 Z383 1),Z3443,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),Z4047,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,(R Z2616 u59 59)⟩,⟨⟨Z587,Z3710,Z587,Z587⟩,⟨Z1269,Z4147,Z1269,Z1269⟩,(R u7 Z1967 7),(R Z2750 u125 125)⟩,⟨⟨(R u32 Z758 32),Z3883,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1421,Z2185,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3270,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z973,Z3987,Z973,Z973⟩,Z1579,(R u44 Z2442 44)⟩,⟨⟨Z433,Z3517,Z433,Z433⟩,⟨(R u7 Z1118 7),Z4068,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1838 100),Z2647⟩,⟨⟨(R Z627 u69 69),Z3763,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1320 u122 122),(R u71 Z2004 71),(R u120 Z2783 120)⟩,⟨⟨(R u65 Z828 65),Z3910,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1456,Z2285,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3321,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z4009,Z1002,Z1002⟩,Z1640,(R u121 Z2525 121)⟩,⟨⟨Z473,Z3568,Z473,Z473⟩,⟨(R u71 Z1155 71),Z4088,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,(R u100 Z2683 100)⟩,⟨⟨(R u70 Z668 70),Z3811,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1372,(R u57 Z2083 57),Z2818⟩,⟨⟨Z866,Z3930,Z866,Z866⟩,(R u32 Z1485 32),(R Z2328 u125 125),Z3085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3206 u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,Z3957,Z905,Z905⟩,Z1526,Z2372⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3385,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4032,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,Z2586⟩,⟨⟨Z555,Z3632,Z555,Z555⟩,⟨(R u57 Z1235 57),Z4133,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1938 70),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3866,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1393 32),(R (R Z2164 u108 108) u122 122),Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3255,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z945,Z3975,Z945,Z945⟩,Z1547,Z2398⟩,⟨⟨(R u65 Z399 65),Z3472,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),(R Z4053 u107 107),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,Z2624⟩,⟨⟨(R Z601 u5 5),Z3721,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1291 u58 58),Z4152,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1976 7),Z2758⟩,⟨⟨Z792,Z3895,Z792,Z792⟩,(R Z1426 u96 96),(R u44 Z2227 44),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u32 Z3277 32),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z978,(R Z3995 u107 107),Z978,Z978⟩,(R Z1584 u96 96),(R u57 Z2490 57)⟩,⟨⟨Z443,Z3524,Z443,Z443⟩,⟨(R u7 Z1126 7),Z4072,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R u100 Z1849 100) u108 108),Z2662⟩,⟨⟨(R u6 Z635 6),Z3780,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1345 u59 59),(R u100 Z2038 100),Z2787⟩,⟨⟨(R u65 Z835 65),Z3918,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1462,(R Z2300 u61 61),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3328,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1017,Z4013,Z1017,Z1017⟩,(R u1 Z1655 1),(R u121 Z2532 121)⟩,⟨⟨Z493,Z3575,Z493,Z493⟩,⟨(R u32 Z1168 32),(R Z4115 u112 112),(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1889,(R u100 Z2687 100)⟩,⟨⟨(R u70 Z676 70),Z3824,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1376 32),(R u121 Z2100 121),Z2823⟩,⟨⟨Z875,Z3936,Z875,Z875⟩,Z1490,Z2332,(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,Z3961,Z919,Z919⟩,(R Z1531 u96 96),(R Z2378 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3412,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1060 6),(R Z4038 u107 107),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1721 100),(R Z2592 u122 122)⟩,⟨⟨Z567,Z3645,Z567,Z567⟩,⟨(R u121 Z1251 121),Z4138,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1946 70),Z2733⟩,⟨⟨(R u71 Z727 71),Z3875,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1404,(R Z2168 u122 122),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3259 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z3979,Z950,Z950⟩,Z1553,Z2422⟩,⟨⟨(R u65 Z408 65),Z3495,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z4057,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1778 100),Z2637⟩,⟨⟨Z610,Z3739,Z610,Z610⟩,⟨(R Z1295 u58 58),Z4157,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1991 71),Z2762⟩,⟨⟨(R u1 Z804 1),Z3902,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1436,(R u44 Z2235 44),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z3292 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z985,(R Z3999 u112 112),Z985,Z985⟩,(R u32 Z1593 32),(R u57 Z2499 57)⟩,⟨⟨Z457,Z3546,Z457,Z457⟩,⟨(R u71 Z1139 71),Z4079,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1857,Z2675⟩,⟨⟨(R u6 Z647 6),Z3787,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1350,(R u57 Z2067 57),(R u120 Z2792 120)⟩,⟨⟨Z847,Z3922,Z847,Z847⟩,Z1471,Z2306,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3339,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1027 u5 5),Z4017,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1673 65),Z2548⟩,⟨⟨Z503,Z3593,Z503,Z503⟩,⟨(R u120 Z1196 120),Z4120,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1900 u69 69),(R u120 Z2691 120)⟩,⟨⟨Z686,Z3837,Z686,Z686⟩,(R u32 Z1380 32),Z2117,(R u120 Z2834 120)⟩,⟨⟨Z882,Z3941,Z882,Z882⟩,(R u32 Z1494 32),Z2339,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3182 u61 61),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z894,Z3946,Z894,Z894⟩,Z1506,Z2348⟩,⟨⟨(R u71 Z308 71),Z3373,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,(R Z4024 u112 112),Z1035,Z1035⟩,(R u65 Z1682 65),(R Z2565 u58 58)⟩,⟨⟨(R Z525 u107 107),Z3614,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u57 Z1223 57),(R Z4125 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1909 6),Z2704⟩,⟨⟨(R u7 Z697 7),Z3858,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1386 32),(R u44 Z2128 44),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3236 u59 59),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z929,Z3966,Z929,Z929⟩,(R u32 Z1537 32),Z2383⟩,⟨⟨(R u1 Z373 1),Z3425,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4043,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1730 100),Z2607⟩,⟨⟨(R Z579 u108 108),Z3690,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1260 121),(R Z4144 u112 112),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1952,Z2745⟩,⟨⟨Z739,Z3880,Z739,Z739⟩,Z1415,(R u44 Z2179 44),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3265,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z962,Z3984,Z962,Z962⟩,Z1575,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z421,Z3510,Z421,Z421⟩,⟨Z1110,Z4063,Z1110,Z1110⟩,(R u100 Z1829 100),Z2644⟩,⟨⟨Z619,Z3758,Z619,Z619⟩,⟨(R Z1317 u122 122),Z4166,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2000 71),(R u120 Z2780 120)⟩,⟨⟨(R u65 Z821 65),Z3907,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1453 u61 61),Z2280,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3318,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z999,Z4004,Z999,Z999⟩,(R u32 Z1611 32),(R u121 Z2519 121)⟩,⟨⟨Z468,Z3563,Z468,Z468⟩,⟨(R u71 Z1150 71),Z4084,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1875 u5 5),(R u120 Z2680 120)⟩,⟨⟨(R u70 Z661 70),Z3803,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1369,(R u57 Z2078 57),Z2804⟩,⟨⟨Z858,Z3927,Z858,Z858⟩,(R Z1480 u125 125),(R Z2325 u125 125),(R Z3050 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3199,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3950,Z898,Z898⟩,Z1516,Z2362⟩,⟨⟨(R u71 Z312 71),Z3380,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4029,Z1043,Z1043⟩,Z1693,Z2573⟩,⟨⟨(R u44 Z531 44),Z3619,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1231 57),(R Z4130 u107 107),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1924 6),Z2713⟩,⟨⟨(R u7 Z706 7),Z3862,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1390,Z2148,Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3246,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,Z3970,Z937,Z937⟩,(R u32 Z1541 32),Z2392⟩,⟨⟨(R u1 Z385 1),Z3445,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1079,Z4048,Z1079,Z1079⟩,Z1744,(R Z2618 u59 59)⟩,⟨⟨Z590,Z3716,Z590,Z590⟩,⟨Z1271,Z4148,Z1271,Z1271⟩,(R u7 Z1968 7),(R Z2751 u125 125)⟩,⟨⟨Z761,Z3884,Z761,Z761⟩,(R Z1422 u96 96),(R Z2196 u59 59),(R u120 Z2899 120)⟩⟩,⟨⟨⟨Z188,(R u32 Z3271 32),Z188,Z188⟩,⟨Z975,Z3988,Z975,Z975⟩,(R Z1581 u96 96),(R u44 Z2447 44)⟩,⟨⟨Z437,Z3519,Z437,Z437⟩,⟨(R u7 Z1120 7),(R Z4069 u112 112),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1841 100),Z2649⟩,⟨⟨(R Z628 u69 69),Z3775,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1321 u122 122),Z2005,Z2784⟩,⟨⟨(R u65 Z830 65),Z3911,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1457,Z2294,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3323,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z4010,Z1003,Z1003⟩,(R u1 Z1644 1),(R u121 Z2528 121)⟩,⟨⟨Z474,Z3570,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4089,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,(R u120 Z2684 120)⟩,⟨⟨(R u70 Z670 70),Z3816,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1373,Z2086,Z2819⟩,⟨⟨Z868,Z3933,Z868,Z868⟩,Z1486,Z2329,Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3207 u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z3958,Z907,Z907⟩,(R Z1528 u96 96),Z2374⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3386,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4033,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1715 u36 36),(R Z2588 u122 122)⟩,⟨⟨Z556,Z3633,Z556,Z556⟩,⟨Z1237,Z4134,Z1237,Z1237⟩,(R u70 Z1940 70),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3868,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1394 32),(R Z2165 u108 108),Z2849⟩⟩,⟨⟨⟨Z88,Z3256,Z88,Z88⟩,⟨Z947,Z3976,Z947,Z947⟩,Z1549,Z2399⟩,⟨⟨(R u65 Z402 65),Z3481,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4054,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1768 u36 36),Z2632⟩,⟨⟨(R Z602 u5 5),Z3733,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1292 u58 58),Z4153,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1977 7),Z2759⟩,⟨⟨(R u1 Z795 1),Z3897,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1427 u96 96),(R u44 Z2229 44),(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u32 Z3280 32),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,(R Z3996 u107 107),Z979,Z979⟩,(R Z1585 u96 96),(R u57 Z2493 57)⟩,⟨⟨Z450,Z3525,Z450,Z450⟩,⟨(R u7 Z1127 7),Z4074,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R u100 Z1850 100) u108 108),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨(R u6 Z638 6),Z3783,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1346 u59 59),(R u120 (R u100 Z2043 100) 120),Z2788⟩,⟨⟨(R u65 Z837 65),(R Z3919 u107 107),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1465,(R Z2302 u61 61),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3331,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z4014,Z1019,Z1019⟩,(R u1 Z1659 1),Z2537⟩,⟨⟨Z495,Z3579,Z495,Z495⟩,⟨(R u32 Z1174 32),Z4116,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1890,Z2688⟩,⟨⟨(R u70 Z677 70),Z3830,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1377,(R u121 Z2107 121),Z2824⟩,⟨⟨Z876,Z3937,Z876,Z876⟩,Z1491,Z2333,(R (R Z3101 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3231,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z3962,Z921,Z921⟩,(R Z1533 u96 96),(R Z2379 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3413,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1063 6),Z4039,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1722 100),(R Z2593 u122 122)⟩,⟨⟨(R Z575 u108 108),Z3661,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 Z1252 121),Z4139,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1947 70),Z2736⟩,⟨⟨(R u71 Z729 71),Z3876,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1405,(R (R Z2169 u108 108) u122 122),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3260 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3980,Z951,Z951⟩,Z1560,Z2424⟩,⟨⟨(R u65 Z409 65),Z3498,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1100 70),Z4058,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,Z2639⟩,⟨⟨Z612,Z3741,Z612,Z612⟩,⟨Z1300,Z4159,Z1300,Z1300⟩,(R u71 Z1993 71),Z2770⟩,⟨⟨(R u1 Z806 1),Z3903,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1440,(R u44 Z2236 44),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z3295 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,(R Z4000 u112 112),Z986,Z986⟩,(R u32 Z1596 32),(R u57 Z2502 57)⟩,⟨⟨Z459,Z3547,Z459,Z459⟩,⟨(R u71 Z1142 71),(R Z4080 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1860,(R u100 Z2676 100)⟩,⟨⟨(R u6 Z648 6),Z3789,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1354,(R u57 Z2070 57),(R u120 Z2793 120)⟩,⟨⟨Z849,(R Z3923 u112 112),Z849,Z849⟩,(R Z1476 u125 125),Z2311,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3341,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1028 u5 5),Z4018,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1675 65),Z2554⟩,⟨⟨Z506,Z3596,Z506,Z506⟩,⟨(R u120 Z1202 120),Z4121,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1901 u69 69),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u7 Z688 7),Z3839,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1381 32),(R u44 Z2121 44),(R u120 Z2835 120)⟩,⟨⟨Z884,Z3942,Z884,Z884⟩,(R u32 Z1496 32),Z2341,Z3178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3183 u58 58) u61 61),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z895,Z3947,Z895,Z895⟩,Z1512,Z2351⟩,⟨⟨(R u71 Z309 71),Z3375,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z4025,Z1037,Z1037⟩,(R u65 Z1684 65),(R Z2566 u58 58)⟩,⟨⟨(R Z526 u107 107),Z3615,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u57 Z1225 57),(R Z4126 u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1912 6),Z2706⟩,⟨⟨(R u7 Z700 7),Z3859,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1387 32),(R u44 Z2130 44),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z931,Z3967,Z931,Z931⟩,(R u32 Z1538 32),Z2385⟩,⟨⟨(R u1 Z377 1),Z3427,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z4045,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1731 100),Z2610⟩,⟨⟨Z580,Z3696,Z580,Z580⟩,⟨(R u121 Z1261 121),(R Z4145 u112 112),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1958,(R Z2747 u125 125)⟩,⟨⟨(R u32 Z749 32),Z3881,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1416,Z2181,(R u120 Z2893 120)⟩⟩,⟨⟨⟨Z141,Z3267,Z141,Z141⟩,⟨Z964,Z3985,Z964,Z964⟩,Z1576,(R u44 Z2436 44)⟩,⟨⟨Z424,Z3512,Z424,Z424⟩,⟨(R u7 Z1113 7),Z4066,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1832 100),Z2645⟩,⟨⟨Z622,Z3759,Z622,Z622⟩,⟨(R Z1318 u122 122),Z4167,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2002 71),(R u120 Z2781 120)⟩,⟨⟨(R u65 Z824 65),Z3908,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1454 u61 61),Z2281,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3319,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1000,Z4005,Z1000,Z1000⟩,(R u32 Z1612 32),(R u121 Z2522 121)⟩,⟨⟨Z469,Z3564,Z469,Z469⟩,⟨(R u71 Z1152 71),Z4085,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1876 u5 5),(R u100 Z2681 100)⟩,⟨⟨(R u70 Z664 70),Z3806,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1370,(R u57 Z2080 57),Z2806⟩,⟨⟨Z860,Z3928,Z860,Z860⟩,Z1481,(R Z2326 u125 125),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3200,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z3951,Z900,Z900⟩,Z1517,Z2363⟩,⟨⟨(R u71 Z313 71),Z3382,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z4030,Z1045,Z1045⟩,Z1699,Z2579⟩,⟨⟨(R u44 Z534 44),Z3620,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1232 57),(R Z4131 u107 107),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1925 6),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z714 71),Z3863,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1391,Z2150,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3247,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z939,Z3973,Z939,Z939⟩,(R u32 Z1543 32),Z2394⟩,⟨⟨(R u1 Z386 1),Z3446,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),Z4049,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,(R Z2619 u59 59)⟩,⟨⟨Z596,Z3718,Z596,Z596⟩,⟨Z1274,Z4150,Z1274,Z1274⟩,(R u7 Z1971 7),(R Z2752 u125 125)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3885,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1423 u96 96),(R u44 Z2224 44),(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u32 Z3274 32),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z976,Z3993,Z976,Z976⟩,(R Z1582 u96 96),Z2459⟩,⟨⟨Z440,Z3521,Z440,Z440⟩,⟨(R u7 Z1122 7),Z4070,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R u100 Z1846 100) u108 108),Z2651⟩,⟨⟨(R Z631 u69 69),Z3776,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1322,Z2011,Z2785⟩,⟨⟨(R u65 Z832 65),Z3912,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1459,(R Z2297 u61 61),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3325,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,Z4011,Z1004,Z1004⟩,(R u1 Z1647 1),(R u121 Z2529 121)⟩,⟨⟨Z484,Z3572,Z484,Z484⟩,⟨Z1158,(R Z4113 u107 107),Z1158,Z1158⟩,Z1884,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u70 Z673 70),Z3817,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1374,(R u121 Z2096 121),Z2820⟩,⟨⟨Z872,Z3934,Z872,Z872⟩,Z1487,Z2330,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3208 u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,(R Z3959 u107 107),Z913,Z913⟩,(R Z1529 u96 96),(R Z2376 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3388,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z4034,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1716 u36 36),(R Z2589 u122 122)⟩,⟨⟨Z559,Z3635,Z559,Z559⟩,⟨(R u121 Z1246 121),Z4135,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1941 70),Z2729⟩,⟨⟨(R u71 Z723 71),Z3873,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1395,(R (R Z2166 u108 108) u122 122),Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3257,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z948,Z3977,Z948,Z948⟩,Z1550,Z2401⟩,⟨⟨(R u65 Z403 65),Z3488,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),(R Z4055 u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1773 100),Z2633⟩,⟨⟨Z607,Z3735,Z607,Z607⟩,⟨(R Z1293 u58 58),Z4155,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1978 7),Z2760⟩,⟨⟨(R u1 Z798 1),Z3900,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1428,(R u44 Z2230 44),(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u32 Z3283 32),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z982,Z3997,Z982,Z982⟩,Z1586,(R u57 Z2496 57)⟩,⟨⟨Z451,Z3534,Z451,Z451⟩,⟨(R u7 Z1129 7),Z4075,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R u100 Z1851 100) u108 108),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R u6 Z641 6),Z3784,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1347 u59 59),(R u120 (R u100 Z2049 100) 120),(R u120 Z2790 120)⟩,⟨⟨Z840,(R Z3920 u107 107),Z840,Z840⟩,Z1466,Z2303,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3333,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1022,Z4015,Z1022,Z1022⟩,Z1661,Z2541⟩,⟨⟨Z496,Z3589,Z496,Z496⟩,⟨(R Z1186 u56 56),Z4117,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1892,(R u100 Z2689 100)⟩,⟨⟨(R u70 Z679 70),Z3833,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1378,(R u121 Z2109 121),(R Z2829 u56 56)⟩,⟨⟨Z878,Z3938,Z878,Z878⟩,(R u32 Z1492 32),Z2335,(R (R Z3102 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3232 u59 59) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,(R Z3963 u112 112),Z925,Z925⟩,Z1534,Z2380⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3415,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),(R Z4040 u112 112),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1724,Z2594⟩,⟨⟨(R Z576 u108 108),Z3663,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 Z1255 121),(R Z4140 u112 112),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1949 70),Z2738⟩,⟨⟨(R u71 Z730 71),Z3877,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1409,(R u44 Z2174 44),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3261 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3981,Z952,Z952⟩,Z1571,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨(R u65 Z411 65),Z3501,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),Z4060,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1798 u107 107),Z2641⟩,⟨⟨Z613,Z3746,Z613,Z613⟩,⟨Z1307,Z4160,Z1307,Z1307⟩,(R u71 Z1994 71),Z2771⟩,⟨⟨(R u1 Z809 1),Z3904,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1450 u61 61),(R u44 Z2239 44),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z3301 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z988,Z4001,Z988,Z988⟩,(R u32 Z1608 32),(R u57 Z2503 57)⟩,⟨⟨Z460,Z3548,Z460,Z460⟩,⟨(R u71 Z1144 71),Z4081,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1866,Z2677⟩,⟨⟨(R u6 Z650 6),Z3793,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1357,(R u57 Z2072 57),(R u120 Z2794 120)⟩,⟨⟨Z850,(R Z3924 u112 112),Z850,Z850⟩,(R Z1477 u125 125),Z2317,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3351,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1031,Z4021,Z1031,Z1031⟩,(R u65 Z1676 65),Z2560⟩,⟨⟨Z512,Z3603,Z512,Z512⟩,⟨(R Z1210 u96 96),Z4122,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R Z1903 u69 69),(R u100 Z2693 100)⟩,⟨⟨(R u7 Z691 7),Z3840,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1382 32),Z2122,(R u120 Z2836 120)⟩,⟨⟨Z886,Z3943,Z886,Z886⟩,(R u32 Z1497 32),Z2343,(R (R Z3179 u58 58) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453679 ok2453679)
