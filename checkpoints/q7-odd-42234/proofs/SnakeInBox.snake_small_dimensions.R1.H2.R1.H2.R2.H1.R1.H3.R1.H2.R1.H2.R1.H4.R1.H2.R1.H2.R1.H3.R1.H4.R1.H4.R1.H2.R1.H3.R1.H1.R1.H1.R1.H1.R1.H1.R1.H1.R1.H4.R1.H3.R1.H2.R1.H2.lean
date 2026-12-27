import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2156231 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2097340) (lf 286739) (lf 286739)) (node (lf 29140078338083) (lf 136349643374616) (lf 29140078338083) (lf 29140078338083)) (lf 35738221944865) (lf 53332690001999)) (node (node (lf 647215) (lf 3244303) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 139652204838996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412670172896167501956) (lf 1859747)) (node (node (lf 5838725143) (lf 3211615) (lf 5838725143) (lf 5838725143)) (lf 132503030849705) (lf 14698537163) (lf 9150634525732254580904)) (node (node (lf 10537361557) (lf 12080701492) (lf 10537361557) (lf 10537361557)) (lf 855787295844221082) (lf 6174711828) (lf 140203773452495))) (node (node (node (lf 172037) (lf 1153061708850118878) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 105565196386356) (lf 125905692598437) (lf 125905692598437)) (lf 106115557105825) (lf 123710025162911)) (node (node (lf 663569) (lf 3211553) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 131956428636256) (lf 4094042157) (lf 4094042157)) (lf 127007083520195) (lf 1062977070778040484)) (node (node (lf 17593863929864) (lf 3277179) (lf 17593863929864) (lf 17593863929864)) (lf 4026966036) (lf 15906513101) (lf 129757540335786)) (node (node (lf 10805829783) (lf 15435874311) (lf 10805829783) (lf 10805829783)) (lf 106115557187741) (lf 122610110881991) (lf 141303419363561))) (node (node (node (lf 1122313) (lf 17249018081) (lf 1122313) (lf 1122313)) (node (lf 6912598055) (lf 123157785346106) (lf 6912598055) (lf 6912598055)) (lf 13356277955) (lf 1843297)) (node (node (lf 1220629) (lf 3211569) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 43985364631560) (lf 135805324288167)) (node (node (lf 7969822186296669536392) (lf 12080685108) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 507942) (lf 14966972619) (lf 16175177957)) (node (node (lf 53328528777241) (lf 12885426193) (lf 53328528777241) (lf 53328528777241)) (lf 4362592315) (lf 123709622509769) (lf 2023651))) (node (node (node (lf 9887797121271134814212) (lf 3326211) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26391030841352) (lf 116561655005256) (lf 26391030841352) (lf 26391030841352)) (lf 97926090784102505085681668) (lf 141302345441441)) (node (node (lf 117110136283283) (lf 3227975) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 8560262142083443769540) (lf 136904835915977)) (node (node (lf 120407194820755) (lf 15301910628) (lf 120407194820755) (lf 120407194820755)) (lf 1116998273120764056) (lf 101553901350691461298487312) (lf 13503584177088541343790)) (node (node (lf 2617548835) (lf 16107044881) (lf 2617548835) (lf 2617548835)) (lf 106115691405471) (lf 9150593986187843240136) (lf 136905775456441)))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 105564391079976) (lf 55528357437477) (lf 55528357437477)) (lf 35738289045536) (lf 69825498701855)) (node (node (lf 1695889) (lf 3178773) (lf 1695889) (lf 1695889)) (node (lf 1342097980676988962) (lf 126458199326806) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 47834058006599) (lf 7248584740)) (node (node (lf 118208171548823) (lf 3178861) (lf 118208171548823) (lf 118208171548823)) (lf 7084346957107568115856) (lf 5167996997) (lf 16040960203)) (node (node (lf 12684861589) (lf 12886007872) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 14497259716) (lf 62129856946257))) (node (node (node (lf 1220741) (lf 1148553160883421374) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 14631206964) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197695649) (lf 140202699612375)) (node (node (lf 1712273) (lf 3178789) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 131956697071716) (lf 7315365933) (lf 7315365933)) (lf 127007486173379) (lf 1892455)) (node (node (lf 101715631349911) (lf 1105925) (lf 101715631349911) (lf 101715631349911)) (lf 101716973740181) (lf 5436465223) (lf 62129722662957)) (node (node (lf 12819095707) (lf 16643981319) (lf 12819095707) (lf 12819095707)) (lf 12685107381) (lf 122609976533143) (lf 132507057856721))) (node (node (node (lf 79791760605864921497911300) (lf 17248821441) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338443943) (lf 136351925076026) (lf 127005338443943) (lf 127005338443943)) (lf 15235342531) (lf 53332555735073)) (node (node (lf 46732801122323) (lf 3326257) (lf 46732801122323) (lf 46732801122323)) (lf 7449485359) (lf 110514274869385) (lf 9076870068535266394278)) (node (node (lf 32437673631771) (lf 12885991488) (lf 32437673631771) (lf 32437673631771)) (lf 106115288703145) (lf 16040845519) (lf 16175177901)) (node (node (lf 87046200935750735069642768) (lf 14227767313) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4362592303) (lf 119311441666201) (lf 17114800375))) (node (node (node (lf 1286277) (lf 3227913) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 125357748158536) (lf 128104447402149) (lf 128104447402149)) (lf 125907571876035) (lf 1153045214564909216)) (node (node (lf 117110136348821) (lf 3244363) (lf 117110136348821) (lf 117110136348821)) (lf 35737416622121) (lf 8560262142083443769480) (lf 132506789388489)) (node (node (lf 981871590655615122) (lf 16107217008) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638710399003) (lf 123709085556937) (lf 16175194319)) (node (node (lf 11476967587) (lf 17046683665) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 122610245001371) (lf 141303956054201)))) (node (node (node (node (lf 1335431) (lf 69826438225983) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 14631108648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691421857) (lf 12913288357932668928030)) (node (node (lf 1433759) (lf 3211543) (lf 1433759) (lf 1433759)) (node (lf 11745452195) (lf 15034171488) (lf 11745452195) (lf 11745452195)) (lf 56630151012419) (lf 130307766132963)) (node (node (lf 963857191810515078) (lf 3285391) (lf 963857191810515078) (lf 963857191810515078)) (lf 12148170915) (lf 6241755205) (lf 15906463915)) (node (node (lf 2214846487) (lf 14228185172) (lf 2214846487) (lf 2214846487)) (lf 33539064504365) (lf 14295793812) (lf 62129789829200))) (node (node (node (lf 73735) (lf 17249067201) (lf 73735) (lf 73735)) (node (lf 2751782947) (lf 131953475846196) (lf 2751782947) (lf 2751782947)) (lf 9445602264933595545760) (lf 140202699579599)) (node (node (lf 14295127719955) (lf 3162407) (lf 14295127719955) (lf 14295127719955)) (node (lf 15906218155) (lf 136354877866086) (lf 15906218155) (lf 15906218155)) (lf 8486430125394151096454) (lf 6912786470)) (node (node (lf 119307817394325) (lf 1187845) (lf 119307817394325) (lf 119307817394325)) (lf 103916265447573) (lf 6375989319) (lf 1974509)) (node (node (lf 14966841503) (lf 10200743953) (lf 14966841503) (lf 14966841503)) (lf 106115557138589) (lf 1108007568621101206) (lf 141303419314385))) (node (node (node (lf 7379454313395251101828) (lf 9482770504547611443392) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035923583015338118) (lf 117660629778496) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55530236715075) (lf 53332622835744)) (node (node (lf 46732801187861) (lf 3350935) (lf 46732801187861) (lf 46732801187861)) (lf 11879702699) (lf 119310502125705) (lf 9076870067985174806694)) (node (node (lf 1270046982769180699) (lf 14228168788) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 136901614280873) (lf 62127843434569) (lf 69826572574823)) (node (node (lf 106113677893785) (lf 1785873) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956063) (lf 123709622493337) (lf 17114783959))) (node (node (node (lf 1679517) (lf 3178765) (lf 1679517) (lf 1679517)) (node (lf 97318121808009) (lf 139651399532616) (lf 97318121808009) (lf 97318121808009)) (lf 117111747322053) (lf 15504023779)) (node (node (lf 1237015) (lf 3211601) (lf 1237015) (lf 1237015)) (lf 62125695672361) (lf 181424653697099) (lf 128108474212521)) (node (node (lf 4093878299) (lf 17046741118) (lf 4093878299) (lf 4093878299)) (lf 279256166205571098) (lf 8265082710607389065360) (lf 132507192058031)) (node (node (lf 12013854883) (lf 102264782405656) (lf 12013854883) (lf 12013854883)) (lf 1144019871287689374) (lf 14698496154) (lf 1153058410315055288)))) (node (node (node (node (lf 1597603) (lf 141304358953151) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 131952670539816) (lf 99517413499043) (lf 99517413499043)) (lf 106115691323553) (lf 140202833862875)) (node (node (lf 1187857) (lf 3195163) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 16644784248) (lf 1417261) (lf 1417261)) (lf 98531217785703672605851654) (lf 130307766132901)) (node (node (lf 18143619751945) (lf 3162491) (lf 18143619751945) (lf 18143619751945)) (lf 837768498751226002) (lf 14027432139) (lf 15235375275)) (node (node (lf 6375596055) (lf 15033171975) (lf 6375596055) (lf 6375596055)) (lf 11658630518499585654812) (lf 6308945990) (lf 62129789599792))) (node (node (node (lf 1122439) (lf 141304358904033) (lf 1122439) (lf 1122439)) (node (lf 6912548903) (lf 109963645616186) (lf 6912548903) (lf 6912548903)) (lf 1597507) (lf 9371954918371161194654)) (node (node (lf 10403111059) (lf 3162411) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 139654620758136) (lf 12684992677) (lf 12684992677)) (lf 44535120437257) (lf 135805726957799)) (node (node (lf 101715631349897) (lf 10201636888) (lf 101715631349897) (lf 101715631349897)) (lf 828761849185206420) (lf 14027448519) (lf 15906676941)) (node (node (lf 35736342749209) (lf 12080021521) (lf 35736342749209) (lf 35736342749209)) (lf 12685058221) (lf 123709622509781) (lf 8892402629997261095088))) (node (node (node (lf 368645) (lf 3219847) (lf 368645) (lf 368645)) (node (lf 26940786663433) (lf 126456722931776) (lf 26940786663433) (lf 26940786663433)) (lf 46734412161093) (lf 141302345490641)) (node (node (lf 99516071190675) (lf 3293509) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 119310502109321) (lf 128108608659625)) (node (node (lf 102814874558611) (lf 1785989) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184537) (lf 62128917192781) (lf 69826572574767)) (node (node (lf 7084274890716363292816) (lf 15301640209) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8523341871) (lf 136904298930377) (lf 141303956300009))) (node (node (node (lf 385041) (lf 3293453) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 125358553464916) (lf 128105521225897) (lf 128105521225897)) (lf 7822338331541218279556) (lf 1892579)) (node (node (lf 5838675991) (lf 3244381) (lf 5838675991) (lf 5838675991)) (lf 91882494582086001678942224) (lf 120410282221763) (lf 136904835670185)) (node (node (lf 4093878293) (lf 10201653272) (lf 4093878293) (lf 4093878293)) (lf 103916399648923) (lf 8855446076609772716176) (lf 16040911055)) (node (node (lf 8338730055520019054755) (lf 14630977560) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1581121) (lf 1567305453124878364) (lf 25368182842))))) (node (node (node (node (node (lf 548883) (lf 17181802684) (lf 548883) (lf 548883)) (node (lf 55528357404707) (lf 139648178307096) (lf 55528357404707) (lf 55528357404707)) (lf 35738289143856) (lf 69825498701911)) (node (node (lf 9961593105864873607174) (lf 3260687) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 14631485526) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1630279) (lf 1876069)) (node (node (lf 84023517438318590189256710) (lf 3277151) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766697) (lf 14698504387) (lf 9150666052579047833768)) (node (node (lf 12684861595) (lf 12482723847) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 5704810516) (lf 140203773452463))) (node (node (node (lf 303109) (lf 1153061708850118846) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 109963242962996) (lf 125906229469349) (lf 125906229469349)) (lf 141300197728433) (lf 140202833862863)) (node (node (lf 1187977) (lf 3244321) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 136354475212896) (lf 7315267629) (lf 7315267629)) (lf 118211393167559) (lf 1044961022799544484)) (node (node (lf 88520954929301) (lf 3309947) (lf 88520954929301) (lf 88520954929301)) (lf 3557064724) (lf 15906480325) (lf 130857051963562)) (node (node (lf 12819112095) (lf 15436144742) (lf 12819112095) (lf 12819112095)) (lf 12953559227) (lf 135804653084887) (lf 132507192074449))) (node (node (node (lf 40134926082057) (lf 17249018049) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811084653856798556166) (lf 125356808634426) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624713411) (lf 53332690051153)) (node (node (lf 29138736029715) (lf 3244337) (lf 29138736029715) (lf 29138736029715)) (lf 3288719403) (lf 43985364615176) (lf 128108608413863)) (node (node (lf 7969822190145161576584) (lf 12482723845) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 507926) (lf 16040714443) (lf 132507057823949)) (node (node (lf 53330676293661) (lf 12886089792) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244527) (lf 136904298930391) (lf 2023603))) (node (node (node (lf 1286289) (lf 3350935) (lf 1286289) (lf 1286289)) (node (lf 26391030824968) (lf 117661166649416) (lf 26391030824968) (lf 26391030824968)) (lf 97926681079912863791333380) (lf 141302345375905)) (node (node (lf 99516339658901) (lf 3260743) (lf 99516339658901) (lf 99516339658901)) (lf 16040583343) (lf 7969930299079227113608) (lf 136904835915945)) (node (node (lf 120409073901723) (lf 15435874309) (lf 120409073901723) (lf 120409073901723)) (lf 1116994424494424216) (lf 114912858317001) (lf 13503584176538181550126)) (node (node (lf 2885984291) (lf 16107315312) (lf 2885984291) (lf 2885984291)) (lf 140200686117051) (lf 9150593986187843240088) (lf 136905775325369)))) (node (node (node (node (lf 1335429) (lf 8523735135) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 109962437656616) (lf 55528894308389) (lf 55528894308389)) (lf 35738154827808) (lf 69825364418639)) (node (node (lf 1302663) (lf 3195157) (lf 1302663) (lf 1302663)) (node (lf 11745468587) (lf 131955757547606) (lf 11745468587) (lf 11745468587)) (lf 56630151028807) (lf 6778552356)) (node (node (lf 118208171532435) (lf 3309933) (lf 118208171532435) (lf 118208171532435)) (lf 8855234388183685070992) (lf 5436448837) (lf 16040960171)) (node (node (lf 846764701413228692) (lf 13422362631) (lf 846764701413228692) (lf 846764701413228692)) (lf 35738222026805) (lf 118761551593620) (lf 62129856946225))) (node (node (node (lf 1351813) (lf 17249067257) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 123157382692916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197630113) (lf 122610245099679)) (node (node (lf 1204243) (lf 3195173) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 136354743648356) (lf 11879686315) (lf 11879686315)) (lf 127008023044291) (lf 61029808136231)) (node (node (lf 119307817394327) (lf 1089543) (lf 119307817394327) (lf 119307817394327)) (lf 103915996995749) (lf 6376005711) (lf 1639371844329504812)) (node (node (lf 14966579355) (lf 16644104312) (lf 14966579355) (lf 14966579355)) (lf 12685107373) (lf 135804116066455) (lf 132507057856689))) (node (node (node (lf 110512261243017) (lf 141303956250849) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338427555) (lf 139650460008506) (lf 127005338427555) (lf 127005338427555)) (lf 1017924579749298371) (lf 53332622934096)) (node (node (lf 29139004497941) (lf 3277117) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 119311039013063) (lf 8781695141208057757862)) (node (node (lf 32437539397651) (lf 13422362629) (lf 32437539397651) (lf 32437539397651)) (lf 106115288703129) (lf 8781650092566125297862) (lf 15906676941)) (node (node (lf 106113677910173) (lf 14228267092) (lf 106113677910173) (lf 106113677910173)) (lf 4362592287) (lf 136903762043033) (lf 16712130791))) (node (node (node (lf 1417349) (lf 3260681) (lf 1417349) (lf 1417349)) (node (lf 128104984289447) (lf 126457259802696) (lf 128104984289447) (lf 128104984289447)) (lf 117111747289283) (lf 1153045214564843680)) (node (node (lf 6641530511650192507012) (lf 3293515) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62125695688745) (lf 8560262142083443753096) (lf 132506789388457)) (node (node (lf 981886983818403986) (lf 16643981317) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228358203) (lf 132505178579145) (lf 16175194287)) (node (node (lf 12013838499) (lf 17046839422) (lf 12013838499) (lf 12013838499)) (lf 140200551866527) (lf 14899962058) (lf 136904835801273)))) (node (node (node (node (lf 1597575) (lf 69826371108926) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 123156577386536) (lf 95119098552483) (lf 95119098552483)) (lf 141300197744829) (lf 12913288357382309134366)) (node (node (lf 1695903) (lf 3227927) (lf 1695903) (lf 1695903)) (node (lf 12550791339) (lf 15302606948) (lf 12550791339) (lf 12550791339)) (lf 56630687883331) (lf 128108474425541)) (node (node (lf 1253401) (lf 3309935) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 7315497029) (lf 16040878283)) (node (node (lf 4228128799) (lf 14362001415) (lf 4228128799) (lf 4228128799)) (lf 33539064504349) (lf 118761551593620) (lf 62129789829168))) (node (node (node (lf 188423) (lf 141304358969585) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 136351522422836) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595480224) (lf 140202699579551)) (node (node (lf 10134659219) (lf 3211559) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 139653412798566) (lf 11879686309) (lf 11879686309)) (lf 8486466157489704943750) (lf 60480052314150)) (node (node (lf 101715094446217) (lf 1089553) (lf 101715094446217) (lf 101715094446217)) (lf 103915996881045) (lf 7449731143) (lf 16175177933)) (node (node (lf 8191210140627843104918) (lf 10201735192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953559221) (lf 1108004270018969750) (lf 141303419314353))) (node (node (node (lf 237585) (lf 3162371) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 14631305280) (lf 1384489) (lf 1384489)) (lf 46734412128323) (lf 53332488618016)) (node (node (lf 83417800140907063963435012) (lf 3178821) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702695) (lf 128106595147913) (lf 132506789404901)) (node (node (lf 87421711769747) (lf 14362001413) (lf 87421711769747) (lf 87421711769747)) (lf 136901614280857) (lf 62128917192783) (lf 62129856897103)) (node (node (lf 123705863938201) (lf 1786001) (lf 123705863938201) (lf 123705863938201)) (lf 4228341807) (lf 136903762026697) (lf 16577781975))) (node (node (node (lf 1679533) (lf 3195149) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 117661971955796) (lf 128104984289445) (lf 128104984289445)) (lf 125907840344261) (lf 1876195)) (node (node (lf 1677910035) (lf 3260753) (lf 1677910035) (lf 1677910035)) (lf 62126769446957) (lf 181424653688898) (lf 136905372803273)) (node (node (lf 2214830101) (lf 1187847) (lf 2214830101) (lf 2214830101)) (lf 105016045559987) (lf 8855378520966094717072) (lf 140203907735759)) (node (node (lf 15235080355) (lf 105563317338136) (lf 15235080355) (lf 15235080355)) (lf 9371810785588751483038) (lf 122060489179290) (lf 1121531562716496056)))) (node (node (node (node (lf 873787397950718084) (lf 141304358887647) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 136350717116456) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744817) (lf 123710025195679)) (node (node (lf 139273) (lf 3244315) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 17047437438) (lf 3288703019) (lf 3288703019)) (lf 98531217821735768159698950) (lf 128108474179749)) (node (node (lf 17593863946260) (lf 3187075) (lf 17593863946260) (lf 17593863946260)) (lf 1482805) (lf 13758980293) (lf 130857723248842)) (node (node (lf 6375858207) (lf 15033491552) (lf 6375858207) (lf 6375858207)) (lf 11658617006051033448476) (lf 6308945942) (lf 62129655382064))) (node (node (node (lf 1237127) (lf 141304358904001) (lf 1237127) (lf 1237127)) (node (lf 3154436131) (lf 116560715481146) (lf 3154436131) (lf 3154436131)) (lf 4765294659) (lf 9371954918371161129118)) (node (node (lf 12013723795) (lf 3244331) (lf 12013723795) (lf 12013723795)) (lf 15906218149) (lf 43985364631620) (lf 131407277777095)) (node (node (lf 119309428007049) (lf 11274616837) (lf 119309428007049) (lf 119309428007049)) (lf 846776247694688404) (lf 14966989007) (lf 15906676909)) (node (node (lf 53328528793625) (lf 12080783412) (lf 53328528793625) (lf 53328528793625)) (lf 12685058205) (lf 119311441764553) (lf 9445818464107209818288))) (node (node (node (lf 368669) (lf 3227907) (lf 368669) (lf 368669)) (node (lf 26940786647049) (lf 131954281152576) (lf 26940786647049) (lf 26940786647049)) (lf 55530505183301) (lf 123710025113761)) (node (node (lf 117108257235091) (lf 3342661) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 128106595131529) (lf 136905372803303)) (node (node (lf 120407060603027) (lf 15033171973) (lf 120407060603027) (lf 120407060603027)) (lf 136901614182553) (lf 62128917192777) (lf 69826438291535)) (node (node (lf 8265006124671624773776) (lf 15302008932) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8523341855) (lf 123709622395033) (lf 141303956299993))) (node (node (node (lf 647185) (lf 3326221) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 126458065109076) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412634141899923931268) (lf 15504007363)) (node (node (lf 2080563219) (lf 3277149) (lf 2080563219) (lf 2080563219)) (lf 91882494649641645491191824) (lf 13758980291) (lf 9150666052579048063176)) (node (node (lf 6241361941) (lf 11274616839) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 1744981) (lf 16040911023)) (node (node (lf 1351717) (lf 125354526933016) (lf 1351717) (lf 1351717)) (lf 35738356260913) (lf 1567305453124812828) (lf 17248919741))))) (node (node (node (node (node (lf 548899) (lf 1933500) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 98967321215016) (lf 55528894275619) (lf 55528894275619)) (lf 35738289143840) (lf 53332690001951)) (node (node (lf 1302673) (lf 3293455) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 123159664394326) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47833655337027) (lf 59930162274341)) (node (node (lf 87421443301523) (lf 3318163) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 981897982156300482) (lf 9150666052578913616040)) (node (node (lf 10805813397) (lf 12483354682) (lf 10805813397) (lf 10805813397)) (lf 846779546229620890) (lf 50583239688212) (lf 9372026984762097385646))) (node (node (node (lf 565253) (lf 1153061708849987774) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 116560312827956) (lf 125906229502117) (lf 125906229502117)) (lf 141300197728417) (lf 140202833862815)) (node (node (lf 1319057) (lf 3277089) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 139653010145376) (lf 4094009381) (lf 4094009381)) (lf 127007486189767) (lf 1062975421309026468)) (node (node (lf 101715094462613) (lf 3342715) (lf 101715094462613) (lf 101715094462613)) (lf 32988905898004) (lf 1062963875027697860) (lf 1941613)) (node (node (lf 14966595743) (lf 16107044871) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 122610110881943) (lf 141303419363505))) (node (node (node (lf 79790579942186610048679940) (lf 17248952545) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 126456320278586) (lf 96218610196643) (lf 96218610196643)) (lf 15235326147) (lf 53332690051105)) (node (node (lf 46730922074131) (lf 3260721) (lf 46730922074131) (lf 46730922074131)) (lf 3288719399) (lf 119310502125765) (lf 127008828350631)) (node (node (lf 7969822190145161560200) (lf 12483338298) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 311318) (lf 14966972615) (lf 132507057823917)) (node (node (lf 53330676293657) (lf 13422362641) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244511) (lf 123709622509721) (lf 1859763))) (node (node (node (lf 1417361) (lf 3178761) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 14631370824) (lf 97318121824421) (lf 97318121824421)) (lf 112713432342723) (lf 1153045214564909264)) (node (node (lf 117108525703317) (lf 3342663) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 8560226109437932765320) (lf 128108608430249)) (node (node (lf 120409073868947) (lf 15436128358) (lf 120409073868947) (lf 120409073868947)) (lf 1116998273120665752) (lf 123709085573321) (lf 16175194343)) (node (node (lf 23092294615075) (lf 16643981329) (lf 23092294615075) (lf 23092294615075)) (lf 140200686117039) (lf 9150593986187843141784) (lf 141303956185305)))) (node (node (node (node (lf 1597573) (lf 8523735103) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 116559507521576) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421881) (lf 69825364418591)) (node (node (lf 1433735) (lf 3227925) (lf 1433735) (lf 1433735)) (node (lf 11611234467) (lf 136353804124246) (lf 11611234467) (lf 11611234467)) (lf 56630687899719) (lf 59380406452260)) (node (node (lf 711652314142883974) (lf 3342701) (lf 711652314142883974) (lf 711652314142883974)) (lf 8855301943827497320592) (lf 6241787981) (lf 15906660555)) (node (node (lf 1302559) (lf 13422878792) (lf 1302559) (lf 1302559)) (lf 35738222026797) (lf 14497259668) (lf 62129856716849))) (node (node (node (lf 1613957) (lf 17249067249) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (lf 7121298999747529801888) (lf 140202699612367)) (node (node (lf 1543675923) (lf 3227941) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 139653278580836) (lf 11611234469) (lf 11611234469)) (lf 127008023109831) (lf 7382818886)) (node (node (lf 101715094462601) (lf 1106053) (lf 101715094462601) (lf 101715094462601)) (lf 103915996995733) (lf 7449747535) (lf 1639370194458083372)) (node (node (lf 12819095703) (lf 17046683655) (lf 12819095703) (lf 12819095703)) (lf 12685107357) (lf 1108007568621101254) (lf 141303419347153))) (node (node (node (lf 6198790635083801870468) (lf 141303956119745) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 783718705347707014) (lf 109964048269376) (lf 783718705347707014) (lf 783718705347707014)) (lf 1613893) (lf 53332622934048)) (node (node (lf 46731190542357) (lf 3309885) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 128107132035271) (lf 9076843046387410583718)) (node (node (lf 32437673615379) (lf 13422862408) (lf 32437673615379) (lf 32437673615379)) (lf 136902151184565) (lf 1712209) (lf 15906676909)) (node (node (lf 106113677910169) (lf 14362001425) (lf 106113677910169) (lf 106113677910169)) (lf 8523358271) (lf 123709622493385) (lf 16712130775))) (node (node (node (lf 1679493) (lf 3293449) (lf 1679493) (lf 1679493)) (node (lf 101716168335497) (lf 131954818023496) (lf 101716168335497) (lf 101716168335497)) (lf 125907840311491) (lf 9445746397715736690848)) (node (node (lf 7822122132367603810436) (lf 3342667) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62126769446959) (lf 1663051) (lf 136904835899593)) (node (node (lf 981886983952621714) (lf 16644087928) (lf 981886983952621714) (lf 981886983952621714)) (lf 4094124075) (lf 132506252353741) (lf 140203907735783)) (node (node (lf 15235063971) (lf 92369177608216) (lf 15235063971) (lf 15235063971)) (lf 864796144299262110) (lf 14899962010) (lf 1153058410315186392)))) (node (node (node (node (lf 1335443) (lf 141304358953199) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 125355600674856) (lf 99517145063587) (lf 99517145063587)) (lf 106115691389089) (lf 123710025195735)) (node (node (lf 1695919) (lf 3277079) (lf 1695919) (lf 1695919)) (node (lf 12550758563) (lf 15436824678) (lf 12550758563) (lf 12550758563)) (lf 56630687948871) (lf 130307497681093)) (node (node (lf 18143619768341) (lf 3342703) (lf 18143619768341) (lf 18143619768341)) (lf 12550824099) (lf 7315628109) (lf 16040878251)) (node (node (lf 6375612447) (lf 14362402902) (lf 6375612447) (lf 6375612447)) (lf 35738221977645) (lf 1761367) (lf 508967238280806448))) (node (node (node (lf 319495) (lf 141304358969569) (lf 319495) (lf 319495)) (node (lf 3154452519) (lf 139650057355316) (lf 3154452519) (lf 3154452519)) (lf 9445602264933327044768) (lf 9371954918371161194702)) (node (node (lf 10403094675) (lf 3227943) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 136355548954736) (lf 12685025453) (lf 12685025453)) (lf 1646665) (lf 131407277777123)) (node (node (lf 119307280490633) (lf 1187973) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163571364) (lf 7449862223) (lf 16175177901)) (node (node (lf 1318945) (lf 11274616849) (lf 1318945) (lf 1318945)) (lf 12953559213) (lf 9076798002144061472918) (lf 9445818464107210014928))) (node (node (node (lf 368657) (lf 3187075) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 123158187999296) (lf 26940786663461) (lf 26940786663461)) (lf 55530505150531) (lf 141302345490649)) (node (node (lf 83418980732527781374738436) (lf 3195205) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819243183) (lf 128107132035269) (lf 136904835916005)) (node (node (lf 102815008792731) (lf 14362386518) (lf 102815008792731) (lf 102815008792731)) (lf 106115288604825) (lf 53331750395977) (lf 62129856897071)) (node (node (lf 123708011454621) (lf 15033171985) (lf 123708011454621) (lf 123708011454621)) (lf 4228341791) (lf 119311307448473) (lf 1144050661371723990))) (node (node (node (lf 918828892453732484) (lf 3244301) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 14631469140) (lf 128105521160357) (lf 128105521160357)) (lf 125908377215173) (lf 15369789635)) (node (node (lf 47830433718291) (lf 3342673) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446953) (lf 113813212455107) (lf 136905372803241)) (node (node (lf 4093911069) (lf 1105937) (lf 4093911069) (lf 4093911069)) (lf 105016045559963) (lf 8855446076609906966672) (lf 140203907735727)) (node (node (lf 12013887651) (lf 116558433779736) (lf 12013887651) (lf 12013887651)) (lf 1144019871287591070) (lf 53332555767885) (lf 1153058409375531192)))) (node (node (node (node (lf 1089541) (lf 141304358756543) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 139649252048936) (lf 125906229436579) (lf 125906229436579)) (lf 141300197744801) (lf 123710025162959)) (node (node (lf 270353) (lf 3277083) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 125359358771296) (lf 3020251173) (lf 3020251173)) (lf 113812943986883) (lf 130307497435301)) (node (node (lf 13745371906056) (lf 3195259) (lf 13745371906056) (lf 13745371906056)) (lf 33538661720085) (lf 15906480331) (lf 130857723248810)) (node (node (lf 3468267126628559306774) (lf 15301640199) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115557187765) (lf 5839044630) (lf 132507192107241))) (node (node (node (lf 1368199) (lf 141304358772929) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 117660227125306) (lf 56628003266595) (lf 56628003266595)) (lf 5033730115) (lf 9371954918370892693662)) (node (node (lf 12013756563) (lf 3309867) (lf 12013756563) (lf 12013756563)) (lf 15906349229) (lf 360328107062231048) (lf 131407277777063)) (node (node (lf 6789122479188201341064) (lf 11275378728) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 16040730831) (lf 1941709)) (node (node (lf 53330676293663) (lf 12482723857) (lf 53330676293663) (lf 53330676293663)) (lf 7084401006900703232156) (lf 136903762043093) (lf 9445818464106941382832))) (node (node (node (lf 630813) (lf 3260675) (lf 630813) (lf 630813)) (node (lf 26391030841380) (lf 136352327729216) (lf 26391030841380) (lf 26391030841380)) (lf 55531042054213) (lf 141302345490593)) (node (node (lf 99516339626131) (lf 3162439) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 128107668971721) (lf 132506789404873)) (node (node (lf 120409073885339) (lf 15033475168) (lf 120409073885339) (lf 120409073885339)) (lf 864792845361676440) (lf 101553310987325458780586000) (lf 69826438291503)) (node (node (lf 8265006124671624741008) (lf 15435874321) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 96114251527134608856825886) (lf 136904298930329) (lf 141303956299961))) (node (node (node (lf 385055) (lf 3162383) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 131955623329876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670170696942895236) (lf 15504007331)) (node (node (lf 47830836371475) (lf 3342685) (lf 47830836371475) (lf 47830836371475)) (lf 97318524526761) (lf 14698520779) (lf 9150666052579048063144)) (node (node (lf 6241624093) (lf 11275395112) (lf 6241624093) (lf 6241624093)) (lf 105015911211163) (lf 51132995510293) (lf 17114718415)) (node (node (lf 29139809902627) (lf 126454038577176) (lf 29139809902627) (lf 29139809902627)) (lf 35738356260897) (lf 1567303803253391388) (lf 2097388))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17181802684) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 102265856147496) (lf 29140078370853) (lf 29140078370853)) (lf 292768064666468384) (lf 69825498701903)) (node (node (lf 1433745) (lf 3326223) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 125358687682646) (lf 1400875) (lf 1400875)) (lf 56629748359235) (lf 7248584772)) (node (node (lf 118207768879251) (lf 3342687) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607913) (lf 1679437) (lf 16040960227)) (node (node (lf 12684894365) (lf 12885426183) (lf 12684894365) (lf 12684894365)) (lf 855786745484361882) (lf 119311307415701) (lf 1974385))) (node (node (node (lf 1122437) (lf 1153061708313116862) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 117659824472116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 141300197695665) (lf 122610245099727)) (node (node (lf 1450129) (lf 3293473) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 126459138850916) (lf 7315234853) (lf 7315234853)) (lf 127008023060679) (lf 1062977070777794724)) (node (node (lf 119307280507029) (lf 57349) (lf 119307280507029) (lf 119307280507029)) (lf 103916265447603) (lf 1695823) (lf 62129722662989)) (node (node (lf 10671579287) (lf 16107233392) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 119311441649815) (lf 141303419347177))) (node (node (node (lf 79791760533807327459983364) (lf 17248952513) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 131953878499386) (lf 127004935774371) (lf 127004935774371)) (lf 13624729795) (lf 53332689952801)) (node (node (lf 46731190509587) (lf 3309873) (lf 46731190509587) (lf 46731190509587)) (lf 4228259887) (lf 128106595147973) (lf 9076870068535266394310)) (node (node (lf 1269787) (lf 12885426181) (lf 1269787) (lf 1269787)) (lf 4161060886) (lf 16040714439) (lf 16175177933)) (node (node (lf 87045020344130017658339344) (lf 13422960712) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823350956091) (lf 136903762043081) (lf 16510632114))) (node (node (node (lf 1679505) (lf 3211529) (lf 1679505) (lf 1679505)) (node (lf 101716168335525) (lf 123158724870216) (lf 101716168335525) (lf 101716168335525)) (lf 117111478853827) (lf 1013431976446263456)) (node (node (lf 117110136316053) (lf 3162443) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 8560262138234951729288) (lf 136905372803301)) (node (node (lf 837756402579759250) (lf 16107044869) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 132506252353743) (lf 17114734831)) (node (node (lf 11208532131) (lf 16644186232) (lf 11208532131) (lf 11208532131)) (lf 140200686117023) (lf 9150593986187708924056) (lf 141303956185273)))) (node (node (node (node (lf 1204359) (lf 8523604031) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 117659019165736) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691421873) (lf 12913153249393488019486)) (node (node (lf 1695879) (lf 3277077) (lf 1695879) (lf 1695879)) (node (lf 12550774955) (lf 139652339056726) (lf 12550774955) (lf 12550774955)) (lf 47834057990211) (lf 59380406452260)) (node (node (lf 963857191877664902) (lf 3211631) (lf 963857191877664902) (lf 963857191877664902)) (lf 12550840499) (lf 7315529805) (lf 15906660523)) (node (node (lf 2214846491) (lf 14227767303) (lf 2214846491) (lf 2214846491)) (lf 35738222026781) (lf 118761551593620) (lf 62129722499121))) (node (node (node (lf 1105927) (lf 17249067233) (lf 1105927) (lf 1105927)) (node (lf 25841275035683) (lf 126455917625396) (lf 25841275035683) (lf 25841275035683)) (lf 9445602264933595545776) (lf 140202699612319)) (node (node (lf 1812111379) (lf 3309861) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 131956831289446) (lf 12684992683) (lf 12684992683)) (lf 7896134315035445444742) (lf 7382818854)) (node (node (lf 101715631349909) (lf 139269) (lf 101715631349909) (lf 101715631349909)) (lf 99517816152213) (lf 6375989323) (lf 16175177957)) (node (node (lf 14966579351) (lf 17046757502) (lf 14966579351) (lf 14966579351)) (lf 106115557138605) (lf 999917878962077846) (lf 141303419347121))) (node (node (node (lf 7379382255801213173892) (lf 141303419248833) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035923583082487942) (lf 116561118134336) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 46734143692867) (lf 436900847076114464)) (node (node (lf 46732801155093) (lf 3277119) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 128107668906183) (lf 9076870068535266164902)) (node (node (lf 1270031589472165906) (lf 14227767301) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 101716973658265) (lf 53331750412361) (lf 1957999)) (node (node (lf 123705863954585) (lf 14362484822) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956079) (lf 136904298930389) (lf 17114783975))) (node (node (node (lf 1417373) (lf 3326217) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 136352864600136) (lf 128105521160359) (lf 128105521160359)) (lf 125908377182403) (lf 1153045214162190496)) (node (node (lf 7822230220957683957892) (lf 3178833) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737416605737) (lf 1486230763086635074) (lf 136904835899561)) (node (node (lf 1286173) (lf 17046683653) (lf 1286173) (lf 1286173)) (lf 4228341803) (lf 132506252353737) (lf 132507192058063)) (node (node (lf 11476983971) (lf 98966247473176) (lf 11476983971) (lf 11476983971)) (lf 1144019871287689390) (lf 122060489179290) (lf 1153058410315186360)))) (node (node (node (node (lf 1597587) (lf 141304358953183) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 126455112319016) (lf 125905424130211) (lf 125905424130211)) (lf 141300197744825) (lf 123710025195727)) (node (node (lf 927837191354318982) (lf 3162395) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 16107913328) (lf 837765199746654370) (lf 837765199746654370)) (lf 98530627489893313900199942) (lf 130307766132933)) (node (node (lf 18143619768329) (lf 3252619) (lf 18143619768329) (lf 18143619768329)) (lf 12550824083) (lf 3984911095072614334532) (lf 16040681643)) (node (node (lf 4228112407) (lf 1785991) (lf 4228112407) (lf 4228112407)) (lf 35738221977629) (lf 52232641372183) (lf 508967238280806448))) (node (node (node (lf 581639) (lf 141304358969537) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 105565599039546) (lf 56628003282983) (lf 56628003282983)) (lf 9445602263833815416992) (lf 8265145767599913156766)) (node (node (lf 12013707411) (lf 3309863) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 139654083887216) (lf 15906250925) (lf 15906250925)) (lf 40136939708425) (lf 128108608643271)) (node (node (lf 119309428007061) (lf 10200743941) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571348) (lf 14027448523) (lf 1941733)) (node (node (lf 53328528793629) (lf 11275477032) (lf 53328528793629) (lf 53328528793629)) (lf 12953559197) (lf 1108007568553853078) (lf 9445818464107210014896))) (node (node (node (lf 630801) (lf 3195139) (lf 630801) (lf 630801)) (node (lf 22542605918217) (lf 125357211287616) (lf 22542605918217) (lf 22542605918217)) (lf 55531042021443) (lf 123710025179297)) (node (node (lf 86321931657363) (lf 3227973) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 128107668906181) (lf 128108608659657)) (node (node (lf 120407194837147) (lf 1785861) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184553) (lf 62127843418185) (lf 69826572574799)) (node (node (lf 123708011454617) (lf 15033573472) (lf 123708011454617) (lf 123708011454617)) (lf 8523341883) (lf 136903762026649) (lf 2039929))) (node (node (node (lf 253969) (lf 3260685) (lf 253969) (lf 253969)) (node (lf 128104447385737) (lf 123159530176596) (lf 128104447385737) (lf 128104447385737)) (lf 125908377247941) (lf 15369789603)) (node (node (lf 2080579607) (lf 3195229) (lf 2080579607) (lf 2080579607)) (lf 91880723694654925561987088) (lf 13893214411) (lf 132506789159081)) (node (node (lf 6241394717) (lf 1187975) (lf 6241394717) (lf 6241394717)) (lf 103916399648939) (lf 8855446076609906933904) (lf 17114718439)) (node (node (lf 15235113123) (lf 117657945423896) (lf 15235113123) (lf 15235113123)) (lf 1144019321196232862) (lf 53332555767837) (lf 1040443)))) (node (node (node (node (lf 73733) (lf 140203773386943) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 102266661453876) (lf 99517413531813) (lf 99517413531813)) (lf 141300197728441) (lf 140202833862871)) (node (node (lf 401425) (lf 3178785) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 126458870415456) (lf 3288703013) (lf 3288703013)) (lf 118210990497987) (lf 1062977070778040516)) (node (node (lf 17593863946248) (lf 3219847) (lf 17593863946248) (lf 17593863946248)) (lf 4026966052) (lf 14027432133) (lf 130857723052202)) (node (node (lf 10805829787) (lf 15301927012) (lf 10805829787) (lf 10805829787)) (lf 106115557187757) (lf 51682885550102) (lf 132507192107185))) (node (node (node (lf 1630343) (lf 17249018097) (lf 1630343) (lf 1630343)) (node (lf 6912532515) (lf 14631256122) (lf 6912532515) (lf 6912532515)) (lf 40686628405315) (lf 9371950412022486253726)) (node (node (lf 801725406134829203) (lf 3178801) (lf 801725406134829203) (lf 801725406134829203)) (lf 8707709976289488486564) (lf 40136872591368) (lf 135805324288199)) (node (node (lf 7969714099905612644488) (lf 12080021509) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228177943) (lf 13893198023) (lf 1941677)) (node (node (lf 35736342732825) (lf 12483436602) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 119311441764505) (lf 9445818463007429755056))) (node (node (node (lf 630829) (lf 3285391) (lf 630829) (lf 630829)) (node (lf 22542538801160) (lf 139650862661696) (lf 22542538801160) (lf 22542538801160)) (lf 55531042086981) (lf 141302345441489)) (node (node (lf 117108525670547) (lf 3211591) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 128107132035209) (lf 132506789404841)) (node (node (lf 102815008776339) (lf 15301640197) (lf 102815008776339) (lf 102815008776339)) (lf 1116998273120764072) (lf 101553901283135817486237712) (lf 13503521126143398363182)) (node (node (lf 1335331) (lf 15436226662) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 136903761928345) (lf 136905775456473))) (node (node (node (lf 647199) (lf 3211535) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 136353669906516) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412670172895966150788) (lf 1859779)) (node (node (lf 5838659603) (lf 3162463) (lf 5838659603) (lf 5838659603)) (lf 106114751783081) (lf 13893198019) (lf 8855486620552901755048)) (node (node (lf 10805813403) (lf 12080021511) (lf 10805813403) (lf 10805813403)) (lf 855787295844221098) (lf 6174711876) (lf 17114718383)) (node (node (lf 55528088969251) (lf 131951596797976) (lf 55528088969251) (lf 55528088969251)) (lf 35738356162593) (lf 1826911) (lf 17181802684))))))
set_option maxRecDepth 524288 in
private def p2156231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a325bbcbe312962b6c49b80f1004a008400f84bf09062ddc2df85b297c72fbc5efcadb126e2de44a785d501ce2f7a5e5c76d179625ba5e7cbef15b624dc1a78bcf12a62fdc4a58b7917da253c07385d112b62de44a7802500462cdc4b18bc712ce1b7c5f18929003a19c411183390d460c4c188846f00352f3e5f78adb126e2fec2e2895b17ee252c5f58bc7179e259a5fdcbed17dd2fe6183842e97ef2fbc56d893717ee17545ee468d8e4a1a325fbcadb126e0d3c02580f10282039c5ee4bf5842a2fce122828097e31dbc3634beb97d62fbe5a4893e97d72b6c49b802500422fb42c1894f0ba217544ad894b17962f1c5f5896e97db2b6c49b80250042160c5ea894e97d720b44b34be98046007c1a5834f128e24ec131825f05ea08e44b386d312c52f9e24186d097cb08b41a04b37804a007c59b4bdf804a008c5ef8be38d16257a5efc4750b1d2dbe1d18800968725ac56d8937004600845b78bdf0f9225bc3fb894316862f861d4880097bf008c0108bdf16862e2e1a987f096df25ac42189471082256c5b787cd0f961f244a9896312de0f34301883f12ce1d444094b6f804600845a1896b17c21f9c3f28adb126e03c44988929004a008400e8b6f0b06253c0738141171601425f0cbe112d62b6c49b802500421fcc2eb8b7697c325ac56d8937004600841a98b4297bf175c5eecb79129d2f6e392879697171bbc5a94b6f97121b845c58b6e97b30bd41314bd78b962f56073858c97a706d40a14adb81f22b6a5e5c02300422f2a346c68d12bd2f464418911119d2b7e56f88f6979f24c400e88010ffa2f261dd83b917912d5e33987c695b7254c0788b57128e2b6c3e8896f16a21fdc4af8943179b1cdc1d1880495b7254c5ab8947004a008c01083230b0624fc4a78adb16e625ba56dc929003a1fdc4a18957061e1f1c56d80e102ca02fa5abc02300422d5c3e8896f17972d443fb895f12861cdc1918bb5127d2d5e0128021003e160c090894f038a2d5c4ad4bc98e8e01d247fc91b11fd2f1e012801f1771221e187839d0669218e0418863110d2f16441885f1206183a5e1c81308122f063c68650977f156c3284bbd8f8a1c725ddc44109611b1636287c69773156c2614bb78ab617fc3284bb5875220125d9c165070d2ec63a18074975f0ecc4004bad8c0e204a5d5c4750d3d1d263a3874897531d443564ba78ea21aba5d2c6310f0220825d1c4a70d8d2e8616f8096973f1b6c3f64b9d89061ab25b7c023003e1be45b74b9b869a1fc25b9c3b316e52e6630a85b08e931d2403a4b978f9a2ca25cac61f10492e4e2388588972306c45c7c3f505b60e1244bc91b112d2e361c484049717258c11c893a97131be45ac4b8783620fd25c2c38910012e0e18783809133247c44c4b818a0617c25bfc30708692df61d4838096f70ccc3524b79804a00842c14b778b06253a5bac6270a0217ca5b9c83110012dc63a6807496c71f445b14b6f84be24ea5b6c6e316d70d5c3f74b698eda208a5b3c34d0fdd2d962ff85b096c716e430f85b096c318ac2db4b5f8e9e1b225aec3b500e92d6e42087f096b30d443f94b578b7216c430a895696ab20bc3ff4b5392be2d4601280230d152d3e31485b6969b122c35648b5922e22d25a5c8310ff92d26011802106452d1e2538b34968b11d42754b43864624fa5a0c6d50fd92cfe39b87fe967b12542cc85350d592cee25386cc96732204470c91711c12cde24684be966b16ec2d94b338eda1ef2597c025003e2cba598c3b3086d2cbe25f852909852cb622e868a96571f2441a85dd0fe12ca62de85b0964f1a8c35085230e8a01d2592c6a30d42148c23c4b1b8a8e2c6a591c7830a8e025a590c2950e452c7e0fd833a963b1f2c3e34b1b85c6025a58cc2390d5d2c5e2a185ea962b17ac589c51d0ff92c461bc85ec961f1dcc4168820961b040407f8b0b847e0904560cac1000d2c2642a810110fa020a583c1fb0d492bb605d87c695c71f441f5863310512b865768ae105260a544eb899b12ba2b8c54885030a02006c04b8165160b0c5c581c381036217b2580c1650bd92bfe1f0838095fb03e41a14afb88ba15fa57cc23906812bb6570829313ae266c4ae8aed1522058c0b2815d012e2b6c5638af78e3615242f54af58f9e2bce33c87c695e31a9434f86ef044d2bbe1208abe95af001c1068ad695db17c45484ae5875a2b1a570cae11336257454885f10a062b8c1c28315062e006a571c3ad15c92b864eb895d15c2060c5728ac715c52bae38e8723057a147403a4ae195c225744cd8aeb062a006c54889d712ba05745638adc95d725744cd8adb13ae0dfc0d48aeb0e3a1c8c28e8aed00362a440ae850100ea025c15d82df03f12bb62818a9095d706a44eb899b12ba0b8c04b854315c62a440ae8ac695d320ac4124ae78d5e0c7c11681fb03f12b964eb895d15220eac27e807495c7266c4ae87210cfe1a0400d8ae182ca2a4256fc91f114121fe43f887380c2216642c887290a7214c0034add8cfe140c3904adb8cfe1a0400d4ad9800e2b5e0308853123621c256ac3bf06812b4e3e4882b10412b463e4882b10452b3e2418598959b2a14565ca67159312343564ac78e7e1cf403a4ac58a0218b42f54ac3894e16b2560c08310ae247c43f4abf90fe020a55ec44508861c6a55dc029016a06040b3808500e9) (q (ReplayFast.packedGroup 6 0x245c46b4d8f858e0b141a04d8d87120dfa6c5c3891b13030419048d5923e23526c3c6f90bbe1fd26c2c3a31005360e37c87ee9b030c5c3e34d7f816a06040774d7d83d208aa6bdc04b027935e60da842c9aef1d3c24186c69aeb012c2ef81429ae71ddc4144d718ad2199a5e8c7530eaa020c5e883dc9adf0e8c6214d6d852a0dfa6b5c30f06fd35a61c48d6783f60c7a6b2c7cd0fe5358e111888699d30c5c6744d61893e16b26afc629105132663e68c989abb1e4c0fd82e704f5356e37787ee99331be464c4d598df21fca6abc74f0d5d3556301859a9aa711cc34f4d51870e0dfc0c18aea9a9f020c43e88649a9b1c943cd4bb18e4a1c723a2c7451761352e17b808310fa22fa46ec91b11b9352612a86889a8f2004594c5ed0bd60af40c18b1300e90fc60d681b116510fbe1f8809107dd351630086511a8714a42cc4d4180e201cc1de4d3f86720cd40c480ec964b2c9469ec02d0d4531fe1d98c7e9a770f041a04d39835217b269bc7410ff92e8601e8ba09a6b1dd41f488229a670c043ba87bc9a6300a4016858e9a5f265c04b4d2d856a0ef2695c5bd0b1934a665189b69a4f26ac04b4d25835a16da691c1830be121f648d887c9a432a642e98a649a3f00a40c48748979325845e48a2c9a3b00a401685909a37081c68cc395063d345e67f813c9a2b117425d4d138e521a22688c6031941343e3a88ca09a1b1c94685c2f50f3532d605480a30906123465a4d0984721aca682cd05137d30ee49a89771875335e2e98cd69a0f1ddc4104d058fee27aa681c8370fe1340638c85f299bf16ec66f4cff877e32c267ec38119f71fdc4df4cf98e320e1a67bc75119eb19e44ef4cb987ae32e41e089eb1062270a679c08500c633c605e816699df1d3c3c84ced926a25dc61d87c699d70d542164ce981720e02673c825077e0d0a672c3bf0811338e2ad8ce1838a194a66fc7d3158533761058322997720b43b68cba99b702a40518977011213a4275846709652e7e3e58b9e98ab029c0528c5499231d3c6484cd9827e26ca66bc6ed168b02a40518b4499ab21043364cd3891a33462ad84ba999f1f442d64ccd86261f1a665c7410152029c41f86e70f7d332633882230db21a8a663c7d110412cc605380a5069a2cc2662c6d90d3d330e1a18b0d068122064408082998303e4246859c997f1b4c34f4cbd818203c409e4cbb8f9e208265cc0a7014a0efc1e08435138532de042897701ce03840864cb589c6271a659c44d0d0d32c60788342995f07ec3444125810a25dc09280b3021932b63c2871a99570efc1c4842c98eb120c63a4ca581823292654c0e10675329e1b28338994b11342c74ca384161a22650c3cd1025327e392868696732ce40414c9d8152028c64dc4a70dc2171c2744c998b8e1fca64bc0cf064532562ad864a9927082c18f4c918ea2277c647c6790e3532360b9864c991708fc3574c8980ca24d40f5822698bf317c3584c87889211142724c858152028c044897700ce24d4259847f09c9320e0e2864c9903082c3454c7f87520fb263ec0a9014e1d9c63dc7310f7531e617a879298ef18643354c758e9e1ab2639c37902cd31c607c859a98df308c1924c6d86a21fba635c1990ca131a60dd865098cf20ac4004c65838a2efa631c82d0ffd2d3e3e88b4e98c320b43fe4c5f847226da62ec3a90675316e07c89b298b311745dc4c578ab61e6a62ac3bf07ae10cc1d189be98a70d0412a840298a3116c3434c4f88a2121425f485f80c221dc42f88fb0bf931361a282570239312e07c8c3c9893211c4034c47889a1642622c68718871c944024c4184721ac261fc3b30752270c4df8c3d87820d0a61dc3110626006a61cc45f0d0d30de0318935066a0cf418980ec986b1b6c41f87ee9867071408f4c3190561ff2617c0f9023d30b62e385bd138e11744e54c2b837e032c08d4c29800e22cc42bc91f10ad309e0e2840a984b070c43fc87f0105308e1c48804984303e42ce4c1f854a0a7c2054c1d939e306e07c83449833156c3c84c17864205f42c04c15879604041a14c13837a0f2c2044c118e4a1ff2607c0cb06413036067858298172b544114c0987161012603c9731262026407980f7161530161c5831e966702a4053882d1665300e37286c690e321c40304c0184162cb25ffc855138d2ff613f89b690ab1174343485390aa214a5fdc48d0b312fde067858097e3033c19048e79236239a5f6c4430a3611fa5f5c0bb02192d761db8b5c97d3148428f869e97c7092c3644bcf979e2f7e3a587fc979f2dc43fe4bcb904220941f38b1a978f12b45f84b778ee21ef2597c7fd0e961d345974b378ce21a8a597c07516130edc4004adb808604824adca8f0b7a2a02497c35503ae050a493c3b3066d1a3625286c685f72fbc56d893716ee254c5e7893b17be252c5bc894f01e20074494893100a21a344a3834b01ce05042e8895b00b224bc011801f124e097c1318b2f178e0b1417d8b09117d1a3656d8937003a24a44988bcf17c60144078893b12962ddc4a98b79129e2d2449f80e70d1a04f40da8023003e098c17a8967004a12fc2418b3712c6097c116833f1796101436883890f8a0cda346cbeb179e24ec5f1894b16ee254c5a4893f0046007c13182f512ce009425f84830986153459b896305ce097c1168adb126e2f2c36787bb17d2) (ReplayFast.packedGroup 6 0x1cdc3fe4e5385ea100a728c3d70685393e2468a649c9b151c2574e4b8e6e1a7a724c6710daa1f2c3634e478ce21a7a71fc7cb1c7d38ee2eb8e3a9c8b14544384e4392e227ac71a8a5e9c83156c2604e3f8dc21fb2697c0a1013a19424e9c9d31a5d38f6231800711b538ee1ac87f09c731f244124e378fee2a6a71ac7fd10020edc563489391262202719cb13089638c629187fc9c5f071c43088a49c5b17d4715c45f0afd38a67128a9a9c4f0e2c6494e258fee28fa711ca9b1522180c5414e2185161c7a70fc53b0a8a13a26a8c2951aa138762ac855310fd386e07483b1066d167e07c859e9c3306ac0b447458e8a01d423b86a49c2f092c3684e15852a1d2438e4e138e921c6a708c0950a82383e39182b1052d383601f803b0b65382e0d7810e9c1314ec2bb4e078a8a12ca702c1ab02cd380e3438aac9c030224042863c9bff1a1c48f4dfd812218ea69ec02b1a7937ee2ad8df980861302620ca1d18822aca6fbc6350a9218ec04881af0f0a1aec2d94df58a921e146f9c0910c7937c6340863986221f1a31ac639012618d26f7c08f011618f26f6c7a10f4e1c6a6f5c67f0f8d37a60d781109bcf19ec3634de5866e0cf4188822880a3028c0284de38ce611bc28185910e360ac42f8873915753786004800b0631377e07c89f89bbb19fc340801a9bb70aac38e4dd98d921b4426787049bab01c40b34dad805600a419e4d7d807e00f4368499583d226525e7c339066e0ae411449af8a0613f44d5c47b0b11269e2e989a38dc21fca4cfc3c10805266e281844a932f1bb43f942b18e360ac43914995855a089a4c8c3c115f126361048688930b21245e7401b92d2006a4c0c955130925f64a8898092f325244be497792ba25e24bac96d12ed25664b8897492532534494492592822492491c939124524864b28920923f258448f491d927a247248dc9451235245e4ac8916812f24d404b4911926a2442482c933120900e60138038805f24ac01748d1803a23424c4c02b1af924b61688dd480a3009c028404d804e0132027c027009d011e04d8046808b026c022404981360122023c031008d01160188044809300c40244097925a025a009c013012d00460088096801f003c04b401b934e006a4c2c995003526064c8801a92fb262400d49799336006a4bbc9ab003525d64d7801a9253263400d49259302006a491c979003524864d1801a923f267c00d491d92fa006a48dc9850035245e4cb801a922325dc00d490592ea006a046c08d0035022e045801a807f00fc00d403d807a006a01cc039003500be017801a91a324a400d408f811e006a01dc03b003501864688060800f234400348c991a22322437c8d110dd020e482808291d7241447548a7920a229a436c90510d921de488887690c32444430485d92222172479c91111e5238e48888e2918b2444462486b922221aa42dc91710b522b648b88ac9127245c449488d922e2232434c91710d1246648f891891ef247c47b48ab923e22aa445c91f1115221648d88849173246c45c48b1923622c23fcc9210ff1246648e87f8910b24643fc4883924a1fe243dc9230ff1020e442808290ef220c041406190f6018243ac87500c1218643b8060800f2184003485d90ba001a42dc85b000d2c863408b2097a31d445e84b0d80662c32585c03516152f2e01f8bca9b0f19cc6d64bc98e822f226bac35b1b0d2da63e78b6896d71bbc5b54b7d86b635d2591c30f16f90be601f8b22820700cc08141c9813e0be20e3c09d038d035604e81c88043008406a42f7813e0bda107c023041d08460118210848700d41214497806e125a24dc0370935126601b849888c700942314461804a11822aec0a10ab9011e00f8046808b007c0224561814215822afc0a10abd012600f804881a700840694d7d855a35f21f8c7cd07e137560538dd49ac70d246b14b3190862cc25ddc03f177531f64168c7c97d700ec5f54b478fa62d1a2bbc0a90aed12ce01f84b2895f00fc25744b1807e12c223ec02d08f9014601c80508af302a42bc4571815215c22bac0a90ae915ce054857281d700a407540ed805203b2077c02901dd0c2e053830a8613029c18441d9814a07620eec0a503b9013601c804c809f00e40274b1b807e2c6a086c03b0219043e01d810e849f00f4127424d807a0932088c03b022111e60168478861b029c18641db814a076a128c03d04a111fe016847e88f700b423d4481805a1202115c02b045508a60158228844f00ac1134d7f805235fa5f6c02d17d9375e37787f29bab0aac1864dd3838a10126e8c84716dd373e02581429b9b14042f54dcb8a021c826e4c56309c5371e28086270bd5371625686d09b870df42f84dc18e621ffa6dfc5010cf21de438d4dbd8e6e20126ddc4410d9936e62ff86669b6f012c0a24bc78fa62f1a5d1c7d3174536d638885f09b671f4c3e34b6d8f962db26d8c7cf104536be3e488229b5b1ce438d851b0d3d36ae0d583809b530a3c1bf4da7958e200a43ec87d01052e563e88b949b4b15343284da38d560d026d0c2cf059a0d026cfc17b06412f165e280829b3b310c3c84d9b98861e6a43cc061120a21e221ac1a5086936664218b6e9b2f0cfc08d4d958f9a172c3f84d93845a03c41a24d918e621eda42bc857000d236648288d890b30bdc030885911812ef65de837e91af))) (q (ReplayFast.packedGroup 6 0x15145dd4f7d8a8e2eea7bdc44d0b1132fe23b8cbe9db3028404d8ed89ef32114400429d83c60a741444f778192216a7bac5570a2d3dce263844108f52d063e58b409613111c29f84ae930b21342ec8f6b0dda1fb43e08d3d16122612453c21101aa229c4574f718416097a79cc0a11e712dc63a58b709edf3a7c10589d89edb00a4016859312a13dae05280a90cdd3da601b80330b393d9e30a86689ecb157403088f49ec7117c3938e76958717045614f61845e3b327afc1c508113d7639487929eb708cc3574f598b123d5e2218f538a3611ea752c5ed1cd33c0c2c8436d878e374a117c7f7143a3abc117884314be0db450e884314be0e2c18f81fb0e6e19cc75286a086db389c55642eb8e4e1ca4167c86910e908be3fb8a1d13d226b44b78aa51d5e0b3c5408e5b1d020bac556820b1926389c191836d14be033c0648b2d0d121a2c423851308ae15f455b887510c221a442d88a5008e0794131822f0f1e39a45e9c64b032a194a175c7f7059e3abc7a987f7059e2f4c5528a811d5e0bac4284f558ab2144c3c842eb943a2adc2ff86831d02396c4f589e9135a25bc4b88e370e6e19cc6de838916ba141c27e88790e421c6c2f7890b050e1d3c0a3872d06e2066c1754bd38fee3abc5e98f53908e297c60281fb0e820d9c4028d411ea319cc35286a10f421ba455e847897a727ac4b8836710a22f4c6de8a9b0ff60ed45ae867309fa1c8438d85eb0be20b740d5862700220a5a5e9c851156e2a945408f4b140627ac4b88a8f0b3603c439b86731b7a0e245ae841f063e2f4c0fd8a7108e61a927a5cbf118a70e246de42cf8fee287475782cf108e297c1c58c050782314a776c4850b31311e0e1817b0c990b3e16787f7143a3abc4288eed188e1fdc5018a1d156e3d2c5524f4f88ea217a7a5c9eb12e23d2c1c48b5d1e9b0c8423b8f449e9727ac4b888050e4a1d2c3a6807501ca16342c885d5089a29c42ad84c30f3609641a04eed8fee28747768c47955a082c19180c1188d3bb63fb8aa5143a2adc7768dbd1e930e247a3c3211e8b03042c8485f8b761622167c7f7143a2adc757885113d226b4552885f03360dac649831f06422ab40608591089a11d4538855b098612ec776825b04ae14c43cc82cf10ee22541a285971e2f02b40814eed889a11d478b8a70988f311c6404d9f8b7e163242fc7f7143a26b44b78aa506d6324c1908aad0182217c64a8a7108ea367c50185d50b25367e72d8c0f0c9a192c0dd81191dda3cda42fc7f7143a0dac6498aad1cb6367c2bd89eb13d225bc4b8885f0a0e2d746de4f439e1203524cbc5df132d3d0628a87909e7f01d479ec51b0be13cee35086a50dda11e279cc09f0f313cde0508e1c9e6b172c6b249a38f96268a799c55b1e631d443c849a38bbe268a797c55b0f313cb62e38ac2934f1f2c4d34f2b8716394a794c5390ae93c9e70285f09e173c2c2f54f258e5e1a7a791c6a51e4326543904f1f8bee3c76068858097a712d42ad80510bc22f4c3284f1b8ab2192a78cc19106853c5e2ad8e7a9e2b1b4c33887410d413c4e2ad8c9502ee1942788c6810f8d3c3e1c48c4297cf08b45f34f0d9e0617c2785c1ab0be1071e0e38f0990ee2292783c6510a1a1932782c5110c953c0e0c080b501d53c0601b80311c82262a6cfc3931b3d3bfe7398abe9dfb120c2604efb890613044e24ef983fa0c8a77bc7370d49303e1c98c0e9deb16c42db849f0bcd39a670e8e689de714642b84ef188b2130a777c9bb001e004c00889249ccf399c3574eed85960b1c1304eeb8a9e12242604ee98336180455f4ee790c223ea772c01112393b8e00889749dc302b42cd4edf91422afc0e38edd8a9e194276dc4750d4d3b6626189c49daf19e43644ed588ea1622769c1fd15b13b4623785889d9f14cc2cc4ebd90fa3af455f4eaf9d5e3b363fb8a349d971f2c3684ec994621d445174ec790fa2afc73985810afe117c22b8871018e215a762c6dd17453b0e05683429d83082475fc87d157e39cc2c080cd018a3af6438845310ad3aee25385b69d731fdc5524eb783320d0a75ace7317ed3ace33986a09d6307bc14b4b6581e22d92757c7f7143a39545568ead9822328a755c04704bd3aa6226857e9d4f0e2c6e94ea58daa26445594e8b8bbe3a2a751c5c9094e16ca750c45d0b053a7e04d809f04c53a7616482cd04b93a6e43e8abf10e239cc22f85849d3321f44408abf10e239cc229885b1d2f03242c0445388a615fa449c3431b42224c0814e958cf21c72749c45d0d1d3a462e38e3e9d1f1d4452c4e8d8e6e2582745c6ed0fd936564aa893906b23652744c5c709d50bae3c9879105d63872743c681051a1c72742c38b1d0706f42024e81872639fe06883209cfb004c007803c8e7719cc39d86a49cf7010c2614e798e4e15643c84e7784161a3a6a3c021111a2202594c80116521ff2691c7fd0e6e20043fe82bd1a3a351c691818900ea2c4c2f880b51c09348e15e8d1d0b1a16442e9852308f601d42218d229ceb1d943634e738bee17d44394e5f8bea397a738c72518ad39be3958061121939b62de87cd0fd939ae4ee89a110fd3296105868b194a0c8a734c1c70ca5399e11b82331581399643e88d29cc716fc2c44e6183f6301272fc5550c953976351869f0576089a72dc391040e0c7a72cc2f50f31395e47388709cab) (q (ReplayFast.packedGroup 6 0xf7c04b824d068208e44b2876f0d912e6e013802b173516965c285a49f97129c4b24f5f836206ac1c14657835a04f22d2c00b0012003420889250b4a2fc449145a5801600240068411124a25247f889710f8601a401480271f96195c4c085c50b4a04f4673cfcd1f9e076a2d2c7c30b4a04247af88208caf3f2c4a487c300d200a40138657027a03c42cd85ff19cd195e3e181b5080a0efc41286571f993f2e4a4800900d200a40138145028206840ed8111172a0efc7e54ff197e224e40148027079a0d0c2028fd381e206d409e4fcb8052009c0a281b5080910462088ff312e12e6e183828488232e6c6d683890f8601a4014802708223f2c318861f0c66257404b877510460f944a48fcd1ba624e409e85a520453f2e208800d001600243e1802700562094410874f0eda1dd43b9892104a2025c0d685b10b6e120c25884cf0502342448e44118f8610443b38820882325545cd8dad0f8601a40148027001237a46008afd1272050409e86571f9a10444118f5f8eea1dcc04b4c01801a002c004900497370c3c4a2800d001600243e183bf07ae25c441188250eea1dcc8028096909b21345cd4bc7980225045e38dad061e3f2c794cff112e12f1e6008941061e25147e9800d001600241a98351069a248c48e894907823d7c2e1895d1e523f4c7af85c70f8a1fac006800b001230044a08351123a170c3f4830f128a0d344a483c10f8601ac0368af912ca2f1c2b8900f0f7a1b241698308a01f1db48074f5f9ebe1f9c600894120430c9c4004f5f8f861fb442087c30fda30044a0830f128a0d344a483c1001a002c0048351123a0d4c491883f12ba003400580091e53006c6cac2f51ebd30067e98d95107e210c42090211272172c81187e71e5230044a6502380d200a40138145028204240ed4c019fa63f644a880090016003425a90211272172c3e187c51a7a1fcc4b0835b18022472810c00d1fa63f643e2806d005640844b08e8d1e7540867e98fd912a20024005800d1b2a20fc42180cf20461fa43f29021204b01ac013802b05020a14169830ca0473f4c7ec89510012002c0068d951082257406788431292071441f801b204625342ad9024a04f0c841c48c44a04b1f0c08d8b650ca1408e006800b0012171c79486ed0df22584810ccdd123936567e987c31b2a1fb400680090016172c491901f9fb225440678faa9bff1c946ff4d95801a36544b08fd30f8a00ac0368fd90e6e3cea80ec389064136566ca894d1fa63f644a8901b88ba40666088686a02f172c80ac35b0fe13656004800b001a1bb437c86e10de6258448e89210036082c6ca501385ea09726cacfd31fb225442ca8323019e36544a4901185ea403611c825ca017208c319863107ca025a600cc011299267e17a899e9fbf20944b84fd39fbe25543e1800d00160024420900d0fe2177449188012016250418789451fa6403e3fb8970a01700340058009063631c418c85ff20154036006800b0012245c80685ff1fbe2104400800900163f6c4a4800d12aa0e243fe861912e20f34398801b1ca624f41ad8fe4a01b00240058fdf108220041938319001a402e5888916a0131cc438d4f29805a009c03684e71e5213aa803c30f128140163178916a00708e448e5001801a002c0048fff8c5a245a7fece97041a08147fdc0d11ff3117c7fbc45715b13fd635289609fbf3f7c4218fe39fb620027efcfdf12e2003400580091fe63f8c4924ff3861e3fc63fb89449fc73f7c4b8895512ba180c638893900d200a4013800d0016002448b8fed1fe204f409f87e910020e247f14ff19bd204447f7c1a70bd93fb60ed819f1f9a17b27f5cbfb12413fa63bc8e0e9fcf15042f84fdf905620041c489550f8601a4006800b00123f6c7ef8fcb061e0dcc49288251bd23f347f18fe598e2248a7f1c7c50052009c006800b001204fc09e87eb06b634f448e8fe1992625827e5cfdb0f8601a4006800b001237841938fcb1fa6248a7efc82b10023f6c3e1800d001600242ff8ad3104a245c1b982e30bda06a41f64fdd92820c3c48d4fdb801600241d983a306313f662de8d309faf18a448b4fd39bc236b41d98949128a0f041c487c310561fc47e98fd59ba625727e9c5c31fa32bf44aa4fcf834620927e5c82b0fe200a4013800916563f2c2e58de9027a3f360d281da9f972b4c41282e307da06b40d1813c9f9316e42c64fc7841a1a227e2c0e7066d3f0e1c4833a9f7f124c24a8ac09f4b0ee41dd80748fc31f743f0844d1f7e280c1ad8fa51f8339545564fbf8fc21f742268fbf181a2a027dfc9eb12e22a6c7decd2310023eee3fe83ab075a148c03a4fb982ba17c27dbc5ff0b313ed622084b29f6715bc3374fa98c02167a7d2cc8114391f863f087dd0f823e9450e8fa91f633eb44004faf8ffe3eb61c4831e9f4b1f743f1835b1f493ea60fd820b1f513e965018fa51f572e141904fa98d462ab27d3ca5f0782292a7d2c0c1019e163c5404fa3833e199a7d0c2230d413e7e7bd86869f3b0d0c7c783cb10f93e6e0d281d89f332b845204f9793ae0044007897695af081456b4e758cf239d27cac03710e63e427c9c1a702193e46298819b157d3e3e1a182cb06893e36242859c9f17030c1904f898de2012c2734e0f8f8a383a7c3c47110bd3e16008801300753e0e0eb81449f031d943644f7f8b66) (ReplayFast.packedGroup 6 0x245a81ac00d00160024208801b126624ac00e85530ab23cdc4388f9d02023f5c4c0503385da36843c95031905e2574006800b001217fc208801b126624ac00e862f0c5a18a404b89550582166c2cc81011c3a1e443258533157e34747398950a05f092417f82e4a05b1e0c04b4429909220020b8c00d001600240b880ff01e6260449c8429205725f4801c5bf1a6110a60b880f312720024006800b01fe260405680f10852003400580090f86400c803c5c51732245a801c00d001600240348029004e245c40083891fb60c847f68941064e04f2214c00d001600240b880f3127203fc4c080ad01e21f0c3e2802d005610a44b88583122e18a42d885c9129a3f7e22e88c39dee25820b8cfdf12ba40ac006800b00120d0c1df8fdf12ba34744a888c312e20f5c1ed891b061e249406480b10b060c8c1908171054a3a5c499801d0a2221c444b815091871f0c4128b950bfe230a7efc00d001600243e1900706860d141df9003205e24a4816897d1a6216ec4aa859b0bfe180c7ef502da00e0d0c40087fd1fb640b2817cd1d12a211742c180c912821ff45d7902d8e4a40b44a45003801a002c004841100361f14016802b12c21a8c801894d0ab61f14016802b12c21a9439283bf001a002c004841100361f0c3c8874f104620344b85003801a002c00486d70de2400c490502d801a002c00483bf0822006c3e183cd078225c448d8823061e1d3c492879301920fec190502b885220bc4b850079a3a2544006800b00120d0c21489712056166c4c089170c5220c42f68949028e0f04058891b0192401a815c00d001600241a18d1d12a210a44b890291d2e25041878945078220c44bc50298f860efc2ff88290e9e003400580090822006c32189170f2220c43928949100a0f04588891a885310a44ae902912920f341a187c30052009c006800b001203c407f80f3130224e42e285b10cba04fa814c42910922572810c98112723fce2e285b09ea321cc0cc8abe885300340058009005a00a42148ff09187166c4aa4429801a002c0048bc71012104432088511fb6230c2c18581122e10a46f0cdbd12c1230e06480c50f57250449c87a5869636b2214c41110122f1c4288fdb100a0034005800908ba15f4494842901620d0c0a383bf07ae17c448d8711070510a60148027001a002c00480f101fe03cc4c089390b9204fc214814088230034005800900d200a401384111bc225c44228847129234744a887ab12c20f341a180f11ea21e9446180ff015a03cc4c085831272117449489170b923fb409f47a59bc225c4208884712920f341a0822d0f861f14013802b046208fc49e89650dbe09fc3d286c89ea31eac4b08d1d12a200340058009082221144ae8847129237844b88933003a115c2bf87f71ea2246c460830f1ce63f4449248c39256007442d88c31ea11eae3e2802d00561eaa7a8cd1d001a002c0048411108e25246f089710f0e01b401587f712361cc47a8830f100a25844928389079a0d0418f8403041a09546c781c89fa3083468c4de1905a1042631c2930e3910462088fd10f86318c4b88823104206c47f98631012e34d48108de09fe73f443e18c6312e2208c1df8341045a0d0c41085ff001a002c00487c5126624ac00e895501fe04042cc84830da22484120823f1f7d3fc62c8897c9d5f003400580090c32245a631c7c5005a00ac7578c63129240a41e683411fe63f446318949082200340058009178e0d7c68e82790dee1b7c4a8894d1242117434387250f76153425d86ab1fe140a6006800900161f0c7e887c518c6252480786c91242009c01583cd068208e449e827f05ce100c1c48dc0a04703c45e38029004e04fc7f98360a01f08b4802c3cd06813f4663189491fa225c43a78ff10e9e003400580090eca1ab44904ff18906003400580090f860f341a1881301e217fc2cb85b713013f463a7800d001600243e18933125600743b687750ee6248404b818d0d5e1ab42418c01104a0efc0d685b7191609041a1895501fe3efa7e7c32706e60ef2631c411001a002c00487c318c625c47d787750ee6025c1f3900510493ebe3e1800d00160024410882303620efc69e83e50696025c49186311fa136162be832298c7003400580090fee246c3988d848f3f1d94762476f86461a142c245a58382194a208c00b001a002420884359a3a25f2208c4110f8616943b7897118c634f441188250eea1dcc3cf8435012d34f61f18de098c716943b789711fb6318a3b7c00b001200342d287c5004e00ac69e876f0dd60c1c37b86df12c209ec4a68921045a117435786870e9e1c9438e82d904a11dbe0058009001a104449287c5005a00ac48e876f07120c7c1058eaf92c21eae39786a48edf002c004800d082224942d28d3d123a1eac21b81b50ede248c0678adb064624a410586e912c11dbe2d2800b001200342088925178e34f448e87ab085e10dc0d183bf101215ec3e187c50052009c0eb8eaf12360f7c1268097068208e41a1896501e21b743b781410da212b42f047ab8f8a00b401587ab0d4a25841058fae9a7b002c004800d082224942d287c51a7a25845cd891d04160c7c1918389019e24e47e782e704ba08b4006800b001224743e187c504722594364879f0ffd3f3e006800b00122e6c48e880908221f0c3e2842f086e0efc0e68eaf1236)))) (q (q (ReplayFast.packedGroup 6 0x24cc495801d0f563474402880112a21c94424895d1a8a378430186870d12204c2be820d1b423a6a3d5c81f00160034004832712f23f6c7d7834301f224e43d28b5512e203c468e89510afe1eac49488c312ba180c3264b558f8620c469e8824918700a401381d70bb604fa3d5c7c5005a00ac7ef437386e605f40bc8d1d0b0225421b9c00b001a002419389791fb63ebc1a180f10682207c3e183731a3a25443d58321128236b41a4834b123a248c11c896501f226042db8121094e010c4a647ab81a203343d54373801a002c004802d005205dc0b985811fe10c9e7d78d1d12a20dcc81b8326897310240ba840286e734744a887c5005a00ac4618c39001a002c004841100361f14016802b0e4a1c9c7fa4327801a002c0048411003612e42c2881f1f5e0d0c6ce895d1fba408c1a0822d0f8624cc4958027003a00ac4308871112a23ec43e8b5505ce0bd449e827b20761e44392903d12e220bc41287ff06e60c9c18c503d903e257481d800d001600247d783431fba34744a8817110261fdc305891b020617ec1878bf7124940ee006800b0012104400d87c30e9e1d5c4b88fed905e20825aac4b91b3a25747d7800d00160024208801b0f321e6c20187570e4a0e245aa89708b0b0bb46d087988973003400580091f5e104400d84b90aa30bb47f690328973207c006800b00123ebc1a18d9d12ba3f7468e8951204603c4208801b0f8624cc495801d207626042d88ff30b82248c4a685570aa22afc43981bf019a1014090817d0972161281dc81f1f5e0d0c6ce895d1fba34744a89023126624ac00e9037207221c443e852b1a8540e6285850d0afd40de810840502ee05cc2c0502182fa05e42c04ff38f863fca7eec0f10f8600340058009020203dc8104d9da0460fe4006800b00123ebc1a180f10682207c208801b0f8624ac00e8d9d0ab624a48148fdd1e6e040407b8981127240c62e485b09fbb3ebc006800b0012070c202838f072e3f72814c22d00d6009c01582c1046a0904186893d12ca1b9413f4d9d9f5e003400580090822006c6ce879b1fdb3c3c2014d9d80d240a432083f90012003400589171fda2f1c68e8951126600748118e7311223ebc1a0822d068603c40b88411003624ac014802700560b9c6c782f5127a09fc6ce8651037a071455f8939020604fc2ca85990bc2125437289649b3b40a4006800b001234744a88933003a408c7398faf0686104400d892b0332191455f84050a6a0e246ce5029801a002c0048d1d12a2408c7d7834301e20d040b8841100361f14499892b005a00a4013801d0056194c32581b5032a07140e18939027a40c46c782f5080224f41a78925063e078475e85350c021e44081872520522242818c00d00160024208801b0f8a24cc495802d003a00ac3cc879b1b4214d43928abf20531a94439872712c1408e7d7800d00160024208801b05e640dc2014fafa04600340058009005a00a47f88faf12e2207c3e183bf104a20c44a483c9126624ac1e5800d00160024208801b105e25742a98abf0782246c187892510521d3c3e2802d003a00ac81487930e4a1a944b087291c3a3c767398f1ca053003400580090822006c499892b003a0bcc1fd8e7f1c39408e7d78971103e1f0c1df8825105e2574418894910521d3c006800b0012104400d87991fc60ffc81486509fc71e641ff86529f5f0034005800907ae246c1878925079a25e47ed83db07b2104400d8933125600744068d1d100220146de895110921c944b0903112b9207e0058009001a207c4b8902307ae246c187892507b60f64208801b1fc625e47ed8dbd12c220143928d1d12a23ebc424895d126624ac00e880d20631a243c8820d040a154c7635023801a002c00485ff0822006c40f89711fc625e47ed8dbd12c220143928d1d12a21f0c3e28341102608b43fb874f0ea2215448d896512520c3c36486e5124a328c48e4fe39f5e207c4b885ff001a002c0048bc708221f0c014802707f20f3442883430cba195448b80f1204605145cc892318e225527d7c00d001600242ff84110036207c4b88171126624ac00e87fd0e4a1cdc4b08d1d100225441c48fdb12920f3481983430682204c20286890d0e1d5c0c881e108ae2b0240fc81f0e4a3ebc3fe4fcf86ee0a5a7d7c80507123ebc4a4800d001600243e280690052009c036882f103625747e6871d0e360ddc2a08505128a0c64317862907820c9c0888dd3027a24e27d7cfdb10621ffa40fd0311fc60efc40f8faf12923f3c81acb8508053f3e40f8faf129200340058009077e0d041168411003601ac034802700560b9c17a893d04f63f3c4004faf9a7a3f6c7d78dac9fc740c4006800b001217fc208801b0f86208c3a787930f220b9c757895d207240d47f18978a06b003400580091b1e104400d82f3206940e6006800b001240e40da81c312f23f6c2195039801a002c0049038a063003400580090bfe20c4417894912ba40c40e190398c9a17dc21a5031801a002c0048411003620c44a49033105e25740348fcd20620bcc62b879b0aa640dc2058649122e0034004800b1252017c2ff8171126624ac0148027003a18bc3148955022231c42cd85991272040409f8abf1102175444588d512a216042bf80d308760c7c42d820308c540de006800b00120e341ca8fdca063003400580092062) (q (ReplayFast.packedGroup 6 0x209a7b6c1b51b3a25441b989491eda10141a1903708120e540808d8f1e5225c47b6893312560034005801d00122004422880500361c9469e8dbd157e258461c88729edb0dcc4a483cd12e23ca641788009d1b16541b9894902e20034005800901e204440d38343035a0f04720c381123536b643088fb0bf5367638b89390ba234c2635c029004e00240a08145034204425cdc6e30fe52b6e7c688568e2f0024006800b06e6252438b895d15b62e6c1cb8395071224cc4958029003a2004402882f12e20f341a1834101f203cc4c08fc912a2033c19181e11d1a160c2888ff6973724cc4958029001a002c00e800917e225f46988fc90b9a25544a680f91f160c7c1a18f8f068a16747c68c7103c2215c7c84adb9a3a2fdc4a847a58a7a025a38bc00d001600243d2831b06e6044c1b08949004e00ac0e287170682102411682e704f6247412c8b9b02411c5e004800b001a0dcc4a483c112360f344b883bf02e234744a88d9d17e226041c489170fa218a41bf85eb0e2e20a23d2c009001a002c6d6898118d6171c4a68e410f4a25747ec8951019e0dcc4a481c51ba60e24400800d0016002441f87e50fd2409456d891c98d70dcc4a487a512ba0024006800b1b5a26047208f291ba60e5c1ca883f00361f340e28c6b01e203dc499892b001a002c00e8009122e16cc2d885450bfe18ac04b82c11c3a1942794c009001a002c6d6901f130139c65c28dd29c831f341b9894902e201a4006800b00120efc1e083cd123625c44158823104a18a431886331c0f386404b82dd070d31ae3d2895d001200340058dad13023f6463589509bc3071408d4dad8f4a2574006800b001210d46cec0f918d70dcc4a48c49838a033c08d4c01872a3e523d2c7a517f3033c19084ef87122104400437389de0e8c1b9896d108620025e3c0cf19b90dce2778171005200ac1b98941073a0cea1b9c4ef06e62f1a5e5c20710e52f1e006800b001224745e389611d1a00b401586730d492f1e1b383a304160c8c18f8ca302f20fe4499801d0e4a0aa41cc88cd10f21c9c62489689737033c21a48c387b603dc1a1476188b6143425d4579805a00ac37586a686e713bc006800b00120dcc4918009001600341b383f9086a033c5f88323054a15e2361c6530242156c0244579819e24cc00e8bf70b0605f4288854b8732106643088ca86e70034005800906aa2e6c00d837312e21d844ae84ef07461f5c0b8893300d200a4013801d0056230c09e8141036a07342a582e708320bfc2158381012e2cfc0b485270a0215e414086c312421bec3a88ba70d5a17244aa860309262ede586859a8d871b9433c8779129a39c438d457985ce00b4013800d0016002413582510cf21de438d87250f3615342ad8929094a13922a5c00d001600245cd801b12ba13bc1d1817100d2009c036802b04f60a141168341077e0e041bf816905b2025c12885010dca1de4361894d0af22edc2a54b9b89de0e8c013800b00560c1c5cd88cf04f61b7c1ef8250919f211c5fc48c386aa13bc1d1817100d2009c004802b01e20d0c1a283bf045a0e041bf827b034e0b4408881691b8e025a3b0c4ef074600a401380091092075c3b08431027a17141f081108f4b0034005800912fa173c7b647618052009c7c144ef86e63ca221ec43d09dd0f76470849886e7002c004800d0f4a2f1c1ee89550bfe0dcc7f243dd90621f448054373801600240068373124a20c45e385ff0f4a20245e583bf10461f3c3e889211c0e25546f490011802025c16083f9126624ac0168027001a002c00e806d0012166c2cc8bfb020203fc19f849512523efc43b80831186322c467891307ba0dbc3b081e50f0e07f41028575127a258437884e49797002c004800d10622f2c41183e507ce3ffc04b4bcb8bfe24cc495800d0016007400487cf0fa224844aa83410686090411f810101fe3efc2cc4bc78f4a00a4013800d001600240158831104e0efc1f283e71042331c3e78955022224841288341068608e407c893d12720d5413d841902792d5624a86ac903f04042cd47a58f4a20c4005800d00121ff438489170c5e17aa3d5c163122d1e963bf84298efa025a208c3a306fd0dce0b8802900560ecc19d4327878a3a120b8c00d0016002419389791fb610a4006800b00123ebc1a189350f86207c193897901e21e944c085b716aa25c40b8819109060dcc1a08411003625745d68d9d0226045c3d5875112ca129c720894c96ab20c45e54171903e003400580091f5e0d0c07887c30f4a26042d8841100362d5449c8ff30b9225744a68bad0ab631ac0b84bad8eae2eb25aac00d0016002419389791fb6044c214881f001a002c0048bc71f5e0d0c07887c30f4a26042d885b70822006c3d5875112ca129c68e85e68f5700340058009178e3ebc1a180f1103e1f0c3d289810b6e120c2d88d1d0d5a3f2c2f34171903e003400580091f5e0d0c07887c30f4a26042d881710822006c499892b1272040c4498ff30b9222544ae894d10ee156c6c787988f4b0dcc005800d00120c9c4bc8fdb1f5e0d0c0788341103e104400d810101f224e43d28b5512e234f43d58d9d9272002c006800912f224cc4958029004e06d40e3813d046a0d5449e4d3d8eae182c40947ab903e002c0068009064e25e47ed8faf068603e449c87a516aa25c4492810106e6) (ReplayFast.packedGroup 6 0x101460483891c81238e1b987171272073c103810900d2009c014813f1f9a16c438b8939040e04241b98027005204fc0cf81a3036a25240b8800d001600243e88971079a1fdc48d8b8d0701228e2df858e840f1c5c49c800d0016002481583731292081c4b883cd039e01a40ed8717127200a401388a30b963352451cc6b06e625241038971079a073c4ae806903b6165438b8939063600a4013800d001600244ba8e970b0203441a1834109de03c41ca813f027a238c2e4835f08022534129864d0c12228a635c20712e20dcc4a483cd039e01a40ed8717127200a40138c6b19ab32c409f4c6b86e625241038971079a073c4ae806903b61c5c49c831b126624ac0148027003a172c2e4894d068603c409e835f18d6204c30486450c0e101420483951b1e3bfa635c37312920f341a0822d039e25742ca80270056202c66a8c6b037a1014204865107120b9c2ad8801100a09fc3d3896899ab1d3c5d6875b12d225943e986790dbe1b22635c373129236841e681cf12ba1c5c499892b003a224c55f80c91ce60e541904b0f872a39ca103c00d001600247eb82068cc316a427142078fa20dcc0e7806903b619841c48207161e319c4b64b0f86e625241cb83950e2e24e48018951039e257418d8029004e00ac3eb88e305ce10041a1834101e208b409f813d0b920d7c587827e97830b3c0224b0f81e2363c3e88171126624ac006800b003a00243e385b70d6e120c25889210a4e2c3c11f86ad1d32006c0cc8bc091c71f5c2ca81cf12ba1c5c49c837312920c6c4998029004e00741a18341081203c40de813f027a17241af894d04a6228c00080c91d2e160c19185f508ba21d44568210914724cc495801d0206224444a8e7310e621ac47185551cbe1164229804510ae12f411f8531093519863e88373039e01a40ed895d0e2e24e44a4892b001a002c00e80090cb60efc1e483cb104a20a4416874f0852006c490831f0642322c3308d3112a22f2c3ff87930f320a9c79b47ff926624ac00e83ff05e6387474c86510f4b14c43564661926624ac00e85c90b7e25344a8855b17963f8c3cc857d05e612ec2458e988cb716540e7895d0e2e24e41b98949126600a4013801d068603c409f85bf12a20c7c1908405080613bc14f80ad037a39cc448810289df073c4ae8373129210140de84030b2a1c5c49c831b0052009c078813f027a172c2e485bf06be25344a882531d2e040c448831f068222ac14f81e115f60842214c7812059081e1b9894902e200340058009077e0f0448d837f085220a20e7c009001a002c1038981039e185448b41cf86e625240e78971079a1c5c49c8009001a002c10389810b8a13bc422801b068603c4006800b001216c42d787d309062ea449044ef86e625240e78971079a1c5c49c8009001a002c10389810b8a00a401384ef0fa624841a180f1027e16bc0da8483080a0e243ff87311752006a277c3731292073c4b883cd19621c5c49c8009001a002c10390071301121617183f4839f1c5c49c8009001a002c10389810b8a1f4430f882f1042209432d82e3090a073c09481090f4a19b20e7c5c5126a00a4013813f0b6a073c58d44858e2e24e4004800d0016081c4c085c50052009c6588140840f1c5c49c8207001a002c00485950bba31ac1ad891d090a13bc4b8465b86e625240b88069001a002c00483bf07822094411891b0c46189430c8e0689df20d43e48eaf104a0efc277455185260fa41c344ef8bba20d43e4806d104220941718af912ca2e7c3c08e3f012e15cc0e78cd4890b081c420837312920f34006800b00121c5c49c85950bba31ac1ad891d09de0d0411c8965173e394c00d42079b3a2544320871712720dcc4a4865b0bb625342a889711796305410383c91b1e102406a88a1114621a4242420786e625246ce89510e2e24e432d85db1796253418d8933125600a40138e7f10ce2afc24485990b3a14ac07880ff0976130422c844f008a094c1af813d0cc23ec4499892b003a081c7694e7f86e625246ce89510e2e24e432d85db0aa225c45e5894d126624ac00e848510ca21a443e84890b32167429580ff09761164227887510ae0e54100831e97970e5c73f4485890a2e161c48f28890b0c8418f80c9126624ac00e848510ae07f410080451de11216499801d089e12142bf84bb097e14345e5804495b724ac00e833f03c22b6a2a8c7171272196c2ed894d1b3a25443208373129224cc49583cd068640dc08085511f1a2e14202840301aa363c7844f8d8c163e0e24485988aa30c6c1b98949079a36744a8800d001600241a180f100521c5c49c80270cb6198409e835f04a604042ed894d0c82211400d8d3d0aa240dc499892b003a2afc43e8865113e011406a8405072a3bc643990391de13db641788249b6306d409f465b86360dcc38b89390b2a31ac1af82531b3a25442ca8717127224cc4958029004e0074004865b027e03c40888e8d1f1e0d142cd859d031a0e242988321063e220406481e1116a3efc121465b86e62524006800b001206d4604865b123530261e08c088cb71c5c49c81cf036a0dcc4a4817100d200247b68389080a0efc1e68971105e3e0c0b483870cb6209c214c2dd0851196e0168027001a002c00485ff0c46196c2cc809709060b742718db1129a12344904f83905e18643fe85eb0e12))) (q (ReplayFast.packedGroup 6 0x34005800900d6073e1b989490782246c0348941012f05c4014802b18b901b628a857e80d70d04034894106e625240b88029001a002c004802b00da25b40358339067625741a983891ba6248a036c7d706860d0411680f100d225041b9894902e200a4013800d00160024015833906760e242028403036a0b9c09f892306ca03e40e2827f13022574006800b0012245c016802b0c2a2e647b385af0cce1f043e988450ff6133435286fa80d701a44a08373129205c4014800d00160024015833906760d441c4891d080608e417a896512d2212c5cf406980d20dcc4a4809712e20f34435406980da01ac1b98949012e25c41e681cf0e2e24e40348029004e0d0c078813d036a1ffc0ed406d840e25540e7895d012e25c4301837312920f3418d806d09de0d7c40983410e9e166421a84830d5610a44b282790d9d13be036820712aa073c4ae809712e2180c1b98949079a1c5c49c800d001600243f1835b0fd624741a0823912ca196c76b406d812e25c41b9900f129101ae1b98949012e25c41e68be509de068c38b8939004e00a40d6813d01220dcc4a481cf040e255404b8971079a2574301806b00da0c2413c8813068216643a786ab09062594367c6790d9501b627781a30e2e24e40138029035a04fc09e809306e625240e7820712aa025c4b883cd12ba180c21484350fd201b432dc74f102513be1b981cf040e025c38b893900d200a4013800903b604441fa8485027e04f404a82d505be10a421a87e900db10a44a684350fc601b221ac207039e10d2214c20712aa073c4ae809712e2180c1b98949079a1c5c49c831b004e003400580090056177c1af827f0dca248440983410d561662036c207039e1c5c49c800d00da12d42578571085224f41ad84359a3a1782214c373012e25c4103895506360034005800904a60d7c3f586cf0f7a248400d848d04721d44359415185ea3cba04bc373039e025c0a88717127200a40138435027e04f43f4880106e6073c004800d001613bc48d809702a200a438b8939004e10d409e813f0bbe0d6c48e894d0fd61fa41038955005a00ac1c48429077e196c1a044298f92003400580091b5e20942ff894508523faa4a2c17103560e1c38587fc886b025c3e48009040e04446f481ad15d105463e480691056339a04bc009001a002c21a84ef06e625240e7895d040e255404b886b1a6224cc495801d17962c3c1a2859b0b3a05447748945171a03242bf8adb08b2300418f4b0f840e2554004800d001613bc48d83731292073c4ae809710d60efc6988c150e2e24e40b88933125601a40148027003a03c419f813f18d606d40ed819f1a8a19341c08abf07122c3c739486b839e1c5c49c837300d200a4013834301e221ac09f4d318e2e24e41b989490052009c1e48d8f1f1e10240788db0812f081c4aa81cf12ba0dcc4a4871712720c6c68e8951012e094c1af8d311c0e0f2411a83409c0f0dcc4a4820712aa073c4ae8d1b17963054499892b003a2afc74c8e7310e608c481c8341068a31ac3254d318052009c3008d451fa6166a04bc207039e34742f08955001a002c0048373129213bc48d893d1a620f241a0822d048240a44b280970bfe32ea698c93d06e625241038955039e2574006800b001234744a88bcb0bc23054277891b02e201ac013802b1a620d0c1a080ff045a367470381e1047e0c7c4b283890dca09fc04b85ff197624b418683e906fd025e37287cf0b32120c04b86cf07d610a2703c9331256007474c86010b323efc614c48f1852090a6cec395063e35ce14f84029a63081c0e78d1d0bc212d41b9894912aa0034005800912a23054277893312560efc0a8833f18d6166424180971242125443188091105025e0168027001a002c03680090f9e1b9427289171a6218bc3168429012e09243674d318f9e20a465d87810ae931ae1df85ff0b2e1ac44b28c678f9e35ca0a8c3731292081c4aa81cf12ba2f2c60a8933125600741a2859b0b3a3ba430088991102054447088e3171a15fc21d8b0b09312e36499801d0c8a39cc1ca8b0f983e0c7a4a2c933003a0c84587858091c70324058486b836a076c0d187ff833e2e323d5c39703861012277c20712aa073c4ae871712720dcc4a4893312560034005800907820e2c277897d0f5617544a68405038606f418f832106820d0c20180ad04aa363c0108889111e21f443580451dd513be27787ab86e60c6c035806906ce0ef44a4838b0782081c4aa8717127200a40138405036a3a3409f465b8472259459b8fe089df13bc1b9831b00d601a41b383bd18cd13be1b9894907160c7c103895507820d040f0822d182a2f2c0e7895d0af624cc4958027001a002c00e80090056178420182e7053e363c12a8e99127a180413f85990dca1254490420786e62524103894507820e2c60481b50cb5081e006800b0012081c3d58207001a002c00484ef036217b448b44ef840e0dcc4a4817107020e2427783cd12e21f4431987ff104913be1b987171272073c103900312a225244ae832101920c7c0c68595126600745c68343080606d4081829f09de39cc44847ff86e61c5c49c81cf040e0424801895112920034005800911c625745e585c9129a06343e88633105220b40d9874f0eee006c0da89210ab62e342058c8b0b0a1ffa5c6c373129205c4006800b0012) (q (ReplayFast.packedGroup 6 0x25925cfc00912ca1c9448889170bda2b1c0c08b999966164256bc0090d061e1c4b2803d011a00e4488880107120af44998e35158e24941158adb03122b5c2c88c9309ae09fc48e4b8d865a03aa59bc5d5027d25b600487c312d925964b28916961f146c2824ae9855e3f3a56dc2b506192b5e56b858c92cb0024045880512ca244456b859115b60c647d283bb0a363c9a56dc00907560de41d68f3e95af0e24060832d12e30c84492496d8b7a38324b2c5ed162225860c1816692bb0ab414b49418012259249ac3b3100a24ce49980090e6e247c398801b12222b1c1dd816f0e7e1c94017890511a220044a0882f12f225dc49a87910f2639e42a982ed05e621c44ae8f9c926700244ac87250e6e1cfc4888ac7077620044a0808b011a0fd43fb8933123525064188940926b00244b0873100361cdc48f8911158e1c9449a80090e9e0eec400816f007a00fc017890511a220bc4bb896912421a243a981fb0676030407180e9124625f40e28c1f0eaa046c07b8e9a92d319e43e786d0926b0fe44ac8935127925860048911158e0eec398801b0e7a1c94187891b100225843fb895892cb1d3c3a88d7d12412586004830f12361f0c3e2808b011a023c417883112ee25e41f683c120660d041a1895d0e9e383c6be88290a0a24842ff86290d5616644c0495d801205bc01d8039005e23443c8879318f2156c179891d12523cdc07b8101124626041a780e30b9205024aac33706760d4411449518c0631c24a0c94112b1253618783f69283250449e49498cf225163e986d092830eec1878941069208a419d81811002105c5914941923e32bc44345618012158249ec7f7123524e630683d1102524d6004808b011a244456383f512672c8c0ae89169257180c325486b905e1ff23ffc45f08ae2b5a3f1cf4910091b2e33c87650d951c5e59e849309e210fa32dc59d0a62166a227c689131a113a2bcc2371d3a1aba2b0c8491c6913be104844f83fe2b621b9c20506450d1e07c811a82e31bcc0b842e98bb238fa13cc6790ef6318a103c7771045073e296855c837f1c9434441718bb21fb208bc395041a0c9204bc62b0b6101ae25885b680d33694271402d85de082412e402b88a21a2a014c8430fdd009e3be862d10510036165800c803b078418f400d858a100a005c6731ded00260b88935005200ac034894104f225a400e89610676002449e8bc90af1002600680090016009c49081cf15f1009e00e896104f225a4016802b0da62cda00ec00d0016002413c8969039e01a44a083731292009c015844f08061014173811712521c5c4aa801d0dee06fc142822d069e081a00ec3731292073c006800b001201ac2278405022e24a438b89550cb6100c27782a3126624ac00e891d012e0ba44a88561068e24e42ed895d037a1f8c44088750c02143c28a864a8fc70034005800906e625240e7844f080a13bc20182a3022e24a432d871712aa2474174809712a215841a3806912560074434888d008e034c2c1868508ae097c118885a868f073c1b98949126624ac00e80f9037231c41a3859d0a6208c443e8e451d791c5e03583731292003400580090b92170449181c512b9196e0e7800d00160024035834301e603fc49c85c9130115860e78373206e2522277c00d0012002c08b892906e625240e7844f08060b9c13c896909de08b40df8d491239025e04b806b00d225041b98171005200ac2ea8ca6837f009c01586f704fd045e08b856118a206fa2b0c44f022e0dcc4a481cf08060a7c34441bf86e625240e7844f0806045c27782c5080a09e4499801d0cb605dc43988c1037e07244a882551d25045e0e783411266045c28a801d06e625240e7844f08060a8c202817710e623c44608279058a06fc0e4895104b2117426184bf0c9214a42b0411786e625240e7800d00160024227840305461014034894102e200a401584ef0cb6116c28784c304b224f419c834f1246045c1a1465b801a002c004844f09de0dcc4a481cf080a100c57d81bf12f913be0e78340837f24cc00e81bf10e623040b88029005601a44a0833904f2025c035837312920b140e4825306ca174427781bd12b906fe03583731292070c0df895d0ba224e2277c171005200ac0348941067209e404b8373126624ac00e887110e621f445088c10392094c12c83650226400c06a8eeb12a9113e034894102e200a40158fc2886b194c295855e84f309e44ae800d001600241b98949039e01ac034894102e200b4014802b06720cec1c483430806101417a893d069e248c07c8117130216e42e08951129a10d44b28cc912c2117442a878f098510d6035800d001600241b9894904f225740348941039e0d0c0b8802900560ce419d838908060bd449e834f124603e44c085b912a2101408a85c1129a03cc0df82f3068208fc499892b003a16042c18511089e2b6213cc3731292073c03489410052009c01582790712100c20282e705ea06d40e2893d12720d3c09e827b01e208b41a341cf8012002c00681ce88531e3c205409780d225041b98949001a002c00484290782025c48d4429801a002c0048069128205c4014802b06720d4c491833b071201ac1b98949085226042e18fd488530034005800900d225040b8802900560ce41a98afd124509e6034894102e200a4015833a840f248c07c834680d7) (ReplayFast.packedGroup 6 0x29c05280a3063e0c840fd80c104fe364c09f4c5b814a028c0428e66959f32d44ef8c6f18b61b4c4f186d9136e336c0788acf138e25cc05280a3013224c407c810101fe26cc0a1813f01823be47f98eed1f1a2b047ffc3d90eb2204a77cc087010a0224118900513860d2c77c8eee98b73ffc66d8acf18b6271a7ffccb519e931be65a89df0cf22b3c4e38cdb18de316e4ed8c5b13963fd64ed8087010a022403387f713a626fc2c4844d08f61a1c22187250be21c847bdc37b1009316e07880a50146117462d4c6f8e6e336c0788087010a022434f86a1089a07ec7bd8eef19b2272c2c680c118dd336605280a30b0603040678cd89ef71a8434f844d01e20294051821d1ef6272c62dc583018204fc62d4f7b88de2444070858c99b73fcc2cd4acf9fe6166c65a8cdb1ef603c44ef86e5136e3fcc4ed80a9014a028c07c89b3027e3fd42268acf09c53fd60608087010a02242c189cb01ce32047774f7b9fe602a40518acf09d1399e0a181450166044266dccb513be02a405186d709d2120c05480a50b3217fc301866713ad32d64b980a9014602644988ff31ef62fec4e38cdb1396166c2cc84830926125465a84e9089a1bc43748583136e278c77087511026065c7334cdb8d52165466d86e908ea278c65a8ba89fe7180c4eb80a50bfe02a43334f7b9fea275c30189db1fea16544048089010a18f43548099010e24c47bd89b31ffe16340738eef0b361664249848d092a32d44e3844d19b61a2c10589b7161a3fca7facff51ed53dee4ed88090b2a0214044863d1ffe16347bd8113010e021404486870e4a274c800c06500ce20142f68abb07523c0a7ffc087010a02242cc8cb517da3ff62f589d29fef13a47da84ea9feb21244e180a9014a211433389e30bfe343a7f9c6b1091a271c5d386f713c53fc618387b69fd70edc5634d6b875235aa103c7cf040d3aae1a280ff01f20d040cb86af091a36847df887d03fe21947554f53957a3d4a7f3c01701d93f8614a87209fb70ce419a81891fb53f7e1878335074f0e941d380749fbb0c4433b8339066a1a8435181890a463f6e15e80749fb3218c48a4fd785260dfc171871c9fab1b8c5ac4fd386a20d4c0264fcf8b7a16227e5c30f1f893f0e40087fd075a1d227decac7077620027ddc56f0b9a19927d8c6df1f5f09243644fa587ce20927c2c8310f060f944114f4599be2d1c79fc1af02191a3e01280230d1d3c9e7f385ec9e1326cc0088013001e248a77bc5590bea24aa778c1c30bee1932775c18901d53ba67578341068608e407c89fc9da728145178a211322287a757caf915111f7e37187df010e09440f88f109d3b17c44e94e8d814e028c13f87eb04f539fe1c483bf014e028c206831f068207ec105822d04f626da4bbc82f12ed39f60e28e4598461012720c2f310fd31ae2268c6a9c6b10ec2cc44b7889a15ec7a2843b038a25cc498811b0242165c07a84b71906144423088d311b6214c43781ff0091385622685910182048442f84b7138d384e392878b1c1b20141c4840a994f094c25a8bc91366172465389ce9c0f1a0c18d80a7014601947038e0d13be1ac4116827f0d5a07ec11589890e9e1a240f68bb09c1b1f3c33c877717461b244e7822d06820efc7db88289c0f120c70389df0f9e19e43bb86c69c0f028c054848309ca113434180a700ce1a1c345872503f609fc63e822d13c61abc3a7878b157a11fc40285d50712309c4d9400980123ef26ffc0091f7537be0048fa49b6300247c24b7180122dc26d3c0091b4d2ca60048b289b5f002473e474580121d126d2c0091c6935f60048e149aa300246a8408d801202326a4c0091bdd34fe0048e1281170024045403b801200ea047c009011d00f6004803c9a630024706403f801200fa677c0091af932ce0048d3e8e9300243a44b2f80122cba5aec00916b92c9e0048b2695e300245784075801201d2575c00915d52b1e0048ac695cb00245724ca7982a25cc04c89310dca1bdc4ef89e3167a329c2498c76994f2cf460a8973013224c4356859d0d621d5419f823f1b3a3b1a63bccc318a30f241e08c01810621ea5e4c09912622e3606781c5022e048475a886700912b5e31489d28403080443949778152029463b49659ffa16023d6c009007e00e448889650e4a2f2448f8977171a2b5c00d8cb30b22139468f87ad10012b5e0048bc9123e00fc4bb8b8d12ca1c9401c8ad7196613942908c00973f12345d44b8d80122e344008965179234742c8803d12ee247c392808d00721a240fd8b9f00de03a44928ca3123a09fc14087af084e0c325cfc00912ca24445634b8d801225945e48d1d0b222444653497798a22f244b289770ba6175c3f28d1d171a20024bbc00918a225944888b9f100225dc26b8591194f06245634977973e20046288bc912ca1c944888cef194e25dc2e88d1d171b16440c48b8c9a3b148c23d4cef8e8e347c673c47b0b21329e00489290f861f1401e803f19ce006a5cfc00918a22f2448f89650e4a1f0c3e2803d007600fc3d3801b173e19544bb8ca713022cd44948ce78df6156c67786d0994f00246288bc9123e25943d38b9f0caa25dc3e187c50b2a37bc40d88311afa25e437d85d509ae248c635c591038a03041a34c5192ca16245e4844d1bfd30060048bc9123e259404787ad0aea19645cf4bc98e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x26420386ad090614c424b85ad11c217044eb8761048222023b0c80507121ff40cd81950c1227ac41884051385101e16687610336065420389eb1a5218242e089d6880f1c9440283890ffa318441889e313861e2c20347618a6a16544b98099157e21dc48185a51a52184a2d2c725100a0e243fe85c90b8226cc4eb85a513c6318442389eb138620446e945a59a0a272c33989db013224c43c487291ce6169443947178ce6276c68289cb0bfe07cc35487c1011203c40cc85b10b6e120c22484b1099e1ab435885c90b8214d416689b313ae1c5c3458457180d1c5e1168d05139619cc4ed8973014e028c04c893103f6078413f8ec1136d07ce33989db1a0a272c4b980991262273c59e81f3138e2cb442a845d091a2fec153857f0b061ab4358859d0ec205ec1668f5083e7022435487170ce634140338d930152028c27281f309c531fe05c85ec921b211c5d74717889212ca0f9c67313b634144e589cf013224c40f98c7f0e4a20141c4871713760ea41d989bf13860f0481b8403054640fc2bf868b0a2a21d403088ad121a1cac81682f50d5e0784107503f98fe19cc39288050766270c4ed8d051396273c1d489bf07822cf44b980991262115c66147178e4a20141c48717063d40f615184028e2f19cc4ed8d05139625cc04c89310d0a0a9c102857f0b06145406880c910ea21c442d88e70e2d31fe33989db1a0a272c35489730132021c042893101121a1c344845f08ae1a0433f8911015631fc81f903d1ddd40fe33989db0d0219fc48880ab03f6103468289cb0d5225cc04c8931207e270c82089b70dfa13bc63e9037079a27aa820c40d1a0a273c59e80a9014e02940518099126209ec1a789b30bc631c407c85ff0cd620bc4f5860d16160d1281fc673081a029c05283b3175e10b442383490df931fe33989db0d0219fc48880ab03f634144e5845708be10344b9809912620efc81f89bb18fe26dc37e84ef0e6240dc3fe88050826270a63fc0a70146021c042827b069231fc1fa503f9a0a272c33989db12e60264498903d92ca1ffc2be817d064131fe682840d010e02141a78c7f1e52178a0f9c6a9010e07cc128502d8e4a1e2c813c8050712100a682c67313b6021c0428089205a11342228d050b1a0304340891101c2409c7774d0580ce19cc8168b330b76273c2e689d709ae11344ed80a9014e021c04280890d0e1c9481e89eb0c7a180c68e89e313a634143dc503d8ce6276c33c89df205a11343438725100a0e243fe868b03f6019c59985d5136617344eb84d7014e028c63e883113c6270c0e28e1308161abc17a822d17f940ee73f8822a05b0214043808913a61644340867f12220224043808501c23bbc05a85f10e1a1f8a815c599092612545db86aea0532b5c4f54ef99df2278a812cad7198d408e41687baa03f02ac04c8931020e26cc58583cb03721012807c1650709402e22680a9014619d422489db09c611744e350038172400a035c7c10b92041c0354ffd9602274a642c25104f531ee30a89d291e323c42af440d881a19cc4ed47bf8bfe3ff23cec7250f21103664289e30f7e10343f280a9014e31ec64289e30f7e10343f2879d0ff91efe64289e30152029c3df87310f711efe64289e30152029c383883f0f7d341638985ea990b32144dd87c1010e02145988d050ffa200438383a9201627ac1f68822a01732144dd8d0510023a761d48cfa9a0b34144e788411056275c4f586031a3934162068c2d190a26ec34387250ffa201441583a91a093216341840d014e028c032831b0cf21a04642822b185a1a1c3458725041626dc3fe87e90fca0a12642c9cf13be1a0c033867f190a271c599848d1d3a1ff44158ba913d53a7618d840d010e021404487250e1a1a1c22e89cb0bae16447818e9c990b1a0c20685d3190a1be43f28ead9d5a26da206d00b13c6103441589eb1a523472805c83f08193fce31d85b09df334744f54d93888a11fa68eccf70fee34744df4d298f82021c04280890bfe3fcc4e785ad0b6211244e985ed0d0202e44884d1d8d0219fc48887c5010e02140448813077e274c0b28cf90be12bb60b285f08d23094413f440d8f821fb420686910ff910364ed8089010e02143e087ed0fe232d44f187fd0e4a10344f58cf715da3bbc7b589d71832271c37c8d28996b1cc43fe440d8f821fb4033840d13c61b9c37989db138e2ccc2c4901b13952d7e06081209667111423d4aed869a0d444e18c79136d103640087c10fe21ff43838823081a270c1df83891ed6275c72989b706b6374c4d94977888a34721c9c97713a50e460448087010a165462d8d9313860d2c7778cb5136e2b3c4f587cf12e6029c05280a3013224c4599883113c63dac4eb8aed071210cc1df83e306820d0c4df822d046a03c40808391072604fc70e80c10646082c12a89db0f3219c45af4aed814a028c042831f0642082c06089db027e19c457681109b271f5c2ca8c5b196a0fe41af8d931df226fa803c1110b3602e42ff90038bda274a6c9c59518b61f5c65a83f906be029405183c1068603c409f83291b253be61878d93959e336e57a89ea996b2b3c4f58cb513ae20bc7b54cb5959e27ac0448087010a165462d834f1dde0d544e18c6f1666278c1cb8395071230543e788050e4a19e44b9893120663cdc3c8879b0e9e0fec5f286c898df) (q (ReplayFast.packedGroup 6 0x17fc3338393139e17144d985c1138e16e44e585f9100a0e245f884f28bf31c9442a4393814a02a407a882f108a101c2ff86671092021c04280650112019c4e988a70726272c2e885ed0b9a17ac281847b187e16443888f0315760fd46b5439381ea20bc422840713d6278c305860d1092270c3208393100a0e242fc8113079a2b5a2fcc0f50112021c042882f13d60e4c40287f7137e0ea4777838917e226ca1c9c0f51092270c05280a9105e211420385ff0cce27ac45389db0e4a2ffc2ed8c0713650db628185ea81eb02a4052866b010e02140448e5506da0e4c40089eb01ea13ce74e89ba81eb276c05480a50cd60e4c400838913d61ff439285ff1ed6190407a89cb0ba217344d989c70d123e2c776872512e624c4102820d0e62216c4f188e91f1a13cc19088f91396026449880c10196164443a85f9089a3dd207ac0a9014a19ac2ff8f6b0b3620041c487fd0e4a21544b980991262271c2ed89b301ea033c5fb8583064a0dcc22b87ff0416215c0bb886719eb01240904c7b845a306a1c9c087010a02241c94c6f8da21b1c1378704987f0294054866700ce17348008ce6914f029405484070bfe199c42489c3114e272c2e885b91366273c4f58c07879a2bf2453c4071092278c4e189eb0c8236f41c483cd0806101417982f5032a0e243418087010a02243fb89bf07524014777801d17e20c7c5e588a695af25cc04c8403080a40dc1768f42880f21244e189eb079a101a38bc0cf1365101e4f5840713b601ac04380850112204c3fb874f0e6e26fc4e9871d1b7a0dec2f686550c2a2b3c4e744079092270c4f184070caa0f347ff88130ea21d5c1a1900513be03c438b89b301f2273c2e085b90fa6271c4e585b708ba2154241878909751c5e4b98099126217142ed85d1139e271c4e5810101fe3bb45968abf03c2215a227c1df122110361d48c42880f02a40528087010a02243338acf06db31ec4e7406b99ea101c20689d70e2e27ac22787250ffa201463088310712278c4e1806b136607ce0e2870680d70db438b89eb0d0219fc48881f30d52021c042808915ae01aa383c4290ca1113e20689d70ce6276c68289cb06da101c0f98973013224c434388550d12117c22b89c70b921a0433f89b3122202ac38389c31de20714641844f183e15f443a812110d20122383c71713d619cc4ed87c1010e021404488310ffa20045d7870720763bba38bc4071a3a278c38b89c31207211c65a47178ce6276c68289cb06da101c68e840d13ae07cc4b9809912623bc438b89c70b9226cc0e28c830bea240c343868908ae15f460f81210d0219fc43a891110d202ac227804892070db40f98d051396101c68e840d13ae3bc438b89c70b9226cc043808501121c9440283890fee26fc1d48bf11ddd1c5e20689d70ce6276c68289cb080e02644988b2d10aa397c2d2c2a71cdd103633989db1a0a272c1b6840703e617044e388550e4a1ff4435840c86db101c0f985a506da275c7b5861f081b211477c436d8b4a07cc33989db081a1aa468289cb0f8202940518087010a018c0448717138e1d8459688550b661c9407887fd100a0e241b68107187e3bbc077820b028a26dc1a1841f18de270c37d83cd120331844f5436d871234144e581f3010e021404489b317e226ec1d483b3137e270c1b690288e2f341433989db0b4a07cc0338d930152029c05184eb09c6120c2d486ad0d6208b438b87fd100a0e244808903047226dc13d86f703f6278c344831f0f1626ec1c483a9076626fc4e18cb90805240e4d98389081a107c4e181c5080a0f044df83a906c124061c480a50146021c0428089028604fc060833106423bba38bc67313b6103468289cb00ce364c05480a309c6120c35886ad0b4a07cc2d4844909d61aa44b980a50132021c042893101121c9434386890e2e26cc0a1813f0d02244439880ab01b21bf477783550ffe2f2c4e14717896a1a0433989db081a34144e587250d1207843438457059a1aa44b980991262244439880ab13c61bf442b875304a6219c55f804901ee06ec08f45a583e61f042d685b10892169434089108b4b021c04280892005101e2ff81f30ce6276c3548d0513961f040448407138e215439287fd100a0e243b085b70b5a1c5c340867f1092169448889c30d5a1abc243848b203d1d8622484b08e2f07cc3548d05081a02242f386810cfe01ac48845a58ffa211443589e319ee27aa203c7170ce6276c68289cb096a240c203868708ae1694480876103c20d12480c74f1a0a272c2ff87c1010e02140448d29201627ac410882910621a041f68ffd12211d8625a85a50a6a17fc0f9859512e602640438085126202242e089d70d0219fc48880ab10ae216c46f84970d620b34440876113a6184e38685ea8b4b07cc2ca897312621ab43578531092e078446f88570d0219fc0558910880f240c68289cb0bfe07cc3e08973013224c439282a7080e1ab435784830a6207842d685c90b8226cc4eb876104823afa203c6731206276c3428d05139601b429a87250bfe07cc2ca87c112e6026420386b1090616b42e085a513ae24043b08abf0eba184a481c4b50ce6276c68289cb0bfe07cc2ca87c10d161a2422f845712061ac435784830a62125c2d685a511bd240e33989db0d121c9468289cb0d16115c22f84b50bfe07cc2ca87c112e6) (ReplayFast.packedGroup 6 0x23644d9802b13861a0c05380a5074630dc6558433108e278c0ba80c1019e272c6218b988d870834150831e82eb0224043808506523bbc46c89b3118603d44eb802b12e602644988323064208346218ce719f61e4c3cd8da11c3a22040ba817d10d21b0a67dc9730132363c6a54ce78aa61d5c3c84cab8056270c20b8800986f022404380851dde0e8c05380a501460194033842d077e2bf41a089cf045a09ec0fd822b0646325c00c80c1139616342dd8ce691b300ac4e188d9136e0d5461b48d98112021c04283291dde1fdc01588d913960264498820b19460c7c191868b055203442a5c5130a9530de0448087010a0ca4777802b1386029c05280a3186e07ec10589b704f608b41a08345077e03c42168d8b0279236646c8089010e02141948eef0056270c05380a5014630dc0fd820b136e09ec1168341068a0efc078842d027a0e2467b4c37814e0294051831f06460e240608d170859236607a89d711b216fc4e786030baa271c776857b02260224043808506523bbc01589c312e602644988355136e082c18f832302f23b8401088891116214c118834107b20f6c76f48d98112021c04283291dde00ac4e188d906aa32944db48d9814e02940518143028a03c467b8cab06850ca601589c307662014194802b13860ecc61b88d900c63f2c67d833b01da02d467e4cfb861e33ea7e5c725195d30de46c83290056270c1d98fcb0e4a2ebc20b8caf186d3f2e01589c31eeb0ecc40248d98056270c1d98809014e02941a5842d11b20cd40fd894d98861a2246cc087010a2532194c02b13860ecc40480a7014a021c042832906963f2c7ba4329936600ac4e183b31886202448689e31fea113446c832918762f9a46cc0f513ae00ac2bd88d91ffa277a46cc7510d122ea435787930f2239e421d82c5053e095417b855b08c223644634ffd81ea275c3e98951139d3fd601589c307663112194c0a7014a021c0428deb0b220c3c1948f7587ee10b24d5c01713553dae00b80ea9ea3325c4d94f0f874633ea77cc4e9088211fa76ec2a30552102a767c5150a1e194a760c2a1039139c63038edc9c8305f44394d2990e6219c0234be780d61f1a227c0f51ec100ae07a89d712e6026449883cd005626dc5f3844f102640144f186070c1208d417a8c791cf221f425c8d058e5221c25f3cbe713be1d3c0358d050f9634a43fb8cf3137d34a63e5802b136e021c042806b01123bbc3fb820b137e06fc38e88051a3b0ddc3e34d0581ea00ac4db83cd07f2202468289e310a20bd481a4d05805626dc043808501123414777820b19463c3c18f4d058fee26fc65bc3a918b71cc44024be7805626dc5e1c3cd15f12d9605380a3050a079c141449b850a0a0c0f3822a805700ac4f1849b0e9e0214043808913a60f3440483f907ea01ac398871b0e3a140c57387f7068626fc0788295164624447778317017e362c1c04ae7810a018c5738015052a059a573c08700ca24440b2829689e7111c258449b8056278c227c3cd010e202404283f907ea01ac04488130fee17fc4df89d30e6217ac2f6850302ca13cc48882951ad61c741bf8eef0eca0e2457389de824b20fc65a402b84a60f3407a89d70056049422789e70f9a273c3018812889f1e1c1e680f513ae0fe440487d710a2204c3fe88010e4a0e243c886470809049607a89d7101225cc04c8087010a02243ab87590ea2277c3e9863d0fee126c4e989bf110217ac2f69005116a140c0b2844f048500ae3c383cd01ea275c1fc8809024a214473880f513ae0f3434189b30056272c5b28343102603c42ff8603139e16fc2d84b65936601ac3a7875113be2d944e785bf17863fd25b2c0f513ae01ac301859917ce4012015c0f513ae01ac2bd802b139e180c567859910261784241874f0ea2300c4ef402b9366094c2ca802b138e17245e1834316ca204a5e1c06b0e9e1d444ef86e51745126e1e68609037a2f0a015c0f513ae2eb404c89310ab6117426184bb008a219443388dd0056126c3a887911cf22bec39485f710e500ae22e80f513ae0264498802b10aa15fc1538e72824b1e1c07a89d710121a0c03580a7014a028c04380650112049462d8cb713660d6c2e5814519222d645c486e3138e277c3c2875118321c9438e880506660ea4758827a996f316c341812513960f3407a89d712e6026449881c5196e181c304840508120a841768abf1ce6194c2ad8e1d138e0e5c37c85c716b226ea65bc3cd00d6204c3fb874f0ea226fc4ef86e30d921f1c3638247062e12ac4884c5b81ea275c4e7860318b631c44d94c5b939e0f341ad8c5b0bbe271c07a89d70c0601ac4098bfb0b321d3c4ef84830dc61b1a642c7590f3104966828125139e301c4d985d706b6316a092c0a70146021c03280671f9e16f4695847b003211042d98125196e1fcc11586e3190934161e6806b00c6174c5c486f90fe60d6c4d98afd139e34ac07580b70f8d33de060832101ce26ea679c30f0f8d324605280a300c630fe0a28143016603ba5ffc973013224c45ecc2ed1c812b5e392871a920f01ac033874f19221c7428189951e75184643189070c212aee29a8ece91f3010c5ec48e980c2241a453c06b0bda1f1c1878cf289e702f46798407862a24421c9c52b0a6a1e4207ac0f5108a20bc1c988a713b50e4e07a8845105e27ac05280a9080e))) (q (ReplayFast.packedGroup 6 0x273c25980f909ca167424689c684af1f2405380a30fde1fc43ef827a846303d44eb81c5005627ac4158329100108be07a89d702ea277c01589eb045e08c45b989c3038a095c356825f0e4a2014194c389075210141e089be84bf1a2412f868684af08bc07a89d702ea277c3eb86830f0e029c05181c51c261a2434381fb089a097c358822d0b22162463580c1139e04842dd82570df62ff212fc0f5096e275a118c0f513ae00ac4f58087010a0224777823104be1c943fe883113860714709425f8112021c0428eef045e03d44eb817513be1e1c65186890d0e26dc0fd844d04be1ac419489c3096f071425b8e15139d0ca601589eb10623d24400425f889a022404380851dde05d407a89d70fae00ac4f58683014e028c116827f0df6164442f80c1139e31ac4e188311f5508c6117857b01ea275c0ba89df12e6026449886af0d5a39e41188ca30d121a1c3c887931ade083421d855b0aa60b1423088d311b6214c43e88c900c203ec61582f6846303d44eb817513be39e435686af005627ac04c89310e4a1ca440287fd071220c44e181c50e0e00346e98f95067e30aa117c087010a02244e5822f0e9e08c477783290e4a097a194c17513be03d44eb86af10aa1e443c98553058a167a12fcc2317e108c607a89d702ea277c117874f1cf21ab435789cb005627ac04c8931063608c439287290ffa2014418838913860714383800d1cfa102c7ca878f0bee194a118c17513be03d44eb86ad09061abc4e587d7022602a4051868910aa1a1c3c887931ade271c22684570aa60a7c12a820f09c622a42f188dd0b2a125a117c9cb01ea1f5c01589eb022601ac05480a3010e0214044822f046226ec19486bd0d0e113427185e30fa237c43e38c3b061e097c707476d80d6021c03288050e3a0ea46f882968d7b00ac4f580f513ae1c943fe880510620ea44e189bf078239f2194c0f513ae05d43eb86830f0e01ac05380a3010e01944e386fb10aa2cb42ad845d0e4a07ec73d871d100a26dc1d48eb104fd08c64e580cf04623a844e3423181ea275c4e5822f0fae00ac4f581130152028c0438085011212d41188ca30d0e2f2422689c309c620c481285e2846312d44e580f513ae05d43eb802b13d61a0c3c3811300d602a405187250e362fb427284e30dfa178c12987d11792270c418903b100508be4e5817513be00ac4f5806b010e0214044806709061ac435682cd0ea608bc19484b5093e08c4777859f0e4a1c74573871a8b3f03d44eb80cf06e625cc04c893119461a241068eb51d7e219c0dd8cf4865301ac04489c709e62b5c42a4231805627ac03587d1093e33b2117c483010e021404489cf0966166422387be82eb044c11889c702ea1db44dd88d90b3e1b9419486bd0462271c11784a718391af601589eb0f9e01ac368808719560d94126801503e2079c65943298d7a1aec194459f91b205d411889c7005627ac3e781130d061ddc2cf4c1b8032093246cc231138e32744e7822f18351db611889c7045e1db44f38c9d18391db601589eb0eee05d44e58231138e1f3c08986830fae167c3728bc7136d167e07a806b0152028c03386c7174612842f1847f09d5153e77c84ea82eb08c44e3822f02ea0d1212fc50313a508c607a89d70462278c2ad822f005627ac3e7825f138620c42a787910e9e302a2a7c089010e021401589eb10622ebc7778725100e39fc103425f805627ac07a89d70462278c2ad87cf038a19442ff825f0e4a1ddc41483bf1c89097e07a89d70462278c2ad81c50ca217fc01589eb045e1f3c3c8874f15aa20a2118c02b13d620b401589eb0eda1f3c03580a9014e021c3de86df136e08c4368824d03e200ac66d42318906010c07a89d7045e00ac4f5825f0982082c2cf89bb139e12ac61d8af4845f00ac4f580f513ae08bc4e3822d0f9e01ac05480a711b21b443648483186e1b7c4db8231046a010c26084bf0a9e15542288d8b023e071467d89c30e4a20ec3dd4d8b92e6026449880f701e62b0267dc0f513ae25cc04c89310376070455f898d10e5167e07c859f0c8e047a61bc22f045a01ac01589eb0f9e2364368808900ce30dc392871b0e3a111c2578ae78a0a18a457385ec986f00ac4f5822f138e03d44eb89e30ab608b403587cf11b21b442418c370976116c22886830d921c1412986a912e6026449887910f360b3467d81bb0382345c7d489cf095635bc12188b310e6215c15080ab1f1624446f889ba9adf07843444d1792e6026467e4cfb805603d44eb822f138e278c2ad8c37045a01ac4f587cf11b21b442418791059a12ec22d8cfb13861a0c3648705014e028c32885ff104220a420b8caf04f533f67ec876299f71e6c4f587cf0d5203d44eb80991262071417986510ca617fc1c988290ec60efc4878e41080932ae01589eb010e02140448831040e2ebc4008e7f1ddd30de4f180f513ae08bc4e3855b045a01ac01589eb0f9e236436884830d921b8c6fc89b691b300ac3bb89ea865301ac01589eb0f9e0ca2117c22f005627ac035822d0f9e03e446c422f845a08ba46cc9cf094e0ca63bb86d0845f01ac01589eb0f9e0d0c1df877710521b442ff8483094e167c4e7417581e203e45a389ce80570224043808506523bbc07a880902ea08bc4df89b70056270c6b78ca282eb1fdc4df82530112021c04283291dde) (q (ReplayFast.packedGroup 6 0xd041df900513d61f446ab88230f4e278c05480a7204505d601589db01ea275c03580650ab60bac4f386ef0daa3f3c4db876d02ea270c17a8d0b0f321c943a78af10d4a07a438e41758056276c39b8089010e021477789cb0056276c035806515e21a9400a81fb192e05d44d9476d93be26dc07a89d71f9e272c2ad8ae713661db407a89d712e6026449882f5038a342c3cc8c130ca63b743a987551dfd2b9e3e6802b13b601ac05280a306a6172c0a28b311386342c39286a513770cbc3e3476d9662270a175c0f50fae1e1c3b6872513760bac56bc8510ff90bae3b687250056276c03587d1100a1a940fd838900d6021c04280890f8e0cac17549bb8eda1c9407a87870056276c0438089169636f44dd83b307461e144df86d91ec11db607a89d70ab61e443cd874f0eda26ee01589db00d6021c03287370e3a36f435281e907460a5a3b6c02b13b61d3c035806500c6270c17a89b70db2277c3a889eb0fa21cdc38e8dbd0eda34741de48d9932a1c721acc0f513ae026449882f51a16315c13190391a5105d61ac806301de02940518085192205d409e48d385062d9412848a98056276c05380a3042e07c413f4865869e0ce23efc22306920cd23dfcd2b01662e5a35ec7cf0f8d0bae18f8eee845f07c4126402d849a07c43e3402b805627ac016882b045d05d62e58110805b00b401589eb045e20c44e1868300ca0bac35e83bf078226fc0ba89bb075235ac18783350b4f07a41144175805627ac117883113861af41e089bf077e20b44f182eb136e0bd40168175136601ac05280a3010a082c12e831f064608b411c83890182277c09e81450f9e1ddc3688ce90b4e044235ec2eb136e00b40ba89b3014a028c043808501121af4777820b068632f419146bd805627ac1178831138620b44f182eb136e0bd42018389081203d44eb802d0d0605d44d980651bca201406080e70e4a272c68586490b010bae35e822d06820bac4df802d0f7e26ec1d4830f0a9e0cd23dfc02b13d608bc41889c307960f2435e822d005a20b44f18175136603d44eb8973014a028c04c8931068a03c409e80c1022e0c841c4839707f638746cd46bd85d626fc0168683014e028c043808500ca022413d81fb0d7a0efc2a78eef0456262418f83151b19153e0fd854e8d7b028c053802d04f607ec17589bf02ea26cc052834301e204f406083231376153e1d4894c85d700ac4f5822f1062270c01681751366029c05280a319720d041a1822d01e209ec09e81fb180a26ec199894c805b00ac4f5822f1062270c41689e302ea26cc07a89d7014e02940518087010a022401689bf07820d041a1822d01e2153c4db834f1dde30141c58c0903f60814190800d038609fc06080ad027e1af445482eb138d1af6117802b13d620b40ba89b30d06272c01085d511121bec45886a90485153e4e180f513ae25cc04c8931133e0bd411a8389071a0e3c60988051c3a3432016c367005627ac1178831138620b44f18175136603d44eb89730132153c4dd834f075226dc40282f50e4a1e6c3c98c570a5a1564609802d1a2e21f411c8865008e0982016c02b13d608bc41889c3105a278c17a809912620f2411a8403097200b41cdc4190735153e1b3802b13d608bc41889c30d060c6c1af82530d7a272c5e588d305d6271c2a786e513be23643ef87be93572e7427148d9805627ac117883113862f2c41689e302ea26cc4b980a50146026449887270e521efc43a88710182032409f80f1068a3e7411f875310b6124624886ac8a9f02a405180670a9d0bae07a89d7045e00ac4f5882d13c605d404c893108ba156c261885505d60112469c02b13d608bc41889c3179603d44eb831b06be094c41689e302ea026449887bf0fbe1c9c394887310ce01144548c59138d22a601589eb045e20c44e180f513ae329c70346bd805627ac117883106360d7c12989c3105a278c0ba89b301ea275c4b980990d7a0e2418f8cf70b1a16fc2ea89cf138e30542ad858511521a1425d84c30912353c02246bd900a1c9445486bc91933cdc3cd48a982ea26cc09b8b988d7b20143928f9e8b3f030419e44b781ce164212fc2950e3908be12f89c70112021c04284b71dde3ab425b81751366167c1aa86bd045e272c401c5d50b1908be0158089010e0214777822f13c6270c04c806500c624c45e58803100e0e241de831f06420d9c10687df0e4e1c1a401cbcb0e4a1f7c190838b0f7d1f7e4b98099126203243ef857f0ffe1a223efc57d0d0d1efe5e580f513ae00ac04c8931022e16042fa870790f221ea2cfc4b70b3e1af60608089010e02147d58eee8b3f0224043808502ea26cc05280a31af6051407885c9200e273a25bc22f13c600ac4f58b731002270c1c483a9137e267c4db817513660d3c4df80a7014612dc199827b045a34ea25bc0a502ea26cc1a78d7b01e230f2194c34f0baa039c6db425f90020e243fe872502ea26cc80d89cb0d0e113467b859084af21f424a8fa88463101420582c7039105d60ba89e3045f00ac63e89ea82eb00ac4f5822f13ce20ac3fe817516e608c44e141758e4a044c01589eb010e02140448eef19461a2434389b703f6095c0ba8683014e028c031806704fe3a3437c89c708ba272c2c689ab01d505d6226802b13d61f240ba89df0152028c043808904a209bc00c87ed185a) (ReplayFast.packedGroup 6 0x287a4dbc1bd1e6d26ce2e380a892ef091c14049738b8616b24b4ca430416281a4aec1ad07d924c605c81669223117466849078056003c6d840ef820e03bc0a249018a6e14642ba48d38c6222a63be88208fff1dfc41147e189661dc627384e90a3e11fa3b6c04b05091c5e17080638056018a34cc02b030201d2277c02309dd1a5601187fe8d2300dc7df41c7813a071a346c9631cd516ae3a18cbe89e7152470844b78fa22e92227c7711f61101e01b8f9087fb1f4c75143918cfa385a1acc6811fc10c763bb8968821f1f243f040f585b23ac2054c53f09e5029e34a8976814b07d457440a383d2257204cc0b91f2502260158011001e004c490408780560044007801312f10216346806b8056003c009801119dd01960158ba080c700446d7402b889e01944e3802b13b601ac03186ed0de21ba436b89b713c6277c17a8b99047209740fd86a5089a11d426b871680cf089c3524063889e0fe40448087010a101c7778065138e00ac4ed80f513ae01ac05380a501462404031869913962f2c05481130b92273c60a84b7089a160c2bf80c10bea019c35087250eda278c04c831d021e1914324859b01e204f41af827f045a0d041ff879a821f113c07a89d71a8a2ffc20540998112021c04284071dde113c07a89d7182a2f2c4b980a701460264498831f072a0d6473989b704fe08b41a083c907fa351455f40678112021c04284071dde00ac4ed81fb0d3a019a054c4071366022404380851dde00ac4ed806b019e325c0fd86a3089a160a031c90113ce02240438085080e3bbc03289c70056276c05480a309d613a45a2844d1396018c25389cf0722043c66c4063920200ac4ed8065138e2d1405480a309d6113438b844f0112021c04284071dde11a427483f9014e02940318fb511a60d842d5813f018203bc191801503f61a422d5c06b020e16ac48888a90f8d1c5e2278089010e02142038eef13960fe41af858319221c5a480c02b13b601ac48381fb1201241e01589db0112021c04284071dde01944e38cd71396274c7a8844f01ea275c01589db1996278c03289c719ae101c2ef8c9106b626dc4e189df193a2d044e7882b13d60f3430188131732241a4e1c02b13b6332c4f19011089f01944e3802b13b6113c4db86f11386272c34ccb990d31270e4e1802b13b601944e3844f136e1bc40448087010a101c777806b014e028c59881fb050a1a8c1aa844d181a26ca598c089010e02142038b64937f314c18f48d38056276c03289c70de2029c051808711a51a6603289c70056276c0358baa889f270c59889bf04a61a64203844e9663270c1d18b30973b18042cc4abd8ea22c62203c407173a270a453c3d70681101e01589db00d6101c25b88a712032e6435048a78056276c111869d136e20141c483a9137e1fdc4cf89eb18c2278a2c2c1c5068d101e01589db00ca271c37886e9136e278c5cc880507120ea44cf89be80cb01943b6890100ca1db42038e9d1009101e01589db00ca229c4e18087010a022477784070dd61b4c4db8bc313bd101e01589db00ca1db403586a102eb07ec033cfad1009019601589db02ea019c23785851732229c07a806b00ca018c40287fd10a2101c3e586d50d421f1c67681eb077a0c5c488440793c616144ef8089096a05d45dd80f5114e00ac4ed8b9900ce1ff4428880508de275c2ad844d17fa273c2de8d2b00d6019403187cd0b661f1c67680b3080e0ef2033c17500ce12d423c8443002e03d42c28b9900d6021c042808913a6201455e87c717921f3470085ea979316145cc80f5114e2b5a55ec08500c631cc2f8458597322af44ef80f513ae278c2ad8175089a309401589db02ea30ac23788a7166201ac03280630fa22f246768585062a0ef2615c0f513ae278c5cc8abd13be2cc42ad8175089a12d4035808700ce11e400c84430e422ba4615458597322af44ef89e301ea275c2ad8175089a00ac4ed806b08de1614615cbc9184b273c5fec48d0975161648880ab17322af44ef89e301ea275c04484b502ea2eec45389c30ab6113403589730132021c04280651262019c61d831701763bbc4df829707821c8438e85050e9e2d3c2c284bb19163a147df89ce957b05d4035808700ca1ddc55e871d17fa2bd260ec1bd18492ff60fa8911062e0a5a5f3c8430ff92f263e887c6973b00ac4ed8acf876636f2453c699173227ac78788048d332e645a545e181860c8a0bac175096f00ac4ed806b17321a7a175c2f518ad05d601589db02ea273c17589e70dce1b544f189df091a2e7c4f587c9096e16640438085011217fc45389d2896f0bac4f38175139e00ac4ed806b173a00ac4ed86ef136e1b544ef848d00d61a644ca871d0e9e3422175c0f502ea273c25a802b13b601ac3eb82eb0db22f2434c8bfd13d62b3c2f085e5096e32244ca871d0d722f9a5fec02b13b601ac04380650f9e1ddc38e899503d20a5c1878b56979300ac4ed806b17390bae01589db00d60bac5cec6a5173300ac39b89da85d70bac01589db0fae12d4381822303f60224043808516cb3bbc18f8389166300ac6de89da85d705d44e789df091a00ac4ed86eb18bd05d60ba82ea95cf005407542eb8056276c4f186d313be1bac4db823906820bac4e1876d1696211c62a89ea8edb00ac3a089da85d700ac4ed89e30da6277c37589b70472)))) (q (q (ReplayFast.packedGroup 6 0x287a843cac91565420e2639082a10b290c3fb8aaca10711042575081869e0cda83fc00f003541f65e58e6e8f771f643e3440f908e1eec20788069bab004c0078dd508fd1eee42387baa0f7060c4985063816a418a83bc5b30c7940d681a8b9920ee004283cc5a1095d41de340906aa0eb0fa41f58010a0e7414c1f7506f8642415c83780cf20e32be4506506f95f227b2836ca3b17e227c2835c2e305b61c72834c84f0f75419e40e87fca0cb06c40d485eea0c706040b35061842a07e282fc1670306201282ec4d70b1941663438a42a06b40d404a809320b20fda82dca17148a29647958a2ea0b32d2c1f65057953e291452c8a2f1d4e27f282aca4714b628c45508ea713fd414e5ae88049f8b0d2c7e25051946a28746408aac9cd70d44735503fa07e2a1a827ca9f0c062a22826cab71516180c550504b8cfa2c72822d045151d412654590478b322abc2468a6ca08b29c45fd8ab2a08728747298a5e849f093c0fc5035a06a3c9a820c8050ffa0e8c428503f8c062a7281ec7d50f8d40ee19a833b069e03b281ac375100940a61d68074928325043a88679124140961878f02a0471f4c2d9501f96160d0280dc7c1202301c427e8ac70e35402e03a84fd1a4d2cc61d38b30a00f0b7c1fa5003834e02e4088500187a60f5455f4ffd84460d2419e4ff58ce216cc2d885450ec13d260088f489d570c1c36f828298bb0c3c62e4b3984721abc2998eab068a0d046d08497032e2ce274ece9d06753fae72a878707123d1c23b8b5d14be21446048321187a030408a858d0ba2280a7f0c46509ca14642254e8d80ea0ebc7464977842a25da7efc7c706220c4c01f43398f8a0ce27eec6710d8e1b4436c824c8217042c2db4fdb8cf21ddc5d14fd98ce21b647e9c217164933262268cc89f9716fc5ea4fc3843e0cf27dfcccf0b6212b408489069783070c0e28bc09f7b219c02249b7936e10227d8c6710db21b22756c4a71d593eb65f684e49f5318cc7d44fab905a39327d4c63100c53e760b180889f37231c1184f958caa16227c9c6231fd93e46255803e9ebb12ac3684f5196ba201a722c7fd1c8a3de27a4c00f00262562177cc2d05de098a062c0c509dd3c3e3bd8779120d3bfe45688749df3140c6354ef3895612b4007803e9dcb004c007801113013b8e686806b0d6e16da159c28305020acc1864edf80ea11dc2c44ed580e206142b986669d6b19f433d803a996732cc076806f04513ac6021811c9d5b1b94367414b8c36052a751c1f103d609fa74ec313062225620fbc71f0e3607dc14b4e8d81c60cda1d7c3b1075e01d2742c5ed0bd6057427e80749cff1f342de85ac9b530eac6d44b95905e2e5273ec66f1f361992014c7cb0dc200a2735c2150669393640087fd1c8b1d1c6ab4e418d9239343664e1d8e4a3062148c2910021385e36886c90dae12ba70ac78310450e861c281a902d10e7e1d0839f00e9384e4028e11875a381e1d580749c0320043fe83ad16e137fe4168d8c9bf321146c64d73855240f2616c2a51ae51d9e2ea858908e2163434c82991b5e119c4928ed5145a03942268a1f0d022b1c14688050e3a0e241da8a21185a28ac3a781df137224fc3fb8a350ece1ddc5188a2f0d1626441e0820f080a22bc0e18e7910f130b62ea8daf0b12163423880e50d3230b41d58def958e2012616ca1f1c0a05ac594882f1d990df61be8c2c9b631da43b5800e9b5f036c401402b80563faa6d5c02b1fa5369e0158fda9b4b00ac7ef4d9b80563ef26c6c02b1f85362e0158fdc8ac300ac2b04009805600226bec02b1bfd355e0158dee96e300ac5b84d518056369a594c02b1651348e0158d228e8b00ac3a24d4f8056369269fc02b1af934a60158d509a4f00ac69f401180560042007c02b001d004e01580129a3f00ac68f474980561d22597c02b165d2d760158b5c85f300ac17c4b2780562c9a026c02b0099013e015804e963700ac58d4075805601d2575c02b15d52b1e0158ac695cb00ac5724d1d863e0c8c34581790a2621d268bc20d0d120aa418f4d0d8056018c0078013002200fc3674d038e621c7a0a4c8750292220267dc2b9045533de15d833a99eb00ac0098ee299db00ac316862f1a4d33a6291859099b700ac1118fa10d46148c7ed495d956e0f3452d45b58c3e2e5466382e307da25740d185b5099a19b21d3c02b074d3366071834b1bc9335e44588a099a300ac563871c999716b42db85c9021932fe015807509f217aa65ec02b075a0eac1ba807509fa17ba65cc02b00263b92655c0b30219329e0d88daa993b1f0c3e286cd1bce3246170824c991316342c885cd08f531f63448a9298e700ac0078013126531ae390871b05ba0a5a62fc2f31eb931660158011001e004c48d4c378e3630dc38f4c55967a30ee1e08cc2986f1a04616c2db052d30ae0158fbd0ff9309601588431b492e6e3e58b9a97ff1f246814bc98d3e1a9c27586770096089a5d2c53f088e14120a5c02b09fa01d40ab85ec818f21cc42b80c7029602c259dc6e516752e863c188289263069c4984b99836234e25b2c6d30d912d1636b86c8966305741c24ae9809609ea4f5cb3d1985279e2a9879093c708e411f820e8aaf155c22d84ba93bf21c4819887c93b7012c2f149d787ce0f9477749cf8216022a29bc5371de5272e07c89ee938f15cc33249c39ec2) (q (ReplayFast.packedGroup 6 0x1fdc51d50db82fe33c285ec0e50b192bde2808af6a17329043018a3c9d1f3a3c52d5083a1c6418a837cc5920db1fdc7a44c378c861e625dcc6150b722ee223cd09708f230dc38d872121e201c400a90f301261e12824c18319e135fe30a8bb98bda41ec2d74acb90da186c87185ec90db140430b85ea814b11fc40283890ffa21ac6308f530d361a4c1ba844d158a21b42ff862f0c52205c40d90830f8e433c38d871d21b6146c49682af014a355c03a80f5058202340b78189030e02ac05d8acb08f21c0c2bd906f0226412476c8bb9150a298c4c98a8914a2289c2ad832109760084245888b147a0c9c55f4bb99db244247b4859b0b320c840808021111221f424a848914d52b2e26b84db08ea1bc4836486d958a11fc40283890ffa21ac6308f530d361a4c3418375089a17b463385eb0306146c49880751aae0a6487082af056a42f4668818d033e05843a7881501161f1c0ef81f11afe1c0c2588253169e41bc08990b91e7221b45428a3d14c6254c5448a51144e156c1e08c3d115f0c8425d8341015a122c2438b0a90db3ce4884831f042222bc43680451596442c5dc8a6aa2173da43578b3d0482020a565cacb153d44265118a2b19a628ba837c04f06c209ea6bfc4d709b611d43788d7f20db3b4c09f906d20de43dc8288bf113da267c4f95107951231c44fe5077948241dc52a51058f320a8c3c85103801e056c8708074a20309ac21650ff947a29441e08eaea1fb29ec5398bfb14c143ee037815b011a0a5a87ccd2f13a943d684b8c3721e20042876d06d143d428634586870e523bfe77f820ea0a30f0452d4fa38b0605ec2bf497180d60e44677447fa0a211fc78584fd1eae20145ae84d709aa1ff44b888510c363e8c2f6497188fe3c2c5f68f5709ae163406084fd100a0e246ab862f0bda3c0c190876688ff25c4876847f100a1ff482e83890caa163406090cb09fa355c85050e79926247a23fc97121da11fc23e8bed00e2135c26d85eb0be2432c49885ff0c2a1ff432e813f1e1f423c3fb8b4b951e272e6388a0292e341441ba8f0f0df6135c26d84c716962014238858d0ffa41741c490531aae0304831818910a20ef4793862910360ad415790cf12e236bc00782e5045a0c841a289cb144d3756059803a969711fc5f680710bd617c486589310bfe439c0a3862d0c5237543bf871f100a2d2c143838903b604fc87a908ea1ef0f0452750f586e20f0486eca5121b331c44f94f0fa0a20dd46df90d921ba1c1482e84d7098e3c3c86d863ca1e7059c14885490bdd43c638d82dd0e4143be3fb8a42a1db186485f85eb0bda135c26a8bed0cce067c82e50eb8fee291a874c7f71489439e23f8bed00e201cc2f88f0b1262381400a8c6b0f8216cc6fa863d21cb1c7c04a8296a1c702443c290c4a1c31dfc145871ca1bf058404550dd8dca36fc33c8f5708f642fc38d85f100e21dec0d590bca1b7319c33c8dbf040e18bc40d831d0f9e1c7416c806a9e1f19e46df87d3216a2d1c31589071e1e1c74368828b01e9436633c8dbf08fe2fb403987211e160a4463550d78f06092436850d5843e0cd213ac33704ea0cea828cc6120a242c437b807100e6146c23e90bf0be2432c78588051206051c702858d196a0e246d8865503ee1c7c04a82870c7a16fc86387f7148228dc864c9f1038a0f3420250c79496297c83bc3c106e1414686484c709ae31842268cb5120620143d0884520ee11c42c68d57218e06241de8e87055e33443e090d11a92036c8288f3d9ec23cf4869c3cd146d41de23f8bed00e201cc2f585f11e161c6c0fb8e0501721f0404a9076a1a316cc0598d30a19f1a04148871ca19b1a041468720a18b055c0b090c500e9432e2f590c30be143267ab87010eca323a863c5ed20ba1a6405a90c59d0e022a861c1ab20c543063fb8a48a17f3d5c2f550bd801e059a85dc3c114ad42e65578a6d15922a2a857ce7f0f9a42bc2d950b78d721f1a85ac7d30b5942ce1478720a1631bac37b847aa15f189c48350ad8fa61f1c18b83151a610fce18783f2a15741ac147871d0e4214043c250a98afe25f2853c5490f09429634987cf1b7e1b6457a8777210608bc36850a38f8e37c4189808aa13f210c59750738f860c441898d309a73024c69c506785c6208220ac415082e19b282fca3b206b1fdc5404f5390622cba6e5c28d00221a046e54f3d9ec228f457e89f09b870ebc19b4d39812a0fda1f9c3a706750dd61f9880507560eb41ba8f3d00e913ce37986e10f09104e6e1871e87e7104c349906b09e62e6423b83f320d617b47a9905e89e7104c349906b206a34e40d884f3002630dc23983f38ffa414c1f94d3988261a4c8359035077e0db461b86f108e61ba469c8f53123a006c6de90530712394c4bc4f539b9a003a61bd097213e11e2209d035186e2e647a988050ffa417420983f3903a0fca82ec5eb0bda3d5c831905c9ea740d461b8b9905c642747a984fd09ae163483185ed20ce41ca850cd930fee41961908a1e9b270c8451a4c3797da419484e8dd50bd613cc2a48d9300e630da6eacbed1baa17c284fc07318d542761718e21186d426e007854115d932a61898ca8a13316dc2d685cb0131425e28d844308f142563fb8ab89d5f3abc50750938fee28f2848c0dd017d423e51e8c7113e142367b08a4aa11702541f6508992d2) (ReplayFast.packedGroup 6 0x1cc4742828f07562b74807891f0d020c546b6912318c60e140d48010a28f211465a514389fa1492002c8e1000944fe2e68588a0fb113464f80a49eb721cc1cd8e83157d169e15685a6854735cc4c642638c12181c40883cf1eb608cc440898d04120a8c154886904c6309c0234e4581e216ba119c6091d8d00160028233092e1ac268ece730386194a297c8451c8910f6297843c92131cac485887901a20c8a2bcc20b0d16328c28985791a3a1d6c48483d11ae641f2484c87d1212345c3954f77872e101268ec20b0d16115c6518f5b1a3634747bb8322965f05fc0ec48d98b221754781447991b6118208cc1192262236459788490ce61cdc23c86a50d364234110821718d613f482948d9823244c452f86730e6e11e43528a4b03f61a6c6028a348e8b03842c8469ba28636f208cd1310e6e19cc35288d9227e04643788217044231ac27e8dbd0ffa414c42884fd00ea060c2f686150d35046689887370ce61a9446c913f0e8a2b3c2b087370ce6265438e874f1ec204628a2cb19140d1d1639b880507121d128a1c2b90e6e19cc10e8d5709fa31aa8a0c7f7143d44fe39b847891b344c43a0847911b219cc3528225043a31ac6de84fd1aad236689887410ce61a9446c87fca27b18542e085aea27744cc03a513981c60cf289bc5b7099e16c289ac0e90b2144ce0ad85eca2631a5c05246938d262ae2897d09b160111e605286730d4a2ed43fe88d9225a44bc6de83ad00ea13f45768478a25f0ae46de48d98ce61bac3d088d8a01f0c5c807512d8a06112c38d8547067144ae1708784a253127c2255127814a1a92892c66b09ba19a2746c34b1d1933d60078cf498c71dac63151238a021da438d51218b12164407385e4a23f004c0b185f2a23b29c45528f2f156d446e2bf8a7aa2331f342db43d787ae3e9a88bca770ab629824b9c7cd12e542a600890a898630fcc18782ad1861445601f803b0b5d120636a86e1090144461cf8382a1cf28e45058a6b1322293216ec2dd05b2251286bc1bd157d42ee313862b002542be2de90ae9c2b1f3c70a50b1a176290a052c0a5088611141bd50a5944a082c5064e07900a11ac7034d498e0a32063e790d698630e9c1bf4693879a29721bdcf0b15ee43c4009437597f62a3a052d0a5100a0dec052837522260eb41d587fd00ea20ac3ec87e51082146c5768d311a9113ce3c284f30daa3d5a1bdcc81014a0dd485291130d2620148888cf915da17c4046808f06f61c7c3c2881b0ff91a4e05288050d2642c428d85f106f61c7c3d087fc8d2720141ba80a5214a444c3498c3121cd444e1ac85e92105439e1c4911119f22bb449290e7123933e63e285e919f135b618a8d6c8d2736f434980a5222343d428d8e10a1eb17c41bd8720a1070c5484150f38c5e0c5c0b2855121353f965f88a02990302941ba8dbf04f2320418a829500220e1e0b1838699033f9433c80a518620dd48798d8119021b9423e87ad0f8d43ce33c87c30d7220146d4871b075a146c03a4c81889a360464050a5814a43247424fe58cf202941ba8fe5062a34a435c8b569fcb029413c90a50dae1b6402886d31b7e30c46de87fd20820e8c1d5835f1d0a17fc32a865d0c2a186c84d8ee51cce3f92852c3750f9e1ddc6af90a4a1cb15142a486d0a1930eac4024d09891a3422640c925123e320448e50c7879a296285bc4731c25420e14a83869fd702642d94c31976a02925dcc33b026e0cd23ddc1630c3617ba23cc359011e0ce638d90f10f09029622680a5186211e43fe88051082210c19c8d4108f61be43708ed31ec211fe5218c81140d0ce605287fd0fca20146ab851b17ce11e405288050776355c28d847f0ffa1f9c23e86f90f76432c5dc83389be702546f94e058bd617c47858df51c0a18f400a90e497cf432c2c644799862029434986e70daa1bbc23c8e55100a11dc3dd8be70fca16340c480b715ee01d43d690831d0e17b46dc874f0bfe1fdc6508a3688f3029437686d50dce1a4c61884789b73292c5598a1d1322297a656d0f115ee32b2618cc31014933c65538a1714b2389c5174bb983da2f3a56fc3c114b11e3619d833506a603b223fc5f11e1633c20fec57f149d04665038b191489029608c847f0db21b4c05287fd100a07f4349878d10a2414c1da851b18d61c6c39081f5216d1e3640283890ffa21243c684771aae1d145258ab71fd628d23c6cdbf212e43d4390861b050e17bc0a390c70e8b1fdc5038a47146e13561e68e52823311fc05287fd100a07f4349844d09aa1bac23c84770ffa20145ae885115ee12c45dc8d570712046434dc7f7147229145238b9f1479046655b8ab314e22a3c51a8a5f091a0c84060858d097e12ec2e88a030232102c3c686ac89ab1ff440281fd07121a6c349870312061e844228ded0e3a146c84b82af1aae1d140c181890bda16347b08a39148229145258a3709aa16fc86444d58bfe2fec51e41fd8712113426b84c709aa11d436b86f108e61ba46ab8b5d10a235fc320905f03fa43ac56f875121e6416a56fd0eb0fee281c51e8a1f146e15fc6068fa305ea24e472c840b2072035456f85fa83fb417c4f4896f14962adc5598a1d151e28d452f8f2b0b060c7c17a83c5078603240fe840b0d2206d46dc8598a21f1fdc520510d8c062fea885c6150bd5442605c803aa1e729141e38a58a1c7))) (q (q (ReplayFast.packedGroup 6 0x96e1588e8484b323f42fd42138f86358483940059206001412c8db1071232d43d380a504263d1c51a421384b236c465a87a7014a164442287b304261bdc2d2800518ea0ccc3a28f5b2242039c19890cb0c4e18ac027827b09f23d24122803c84b304640028aad1566084c37b8a711502169412c8aa510aa1e1c2ff8e5f165a0a9c4b789e914be3bc473742598bfe18541ba42139206001408c85a50e0232fc55284b5143a17fc5568ab3135a27a452f907d042615ec2c88db110be16240608389151e175450181c51ba6309c78386510242046c0cb82c704b6096434586af1c6a14b47328460842704640028cbf0e8e084c8464747800a04643808a81096a31d43a38a34997f28745568cbf1206297a68fcd1f0ff932fe2978a35108a389c6c68a4a8b4b240c2d24c63908e201c21b81d10e911d1e5568a1d04162acc3458457135a25bc4f48746967317545ea4747967231020f4c22903da07a489445a5800a04645568db10e8e0e241098a3519260c8450e80c120fa164437b8a7112de27a43c38a81228e2a9463185f50b491d1e6d880051c221d1c1d683ab197e2c048a5895898c72a045258a5f146a0e2c6314db190021e9c4024c75976a1e9c6c64c63946a2bec18f8a7104161bdc50e499b862a0e123d4c7a922a21d223d8c2db0701104e0098f96881f0d2410f827a86ef303402242bf90ce4562109c731014a3d6c61587b12285001679e80050232084c15f90ef0e62029462d807100e613f48a18aed06b21e8c48f867f20150afe37b82bf14d643a44b189dd0e6202943c38bb5133628bc54f91610fc629ea15fc731014a0afc40287fd0b220e243d8818922863d6c03a83ab1e8e450215fc6f704a61e1c15f87f71286318a15fc731014a266c8a690f9081e43f43158c75057e0ddc3b58db1217625f215fc07109fa0afc576897c86ef0ddc7eb84130a0625f484d82931c22403a207c99b1f322d4439887871c5a16942078813077e444c8b187a11969458e39883771fae36a403884fd22c6402a207c74f0eb61d74207807100e613f48058b2122c72bb433f8928881f1cc41bb8bb50f0e3f5c20985010ae2103c8b145a595f6215459685f70b49458e5118a4d1a2e2f2c43988c1157e072460943778f8a1c741bb880493371cc4422899b1c22201a8a4c3ab051e42cc3e2838484273cf4002811922921bdc8b18787228e2d4487c87f71f32084c51c8a3b22c3117442a8b2d1cbe4582109c6f722c6084a79ec119000a3cf42ff9149a29243ba8b2c38b08053cf62ff8f3d22c71cc405285ed0bd620141b687fd0b2213f43d08699218a0eac8314f3d8dee1cc40528f3d22c6451c82751638dee1e1c5a8914722be45744058f99159229cc22e8b2d10aa38b48b0cfa30b49457e531860314cd3cf62ff87311e7a17b42f585890b2213f42df8f5b1e053cf62ff878716a2084c3fb8c63947228ec4de845d165a2bec42a8fa30a2a1692109c73118c63a141d58305051e084c79e900f12f94576050809b139a1234260515b873e2f0a891c5330a5a34524cdc56d13353be612086ae98eb1a048918c750021167e0fd859e9a4f006433f8ef898eb1dac86742bf8cfe140c2258c751a4d084e109828d057d456602284c2a2af0d540eb8436a2a3061c335514b89fa0d62894cb3109fa1c82631c67f0a06448c631911e96630c3c59880749e7b0afc80781fb04262cb44944d299aae2002634c62b0526003a484c681062a34a22afc06110e623d42af45798eb62d522afcabf0abe31a22b5c67f0a0644a2002c1190e0200142b589030e6232d405288051eb6162442f8591108a17540c4807507563cf22b5c73309fa15ac23885248547027404f8408800b04643808787000a27744b18a17154e29ec39880a52296451c54f8e2d121215e45174005800a04643808731014a452c15187f71486316e7088c5aa29f3d8452142a38e6202948a59147054628345098e2d121228148a78903141132e60078cb8a29f26d44bd893b0e621e1c7788d1710f2242c39586870d121a540648ecf98460c82151d1470e6202948a58787054627244a78909144a42947678ca3063e346c34583970a2639ba484c7311eb50a8e7cc87310f0e38b487c82a3121140a629486ac92131e1c7ad902916a228842bccd170416242465142a3846e45347168b510af23bc41e682a2a2971cc427e856b0a4940a64238f509faf2f0c6d490289eb7355c40242a38fee204c151875b1eb53e761d3830f17870e041bf815d22a1001608c87010bfe452c00290e90e623a1414783ab15ba403c4908681062a448c7eb8f9d070900162ff800517861fdc5034bc38e623a1414783ab15ba403c48e8681062a448c7eb838502c632e2002c00517863b3e4818a4e931b36a47424263838a3b3c329850b0d0d00163988005013a027c4818e0d1381001611b914d228e1cc425a8787000a0824345845704c6455c30186070c122204470849710161ab2131c98d229a2d442bc8d7304c6453c5154005a28e00128abc90314a9001625a80051f331fdc7cc514f878e2ed4520499b8e6602948a742338cfe266a002c237229a2d4430186070c1208cc0028880846f08dc3ae86aea2ab14543435153813e026c11c8260a2a30a3c03a514f8e66450a8a6c037006a1ac28a5c5ff02322a9c50a91491486240c4c88a56a293) (ReplayFast.packedGroup 6 0x1cf44d588130fee0efc521815d1b6a44424d5c5ff1d0a43ba46dc119000a1bec03483fb0fee4104521486f90a21fdc521852d20810fee4378a2d07f6295c424865d0a5a43ba32ec849014a1d1c7a843fb954e2aa43a887f71486230c3928ac70e7e2b94296879302ba3a142ff865d1026062c1fd8d88918702943a38e1290df309c63990ee8a5b2b9440043758b22410482982c789fa432a0a1c6890d2a1a1a034c375028628bc03489fd000a2abc08c86fb0a5a1c94563816f10de2a7c67388c314f626ac3c9907d11b6217c1638f0e9357050c002852d02321bec1ba8069145e27f4557886f0e4a2a7c67388c314f62b1c0b7875911b728bc54f8ce712c62684344907d0d0e083442f8591209e3c0c2f68f270c7a063479b8f050d19230e54f873f155e258c4d089dd019e0dcc3fb8a451d0a17fc7ff88c317e2325c1528ebe90df2b1c0b78a2f12c626844ee87250c82096453d85cd1f3d09663448687041a09622b5c86f11b5136e781858c8287046400286fd0df612d41ba852d0e4a094c563816f09b626ac3a8856b16a21a243438f390f223d548a68ba9041a154c030843b11b623942308143092d26ae4d5800502321bec37e825306ea01a42968725158e05bc26d907d0d0e2b2c2c8885f1e0606242f68f270be218f43888f5f21d52b2e39289ff0d1208344d2896713c22b1c0b78a7d21d6117c34a836715ca21e47c58801119a21441fc83989357001408c86fb0dfa094c1ba852d0e4a2b1c0b784db096a19044d5856b8ea22d4434486871e721e445d4820d0a1615aa4d5c64113c2259c4d2907d0d121a1c89f820d14fa096622f869500c2096474b44db94623b244dc893f09b628ac34487931cf22e9c14f8d6f1dfd136e49f89b9096a19044d58a250b9a44fc26d907293571a2434387930f222ea422f829f0ad714a47b2452d814a046400286fb0a5a15ac038807309fa1d1c8208e048ad7046400286fb06ea01a405290530ad61d1c56b456b95ae44fc40283891c2226aa296c0a500d2046400286fb0a5a414c27e9143195a17c426684dd0f823faa296c119000a1bec0348ad7014a15ac3a386150b822b2c2f68b2f0cce13342964d5d851e403a4d5c7f721d9198616c81ef04a1050e344869501fe3552034c119000a1bf437d89ab06ea35745178f3d06aa01a426e85d509ae172453d904f1512166c07890bb0e4a2b1c0b781d11af603042c189a113ba1a2407f869480d33cf454f8355009619848278a8920fa166c07885990286120c0da80688cc33cf41aa804b21361cf456381d1028a050c072818116ea198284dc355009620141d18b5d076e13f42f890cb12620502815c493161935768158119000a1bf437d89ab06aa012c84d84dd09ae2e9c1168d5d0e4a42ee402914316b935763a88d5d0d11426e08c80050dfa1bec4d58f3d21360e8c5ae83b5076e00ac27e80a50a4a13342b183390f8238142f889310b65426e8158119000a1bf437d804b100a1c9483946618aea17c42f68bed0cc140ae08c80050dfa1bec4d5837506aa40ac1d18b5d005613f4052852509ba1ff486584251b6d40ae4b389e11e7a426c85d85c9209a40ac54550bba1363cf455083550096201439e8ac703a205140a1818101e241f43568d5509062a2c2718b750ae9426e79e8aa1146226944b389e10eb61d7484d85d50b9229f45458e2d1aaa20143928ac70d121a1c0b7820d0d2a21cc07e8abea1370d540258805158e07440a180f1101a0d0a79ec355009621240eb85db224a3d9c30d8e669aff17542c449ab9e7a42ec6bf909b0e4a2b948748119000a1bec37e804b20e613744d5509b800a35fc56b49ab8ea2012c4d587f70b9228dc5208d11147935fe85d8f3d1afe1c94572909a9aff046400286fb0bb642ec79e80a50e8e3844874875116a23ce45d38ba9090635fc3fb8a37147a15e424983cd161a0d0a85dcf3d0232001437d907d2176214486387fca22713f470850bba176431e57290eaa1771d1c7cbce1121d53cf60028f3d10a2200279ec3750232001437d86fd1e7a37bc40287251f2e426e8748119000a1bec2ed86fd009641ce3a887910a9a26aa7cbc72503a601bc0b785db00960574742818b0bfe185406080e5100219644d58a59145e29ec8638a891ffe0c8c1068d3d0b02305434385110d1926ae3a8907d13553cf65188def100a1c943448687041a43ac0e9816f12ce2784320815d031603040728a7d08be36b42c04f0fa09e204a732c73f125a0bf466887210a861e1258fcc2b163e21421bac3750766046400286fd1ac30d2440287250d1207ec65fc3b3066a0cf418883b3100a1cf4563873f16620374865850312692cc60ae8db516610dd600285a502320dd400286fd0df62c7c61380711eb61c946398caf18eb01c47ad8f0f0bfe0db463a8313062224ca63ac36d00e23d6c1dd8335067609bc06e8181126617bc340871103f131ce0388f5b00de0c3c7eb8b311d0a0b6c14a86170c3631ca58fcb1f184f2b1c05287b38f66201258fc5db069e038c0e98db68f6730ac6ab87fb0e8f15a48a14701900a42040718ac686eb046400286fb06ea00142d2c851185514b604c913c86eb170430a82130bda0dd488544f98b82185410985ed221615ac27e8d571eb61cfc563869902b60cec10a911486eb13f46ab8f5b0e4a1cfc3448699163d)) (q (ReplayFast.packedGroup 6 0x19cc352912d044a087463585011e4e33340464f278f0a3c9a839c45d14e135860078d60a0c343a4559502b8fee28e2806c01702193e7e2d680a90bd53b1e4c88a0c9b970db486f85ec9b2716046afc0d10cb933fe07f834298ab1d3410d86a496f7293c5108c9713e52bbe5bd880492cb2abc52d8991143125865b888050d4a0ae41de48d990622ca2441ca41146e28f42c289f08ff315f4190473b94f6263c4e48cc314e51bf66de85ed0572060c03a41199186046437e80051ea619cc39b91310d4a07ec34d89950e3a1d3c386873b14b22c64504473b980a3e7c517470d948a291c5038a3705ea403208cc005023244c439b86730e763d4c35282231b7a0ef4161c1830bd90466002811903c720bc5944119800a114c08c414989fa17aa08cc00503c61dfc3be874f11861bec1298809165217b41b685eb102a051c38984fd0e121f1c05288051eb602f41c4896103060634839807502921fe45f7829902320b0c52c89871382293c52a8a510d5e39cc59e8aee85872fbc1618a2f1372289c35786ad078240ac1a142c387820b0a0a4c8d90b1104665f782991106063408c8a2d145e26e44bf8a2b144a289c3578b3d1916052208ccbef1abe301438683c10642101408c82c29107372c4b2411982e60462386c01d040a1abc55341e3800a078c229c8311a9d0dae7ad821189fa1c6a0a4c2411d8d04665f781190546100c6168211145a28bc518897f14562894513820f05da38b459e8148842330b41518321015e053c44d889d111a22b44308211052e114c4d08a7b0cba446a14bc51122a90916157829683fb0f0404341e3800a094c0f185ed06da2b142f584fd1eb62b1c386871102ae056c4998011048a41820f1c0052206230c37d88090ff233fc6c987c10bd6140427e85030bda078c0ab90c683c7051c0fe8a211dde0b041e081e283fb051c5f7880903fa43dc828836b06de3a0483b83c1216229644c389c1010e220c392907c83fb2fbc1618a5714b2261c4e08a4f14aa294404381fd1a2e0d0c59e82c11ce63152161c38b22ca078c161837083fb295c52c8987138207f45274965801e02247778ee5123e2414017897d12ca42a26c9c8090ff220a46c98e0597320fb2229d14d1c0a114c42e823f0681381653c8a7704c600826c9c3bf17de0b042f6814703c6295c52c89871382293c52a8a2114a2345c1a18e811c5a38120f1cbef0546046461681e3145a28bc4bf8a2b144a289c7168b3d206e364c1a14c5582022afa0f1cc2d054645941c5840506420dc40b981e3051222f445d88b910f222b445f821103921c9c343845f08aa29ec4c78c5514e5357e52b8a59130e27045278a2103fb29440fe8965967a259208cc2a3180a28b4517897f144a289c08c868a99ff1f4489b8cff1abd1fe65218943137a290451d8a1f146e1fe47168d1717962182881c5ed17a60db42f5815709fa431e56390c4a17702642f6508b8126422a84dc8a101a93e9641e8fa49997127c665500da01a281a39dc2210e753c9e3398f26a0fb433c881808c8563140415840c7818e2afa815c4952055031e06387290d120a7c3c950738bda069c89b50638692085419e5061862241826e1c3491b85259622b8965063e0dac661505d860610b27f5c99115613e7e4c88a049ea306643084f3d8bda16440d490629e4f1c7405186a484b7140412d4f0f8e623182782c7d11abd052645681489d7f27748ae89c49c0b2cf46c9c10110fd35860088013123d352e7d18dac99cf339c5344d018c322ca2673caa717f62a1a663caa714d22b245434c7594f629cc5648a6098e70e2c7a348c38e62230a61fc1d50cd5309e1f4890901192f4e82e8b2f8bda418c2c8437b8cfe140c1bd49eb82ca340480748c398c200123a3c7c3066d13e63e180e3210105161a7814504ee0cf21bac629198d046622b89ea80d320741be85f2800b1d1c1fc806909f22a9408c8aad1566001455b89ad12de27a437d86fd04a6230c51a83750e4a2b1c0b7888315022c7c344820d09ba41f442f85911e0617b4793863d031a3cdc3c8879b0ea6352a58fc0e51005220e344820d0d0e050c22f887300c2230444184dd05ee1e6c79b814d01f6238a26ec7550d5e0b143c943758e8e13e400280a506ea01a44618a351502137450180cf163d137646187470232001437d86fd1a9e0d5402580a520a620140389143084a137461f4b1f9846364a565c32313571a142c148db8eaa1e245e98abe91871d1c0348119155a001437e83b31ac11d1e03484f9023200144288a5f155a26b44f48c2b146a41f43fe8725158e14b4344868702de292c1c58d93018219742c88a808cbb032434a44f9823201a45568005135a25bc4f486fb09f221245d78a3520fa44fc54086410cba1c94563816f04b113e60348a5f02322ab400289ad12de27a437d87470e4a2b1c0b784f9146a1a24106907d0d0e44fc540814308be032403083210716220a27cc119000a1bec0348747158e1c9455686fd163e31cc34481fb18ea41f427c474794be029489f874715023d6c51a88db1406230c0678a4b0716364a46dcab714be02943a38f5b146a44fc5408641155a26b44b789e90226230c525838b1d02345c6c980c902861c9c43988a1181230f4437c19101a90fee865859080d301a408c80050df60fec5538aa90ea221bc46d8ac70e7e) (ReplayFast.packedGroup 6 0x3b8e3e98ee299b30ec466c48d38e7e452225bc7d111a50dd63bb83750cf2081c25b87d1104218cc03582db0e4641ac28e8065174a1b4287dc7770f9220d441086190cf2188c41181b100ca3b2c03582db0e4641ac28e8ba4a03f0d0c08080ff203d277e34789de8abf34bc2af4bc1803e2f0239dc94f0e7516d62e085b496632cc403a476796721d9a279c54309e53efe3e98fbe9dc7241c7714cd980de3362618c07318613f6600c8fd8993b006464e4c278efe309a7d2c6251f49103e181840ea1e743cc58050db82ba43ea735c3111cd52b0e3e98ac29feb1f047fa4b458ce22d125d0c7cf17412cee3e98b3aa0f310745d74d3f8d0234fa1ebc36707ad315633b8c548a1318640f1443d8a1210f2824c54520f13e163e78f848b5719c42d5437986f241220cfc19f21b52c3e2218b0ea21b1fdc2298ab8a17721cc4388abf047a214a84cc605103d1db61aa876ca0f71e6432384089d070a7c1538c1f0c8e1e6a1e2c3c51d053ace60281fb064e0e2c19080d10192264c4e6895318ea12444d48a868923345c0a182050e4e3a6443887530922214a6b3c09d013e102a4d4c7371d6505d60ba812d023229fc5518a3314ba3c7c4d44ab58c0a06f4326423d8eaa08f435749a98716197433987371ace1a8232ecab5071629fc5468ab113ca26a44b58aab0cba03241904f3b89ba3a6a63ac755001a1aba32ec38b06420c7c10682050cba239c393814291cf21c4473885309260fb2566c753157d0fb621f85990c0213c20bac1190f0e3c3c39883ed148a28ec5208a3d146e287c52586031aaa166477884950eba260c4de8943159a290c0ba8eb2959b0f1c68b800101fa3a623aec3cf0eba204a1f6cf0f0e621e1c08c903513660fb475c49b38fee297a1f6cecd071630145a483211d0207ec0648eb30fee26b44f48aad078f38b468b8e6f028504b608c812518ea2b34096918121321f342e387f30bd636ac4808bed09d504b608c812518ea2b343e68c25025a3e7c2e583ed078e3cec5228a4114721d4460c87250bd617b4402907b13653cee3fb83ed87da04640928c75159a04b461287cd1f3e172c744ca4b05862a92096c7cd18ea171c2d885ad0fe617ac24f890109fa3cec5f68e89025a42ea79dc7cd0ce61cdc79d87c7017607ac18c4c7590822ca2566c12507da31d488681191ee2437c8748acd21dd3dc633987370d3e3dc4350510d824a04648869181162a45b2886cc7507da049408c916d22fa44328b6cc7507da45b21e3c3c7148d31d61f68125023231d48c09173023231d48c08125162a45fa8c0c6730e6e1a6c350517f87da280c5478c2522f3297c892cc4b149531d61f68c25024a0464846917922fa31d43398737224931d61f6812502323094846917922fa31d4559517d86b6177c3f987c1162a1cdc34f86a1223311cc37e4b158bbe17ac4808b1493671f342d889b3223145ee5398a4f189627d28b6c7f722d945e65409177149545ce5409173156d0f1e52d83c720a945de5018a35227a297a8baca03146a3a9c52f5173955a2a3c5598aa522e34584538516f955228c44ff8bc7143142168428aac9a6f20fc69b516d948228f4525895113e10fb64158ad31c720b8c61283eca2d7264450745ef8bde289a8b4ca77149e289475389f4a2cf362c111828505020bfc1285155a21e2a926c5c21d1b15453e2ee914ea2a317741a987f4a29f0d6c3fa513d87162fc2896c7f7151d449634f86a1212e088410b8c6a9783342c1798bc09ee3425c684d0f101461c82666c35b0fdd2ff633a869e93e70f044f9499786b6265a5efc7c9106a1fb258acbed09c2111c29f84b281db02d40c080ec93870d6c3f942c394be3e9c5018ea71469046608c82c31a461f942c685ed0b1206044b2cac7014917be51e8a8514a23a9c4fb43ed87da06a44158ad30ffa1c242f747d994ae282411c8f708de7259452342c382320b0c4158b288587046437987d9108220043fe82c316e11f6608c86f30dda1ea43e68f9f0fca2ca23d4c6e70dde1bb43d490df229e42343a88f611a111ea637391310f521f6439b8ccc8f5320045ef8d568de7046489e86f3108220043fe87a9057a270c6a083bd0306061c2f7866b0a0244942b949c390022c545ae46f382322ff48a88119227a270c379908d221b3d84503914f157a437a4e1c11917fa1f3489e8f9f0b96270a842ca35143a2f1c5014bfd82322ff437c86f520c231d684290de97fb44f408c8bfd0de631d48a78c25225931d68aa8aae97fb44348304acd8ea231d4566902b08ba156c5fe9092a2c72b24542514f9ec229124e1d14f1ec2270c51d8a07178e27c28aac119221a1bcc86f510d82321bfc41f910d1ef21ea43fe510da27a42347b08a3d14724434520513d823244f437c9155229a418289ed13d20c145763fb8ab2a29b45346158841210b42148ae8a8f14e22a045529161891a24428aec7510fee28f45648a38a29b39348a68a46a2ab04648a8c6f9213145367269114a283450c7ad513f8ea229345648a50a27b046472690df225a44de4218baea25b446c5259129957a281a88dd11b157a36e288dc7f7143944563fb8ab69c9b20fc72651119d9a287a881c00f123d42663e685ed0bd602a484c50dfa1d62ada863c2df04a142a65548751155941fe2e785889a1328f45038d0914713c9e008907e999b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x258c77b89a50eb21d5c34487290f121a345a1c1bd0ca1269617a86031272204c3cc8c79079e1ca479b4937953e2acc3018ef1126e156c77b8651037a0ffc3ac87570d1a0bcc3948c5687ff204c1ff8798926f2a7c5358de9134a27f2383c7d702ea2b842af8d8319ce1f5c0ba8f69126e2de438386030ea23bc487c8a5c93ff3dbc4da47079ed20d9c4b789e9143a1c1c300860513fe1d5460049ff85ea328c3cc87250c8e3832383cf691de21c1c3aa875319463d8c8a4878910e6435c32847079de2328c73c87290e0d24de6c1855f1ed2339c49b91710c061d447788bfb21f2252c52e49379b06157c7b48a3319ce1f5c6f489ff0c061d4477890f914ba2d0c62489369d8f1e443218bf693ff280c4d2c0f91891157e6c18ce71466157c50c8aa1209a3bc44f08967156e25746518d731cde143c28a892a8abf28cc6738d831542413477890471466339c8268aaf156e1d744d28967154212d44ae88130eb637a44ff81c51ba63c1c1ca855e9bd31be4505917c9b0728cc6738a7314f629dc5408a7d0ea2180c6508a4e99db0f3480f4ce78fae05d462fc82b0a5b14b43fe4c27956a3cdc066c0cd0b0129be57e8c71077e17fc71c455194de0c5c0b2855095b70fa483a83eb0026440a4e1c5df0df2270a558c503223d29be3bf8293184e19fc281872294bb166424a8ef70eba24e443e8c5f10e128ce3eb8175107e363250dcd9d10e1275e6af831e856f0adc4eb8a1e856f0adc4ebc84118550ade09686191d9905d615b8a49212a114c15b8a4902ea42524bac2231b16067a169c7370d36449c8c0419f850a0a04169825082eb0adc0ba8a33151a067c2ff8a5d149225d47f58a1a92eb29745248975069e312c500497594ba292456d8c4b13ae28020cfc2b7151a05d45198a4915622fec5378c2b14ba31c45008feb1436339c316862f1036067c06c80e3158e433c1bd8974833f012c1a7819f0e020eec6ab8fcd09fa35ec80185f0833f0c4c1888de912ea04f4281819f0be1339e6388a01069e31c45008adb13af038c56389d710092b6e56d831306220db44ba4adb866e275e0a48d568fff19cc79242b782ea1ffc15b496b98e227ea3ffd137143e3b3409687c90c5a18bc41b89d70ffe3bba15bc175056e29148ae87a9145d0ade0ba82b7143e28dc09685ff1c9a291c67387a9905630aa32ec82b14fd0ade0ba896b225a0adc0ba865d12d6446c88a42b782ea19744b58ecd19da0d440968df30f52088c6c5825104fa2b6c1868335056e1f147d04ced82ea04b44b58ecd229a282c3fb9179140525ae09685ff105625ac6158a2694ff0d446c1496b985628844c88a0518e227bc6ba8bfb144519768c38e4d1d9905d60ba85ef1492197430c90948cbb17bc524910d0bde2a345248ab113ca25ac0ba85ff14ba4254316862f19da0b0432e877f0ce61cdc86790e11a4e25d405583c114fd2a8e89389a894ff30541a08599047e1a4232ec5ef14fe2a8c5248a5d02ea425478785ff1de219726adc8411ca9333639b8aac9817056c0c545ef82ea17bc30c906102ea17bc30c85ff1ab628f4612831b10821ff440082bd077a061c60587251082292c2ec8ccd0cde291c2a68f309ab705d42f786190c2e309442087fd10020af41c4831b1a820ef40c38d5b206a3b1c2b9866f0bba1fdc7f24ec7908217643fb8a5f0e6e2ab47138a1d0df227ce4f987ec9d170d743fa4d5b908232d2666c5d91f6527ce08787f48eeb1cdc4d480a30e3917be0ba85ef148a4574316862f01121f243ba883711cd1dd6522915d151218bc3168089148a29641c58a7b153e1dd44158aaf1caa291452c913d13fa20ac04487c906362a9c3bf88230782019416a905b06b635d4535855b08ba1a2c0fd89f28eeb1f243ba83bf15fa27f469b8ccd154e324c50b45ef984a17ba605cbfb1471239e1f287fe9067003c009906a8eeb20cc3ba88228bdf05d42ff81250bde291c51b88e71816339e6878a4a9817291c2ff88090c5a18bc4158c59058228f44de898317f628e46ba8a071632166c3a98b7d82023002473c5ff211d17be0ba8ec70bfe0c6c2f78f6111ce282c89687f717f629c2505c5df00961be470f863d035e06945be48e786361fdc8bb45ef82ea049476385ff0f9218b431785ef11ce2a2c528882b1416356c8b54a0b950e20ac7728a850f922644507835b1aea298c2ad845d0d1607ec3bf882300ca0b544f9c27b1277010426148e791ce021c415893a92f72fec526493b8f922fec5268d75141208e43bf8c0a91cf239c3e4882b1d16356c5fd8991141524a60078013002224a2473c82b13e626445098ef10782264467f89b5127625ec4738a1493e735d44f98bfb14cd27ce67383c119fe3bc45fd894b138a262c473ce2d07160c8418f8d5f040a083447345ef82ea17fc18d89f314a20f042f749f3969231c44d889f30b3243f624a8493203d3b1e76390349ab70d6c6ad4ec78bfe460c4158ec721f941ae008897c9d8f293c6ba8ec68e5f19cc397906a97e30e2c5f88e2713d9461e4198cb4a30b389c5064ccd907e1bd46665183863645a687b9168a2ff005c00c8318a2e714842ba516d860608843b6417582ea04b4860850915711e5e29a852b0f2d05d60968a49221a05d278ece2d22923c7443951498e523f1a77cc7551df105d60968a49063605d22dac7d10b69) (q (ReplayFast.packedGroup 6 0xd4c595466b90961bd48a7412d98be0adc30a866b025919b60d1866c97670c5c5d94d83857608aa087c10f146917be6c18a8e856f317c3eb8de90bde0ada6fdc5dd202a1bfc3f64de998be375e420852c9b072bf45014d5d9082380269bc0730a3a2bc2558c6a305761a7a3ddc09101262ac2335c84110021ff45b783ad1c221484589866b0cca1eec2ee81d898bf05d469b862918be04b269bcc25028934461708722933b257c4ce89d910fd339e01f803b0b6d248e4be891d123e248c5e3892498d309441414145824a05123d8c7b107092f6e18a8f10846f13a4273851f0ae905160a2823717b636e262ac67305a52f6e11b812d0bfe265a0a2c237025a17fc0ba87cd028a171c5c48bdb132e3a22613c3431ca2434a5edc6f917930d6c79a49818d121a2c392844d228125d6377835112e9051611b9155046e051409685ff132e297c55b8a0318ca29c2161c2c31495051611b812d1c1217fc0ba87cd0b960d6c79a90151bae26044cb8aa5156e29c42ad8651036a2dd456387fb01c605125bac0a52281265e4f590e91a1e43aa4c0c98114963e9c5598a8114be2a944b789ad13d22adc5388a35155a265c3a9838b064e100c72f8ef117b1265e5388ab7154a306439383271de22d344cb49819f3226044f5c7f7146d260687190e921d61fdc3a88943130626f451c89811485272e03182b2925b139c22287708f53111c2f5423782ea1f3411b830f1be237ac49f423782ea08dc53d8a7d15021d445e4892d0f51248616b82828e0f1f3480b4237846e05d44e587070f8a24840b28aed16ea0e1463489ea92431a0433f87cd1bba247449089588e0f2f243e687c722de42143838317062a2474490c92112822c625e4c7cd0b9625ec3e38deb0d0234c4083816515da16c45ba8c69201d272e0ba89cb12592cc62e38b158df21fb2496c52d02ea08dc3e68b150f8a19fc340892d0b8e34c40b28aed201e27ac1c082930c560fd2576ce1109fa2bb2496c175046e2c54340867f0f9a013c23e892d0fd234c40b28b750aee1d845e485b30b5a403c0d78293120d24b6340867f0f8a2cc40b28b750aee2f2480789eb07022624496862b200e09ea5e4ce110ff6450a598c7cd1a6200f404687e505652c563e687c7062a25ec3f287e90b8e013c0cf8989045601bc39f90b31cca3344280912b0505272e1ad85cb0f9a1fcc37c897b0f8e37ac3408d31020e05942d98b75096125ee18a83171a621c1e281837b1f722b1a11bc70703d31cdc709417583d21f5c6cc817483d308dc72681e88f532c6450641e9846e1ea43eb8175046e07a433f8681127f0c3c1d4897b1aba36a40468b1483d324fc3eb8175046e272c14a8015061e0ea46b58e6b070a0574563878d215607a24e5c7d702ea08dc18783a91856272c19a87dd0f8d2c5604583f493970c3c4e58229057642ac6d449cb843e25ee5da873d166124fe3eb8175085208da3a1c7431aa51ce657689588e0f19cc39c84fd195910a639b8bb4846f10a411b87d702ea1cdc6de837b0e0e3842214c2370fae05d4214893f14b21f5c0ba897b0e9e19cc39b871b09fa384a4bdca9f1a222aca2b5c40308120e243248bdb100910a63eb8175046e10a43a786730e6e15ac38d871d212e0a3c14a8af0885308dc3eb8175085225ea034c0690e4525ee52a893f14be180c4bd856b8e6e19cc37690b70d3d10a658a87d702ea08dc49f8ac90ad610a411b87d702ea339c6888a1d05ea26b44b78a7118f21e645e48a03139607143218d1d1dba309a5e4c2f50f32153463c87250dda177c85b8bc90d3e1a9c27582b9055a315433a900f007115ae11b87d702ea24fc2b54d1d87920bb4204456b8ad6344451a4ce79a6e312655b904d12ba204a2b5cac90ad5282e2ad8c48932f27a44d6896f156e2f6488e456b8fae05d411b84290ad624fc68886ef14e2265c2ef87c11a6e282a624cbd90f3115ae49f8c4917ee30342fa81c5019e094c34187ff0ad60482624cd111405282e624844d0b0603045054c4980963e24275853917d215d258ac7d715c205d2505c35b0096282c2ef85ed200605022b5c0490ad6118a52ec48d1bf512fe22684be8fff124c35646e78dce1ffa519c62f13ef0fac4124429846e1f5c0ba8a7b085228cc5278a771a2227da519c75113ef24fc540497f83ce094249fc82b1c0110a669b8a7c846f28cc6738237137225fc49f8a2f144e28945158a21145a28c451a8ec90c063bc452e42379466339c11b8aad154e295c81f90a9194108de6c18a3319ce10a452c8a5114be29544a389871382296c747860313ee282477b881319461ca478f86030b3212544398b15046e2afa58ac1971aa927de2148a5114b228cc52d8a5519ce297c301913f1bd243624d2c5f70abf070432644299b0628cc673855f12a627344c98a89150a2a3c5458751085226062ad8c190e4e1ca449bc79905da0ffc3048607157e34745ec43ff87fe1942214ca330abe2a2c5448ce7151e1d446c184291632283a383c4fd22961c1a214ca85151e298c49b85ff15162a243a88981038617dc1cb8653134a27dc2148ec6934b1be458a4981950a2a3c303860915162a243a88e79132627344a98bd90f321e4c32387291e6e0f3c204493795162a246878a8e8e0f2bb44c0455f9b0628cc673855f0e0e2a7c49b8a1704162acc3018ef11342) (ReplayFast.packedGroup 6 0x35fc752458588263b947848585010d1af633886bc97c71f3c4328be295c71f3c5714c1d9eb6355c67b4b558a22142c3254ae38dca092476e867d0d9126868588ec6924b350440248658cf619f4046435f9456289c4f785851441096e1f2877f104d078e12d835f03c5096e1af825b124a268408c8ae30fa237c46e5886484af03e47c7825682c305842f948ad915a278a571d01506be24944d0825b0232460485f9120924b26844924a6786da17b425881a7169d26be2ad91051e5e1abc73c86ad058a21c4245887c924b096c1af8119165217b446c836d0bd6219427e81571b96058403a8ac70d022014862892507120ad415c88151eae1f1c2c8858903e203ac09a8f4704fe3b4a4d0c35f13173a14444c73f2191219659790bf08ee1bf44d4435f88a63c3c1af8e550ffa20045638183031217c430ccf570b210d7e30c8e09202a18a412d862f0c5a17fc2bd8809103625e41af9121089a262c7ab888921962f9c2f289a114d21a1c4c0872503f61c6c3e2886521cd268675f8bfb12a6264c5428a511dca2a2c5438c950582156c3438981052e12ec32882a709163072444c9a113ba29645358a89153e2abc04482c11111262e89891809113156c64a84bb1e26194424481bd10c623f448a85fd0ec63d021afc9790c3218bc31686290bfe096c80a888909fa0d7c2f285890b1a26bc3398dbd226222be0c487a686bf405412d85ff0c5218b43178619103625e444484fd0a06044c4c5835f089a3d5c3398dbd0e6e44c4350838903f622bc18f8a2286bf164406d80e5158e01d4743835e931715ec52c8a2f148a2b8c2268c7291132f9c2f2857b21961644226811315c633e4536898b138a29345318a67144628e4494838b05820f141908c471dc20084444887d0ea62d5267cc57b21961644226811315c622be75f8bef17f62a145288a8b147a289c61e855b064e0f041c588ae95c726844ee8a5914d62a2454f8aaf145e2914044855b07160b0464a83c5064205ec25d8ee10912351a4bcc817103620743178551225e2f6c80b87ad0f8e3f5c67c873d0e3e3dec2f849258cee086c35047a796e201d440282b90d41162e0de8bd887f7039c19e435f923625e4639892485f335f4400425b85f2096c314835f18ce19e43e78ac50bda3cf40d4913116350d7e17c862907f6096e3bb86790c523cc412d8ae31dc50be617c86190bda2b141b68c67035212bc032831c85f30d7c83582f918ce0db43bb86790f9e2b1479e84af22621b1a17ccaf50eee19e483587cf0c5a18bc17c8de3095e25c489880b70b210d7e835835f07f742fc79e8c6686bf1ddc33c906b0f9e4054316862f1f620fec7d0844f0b160d7c796458b8eee19e42c58503095e0c7403282d9040e1e9c38e458b8cf212a46f682db040d0fee316862f0cf21ddc7d8906b202a0fec3e78d4918bd0fee257844107f616221afc051002e19ec5e78de7219617c4220858b02ce400c890835f0bca05fc09e4fa190763e8217cc7cf0c5a18bc7c4867105f211bc79650aba0a20d02854cd3b14a9425628e880487f74124220844707f541ae3e786790eee15447d8825b18ce0fac0354fb18f9e18b4317806a874b03841d24ceb862a1eb2558c1630bd91a8e0e68cea85f31864317862d0f9e40543388ab10d463cb462f9121044e405c17c82491f61416e4188b6e9e5b18b43178f2ca0973b940438f09189631621d2c30f07e60e941568384a08f175c2c441db83b6399a81ac1c513e13ed67da8236a02f18b43178012a02b20ac7f25007801e004c01c41db83b63fae0c2858c83fb07f462c44db89b617b24e5ccb913223162490c01700320c646f542fd93961c5c490428b85160bf41724bd58bae2f527f2c52d1a453f367ab871f1f673d5c05387229f5f175c80a40098012162258ac5d316293e861f28e149edf1d3c5644f638ef63eba796c4af18bd32ce3e58f2c979f2cac2238c5e890304b424080a4946732cc5e744a98ef61c8a1c3c12d0f9600b41c3882b14650e1e016812d0f9612a4314862d070e1b847c48f6f1ec53e2600c8011095e1e0c1c84f63805a12a4096862d1ec6004c792c063007e0c721c3c02d095218b409687cb070e3c947b7c00f1ec70fa44158e149e6b0d4c4d143878cfa0c5400890750f060e1a792c02d095218b409687cb10563c941f48e149e4b004c01ec67900793b763c1808d0942379a254c02d025a3cc476e84a9025a00b479286b515a53c96096802d1e621f2c792877700d53b76096802d1e623b740074f3187d22e82254c4a900223c96096802d1dbb1e0456944a9805a04b43e58679007a12a458d8ba1002512a63c084a90d8d00b6096867900593b3642087ec9703093487243798a8a1524363402d825a394409687cb1b0200b41bc81631702022a706c59915150de609687cb0f8e360470683791bae14b431e87e512f51206291848086f31f2c01e8ecd18be2104223880106f217c2766c63d1f22317a016ce0d025a1f2c04a90e50a8a152436386e300593b1e5438afd13f504e609c804c9d130a3c39a871c9cd714043bc8b209637317c0328b1b0d9100f601e803f0d9939961878b1c9ca30c548254d0d8026004467340858ef202121c3c6c9049607bc1c38d0c9c1b04b433c812d0f962c463e38e85162237a639f880498bf1b3438b86c69657150c29f86c69097))) (q (ReplayFast.packedGroup 6 0x1a0404685ff0c5243e4160836f14aa29444c3894714b6296452b859911aa166a1b7c8090bfe18a4160855121f22384055836f006e1c7c5448953150a2a2c5438ef1078226441a18d3b21fe08fc355858b1cf2124485089cb08761ca456c471f806e20242ff86290582154487c88e101561dfc5bc859b143603c477887670a1217fc88383c101b202fc0a385e902b62b1c402871f07120a1c1b847678b3600dc2848aaf145e0f040808ab51a750dbe40485ff0c520b042a890f911c238342cc8a8912a6264c5428a87078226441a18d3b0d5a3bc448890ff047e12444f641e591b21d140f242018e6e2a8a0f2c5ff0aa218a487c877f0582202447089ff006e1d9c52a8a51128e296c52c859b18e203fc080849509261a4458681e505a6295c1b58e2d158e05bc10141e5957e251c510901f1e3e0dbc0e381e51e0e08023b3c9ff101217fc31482c10aa243e4470876712ce2a2c557905121f91d9e01b88090bfe18a4160855121f223843bf87671512254c5428ef1078226441a0834321fe08fc355858b0922289c1698a8706d61c944e5449194c6254c1c5831f06420c9c75980ad09221bc45434767806e20242ff86290582154487c88e116f2286c28485ff1de2166c5bc80370efe154416083c1068203fc0808ab5145e0b4c553836b1c5a1c943b387af0aa62bd62998790956b00dc1c58d9d1e5600746148e98943700dc2848a9e93ff20242ff86290582154487c88e11c1a1664544895313262a1452883c113220d04778823f1342289c1698a870d5a27b681689cb8d121a1c6168b551dfd26861e083271b3a3a643a986ac91c3260c5228a3d0b32166c24a8b7c91b3154431481670e8a0b042ff8a7314f6205e51d89c9129e43dc1a08343047e03fc08086910b311d1678788e10c5215442ff8745148e3834241831d045a42aa3a2c6790c521dfc2a882c10bfe1d1416f82db063a3344241816f0b32205c54288d914a11d16314877f0aa20b042ff82070e8a2a145288a3d1de22366314899312a619e43e7862d07820d04116831d0d9223642418a871222298c37284cd1116283c5ba82f51ca61c943cd897998260e3479b47458cf21f3c3bf8551058218bc31685ff16f2166c2cc8f6909060c74640822d05b2334438e872302de1cdc3fd85030bd21f1c4b880b706261d140c581b50ca225e451b8a091442040472d8f3692f334ec5039089202523860b38551147625e424188e092f30c7411690f7068123860b386291f6e29ca46cc737168a0dec25748d5967a38b410185f7191a1602445ca271c4e283a40bc599147920565278a3b14f24614512458b9de2156c72f8f2f0916162a231cc71020203fc55f888b11aa034c2c18b5508c51ebe2cd80ff020231c47b48599157e220444588e101a6126471a85828407124c08080ff21761a4439482030d111d9e2ad848918ae162e2c586508e8b42a45204585a072192a284c495092630ea26dc495176d1366442887b01062ad40cb85f514351316536847f90aa2aa2217d11714f90d7e04880950f9e319c33c8b1a85fb1ebc168871c849f09fc11686ae83f3047c4d841f3886604bc21741679e1e059a0f8c04b166d078e025827e83bb27fc4dc41678a12078c0fc847102ce07c40f980151b9607720f9c1e303f207c40b3847108ce078c80a88d91eb6355c59c8ac7126603a4188833b066e08541b241f182ce078c0fc84710c5218b431781f106260384007877f1b5e382c05f85e902b601d471082bd057632a20eec0e103c6114c7ad8d571b5e07746058ac683e3059c0f181f908e2119c7ad8c2b1266205c6f8416783e2059c00a81e303f211d422690150bda23646e590f31b5e2f4c05e80b515ea16342dd84d9049d07c631681670c5e003c3bf85510c5217fc00a81f903c640542298daf03e211d4226835f0e4a20140528389049e07cc26c828d864203042c641f3946228ac4f781f31441093e1b0835f0e4a20141c48cfb033e11fa0f8c1e30f9e19e457a80b70b1a131426b86c682cf40540f181f908ea093c146847108ce113459485ed11b2059c0b181570116046403a8ac70d0220148628389056a0ae440a87c703e20bf478183610b1a09f42dd847f9da611fc18f89a121fe082c4f68c4b14110bf62f688031b121d9a0b3c24f11b217b40fc81e308e211d4226816702ba2c7c0c184db100a1c942dd835e82cf01d44448166851b078c238846708ea1f3c63386790eee2b145cc8b1b1ee625c2127d0150c52078c0fc8467049e11d4317862d089a114c4bc828d0e8a0d845f1858d09b216143bf82fd0112272c0434be39dd631144d0458588ce11d4226904b011a161486747458c5207e4146897908a6078c23a844d014a1616392835f8d0e2682146c1e308ce093c317862d0c52175458f8ac70ffa029440d8fb5219e00e2127c62f0c5a1f3c33c877712e23ec467784c717c508661b0827c83f30d7c0f18ac506da17ac2f684fd120231cc59c91350e8a217c2c880750182351c2c28b2f1e7a022c63386810622086414681190966093c0fc84e504da369c7ad458582c63e741f185849a8f02442a8816698e7351c1afc62903c616242c885d512f2432c27e835f226a2b1c7ad435f8182114c2ff835e910702dc3d6435f91060d7c63990dc92f325e42964d4986260cda6a3ccf703c533e61aa8dce99ef) (q (ReplayFast.packedGroup 6 0x9fc1b0828b83f62602022c1e50aa2136c022877f02ce0a2408c863914e62a145458a3d08a629445438a8907820d0c1a084910a120d7c1168af9141e0a2c16a862d0c26427426c8a630ab6244422e84c3165a1aac02081fb049d13665f6890109b2276c270462d8aae2064594428b8efe17ac14584fd2275155e3bf882905b618b2284c36d011912461e08af9141e264c4e689530582024404a86810522433c668872502de1a1c344885508be30b424888ad10e90d7e04a87a909650a260f284db0efe114c2a880450582059c3e78ba10cf20d7c1df82df05b60db43688cd10e3a18bc046848302de1c9439b81df0a12129c6f885ed028e0a242628a7c85132fbc38f855705122954526891114ad0a26151829b0e9a3c043d7838b064e0dc474c8f3705120e4c45e864b0bea21e23d7ca23122228b23a6c999153a09645154557939229dc5278a7914c2445c5128c570aae13045e08c088e3f28ec5208a43122228e2284c2c1012a254c4c98a85151628f452884af0dca283c4cf82f512f2342a231ca4107822952101c0730e9a384a023cb27044201d2022c1e5008e154408c863903ca136c284804508a6296a022c595008e01142a881e509b63da45bc81190a120b0404a877f08a6296451b8a551382295c8b08e2d167a293438f831b0bc60efc101860510c623b41a186050b2e03fc35883ed1615080e7b48b7908c617dc101471f93822de45108f1d157e04041ea8342841f22ac1074509808e07942a881190a1218e604880950efe19cc39b8d8721c2349c83e85ec8a1301140238551058220245bc8f690f2e14244f08aaf148e34ec001823d0b3114262a885090142027c79c89bd0f360f0481645098582011c022855103ca046440487970c7212247b48b790a1218143008083000621ea2f1c167105217ac3e1890117da140c27e84b31aae136427085e3026a04ec19b40038c020f0461d80030e3d0fb622b83ec8a1320241608595008e01147b48b790a1112267b489dd148a2a9c71683c1189634ec1a189fd045a040407f871f0b321d142a984890a6639643cc8a6b142e0b9c025834f05051d165bc8745157d1e5e7b48b79153e27545208a1b0b32167459e8f508c732de43b187970f5e18e404e89b9181226f231cc6010c0a3da45bc8083157e21ec40a8639145920567408c051d063a6411f8d3a8f5f3da42ca90f90a13166428488e08f2f3da45bc89d514822a745158a1b1d020f0435682590f1645923b1c9dd153e291451783c11a7630547408cff0e3e2ad42cc463987821e5a022c167078e079402284db905a2ca2022c551008e079408c804502ce28ec8c089a91cc22892178c7ff187501160b380470aa228ec0f2811907f229dc178860113920b044c78605110221a453d894f0b2a025453c917b21ee26446258c3b20e2011421c8c4f0966298402585eb09b324047d642f182ce0bc41e3c453149d0bc62a8804702ce29ec2ca82c107f20dba11ec49309b5011e2ca82c1012a079440486a90f9e2e843c18cbb1f0a0b7c16d823d0c7218a40238a5714aa27044c3894714b638b418e8483095e1664302860101062afc48987630cf20d7c38e8cd10dca1c940b78a090f260bc443940478f9e1e0c0f28ba105be3cc431c823d19760f1c02384d88f2f38b43a240478c02181404a85950f9e1e0c16f8629077e0b0402380ab0e3d1d1681b87448e3f18043028b791ed240dc1518877157e21f444e814f0e3e0d0414d8c4b0ece21c214dc38d08060a6c1b8476790ee223c02f85f50b023af406981e118091d161518bd910e60e34201471f948e290c71688731d06344a023c0950b2a1f3c3c182df077e1aa4160809110ca023436881df1f12120c25a859d05f6011a177c38d10e5011e01980ff01f240dc1518083157e220445b8869008e0d0412182ef1ce63af231cc67b0f521b4226cc1e517420b7c26c43c78b2a07945d082db05be0efc3c18cbb15420d0c080831d090616641e3862f8cf218b68998cd0878f07945d082df063a27544cc82db0f061aa41608095101221943d484af15c6284c38e82f50e4a1e5c67e8792847b16540f28ba105b60b7c1df8f8519761e0c3e786a902ce0b0404a88091392263c53b8a7d149e08f400b862914f20f1c26c86050c0222040418341116a244c6b782430ec631e2314c6711c2d13662cc848306390f1e3928e94847b16543c18ba105be1f3c43286d11f0a3cc404a81670bd6111c4be84af15c62d1431c881484231b543388c5e840732542bf8e3516aa16042cd859918e23b843268101092a05cc0e38203047a38f20f2c1e50c5a18bc38f80890826059c316862f106618a47728011202e003c48288d1005e17fc108801b1f563bbc78f859b0b3203fc24a849309b2021c7a983c71ac113660b388331f563bbc80f8f1f101230ec1e484d88423059c316862f106618a47728011202e003c48288d1005e17fc2cd85990422021c7a989351ac23bbc78f82028423405c317862d001e00440b38833120a23443148ee50bfe166c2cc8495092600bc7788c3b18b2080c6b086730e6e38044028e1110360842101c0ff092a124c0808b0b1c5a080c3aa86ae8e3f079480b862f0c5a003c0088f248b1719e43718f6283cb114c0f244638b32124c59e859b0406118a1b7c81714e50796787874511b207943e286730cfe) (ReplayFast.packedGroup 6 0x2a484b87d30db21a947ef899486c304b451f435f800628fa0c0c58703023c0c563914085e321147dd42d38ce236ca158c72520a5096684c8a8e849b064c78c423b950241cc55642358e6a376c3db41fd8f9e341a0f2c0131e4d077e81c879100db144c03641678a9a342a0b0c3931a861e4208ccbcb04b1031e17a82351e861022001c0c71a02000a063c82f000501a668b8f1f1c5a134484c887e808b1b8c636400382ce000c09681e50eee2b4a001c045000601a41df80c719622d3a063c1e50a7e17aa034c0450006079458b8f04808b079402280030fa202045cc81e500061f440228081018e04640f280031e0a1d3c229804500d21f44040848303be127c11d81fd214637c4389816119cd08ee084903083fb07f43568adf20ad07f63568a4483bf046400181e50fa2011453380808233079402280030fa202045cc8c66818f3fbc5b04081801e3432034c7d11d0a1cfc14783ab201e2b740348d6d19cd01a63e883eb20ea004c673403793ae15fa013c1ef0499000e0f28dcd0006009c51e81e5006e3d4c3398a511a7608b4034811905a626a47308a2680d31f3c3bb836d0c5100de0018a8703ca009c54280451dca059c7878a8b006e2a2408c8a3d031a29cc4c989cd12a6114c52883c11a763abc1b684b300d2298c26c85ea80d3244422e86ab1f4626ba01bcf0f151628f44c989530f9e319c3bb8679077e0f9c1b68a511a7608b436886c9095e1b944458a0f133e0bd411a838d09b61e6c392836a80070794013816700d21ddc08c80030ce61cdc4d48f7122321a7a001c45303ca3c3c0348777004e0ac401b81190e9e20245bc81df21320bc400189c114b6296452b84d119161ffc3578241161a38b4063400396f2077c1789099078234ec151903700062abc5538e2d06c2020411d835f03f90d8655784890ec50d7e5bc849109e21ca472b42f1a13226f45228a3709a21ffc63b42b182ce1ddc3a7894f1392263c51d8a7b0d5a125417883c680d301a40138453008a38120efc2b1153d01ae323879880d3059c01381e51e1e114c63388290bd613b4022850300d206343e08dcb03be0464259806b0eea00dc0fe8bed12022024158835f14b6295c8b08a4d09ca178c26c80410fb228821afc80902ce009c0f2845318ce3c3c2f5811910521f0428184b3008a01a40c68dcb03be01ac3ba84ed006e07f4158835f00060f04151400389a22de4628834105e2090435580030b310d7e7878c670bd6140c259811908a6059c5238a4322c228e42f184d921121c32158ca5508c613843cb41fd96f2277454f8a59148a2abc56f8aa7206e38b41af81fd08ae15fc21f856b091e2f620fec34301fe21741b0889d029e0a6a035c4ed129e272453b8a4f14f628ec1e0834120e20d0c12080ff06de1a44300873b087e11347258a7909b21144530406983fa3164419800f0022104c0448087003623440178905206e312c69d834309a2426412080ff05e21d9c1af4027808a079456280691dca0fac1f6802710523b943dd816321062c440458715176501a6035877d0e9e0794022806906ce202401b82b107d6155c04442b183ca011403483671012154415885578826003c009801109a2426448286af048230022a8c2b1011101ae0f283ed00d620a465e8dbc87db1f0c2968e85103236a2035c1e5156201ac0228b79006e0d9c4048829077e15445628adb082641d400780131c5a1344482887b198623ac24983ec8aa32ac40348ac501110ac63dd816321062c04045406b83ca01140b38ab1158a20ca034c7cf18ce1ddc33c83eb104201ac2808e6b056201a2284c97f0ed90d8643a887110b60d8407f8f8e89c309041a044db897226da268c4951739132e12083c90681124679c8b790f261e4481c8bd886c321f442980ff0cb50d7e1e08da115761d1201bc037006616744c9428b985a1a22022c1e502ce0114096878315a50a2600b8cca827719c45b240458aa202540f284db0efe114c14481190c7201143e88f05077e0b7c16a836d02762abc5548af914320d0c0788b4f0b6212c426884cb0b9209fc1459054827712440f280950aa2114c3bf8289023218e40228f05077e0b7c16a836d06be1f4409d85090aae184c84e84fd0d621f440f2811909c218b457c8a09068603c45a783610b611ac63e881670ec23e7c2f38107169d18b63e88991068603c45a785b109620d842e48a1517e23d6c50244e18fa22a7c52c834301e22d3c2d884b106c2172450b8d9513f904ee0f2877f1e0a0db416d82d505be0efc3e881190c72114c048809503be1a048678cd10e4a05bc3e38df103d62fbc09d84e117de0b0431689871382295c510834315f21a1c8a4814308be216407d88c88c5b2fbc15187d1058202544c88341068600d40788b4f0b62120c25889a109a209fc50244e193aa1d3209dc1eb19e2415c1a18ea304fa03c409d85b08923079404a855109b6114c3bf8289023218e40228f05077e0b7c16a836d06be1f440b38a41092214242ab8613213a240427e8bed09c231fc5a744e1946e291408c848309621ac411c8a0706c216c427580f1020e010461989f086c3172426882831eb60d82248ca430122025434090cf0e4a1a2442a87c71be207ec8448a391d4609f4025836086bf1f440b3811914f629e457c8a0d068603c45a785b10962172426584d10506)))) (q (q (ReplayFast.packedGroup 6 0x435403a44979e1a1632245c5bd0f9a122a24ac5bd0f9a2c547368faf0dc61624243848b9efe2e5a243c5bd08d2024c0d78bbb1cfd11a6655858c88cb1bd441f8e6c88933d145a380b30b1911163938d0487571f2c195439d892a2a6a195c12d15350ca62e78ecc85c3297c1c58ea72086270c50142d9862e33aa10fc3ab149507ce243848b1581067e21d849682d71a243c98d6f053e095477f4169985620141d9885080a3134c02841318f961b8c3f7412b81ea3442093c1af024504162c18a8081b30a0c14083030455019603a8b711aa500ee0f9806500ea00ec1aa804b0dca25dc0f384f102d2036449a84a108ca1392032c03b0dca049a01dc1f300ca17242ea85db0bbe00ec1aa804b043e041426b84cf02d60cac03a80d90262103c27490c7025505ae1d9835502d6249c8318313126a4254109416b87660d5406c813109d224d40b582ff085a0b8c16d867f19a105ae06c84e9126a04c425983b306aa09440cf82d90c6a0b84443833504f605ac3e281b3083638ca170c2d901261e140398273085a0f8456384fb03ed067e06c84e9126a0ecc00984f50426067c5dc42138f8a112a0cfc3b3065e1c02082c3b303e601942e485d50bbe0d54025810506060bfc03a816901b204c4274893509e2321c109819f207a0b6641883e70861067e197819e82d30ecc01d83550096249c6bd9063062607341098934820b07cc1aa804b05060b6449381690f8a041216cc76d042a0d54025828307660194098855704a10a2606c8934843f0ecc1aa830718c5084e2328013093a13820f9c03b06aa038c0e88d7a82d30d5402585090505049e10f83030ed9048e31b80030c790196032803b051233e41d98123083a3542091c03b19f2012c1aa814101b2039c14484e9126a073424e801305fe112424f84a1076607cc41888430faa26ec02583550076050406c80e7051213a449a8cf9039a127400982ff0892111c13d82e105b21c8a032c04b06aa00ec0a080d901ce0a242748935076624bc0328075043e103c81d87c506061db43728251020b0b8416c8cd080cb119427384e30dee158c8b9880480770d540938329020a0ecc01d8213124e0cd4091827300ca10b201dc12708d20ca437c84b3020a2ce4144810709d200ec24f8b73076604240258169120e18ec17f884922ad05a604a853b04a2138c207846500e901960828109020e11a419486f90966049c144816906aa012c222839d05fe0b7c13d840f042a01d401d846509f6127c032844a873b241c1fb84a3073a0c3c1c2828f052a01d401d84651b9111161f28907094618c4667428986aa038c088c1d11b6d0196082849f021211a419486f90966049c02587c10f8a111414484e30a76241c03283e5081e18ec2b48e8c820b2ce409383550096041473381110246136a259c003000904161948469024e0d540258093020a07346db80e30a26131c26684b3088e06b40958ac70a49144e0d6812b09d2375423284e309e314847ba44e9842a0c441d9903a865311a40938355009613a40498109039a459c19484f100321f82278c12706aa13a40e68db701c60424234804b01263fdc0cf821f066601d4290880489d3049c1aa84e90aa213c448384a30b0d13c609385510a2611a41aa804b05fe1db4141821509e2041c24f85a919cd13a6234812706aa012c07380d901c6048c2b58dd509d2139c24f81108ad7006410a8d8b17e6004408884a30ee113a66ea8465075e01d4181856a88d3049c1aa804b0dca25dc0f385e3120e12942a884e909ce039c06c8dd50a7a11a44968ba30221178e3728355009625dc0938105035a07340458db70942038c27484e70a3e04ae1d7905d00e9049e0938093076604aa093c355024e17242c3c4db0221079e12482ff050504ae09381e70dca144c1aa804b12ee04ac19e8557120e04140d6808b1d6a10b425082650d9913862b184e483cf079c1aa81270b9204ac1d9883108620f9c6a4811083cf0d5409381e707660cf20f3c355024e13840f3858689c31f1449341e7842a138401d85c9024e012c1d98111035a1a8c13981e71fc1138609384e08b0f1724801821f024e04ac1d7818b00e915ae6348557812a024417f828300ca10b22a8c355009636dc27484e703a2147c195c3af1f8601d20f3c3550096079c08384a3093e042401d8bf5120d079e1aa804b06560a0c3b681e709e3094404a809109e10cae18382ff0656108c831855106260c3c01f8447093a1e14707432b86aa012c2a883130622067c088832b035a0734218455186aa249a289c3550f86249a278c4b3002e0442270c35509b70c4c49344d983f61a2a257c8410ff912562478b9b0259123e1ab8a9b06a20d6c51a8a5f14062a04016913d149505d6320817508c72144296417594be071432080f90b2a05d42e9858d0182046a161c463058512263e58c3488c7210c84f8d23025a2a045b6908487db292c2ca83c10bdd0e3652f8a0307da44947268ab714060ea40168805071a10fc1a88d95143910fe18783371b4a03a415d8074871b00b41d488050b2a147429185eb0b1216442ff85d3071a41121f6c3bf1f4e2c8c1d483c782ba37ba1d5c38715350e3654d802d01c23994728867b12b10dbe12188b3116e215c0418601091e16621b6c6730e6e3dc41b685470d761e1405490f086db19cc38d871d088e) (q (ReplayFast.packedGroup 6 0x1401e80130022003c404803f0cf20c0e4b887c30503245c80885a284ff004c008800f0fee020448d85ff0aa23a1201ec80907ea00f40098011001e1d3c35a86b90fee020448d85ff1622245a01ec0110026003c01f80630d9e00f43a787c30fee020448d85ff1b5216a206cc0d90e9e001440480130022003c48b827f0f86406c2d1427f81b2203400282110682003c0088013122e09fc01f8063128207942ed88c3011214ec35585630b32339c772427f9016036600280390103328404340399012004c008800f0bfe180c772891701021f0c1fa87f7131a246a002c00f0026004449a85e31e92004c008800f0fee246c1d18013001e00442f18f49000a1fdc48d89170072178c7a480d9102617fc4c540d9877e0f1c30940398bc63d2440680130022003c57e8ee51206161c00d40059dde003c00880130072241c0318f09000a0d541c4831f064207ec060827b084204f2002c0110026003c13f8f0906aa3bbc48b85610422178c7a4803900c6001446787f712360dfc1c090db060601d46de8ac701b212cc37280a50aee450a002c00f0022004c2b08413042233d42f18f49077e001430488130e9e240c6de801b123e109c4a040058bc60fdc1df800f0022004c48b856108263d2400288130bfe180c7728ce71d0a1f043e9855112061e12002c5e31e9215841088cf506823c241aa800f0022004c48b803f120a00e401780630e9e202c6d082810106001448985990d5602243af86cf12821b64213891e8503178c7a480130022003c01c80630eb61d5c0448eab03c900166d083410686094c4498881000202b445a8323048607ec354800505010c0e18182ad04f509fe7848355001e0044009891704fe0c641e3863684ff08440098011001e00e403187ad1a9e25f420d827f04f612cc37286d903f624a4596891e8c6f003c0088013122e0c64309c3831b6a20122edc6df0d9509fe0098011001e00e4031828304fe0d241aa81fb1dde325c78442118bc63d2410884130026004400787f71bae246a108c5e304223d2432081230026004400787f7122e262c48d42118022003c009803f00c61f3430986370b9618f42ed863904221b8c4918a33061e0c74836891a8bb70044009800f0c26176a31ec6370022003c00986130fd6176e2ed800f0022004c3e6803c8c730044009800f0c26176a31bc0130f9a003c0088d308c5b178c7a446138f9a184a314c7cb0db639d2309c5bd1a61178e00189d28bb704b44e945a38026003c0088f490fee246c1fa8fd7122d109e3eb88090f82004c008800f0fee246c48b85510bb61f4c00284268aa301bc1478cd0884f0044009800f0fae104c341803f200e3a142d18563084e154448184e712fa41042fc89288bb7003c0098011024616a674289168ad7211c6e045638c82048c001800f0022004c01f8563215e00b4837456380260044007891f0c82048c0018f49010e0f342ff856312fa41bc409856b0b0f25043a887d3011115ae0018f490bfe401471683cd1026368477880110026003c48288d1005e07943988bb51dde367443888731cde22c446086870d1235bc65182430392357c3ad8c131d35158e0098011001e021c320812300063d241e6890511a217fc2bd85510b7e3c240e28c8308121014783817d0bfa0a8477345518246000c0078013002200fc483858920460014213453b80063d2404383cd20de204c3a78d8703d1109e7a480130022003c48f844d0d0e1a2c3fb8725123607ec00890070026018c0078bb51dde082c48e827f05020b9c2138087079a409a213c3a3084e201a289c3cd0686204c07885ff0d5a120c2d745098b82129c2d744f58fa616a40d78c5e84570c445f58f9104550fce64886cc874f1f141d383f30d321c3c1c244f18f861f041a48cda89d3030407385811501138e1bd873889c3274400189e88993297c0018a5285df0e3c177449f974a1c6a24ac9eb14bd12160018a9088d33e645524465870a0dfc0d4848487af3e9c1eb90d28893377c541430d87ae0d02170c31302a64242133c48b1776024c655422b835e16b2075c4c9093e2f2424a882b0b7a1f343f9884105c211240278b59108611947e78d2b1eae125c1158267088212b423d807100e603ac3df80b70c76024418686c504fd099e2d984690b5908ae133822b08f62ccc6dd422b80e201cc07580150455132624f85bd0f9a3f3c23b846f1a5626a4110821700ea037c69844a3842e26a2170cfcf093e2f243e685bd16b2125423284c9090e1f3459a84a310562e5c42084e10c7606ac1f8847108ce210c17082d99c220b641c042e1972e17fc24389970f9a0b82270c5ff090e11c44208843105616f43e6858d0c563c0c270899705c32adc5528a3514963e9c17044e192f638445c78bc28993127c5e487cd0b7a2d642438467092a210c23284cf1cfe1324270806f1a5637546558091061a3a8c78844e1899e1efc2de80eb0b19133e2de8469835e11a2263ca5f187a292a243c5bd090e162224fc4950dde127c7e588430b7a1f342638fcf1a56039406d80750a4611ac6988bdb1249131e41588410b7a1f3426785b30b5a041c08484c689b725741a144c780de2b1c26384d3814a1622263c06f158e386431d854111a6131a267c0731ee63f3a266c3cd14a5131e49090cd1a61127e7e786e30df2121e243848a893b) (ReplayFast.packedGroup 6 0x7ec10a81570be217b428e8bed1be615047058075046605fa037c84910620ecc01583490e4a01bc3e187d30e8e13c419a80ed03f60aec10a81570be217b428e8df30a82382c03a850302ff0014170893282af388c344896b150d01be037815681bb16dc2d884a70bcd01be33c87c7158e01bc0c280dd0cf23d8c423883107660d243928311061e24cc7c881530d8e1d3c0bf842d05ce080c3c990ea84071e4c55b417f83623492037c6791ec62b1c1d98349067a0cdc831830f062624cc7c881530d9a072c132806e82af212441883b3069219e45638f6304060cdc831830f062624cc0a981cb0316055c0bf4203906221241a48af3061e0cbc65f817f9c46028a0a9c679000a2f3c7f440a39c4a2d2a047c7cb0dc6022e4218b66807f022c01f408d8692386c1d7849c807f023c04680048057080c33c803f01461f0c7b1802a814733a46e1402b807e0d2433c8737158e00ac39e8927067a1d1c831843f06261eb4051859108ce11047d986cd0ef2099438b81cb00df062c0d4842c807f0d24037803f08a62b1c015873d067a062c21f8273085a06a41fb406f8db20d243bd82490cf200ac39e87470da23dcc2c8403f807e0d240028779158e00ac83c892702fe418c5c183130f5a13fc707403f83962b1a00ec7310eca1b7c01f87b7060a1ed47f883010cf21aa438e871b0a3214dc03a8ec5003a0e9c6c680f4807f1b7c3b286790e621c7438d8427089e0e9c3638b2b048e001401f806f00e60f1a037c6df0e6219e43b2871d0e36109c1d386c7048e113c5958005007e08b44238a5f00ea154469d8a4a807f111c01f807100de054c5d280f515da2c12213c3010fa6211c39886790eca1aa400e87310e3a201415783c6803b007440280711c2200be1eb85ee803b01c45478a5f154a094c4f489ad12de106c51a8c15100a0e247088a4b061a30f4006801d005d106e0388d5709f1104e3b286790e661ee428c871a8603211418043c7a0162a6a180c6df0eca104c18083c7000a159c39887b4878f104c18287650dbe108433c841b0bb60f1c80444218e6615b43da441b88260c1436f87650cf21cc438e871b0f6a201c07a85191c21104e36f87651b210fc61cf83e108650f1e0a58ba4874f19e47c043a58fee2a3c0018a828617000c54b421980062a620f1c1e304310aae155830a87431f347e78d2b0f8e3d5c86590250be10d4e6a0847a864717442c643198fee132201ac6330c620792019c033006a0d12181c35516fd0aa63788baa85031f247d2883511ce077e00286231151042e3c5840a8173170c76640b5a116208c2a48824816716340748de900ea09fc402408188ce162200dc3a9061e2f844208843105620fc00d8015002e0a043548429016a020407080b9066e25546d587e70fd201cc2c783a508f6057c7da809507e9020621480b517c20a0435481df003620ac421884101020c3c1d482a901da02cc3d883190f8e0c0c1fa8093194e042c2d885c70ec10c663e6830285030a043e6830f0f8e077c33c8a948553006c00a830f075225540398c1c817302d400d87cd03be2f84415884310820c3c1d48ca90b7a03ac1f885a707ea0e1404a80b91fe50a060ef8a8301022f84420882b0552077e00d8017002a2f844158843127d02d600d8015061e0ea459180b51862255200dcbe11056210c4208081061e0ea45da81df00360cdc07683850f622e0c387838707ea329c0d682810fb61f1a140c28106072a0c154ca91153625444fc42818f9a16c200dcbe10852077c1c38bb51056210c18783a906a21f7400d878d00e201bc1d387c6848b388c0f6c8130ea22a5a00dc30f07520aec2d382291ad60e14232801b003207b40d4807107ea1c8c04a850483bf2ed40ef8245176909fe2918588848b2b1c11bc0e90b19080e0748ac683bf2f841d487e90e7a10fa044c5890b1a148c34c4087899a204a040c30f07520d4c19b80e300732b1c5da401b861e0ea41d08d6a802716f425386e119be004670f8236801f000c54a40058c5a004c008800f127a003c00980110036021c49a8eef000a32e401c891f04162414468836700c70c7c344868b064605e4154854a8037006c6b0803983ca022433c80050026004400787f71236245c21482010406089a00dc00f0022004c48381e501120f340028cb907f224144688063125209144be8281010217fc01c89170826142477290370c1609fc3b2801b18f239640ef8d731ec909fe0f280890cf209fa140c0110026003c0f280890cf20fe4404803f0e9e0c0a122c1e5011219e4007801100260fe440487ad06321d3c14040638d0607940448679001e018c0088013042200141fc8809007e12d4122897d0f5a0c643a786cf0e0a1cc438d891709fa168a18cc3f90026004400787f70102246c2ff898b122d091625a800519720fe40f2808900260044007890511a21174122874f0eca020400d8afb007231e439387291a95091610880050d0607940448679001e018c008801307f2202401f86cf12e20fd438287c30e621c7438d891709fa36c47eb824483cb178c7a4800519722c644068af881b31cdc3398f22807b1b6433886cc805f03fc1b740058c5a03642098005007a022401781e50026004400787f71bf2246a017c087079a004c008800f120a00bc3a880810686066435686af0a62165c1208bc4807b))) (q (ReplayFast.packedGroup 6 0x5b200ac01502190ec61a483b08b472a6c54b8a9515223ccc532456d899a2a6a264c8370f92239c41088250efa0f9c10841df8f9220d423c83eb07d2077a23cc8350f9238e441183d98efe0de2042cf630109056e0ad803e862f1fdc847430b862a0c5a042c08500090c06185904c828b0f646d0881280ff29b455786410b2a2a5c001904d17f500b6016856d0bae411c54b90bd12ca175c54b90bd0006411c03f802d0b1a2b1c06d8ddd028901fe016807f0ad9001e003847880ff177c26485df10562adc2c485a908e23e5a016c301005a2f54518407d80fa01fc3af43018b462aa4016831b0a86178436a87cb0601178618590de8b47168c53e85431432324c2edc3890b53175c2c680e51bdd168e2bd802d86162adc54b802d21d513260048a9683431f2c33c8777040e43ec0fe84c9093a0fa40d081230a822c822c3c6e107fa06b4083c1071d690ec61d8842c8aef06c458d456d825a2a5a2b1c1c30ca1152e51083cd1469150e2eb835b1735025e2e58109012d06b60d68ba289e31f14188c31109e114f64f88a410a77254451e45378f963f52291ce090bd514762558de68667062415c8333077914161f5800489f320ac53744f385ea08e427944f5938637ea279c20b04b9128e58c8a108917133457c4485879a100a227c75922090ebe29e866483b30764189c1a30cd10766334844f03b102ee13987cd024a19cc39b81eb0daa02ec09683131caa20ac3f2884106db0db439b8673015203647be871a86db16b42d981af1bee18ec2a0871a862702ec0f587cd024a006c615882b0fca0db45ab85ad0b660c4c79f40bb83d61cdc3e681251caa2d5c4158fcf0daa19cc237848b017625b40fa810d0e421c7404884f283d709cc3e689a9075e11b42de8b5703d6220c2c6446d8ce61cdc34f89a91ee2425c00d8f2084e71bbc13983af8cea1cdc4d4869f08da110c1d743c78cee3f4a139c0eb06fa04b43e686ef01722a443778bc90f9a0f1c1be8273090a03ac0968a53145227e40e28c09147d09ce3778bc912ea0d4413944858ce61212132c265105602ca242c7cd0dde3604251803e86fb03ac3e68671090a36041be803f1fb2091c59d437d890a006c07587cd0dde19c400c84ab1bce06b4338837d0e6e11b45f48d370a49121633887cd078e1bbc07584851c9206b47b844858dde1f3405c84f51482121475c44f581d61f3437780b91792129c33884ab164a07ec11184f916f6147464b8a1f078213d400185048a3b27bc60289f08a0b1fdc8ba44f9a2d228ea27acc97145113c61898f9107e5132610381fd036202d409144c79002347c2c640bf817e00fa24ec823036220820d6c5c70dc2129c65985490359123e4de89830105113e03889c6888f1ba43a143f387e61b1a21fc3bb1b7910de1a791388867000c5494429944e28a430180031469004600885ac884f06c40914029869a00a220dc677044d103e1888313007d0fde2598a9887db3ca41dd8b7110d50de63118378878f210c5b543af8ce607a4684437d8daa07a47b843798c4a001218bc317007d0dce00c867d1c810cbe3418ccd0ce61a7c23b858d115e36f206fc69f0d4211dc2378221042e01d401f80df0b190c1658785430e390c063398bdb16ae397418b846f007d0bfe3b4876b0009052e0a58f0a82fb033c3948583019e0dcc34285e1064a05f47fc42e58ea640a43c842e190ae115443942c38dee078a15dc7791b89076e38e87230a3a14120bac32b151e02cc5388ab7154a156c2eb85891566123422684ba828b32b428d87a71ead02ce37c80b3146a0b840a28a8101d6174c4f9883f10860aec4d381750096076c0498fb50b1105d60a28a810ba61be415d89a7016628d44f9884314be20fc0758a8f05c22a945018a9b02ea0fb215dc0b3146a051454086f90ba627cc42180eb151e0d6c50180f9098e16242c6847108ce3c0c57e83bf05b105162bd848f0af61be40598a3505c22a9454d812d005a268c16140b38df20d4400d8a4b016604c43fa85d3025a38da059c1451502174c0598b931aad05164208aa510860d4464c8a8f0af60aec711814513460e3215dc3510af60aec19542e1908217644f942bb934632645a5416ba2921ca40b542898fca30aa139cc99009d09a6319800484cb1f34598424b8b9e3b7c2c68ed10467037c01f422b8b1216342388f03073e0e02114c295133508564278c3e83cb0f9c1f281e48407001412582910ef60b920d6d02309ea42d20d0cb810009061615d822882ff0de462f41578ef2028e3bd800480df0f84002402b86920ecc015806f0e7a2b1c39f81d10836038c746833d20c60c3c189803f014620c40c58157085a0df40d483f702da140c254415785fe09cc1388153034e04f2051c43708620bfc13982710cae054a037c7c50cf619f4144892680572ebc047802b0692212403786e50bce028c3e98157002a005c18989270f8e1adc868415787660d240ab817f066a08547c8902282ff1f4c1888f910b65055e3e983b3069204340d681a1085a09cc1158334814720c403786d910920d24392817f1c46055c0fd8887014505fe0bf806f109220c41a48cbf042a09a40c285eb0a061c44384862f126506166f986790f8e43941898005007e140c785417f906201bc372804f0db221241d9802b06921c943e186c10e8e1afc19a840f01da) (q (ReplayFast.packedGroup 6 0xddc0c087cb0fe61fbc420882b1482292c29e85c706bd025e09881810b0e06043e58329024a291c009867903d628fc04b8dc718be120c38f4131802628ec1bb81a10bbe28e40988afb148506860c087cb0652068452081ad147d06860c087cb0fda04940d043298bba3b32098cf71002704940c087cb06ea1b5400983291481004e523813106fa01340c08375184a28dc4f8801306ee19041a6835e86fb0df40c0437583020dd41bec6e3026227c43e580eb147a0ca42718a4086eb004c5039089026227c46128a3703021f2c0928a4711f228e437085d3095e3b34415837d14950d3636a85d308ea139c27584a50835068651c8a47147a0ddc420882b1482292c2ad892a826306043e58131108638ea098c1810a8604c4525882b06ea0682098ca370302150c5038125148e0bd42ed848480272f5408c8131069a28dc6d583a113e229041bb81810f0e138c51e801306bf338c51c413193e206042448a470a4a10640988a071a9e0d7c29a44198a4a14ec503835f083114ee29289f106be06042448a47108614d65208a3707ae3652292c1810f96173c5ad451f9be200fa11bc5cf109a3f3c11b8e7d078f147c1e3437782320ddc1d0c125148d0dde520835f149628fc1bb8a3b1a4614943fd85a913e21cdc0c08679083225445038a3d06fa0e82292c37714760d7c6128a37100a0e241eb84191ca6281a20cca4b148206042a18418895f174c71f437d948227c43c3818104a60134009853a86ef06042bd84af147e049452381ad06fa0dda291c609168513562ad8bd914161e6c3ac887d08890df636a8f70835b309451b81810c8204940018a4b148e1f2c1be8a43035a3cd44e19089140e0dae17a8485071225320d6c0031496060433c836b0dc206b21bec181184a04940018a4b148e1f2c6de838909aa0df44e1853c89ab28dc0018a4b09aa281a20dc47522e615d45d586a700e6106a271c95109c512be08c8a4088bf16f46b243618cea00fa0c0c35f024a292c5228a470ea228fc1b08d2310822904522914503021066075836b8a7627c215ac7c9106a37ea0e7c5d70fe506060968169184a02962eb90bd06b616a42c4858d17ce2b1c19983bd014a0ad44d4828500963d5a0b4cbd50259052637b8d32823304640a48a4a823315840b48e25095e29240c08845029620140e78a1f0232315452141199c4a05a42b084af14920604422814b100a073c50f8f5b09fa28ec08c857f089a117429285691471073e18d8d41083106063fe81698ac22b1c0b7873714861cc4392864102d229240c08149905e05220c0ca47146e1a1c34489bd1306292c1eb814b06d6309c6168a3b03320e4c22f89de82d321040a4c801071230ac3fe87250e6e2b1c0c48a43143e26f44c1868906421a1c2268d5f0b2228ea08cc297128626f432081191f461a2c34382a71b590466226845d0292046450f41499472250c4de8641185614bc2b0882f148e28dc5258e25029205bc56387b2829336b42fd872905e623ec3cd879311e6073a08cc0d1128626f43208a3f02d2290c28981191b5a08346c2868a8233000c0b48a43149603444de89830b023a5c2bf80370d2a0e243448725100e06040a481188a270a5c71540d181a2305a20cc7f7023228ea100c7510a25046671287f71eb6287c4248a3702d2290c4228a47179645243208943137a260c08c8727159636b4611803683031fdc4248a370c8217fc1b541698ce614d20a5c7f71c4a05a45208561029620143fe8181083219cc10084770dfa0ccc32a858c883320141c487fd06f61064644858d0caa052220cc0c121960c8427e8f5b143d06062c885891f2a174432f81810bd9052e39287370e7e2b1c521814b0d0e11342c88589165e062432a880082d338943fb8943137a20243eb86410a4605a42c885890182432c27e8901030217b42ff848f0e4a1cdc5638625148605bc0c491350d12200450f832110a208341fc839916aa10620b4c7d7089a18940b488050ffa02943118a1f0712214418f8b5d084607ec2388477009e0a1484445238c82389452388090fae148c2c888030b1a113451c85bf0ab628f43018bbf0986166c0da804101e204f431186258e4a1cdc82c4623900a1ff420f88508a4703948658ac709fa123e8298ad686d729048a383cd10260fe41b58a1f1c4a291c4cb8fff0cf214d45218c2722921d5c1e68943137a260c29188b3116e123c81680fb03223ddc1704535840235a46de45238ea20f34802902d1ade328c121436b948238944048943137a260c2978561148e28dc1eb8997194219e43a7875706d61c9439b8ac7148605bc3448687184e4014616844d1ade44d451d8ff908be03ec4ef447d8a6a0b2443e43779472290c22e8fa30d0e290c3938729147226f44a18dad0ab628fc320887310ce290c22e857b0f0e130c59686870e4a0dec23e8523143e082c1bb45239eb6450427e85228c27103c19d45e38e52082474945e18b8e1f345c4804d1d22326c37084a7002219644b944e386be292a170c6890d0e081417043c78ae614e430e85ac82d7017c0b54175824a05d20a9c01902a50bf600184e285af000c656416d80320f1a0b2c2d705f903863bb8c8e807f038401f415982b200fa0afc15f007d035e06b803e81b7036c01f410d82ca00fa05ec0bd007d02de05b803e815702ac01f4017802e) (ReplayFast.packedGroup 6 0x456a0f4c67303d22a8a19bcca703650c1678581230bd50bee754869e85d316944288463146a0ba45408a4b14be3954556838b064203042c8844d20310ba65258a5f07160c840648fc114be292c7408c0513d226b434a90188427036c2c741e9842e088403a815b0bd902ee08685f122260ad2021c6ed008602ec094c67313521cdc4ca869f021f0c1439041058dda21044c2810e8177010c6ad8128808700a400d81d88053010c01486ed0ce602ec350810500361a6c54d4105943a049455b804300521bb472a884314be0bd433980bb0d3e11cc51a81e9066d02ee39b8029824a28745568029146a02ec5598c2514be13cc55b40bb80861b843e5802905d219e43e38f6100262f6c18584a107e500a602180bb042600a408242139e6a04942f0410581760ba40218f3515362a941c68a8e8177309400d8db88087309452f8043146a041450182e9154a29c405d8a8f024a2adc632838d1c45010e1098a1d14e20414501804305d202ec54782fb06c212fc37342fb954a2adc2ad8a5d1cf61cdc17d8ab2842729c450e810514062ab4105821286c3120c24686291565084e0928c25156e23e452f4105824a0ba40828bd5146a28742eb80bb14e22a3c55b8c2504262acc11c8ca5155a19cc39b83611546388c5fd4361943a297c17a81fb04b9084e174810517aa3d84009821315350d762c6858901ca0d365638e06842719e42eb90bd0b522c742c48ac721ea110c18541059502044c1748aa514e228744f4896f184a297c0928ab70656084c556823b15360e1c009908d063615fc2fa85f70bc6041443a888d01a6099e0568c3c84271b5423641eb889a002a05dc0bb04262a045eb8a350b960ba450e8ca5155a33340f584d304cd0cde00983d722c9084e2bd82e915360e1c09682132119099e0f586d50ce61cdc09287cd06d902ee13382e9143a04945018aa514e22adc2ad80bb047639ea133c0bb0b7a1f341338e7f099e16ca133c5bd1f9e34ac7ab8267088219e485690cb15350cbe55686d5065d0ba61748d5b15590ba650e88411bae1584615801314be389c51a41df8d0629c41498fcd0e9e1dec84341398e9e127c363410f827217643fa9151001e1fb40ef810e801300240964139827215a42ec8d291d1504e62ec87f50cca19bc09c8e1f0bb20ba43f687cd1fed04ce376847508be04cc45142fb889a0bea189c7cb15a615dc56843118a8a2b4a181c03f066d0bee36a8e4684271f3433c87c7081e0c4428184ab0902084a171c7650e390ad615a87b10bda17c42a08004856b058c581429f8f221e6c14f82c910b10a0623a86ed0ba613ac2738539083508de11b8b7101d20eec2c8869d08de184a11bc281046e2bbc33b83608503164411bc4771eb5019e039874b00cd04be1bc89f7000904a67b08387002502e642080b90b861f3409489730b6618846558d2a825334ac3e68e6d025202e411b84411ee6099c03886b7025d08de2e18588825f2b9c05b87c6825302e43e68841046d02e605c85c30f9a21045c540b98b861f3405c88410fe204a409781df9bae07663fb8012825f2104383800f155a29c451a8a1d04162a047498841182104a642085c30f9a3f24097866f078e3f3a05cc7cd0172210436a87cd0b8604a42d885b31fea18745dd84b10032076433781d316e21a9457882b9100d07662b9852100e62bc2094c7cd0b861fc40948d5d001e170c0098f671c6d003e1408835069a003c5a08003152a000c529800f069a2f7c37780031422003c4c88d5d002505c63aa8acc801f003c1a6883502e21e0c3c0830306f20c4c0024171801e0d3441a8bdf03be38e417181710ee61e8c336800482e320d43e4834d0fe22f7c0b8800f056a1bfc1ab83af03b1077e1ec800e82e3003c1ec84c908660d3441a87c9000605c471f82fb06ea077c00986f306322a5450884f31451003e3e48835069a0d745ef87f106a20ddc1be90fb001d0df635481250dfd0dde568835d0f9220d41a6884d17be1fc41a886e110960ddc1df80031dd228421bbc7c9106a0df42da435d800643ec54a835d106a1f241a687f117be43ec1d083570dfe0ddc23c43a186ba20d43e4834d17be43ec1be83a10dea13d41f285ff0c3e004c1d2800318e227e21f2c827211607621d0c8350f920df4009800314222644529435d906a1f241a687f105f62b4424e8f93000a0f941ae83bf17be20043fe8ac703a6062433784df19a90df6411882107d20de21bbc3e507ce00141bc834d0ace10545ff4375906a30aa1a6d0fb0b86000c5418003152a17640018a65091a170c2ee800306990d7e57e89f8869b11242ce4303906a0c0a194c9f9019e29d2181ce1506f238e217dc5d90df22f7a134c63104d10afe41c8d3506f220820f2c19905f623a430741d78c3a188400241ad8c56189c00241a19ec2004a083c7d3204616b4084810702fd060602f85150a1a0b8473b82be82631d6c5a6409783ae213c181403583ca00d4412408b8b0215fc74b8ffa8027060404586e11472004c51d86d514860ddc57d408b83021f2c098808b002628ec04b89f106ee2fdc50f4131812e27c40098a3b026228f42718a4110822fe46158a1e826304c404b812503021f2c05c81a10b8e129c008804d04da19e459d41a1812e06043e580b9148228dc0928a4713e20ddc1af4131812e27c451b8125148e))))) (q (q (q (ReplayFast.packedGroup 6 0x27c0508903046a2782085c4e1042a042a171c3151361085617183bf054627041f189e907be0f8400287d7042a1f544e88309013e02843cd87251b7d085615189c10f8203f44da807b00f201dc02b805300aa1f4c346823b13c20c1c17f8e89069a18742b39069042a1d22171c2fd065e1f0c1718da9069b43e42ff8e8513a10cbe15189c08657056403a42fd85fa138218ac09b013a30ba17ec09d01420f344e082fd13aa1944408809f01421e64184c90313c10bf61e689c105c721245b742c9856634ba0fcc0f103f10ace30184e0853f026c050845d0985098625989d084b72724125c9c508ba3b6211dc7511e7108d63cc875109c1087e09689d081fb01dc03c805500f6014c02b80fd22a61a32108c9c105460f34270410b8fee26f207ec0fd021627644d481fb1d3d07064d487370d3e342428d8f5a821707044f0868304a6027c050810a838303f412981c1105a211c4f489c10413027c04e81dd879a10220e0c6790eca1cc438e871b0f6e1ed411a82d10a320c245ae856a81fb027c04d80fd045a098207ec0fd13ca1b8436d89e100aa015c03b807900f6014c0e0899d03ba3a7a0efc7f7005107764e28679013e026c0508ed909821a142418ecb0e9e1e5207ec1c10fae077c129809f013607741308e9f045a07ec104821f0e0a03f419d8389042103f6187840f137a128418e80fc843f19e404d80a10eca1b7477d86d08423359c1d989c08413030474f809b0382094c0ee805500ae01dc03c807b00a6267404e81211362039c4e489ab013e028442a89c50dba1e6c4f041df8382094c04f80a10fa627340ef89c50dba2784085cf390f3607743928805013a0e241d9810b1381077e02a805700ee01e403d8053133a094c04d80a103ba130c226845d1392164404e80c101ce0d1c4d841c18dae271436989e10cf2027c04d80a11d3e130c0fd844d1a9a1a920bac40f0119054e33c879e81bf10d43264015802a054c33f8681021a1f1438c84fd073e0e1200ac0df06c2054c27e8501073e005400240df86160c5428182fc8167057415a4029805202cc0ba8d5b01bd05d60ba8a81005208ec0e0835106b628d46068a02838300a40e086e303be037c0ffc8410fdd077e0ba83aa83830cac0baca9b02ea2ab439b802901be06dc10b8221049505d606f907f0b9e1a0c7ab886d17ce3c2c885821103be2a3a0a9c35905f9037e014815302ea037c2a18537065e1a0c0598a9b0b123d5c24b40df82ea054c01481c1155a1bbc39b867301bd07060e08175024a054c014868301662a6c2c48f570bd617c45f38df502ba2c841a6810c838305d4075802882eb054c1ce802882a704940a981750fd23f9454d417582ea1f2c014858b02a6174c2eb8a03184a1b8c027857b12b631ec159417582a6175c0e04153805202cc612815303fe172c18d802902ea1f2c371867915360e1c52587c722fe3904116830c82a728d454d8029025a0e1c3e586e30cf23d8c58e840f0a063c2c0a941ff94062a9452f81c51812087a0e0cab3140615ec2e9895b198229c20ddc503061506de3398aa2833b187c41e825b107a1f4425b8fa5000905363438a92821f0a1c087411d8cf20b8a07ec7f713d1031674b857f1e3e3fe202ec10d070900560b18afe800f2adc1748aa50d121a1c00a816f018a156c003805d01fa28d206ec7d301b901765528f1f063629c42268aa515022a6c2c48cf70baa17fc2af8a02800f2adc2ad8a7102de0174226896f135a190c2fb8a810b22162407e885f0baa28d47b58a8f15ce081471a80ab000d03160b7805b156e1a1c226868907f227a44d6879b0f220b2406281770bee194454d8a810bfe162407e8a351d4a082c2df82f7151e22fc302847c81fb0ecc6f740c58f221e6c164805b0d1207ec1fc89e9135a194c32581c1036e0e4c5018083118e0bdc6518a3507660d2c274833c802b2adc344868705d20fe455289e912de26b400a805f0a2211542858e7916aa194c3cd8393032a0b240e388810106231c17b81ff04aa216c0798344802b2adc343844d0d120ba41fc8aa513d225bc4d680150416083450e829f10e221d4439854d0ab6154c46e886914e201240628a8108ae357c34a85810c86192407e8a8f023a2acc37284a709ca012c1ba411d89ba21f4442814d200203ec0ce40fd8b32166c07e8f3b093103162ad8a7112de27a443a88d7089a15ec2308591018203146bf8a02818b156c538896f135a047409080f10376191c79b8e3509ba2a3c5a38ab2802b2adc34481fb0d0e0ba45528a3507660314104843908a210ec2078e9d14e23f1419a803f14060d24620801518422a3a00accdf168e06bc00a42098af627a44b789ad06da0d241a58a1d14060824277887501e6235c1a2846104aa315a1b6c1fb076615ec1fc89e912de26b419e80c101ce0db4501887511ae11842ad829f09de03cc758436d876607ec1048a1d06920cf40748dee818b28d417483b3156e1a240fd80c5041228741a48887067a0cd4525840f1c6e140c86540c58d0e2a0422b88550d0608ec51a868913d225bc43a886907662a0406283f9154a27a44b7858106da287414f8049007619241bac12114050db61d98a81018a201434189e9135a094c277836d14063364563436d81e63132062c1fb13d226b4060833d06920d2c50e80c514050d861ef90f109fa) (q (ReplayFast.packedGroup 6 0x14c0c041e580a60792045c0530066022a0b8c03300a605c215bc03300a61352159c05300660b820b5c05302d50ab602982ee82fb00cc029817c8557014c22241f38066014c0f9406380a6018a151c053006633f214fc03300a63fe2130c03300a60dba12bc0530066095a125c0531dfd08f6029823c848f00cc0298610818f014c01980c6806f014c019803680d300cc0298068847700cc248423580a63c72119c05310b1089e0298033126d08960298e6e8443014c676421f8066014c5ec421d8066014c46d421b80a636b20a1c0530066050a10bc053006630ea10ac0531719084e029803317890846029803313bd0826029839a83d3014c0198d9283bb014c20341d980a61a420eac0531ce5072e01980531d31071e02980331d3506de01981c6834300cc79b419d8066014c449416d8066216a0b4c03300a62afa0adc03300a622020aac053006621f2097c03300a6218a096c03300a621da041c03300a6020a093c05310c1047e029887880c3014c030410b80a621d205fc05310e502ce0298870813700cc0298bd08113014c586405d80a62c2a004c05d0f96002202ec7cd0f960adc02e85d317261f2401481d90166041a02ec0890f9a1f2c15b87c30f821cdc0db805d06f62bdc18284fd00ea02fc074821d0136056c09385ec817f1f343e582b701121cdc3e0805d15ee0c1427e837b036e02fc03a87c9044e0684742815d084e420a02ec0890e6e06dc3e487c304420894156821b05722b7402e81a081131f343e582b70f8204947f287db0b123d5c16b85f10e7e0222059c3ad0f8602ca083c88900e902fe3e181e90442085c09385e900ea08cc05f4007800e2ab207ec0fd149629148948a4681fb1fdc70140278c6a03f416e802681fb1c8c2a0863b03b6024460d40858dca19e404240a38fa60aec05140a585a20aaa01dc03b01430ecc6f78dbd19b1027e37284a70b92041a004c12d0b9e2104004409d8dba2ddc16a8b688137056c05f409787d60e0403dc1551bdd01e614a828f02be055427d807480ef2a5c0928a9880af26246c1871c80931b8c3bb86790091015664a8a6480931f2c36383110625007e029801f059e0122018c053003e00c443f405380a6025c4f280fd136a01544e88c251fca015c4d881690b52175c0528e110ff616341ae914b01b5015e02b83151399015e029809713ca03f44da80eb043d01560298097043e2792029c09713ca026c07e89b50dc61f2c0ff805500a6272202ac9d509c203f44da809713ca150c07589b112a22732029c0fd136a025c4f2809b0dc61f2c0ff89d5013a028402989cd05661942029c0fd136a025c4f2807b00f201dc02b805300aa09cc64c824b1339026e27080fd136a025c4f2809f013a0d5c0ee89c0812f025c116809b137a229c270409b8216270404d8dd113c1042e02a805700ee01e403d8053012e08b4085868d0d5e1d3c330809b13c234ec6b382a3137a0e241df87311779042e04d89e10216084404b822d023e26f4453834113d20efc41d8b68823f03f44da86df060e104c73a87650cf2025c12382491d120e7c03a811f13aa0b244e6851d1de60c2c0ac83e10396273c19b411f909e07543de83f1025d042e3b280fd136a1b7c04b822d0f9e1f4c4f489cd0412229c16489c1137a2754183884f08420e7c8ab82e28137027c0508f390f361d3c392809b13ba042c4f48209138227a408f88110ac243e208fcbe5012d042e04b80fd136a092411687cf15aa025c4118829105e3ea415f89d481373ce43a78787012e08b43548ba713d2198438e87c10d02431c4118831105e08d204bc16d13aa158410989cd02da27544e0819d1362025c04d809d023e08240788b6313d1025e10a89c5138206744d88097021603f44da809b013a02844e4829f13b200f40908483019e12f466489b8833b025c109816d13aa27342e282a3079a0f044f489bd0c3e3cc47df412f8ace001204bc07700f2015403d805300ae1a340b689d5021606744f0823b04c227a409789bd05fa0efc1e0809713810bf6085816d13aa09844f48213139a187c10a89c50142026c2608483068603c42db4261833a27840b689d50fee37e408c425b9b46204a04bc2151db2113404d8213139a05b44ea80fd136a027404b83071362013c090828301820d244dc80cf139216e42c9423b8fae09820cec213139a05b44ea810b013e027479c823b0e9e27a430f819d105233944e04213842a27142ca816d13aa042c07e89b5013601ec03c807700ae014c050805505fa267412d8ed91d7e130418a844d090626c42e882130dbe278479c874f0cf21b42109c3730d9a19ec10942fd842a2714085809b0142130407e89b50906123401e89dc82db0b240b641f98b2211dc2378d570c2505b610a89c50136028477e82151a5e17fc0fc89d9139a042c3eb80fd136a01ec03c807700ae014c02a803d0d1a3b6422682fd13a21384259823b0bda16dc4f0816d22121d045fe42fd939a026c04e85ad0b7e16445af89b083f3273410a89c50216026c04e80a1053e13044e484830b5a16fc0fc85b6857f0b244e64215857e278410a874f1e71085607e89b5042a2774372810b1dad0afe07e89b5042a2774372810b074d085610a8210825f20e415f8d350ee604ba11ac9e11382027c05082a3077e0f344f487990e9e20a42ff90f8842b) (ReplayFast.packedGroup 6 0x30944819041061e353c39b8ac70e7a386c074808d082e31742d38d6a802b240c2b08015074601fc2298c2520821c942d1407f9bde05747dc81bb0569005600a8c251206052c860401b876a108c20f849a802b006c0278453153630942298d4f0ac2240c259804d000e1c944028015076a108c20f849b2119006e2298561184a240c02a807f00362a945388ab3151e334c2268a9b0b2203945638015058e123a03fca8b00fe2a8200dc90300aa006c5118a2f1d922b24513401b920601540898c250036023c05a8a69009a12cc53240b5984a02d455583f7009902d63a889031592052c5e68a86811f023c553401b8ac20fe405a8963153e29ac8278a890ab632545df81771f1a006c3ac81b70322166a00dc59b220a39e400d40b58ac21d4405a915f14c6252c2cd8b3d174e1ffc04440b58ea215848b1875108a630942b08903173e306439290412125023e6de83891e9a2d7202ac5bf016a16fc17e84530ac2309482085bf011e015451f40b585fa114c2b08c25100a16348208389018202d47b09064816b0d5405a8d4f184a20142c4858d08462d7423584770a36036c3908d0903de07d413e87c70fa61bea05ac67f0d02036c2c6408f811e01dc6f78f8716b9023e22985611ec101de072804480ab42f45f38def09fa2d72015c3b300562012026c6730e6e1a7c23b81328093062415e827f00e901161aa811080872a0c54d83cd0c82211454b82f50812065457c8a950fa6010c3ac87570425010e17a83cd097231e472c83431ae6143c29581e4801f003c41580548037064415f40118eae05a2007c0290fae01dc021800f14222a4c712801b002228a4529820b06d500463eb82ee801f01240148009008a29944e189f9011e2a4400786e3024a254454185c71932129c8118011216a06bc136863b0a923ab2024c009008a29944e1812913f101160078049184a294c0478a9100521f5c03b804d14ea01142fa85f700862a4c4ab80b50c0e182415b40b5984a294c0478a91001e1b8c05a8bc913f207143eb8bbf00ed02d6014808f184a003c37180091506388c33c84cd102635dc2cc400f8fae01dc0048a95017202d40078ecd0bb2170c01481df14c902d654a8009152202d453289c313f203ac094c80904ca13e454140eb8fae01dc0148a91009a29d40048a65138627e46128a53008a010c549812512ae03ac5148351193204a2075c7510bea17dc8a482270166154c32181ed0eba0f440aa40b5984a294c3eb8077009a29d402285f500862a4c54a89570ab602d205cc7d700ee010c5498a95184a294c0268a75008a255c37c8a65011e2a442ad85f5016b015441580290ea23064394822680ab309405a404d809a27e40a886f5152e150c54a835b00aa02e40148b9f01d62a0a05cc04d13f200244158fae809b00240268b1514ca02e454a8113090e330454140b981d62a0c05c8951009200a2026c0eb150601344a880b99522023e4208280808b010c004804514ea023c58a8a65024a2a5c09c86e3152a073c548800f017200a40efcb9f1505073e04781cf1a9e294a0e7c009008a29d40478faf13f22c54532812519c62a5a09cc04514ea00240478b1514ca049454b8faf13f21fb43f785cf06ae04e4548408f824a023a0a8c00906b6073a047c04514ea2a5c42080eb10562a44541802912a227e41ad854300aa2e7c54a405580121f5c5328d211ab1011602289f900862a4c00489c315f62992022c00917ee28a41a88045152221040ff82890fe101165fb8a290fae01dc1a8800900aa01145cd808f1056294c0148ce314ca171c094c951150501565fb8a290036004c0ef8bf714520d440948a831932299402a85ff0fae01dc264813999c6294a094c055152a19043eb807717ee28a40218a93001216548b08e230cba299202aca9517ee28a400d80130fae01dc0218a9300120154541916114ca29fc41581de80ab1f5c03b8bf714520d4464c805480873954021884314a5010e72a8043009b20ac01440438086006c7124043901204e40948273009a010a094c13904e604a45088e5510822a443eb807702a22992094c7d700ee1d4454a86d5025104e60048309152a19c436a83070e9e361c39b813886131f5c03b8751060f202472a88411c46328205ac7d701690bbe6cc8a98816b2a6405a8281801e14b47128028816b14b454c8a53001238940098029078202d454c8c2b14520e2c03b8a910012394c5088049152a3a9c4fc87071aea2a0c1778a651ede1272048c0950122048a099cb5d1b79041608f890b0e5901360758125020a0a04099804c807f00fc2c642fda17a2b1a177c009024600148338e38826704cc14042e38106231c0e442e1911a042a033c6d900cd0b763748eda85af03940c542d1835e2faa167ca291ad628fa0eccfed172a1dfc3be8504805b322c0ec86ac8013049400487c900522a5c71287cd0f962a540168e231b321d4404340c5952a014e5fd8a64805b1584029802d00121f2401487cd0fae2a0c266884100ee2af45088d7506bd00b60168009018a294c00489f90f92301c01440c58f9a0024541402d8f9a0024541800914ca0314029866b005a1f245cf8028818b00243e480290f9a1f2c09280c48593055405940c5805a2a545418a110ea208e472786b280a71f2c0048a94806700cc02980c4857f014c71741818066))) (q (ReplayFast.packedGroup 6 0x294c024800d147e00b42838e11007e2a0c0638d9d068603fc60a90371a3a02bc54d8d3d02d236f44ab8a930e4e0aca057c03f0ac2294c0248a83005a031c1a180ff206e20bc0578a930e4e050a016c03f0ac2294c0248a83018e36741a180ff15fa305481b80870c82255c05f88a101aa102468e821f1a7a2aec54d882f005a07f454a4101832e04a2063c561018e20bc2b640c78ac2294c0248a83077e021c320895702022a6c413886b104a1d3c39287cf0f2604e454a82ed0d5e1ab41e580c68203158426640c7848e08f2053cbcb0a260274053858103d200dc34483950449029e2be8117043502762bf868b041a086a01fc09d145229d401f8a9b0ac2294c794882f0712003451f82f91e8d027601f808195360494435403f807e28a404e8ac701010276712809d152629d401f8a2901d201c47ad8725195e317201fc56114a60f34024809d152629d43c3803f010e19044ab800d22920d0c51f80f1014e37bc06284490b7208047e485af152a12b476a40c580e21744072859306ba11ea053c34307123844202832101d6141c08a8173014d02762b08a5314ea0274514800d147e19cc39b8dbd0712384418f8477160d027639b8081976a3892024c56114a62a5c6fc8a3f001a05b201fca75010e00fc54a804905e22a5a024c5610b9a01ec0248a9a80f7294c266875119421ab41a182010b2e2a0a02bc74f1dad00fe53a85cd0ac2294c01f86dd0dca2a5c508807b077e015a01fca75007e020404e405780ae394c5c28a9a813b15842e6808710d60fbc40282791c220fd40d18d7081030efc0438cdf1506173417e835e807f29d401f8a1100f7173404382f1152e015c54d87cf1ed9015e2b08a5305ea021c2668e5308120e240da88050cce1c940b3403f8ac2021c6338a9b099a32c401f852d02c100fe007856114a602042b78a97099a02ec33c85690aca15340438cdf0b9a198c04e840305ce01ec4e9820304921dec01f805703c501ee0d987f7147e384403d409d8ac2294c1c488050e4a1e6c2008a830b1a0bf4060834713f102062b08a530b9a021c3338665036a20bc54d84cd080a0e247f58dee807f020401f4087813a2a6c04387f7030902760a78a83013a021c41c810f0bfe2da4062409d8ac2294c043883906f215bc0a4809d14222a5411c8d3b0309021e2b08a53010e2a6c1bc814f1506043c2ff8957105e385454a8599167a124c10b852d147d0126794886b0b9a01242c64087952e17fc2b08a53010e343c54a4087952e1aa42b08a53029e2a0c04385ff0c82063c53a85990b36120c2668fff19422bf40808d3d206e056c0969005116a229411680c701aa1b3c508824308121b640f0878b18f9063e2b087f7147e021c0878909029e2a0c2968655099a163457e89f906ba036a0a7c14f02da053c2b08a53001a06166fc8a3e829f187c54d8e250ac2294c30f8a9b079a2f9430f8a9b0ac2294c1e6861d03ae021c2ff8293031d043e04385ff077e06c4087809505be0b6c0a78185153618fc0c7c1ed152a19e43e98f5d03b50616087881d07d205862b08a53147e00346158a28829f043c1df814f103a0584532856f029202745088af915290586043810f029e207430f8a830e5e2a4c1f48a3f0ac2294c16a82c1077e17fc4ab84b5187a040407f8161030a284436f80c4830b15845298a3f1c4e05b62978a2882c33bb43db8725015a05b47c1815a829f15846fc83ee821f06c42b0837907e9021e3a785ff010e2a6c30f83790f062a5454189570d5e08f435640af8ac2294c1f68e011452003451f40878e9e17fc2b0808680f30a4c1478079000a13dc27f832a80df0f7c03740ad9ade0d02029c1750f321ab42948168801b0f0460281fb07160c840068d9d080a100c7958a1105da014c549867313521cdc00586d90de22a5453280ad021e0dc2056c173031e02bc0a7889d113204b40b88b4c80a705cc1c58957040a014c14e8371031e02bc0a7889b113a225c0b6812705561154343405392ae22f445d88b9023e0aac343845504ce05b2006ca9707160d9c60483c100a603ac60283211a7630f46ce8403001a0954056811502c105d63cc8793054e143c05f4053947e0e2c3c380530bfe38a465d9147152a2a441e080eb09962be43008d9d05c6100a029c053228e2a42029ca3f00a616540ba4177813e2a520baca3f07161e1c6028321064e0f0469d8c3d1b3a100c7538255001a02b40b0c1030392231444a4053801e0e2c18d83c107f2255c54183c5180a0c8469d840303f63b8411681e104aa00341738a1104c20b0c02941518256084209ccabb02c104ae08083430253066c2cd40bb8dae19c439b8baa80ff14b403f830b017504964178d9a80ff01fc3fd837a82233b442c6858901b6039423b86770f4d03f633c8cf281d70f2c126840481731e2c0b884030326102a053c0bf2135023e04188c6811b35cc14540198aba018447a40178c8e102a00ac903184a353c2b08453002a0ecc04780b90e6e2b1c39e873f01d20064050843706963f2c0e882d702ea400c2c8813d088609c41d88d3903520c1400b401981d21bec392804f01d61644053847b0882110c00c81850b1a0d2404685e50e8e03f421582830256094207ec18b0aae026470790a70b6d03ae074833d0b220d2422680fc81733dd400a40b586960fea047c4530ac2) (q (ReplayFast.packedGroup 6 0x2a5437d82e70f160bd41278a10807303a404980391c51024e074804315061f446f7851f065a37aa021c09301ce377c0214093805a2a442c8844d010e02245da8f5b1c5211c428d8fab14ca038454b8cd31529022664f8a92810f16440fc84770d3a3d6a040c0bf11e1019e3a989e680bb1a0412f4057804e294c0168a9113f2071400783c112ae30f42048d1d080a03c422480f705e60e3c0d086510bfe3bd2029c02714a600b454883c11b29010e0138a53005a2a4406080e71bc227e201ec4770fc500d633887cf0eee038413c871d052a3f7429f8ba5161e019c6c34027806a2a54016803d01122a0c0518027012a37f2013c027006a2a5401e80891506028c54d8bcd1c49009e0138903152d009e01a8a95007a022454180a30fa600b40298679008618ec2568549004e4392021c035152a010c029800f0cf200f40448a8301462a6c3c38e2507461f4c04983e1034a06bc6538f5f00ae08bc04384ab0d9a0d8c1fe870480a700d454a803d01122a0c0518a9b010201743a786790fee28fc1d180531ada029404981a5015e015a052c035152a19e43c387d3005a2a44007863b1de602140bf90e514ca31bc1358d79177d017601a8a95007a022454180a30fa602940448a83006a2a5401e80a3001e38a41d180530cf21e1c0168093034a3d7c02b805d015f12ac3e986d10a3a09bc88040a58cf200b4548863b010a15242a08a651c3a1c6a051cf8504d1022601e8035152a00b42ca8635106202241df8206811300d454a802d007a165431a8831040e00d454a802d0b2a18d41a0822d07ce048c2a2831c80f7082c031403d8112010c5148035152a020401e8a9b028a01ec541802d152242643fb8a3f07460fe44ab8a971b7a2a4c4028def0e4a05bc7e381a10ca21e443ab8c71036d02860d082bf0ca1022601a8a95007a2a6c3fb8dd1147d01ee01a8a95007a01ea043c431085a211c05240818bfe00d454a802d010200f471140818bfe00d454a87d3010220c468340818bfe01ee54d8e25074600d454a800f005a014c03d84ad0956015a03dc7d30cf216dc0788345045a1b440518765034e0e0c02ec70b2081015e6b6830b07020dfc0af829313a5014e3e98679077e01bc5f282ba806b010c514802d1522255c02b83a3010229d401a83bf07c601bc54d8527068208fc12080530c123c7c0e58d170135014e1df83a30ad607b201ac087005a2a440408a7500ae0e8c35480431452255c01a87c10f861f446e8838106fe2a6c54b81470ea2322c03d88131ffe0f6c6b68da90d5a1abc58c8079067e284447181f314ca014c29385530f3a0ce2029c02d1522255c0b4805d046a10e4549815900a501ee54d8751005a2a444ab86090c0e1abc1208169046a026a029c6f100c900d60408a75005a2a440448a97010e015c1d18367008628a41fc8957006a2a6c3a8807b03da1abc78f82cb1b7a2a4c8a48e79023e23341cc83db16320c7c119805280f72a6c54b807b013736f4549407b8bfe1d4453a802d1522255c03d8ba914ca120c2d685b70b9203c44fc832902361914323876f0f2102266e88056810f015c6e8802d152e015c043905b048a2a6a043c08114ea2a0c0168a9109a2015c1d18367008628a41fc89570202026c0438a9b10622cfc54986af046a0b2c0b44087950600b454883f90202015c1b3809b0ffe13444ab8d5501121aba040c05712062a5c82d8a9b0ea200b44ab86af0d5a120c0408a831c46124c2bc80890b350206354801500ae416c54d8903008601542dd803f03da0efc11587c3061616b459a81af201900fe2ff880f007d01ee22e855b165a1a1c105820d0afe130c0be81d51f7901a677c8068806b20c43e884b711ce00d202bc4531c5101263a9821c8087012401580490cf22dcc54d80a100ae1f4c02187c680af00b45488a8308923552024cb731536243454b8a950ea2128c5b98a9b00922a4c6b18e2480930d245b98a9b1c4a153c4434043861e389201ec83103f900b62b08a53010228a40068a3f007a00b404387d103b100fe7228342807b2a6c2b08a53009200fc0408a29005a16543c38641200a0f346ce8bcb068608b40218a11007a2a5403d84cb03da17040cc8a650262084a01ec56114a600fc0408a29001a28fc01680870c82255c56187d314ca015c549803d095602ba02bc45d181a160c2bf80c90302086a021c087005a003c2b08a53010228a454d83cd00920d0c0788abd152a142433c87d3200a08b4129800d147e16543c3852d008632843a780571eba1c14057c30b05a502062b080af1422020406a8a9501da122c54d40ed81020ea479440d5805a031e3e980fc815f035454980af010328fc3fb8080815f02bc54a8253063615845298049007e15ec18783a90a9e317419a80c1069e3be44fc80ed018e2c8c1df808d081a1a2417280ad041e05a2063c1b901ee046a057c02d010e2b0c53280c7152630ac41780af0bf200fa063c2230db226a2016c02d1452043c54980c70a0e355c6de410f818e00fc02487271871031e08a8725007e2a0c2b08a530092043c54980c7206e04e43448c2d02a104560168a2910d602ba087c02d145203561f68737015f2ed4714402d8ac2294c01f80c700922a0c81b800d147e19041a18c1515fa00b428390391c2202bc437889f100220bc54d8d3d02aa0bb464240af8ac2) (ReplayFast.packedGroup 6 0x21600482e880ff002406e40078012001a033c0090d250186004885080af00242f2405380122a32028c0090bcd013e0048a00807f0024381403d80121c1201ac12f1229004e85a82d12045002600480130fae1fdc0078003800600d2016cfb9001900a6086800c801300340048bdb00fd009e10f840b1a3a0e54164401f80262922007c0291571003601a801f1452009c529800f005a003451f803f15261cdc01e9040809307ec005403d804e294c00f8a29001a28fc01f8a930e6e19cc02483891c220c7c223803d03f626a400590971bda3802024c09b007f00b40138a53001e007c5148035001a28fc231802714a6007c5148fd1001a28fc398803f0a0e384a01fc787007e00b4548802714a6007c51480351536010c4ab822500c2328c47a88fd1422013c4fc84cd0091013e0e282150bfa037a024c02d1522009c529801f145200d454d804312ae02cc3c38a650092013c040852302a9013e01a8a9b005a2a44303881315761d6c0bb8a82809300d454d802714a600b40a284cb02ee388a021c3970f560c844078c46807f00d400f8a29004e294c007802d1522003451f8957007229d429688510e6200fc22687e2807f009c01a802d001e255c5488a53003e28a454d803914ea003451f852d10a21e1c3458687041a010c14b855519c224ac32584bb13f22a0c24185bf007d010e112872b0f56070c48583d1079e39c404140399e3e38b442a845d165a2bec1538c0d0416075411288670ab6456201ac02714a6007c514800d147e00d46ff8a96806b00d45498809003e28a40138a53005a2a440068957110a246401c8a9500860aac1cb87ab03860c8463a840b017205ec3c786ad03ba193a021c039152a255c0168a91004e294c00f8a29006a2a4c404800d110a24648a484dd00ce05a40de80431e0e1934059817b072e0c82021c19903360d0a01cc957005a2a440138a53003e28a401a8a9310120034442804f142221ec475891922921f3c01c804309da03840248725087a1a1a027c20b1946337418f81790555010e3e78809004e294c0168a91003e28a40068919110a00d4549914912ae00e40218a65009217fc63383bf0f5602cc155829708b6145a024c64b0ac60a5c05940438cf21ddc3e7801f1452009c529800d147e1b940428fdb0d8e0fac54184831f6e319a01cc01f1452009c529802d1522255c2a9855b0ab2299405980850f5606341e48168806b20240138a53003e28a40068a3f1bfe1cdc4428919152e00e401a8a9480731cdc339802d152200e450880490086156c53282a90de20bec53a40498e6e007c514802714a600b4548800d147e255c40283891c220c7c190850703f605ec4d480b30de20a9c1798c5714c9010e0168a91004e294c021864b0ca60bb40de816902e21e92021c02d15221e6c02487988073007c514802714a600b4548800d147e255c68d82f5100a0e24708840b0a0e070c059401f804e294c00f8043007228440278a9705ea01441878c5d03f6097411c8a950d7a00e4508802714a6013c54b82f5003e014462e81fb04ba08e454a80431526169c34486790eee2ec2028c04300722844043802714a6013c54b82f5001e007c51f8dbd1a7630f41e08053132208b4078840913f22a540da87cf0cf21ddc18e8dd90d92014409f404f9f56010a01cc043005a2a4401c8a750636009c529895700ae013c2bf85830bea17dc76180930712028c202840318c2071454b80d305e60b82049c057009e201439287370299015e021831b004e294c1df83c107920f2c1678a3f061e0ea451f8809012e0a4c48c89d30a4e05a2027c03914ea009c529802d1522010c00f8957068603c402783891aae03ac20284030a0e06d40e281c3185627e4416834f1af604f454b8a6500820bcc10f845d0ab613040828af4809f00e453a802714a600b4548834301e2010c00f8957009e28fc6de8c2b152620b4716845d152e299404987c3081e015c1a7804b1af605040da85c9080a347454182ad1a8a04ac0b44093807229d4021804f147e36f4549845d14ca30ac4168a97004e294c0168a9106860d0400f8957067609d484081fb13f2112468981c501e63f6c2028a95071e08fc14f404f807229d40138a53005a2a4400f831b12ae0d9c1878c5d2102088c4fc8a93038a38b42028409054240841044043801e00b40138042803f003c0168027003e010e7148c2b196e214200fc0c1005a2a4401c8a75004e294c02185f50bee160c22680931526117404a872501461a240fd80a5061e013c19a8253069e27e40e28121183e007a052c0950e4a009c0608043005a2a4401c8a7514a6160c22680931526028c34485f712ae28fc69d8c3d078237bc6b78c2d01c60a7c07989f881471cf46ab4095807229d4060802d1522009c5298583089a024c549845d14ca2ed44028a3f07120cc419683331a760f04027822d080a100c0e282e715d227e2049c737176a2014199800a81131a2460f829e809f009c529802d15220304508804f010e200419a8def105a07ec0718a9713f2365480981c51b2d021e0138a5307120ea451f899f185620b454b404f801e009c198836501c637ba021c0390b0229d201cc00f005a2a440138a5300862a0c7e589f9038a00e42c8858d010e11342dd8a9301123d5c0278bb5100a38a41c4868709b23eac070840b152e)))) (q (q (ReplayFast.packedGroup 6 0x9e46688ae5012b074c06b4075812a032406a8e1100ea04fc07e822881b703247ad4091a1d6257404840c59f460a9c10d40918042024405dc6730e6e0544402816301923842054c0e1012f00bc08080c901fa041a048ca6d14fa2aa422e90370afe2aa45368967165a131414b8c2d0449011e0958da1006b00d43af402f81c20252010c0030042031424a4021805e036c3a080c5004211d409282dc8043031405d802f01b6024401080471496423460286eb03f626a2023c0910042025c05d80c5005e036c3a08805022204746a087fd21d2011c079809301ba1fdc17f85710ce605943dc86eb140e0f5c57c40479a820e240808095030602a449885b70b5e1f042df804707ae3d840c8411d9692032c3fb8a45147228f45648eed0eb60882088c02108d102ee06280912221025e01780db012e00bc3a085ab1c25025e369874102463c542d58671017620143d382b90306025c08e87650202412407a86ce81b7008401780611ca900be001802e811f04e43438b55042100be01780c501b62ab40488a351496297c1c583210182023c2dd858c811f024451a8a4b14be0e2c010832101823f440428787211a094c5528a8f064e0e2c4b7857b0b1a175450181c51d4e303c03382310786180404740db81b6031400f40db805e036c2dd8091018a1634060814b0fee1cc47678a1e81b7024401080c5005e15ec06591111692052c7cc87f70e6228f451b8a43100a166c0218fd1071203c4033831f064206d40e28969018207c44f840cb8fee42e2062c0210a5a0444030402f812200840178149018a28d452f8a4b155a0e2c1908fd1154a25bc51a857b01b6013c50185ff038a032c03340db9b3e063473140c58292007c0488149005e013c079814b22220bfc398815d100a0d4c3f140678c9a3c1c0bb404f80ce040404a85bf1e061862017c149009e00840488cb50e6220141c48d41005e0ef469682af057203142c885890182048402b80d5026a04dc06d868115d61e841428f6121120c9450f4149809e044639888051c22016e064800d00a705b407b82fe809f008403088010ffa2b1c017c189030616447ab800c8043000c01785d10042013c422856f0cde074c3a487fc809f013c0078021005e1744029801e809f00bc048804f146a0c8c06080e5203a37ba029c11b05fa384a027c02f00420c8c08d80e5158e0522010c02f00b60084017800f003e17440278052818b3d5c5998720804300bc2e88091004236f41c480c5051a28d2062c02f0ba20084027814a804300bc08980910c8215ec0888a3514be03141eb8a4b06860e2c604832102e621bc66b8020818b17440628def07120a32088c02f00a6052a033cf590129014e2e880c506ba14b46f78ac71c2203240b3835901b5013e2c4811108ee1a5c709402f80a6173401788450ade39f433781871ef100be048804f012205fc02985cd012216242c684671e06003408080df01da0014017817b06161ec2029d14701220604027c06702fe013c57e8052830302440bf8181031e36f20c0c09102fe06040c7c17b005d0606048817f100237bc0c0802f829600ba0c0c02d01fa3d5c7ca810082f738440bd8b131afa39a4006417f9f92038478181008123000c04840e9863228da048c0e91aae05fc7e5818107720ea461580610e7a032404a800d012206ac17f81f6830b06142c6417f80060604615806101d2355c1d483d70712032404a800d0356051c0bf828720ee063c4f587f7032340d4202418181d2355c1d480c9024206020c7ca5f1ba6280a0c0c59102ce38c2074c0031bde03a440287311856060403085cd0b1906060018dbd100a30ac39880611bde03a40c0418d9eae04820c2c0c9024106062c685910caa3d5c04a417f85fe340a0bdc1671e060034080851b1f29059e2c685910caa146c04a412982ce11dc82940219d86008204bc0750b1a06244024073994e04a2038c07300e237bc56386790746025a0bcc8051bde1cf407e802d0a82035403782d882ef17f4093c12711f505d63e286810cfe0c0a0b8c0c90e4105b607e815d1a7e00a20aec0d50cfe1c6a077c5c9009603bc0ae4097829e0324635800d012a06ac04b416b8bee17d41cc81271195059e3388cc482c743c400280ed012900463ac8010829f19e43bc814e82bf057c38d416189061eba0afc0c900e9025e0028291012d035e07e82290316035c06a800c82bb172467c415b9b7a02540648b5c82b303f4080415181be038c04a4065876e01920a7c0df0e35053677b86030ab63c4c5df8bdd1f1a166c0c882bf089e06da0a4ce13029504fe0148100826319ec255844a8253038c0024125900a0ccc2c841238cea11bc34f40cd8bee0332090c0952186003208dc5d51725045e0e181bd0591045625c82ab18ad043e34f86a50de22652057c7930a1e1e6202dc5d1015d016602d8058821b1f0c278400d8be20032080c5ed001903f60ae800c81ef058c00640f38c560032076c61b0019038e30b800c81c3185400640df8a02003206ec62700190356281800c819313f4006405980b205aa01bc0370b0102e60118174815f211426340478dd6011a012c025053d0296011824a80ef175403b40a38ce6070204dc6f122d9025e33c84a880f30a5403c401d8006007204ac5eb0019024e0d6800c810f17cc006401f8fee007a004c0090431) (q (ReplayFast.packedGroup 6 0x16dc1fe816080630044017805f0062011a035c21f20f500c600c8085004e40fc6504027803201840428c2b004e181c2a983fe804f39e45bc8ca10c1210a4011c3cd00d500460238019010a1d643ab874f005e017c33c80610022008c1e68c2b145a40146ce87ab045a02744a28a690906156c25d84c10a46116401840238032021401780610045009600c80611855008e3ac8757079a30ac01187290e4e1e2c2048bef022d008e1e687590eae1d3c354868f015a023c4058ef10a260d043448687068608b46168025013a045c07d8027144500460238019010a1d643ab802f00be01840088a87079a426477b9037185626746ce8a2c80232de400c80850eb21d5c01780230e521c9c3c485230022024608b81d50ca5008e00c8085005e1a3c3ac8757079a02b44058ef10d121a1c1a18c2d004a008c07d815480bf011c017801900c202140108a7900be01e64a783cd19422eb43048c2b144a39e4035c7ab004e087c035405f804229e4023802100320214017805f0eb21d5c3a7894f0d520f3403c8a61085e148c0aa81150f1602b404740798fa619e400c80850042129c04e87f7180608b451d80c700f1023e3ac87570ab60bac2918083116e090c802405f8cf2017c5394073822e194202fc74f0c061fdc51d85510eb21d5c4a783cd21320374008815502de03cc155805f011d011e017802114fa2aa400c8085008e1fdc5238c49018e28c43e9896712ba136c40980f1007217fc75d8a6c808f011c0108019005e29f43e9874f1552259c33c86a9010a2574039822d059a1b4404e848314da3454891847f0aaa00d46b986091de20892039c95d0681011e354801906022a2c2cc8533008d00be00c8f990109008e77880b30bea3c6a00cd1470032008c017807314be022436b86f11b71022652580a31352398451a4073818a00be05d8019805e297c00c87f7015228da017c0730122292c01180190b8230f469d80f1045a00bc0448ab30d5a120c07085ae8113142404e877b03ad00be0118019004201cc0488a4b1a7608b461e83d7155a2a044b78097096a19043a78da1013a2acc11f875301c204040a3902d05361a1c344802f049a03ac07d838f011100be0b4802f11563a044f1409d894e252204bcab701230314039c0a9003100a62048ec108090066039802900422ab455b8a8f1502190400c81390cb61ca43938a4b14be25bc1eb9037189603fc05f810b11422234437821b1812034c2c0401980522ab4039809100422adc5478a81004612d43208a5f12de0f5c81b812b00321c9c11d409180422adc5478a8115760242017c15500ea017c017409194be25bc1eb903702563684046807480e700840148ab7155a0d9c0398a8112de4524068808b8a262214059407380e628d2014c029018901d60b48155017e0aac61c406d879e0bb463a84b9015e0822014c3670c8200840148947149e296c52b80731442452403180d10a26081410d808a805301d4048809700e602744af8a87145a24e40148aa701a215e411d806d020a0e54153831e813b01cc04b809100ea190404e8953144e2f2c0148a890d5a029c2988ca0814f029c1e88eb71025029e053875d09ba183c47f82aa814f084c650409d9272144c014802117ba008c25a8641013a28bc2bc80190a9640da04ecbcb0032182c6504097812200844a78a73005229ec2bc87ff0441024603a80230ea201cc048809700522a9a04bc7570ea212d4320880b101a00a454489631d9240dc8a485990a260274085845707b90246010802914f501e650690a5202501d60108a7d00e628c455489670c82029a039c3a9061e2ed46f7873f01fa01d43d88072805f23bc06b40298cf2044404880ed01c6154406e8005075a03f414987b10e46035418540238052008c6de80bb0ce61cdc010802f01c201e4080909703062582014c029151e008455b8a710046025c55986730e6e03dc84b8f6f0e3503de0148ab70046025c339873714be002c34f81fb007e088c51a8c050176292a04bc0970042297c05d8f710db228746298e5280f3036c0174023805219040108aad15022adc0118a70805300a4526807914ae19040108a4f0046296a04bc0bb07ad00a61e6802881231dec3bc809101ed02560aa821f05561e4a048c0ed000900a6014807981760312014c09500f21fdc4098a430bfe04440148cc680f3024404a809702421fdc40981190bfe00a601781010192035403c80fd005238441858ac708ca0172090c6410a26008c4a58a631a7a24e481b80198476087c39480190f31008e289845d15f621545968fa30bf61ca40118126812f048401090e3102617fc04b4121804229845398ac921c6204c53d85ff022319e407b855100e903de3bd8779000a03dc04380c90e12384a04ac0950152031206bc2ab0aba087c3cd40958042024404a80d6818b1fdc08c40958042190404a8107018a43ba083c11d212503160088107205502563a8874f018a2a9c54386790aa203741d68c07012a27ea062c111018a047453140c58c8211745ee857f0a262cb40628854823b183440f41118eb21d5c320801102aa041c4a590370a2603ca083c8f708ba2bec2898fa30bf503ce155828b017d0376563815e81af035c871875114f619e43a7855101c201d206bc75114f61d3c53990e30cf2154403a80ed01c6301c00289f50526) (ReplayFast.packedGroup 6 0x4c0008dbd00e22d72005c01300160064207800107663ff400e843f1fcd002e00b800b006d008e0328dbc803b19cc39b8001055204a400a400b8026008c00e800b03f626fc009400b802600ac3398737002e002c4d486f100a2425c19c871b0a92151c01685ae80570004013cf4f0029008e36c89a903f626fc00ec7f70052287a00dcb5d1bdd004e01490eb002600a487740138052006c00083b3002600ec1a5802300020d2c1d98fc501ce02d40ba8015003a103c6f285a7007a327439f8721021a2c22011c7f7147628e4596859f1d41006e00b802916a200041fc801b1ec2010a00dc0170052004c0898b511f32009c00083f906aa1fdc50f8a3b0072018c2898f1f14720814106804b006605ac6a787f90d0e1c94402801b076e109437280ef0046041c0a280a0802700a4875802b002e00a402380350fee281c0098abd20c1004e33c87d30f8e103c08680d5095600f409884d70025011e00083f91ec2290c4a18043943e25a4031402b805243ac00b8029008e009c021802b221e181c30490e30fee2d4c52189f1148a1d4477c86af00b2033403a4047805243ac0148017004e443c02180010766438c18d82530fee011c52189f1134a00ac830875119161abc02c8805014a06fa011c00107f2290c5238a1f148a1d4401140438052009c00b8bef00020fe488787f71486287c51d89f121da018c5fb82a502d500ae0158000803700046a7801b100900de014803581960c5a016c099010d003600080bd016e0404006818b01261c44384841d205d00a600083a3100a37bc01680d501be1c44185806f0821009e0a5802580020e8c0bc81591bdd00862c4818d0b190076000802b0029006600083b30fbd005e2b0800180060002008cda1054500060088001002e007401089b30022000400b801d003200847b086eb0fee0222010c01907ae00443c380211496250c51b8a3b1482287c6ce8bcb200a0d0c01a822d147a00945228af9099608fc50380270dd6204c7b8875b096a011c0e580810a4500963b28042803b19cc3988c2b0146036c6f6401780221cc402d8c5b00210006008878700320084000896f14be2a045528aad002e2acc00e83d7149602341868991047e00a4012838b0a2600dc3fc82250d0d009671680248053070c1c78404804b02941128688803b25bc1b38cb7146a3c7c68b808a802f004400c801d00be0184846400180221e1c00c8021004a01ac00083d721c603a45f78f990fee290c50f8a45006a0d041a18af9011a38b478f84cb047e009c112803310261a1c0a1857d0eb603ec0e34001804200640128bef00221e1c1b38001149e295452b8a211a2e018c2898f1f040a0894019868702d61fe2000c3cd00322b84008873100a601ac0128787002e0004008873100a61e1c01a8af90686132c01388130e9e057402e830b027e016c7088b910701009e3038609025a020c44a88c7005207143228f170b0100065f78aa7145e38b401a834106863c7c6ce80bf044a2244459890f1946009c0338813028a01f4000824280cf17fc080401780322b84008873100a601ac010802517de1e1c53c8a7b144a0d0c57c808d09961eac00b806704b6204c0de81c50b321d3c3ad819d02ba017405540178bfe181c3018609002e04b4283829704c622547088103010e08a406a80aa80d7008400c80250022018487183d717de1e1c7cc87f71486287c01a8039147a054c51c406180221cc43b286790e3603240ae805304f201741858e1107022e1c09f4025802232dc4f58011196e0f5c01080190f0e017c871831b1f321fdc5218943148a2be41a082410a26023400b88131de21d6c08b8024802f181c304801680bf004439887650cf2036c80440478bea161201ac603023a204c2cc8abb1b42096c01a40018002040a021c7d3027500c604981090b6d009e0678ea104290096104811f1f35005e0418117118e00a2008c01900c23954008801900c202140108017128e293c52a8a5b14ae3a3c52c8c2b14422e9c8a480230fee204c03182cb1e3e08d410588c105ee1e641ed81a0804745245d386070c121fdc0318f1f040a01d401982c5186d005e008801900c20214010802516a63e6402380310086008c5538a2d1e3e005c40983ff0eba0f44013855302d2068410f80b91a31005e78f86070c12203c6ce801705da40cc0578104802f05a400b81d50129009e2fa85591fc5005e4ce821f220a0e5400b4023804200640428011004a3e6403080470062010c5a98e79004e16540478e7916a6181c30480230c12181c73c87f716a628bc3578ba900b201b403a8169025e0244472855b033e3e8a021c07914f100c67cc8b5314fa2aa45578a310062165465086ad0c0e144c01c80431a2e02fc11288df033e1a1a018ca7d06022a2c3ae85790061011e00c80850022018402387510fee14b452240478032021403087f70a5a291a018c30115162fec7788e2d1a2e020403940118032018472a8010805f1cdc38e871b132a425c00540118022006403080850fee14b451b4011808e00bc00c80850042017c00887f7006201fc52180c712be0f34650806b0bea02567aa857e80ff00c4008802f00be011c00c8061010a0084615807e811f204c1ff8ef107a20f3c2a9809480ff2fbc6508e79101e01ae30486070bfe01fc78f806a80ff1f4c1a180f100fe))) (q (q (ReplayFast.packedGroup 4 0x4e4b7800107f229c400a855b00e22d744028def0e4a05bc0e880e50316004c801845b127604f2006c00b155a28d400b8a03001a28748468bc7004a2a02006c0170016280c55b8aad146a25bc0068a81000e033c0be876e801b002c51a8ab7155a005c50180291496303c1298aa512de00041fc8e43001a006454785ef01f20f541e983450042008c559800704ae0aaa011c0010d5201c41308b5d188635ba010c0c31f160da4058401980023e1c1588006801b00a40008015004219e4038805716ba013c3e988051bde024c2d087c7124200343bd83908027156c60c879b1b421b0c119400b8002006401490eb002600a4016800b002e008c7b0905f221e287c01780319b7a00041c48b5d063e11cc024402f805219cc089800107f200bc51c8f71029a00fc51e877b0d761ae40188156804719cc00083550066026c3788022806700a439b87fd0ce63dc4815910f004f156c01980271b7900ce020827703d6130a016c0130057000400e8dbd16ba11dc06480d8804f00045ae83b5084605c406480f51a1209ea005c001001600661d98dbd0025002e0058019002e3d840098dbd00520e248764019802608dc009801700021cdc3398019004e005423a810f0e3a37d40ad40278026000402680170dae015c0128185026500660098001004e) (ReplayFast.packedGroup 3 0x743398aa5156e29c40138f70801b00140058a3514063d2c0158a80800b002c5568a35002e25bc00083f9000a28747b0807a800b005c0058aad001a004c5408113156e28d4552896f00020fe41aa802914963a0401c8a7100960054547825900d238b455986e503ce006400887250e520aac0a782bf159600146a280c1039a05546bd80f11f1d004609c80110f25006612982e71b1e126c14c8232802b292c7408ab7155a2a944b785c9013e2acc0038d171df21c9c56580c100960d5408983f9028201140788931068604041ea85ff0141004e0058ab7146a005c552800100aa0094846825306aa004c03b811b0035)) (q (ReplayFast.packedGroup 1 0x1c0028acf0001001e0058001000a0ecc00b88050e4a001a002c00b002e0014014908c800b0034002800b146a00041aa80310e6e1ff401480170016) (ReplayFast.packedGroup 0 0x2240c0018009001e00a400f40038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2156231 : (runProg 6 (evenMask 217) (s2156231,get4 s2156231 0) p2156231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h44 h45 h52 h58 h59 h61 h64 h91 h105 h110 h117 h122 h125 h126 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2156231 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z850,Z4029,Z850,Z850⟩,Z1601,Z2387⟩,⟨⟨(R u7 Z297 7),Z3385,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,Z4122,Z1001,Z1001⟩,Z1745,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u27 Z493 27),Z3752,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1196,(R u117 Z1892 117),Z2697⟩,⟨⟨(R u70 Z664 70),Z3948,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1477 u125 125),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3258 u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z4050,Z884,Z884⟩,Z1627,Z2415⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3470,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z4143,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1775,(R Z2589 u122 122)⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3870,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,(R (R (R (R Z1292 u25 25) u28 28) u58 58) u154 154),(R u70 Z1947 70),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3967,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1510,Z2201,Z2890⟩⟩,⟨⟨⟨Z141,(R u126 Z3302 126),Z141,Z141⟩,⟨(R u27 Z916 27),Z4082,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1670 65),Z2435⟩,⟨⟨Z421,Z3546,Z421,Z421⟩,Z1110,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2629⟩,⟨⟨Z577,Z3908,Z577,Z577⟩,(R (R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59) u155 155),(R u71 Z1999 71),(R u126 Z2790 126)⟩,⟨⟨Z752,Z3989,Z752,Z752⟩,(R u27 Z1535 27),Z2254,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3327,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z4102,(R (R (R Z976 u28 28) u52 52) u148 148),(R (R (R Z976 u28 28) u52 52) u148 148)⟩,Z1715,Z2480⟩,⟨⟨Z457,Z3645,Z457,Z457⟩,(R u71 Z1155 71),Z1846,Z2681⟩,⟨⟨Z619,Z3926,Z619,Z619⟩,(R Z1424 u91 91),Z2035,(R Z2830 u53 53)⟩,⟨⟨(R u1 Z795 1),Z4007,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1563,Z2270,Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z4035,Z858,Z858⟩,(R (R (R Z1612 u28 28) u64 64) u160 160),Z2392⟩,⟨⟨(R u71 Z303 71),Z3412,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4126,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1751,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z507,Z3810,Z507,Z507⟩,Z1210,(R u6 Z1912 6),(R u117 Z2729 117)⟩,⟨⟨(R u70 Z676 70),Z3954,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2862⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3263 u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,(R Z4054 u45 45),Z894,Z894⟩,Z1632,Z2420⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3488,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z4149,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1784,Z2594⟩,⟨⟨Z559,Z3896,Z559,Z559⟩,Z1298,(R u7 Z1965 7),Z2766⟩,⟨⟨(R u71 Z726 71),Z3973,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u126 Z1514 126),Z2214,Z2897⟩⟩,⟨⟨⟨Z164,(R u126 Z3306 126),Z164,Z164⟩,⟨Z931,Z4087,Z931,Z931⟩,(R u65 Z1682 65),Z2450⟩,⟨⟨Z431,Z3551,Z431,Z431⟩,(R u7 Z1120 7),Z1829,Z2642⟩,⟨⟨Z583,Z3914,Z583,Z583⟩,Z1412,(R u71 Z2004 71),(R u126 Z2794 126)⟩,⟨⟨Z761,Z3993,Z761,Z761⟩,(R u27 Z1539 27),Z2258,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3353,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z4106,Z981,Z981⟩,Z1722,(R Z2484 u110 110)⟩,⟨⟨Z466,Z3665,Z466,Z466⟩,Z1168,Z1850,Z2685⟩,⟨⟨(R Z628 u69 69),Z3932,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1431,Z2048,(R u117 Z2835 117)⟩,⟨⟨(R u65 Z824 65),Z4013,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,Z2317,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3231,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,(R Z4039 u45 45),Z868,Z868⟩,Z1616,(R Z2406 u45 45)⟩,⟨⟨(R u71 Z311 71),Z3424,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1043 117),(R Z4132 u45 45),(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1758,Z2568⟩,⟨⟨(R Z526 u91 91),Z3823,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u121 Z1251 121),(R u6 Z1923 6),(R u117 Z2736 117)⟩,⟨⟨(R u7 Z691 7),Z3958,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1486,(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u126 Z3294 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z900 27),Z4059,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1636,Z2425⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3498,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u70 Z1093 70),Z4155,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1795,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z566,Z3900,Z566,Z566⟩,Z1307,(R u7 Z1976 7),(R u126 (R u117 Z2781 117) 126)⟩,⟨⟨(R u71 Z732 71),Z3979,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1519,(R Z2219 u105 105),Z2902⟩⟩,⟨⟨⟨Z190,Z3315,Z190,Z190⟩,⟨(R Z950 u91 91),Z4092,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1696,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z440,Z3613,Z440,Z440⟩,(R u71 Z1139 71),Z1834,Z2646⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3918,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,Z1416,Z2017,Z2811⟩,⟨⟨Z777,(R Z3997 u45 45),Z777,Z777⟩,Z1544,Z2262,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3372,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z989,Z4112,Z989,Z989⟩,Z1730,(R u121 Z2516 121)⟩,⟨⟨Z474,Z3690,Z474,Z474⟩,Z1176,(R (R (R Z1876 u5 5) u45 45) u53 53),Z2689⟩,⟨⟨(R u6 Z641 6),Z3938,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1449 u25 25) u157 157),Z2059,Z2839⟩,⟨⟨(R u65 Z832 65),Z4018,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1583 u91 91),(R (R (R Z2327 u105 105) u110 110) u125 125),(R Z3101 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3244,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z4044,Z876,Z876⟩,Z1621,Z2411⟩,⟨⟨Z315,Z3443,Z315,Z315⟩,⟨Z1057,(R Z4137 u45 45),Z1057,Z1057⟩,Z1769,Z2580⟩,⟨⟨Z538,Z3865,Z538,Z538⟩,(R Z1263 u91 91),(R u70 Z1935 70),(R u117 Z2745 117)⟩,⟨⟨(R u7 Z704 7),Z3963,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1505 u62 62),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3298,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z907 27),Z4078,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1640,Z2431⟩,⟨⟨(R u65 Z405 65),Z3517,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4166,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1812,Z2625⟩,⟨⟨Z570,Z3904,Z570,Z570⟩,(R Z1319 u122 122),(R u71 Z1991 71),(R u117 Z2785 117)⟩,⟨⟨Z745,Z3983,Z745,Z745⟩,(R u126 Z1525 126),Z2250,Z2908⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3320,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z957,Z4096,Z957,Z957⟩,Z1704,Z2469⟩,⟨⟨Z450,Z3639,Z450,Z450⟩,(R u71 Z1148 71),Z1840,Z2677⟩,⟨⟨Z612,(R Z3922 u45 45),Z612,Z612⟩,Z1420,Z2025,Z2815⟩,⟨⟨Z786,Z4001,Z786,Z786⟩,(R u27 Z1552 27),Z2266,Z3083⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3378,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z4116,Z995,Z995⟩,Z1741,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u27 Z484 27),Z3745,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1186,Z1883,Z2693⟩,⟨⟨(R u6 Z650 6),Z3944,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1460,Z2063,(R u117 Z2844 117)⟩,⟨⟨Z840,(R Z4023 u45 45),Z840,Z840⟩,Z1587,(R (R Z2352 u45 45) u62 62),(R (R u61 (R (R Z3129 u45 45) u53 53) 61) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u126 (R (R Z3208 u110 110) u125 125) 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z852,Z4031,Z852,Z852⟩,(R (R (R Z1609 u28 28) u64 64) u160 160),Z2388⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3386,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,(R Z4123 u45 45),Z1002,Z1002⟩,Z1746,Z2541⟩,⟨⟨Z496,Z3754,Z496,Z496⟩,Z1200,(R u117 Z1895 117),Z2698⟩,⟨⟨(R u70 Z667 70),Z3951,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3259 u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z4051,Z886,Z886⟩,Z1628,Z2416⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3471,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z4144,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1777,(R Z2591 u122 122)⟩,⟨⟨Z554,Z3871,Z554,Z554⟩,(R (R (R (R Z1293 u25 25) u28 28) u58 58) u154 154),(R u70 Z1950 70),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u71 Z720 71),Z3968,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u126 Z1511 126),Z2202,Z2891⟩⟩,⟨⟨⟨Z161,(R u126 Z3303 126),Z161,Z161⟩,⟨Z921,Z4083,Z921,Z921⟩,(R u65 Z1673 65),Z2437⟩,⟨⟨Z424,Z3547,Z424,Z424⟩,(R u7 Z1113 7),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2630⟩,⟨⟨Z578,Z3911,Z578,Z578⟩,(R (R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59) u155 155),(R u71 Z2000 71),Z2791⟩,⟨⟨Z755,Z3990,Z755,Z755⟩,Z1536,Z2255,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3328,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z4103,(R (R (R Z977 u28 28) u52 52) u148 148),(R (R (R Z977 u28 28) u52 52) u148 148)⟩,Z1716,Z2481⟩,⟨⟨Z459,Z3647,Z459,Z459⟩,(R u71 Z1156 71),Z1847,Z2682⟩,⟨⟨Z622,Z3927,Z622,Z622⟩,(R Z1425 u91 91),Z2038,(R Z2832 u53 53)⟩,⟨⟨(R u1 Z798 1),Z4008,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1564,Z2272,Z3088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u61 Z3225 61),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z4036,Z860,Z860⟩,(R (R (R Z1613 u28 28) u64 64) u160 160),Z2399⟩,⟨⟨(R u71 Z308 71),Z3413,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u117 Z1034 117),Z4128,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1752,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z513,Z3816,Z513,Z513⟩,Z1212,(R u6 Z1918 6),(R u117 Z2730 117)⟩,⟨⟨(R Z682 u110 110),Z3955,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1482,(R (R Z2165 u105 105) u110 110),Z2863⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u126 Z3291 126),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z4055,Z896,Z896⟩,Z1633,Z2421⟩,⟨⟨Z368,Z3489,Z368,Z368⟩,⟨(R u70 Z1086 70),Z4150,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1786,Z2613⟩,⟨⟨Z560,Z3897,Z560,Z560⟩,Z1300,(R u7 Z1967 7),(R (R Z2777 u53 53) u62 62)⟩,⟨⟨(R u71 Z727 71),Z3974,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u126 Z1516 126),Z2216,Z2898⟩⟩,⟨⟨⟨Z187,Z3307,Z187,Z187⟩,⟨Z937,Z4089,Z937,Z937⟩,(R Z1687 u105 105),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z433,Z3602,Z433,Z433⟩,(R u7 Z1127 7),Z1830,Z2643⟩,⟨⟨Z586,Z3915,Z586,Z586⟩,Z1413,Z2005,(R u126 Z2796 126)⟩,⟨⟨Z768,Z3994,Z768,Z768⟩,(R u27 Z1540 27),Z2259,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3355,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z984,Z4107,Z984,Z984⟩,Z1724,(R Z2485 u110 110)⟩,⟨⟨Z468,Z3668,Z468,Z468⟩,Z1170,Z1851,Z2686⟩,⟨⟨(R Z631 u69 69),Z3933,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u61 Z1432 61),Z2049,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z826 65),Z4014,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1576,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z4040,Z872,Z872⟩,Z1617,(R Z2408 u45 45)⟩,⟨⟨(R u71 Z312 71),Z3425,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u117 Z1045 117),(R Z4133 u45 45),(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1760,Z2570⟩,⟨⟨Z527,Z3824,Z527,Z527⟩,(R u121 Z1252 121),(R u6 Z1924 6),(R u117 Z2738 117)⟩,⟨⟨(R u7 Z694 7),Z3959,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1487,(R (R Z2169 u110 110) u122 122),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3295,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z4060,Z902,Z902⟩,Z1637,Z2427⟩,⟨⟨(R u65 Z396 65),Z3500,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z4157,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1798,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z567,Z3901,Z567,Z567⟩,Z1312,(R u7 Z1977 7),(R u117 Z2782 117)⟩,⟨⟨Z735,Z3980,Z735,Z735⟩,(R u126 Z1520 126),(R Z2220 u105 105),Z2903⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3317,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,(R Z4093 u45 45),Z951,Z951⟩,Z1698,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z442,Z3632,Z442,Z442⟩,(R u71 Z1142 71),Z1835,Z2674⟩,⟨⟨Z607,Z3919,Z607,Z607⟩,Z1417,Z2019,Z2812⟩,⟨⟨Z778,(R Z3998 u45 45),Z778,Z778⟩,(R u27 Z1545 27),Z2263,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3373,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z4113,Z990,Z990⟩,Z1731,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u27 Z477 27),Z3692,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1178,(R (R (R Z1878 u5 5) u45 45) u53 53),Z2690⟩,⟨⟨(R u6 Z644 6),Z3940,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1455,Z2060,Z2840⟩,⟨⟨(R u65 Z834 65),Z4019,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1584,(R (R Z2328 u105 105) u125 125),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3245,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z4045,Z878,Z878⟩,Z1622,Z2412⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3445,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),(R Z4139 u45 45),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1772,Z2583⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3866,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,Z1269,(R u70 Z1938 70),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u7 Z706 7),Z3964,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1506 u62 62),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3299,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z909 27),Z4079,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u1 Z1644 1),Z2432⟩,⟨⟨(R u65 Z408 65),Z3521,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1102 70),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2626⟩,⟨⟨Z573,Z3905,Z573,Z573⟩,(R Z1320 u122 122),(R u71 Z1993 71),(R u117 Z2786 117)⟩,⟨⟨Z746,Z3984,Z746,Z746⟩,(R u126 Z1526 126),Z2251,Z2909⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3321,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z963,Z4098,Z963,Z963⟩,Z1705,Z2470⟩,⟨⟨Z451,Z3641,Z451,Z451⟩,(R u71 Z1150 71),Z1841,Z2678⟩,⟨⟨Z613,Z3923,Z613,Z613⟩,Z1421,Z2028,Z2823⟩,⟨⟨Z789,Z4002,Z789,Z789⟩,(R u27 Z1553 27),Z2267,Z3084⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3380,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z4117,Z998,Z998⟩,Z1742,(R u121 Z2528 121)⟩,⟨⟨(R u27 Z486 27),Z3746,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1187,(R u117 Z1884 117),Z2694⟩,⟨⟨(R u6 Z651 6),Z3945,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,Z2117,(R u117 Z2845 117)⟩,⟨⟨Z845,Z4025,Z845,Z845⟩,Z1589,(R (R Z2353 u45 45) u62 62),(R u126 Z3199 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u126 (R (R (R Z3209 u110 110) u122 122) u125 125) 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z4032,Z854,Z854⟩,(R (R (R Z1610 u28 28) u64 64) u160 160),Z2389⟩,⟨⟨(R u71 Z301 71),Z3388,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z4124,Z1003,Z1003⟩,Z1748,Z2560⟩,⟨⟨Z501,Z3756,Z501,Z501⟩,Z1202,(R Z1900 u69 69),Z2699⟩,⟨⟨(R u70 Z670 70),Z3952,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1479 u125 125),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2857⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3260 u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z4052,Z889,Z889⟩,Z1629,Z2418⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3472,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z4146,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1778,(R Z2592 u122 122)⟩,⟨⟨Z556,Z3872,Z556,Z556⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R Z1952 u110 110),Z2753⟩,⟨⟨(R u71 Z721 71),Z3971,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1512,Z2203,Z2894⟩⟩,⟨⟨⟨Z162,(R u126 Z3304 126),Z162,Z162⟩,⟨Z925,Z4084,Z925,Z925⟩,(R u65 Z1676 65),Z2439⟩,⟨⟨Z425,Z3548,Z425,Z425⟩,(R u7 Z1116 7),Z1827,Z2636⟩,⟨⟨Z579,Z3912,Z579,Z579⟩,(R (R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59) u155 155),(R u71 Z2002 71),Z2792⟩,⟨⟨Z758,Z3991,Z758,Z758⟩,Z1537,Z2256,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3351,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,(R Z4104 u45 45),Z978,Z978⟩,Z1720,(R Z2482 u110 110)⟩,⟨⟨Z460,Z3651,Z460,Z460⟩,Z1158,Z1848,Z2683⟩,⟨⟨Z625,Z3928,Z625,Z625⟩,(R Z1426 u91 91),Z2042,(R u117 Z2833 117)⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4009,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1569,Z2274,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u61 Z3226 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z4037,Z863,Z863⟩,Z1614,Z2401⟩,⟨⟨(R u71 Z309 71),Z3415,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u117 Z1037 117),Z4129,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1754,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨(R Z521 u91 91),Z3817,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1213,(R u6 Z1920 6),(R u117 Z2732 117)⟩,⟨⟨Z686,Z3956,Z686,Z686⟩,Z1483,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2869⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u126 Z3292 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z4056,Z898,Z898⟩,Z1634,Z2422⟩,⟨⟨(R u1 Z370 1),Z3491,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),Z4152,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1789,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z561,Z3898,Z561,Z561⟩,Z1301,(R u7 Z1968 7),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨(R u71 Z729 71),Z3977,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u126 Z1517 126),(R Z2217 u105 105),Z2899⟩⟩,⟨⟨⟨Z188,Z3309,Z188,Z188⟩,⟨(R Z945 u91 91),Z4090,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1693,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z434,Z3603,Z434,Z434⟩,(R u7 Z1129 7),Z1831,Z2644⟩,⟨⟨Z592,Z3916,Z592,Z592⟩,Z1414,Z2011,(R u126 Z2797 126)⟩,⟨⟨Z771,Z3995,Z771,Z771⟩,(R u27 Z1541 27),Z2260,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3357,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z985,Z4109,Z985,Z985⟩,Z1725,Z2486⟩,⟨⟨Z469,Z3670,Z469,Z469⟩,Z1172,Z1852,Z2687⟩,⟨⟨(R Z632 u69 69),Z3934,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u61 Z1437 61),Z2051,Z2837⟩,⟨⟨(R u65 Z828 65),Z4015,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1581 u91 91),(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z3099 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3242,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z4041,Z873,Z873⟩,Z1619,Z2409⟩,⟨⟨(R u71 Z313 71),Z3427,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1048 117),(R Z4134 u45 45),(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1763,Z2573⟩,⟨⟨Z528,Z3825,Z528,Z528⟩,(R u121 Z1260 121),(R u6 Z1925 6),(R u117 Z2739 117)⟩,⟨⟨(R u7 Z695 7),Z3960,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1492,Z2170,(R (R Z2882 u52 52) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3296,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z903 27),Z4062,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1638,Z2429⟩,⟨⟨(R u65 Z399 65),Z3501,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z4162,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1799,Z2621⟩,⟨⟨Z568,Z3902,Z568,Z568⟩,(R Z1317 u122 122),(R u7 Z1978 7),(R u117 Z2783 117)⟩,⟨⟨Z739,Z3981,Z739,Z739⟩,(R u126 Z1522 126),Z2221,Z2906⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3318,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z4094,Z952,Z952⟩,Z1699,Z2467⟩,⟨⟨Z443,Z3633,Z443,Z443⟩,(R u71 Z1144 71),Z1837,Z2675⟩,⟨⟨Z609,Z3920,Z609,Z609⟩,Z1418,Z2022,Z2813⟩,⟨⟨Z781,Z3999,Z781,Z781⟩,(R u27 Z1546 27),Z2264,(R Z3050 u91 91)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3375,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,(R Z4114 u45 45),Z992,Z992⟩,Z1733,(R u121 Z2522 121)⟩,⟨⟨Z478,Z3696,Z478,Z478⟩,Z1181,Z1879,Z2691⟩,⟨⟨(R u6 Z647 6),Z3941,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1457,Z2061,Z2841⟩,⟨⟨(R u65 Z835 65),Z4021,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1585 u91 91),Z2340,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3247,Z35,Z35⟩,⟨Z880,Z4047,Z880,Z880⟩,Z1623,Z2413⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3446,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z4140,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1773,Z2586⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3867,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,Z1286,(R u70 Z1941 70),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R Z709 u143 143),Z3965,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1508,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z2886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3300,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z4080,Z911,Z911⟩,(R u1 Z1647 1),Z2433⟩,⟨⟨(R u65 Z411 65),Z3524,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1103 70),(R (R Z1821 u44 44) u164 164),Z2627⟩,⟨⟨Z574,Z3906,Z574,Z574⟩,(R Z1321 u122 122),(R u71 Z1994 71),(R u126 (R u117 Z2787 117) 126)⟩,⟨⟨Z749,Z3987,Z749,Z749⟩,Z1528,Z2252,Z2910⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3323,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z4099,(R (R (R Z973 u28 28) u52 52) u148 148),(R (R (R Z973 u28 28) u52 52) u148 148)⟩,Z1707,Z2471⟩,⟨⟨Z453,Z3642,Z453,Z453⟩,(R u71 Z1152 71),Z1842,Z2679⟩,⟨⟨Z616,Z3924,Z616,Z616⟩,(R Z1422 u91 91),Z2033,Z2824⟩,⟨⟨Z790,Z4003,Z790,Z790⟩,Z1558,Z2268,Z3085⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3382,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z4119,Z999,Z999⟩,Z1743,(R u121 Z2529 121)⟩,⟨⟨Z487,Z3749,Z487,Z487⟩,Z1190,(R u117 Z1886 117),Z2695⟩,⟨⟨(R u6 Z653 6),Z3946,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1468,Z2135,(R u117 Z2846 117)⟩,⟨⟨Z847,Z4026,Z847,Z847⟩,Z1590,(R (R Z2354 u45 45) u62 62),(R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z4034,Z856,Z856⟩,(R (R Z1611 u64 64) u160 160),Z2390⟩,⟨⟨(R u71 Z302 71),Z3390,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z4125,Z1004,Z1004⟩,Z1749,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z504,Z3757,Z504,Z504⟩,Z1207,Z1905,(R u117 Z2727 117)⟩,⟨⟨(R u70 Z673 70),Z3953,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1480 u125 125),Z2158,Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3261 u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z4053,Z892,Z892⟩,Z1631,Z2419⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3473,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z4147,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1780,(R Z2593 u122 122)⟩,⟨⟨Z557,Z3895,Z557,Z557⟩,Z1296,Z1958,Z2765⟩,⟨⟨(R u71 Z723 71),Z3972,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,Z2205,Z2896⟩⟩,⟨⟨⟨Z163,(R u126 Z3305 126),Z163,Z163⟩,⟨Z928,Z4086,Z928,Z928⟩,(R u65 Z1679 65),Z2444⟩,⟨⟨Z428,Z3550,Z428,Z428⟩,(R u7 Z1118 7),Z1828,Z2641⟩,⟨⟨Z580,Z3913,Z580,Z580⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R u71 Z2003 71),(R u126 Z2793 126)⟩,⟨⟨Z760,Z3992,Z760,Z760⟩,Z1538,Z2257,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3352,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z979,Z4105,Z979,Z979⟩,Z1721,(R Z2483 u110 110)⟩,⟨⟨Z463,Z3661,Z463,Z463⟩,Z1163,Z1849,Z2684⟩,⟨⟨(R Z627 u69 69),Z3931,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1428,Z2045,(R u117 Z2834 117)⟩,⟨⟨(R u65 Z821 65),Z4010,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1570,Z2275,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u61 Z3227 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z4038,Z866,Z866⟩,Z1615,(R Z2404 u45 45)⟩,⟨⟨(R u71 Z310 71),Z3417,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u117 Z1039 117),Z4131,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1757,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z525 u91 91),Z3820,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u121 Z1249 121),(R u6 Z1921 6),(R u117 Z2733 117)⟩,⟨⟨(R u7 Z688 7),Z3957,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1484,(R (R Z2167 u105 105) u122 122),Z2875⟩⟩,⟨⟨⟨Z88,(R u126 Z3293 126),Z88,Z88⟩,⟨Z899,Z4057,Z899,Z899⟩,Z1635,Z2424⟩,⟨⟨(R u1 Z373 1),Z3495,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z4154,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1794,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z565,Z3899,Z565,Z565⟩,Z1303,(R u7 Z1973 7),(R u117 Z2780 117)⟩,⟨⟨(R u71 Z730 71),Z3978,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1518,(R Z2218 u105 105),Z2900⟩⟩,⟨⟨⟨Z189,Z3310,Z189,Z189⟩,⟨(R Z949 u91 91),Z4091,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1695,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z437,Z3610,Z437,Z437⟩,(R u7 Z1130 7),Z1833,Z2645⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3917,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1415,Z2016,Z2806⟩,⟨⟨Z772,Z3996,Z772,Z772⟩,Z1543,Z2261,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3359,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z4110,Z986,Z986⟩,Z1727,(R Z2487 u110 110)⟩,⟨⟨Z472,Z3689,Z472,Z472⟩,Z1174,(R (R Z1874 u5 5) u45 45),Z2688⟩,⟨⟨Z633,Z3937,Z633,Z633⟩,(R u61 Z1443 61),Z2054,Z2838⟩,⟨⟨(R u65 Z830 65),Z4016,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1582 u91 91),(R (R Z2326 u110 110) u125 125),(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3243,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z4042,Z875,Z875⟩,Z1620,Z2410⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3441,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),(R Z4136 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1768,Z2579⟩,⟨⟨Z532,Z3854,Z532,Z532⟩,(R u121 Z1261 121),(R Z1926 u166 166),(R u117 Z2742 117)⟩,⟨⟨(R u7 Z703 7),(R Z3962 u45 45),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1493,Z2188,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3297,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z4077,Z905,Z905⟩,Z1639,Z2430⟩,⟨⟨(R u65 Z402 65),Z3505,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),Z4164,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1803,Z2623⟩,⟨⟨Z569,Z3903,Z569,Z569⟩,(R Z1318 u122 122),(R u71 Z1988 71),(R u126 (R u117 Z2784 117) 126)⟩,⟨⟨Z743,Z3982,Z743,Z743⟩,(R u126 Z1523 126),(R Z2222 u105 105),Z2907⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3319,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z954,Z4095,Z954,Z954⟩,Z1701,Z2468⟩,⟨⟨Z448,Z3635,Z448,Z448⟩,(R u71 Z1146 71),Z1839,Z2676⟩,⟨⟨Z610,(R Z3921 u45 45),Z610,Z610⟩,Z1419,Z2023,Z2814⟩,⟨⟨Z784,Z4000,Z784,Z784⟩,(R u27 Z1547 27),Z2265,Z3052⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3376,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z993,Z4115,Z993,Z993⟩,Z1736,(R u121 Z2523 121)⟩,⟨⟨(R u27 Z480 27),Z3743,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1184,(R u117 Z1881 117),Z2692⟩,⟨⟨(R u6 Z648 6),Z3942,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1459,Z2062,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z837 65),Z4022,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1586 u91 91),Z2342,(R u61 (R u57 Z3118 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3257,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z4049,Z882,Z882⟩,Z1626,Z2414⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3469,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z4141,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1774,(R Z2588 u122 122)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3868,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R (R (R (R Z1291 u25 25) u28 28) u58 58) u154 154),(R u70 Z1944 70),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3966,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1509,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2889⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u126 Z3301 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z913 27),(R Z4081 u45 45),(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2434⟩,⟨⟨(R Z417 u105 105),Z3545,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1105,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2628⟩,⟨⟨Z575,Z3907,Z575,Z575⟩,(R u27 Z1339 27),(R u71 Z1997 71),(R u126 (R u117 Z2788 117) 126)⟩,⟨⟨Z751,Z3988,Z751,Z751⟩,Z1534,Z2253,Z2911⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3324,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z4101,(R (R (R Z975 u28 28) u52 52) u148 148),(R (R (R Z975 u28 28) u52 52) u148 148)⟩,Z1710,Z2478⟩,⟨⟨Z454,Z3644,Z454,Z454⟩,(R u71 Z1153 71),Z1844,Z2680⟩,⟨⟨Z618,Z3925,Z618,Z618⟩,(R Z1423 u91 91),Z2034,(R Z2829 u53 53)⟩,⟨⟨Z792,Z4004,Z792,Z792⟩,Z1562,Z2269,Z3086⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3384,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z4120,Z1000,Z1000⟩,Z1744,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u27 Z490 27),Z3750,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1194,(R u117 Z1890 117),Z2696⟩,⟨⟨(R u70 Z661 70),Z3947,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1476 u125 125),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u117 Z2847 117)⟩,⟨⟨Z849,Z4028,Z849,Z849⟩,Z1595,Z2382,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2156231 ok2156231)
