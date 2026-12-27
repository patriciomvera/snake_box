import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2442830 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 14630838362) (lf 99517413499043) (lf 99517413499043)) (lf 4228341807) (lf 52232909938719)) (node (node (lf 1302673) (lf 3391789) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 119858042454056) (lf 129205167038635) (lf 129205167038635)) (lf 56629748359235) (lf 136904835916005)) (node (node (lf 47830836371475) (lf 3359063) (lf 47830836371475) (lf 47830836371475)) (node (lf 797232803100295312) (lf 139652607492186) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436448837) (lf 9298240007368015970476)) (node (node (lf 846764701413228692) (lf 3441021) (lf 846764701413228692) (lf 846764701413228692)) (lf 136901614280873) (lf 52232641372183) (lf 24831082546))) (node (node (node (lf 303109) (lf 3260687) (lf 303109) (lf 303109)) (node (lf 6912548903) (lf 10201735192) (lf 6912548903) (lf 6912548903)) (lf 4228259873) (lf 778273)) (node (node (lf 1319057) (lf 3506487) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 131953475846196) (lf 4094009381) (lf 4094009381)) (lf 127008023044291) (lf 136905372803241)) (node (node (lf 10330428900450345582600) (lf 3539297) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538661720085) (lf 136355548954736) (lf 33538661720085) (lf 33538661720085)) (lf 5302214727) (lf 132507192090799)) (node (node (lf 14966595743) (lf 10200743941) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 136903762043081) (lf 1153058409375531192))) (node (node (node (lf 40134926082057) (lf 3424537) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 15302008932) (lf 22542605918217) (lf 22542605918217)) (lf 13356277955) (lf 1603336999258325028)) (node (node (lf 1269907) (lf 3547567) (lf 1269907) (lf 1269907)) (node (lf 3288719403) (lf 117661166649416) (lf 3288719403) (lf 3288719403)) (lf 119311039013063) (lf 129758144315562)) (node (node (lf 50031738707987) (lf 3342701) (lf 50031738707987) (lf 50031738707987)) (lf 3825524759) (lf 1712209) (lf 9372026984762365821102)) (node (node (lf 88521290514576) (lf 15301640197) (lf 88521290514576) (lf 88521290514576)) (lf 68723570860077) (lf 122610245001371) (lf 1720444884026638398))) (node (node (node (lf 1417361) (lf 3162407) (lf 1417361) (lf 1417361)) (node (lf 128105521160357) (lf 109961363914776) (lf 128105521160357) (lf 128105521160357)) (lf 97926681079912863791333380) (lf 61029808136231)) (node (node (lf 117110136283283) (lf 3424585) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 138552693194836) (lf 12819226795) (lf 12819226795)) (lf 8560262138234951729288) (lf 132507057873069)) (node (node (lf 2214830107) (lf 3473779) (lf 2214830107) (lf 2214830107)) (lf 466969) (lf 1745043) (lf 132507192107217)) (node (node (lf 1351717) (lf 1187975) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 1024029) (lf 141304291852528)))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 15436144742) (lf 125905692598437) (lf 125905692598437)) (lf 8523341871) (lf 69825364418591)) (node (node (lf 1433735) (lf 3244337) (lf 1433735) (lf 1433735)) (node (lf 129205167022243) (lf 131952670539816) (lf 129205167022243) (lf 129205167022243)) (lf 47834057990211) (lf 132506789404873)) (node (node (lf 118208171548823) (lf 3490135) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 136354743648356) (lf 3959857203) (lf 3959857203)) (lf 893005) (lf 62129856897103)) (node (node (lf 4228128799) (lf 3383707) (lf 4228128799) (lf 4228128799)) (lf 136351858458792) (lf 188022327394326) (lf 25233924152))) (node (node (node (lf 1351813) (lf 3391763) (lf 1351813) (lf 1351813)) (node (lf 6912598055) (lf 12080783412) (lf 6912598055) (lf 6912598055)) (lf 11806195463340117327904) (lf 6913040483)) (node (node (lf 1543675923) (lf 3440955) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 109963645616186) (lf 11879686315) (lf 11879686315)) (lf 8486466154191170060422) (lf 9150666052579048063144)) (node (node (lf 119309428007061) (lf 3424613) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464594523139899412) (lf 139654620758136) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 100949364644900102929465414) (lf 140203907735759)) (node (node (lf 12819095703) (lf 12080021509) (lf 12819095703) (lf 12819095703)) (lf 104466222637210) (lf 119311307448473) (lf 141304224653501))) (node (node (node (lf 110512261243017) (lf 3162395) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724719606218145828) (lf 1917073) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1630403) (lf 130307766132901)) (node (node (lf 46732801122323) (lf 3490115) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 15705112648) (lf 3154468903) (lf 3154468903)) (lf 128106595147913) (lf 62129722662989)) (node (node (lf 102815008792731) (lf 3309935) (lf 102815008792731) (lf 102815008792731)) (lf 4228177943) (lf 62127843418185) (lf 62129856946257)) (node (node (lf 2617548835) (lf 1916933) (lf 2617548835) (lf 2617548835)) (lf 8389107765) (lf 745549) (lf 141304358756543))) (node (node (node (lf 1679493) (lf 3309863) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 125354526933016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377182403) (lf 1612349146650951718)) (node (node (lf 117110136348821) (lf 3162443) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 126458199326806) (lf 16040583343) (lf 16040583343)) (lf 1486230763086635074) (lf 139104127639757)) (node (node (lf 2214830101) (lf 3375481) (lf 2214830101) (lf 2214830101)) (lf 8120639513) (lf 1794243) (lf 132507057856721)) (node (node (lf 55528357404707) (lf 11275395112) (lf 55528357404707) (lf 55528357404707)) (lf 1135011022429847708) (lf 1826911) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 16107233392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105015844126878) (lf 140202699579599)) (node (node (lf 1695919) (lf 3424565) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (lf 98530627489893313900199942) (lf 128108608430249)) (node (node (lf 1253401) (lf 3342685) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 131956831289446) (lf 417827) (lf 417827)) (lf 14027432133) (lf 69826438291535)) (node (node (lf 6375596059) (lf 3506559) (lf 6375596059) (lf 6375596059)) (lf 34638710399027) (lf 14564384967) (lf 141303956185273))) (node (node (node (lf 188423) (lf 3227925) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 13422960712) (lf 127005338443943) (lf 127005338443943)) (lf 1441185969377509408) (lf 6913024035)) (node (node (lf 3422740499) (lf 3277117) (lf 3422740499) (lf 3422740499)) (node (lf 11879686309) (lf 125356808634426) (lf 11879686309) (lf 11879686309)) (lf 1477224663142154308) (lf 9150666052578913616040)) (node (node (lf 7969822190145161576596) (lf 3359079) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973625493) (lf 16040730831) (lf 131407411994799)) (node (node (lf 1318945) (lf 13422362629) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 977398781112287384) (lf 16980476092))) (node (node (node (lf 237585) (lf 3408159) (lf 237585) (lf 237585)) (node (lf 10920724719606218129416) (lf 16644186232) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55530236715075) (lf 129757943210148)) (node (node (lf 46732801187861) (lf 3293509) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 139651399532616) (lf 7449468967) (lf 7449468967)) (lf 119310502109321) (lf 68726792429645)) (node (node (lf 102815008776339) (lf 3441009) (lf 102815008776339) (lf 102815008776339)) (lf 1396149973103722518) (lf 132505178595533) (lf 1657386792662171728)) (node (node (lf 2886000675) (lf 16643981317) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 8389353557) (lf 140754602934462))) (node (node (node (lf 918828892453732484) (lf 3457321) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 136349643374616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377247941) (lf 131407143297191)) (node (node (lf 7822230220957683957892) (lf 3211601) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695688745) (lf 138552827412566) (lf 62125695688745) (lf 62125695688745)) (lf 120410282221763) (lf 132507057823917)) (node (node (lf 237589) (lf 3473785) (lf 237589) (lf 237589)) (lf 31339638497305) (lf 5704818709) (lf 141303419117745)) (node (node (lf 55528894308389) (lf 12483354682) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 6376087583) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3326221) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782947) (lf 16912539772) (lf 2751782947) (lf 2751782947)) (lf 4228358193) (lf 1144036915530088606)) (node (node (lf 270353) (lf 3359031) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 119858847760436) (lf 7315234859) (lf 7315234859)) (lf 127007083520195) (lf 136904835899593)) (node (node (lf 18143619751945) (lf 3440993) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482805) (lf 16108044400) (lf 1482805) (lf 1482805)) (lf 1695823) (lf 13503584176538181550126)) (node (node (lf 86441664369572614550798358) (lf 1106053) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834534455804051482) (lf 999917878962077846) (lf 140754200363192))) (node (node (node (lf 1237127) (lf 3227927) (lf 1237127) (lf 1237127)) (node (lf 1035923583082487942) (lf 14362484822) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 6644342851) (lf 55531981545509)) (node (node (lf 10403094675) (lf 3440961) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 136351925076026) (lf 15906218149) (lf 15906218149)) (lf 1477224663142137864) (lf 131407411765419)) (node (node (lf 1269787) (lf 3506535) (lf 1269787) (lf 1269787)) (lf 101167217803412) (lf 14966972615) (lf 140203773452463)) (node (node (lf 2214830105) (lf 14362001413) (lf 2214830105) (lf 2214830105)) (lf 8389107771) (lf 6376087579) (lf 210015244632158))) (node (node (node (lf 630813) (lf 3195173) (lf 630813) (lf 630813)) (node (lf 97318121824393) (lf 17046839422) (lf 97318121824393) (lf 97318121824393)) (lf 55530505183301) (lf 1892455)) (node (node (lf 83418980840616371656237060) (lf 3227975) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879702695) (lf 126458065109076) (lf 11879702695) (lf 11879702695)) (lf 128107668906121) (lf 13429788191944442740780)) (node (node (lf 837756402579759250) (lf 3539313) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639465) (lf 1080978823360086160) (lf 1657386792661942320)) (node (node (lf 11208532131) (lf 17046683653) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 696397) (lf 141304358969585))) (node (node (node (lf 385055) (lf 3195179) (lf 385055) (lf 385055)) (node (lf 1342104577880981547) (lf 102265856147496) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 8412670172895966150788) (lf 127558852591782)) (node (node (lf 2080579607) (lf 3424597) (lf 2080579607) (lf 2080579607)) (node (lf 7583703081) (lf 15705260122) (lf 7583703081) (lf 7583703081)) (lf 129207314768067) (lf 139104127590573)) (node (node (lf 12684861595) (lf 3219847) (lf 12684861595) (lf 12684861595)) (lf 8120639529) (lf 14295802005) (lf 9445818464107209818288)) (node (node (lf 88255274414894044026257412) (lf 14228185172) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 516127) (lf 8523604047) (lf 3416479))))) (node (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 15301640199) (lf 125905692565667) (lf 125905692565667)) (lf 8523341883) (lf 69825364451407)) (node (node (lf 1433745) (lf 3522863) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 125355600674856) (lf 102816082649251) (lf 102816082649251)) (lf 47834058006599) (lf 128108608659657)) (node (node (lf 5838659603) (lf 3408215) (lf 5838659603) (lf 5838659603)) (node (lf 1080961229026328720) (lf 126459138850916) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 663629) (lf 9298240007367613317292)) (node (node (lf 1302559) (lf 3473789) (lf 1302559) (lf 1302559)) (lf 136901614280857) (lf 188022797295686) (lf 2039929))) (node (node (node (lf 565253) (lf 3293455) (lf 565253) (lf 565253)) (node (lf 3154436131) (lf 11274616849) (lf 3154436131) (lf 3154436131)) (lf 4094107681) (lf 6376005665)) (node (node (lf 1450129) (lf 3522871) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 136351522422836) (lf 7315234853) (lf 7315234853)) (lf 127008023109831) (lf 132506789159081)) (node (node (lf 119309428007063) (lf 3309923) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464596172608782372) (lf 138554572243056) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6375989319) (lf 140203907735783)) (node (node (lf 10671579287) (lf 10201636888) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 119311441666201) (lf 2072701))) (node (node (node (lf 79790579942186610048679940) (lf 3473689) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 15435874321) (lf 26940786663433) (lf 26940786663433)) (lf 13624713411) (lf 13134568224772871192612)) (node (node (lf 1220629) (lf 3391811) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 119860189937736) (lf 3288719399) (lf 3288719399)) (lf 128107132035271) (lf 130857655943338)) (node (node (lf 10404224882845128286226) (lf 3211631) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228276263) (lf 5436465225) (lf 9372026984762097385646)) (node (node (lf 88521290481808) (lf 15301910628) (lf 88521290481808) (lf 88521290481808)) (lf 68723570860061) (lf 14698504347) (lf 1720444884026638398))) (node (node (node (lf 1679505) (lf 3211559) (lf 1679505) (lf 1679505)) (node (lf 128104447385737) (lf 116558433779736) (lf 128104447385737) (lf 128104447385737)) (lf 125907571876035) (lf 1612349146651181126)) (node (node (lf 99516339658901) (lf 3457353) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 139652204838996) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443769480) (lf 139104127639781)) (node (node (lf 1946378261) (lf 3506547) (lf 1946378261) (lf 1946378261)) (lf 991289) (lf 1794263) (lf 132507192107185)) (node (node (lf 29139809902627) (lf 10200743943) (lf 29139809902627) (lf 29139809902627)) (lf 851282596235411612) (lf 8389304397) (lf 141304157634800)))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 1916935) (lf 125906229469349) (lf 125906229469349)) (lf 8523341855) (lf 140202699612375)) (node (node (lf 1695879) (lf 3309873) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 136350717116456) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630151012419) (lf 132506789404841)) (node (node (lf 711652314142883974) (lf 3539287) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557187619) (lf 138553766936676) (lf 3557187619) (lf 3557187619)) (lf 14027432139) (lf 62129856897071)) (node (node (lf 6375612447) (lf 3408255) (lf 6375612447) (lf 6375612447)) (lf 136351858458776) (lf 1540282755446259734) (lf 25233924152))) (node (node (node (lf 1613957) (lf 3424531) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 12482723857) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1441185969646010416) (lf 6778806339)) (node (node (lf 1812111379) (lf 3473723) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 116560715481146) (lf 11611234469) (lf 11611234469)) (lf 8486466157489704943750) (lf 8855486620552901755048)) (node (node (lf 119309428072601) (lf 3457381) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363464596172608667668) (lf 139654889193596) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448523) (lf 140203907735727)) (node (node (lf 14966579351) (lf 12080685108) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 136903762026649) (lf 17181941996))) (node (node (node (lf 6198790635083801870468) (lf 3195163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920688686960707141640) (lf 16107044881) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1663171) (lf 128108474179749)) (node (node (lf 29139004497941) (lf 3178821) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 131954818023496) (lf 4228243499) (lf 4228243499)) (lf 119311039013061) (lf 62129722662957)) (node (node (lf 120407194837147) (lf 3342703) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973103820838) (lf 7583965261) (lf 62129856946225)) (node (node (lf 2885984291) (lf 1917061) (lf 2885984291) (lf 2885984291)) (lf 8389107757) (lf 1024091) (lf 140203773386943))) (node (node (node (lf 1417373) (lf 3375401) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 126454038577176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111747322053) (lf 131407277777095)) (node (node (lf 6641530511650192507012) (lf 3195211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 15705227350) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1486237360290627659) (lf 139104127639725)) (node (node (lf 4093911069) (lf 3408249) (lf 4093911069) (lf 4093911069)) (lf 3825639465) (lf 1794195) (lf 141303419347121)) (node (node (lf 55528894275619) (lf 12080021511) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022027194524) (lf 6376087639) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 16643981319) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139650796044462) (lf 140202699579551)) (node (node (lf 927837191354318982) (lf 3473717) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 109963242962996) (lf 3288703019) (lf 3288703019)) (lf 98531217785703672605851654) (lf 136905372803301)) (node (node (lf 18143619768341) (lf 3318163) (lf 18143619768341) (lf 18143619768341)) (node (lf 417811) (lf 136354877866086) (lf 417811) (lf 417811)) (lf 15906513101) (lf 69826438291503)) (node (node (lf 4228112407) (lf 3539327) (lf 4228112407) (lf 4228112407)) (lf 34638576115739) (lf 122610110881991) (lf 141303956054201))) (node (node (node (lf 319495) (lf 3277077) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 14227767313) (lf 127005338427555) (lf 127005338427555)) (lf 1441184869865881632) (lf 13060754226330580041762)) (node (node (lf 3422773267) (lf 3350935) (lf 3422773267) (lf 3422773267)) (node (lf 12685025453) (lf 126456320278586) (lf 12685025453) (lf 12685025453)) (lf 12101424440460528091144) (lf 131407546245323)) (node (node (lf 7969822186296669536392) (lf 3408231) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 13893198023) (lf 140203773485263)) (node (node (lf 2214846489) (lf 13422862408) (lf 2214846489) (lf 2214846489)) (lf 4094124085) (lf 1117012018962530456) (lf 140754468831420))) (node (node (node (lf 368657) (lf 3457315) (lf 368657) (lf 368657)) (node (lf 101716168335525) (lf 16912449553) (lf 101716168335525) (lf 101716168335525)) (lf 55530505150531) (lf 127558718357668)) (node (node (lf 83417800140907063963435012) (lf 3342661) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 117661971955796) (lf 7449600047) (lf 7449600047)) (lf 128106595131529) (lf 68726792429613)) (node (node (lf 120407194820755) (lf 3457393) (lf 120407194820755) (lf 120407194820755)) (lf 1396149972701069334) (lf 132505178579145) (lf 1657386792662171696)) (node (node (lf 3422871587) (lf 16644087928) (lf 3422871587) (lf 3422871587)) (lf 95509714816837451367415836) (lf 6107602973) (lf 140203706269886))) (node (node (node (lf 253969) (lf 3506473) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 138548666662936) (lf 1400875) (lf 1400875)) (lf 7822338331541218279556) (lf 130857454854342)) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (node (lf 7583703087) (lf 139652339056726) (lf 7583703087) (lf 7583703087)) (lf 129206375243971) (lf 139104396091597)) (node (node (lf 499741) (lf 3506553) (lf 499741) (lf 499741)) (lf 66524279119913) (lf 186922681532436) (lf 9445818464107210014928)) (node (node (lf 55528894341157) (lf 13422362631) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 6376054863) (lf 3293443)))) (node (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 17046683655) (lf 56627600613411) (lf 56627600613411)) (lf 4228358177) (lf 1144036915530023070)) (node (node (lf 401425) (lf 3408183) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 125356405981236) (lf 3288703013) (lf 3288703013)) (lf 127007486189767) (lf 136904835899561)) (node (node (lf 10330428900450345598996) (lf 3473761) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661834789) (lf 16644915320) (lf 33538661834789) (lf 33538661834789)) (lf 5436465223) (lf 132507192090855)) (node (node (lf 10805829787) (lf 1187845) (lf 10805829787) (lf 10805829787)) (lf 11584825526706189451290) (lf 119311441764553) (lf 140754200232120))) (node (node (node (lf 1368199) (lf 3277079) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 14630469649) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 5033746499) (lf 59930162274341)) (node (node (lf 1220755) (lf 3473729) (lf 1220755) (lf 1220755)) (node (lf 15906349229) (lf 138550948364346) (lf 15906349229) (lf 15906349229)) (lf 119310502125765) (lf 130857723322570)) (node (node (lf 50031738724379) (lf 3539303) (lf 50031738724379) (lf 50031738724379)) (lf 103366241058964) (lf 16040714439) (lf 9372026984762366017742)) (node (node (lf 2214830105) (lf 14362386518) (lf 2214830105) (lf 2214830105)) (lf 33539064504365) (lf 1558297154224209946) (lf 210015244632126))) (node (node (node (lf 630829) (lf 3227941) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 92369177608216) (lf 128105521160359) (lf 128105521160359)) (lf 55531042054213) (lf 61029808365639)) (node (node (lf 86321931657363) (lf 3342663) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 15705210964) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769540) (lf 132507057873125)) (node (node (lf 981871590655615122) (lf 3359091) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639449) (lf 1761493) (lf 1657386792527724592)) (node (node (lf 11476967587) (lf 17046741118) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 1024085) (lf 141304224751857))) (node (node (node (lf 647199) (lf 3244331) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 109962437656616) (lf 129204361732267) (lf 129204361732267)) (lf 8412670172896167501956) (lf 1071984270166769830)) (node (node (lf 47830836387863) (lf 3473749) (lf 47830836387863) (lf 47830836387863)) (node (lf 91882494582086001678942224) (lf 131956025983066) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 981897982156300482) (lf 9298240007368016167116)) (node (node (lf 10805813397) (lf 3375485) (lf 10805813397) (lf 10805813397)) (lf 8120639513) (lf 119311307415701) (lf 9445818464106941382832)) (node (node (lf 95119098552483) (lf 14362001415) (lf 95119098552483) (lf 95119098552483)) (lf 1040447) (lf 8523603999) (lf 3449251))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 15301927012) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705583) (lf 69825364451359)) (node (node (lf 1695889) (lf 3178801) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 126455112319016) (lf 129204361715875) (lf 129204361715875)) (lf 56630151028807) (lf 128108608659625)) (node (node (lf 5838725143) (lf 3424599) (lf 5838725143) (lf 5838725143)) (node (lf 1080961228892078224) (lf 15705342052) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 630853) (lf 1957999)) (node (node (lf 2214846491) (lf 3539325) (lf 2214846491) (lf 2214846491)) (lf 136901614182553) (lf 1540282755446259734) (lf 3080313))) (node (node (node (lf 1122437) (lf 3326223) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 11275477032) (lf 56628003266595) (lf 56628003266595)) (lf 4094042145) (lf 663585)) (node (node (lf 1712273) (lf 3359035) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 138550545711156) (lf 7315365933) (lf 7315365933)) (lf 7896134315035445444742) (lf 136904835670185)) (node (node (lf 101715094446217) (lf 3375461) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464596172608782356) (lf 139654083887216) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731143) (lf 132507192058063)) (node (node (lf 12819095707) (lf 11274616837) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 136903762043033) (lf 8389500989))) (node (node (node (lf 79791760533807327459983364) (lf 3490073) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 15436226662) (lf 26940786647049) (lf 26940786647049)) (lf 1614019) (lf 1603340847750348836)) (node (node (lf 29138736029715) (lf 3424579) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 125357748158536) (lf 4228259887) (lf 4228259887)) (lf 128107668906183) (lf 1941613)) (node (node (lf 10404368998033204142098) (lf 3244399) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228276247) (lf 7583965263) (lf 9372022478413690945710)) (node (node (lf 88521156264080) (lf 15435874309) (lf 88521156264080) (lf 88521156264080)) (lf 4094074925) (lf 122060489179290) (lf 141304358887647))) (node (node (node (lf 1286277) (lf 3227943) (lf 1286277) (lf 1286277)) (node (lf 128105521225897) (lf 117657945423896) (lf 128105521225897) (lf 128105521225897)) (lf 117111747289283) (lf 1612349146651181094)) (node (node (lf 117108525703317) (lf 3490121) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 119861129461846) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443753096) (lf 130307900350669)) (node (node (lf 4093878299) (lf 3539315) (lf 4093878299) (lf 4093878299)) (lf 3825541145) (lf 1761475) (lf 141303419363561)) (node (node (lf 55528088969251) (lf 10201653272) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429913260) (lf 8389304349) (lf 3162371)))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 1917063) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866543) (lf 140202699612367)) (node (node (lf 1433759) (lf 3375413) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 138549740404776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687883331) (lf 136904835915977)) (node (node (lf 963853893275631750) (lf 3391835) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3557187603) (lf 139653278580836) (lf 3557187603) (lf 3557187603)) (lf 13758980293) (lf 69826572574799)) (node (node (lf 2080595991) (lf 3441023) (lf 2080595991) (lf 2080595991)) (lf 136351858360472) (lf 1540282755446259734) (lf 25233924152))) (node (node (node (lf 1105927) (lf 3178773) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 12483436602) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969646010400) (lf 6778806307)) (node (node (lf 3422724115) (lf 3522875) (lf 3422724115) (lf 3422724115)) (node (lf 12684992683) (lf 117660227125306) (lf 12684992683) (lf 12684992683)) (lf 1646665) (lf 9150634525732254580904)) (node (node (lf 6789122479188201341064) (lf 3506533) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447589) (lf 14027448519) (lf 140203773485287)) (node (node (lf 14966841503) (lf 12482723845) (lf 14966841503) (lf 14966841503)) (lf 103366643761306) (lf 136903761928345) (lf 140754468831420))) (node (node (node (lf 7379382255801213173892) (lf 3244315) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724715757726105608) (lf 16107315312) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1613893) (lf 130307497435301)) (node (node (lf 46731190542357) (lf 3195205) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 136352864600136) (lf 7449468971) (lf 7449468971)) (lf 128107132035269) (lf 68727060930637)) (node (node (lf 102814874558611) (lf 3375473) (lf 102814874558611) (lf 102814874558611)) (lf 1396149973103820822) (lf 7583965257) (lf 62129856716849)) (node (node (lf 3422855203) (lf 16107044869) (lf 3422855203) (lf 3422855203)) (lf 8389107741) (lf 745501) (lf 140754603065566))) (node (node (node (lf 1679517) (lf 3408169) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 15704719384) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840344261) (lf 131407277777063)) (node (node (lf 7822122132367603810436) (lf 3342667) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 131955757547606) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 139104396091621)) (node (node (lf 270365) (lf 3424633) (lf 270365) (lf 270365)) (lf 3825639449) (lf 981902380739608722) (lf 141303419314385)) (node (node (lf 29140078370853) (lf 12080701492) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 6376087631) (lf 3227907)))) (node (node (node (node (lf 1597587) (lf 3260685) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 16644104312) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139650796044446) (lf 1144036915530088654)) (node (node (lf 1187857) (lf 3506485) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 116560312827956) (lf 3020251173) (lf 3020251173)) (lf 98531217821735768159698950) (lf 132506789388489)) (node (node (lf 13745439023113) (lf 3375457) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840803) (lf 138553901154406) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 13503521126143398363182)) (node (node (lf 6375596055) (lf 1105925) (lf 6375596055) (lf 6375596055)) (lf 94902964506261946789871642) (lf 119311441649815) (lf 136904835801273))) (node (node (node (lf 581639) (lf 3162391) (lf 581639) (lf 581639)) (node (lf 783718705347707014) (lf 14228267092) (lf 783718705347707014) (lf 783718705347707014)) (lf 1597507) (lf 1876069)) (node (node (lf 10109040946669330530323) (lf 3375425) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 15906250925) (lf 15704997946) (lf 15906250925) (lf 15906250925)) (lf 1477220814650114056) (lf 131407546245291)) (node (node (lf 7969822190145161576584) (lf 3424615) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366442524836) (lf 14966972619) (lf 140203773485231)) (node (node (lf 2214846489) (lf 14227767301) (lf 2214846489) (lf 2214846489)) (lf 4094124077) (lf 1117012018962432152) (lf 2089087))) (node (node (node (lf 630801) (lf 3522851) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 16912621692) (lf 128104447402149) (lf 128104447402149)) (lf 55531042021443) (lf 129757741613220)) (node (node (lf 83418980732527781374738436) (lf 3162439) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91277957943850287122169894) (lf 119860995244116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 128107668971721) (lf 13429734148748914294828)) (node (node (lf 120409073901723) (lf 3482023) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 941365585509941392) (lf 13577312605488510795824)) (node (node (lf 6644129827) (lf 16912449541) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 8389353549) (lf 141304359002361))) (node (node (node (lf 385041) (lf 3522857) (lf 385041) (lf 385041)) (node (lf 32438747504683) (lf 139648178307096) (lf 32438747504683) (lf 32438747504683)) (lf 8412634141899923931268) (lf 130857454854310)) (node (node (lf 1677910035) (lf 3375445) (lf 1677910035) (lf 1677910035)) (node (lf 3288703017) (lf 125358956118106) (lf 3288703017) (lf 3288703017)) (lf 129207314784459) (lf 139104396091565)) (node (node (lf 10805813403) (lf 3539321) (lf 10805813403) (lf 10805813403)) (lf 66524279119897) (lf 14564368581) (lf 9445818464107210014896)) (node (node (lf 88253503491431971867082756) (lf 13422878792) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341883) (lf 8523604055) (lf 3326211)))) (node (node (node (node (lf 73733) (lf 3211535) (lf 73733) (lf 73733)) (node (lf 3154452519) (lf 17046757502) (lf 3154452519) (lf 3154452519)) (lf 4228325425) (lf 1144036915261587614)) (node (node (lf 663569) (lf 3424567) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 126455917625396) (lf 4094042157) (lf 4094042157)) (lf 127008023060679) (lf 128108474212521)) (node (node (lf 10330428896601853558792) (lf 3490145) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 29140480991253) (lf 16913350780) (lf 29140480991253) (lf 29140480991253)) (lf 6376005711) (lf 140203907735787)) (node (node (lf 10805829783) (lf 1089553) (lf 10805829783) (lf 10805829783)) (lf 11584834533905444192282) (lf 136903762043093) (lf 136904768684216))) (node (node (node (lf 1630343) (lf 3375385) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 14630920282) (lf 1384489) (lf 1384489)) (lf 6644359235) (lf 1603340847750594628)) (node (node (lf 10403111059) (lf 3506497) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 139650460008506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595147973) (lf 130857723322538)) (node (node (lf 50029859659795) (lf 3195245) (lf 50029859659795) (lf 50029859659795)) (lf 846777897163456660) (lf 16040845519) (lf 9372026984762366017710)) (node (node (lf 270365) (lf 14630469637) (lf 270365) (lf 270365)) (lf 33539064504349) (lf 14967070923) (lf 210015244501054))) (node (node (node (lf 9887797121271134814212) (lf 3309861) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222821) (lf 98966247473176) (lf 101716705222821) (lf 101716705222821)) (lf 55531042086981) (lf 61029808365607)) (node (node (lf 99516071190675) (lf 3375433) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 131955623329876) (lf 16040468655) (lf 16040468655)) (lf 7969930299079227113608) (lf 139104396091627)) (node (node (lf 981886983952621714) (lf 3391859) (lf 981886983952621714) (lf 981886983952621714)) (lf 8120639541) (lf 1794261) (lf 132507192107241)) (node (node (lf 11476983971) (lf 1187847) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 696349) (lf 141304291885304))) (node (node (node (lf 647215) (lf 3260715) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 116559507521576) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 130857387475110)) (node (node (lf 5838675991) (lf 3490133) (lf 5838675991) (lf 5838675991)) (node (lf 132503030849705) (lf 136354072559706) (lf 132503030849705) (lf 132503030849705)) (lf 1053955576194228418) (lf 9298240007368016167084)) (node (node (lf 12684894365) (lf 3391869) (lf 12684894365) (lf 12684894365)) (lf 66524279021593) (lf 118761551593620) (lf 9445818463007429755056)) (node (node (lf 99517145063587) (lf 14362402902) (lf 99517145063587) (lf 99517145063587)) (lf 8523341871) (lf 52232909938767) (lf 3482023))))) (node (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 15435874311) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 69825364418639)) (node (node (lf 1302663) (lf 3211569) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 15704850472) (lf 129205167055019) (lf 129205167055019)) (lf 56630687899719) (lf 136905372803303)) (node (node (lf 84023517438318590189256710) (lf 3473751) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 434227) (lf 131956697071716) (lf 434227) (lf 434227)) (lf 7315497029) (lf 69826572574823)) (node (node (lf 2214846487) (lf 3359103) (lf 2214846487) (lf 2214846487)) (lf 101716906541208) (lf 188022797295638) (lf 25233924152))) (node (node (node (lf 1220741) (lf 3358995) (lf 1220741) (lf 1220741)) (node (lf 6912532515) (lf 12080021521) (lf 6912532515) (lf 6912532515)) (lf 3825606689) (lf 193520355377184)) (node (node (lf 1204243) (lf 3391803) (lf 1204243) (lf 1204243)) (node (lf 90673421238059478307651620) (lf 139650057355316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8486430125394151096454) (lf 9150666052579048063176)) (node (node (lf 119307280490633) (lf 3391845) (lf 119307280490633) (lf 119307280490633)) (node (lf 11363446580124630417428) (lf 138555109113976) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449862223) (lf 132507192058031)) (node (node (lf 14966579355) (lf 11275378728) (lf 14966579355) (lf 14966579355)) (lf 104466222637226) (lf 136903762026697) (lf 208915598770236))) (node (node (node (lf 79791760605864921497911300) (lf 3522841) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 89462576903014139050622984) (lf 1916945) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13624729795) (lf 130307766132933)) (node (node (lf 46730922074131) (lf 3457347) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 126457259802696) (lf 7449485359) (lf 7449485359)) (lf 119310502125705) (lf 68727060930661)) (node (node (lf 10404369013426501156891) (lf 3285391) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3422871575) (lf 5436448841) (lf 1974385)) (node (node (lf 1335331) (lf 15436128358) (lf 1335331) (lf 1335331)) (lf 4094074909) (lf 745557) (lf 141304358887615))) (node (node (node (lf 1417349) (lf 3260711) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 119856968712216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840311491) (lf 1612345298024710182)) (node (node (lf 117110136316053) (lf 3539273) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 125358687682646) (lf 16040452263) (lf 16040452263)) (lf 1663051) (lf 130307900350637)) (node (node (lf 237595) (lf 3252619) (lf 237595) (lf 237595)) (lf 8120639529) (lf 1761427) (lf 141303419347177)) (node (node (lf 29140078338083) (lf 11274616839) (lf 29140078338083) (lf 29140078338083)) (lf 1135011022429913244) (lf 12839492371139302883356) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 16107044871) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866527) (lf 140202699612319)) (node (node (lf 1695903) (lf 3391797) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 139649252048936) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687948871) (lf 136904835915945)) (node (node (lf 963857191810515078) (lf 3178845) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 483379) (lf 15705358438) (lf 483379) (lf 483379)) (lf 15906480331) (lf 69826572574767)) (node (node (lf 4228112411) (lf 3473791) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 14967054551) (lf 141303956185305))) (node (node (node (lf 73735) (lf 3195157) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 13422362641) (lf 127004935774371) (lf 127004935774371)) (lf 1441185969645944864) (lf 6913024067)) (node (node (lf 1812127763) (lf 3195197) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 119859250413626) (lf 15906218155) (lf 15906218155)) (lf 40136939708425) (lf 9150666052579047833768)) (node (node (lf 7969714099905612644488) (lf 3539301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447573) (lf 14966989007) (lf 131407411994831)) (node (node (lf 8191210140627843104918) (lf 12483338298) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466155389082) (lf 1117012018962530504) (lf 17181941948))) (node (node (node (lf 7379454313395251101828) (lf 3277083) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218145800) (lf 16643981329) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 46734143692867) (lf 129757943210180)) (node (node (lf 46732801155093) (lf 3227973) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 138551887888456) (lf 4228243495) (lf 4228243495)) (lf 128107668906181) (lf 68727060930605)) (node (node (lf 120409073885339) (lf 3408241) (lf 120409073885339) (lf 120409073885339)) (lf 1396146674166186006) (lf 101553901283135817486237712) (lf 62129722499121)) (node (node (lf 6644080675) (lf 16107217008) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 6107603021) (lf 140754603065534))) (node (node (node (lf 1679533) (lf 3424553) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 131951596797976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377215173) (lf 128108608413863)) (node (node (lf 7822230218758660702340) (lf 3440975) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719401) (lf 136353804124246) (lf 3288719401) (lf 3288719401)) (lf 129206509478091) (lf 132507057823949)) (node (node (lf 4093878293) (lf 3449251) (lf 4093878293) (lf 4093878293)) (lf 8120639541) (lf 1744981) (lf 132506789224625)) (node (node (lf 55528357437477) (lf 12482723847) (lf 55528357437477) (lf 55528357437477)) (lf 516155) (lf 8523604059) (lf 3260675)))) (node (node (node (node (lf 1597603) (lf 3293453) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 139650795946142) (lf 1004422578034032798)) (node (node (lf 139273) (lf 3522869) (lf 139273) (lf 139273)) (node (lf 4094009387) (lf 117659824472116) (lf 4094009387) (lf 4094009387)) (lf 118210990497987) (lf 132506789388457)) (node (node (lf 18143619768329) (lf 3408225) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840787) (lf 139653412798566) (lf 3959840787) (lf 3959840787)) (lf 1062963875027697860) (lf 13503584177088541343790)) (node (node (lf 6375858207) (lf 1089543) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051498) (lf 14967038151) (lf 140754200363224))) (node (node (node (lf 1122439) (lf 3211543) (lf 1122439) (lf 1122439)) (node (lf 1035920284480454790) (lf 14362001425) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 4765294659) (lf 59930162520101)) (node (node (lf 10134659219) (lf 3408193) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 131953878499386) (lf 12684992677) (lf 12684992677)) (lf 1477224663142154248) (lf 130307900137643)) (node (node (lf 7969822190145161560200) (lf 3457383) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366442524820) (lf 16040714443) (lf 140203773452495)) (node (node (lf 270367) (lf 14228168788) (lf 270367) (lf 270367)) (lf 4094124061) (lf 1794139) (lf 69826438225983))) (node (node (node (lf 368669) (lf 3178789) (lf 368669) (lf 368669)) (node (lf 101716705222823) (lf 17046683665) (lf 101716705222823) (lf 101716705222823)) (lf 46734412161093) (lf 1062977070777794724)) (node (node (lf 83418980840616371454885892) (lf 3211591) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702699) (lf 125358553464916) (lf 11879702699) (lf 11879702699)) (lf 128107132035209) (lf 13429788193594314162220)) (node (node (lf 120409073868947) (lf 3506545) (lf 120409073868947) (lf 120409073868947)) (lf 466997) (lf 1080978823360118928) (lf 13577312605488510795824)) (node (node (lf 87650737709102135901454371) (lf 16912523388) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 8389353501) (lf 141304359002353))) (node (node (node (lf 647185) (lf 3162411) (lf 647185) (lf 647185)) (node (lf 1342097980676988962) (lf 98967321215016) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 8412670170696942895236) (lf 1071984270166769830)) (node (node (lf 47830433718291) (lf 3391829) (lf 47830433718291) (lf 47830433718291)) (node (lf 7583703085) (lf 126458467762266) (lf 7583703085) (lf 7583703085)) (lf 129207314800843) (lf 139104127590605)) (node (node (lf 10537361557) (lf 3187075) (lf 10537361557) (lf 10537361557)) (lf 3825541145) (lf 14564368533) (lf 8892402629997261095088)) (node (node (lf 88255274378863047984037892) (lf 14227767303) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 516143) (lf 6376054815) (lf 3350935)))) (node (node (node (node (lf 172037) (lf 3244303) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 10200743953) (lf 56628003282983) (lf 56628003282983)) (lf 4228325409) (lf 778321)) (node (node (lf 1187977) (lf 3473719) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 15704948788) (lf 7315267629) (lf 7315267629)) (lf 127007486173379) (lf 136905372803273)) (node (node (lf 10330428900450345598984) (lf 3514795) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339638464533) (lf 17047568510) (lf 31339638464533) (lf 31339638464533)) (lf 7449747535) (lf 132507192090831)) (node (node (lf 12819112095) (lf 1187973) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 119311441764505) (lf 1153058409375531192))) (node (node (node (lf 1122313) (lf 3408153) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 15301640209) (lf 26940786663461) (lf 26940786663461)) (lf 11880144576919061954627) (lf 1603340847750594596)) (node (node (lf 1237139) (lf 3522881) (lf 1237139) (lf 1237139)) (node (lf 1433647) (lf 116561655005256) (lf 1433647) (lf 1433647)) (lf 110514274869385) (lf 1071986469458493610)) (node (node (lf 50031738740763) (lf 3309933) (lf 50031738740763) (lf 50031738740763)) (lf 3825623063) (lf 8781650092566125297862) (lf 8855513644349823500462)) (node (node (lf 270361) (lf 14630821978) (lf 270361) (lf 270361)) (lf 68723570860085) (lf 14967070875) (lf 1720444884026638398))) (node (node (node (lf 1286289) (lf 3326245) (lf 1286289) (lf 1286289)) (node (lf 101716168319113) (lf 102264782405656) (lf 101716168319113) (lf 101716168319113)) (lf 97926090784102505085681668) (lf 56631493189671)) (node (node (lf 99516339626131) (lf 3408201) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (lf 8560226109437932765320) (lf 132507057873101)) (node (node (lf 1286173) (lf 3424627) (lf 1286173) (lf 1286173)) (lf 466985) (lf 1745091) (lf 141303419363565)) (node (node (lf 93469629776035) (lf 1105937) (lf 93469629776035) (lf 93469629776035)) (lf 139100905971885) (lf 1024077) (lf 141304291885296))) (node (node (node (lf 9961593105864873607174) (lf 3309867) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204227498147) (lf 117659019165736) (lf 129204227498147) (lf 129204227498147)) (lf 47833655337027) (lf 132506789404901)) (node (node (lf 2080563219) (lf 3539285) (lf 2080563219) (lf 2080563219)) (node (lf 132503030833321) (lf 138553095848026) (lf 132503030833321) (lf 132503030833321)) (lf 1679437) (lf 8855504637150434525356)) (node (node (lf 12684861589) (lf 3416479) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 1761367) (lf 811059)) (node (node (lf 125905424130211) (lf 14630469639) (lf 125905424130211) (lf 125905424130211)) (lf 8523341855) (lf 69825364451415) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2442830 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x26d44d88c4111ee1fe4637486f90de316c3c78cb313b21f644e68cc713420e0c079899b132a008400e801b196a269417c825110da1fe447b8c41136a039c099804f0d1a316461b4cb58d361a3c62b89c1138a26c46518c6b18dd32ce4378c5b07f61e3c66389a1070603cc4cd89950036324c4c3880311ea24946208cd7136a27340738cd5026615f4269804e98b7331c4d0838318b627643ea89d50f3a16ac6594c5b998e26841c183fb0f3a2d9e2d589b518822d9c6494c5198a20932437c9b9198e26841c185a50f3621bc65a4c2185f20942437c9b9198e26841c185a50f361e74010801d18b60fec3ed89cd1842269417c825110d621bc40187fb130e22e43de8cd98c4210c2610c69b0d1e33544e089c5069218a43838c21194532465cf8924986f1a643468c91186d335e34386931971335634d868f13822714651870712561eec3fe898e98b71ed466a89a50fbe008400e8c5b0d0e1a4c1268c91938a32444e04cd58f6a1a843ef4cd384161a5c32848af92f222ba668c4870cc5333e1e489d4999b008400f83071811332e105869719931b6c3284c778a3a31da412c023003a2f7a3fbc07f0fee2092663c0fd195d33163e08cc3886233063a68626997f0efc1cc4cbd8a9a189a65dc9311312237265cc9c51946270263ac3550f3531be46f886d0046008400e8c6f049a31d265bc625097132d64ec87d513aa156c659c5db136932c61838326995f26e465789b50b8e158c4de4caf8ab626e2656c3d90f6132466488ca299571bbc0384875900221d2654c7110f71329e4b7886e994b2f944924ca3804600845e84ca188de193a37ac6f30de9327e59c8890993b1c1c64dc6290cc532663148666992f31044da4c958c521c1c3324c938bea1ef2648cc6b10d9323e3088c8d8e6e1f32645c49d0ce532263dc8c8797ca2452642c021003e0074090832b18e620fa607c7cf181e1f42641c2e501252d9e5b3898699031a1c3cb4c7f88fa198a63ecc73116d31ee3ff89730f1131e62fc862718ef147c3dc4c75934a12e43508c6c986f008400e86a5186d31ce4bf888e98e3302c3dc4c6f8046007462d84b918db15344e64c6b92fe249a37ac6f500e131a65a5886a908b247c4224c6798ba1e1a632c69f0f2d318e44c8c61931222d262fc7fb12d921264bb884898bb25b44b788b898b71a1c35089c50442269262cc2211389315e3528bf298ab1ef429387ba98a70ec43d7481d80fe051440e884b92f2212a628c021003a088412889c505f21a1c4e647eb80fe20743f5884b0bde0512627c6c717353136622888c98971e245f387bc9893160c29287b8988f1c343dc4c459006261c3de4c4387b20ea2620c023003e15ca61fc971126e199261ec7fd10e130ee3c0888d1312256a61cc6f900e130de12689a4986b200c4c387b89867223c3fc886d049930c639187ce985f25fc4be4c2d8b3a1e72615c59d0f3530a6340879c984f16843cb4c258042007c18383270696308e5a5888c9843249c3328c1f8ff224ca601c629180530762f787bc9837008400e8bb7976e09325e6cbcd10e130661a58c17978e226260ac7050ce9304e5bd832298230ecc1cb48979002225a607c6130e56024a606c803130e1eea605cbe70f1130263c58c0792d625fc4478326980b1ffc47e4c03804600843208c01924a2ffe401895b0f012ff62b98bfb9256255447d4bf991fa2fde48f889497eb25fc47b4bf387021e725f8c64117df2dc44494bed8e0e2fae3c68be98f762f9e4b48be59312261a5f1c47d0cf12f8636389c097bf153425c4bdd973e25a25edcb7d0f152f664b68bd792de25425eac7f102892f4e242866297a318a43204bcf91c62f364aa897097971f9c43b827690cb259c4324bc9872e229640188a4978f200c5e2c9690f152f0e1848bc18042007c1934bb7976e21c25dfc46f09c92ef6340879697771c343dd4bb98ffe23925dbc7fd12e21e2a5dac96b0ab61fe44da8bb391ee15ca5d8c5a70f2d2ebe24785830a4e198a5d6c90512de26325d5c81f11b3259c46c4ba9890e12d25d3c5fd091e160a5bdc78b10fb2dec44747f1909e1fc443e8276974b1274346867897470c241df8322974322345cfc98912612e7622d8640973718a431f4113860e261c4c688030ff6223445a889d064a10b4089834c9733194c32885150de201c25cbc6530ca214542394b8f8a762e3a5cac2890d852e4e117868f0cf12e4638d86c2971f0ba40494b8d8fb21f325c5c66504922e264988b87931221aa5c2c50f0f552e0e207840d01252e063948b7f8fae1f325bec92716f725fc4b54b79820a040c59f4b77913e24de4aa893696eb078432a4b73881e184c3e94b718ffa24aa5b7c0fd06992db6110834a96d7183c306809296d31fe4447832496cf200c47a4b658caa193c34d820e96c722345b0c8031202160a5a8c00503e62d425afc3dd168d2d7635e86c30576143c0384b5b903a204602e87eb10212d663f380c916af1f940024b5589f21b025a9c00516a301743f28977101d2d3e1a58b4d92d22d2e4c48898969324c43314b478dd61ba40384b4588061eea5a1c6c716830f243d34b3f844e08a459ec00500fe1fa44bc881c9677207403f4b398ff6260259bc7810f0e256c4c48968966b110c35d4b33845e19e2598c55f0ac2039c00c8b2f83fa0ce2596c3630f11) (ReplayFast.packedGroup 6 0x1b143bc8b878e3a29224adc781049a2e1c4ad4de98e0e1ee26f3cd970cd137963148d2c9bc71dfc3324de1930a225c1914ddf8ea237764c38ddb931225326ecc0e7026d375e3478a249bab0fbc5164dd3860e0c8a6e8c3ed0f9d37361f68dcd0ea5373e44c8931069619941f68dcd8e0a1f3a6e5c38d067137263eb8d7e9b8f0e24073838c9b8b07c45cd4cdb99b622626e1c5a5083937066738dbe9007200c4b487849b7f0fec3e04dbd814a028c3ed8dbb8d0e1dea6dcc7050f7136de11f87529b6b1a043a14db38d8a18f25d5c491175601fa6d8cd8b0f0936be052809f1b5b127434685a109c536ae2d0879c9b531e1c5284da7819e0c9a6d2c6291b4708843324da19006256c18387809b3f08843c08665183f307c4ae4d9d87f632d46cdc34b1b33263444ec96f1139365e4c68d9592de24d26c9c1f106462fbc5ce4d918d7629226c7c6dd149136363c48d8b92d2362640189871969361e23e8b609b0b24246c1c91f11413606481897f12b935fe6b18a489afb0da43c44d7b86d2359c3c44d798d021a4c5228a4d1aef08846bac2f9049d35ce61b89689acf359c4b44d718102017c060815a9adf03f42c34d6d86aa35ae183832498f731ec4844d6980be267c05d80f09acf03f440189010b0d35766ae83249acb0f642084d63814a028c38e86dd0ef1358617c87529abf0ec41914d5d986e22326adc56b02b13296652863e9ab30ec43d84d5787021e626aac1b50c4d354e674863e9aa32df431f4d4f837e32f26a6c3f51839352e3eb87ac917f1f5c3d54801900222fa6a4c5f50f71351e0df811a9a8b116c5ef4d43861e0d3259ccb39125135062a687509a7f15343ad4d3d890e199a69dc34b047e10aa69cc4590c7934de228847f096934d607e8d3387de0d32698c0e7067134be36287b09a5b08843334d2b969a0d32694c6870fb61e62693c899131220f2692c9dd1336025406380cd16a5348e3ea87aa97af2f5c4204d218b421674518845b146906e60dc80cb0235347e00288630fd325e43f44d1d837e10ca5adcb5b00fd346e23e85889a3303f42c44d1785420a6c2194d1581fa0d3a65dccbb09612d26243854d0ea225344c48b489a270c1c1a64d11836e0fe42184d0f870209c2686c0cb0649342e06785729a130ecc2164d0786de341618483b30645340e3488672901f203c02e4d0183e22e7267fc45b0c792d5e18687e78fce2d5a67ec4870b0533ee067832499f301fc38a8823122625223dfc3f50f7d23a64bb88e887cf110c286847887cb0f9c03583e499ef18a4589871b163533d64018987168933ce28985110c9d335e1198678999f1c9c1198674976b2e1427d4ba98946335a598c7270ef5249e1b880410241238e579859d15c5223e2f78afc90e3126c33947fd999e223a3fdcb310ff6091c4d289b1176a26e41bc8021003a1e2c4b887fd10e2094417c89cd0046238c25a847d17522714126821712d2200c4c389270cf92ed61238b31134a0de4011801f176a1e32678c6890ce91fee1238b31134a0de4010801d0f1625a44b888030ffa261c438824d04a2088417c89c5139a1a243fd4cef84160ce266fc3ef085933562f48cb49663091c59889a906ba3354598c2470046007c59888f713692cc666f8cc71342265400d8b3099bf091c66389a106aa0dfc66f4ced86de1e22675c021003e32c2674cb7d0f09335666a89a891ef15cc47b87f98ff225ac3c24ce7931a339662f878499c725544714ce197d21e1266fcccd1351335e392867299ab33341234c978d8a193a63ac2170cf931b623e867c98b7085c1a54c518806324a5d4c023003a2ea260dc2c708612ece011801f0f1225ac5b3c7f917651fee3fd89278e0a1c8c4ec886f87f61eea3fdcc1b083f085c33a441d87061e6a19fc3830f31091e4e88247067e331c4d0841d18ea008c00e8c50883b0d543cc433f848e274419f841f06d6269434d868f0d4a1a844e089c513622734651892712521fe43fd894f13022d0c4ea87d513b21c1c2a68759083a335220fc355198e268443789b90f3a16ac2d68c97136a26c447b87f9122e176c4ea87db0faa27344ec854d16ce17d420f862698072f944bd486f998e26843ffc5a50f390cfe4e8824706aa26a43ff833f06be269434d868f1382300c4e247ff998e26843ce85a518b626e2123c9d1048e331c4d0886f13521ffc011801d0f321e6c628c5ad192e26c447b88fb0ff21ff446f892b18da12e23ffc021003e0e144d28307064e223c44a87f90ffe21b447e8c510f2e325e2d58c96995f1c745c64c51804200746284c258d8a1d5a123c9d1195e21bc4d48cc71342008400f82470b5616b44da89b11882335c2ed88fd0ff227543ff89170fb61f5444a89cd13b20cac2a68b670bea106c3134247984a21bc4d48021003e0c1c193888d111e224440187f90ff6261c43688b7130233744ec87d50fb2091c4ea89cd0f3a26945a1869b1381333e4bf886c984b21bc4d48cc71342008400f83850f2226941838327111a223c40187f9130e21b445b824713b20fec61287bb042e088438286751389091e010801d0fb2273417c824706921f54667842a99bb17d465a4cd78046007c5d94c6d99ae31b266dc989124932d61fd87bc996717d46498c6f975a160a62cc96f120930de4c4890090df331c4d0838310de1e643cd85ab0b5a)) (q (ReplayFast.packedGroup 6 0xea2785c6df0dc201c2784c281074d206e40d807e9e0f0abc1464f0585460c8a781c2d305a20d2a780c40b1dff17ec3de4efd82e20c9277dcd2f0eb5205e02e8913102d3be62ff85829def34fc36286549deb172c56a4ef3889a12c2778c2ed04e1254e4a98955123524c64988989129a3502777c30701fa0d6c1a78d850b153bb661789029dd71a6c3ce4ee98c522b5a773c8070fd31fa400248d192262342467c967119d3b9616282c306953b8e14383a69dc30ec41d34edf8e0e3522466c97911993b7635287989db71a943cfc5ad0f3d3b6605c817701e13b5e0ed82129dab01240964ed383ba0e9a768c28d074d3b3e382847d0ce53b36312875a9d9701242d681349d9303f45314ec7975a35ba762cc030f4d25f64bf897d0f4d3b0e2d6879c9d831cb43e94ebf844e18c43324ebd8d4a16843cf4ebb85120e9a75cc2ed042e099a75bc83d023d3ad60aa81ae9d671a6c3cc4eb18d8e3aaa6edcddb12613abe3528daa9d5b1a943ce4eab8ea61e9c754cc2f129d3a9e236864e9d4b0ebc1d3817916b93a8e03f881b100932ae362875a8dfb1b8c35e46f18de232aa37dc6fb00de1bf246ac97711a93a8656c8e9f8e5a2b6a74ec63f0c8a18ac22f493592de24d43324e9b861e100c1cc4e9980da01ac37f4415893619e2209c415011a104a630c361037e35bc2168c6112013a5e20586090f79377e6ef8b449d2b19a4729ce5312693a4e252852d0a761dda12fc26104be1392748c5f30c4e3a3e28d85829d1b01b403783e297bb1e1c5ee86669d170ce419a817f01d93a0e1dc8ab4972f2e5c015865296d7144c2aa47638ec62dac043808913da3a0c6b28d4b0dba2832741cb6b0fb21f3c38e8a0c9cdf0d7c6bfc30f19070fbc1a54c0f8d42355a5b5ce6f16d61f6460787d916d63194737876319061cac16d8e831afe1de436e89cb153e1bd4744c3e10f5d25764ae87809cf307fc3284c839cde2dac04986130fb232bc3b18c830d421e641c08a9e990739bc5b580930c26320c0d487d918ca159425385990b4a2dac3ec8e6f0126184c3e68caf0fb222fc3d7875d0f320e1c1f089cb0de91d8e2b1876292571bb43d5476392561d8a641ce6f16d61f643918e3f19021a1c3e786130b2619ec5c1c03b190524ae7378b6b0fb21b7438e8d4b0f9e39e41cf8b830d7e00445da47639cde1f645b5876312563a1e395840d0f9d24ae506892a9cdf18445c047638fb231943b187ae98cb168463247638fb22dac73c8307117e1bb43ae87970b4a158c3c187a31cde1c7458287230ec63a162e38af69cf32dac3ec87cd0f9e18443098e790f2e168420882db1d071dd43bd86f30aa939e63ec87cf0f9a184c34386930d3e1a846bf83b108220b6c3bc86c50dba156c1838b051cfa2a1c1ac8e7b15b2373e6c98ac69aff1da43d54b6b8fb235fa495c0931706184c3e847638fae22fc3ae879906aa1d8c36287230e3a39f41d88b6b08b6364c31e8925125626244aa8893064a0c8c06781e113ca268c52d804d04d6085c6e74b6b917e1bcc39587290e3a26cc4fa86f502f22dac738c5c7158539be7378e711cf222fc741875d0f2e167438e8aea9cf707c473d8dc49d07156c5774e81942a024a73cc71d15b539c638e8e711cf22b6a5b5cb6b1cff171422584fc9cf31c8c38e8e7d0aba39e273ec629161d39e638287230e3a22fc7398e790afa2c3c58d85a71cfa2be260fc4870f02307c3314e7d9592121c2f58e3c9cf31c14391871d117e1d743628e6f089a39f473c8e7f0f2e2c6a40dc977103539fe56485a7163539f658985750f2d39ee5f783229cf3121c6484e77888613f273acafd0b4e2b0a648c663192218f2739c02702fe1bd2738c71d160936063c08d810b0539be3eb87d9164d39b63f187cc9cd711f468c4e6986120c8a733ce3b0b053996365863e9cc71f543e64e618fb21e5a4c3c989130e337272fc6c51cbb0be43ad4e5b844219a272cc4110fa5394636d8a48977f169c5df48f992de23e2494c96f125121064b788409b0739444c748e59b06239272bc3870f3923864b788e09cab260444e834c914723044514e5392de26343dd4e51926e198a727c3fb14b12f3e5e784b09c9b1cb43e64e4b8c521b1c67f4e498e0a1af2723c78512da25bc4c6886e9c8b0fb43dd4e43817a0ea2720c3ed086138fe3eb87230f9938f62c186631c7724dc4834bc7978e24c271cc5ef1b6138de1b18c4a9c6b38a445d4d8f814a028c6c74e03814a028c3628e030eed36463828d909c6708bc33a4e318d0219d2482c96f120a160a5dfc699014a027c5df4e2f86f21e32716c47d0b0538ae4c787591c5325544a94e27890e38962a684b09c470214031801703b613ec3604e218d2a328270fc6ed014a028c3ed86930ef937062f78dc097ef082c342865291fb23f45fb83249c3b121c64d4e1b8e0e121c70ccc6f0f71385e07e83611ade0fec6c2834c9c2b004c00b856c9c271a143274e11869219a2707c77f069538361a68b790695207e40f807e9c17121c2c44e09890e3462703c67f0c9d363e3828d8f0ef138166de8e038e362922700c91912de24146b74dff92d237f64c489011bf717ac6b74df98e0a1de26fbc3750f1137d63968a489007200c480491d923e24726f9c20b071937c6050809f070616ac6ec4def81e6161a3fcc7f912f937b661b89149bd7) (ReplayFast.packedGroup 6 0x3d547c7c98d18be3e363c48f8b86ce0d7453b49ed876627b27c3cf871f1317bc2fa8ae49f0f2bcc2f58b009f0b0c3c1a54f838b962bf27c0c52f0a72138a7bfc3ef1efb0ee42154f7b85123a927bcc54b0a8a2d6a7bbcab507de0e627bac5871ee703f45364f7181fa162a7b7c1a702b53db62e58b009ed71bc40388f6988e219527b3c2e305ce077a7b2c2330cf93d8e1448f0b0d793d8678586ba9ebf1a243394f5d9eaa2ad27adc52f0ab13d6629c84aa9eaf172c57c4f3f9e7e2c627aac4030f793d4e2a68041096d3d46559830f1e9f100c1cb4de5961a2a3c6f28b169e9b14f43a18f4b811a187230cc029004e0ce230ac619011e18527a4c08b010e18727a3c7650ece1aea7a2c46b09b93d0e0d5810e809f027c0274f4186be0d8452d4f3f8d8e2c1279ec5cb15e93ce607e8a669db3172c5724ed792fe1e9c1df8cdf8b962a6264fc2a90d7928362e588ea88cb110c2328a0c93fb004c4fe4a1d877e1b1c5008a19993e1e9a50ac03d007619f2508c6291181283635d89d70e05282635e8655133f076c4cf4a05837e337a500c1f1174527f607089f986720cdc15b821093eb169c4f8c68d0f3927b6184836b13d307c419149e587de0d7c21549e18b4e277e34c879c93af1aec15786c2937f06fc1bb8432933f0aac1074999861e0fbc1af822106962656631842a93132cd423884fb0d7525fe2e58aae92f30d7c110824f1ade01124bbc1ef173525be1838f388033273c00c49639376258a4b0c9b712c1257e4eb895e92bb274c4ae495593b625524a3c9cb128d24f64d9893c924726ac491491f9346247a489c9c7122524364e1890c9213269c48448ef935e23ba475c9bf11d5024e4cf80929193267c46448c7933a231a01bc025006d00b64cb802c9167006c459496780523b5a4b2c2d71db1013e012804e80970094025404d804a0132022c0970089010e04b8042808f025c0234045805e0112021c02f0085011e01780468127266404940118022024a007c00f0125003600680928033284400c496393fa00624b0c9f90031257e50c801892bb285400c4955943a00624a3ca0d003124f64fa8018924727b400c491f93ca0062489ca09003124365028018921327a400c48ef93e20062475ca01003123264f08018918f277c00c408981120062043c087003100f601e8018807700ec00c4037806e0062016c02d003122ce4ca80188117022c00c40398072006202ec8b300b90016459800490bf22cc42f480d9166203203fc91300fd1fce48987f2902b251c40a47f5928e1fd23f7c9470fdd219e4a388669017251c40547ed92ce1fb242dc96710b520e64b388389063259c418480992ce2022462c9791279230e4bc88ea90f325e443c485992f22162417c979105d21de4bb887690c325dc430483592ee20d2429c96f10a520a64b78828904325bc41048c192fe2572415c97f10550a9e4bf82a6816b25fc05a48ad92fe2432453c97f114d20664c4881885ab230416a48239182208a441c8c11159211e4608846904f247c4134881923e242221fc955087d075e4aa81d68f0325943c0485592c61e02429c95f0f0121464b087808c67248c319452991de14a221fc8c7087d20ae461843e9053231421f4827919210fa16ac88305a90a9e44082a683af214c0eb482390aa075a0ccc851033102d641480b4904320ac05a4819904e02d203fc82300fd2056410807e80bb206402e4813902601723fac81500b900163fa80048fe71fcc00247ef8fde00123f6c7ed000922661b4889882270d6c0894c918c5232426bcc35f1af12de60188b78967f00cc59f4e93807a3a4a3f2c0210fc92f763148bdc83730db40dc4edb870a3b6a20ac68308293b2e1c28eca999b0d7466641078062041a17dc09b05f5035600f80d481af007c06b41f9804207e20fac02103e907de01081f6845700cc1154491806a124224ac0350929124e01a849288c3008c230445f8046117a022c01d0089010e00e804281b3007c06c454f813a153a023c01d008d034e00f80d29e6f1a646d54ed785563b5a76cc0a31e6d2dae0528b6a9ac71f5c6b14559814a1562255c03d0955129601e84a4895300f425444a7807a129a23bc02b08ed013e01b804e8aab02942aa4557814a155a075c02701d503be01380ee81db009c07640f1804e03c2180c0a306010c160518304838702840e1404b806e012a0e2c0a10389013601b804c971f00f45c7410b8072042a086c039021908e601d8238846b00ec11a410f8072043a239c02b08e50c0e0518302842b00a410a41c18142070211bc03b046d08ee01d823a88f300ac23c4475805611d223dc02b08f5084e0148212842300a4108420f8052083a73bc0271db124062868e7687cf00ac1f3489981fa1e244b489891132240468dc351042e346c33d4f3b83fa081c14647e58c5218bc318800503ee1f944bb88569e731dfc18881f50c7d3cde15483029e6b06fc1b6842c9e6701bc1f54f318bde312a4b6c96d12de3cbe4c68c929e5b128c33e4f2b9bba1eea794c4f70d753c9e3ba85310ef93c9610b8c189e4713dc39786ba9e4313dc29f4f1f86b62dba643cc870c4d3c3e78787889e3b10243dd4f1b809204da5f1c21717c53c664ba87889e2f302c6a44f15864622464b788909e2711b432b4f118dca1aec286864e9e1f25f44b54f0d834e))) (q (q (ReplayFast.packedGroup 6 0xecc2158e69047e3e12827c437092941362ce8796a097290c5038b5aa09306fc08f5047843e086c59e50458ca6193c821c2b9041d41066798554a07f0be4215503d877640ee0f68322a073156c1c9503785f226fa81ac54d131e40ce714903185f21d62803cb190a9a2b227dfc8e9101d25b63408693200e15345884393872625b47df902f95c240862e38afe9f7f3e6c7c38fbf2041361e3c48d8712d14086810902da02e2be2810cf55131a317c3c285c715bd3efe80e8fbf1f933f245694fbf9f0e408480b8a9f202e3efc57c502b889a07843294fbfa02e3e1c7df9023150d3efe7c3902b095a3efc6e083090f06160c2c3847d048e3e4433c870505ce1ee44c68853087a08d41738035038e076408186510fd21b8c37688d70e821464249502b9f7e160c23e8dc11f2219e417382352053005c0ec8b96a0431a64340869320422b0c57d8e1b15ed409e5d687b8a0431a648108fbf0b06121c2e38abea0431a046e0c5c715b125b61c98f8712da37045788b2b20423d544c68c591ade1e5c2d58a72a04b20044c950239eaa100c1ac82212031408634986810d322c8c58a901f9c362b3a6e0cdc1203b2c7c80bc6e30f5537067c38dc114ee2a6480b8a96a03336647c2501787ea324c4c6899318b220042c18587202e406280dc30f06be0d2a80cca2713d626a43cb87990b56169c1aa8a5d152606fc07d8483086210b42e685c9053a0bbc5ad50178d021a6454e8487152540563498650a0270be41b5842aa00f1a0434c8ac69b830c247c390071b8229fa803c3090ade401c54083f506d60ecc6499011931a262c4c98891114e2004807c32507323cd42168161015606140a280d510622132806c4030699401e184856f200e26944f383f50766324c4c6898b1326224462c8853114e20042c1839707323cd421e81d5027605043f3882d01aa402e1ab8324a013262c3dc5007861215bc1fa836b0766324c4c6898b1326224462c8853114e200473483250b06161c1cc8f350042078c0548035087a04ec7f95005905a0352801c53b09493e46340867292db0e4c7c3896d154a2c9c5468fe7165525b67c88aa7154625b454b4f918c6a3e1c1848f911652276450d8a8f15e60dcc3c4896b12d231cc4608c370b06161c21e83b31a0e0c940f081e301521fcc58f86330dc6121c32a846f15a13ffe17c8d3e9f233e1c7ff8f9115153ffe7c38f55131a317c7ff8ffb15f94006376864e9fff264c4008fab114e31cc184856f07ea0dac1d98f35064a0e641cb8e69085604ec0a081cb03da3fde1778ff581aa2f2c4164fe981ca15f27f3c3731f7b1e247de896887273e1c1c98a8315362c347f2c3091b833d544c689931122227440083f506d60ecc69d8e688c870bc43ac43938c2a0e3c3218f871fca0e4c5528fe715190e4e7c38ff51f0e3fdc5538a77135227ac5138aa315323fa43c28dc112d625a445688c1186e2f9418a83170b06161c3de8525032610141c9881f0b7610ec3f64ffd880e10145ad4ffb86e61e227fbcf871fee2ca45478ff993da21f46764ff7989a2a2c4b6cf8b0f120fd44b64fe59f0e3f947facaf314fe313454b4fe59fca2c045408c4d15313fce06a87ef10653fc634387989d9b1ebc3d583b10d8a1b7455082f91d9a10ba7f2cfe5154e29dc5528fe907ea324c7f7c98d1fdb0c3c4294fe98efe18ac3168a9f07ea324c4c6898b131e31644538e291fd2160a7f5c14116a53fa651389eb13521ebc3d583b10d8a1b741cc8397154204fc0a08d610fda1494166881e9fcb0c247f28a8f1f72279c4d283090ade18ac31683f50766324c4c6898b13262244453880107323cd409d814114b61f9c2d5882d0f3603541aa83249fcb0fbc7f28fe7989a2caa7f2cfe5163e27b41b583b318e61eac45b86dd08560be45924fe583e2324c4c688910f5e0ec41ac8e689fc720c44094fe18a12203a7efc54d096d3f7605785ba9f8f1a343cb4fad813a026431346439f5a0fb47e386431f3d3f6e18388c09fb318a4559872d15693f5e57385eb15e928f651e8011001a003c47546438c863ecc7eb8a7d152a2b7c18483730f1225ac4608ea10f993f5e7c985c71fab26f44ff8a3b15022bf40f883730f123ea44b54fd397fe25a46764fd187663f0617c89988c87190c7d9cfc115ad0016230800511a5190e3218a7d152a2b841848e631f663a863148ea08c87171c5408a9915fe07c41848e631f9e2ffc492888d0c853f3e3148af70e5a2be27e6c30f1181190e3d587af0d8a0ec4321857106513f1e7e38f9e9f970c244604fc79f0e3f1c5718ad714fa313454a4fc79f0e3f1a7e4c5c715c93f1e2e38b0115ea26f44ff8a3b15022a643de81f113160d647d44fad8fa23eb47cf4fc59f2e050a7e1c7ed10993eb67ca8f871f5a2b8c56b8c4d14f93eb67d68fc18b8e2bd27dfc88113223d527decbe51ea93eee41c881e9f5b171c7d64fb99eaa3ede460898a9f6b0c247d9c781112e27b2290c0350a42124c7d8c00511b53eb67c38b0115020d647d64faf8d8a1eaa7d6c1f1147627fc4de8fa91f57262c7aa4fa9861231cc46083271cd218ac31680d101920eec3f38fa78bb2203a7d2c8c10c522ba27d1ca990bd62a5a7d0caeb0e5a2ba27cfcaab1f3b171c5574f9b95c63e662e38b00989b0fd462689ec9f2f212c59d4f95952a3e4e2e38a989f23) (ReplayFast.packedGroup 6 0x43762ed8160a1b721244074bc9a07a0a645e4888c8fe3436c0f187f0a1b70c2484c83250192051286ac6291b2531263038c489d9b14942c143938c0e31bc6544161872605845538aa514ee0fd486a87bd131e38a44c988011d9a2a7a86cc7ab0dba2a7a86bcaa10e0e2a7286ac5f52193158c54b509b88b612d280cc68919154046054834c8c6718b431587e8877717d42c34161872640440b08a8d1656426c53980cf06120dc43198b2707760c944468be508064322493c895108a224c67180cf0082116c65b89268777033c1b883bb0806406457890d38bea433e7638c92a03307c4585901903c215bc3cb85a1219e1eec868c98d11f215cc2268652a19f1c148668b150e0e2c8c6648b1ca19b3e442508b96a0331a4c3408b23162a1c1c11090190f750eee1b880cf06120c9c4468be516960eec4ea8a53142e100c3de87bb0bf617e478190b68c67033c1b88a53142e0c246fb896b18e60c9c2018632a197077414550b18fda06344268144a1372a341ac8a8d0b6e426c59383f50766432c4f68b0b219a2bc4649898d1316264c4538801214a42c2866c5a50f2e1a4c3408b231f822c52865c88d17ca432664990c78ac62bc284dca53142e1e244b58c7307ea34163198d0682c340441c98d05151e0dac18483ef02c229d47d4c3b3215105861f78a8f21362ca452b89d90b6e0ecc7d48af302c239a40f0909d13da2c3284ed09d21773f9c328509d8d261a045928fc1162d3f562d690ba82c30ecc184888d18e62d2c45288b7069a0e64852842d0856040c0b082f521393ea61d983091faa16943cb8b0d13da22346398b4b116e0d2c4f282211f5143165ff89250c7d426e52b89d9061216dc1b9878912d625d463988a71002426481e83b3064a032484d83ef214a05141cc50c3812e026c12850c1858e0b4412446338f1225a45f287bd0bf217ec3dd896b18e642644538bf503da078c0f880210612176483088171676230438982cd0c6610e41cb83210ae542fe21c88c0a16f418459d50af98be22a27cbc3091426293c7cb888d169622941a68fbb015e0e627cbc30921320c940648f969a7725a44ba8b4b100234ea7cbca13149e3eec7cb889a9f770d347818fbb020d3e5e4538399103a0e5a682d0af06b242bc7cb90b7217e1edc68288b90f5e0ec4310842ca17f42bc85b8d05131a3d5285ec45b0c8942e62d08fc69b13362444650b7a16a07c47aa85f50f5642dc37190bca16f158c57350b5a16a101c85c50b58b6e42d27cbcf97216e2d1285ec56315d542ee34c8796a16f2634682c8911a093e5e5a290af216e17d42fc85fb07ea2634448909903e216dc85d899310020ecc216842b01320be47cb8a030dda283a85dc98d112242644c588a7113a0c242db87ad07620c941cc80c9019e05144268839020e0d3285bc7b91326200485b8407214942e64c98801214942de2db90af0f7242d64c6898b114e264c40090b0a16716b47e350b19122426418483f5076610ac734832507320e5c17782f503c603245ea50af9e9e42b62fa90ab8ac629fa854c0cf1e6a429e63e8324a13f09fc35e4f4f87ea1ef41ab89931002262c453898d11220ecc1fa89a5144616dc73490a51e9e427a852c3b3214706dc2164f4f87760c2414a8f4ea14303f452d509f931a224484c898b114e0c241fa83b307320c94055909d828a426e42785d90fe9426618483bd212f03441924f97932620044c588a7131a224418483f507660e641cb8325085602ac0a282c11f2d4256008800d0075424e2ae8ae0a123156c5704cf599ea25a2821c6530c9e0764821508f909621e413b839b01560512846c6e70ca9422e2a39089808212e2843c67f0ca14216364854b0ea141560f886291b8a1c4c82a50398f1225ac4ba8c73114e200418483f5076640e2841c1f121032dec734507f98d641f60f88644a02340441c9507b8ab62bc283ccb2320d22c5283bcb230e0e2c52807c9931002262c453898d11220c241fa83b3201d404680890758aba2b8a808c55d14fa4044839c5f520e3158c569481d859a207281cc325073210ac79a842d0156058417780d51062207a808c3090b6e0fd41d9836b20221ef21c9d03907263e52837c631167941b638d8672a05b220c4c94393a0720e4c7cd4fe78dc62c7a7eac5a50f2e1a043498b171fa22c927d4cb1705f21a1c5924393a0720e4c82e8fa91fce17bc56a8aff1faa40b2830c5dd0bb2204281ec30920793f563c18fd49fcf3f9c82e4fa9a05e41847aa85ef15aa2bf47d4902ca0d716943cb86810d262bdc57d90698e0e2d12832cce310853ea60f885ef147627fc4de862120ca299c2d2879b06aa3ea420188b71a1141960f88a3b13fe26f41848371019e3ea4193883f111a249c5ff8ac30c5216847e38af69847308c4f65061a0c22b7c831c5c715f941864c78e29131a41842f78ad520c62bd483286810d261a6457b8afb15861c1c833c54d2061419642087970b4a16845338ac3019e18844935063931a22444f65061a0c23134816d02d15e941864c988011316229c4c6889106120fd41d9836b073239a4216839708562f0409d81e303da0264177827710fe172440b505f8b8e2a0282eca8120b7171c53e50598d8a34fa82bc3f506f2312a82ac6411676141c40850538dae01744a050519eaa1e6c4c6899306aa224444e880107ea)) (q (ReplayFast.packedGroup 6 0x78484e5165961a45244f651638d921b2c8b0c8091025457e0df80d4a29331cc45b89e4a25f2f2425845078a96141c3a84d3b877a2a3c594837306120ecc3c4896b18e6341c1f78d3aa18f11fc2c150ab8152041a847c2c5049d403e0ea827693bf224419247f18b5a277a1dec3bd201e1fc42ed8a7c8fe3403c1de84030b961fc4649855b14fd1fc62b787f0a0e7153453d500f877a403c20185db0b9641cc56a505f8ca2195434c8472a01f0ef4894856f0806172c8a487bc9b071c442428d831951163662c858c9feb02747bc4f4f902e07c436ac93f0da92f2661b88dc877b0ef45e48a7d1e9e17bc2fa90ab15013ea61b68fa89e9f3d3c82f4fe5826604d40bd81c097930ef45e485ef225d2f262b783bd07ea1ef44c6898b13262244400915117922a0418483b307ea229c1cc814102760e5c1ab8d9d1cd20c9416481d1052a3fd25e4c56f0b6e1fc61ab900e877b2f240b083bd0fe23f942f785f5218e2bfa81ec68d19151fc618487db0fe245741fa83b306d60be421588b9116e22d444888a717ca0c94734903d07321ef43dd8c5502c6078c0c885ef0e1e27fc51d908ea2bb2b74893c5c715f51fc62db9127131a262c4c988a71002456c3f849f18b5a27c28abc2171f091fc6448830915ba0fd41d9836b214a10ac7348399072e40f417787f0a24f16dc18491271eaa17ec1fa83b306d60be43dd842b0e1e22e445b8891114e40f41928e6907320e5c055816303c62f52893c3f51926158c5764ff78a9a1d621dec3090ade15741de8aff0bde0fd41d9836b0f7a26344c589931122229c4008e69064a40f41cb839922a210ac0f1813b02823fda1dec56f077a449c4c6898b132622444009156a2b70fd4809c3b3202538b67168678a2b318a44295157914e0c241fa83b306d610b421583251cd20e641cb903d037a0bbc0559156a24f0fd489387bca2a717bc65a43bd82c22f241de914d932620048a851338a5a155a1dec3710fb6100c18487bd0f7631542f785fb13fe28ec57d83b322a244cc38788b9102a224442783bd064a03140a24bc982c22f243d187dca0471b6c3274bc997923e3c54583592045452e32a90b5933e1b02831c99f0ca1408e8118bc91f1e2b7c8318bc920463e3c54590b515bd45060c3834ca0472f242b790230bde452c81185ef228244ba811cbc9229a2a2c593915320462c4a8abc1e31fe9454e545898d1122454c1d9836b189a39a458481e122ab19fc3768650a2a71f840b0515187ea453e1d98f34a29b339c5e45141a2822f228a5ca8b22930dac80751478a9a45160b68626a287100c5b75141931a317c7fd513f84e60e5a89ec3b11a5d44ee45685ba97932f247aa5139808212d289bc5030c4d44d627386baa2670c241d98f35073244c645388b6a25f1574540504f808212dc82784b8a25b0ecc1cc4fdf806a00bc7ef89f2a25708843c38b4d1f092f265e491298aba449e2ad8f86a24b1a0c6454d058c5a18ac2848b52903b0c241928399072e03240c8881c97932f247aa85ef13fe28ec5408ad515fa0fd46824bc997923d5281cc6e30f612f262fa8bc921553e5e1ce8399052e0b3485b4bc98bf217ec7cb8371179228cc4fb903915bd41c6284881097930dc45e48fa89f2f17d483885f50b6e3e5c2b18a369f2f17d42fc85fb224a100c1ac8b4507663e5a892c3091ff625a45a584031a0a00c401983529a0b0dcc7fd896b18e63412686c6e30ca90ef618483bd1a193ea61848fa8a247090c3345121808612da88ac2730d792f263db8b4482c305845e4911519bd447e1e087a705320e5a88ed10d1d35190e3878642a2371b4c4bb500d861e403288cc3f521e144565e4911502c1445e2ad8a96a22b176c2ae8a949833088460c511386be29da879c50b0aa943c61dc90df837e10b286eca29001a004400789229793058486e8f6d21ba058486f835921ba05845e490df8b962a02835c98d20a3121c4824bc9a1ba058420185e10b9626f44ff8a3b21e21e2457e9051111a225c5f2898517921ef2828c5cb147627fc4de85e122220c241df838f1cd240f450081e315ea414453390f30f7a262c61788a71dae0e641cb850921bd41462e5905112f62f94649906b15c941462d585cb147627fc4de85e117924142888c5cb221f176c56a488f930225ec62f8be50f12223c3de50f995b21c1c56e50dda1ba43e483a510d831a02bc0a2510b890e396a884c543090612da883c1970be62cea882c2cb04ed440e0b8910196f60c9287cd0dd02c2100c87c855d14f943fe2d5879aa1fb003c48450fb801e257287cc55d20e5437e40b90dea1ef229c1cc50dfa1be21fc03c8276a1eb1e24509507386b2178451989b50b6e0c241df90730f7a26344c58891113a229c1a68399031a177c86f50f38bf217ec18483bf179226044bd8891114a2f941928399072e1eec062881c979317e42fd8309077e1e9c2ef8bc91022205c59d893f21e61eec4c6898b1122229c86f8398a1e70c241df82cd0e1e0e5c36a88a9112228025e4c30917913f8e7f180d4a1e30c241df896b12d231cc4538be50bc20e643de85df0bf6437a877c1cb052a09da876c0a90b0d43ae2a18626a1d316742d58a64998f007c00e8cc70239423e8478b3aa1cf12e451750e5912a211408e50e383c62d4a870c0af0b0d437e184903d064a1fd4055884f0289) (q (ReplayFast.packedGroup 6 0xd34831c1950f790f3e1e79062a56f102c07c834ca56b35cc2c452ad8016002400392ad1419272e4e5802b00521a5c32b48b18fea22c2959c47f167948be2ff922ea56318a46c05231935e100c18785f524614abe4e18bbd138d4ab60058009000e176c2ae8960a557228c1a752a9a43218c446052a78cf6271a952ccfd12254a8e0828586a543183c3e8529f8c5e2de294ecbff12d130fe1108367187e1e1a94dc3ed0bd21f4a852c3f321493bfe2038efea3770dd48dd416b886205ac215529985e63c0c3ac529782e64a560b6842ca527085c033802500520afc10e82290606269c4e3869104d54a4638685f90f714a3e3128432a51b0bcc7818752a373181c8dc528b8e72024a3fcc7f90f4d4a260f983c506454a1e16882a316b54a162048f030f754a0e14386bca50306fc48f527f87f60d2a93ecbff0c7215ca93dc571064d406638d9018a4f31e244ae49cb8db6272a93bc1f11aa335443c3522da45648b40e0527581e606c40965273837e10b445c8c5f1af949c63958729012549be7db8b44a4db2ee445e526b8ce649a633c8727046937e631482211f0a226c44f8c6b187a338c49b863d049e12e433286c505da15046fc52678c5618b43f3492783e2249c193526584da09c416c8302a4c707c422d8bf9064d49867d7863ca4bf314c192525d8b4a496e1c2879aa4b330f492bc2f90491495643a82f924a7088412452518bb626da927ce291a7d286650c8324a49b26043d350d58d2643544e1524b85f22792924c48710aa220468c4d5d819e35746b7524783e20be48f888b9085549162ff8cb4a48704dc099819d0381490636e86baa47f138489984e4a47b1cb43e7523b81261cd44e552398d1a129291bc5db12bd43560058009000e1a1c350869f1226242486a89b2a46b117422a8b52a4670694208523181fa0d34917c8a1110235ba916c19f0fa148ae0d081c0a4531b9c3728070a44f0884317834f02061fb2912c3832447039c19b522187620cea90fc5891c7738ec333521d844203f424380411a32241c4858c3d108e228c127811f08420d4290dc4490a5a12aa90cc48d091e2cf290bc3df07c201c290ac3ef241a0d32909c5e90b0523f606788fd0ae5484622084aaa41f17cc7b8520d9182226a905c0fd14e948261a68b6996d2226a903c3ef157948161d482ad075d480e547920187723f028ffc75123fb2f643c351fb87520eb41708f06a3f3082c3284e5587f60c1c72a8b40a3ef35848facc6b129d47ce1a691d107f2206a8f8c929112247be31f91ed8efe0c8a8f5c7bf1bba35828f4c45b23cf300431e51e584161b9c3728335067205fc03851e38c5a0c2c4294b5183d62d428f0c3cf0da61e9a8efc62d061623026dbc7071b6e1eec31491df12a2365464a834310a5475e01a91d6a3bf1c1c6db87b923bb1b1c8edc61f0ea136de38386290d8e26344c5898f125236546178e29173618f46518c951b6e1e9c8cd82a1039214140b9881710ba2d040fa51d98ac628ea8ebc81123a547560d1810aa3a7148c0cb8b3aa3a30d34167834ea39f11fc2c451cd818a0c3419251cb8d3a012427051c98c92192c28b51c7801e004401c51c58c0632a2841c3732105470e38d8674a383009c015857c9c0f11c470350e7813a025c87351bf8dba2c6a8ded0ef072d46ee0678df710fb21f419251b98e1a120c70c51b7839e07da63dcc7b0b0d3036606897aa36b03243f650e5803e00741238bc121ca26828d9c11f2363211c48551af8d8e1d6a8d6c6c70ea11b5640b86d4a35717542eb8ffc9107220c4c251a9828204ec06a51a785e610aa67dc36d19f546961fa9186a3470aec1f151a1967618cc5ff519f888e14cc2524bf997f215ca8cec397215e1e1a8cdc09d01361d628ccc4050e1e1eea61cc6f71871465e86181f1147d465623e854908af115c2585193806a00c42c451919036463e402804496b32d64407518d88ba1b2483e518b8a0a2d4a8c4d0250f79461e1d9903e9a7727b457a41619a7605842ed85cb152a157454c51858d0e1e728c1c377223146068bd917ca2ff1e8c3ef517d8bc2177c407517b8782418e36787a69b6f32543638db717353e5e1e087a682c334ec5538161154a3e5c3ed8aa120c617bc2fa9179a1922a628bbc7070f7626346ca8e5aa0c729dc1af83f50f7a264c400898f1c5229dc17c8a2713d626a42158431076e0ed40db90630a9a34fc3ac86c50e0a1c3c383870d153e2a7459d86bd1022267c3648a9b0d021942831c3f50f7a264c4008a7705f210c40db842b076a0edc8b8898f1c5226346538a2713d626a454990630eb2152c7bc881122eb201c022821d049d418e51389eb13521c3c386906316763fd454d88110d921d6a8b8c37722d706fc2184f979a762a9c51389eb135229dc551916b152a1e144b5896912ea229c5a58be510023e2c1fa905718aa1eec64985fb22e20c3c1a68fbb015e3e5a8b8c3f5037e45a421883b522e145ce1108f84a2e30bbc85b516f8d961d4a10dc63104361992831c7050e0e2a7c54e86e30d06418c35e516d8886143423a516b9a762a8c53b8aa72252415a8b4c3f521bd459e3418ca09a770ef484e8d3aa2cb176c57151498d3211bc329509d8bb62b8c2ae8f6c9a770ef45478161165634ec3ed8b2507660be48b28a8f0fb62c9417c83b322922a3c1b583b31cd2) (ReplayFast.packedGroup 6 0x6c40e0819b1d220ea459d83b11dfa4182949cdf713460c1c1ab8065004e00941a680f3260a04ba475cdf713460c1c1ab8027004a0fdc77291d1086203cc96f441ba59226ec0058009000e25741ab878912e624744b48c37169637dc4d183070632106c4db88eb047a0e2494992a907ee08741a552a986ae0c1c96489bb0f1225ac639903b12d22d2c972899d132e006c85b5293804e00942f98e9124ea161a81dc3c5207523ae964841b0b5e26dc4dd800b0012001c4ae83570f1225d44008969186e2d2c86a88ef060e269c95483f71dca0d2c215821704524a4c1e489c712be23ac2f48e3ea553269c1ab8307259226ec0058009000e25743c4896b18e6106c4db85af12d22d2c9728975100230dc86a88ef00ce009401492a9069a0d2c0818217261a4c3c0e482270646271c1d883c90d22257c13588eb0bd238fc4b28303081a0e9a475c6910b0611f4475867b081e4a2a987c78912d230dc4ce8997003642dc2f985832432347e2448d1f04554c361e2832325a70a6c21552a9a592106c2d78357060e26ec0058009000e25743c4896b136e25a45a592e5186e26744cb801b07da4bc408192d30b0611f447592a912254c1e41183c504f123ae01580250016002403480070d22137c2ed85c712be23ac983860f0c1a4a2c049930b846219ea983c7d31c7e1cdc2ab52d38f1225d4400896b18e626744cb92d2a5e30d5c18392c913761e244b58c7312d225d44008c37133a265c2c392d3a20e267400d862120c20f1477ecd170645106e96489bb00160024003895d06ae1e244b48b4b25ca30dc6fb89a3060e26744cb85a91366202c1fb930708360004081834f0b0e16242f9848725e2207a20dc78912e624744b88ce312d631cc4ce89970836201c9698b3a883715bc4178efd037a106c06a83249dfb20bc2b7899d0016002400d80071dfa035419283c5102215742a388eb0bd6189a983c0070016002440583f7259226ec4ae83570f1225a45a592e512e6247461b8df713460c644ce8997004e009411e8389260e441c59d8483259649d42c55307863208f41c480070016002440583ed0ade25741ab878912d631cc183882f26164c1c77ec3c71df94c2e003800b00124b244dd895d06ae1e244b48c370b0e17ac984c55d11d54c1e96489bb06ae1e244b58c73000e002c00490d511de37dc4d1830700ca009c01280f3020604b406a81c103360c94957c3b10751202e0058009000e25741ab878912ea20044b48b4b1bee268c183831900ca009c012834d01e64abc405823d071204b4982c1b10382067c981c19b25b14abe1e381bd25c5202e96489bb060e0d5c3c4896916960d34081834b0ade4b9461b899d132e002c004801b000e202c1e2855d11d617ac2e485831022204c241847f1676088c3f6480ba59226ec18383570f1225a45a5834d02064b944ba880112e2338c4b58c731bee26744cb8325101610aa86ad2c9137637dc4d1830706ae26744cb800b0012001c1f783b321aa258495785ab0b5225744d9878925c625ac4b8896912ea06f40db8c7319c62d2c4008e69064a3e141a6842b015208fc405cee501aa20b4419881b10164b4e0219108a55f001c005800921aa48de8e08960a1ab002c0048007246e002c00480071bee268c964930325a64c144e9838512120c640338065071e0f8c1d983ef060e0d5c3ea87ad0f2e1b1486a801905f2266492392aea60b0c640338065071e0f8c1d983ef259226ec6fb89a306ae009c012878925c625a40d88b4b25b604ba981c31900ce01941c783e300160024003930319da274c2ed92c512bd4c0e0058009000e4c0c91b831900ce01941c783e325894c0e1ab83b312d631cc73492c913760fbc4b48b4b1f0a085c972830712ea200461b856f133a265c012800b0012006c00380290b5e10ac176829b1dca08fc85b89a70be609ac2c18691091e244a980c71d0fc54bfe03380650016002400383a907d61f5493c52d986ae002c0048007085a34241d892d8a5fb2cec1e29060a5f70ea497cc7d507d54bde8b08042a5eb216c0fb52f38a46198a945c73725154bc6432822aa5df0ba420b52ed85c6024a975c287081a0eba974c3c907f60c1c1ab898d1326224444e880106460d2c11f92e7879210aa972c30706ae0fe4082834ca1c707b48715097878e425a971c78918ba10b2970c6070906160a96fc1b1025d4b766b98cfc9a130d5c1f78d08a5b715fc18383570016002400380f3021e068c1a681a907de4b661d488ee9a0b26744cb801b0c8a341432052d7808634da96ac5e90f994b4e0138025000e04cc09b92d1833a043a967c68f0f394b0e1fd8beca57f0fac1d44df7800e002400592c312ba37dc4b48c37259e26dc95f85c7258e258a967c00b0012001c2ae88eb0ab637ec4dd52c3800e002400592c3259b4ab44af52cb8be643aa961c0070016002496189632593156c4db800b0012001c2e392c78ac623aa962c7d50f5d4b0e183835700ce01940058009000e15fc07e92bf12c2157447585eb1c2e161c4ed890b0faa228c1a683ed07de1f443e788ef0a7a3dbc30b83af011a4b0614686b50f554afe07e81bf060e0d5c4ce801b019e046c41f883d18e62d2c61b8325069a47442c385890bb217741e291d6a57b1e6c3cb869b070d249e0678926a57708842438eeea57308d433e440b8816))))) (q (q (q (ReplayFast.packedGroup 6 0x33410e87ea80cf01a4013802900ca26ac19c879300ce002c00480071a360fb41f788ef0f9e3a1c3e892710e3a0a340d383ae9a37002c00380091a3637dc4b14d1b8016001c0048d1b122601944d5802700520ce41c089090442024c1c1891f01fa0d4444e90d49a0b002c003800900ca34144d54d1b812601a4013802900ca26ac19c87950e463bf44dd800b000e00241c1891f01fa1e4c78c8d1b21ab22e419d83b121bd346e44e8c591a353c661f68c309dfb002c00380091bef1d8c9664d05861e274e47788eb259901a60038009001601944d58069061e23bc475895f238249424c3c0651356009c014833a91d7009c014880b87b20cea30cc91f01fa0d42034c0651356009c0058009000e00a403483ef11de0cec1ec92cc80d301a4049c06513560d5430c406980ca26ac013800b0012001c0148069113a228c45c89750f12024a034c00b0012001c03488b918be49e4034834b042e0d3403289ab004e002c004800700520ce41c083831212247c11080fd138e258c5d2855b136626dc02088b911c221040058009000e06fc09092ad12be066c00c854d0ae242220cdc7db1901024e4e9833906760e0c1d890df123d01a61a680f300ca26ac013802500160024003802906760ec421681b1025e4a02032c09313b60fec03280690336264c400929283374b244dd809319ba276a034d2c91376024c20d89da80cb4b244dd809313b617d41fd8df713460c1c1ab899d132e009c012801b101623ac67689d30b5616b44db89b300ca226c450889d18e6220445c898d252e161c97085d9261a1f040798105102204b459d81b1183501961838df71346202c04989db00d20fec1ab8065004e00941a680f3025a06c40e0819b130e264c40092d8930f019440580271bee268c0128307259226ec1ab809313b60fec1a680f3025a07040cd81b102060d2c97288eb19da274c2d689b300d217d44ce89970016002400d800718a21f044778f0307524b641d888b91122316419192e10b06072495948eb80d2024c4ed83fb1bee268c183835700ca009c012896912ea2d2c400834d01e604b40d893030381202e96489bb0126276c1ab800b0012001c405895d0f12261c4b4480b90164b244dd809313b617d41fd8df713460c1c1ab802b0016002400380290b5616b41c28795136e26cc48488eb069a0d2c0818221138e194c4e1845b03e219d438287c1131a264c494889110024a5c81d8d0491d7228444e8881131a33f42c187c1138e11f4382867a90174b244dd809313b60fec1838357042e0d2c20dc89d04cb263466e40698126276c1fd8df713460c1c1ab8027004a002c004800711d602340d4819f025a01a410b823506960e144518f1912b901a6475819f1bee268c0128027035204b404692c91376024c4ed83fb0bea0c1c1ab806700160024003806906020e14132895d0f1225a45f28b4b186e1f041a585830e0a198423e92a680d323ac0cf8df71346009401381a9025e04b40c1808f259226ec04989db07f617d41838357133a265c00580090036001c20d89b3101616ac1c28793136e242403487050f822634448889d18b240ec84b834b25c2176410e8b5a91d74b240498df7134601940138025000e0704087841725de04bc096809105b60b9420d880b0f2601a620d80691365202e4d9809313b60fec964880a88374b244dd809313b617d41fd8df713460c1c1ab8319004a002c0048007005216b44ae83890f1209ac4b4869117ca2d2c61b89130f820d2c330858280d3024c4ed83fb259237dc4d1800b00d212b425285550836269c1c2880b901616ba20dc09313b60fec96489bb0632002c0048007047a0e243ca867b0ef6244c00c848722ed024e96489bb1bee268c18c8027004a002c004800721aa23bc20d88eb1dfa227c4508e29110248b4206840f0126043c097812d0b5a0e143c987951366242411a92370f9a17a429c8cfd254d48de0058009000e1c149389067003148b691b8319000e002c00490d511de106c4758df71346009c012923b025e48b4096523ba46e3bf44518975000e002c00490d511de4b241ab83191e86068c97f87d0a45b019c03287930f9e1f4491681a7257d48de77e88a111020c64003800b00124354477841b11d64b244dd8df71346009c012810f025e04b42d6879313661f3c3e8928b0bd24a9277ec319000e002c00490d511de106c47592c9137637dc4d18357004e00949728efd025e04b42d585ad0f261e541c289b71366242491b87af12be0f2491d87cf0fa20ea41d3853d034e4bb291dc307133a265c015801b005248ea91bc319000e002c00490d511de106c47580271bee268c0128efd025a04bc2d68385121226cc2d589b70f2a1e4c96489bb25ca0c1c1ab899d132e019c032802b003600a41d883eb246e48ee1f6840d081e0d341a580930206087428c8b3b0ca6270c3198d92a46f1f3c3e8853d247648b60338009011a069c96083ae9dfb106c00392c913760c640338065021e3d0c0d492db25f21f42475c06700ca07040cf819b25f648b220dc0070016002420d9237000e002c004895d06ae1e244b48b4b12ea200420d929311d64bc496489bb000e002c00490d511de25741ab878912d22d2c4ba880108364a4c1f688eb25ca25cc48e8c3712d631cc6fb89a3060e26744cb8065004e009400d80f3025e) (ReplayFast.packedGroup 6 0x1c6ef895d11922d1c1f09237238148c6396867ca3831e340038969169625c4714896b18d61b8c48686dd0032377c4ae88c9168e057c362802d118e22cc91891ff0ea63584842854505e60bdc4078817238221744b791f2a46f0d541bd833701c6247a5f5c3fb17d548c60038ddf12ba1b7400c86e3121a23245a386c5000e0d8c3c38975100225cc422896b18d61c141f0803b007a00b446388b30cfa244c5cd870903c20cec06180e301d2247c4b081bf1a2e1c2c08d80f9216d48b63828707142a244a8e0c00706c61e1c4b88e2902be00e401b802d116647fc3a98d610a9a0bdc484893d1fea03e4082891f12c60dfc07185a30265377e00388c9168e0f849628ddea2ef0cdc19d83810421377e003803b11922d1c1f086dd00321ba437586e30d8a021c044803712aa105c18183fb22ee0cdc19a81770422310c13788ef0d1e1a94489893d0e0e15346ef5177800e0f8400c803d006e022c1c18381123e242410882f9067603a423c87af0f26155c26e9171127a493c45d51098c120ffc3e050d588ba11545a84f198c5237dc6e58efd1e313f862c485230b0d372e5cd89771b953c668238b3b04920a7c4084efd843e43043324df783de372e0f28b529a3715cc0f88d0508aa0c9c195877f061a05cc31f87ed054a204a682c1eb06160c9a65bc0fd0235261e067898697fb1cc494149db8fae1f3a4c3c45b17fa261a4e9c3c503e60caa4e7c487139717ac2c149c381f618042c349bb85ea07bc12449b787660c2473d49ab8c0a1ef24d3c71d0f9d268e1e880cb065526763038ca8932f36dc00c498783e2498c3bf8b9c91d71144315864091130bb421546778bfe161a30cc3ff16b509162ff87bc83a71f5c3e8418b8bd6161a066c7330c1a1f4a049c18903161ef2033c2db060501963e987650fa100ae17c83c91d5500a621580278f4e009661788b6803716f427d4009859e0022005c1d303920c8a004c2c30855001e4c389cf004a270c00389cb134d001e0058007001200ac48980651356009c014833b07620334033895d012626744cb801b0f1a25c44b48975126e2d2c400842b085a0bd4177822106961dfc1a886670cca061c475852502da32da015c0251386261c4e7802b005219fc32940699b0a1622012c00b0012001c033895d130e273c066809300ca26ac01280290f1225a44ba8b4b1002274c215842d05da091449e8069137619dc351888904e2085c1bf86188cef024c066800b0012001c033895d0f1225d440089d3085a10ac33b829f133a006c0de89a30a12204a4d1c00b0012001c033895d01261e244b58bf512d22d2c61b80cd12ea20044e9842d0cee10ac14f8245127a268c03489bb12120bbc4ed89b7037a34144b88c3d00ca265c00d88091062011406985730c76115412682190fd934164ce8997003603f40d98d6f0b12148c65bc81b1fc101a6034800b0012001c2d19280934703340058009000e01a40498313069a03d408189a30b46258a4e3c313118119de00580070012091449e8093019a019c4ae80690f1225d440089d308560bb44c389cf11d6085c44489090442271c34489470e363c3c33b895f09821b743bb49db80ce01a403289ab004e00a42d48dca9113009401486a304d5091604980cd00160024003806712ba1e244ba880113a610ac4b58c6b130e091447582c3196e276c22c86450c7a072411f862904560bec4328888996f002c004800700ce25744e9824511d6085c04980cd0f1225d4400842b05da25ac6358987139e0094014829b05ea2e6c4d389c70d1609aa4edc093019a002c004800700ce25743c489751002274c215824511d60b0c216897119c625ac6358987133a006c0b68811110e276c17d89b7047e42f2475c00b0012001c033895d01261e244b48b4b019a01944d58f8511de3c3c475424580160024003806712ba024c066878912ea20044e9842d085625a45a5897119c625ac6358065133a265c00d829f02da1424409880f10b632dc1a8834b030e1dfc18983110fda114432081f5048a0bbc25c84b50a36206a65bc99d0a12006c04980cd00160024003806712ba1e244ba880113a610ac14f842d02da2044443897119c6261c16189db05f626dc121845b196d23ae475895e93b706f416181b7130e26744cb801b101e204440d888705f6090c2ad91091375274e03289ab004e00a491049b381522d4a4d7c45b0ae5261e0058009000e019c4ae80cd012601944d58027004a00a4596896912ea2d2c4008987076210ac21682ed05f206c40df89a713460dfc096826701e6085c1a840cd8016001c0048065019a26aa3f5c74f0865019e03289ab001600240038067019b0fbc4e94067801600240038067003201944d5802700520ce41c1891f0702242419d83b100d2024c06689630ab616844db89b3037e01042a6842d1172210447081210ae212e2066c00b0012001c03289ab004e00a419c83811212019c00c82f90706247c19d83b1012603f468289950699019e0058007001201944d5802700520ce41c1891f0676024c03389db255a257c1ec80cd246226ea066c0651356009c014833b000e002400592ad12be0f644d7830f07f60ce41c1891f070224241d88069012626744cb855b0b4226dc4d981bf008245a445c88b7116a210444e88a717ca047c0908f8508160e6462a87bd01ea)) (q (ReplayFast.packedGroup 6 0xfec04a899b02220e149a685ad1462153422d93d9122a253446e93d70c4e12e421380430d96418440353d98bea2f9461b87c119fa160c3828a4508fa1a3c33953d78a9a17d44ee8095122a253445a88dd252e189c2ec84b9096206dc0218483100a4edc40d870f0eb14f469e88a310a9a156c51c93d7144216ac1c2934ca7af17d41fd93d5837e31149e9c9150c4d4f461fd80a5013e020c04080850b4e315c35290dd09c61e741ab830708fa0e1451093cd279f156c51c53cd8bea2dbc6c28f70a7971b145ba53c981860c940738a28a78f0f246b553c585a22cea9e1c5ff19f94f0604280630aba15842af84fb172a23229dfc5d70baa2042232c46908c94ef63de93bb8326161a05bc0a1013e017c09b8135016e03c26f7c0a1013e0e0c6f78134a7730d8c1a853b793ba02544cd92bf85e64afa9dacdf50cf94ece36782f70ea54ec610b92eca75f1b1435d4e519ca229026ddc0a501461c8c6dd53ad8d021e629d4d3a921b9433e1fa90cea757105c0ee83aea7530d8406783c9060e2da49cb4d9180c61c145248d910d7a13e44cf905e9e3b1c3c78e53a787961b3c7874ecd8a4e3b32624cc3717ca31229d2c20506754e8e1fe87130f75308602083771841325e2268c969a4b18ac3168d250ae54e8622d8cff135e1e9c322862b0c5a178c1508d24a7071ee43828a490d7a13e49c1539f83c209329cec3b90f4d4e6e2b380ed06754e661e5842a8a3b14742938750a72f0fec5b7539585161b0a9c9c04702414e4617c8dcd9b9a10aa9c7c2f908654e366b2923ca717020c04080850d1e4b343398d65042e11f477790dca713112c27d856b11914e1e0678a20a70b0f64697538385122322213c4271a7d4e0622d936e8fd71fac313537f917e29629bec0f9036a047a9bdc5c714794de61bd90dea6ef1b2c8305375853e10aa9b9c6c50e961ec41d8842aa6e3085c135536f8f0a2df4320536d82ae0eb29b5c3bf0649208e3638a4c84f3277404a899b1026203c3f68877061609e441153698f0a29429b3d2dd0f0923c6478854ea6cb172c51e5363900240da9b0cc3713954d7e3d58a54a6bb0ec4195535b8fb64d5a9acc7d526ad47d62a6845b0ea247d431e53578bb629526f5c0a5014637aa73dc3591cf54d56460889b16dd4d4e7db8244a6a329549a7c5db146902fe05f810ea69b028404f808126814d2e524847d20d94d262b088c8a68f102438787c0988f2f9462342d588121c3c178821d05a94d1610b8678a68717d42bf8d8d0142027c040835506d228849a0c135026e02dc087533f986e33f299ec6410efe0c9a99dc4e32422139299cc4ab088e1aea988c68526214cde1ec83a693cb0fbc18789e522620e5a99ac2890d814cb619c833502fe4cb2999c33526630f541eb8070a65f0ce419a86510ca605fc28a932d857601c2995c7f712954ca62fa87b90b0614942495327881a1cd43e953258d1e2fca991c3810706012a990c2f90f0e2f643a94fc58b76063c0b38fc4a63f1ebc3d583dd0de93a267448b46a63b24a444891ed0c814c6e3459319846219d298bc62125c54c563dd8c5501260b1c59d531399062aea988c68b0e054c3e01180210c894c164e383110fd94c0e31b91eca5ff100c5a2834b0e0a31d297dc0e101d2056a97cc5610abe247a978ca21001e0044006891ea5630c1c95852ed860e0d5c1a5521b89ca486c27040ef817603ba96fcaed20262ab296dc93106960d3411080fd14d54b6653b8a9d15423f04548493195d245cc556401b842e1a6c520868f148a1a9451886a1149a24c4350806100c61a6c37f87030d1e020c0428e630476005c0ee801b0d8524c636286290e0a24c433252cd8146027c135879504cd4b261bd81bf0f0e25d440092c19ab210b295fc2f716b54ace21b8582a42f020c04080850aba160c2f58a3ca3171e344ba8801037e345c4b48c370ade277404a80830102266c0428437242e15842af855d119228f40e385eb21da05c48c55217886e1e344b98845037e27744cd811b024203dc257850508be232c46987e7101a079402352138d8a1d2c6b1c7b1076210ca68ec63506aa0c64051809f1a3a358c52286290f0a2f744b58971042e31ac49b826b0cc607844b3870517361b1435e8a489ac70d543c38969169630dc524872d191619d451c8217060e0d2c1f692130fa5347623e8d1d148a292439686729a3b027c052847d09be113431a83550146018c314878512d625c44ba8c6b126e200431e86410d8a0784524826b1ac6085c52686650e0a1d2c59a84790f6216a41d88d1d1441001e0039216a38f001c8e34c39800e30e2914c0072451479600391e4a12b001c84a4f6b800e3daa7b1c0071ec53dee0038f7a8113001c0444f49800e3d227b0c0071ec1021e00380868073001c01c408b800e022a01dc007007500f6003803c942b001c50a46f1800e1bc2752c0071d493c2e0038f0a9d17001c74546f5800e1bd25ccc00717312d960038b6480e3001c0384b5d800e2d725a3c007168d2d7e0038b5ea55b33b44b483070d222914954c62917fd4a9e04a899b254b033c0df89d3024241844038046a5271a44522528b8a2a11d2940c5ff0f7149e62d4812ea4e7143427d527185660c0a931c37b24e549460bc8158a49f17bc71b523b99ce257291bc2ab051548b6003922ca3830d741838c129bbf) (q (ReplayFast.packedGroup 6 0x247440086270bd222bc3628a490e5a1f4c1f692c09b774dec51a48af9a4a29342a681bf06f61e344b9891d0c4e17a44ba880112d22d2c4b88e29198a296408b87a31b7a277404a87510eb6147438282f305ee1f4c1f6842d02e63e141a892ed07a603e445741179a4a293452a86c70a9a0d843c489711c5247fc3ad82c71a4a2934363854d1b7a196466283610f1225ac4b8896912e631ac5fa8c2f19c62d2c61b8845123a380c08b834f0efe4e8431e8dbb1469380e25b852526fa4fd26ddc4af1bad34966628a590e4636ec5288d250fae29541bd878d12d625a46358bf5185e30dc8458a250d1619cc701847d1bae4e8451a540b87961e9a845cd25198a29646dd8a5106f61e344b9884512e230f40df87d714aa36f402089bb023e048412680a903e2176c04a899b0bbe17843fa883301ad34966628a591b7629443918dbd014a028c3bd87790d161b14512837d00822f6c3c5896b12e22fd461e8ce3049a07bca058a3519fe116c8458d24a817331452c8081010a156c2ae86170f9936ee3ec8dba9b7b0d84a058a31042e503433e867508fa36f43458687144a294410c821d00821e2c4b8897319c6211425b84b50a861144824921793ba02544cd80f901ea2cf26ebc55b242e28e26deca49281628c4526854d042e503433e847d06c236f4528878712e2338c258845b146a02146eb86c50d76111c2ad84a4a82318b40e4863ea7eb277404a932a9baf3314a058a31149a15346eb891912a236f45288217281a19f423e83610f0e25c467191ff05a222e4258845927e9045e4ee809501f2045c313851d26574cac38c53f58eb6296432c8095133606fc17b86270bd214743e9871907da250c9fa842c9b7b29346eb895128165034a088cc514b21b146de8d2314a9504610b86750d1e28947ff8a309baf502c518854d042e503433e847d0cea0d844708c5f096e1e1c0208dd714a150366628df514b14ed666293b514b1502ea058cc514b2085c07e940ca817331452c8361042e502c528878712d230dc9da940f88fa12742c48a38a81b28e424e93b4a817331452c868d1bea19d2678c72319e150262ee880e859f1c4c3dd82cf27e1501e2a2870d23fd50164b5862918d618f2a01c57d0abe11d2a00cec519253c7e1838f1ea7ff365c3e053fd89c6110423c53fb80820ddc0df82f90a9a189c48c891b194e23847148251211218ec69f53f9853e0a9421953f7853a0bea875c5f921d54fd60b98810a7e7201c02253f18c5219929f5c21503bd4f762f787b89b7b1b1c52686871c05363e0ec8210998b3314512835f1b1e37bc5228dbd17d62942702c6cb101d37be1fd86290442394c3324dbda7ca38145268d8f198a28941fd82f91b7a22ec45a8e2917ca1d643e0854d0bea28c46d78a389b7b331451282f91b1e4f941af83fb08560ec43d886c527d522be4578b3a9b1f4f946628a2506be4f744c68c5f0f0e29446c78dbd1489363e3838a4d0fb6363a6ded3e5198a28941af93dd131a317c3c38a51132620044c78e2918b21c141fd89dd133636f452682f90e1e4dcc8b8816b086210ac72e8d3f144206dc3118ff514620f146d785ad145237bc51c53dd8106020404293dca7df1b743d853dda2a633749ee53ed8c4a10c29f5cf2b1ac14f9652a93e38102020c04285cb147a176c2ae8a349bc30d7c0f88307079237845a0534d8c524d2e1108934998b02940518083010202146628a4d26961c149f18a510d421dec3bb87db0d8a29549a68a2907024f942e593e9947a4f9e2b5856911914d361fd934d13022d029f2c0a3013e09c40ec826ea7c70d8c3c4896917ca33740408083010a0d8c3c4896917ca454c9ee53e18ac628e2253c447094d4d2e9a58e4714a14d2e1fd934b0f754ede3ed935b8dba1eaa9a5ccc5149a1a841fd80a3013e020c4c693e1269a28a41c0827104de07f411d935b269628e29a6c89d269a4edc9e78a34a7c3020c04080850bea17bc9eed3dd14714f7e2ad8a34a76f028c04f8357060e4bb45b7821714420e14137534b98b21a849a58582a6b71a842ad8a35269a28a49ad8c0ea69b227444880a3013e0d5c18392ed042e09ac13781e1070a369c5104cc5847a0fec4ee809513364d3452883630f0e25ac4b4897312ea31ac5f28b4b123a20045dd93b7037e33142168431053a0bcc40d881f1676215c432886f0e0e1d2c4b7834d24fe03d411586330392354a9dbca5106c61e1c4b48be507f64edc51a8cdd279d4ede528878712d230dc5f2856f276e28e42fa93430b061f042d7847d0e0a1c1c6818a44a76f1e1c4b48be5047a15fc9db8a310f761c143838a4527a31a446454cc587f617ec0db8cc4a76f1e1c4b48be5177625c4671896b18d6153422d84b90962010c402880711aa4edc5f68494a76f02544cd862b11d633fc1519060a69b1d1c3da80a30142027c0418061010a4f4451a934d276e28841c285a5026e02dc20e8bf318ae1f7c3478a31148a1d0c383862923ea1b1452486bd0f620ccc1ec90cb04cd4ede9a693d1146a020c0408085276e17bc9eec56314794ede1b081bf047a0fec04a899b196a26344c889931252227448e88010bba189c21684310a96151414e874f276e204c95b885b12dd4f6e1fd890b18b2200448c898d19894d3651c85f5269a28849eccd6f27af3164132534da7a228d451c85f5047a) (ReplayFast.packedGroup 6 0x1e1c4b88e290ea21c149e083e29a4333a451a8cc514b21eac36280eb1442028404f837f01ce04dc096859f01e628e469881e10f0a354c4b48629186e161c5228df525a933a667481b5149a331452c86350f561b146908a2900c2018c37f87af0106020467f8629271a2912690c45b0a9a0d743c3896b12e231ac5fa8ce3097222be22d80eb13ba266c67f907d135e18b431582c58086032477340eb81d64f9208bccc514b21b1c6f58a4c81d722bc075892f10021ebc1d88361037e10b408b83d91ba9045e4578cc514b203ac4978801037e1ebc1b083b1085a0fb43e885e908660b1444b80830102021486e8dd301d624bc44b91cd124a30dc08b8a4513ba02544cd81eb060e0fe419280cf146a156c51c92191ee122be0758b7112e2331452c93e50faa4da23f5c3ef21e1129e247920e81d7129c0758a5501060204042855d26c919ae2168433058a0bea075c0eb036a2932253c0eb149a331452c8dc926a106d66628dc914b103ae9f28cc514b206d452887d50f56129c3628117148a18a40888cc514b2020c040808521ba37145cd863d144a078400d866b0c6a028c04f805f00c609ac96686a51462116c51a94030ac203aa335c44d022e291431480a5013e020c04282170476096c00b87971a4228e425580fd09be487c2438a308037028c04f87990036099a253c1bf198a29643ea87ab0f5e0d841d886c5010602041ec8a2d1aca0c3c1f787cf085a1c1445c88bb113a38a45b78d610ea228e4512854d07023af451841b586f6045c522878512ea20044b889370c5206d425381bf0cd6198c3f586c50f620ec41ec8dd508591fae08b8a450c522e6c3f5863c8cd706d408b8a450f0a25d44008969186e18a40df9213173618f43f58dd6894f1e144ba88010106020404290dd094e19ac0df92128cd70214041808121ba129c0da8117148a1e144b48c3712e224dc3148b9b0c7a19ac33387eba3164f3a335c117148a19846eb44a7836a15bc08b8a450f0a25cc4228971126e38a431489dd012a266c9f88663210a129c5cd863d0ea21d4ca0881f3086e15342a282c308be232c46987e71036017407f81b8894f045c522878512e238a484289370c52198c9f88975100225cc48e8845012a266c36286cb0f620ec40df87eb00123cd48eb8349037106d60418081010a28d425387050cd643740da86c5115d06d608b8a450f0a25c449b93f11c5218a467f87510ea6151416181b4915f1e144b58c7317ea35640678d0b0c760caa335c117148a1e144b88e29094e1c1484289370c52198c9f88a3512ea20044b9891d012a266c18c866b0d8a1b2c3d883b1037e1fac00492c90bba475a335c117148a1e144b889370c52198c23e93f1146a38a43c18111014a027c5cd8cff0c7a1d443a994111462113422a8545053608fc0fa84dd10ae16cc46a857f0921129e51a8117148a1e144ba88010f06331452c86290222029404f805f094e19ac51488af1b7a2e6c31e81e1089a13742d98a491cb24e6c1d887a90f9e0fb486f4e598106018404280630f621af435d83d90516005c8454dbd8d8a1ec41ec8a2d07de4b22457c117148a1e144b88ce30f0618d43a386290146027c041806114621a9c67f8b9d0a9a116c52486c503c2422435e87b1144a0f64865826a8cd728d43c2896b17ea033c33589af146119ae08b8a450f0a25ac6398a35094e25cc42284ad0cd63714953466b895a28d408b878512e621144b58c730f0618d43a380a5013e1b1452486bb07ce137c354823d254d129e51a8117149209e433584a6836b045c5228785019e25cc42289dd012a266c6e28b9b03e6418485b8807036a4e4a253ca450c52021451884a7275e33fa335ccc514b2020c040808500c6125c2b185670b2e13ec46487d3172a104213cc085089212aa08bc111022e28c44578279145236f45288e590d2228941be878712d230dc3359359093a28e407e940ea6b319f4041838d046a004c0ec8e8aa583159c2b288c88cd719b433593b49cb336f445781171462331452c81110c6a37d472c4dbd998a29646fa88af022e28c43468279145236f46628a590c6a029404f80630ce6126423c84e525820d8434686730cea36bc51c8111010608d407e801303b2503c745890b0f26228c3e783ed06a14b066628a59115e28d408b8a3104f228a4346838126b21e6213cc117146236f46628a5914921cb413c8a511b5e1a3451c867306c203f4183834f1b0a503a13cccc514b2292439688af146a033c08b8a311b7a044431a878306ea39643488689144a29340f8878712d625c44ba8c6b18e630f48c6933d0656369c1248455053a1dfc184830d05e2177413c4e59814a027c0318673191612642d9847909c9380e9fe84e4915f22bc5244d25860e0d3a457ccc514b21cb40418081010a156c9e0855d0c2e396208bcdbd0c6a331452c806100c612b46928a4d022e29444578a250d1e380c3818a49010a018c39686bb0ce6111c252908b8ac613ea701c11714a236f46928a4d115e28943478635198a296403080630faa1ebc3cb87990f561bfc396923d0f9a19d433985e90b26094c9c58a38915f06fc2a6809513360ddc02082f927f6093c4398c3d194e21145dc88bb12a2048484484b7137e45c43ad875902de116415282d323ad045e6628a59022e3494526854d037e0dec3c6897312ea)))) (q (q (ReplayFast.packedGroup 6 0xd3c84484b705e2078c21b8485242d02566178b40803706d46628a5900361f549f2401b810a020c040809521ba006c52a8117036a03ac51080bf10461e6c86f8355060e030c1e48a189047006c9a840bf836a03ac51085ab269d025600d8a55036a03ac5108df1269d006e6628a591b9206d46628a590f5e0ec408b80eb1442020c0408085149a006c86e80951ad222bc2ae855b0f36185c1aa83850fa228941f69246812b02140418081149a006c86e8cc514b21ebc1d88117017e28940f8809506aa47c445c8951272102560da80eb1442028404f8081012902fe0da80eb1442028404f8081070a02563cd812d0b4a02fa00dc1b5022e03ac510809513360e0c6f8841d146a16b4518845b0a9a006c19c81e1217a24b46358bb9129e12e472e8d3f0bb2177402182f722c1006e0da80eb1442331452c841d0b5a28c42a68df1146a116c1c187ab0f5e045c06183330ae6006c47d8a251c52397208bc6c51046045c9af4823836a331452c87d50fb2208c52a48af8aee35a20dac8af27ca18d403088b112ce0fb41f78a2d036a28a41ec9337066a16560ed8210836b331452c81b527ca259c1f78a2d07da1f5c52688b1144a0be45288363115e1e144b88c3d12d631cc0758a210142027c040830703e209248e083271492085c11083b10186291409681370e5a19f47218595021d259e6628a59036a4f9452883630f0a25d440087d7149a22c451282f908560ec421889711c521ec436286251cb922c69f28a5106c622bc3c28969169625ac6358d1d145a22c410b896706964bb46a28a2903c20f6419a49679a3a28b445793e507da259c51483d91ae20cd24b3ccc514b206d49f283f907ee22c410b8a5106c622bc3c28969169625c4714896b18e61f5c52680eb14422774050809f012a266c183834f01e604b406189d3064a0ec41e384191ef23bea458cd1d145a22bc528878512d631ac31a80a3013e020c040808504ce07846a288b107da35c486e89671dc247026b8c8af27ca020402f83d903fa310c19b80b927ce056a6a2d3e50efe0c1c31f9385145122c604f80a3115e099c0f0826f1a3a28b49f28a5106c61e144b48b4b12d631cc5fa8c6b01d62884050834d01e604b4061832714520f6407388b09a3b4f945288363115e1e144b48b4b12d631cc5fa8c6b01d6288405180a1013e0fbc187834b069a085c079826f04ce04b40f080c31a0e28a4073833311631ec451a86c5135e2e6c9498a30915f29446628a59036a4f943c28975100225a45a5896b18e61f5c52680eb1442028c050809f010602040428355116228b418783ef06960d3410b80f31a8a28941bf90dd1a0e0ecc68481e103d60c9400481bd04d6030c054812f1ae234744578a309ae306d46628a5927ca1f5c0758a210c6a28d406a85a9105a1a9c4308659045535161aa8975100225c471489dd012a266c92582f9043a0ec41da83b71a221ec47bc8e5e91630e3c1aa8a51198a29640da93e50f0a25d44008971187a38a43eb8a4d01d628844ee80951a8a28a41bf83d9144a1ec417c86c50eb61d4c69f851f0a96344445893f5103608844028045049d22c66628a59036a4f943eb8a4d05f225d44008971187a1e8c04a899b07ee0874215816b13760f4e45883d29a8b0d54528878512d631cc5fa89690c6a0c641838389047a35c451a90971a8a22bc5188dd70d2229146de8dea98ff31fc26e4dbd8c520c1c6628a59036a4f94528878512d631cc84b8969169625c449b8bf50fae29340758a2113ba028404f809513361b243658dbd1026203c06180c9025e03cc1a791f3044e1c243f6848b8916198a6ebc0a5013e018c70148af92e2338c4b58bf518d606d46628a5927ca1f5c52680eb012a266c22d854d097222bc8b180429a8b0c1c6628a59036a4f94528878512d631cc1aa909706320e2411e897119c62fd44b487d7149a03ac04a899b1b7a375c36486cb1022201c0218d1d1a8a28c268eccc514b24f9452892ad1a3935c66628a59036a4f9418c8389047a0c1c1aa8a510f0a25a45a5897119c638a44b58c730fae29340758a2113ba02546b883b123824f2486f8a490b3e16a451c8a3125ca153494c908b0c7612c425c84831d46010a86fc0a1013e020472c812ea1174f944b88e29198a29640da87d7149a03ac51085a9146215343a88705278135c603081b5198a29649f287d700c618d43d886ff1ae21f1c9e04d718aba35c41d44ee7877e1e9c4c08df598be33b2698c2890d7906d60da93e499d3039c19d41b594a233a45188085010602040da90dd06ba03ac51080a1013e0c1c3c3896b18e634c46fa8a3524f239662b0855b021d37d60428083010243741ae878712d631cc18390971bea1ecc1d891c1064a375c31b88c09beb0c1c3c3896b18e6425c5fa89690d8a37ae6de8dd798d603244ee8095133617642b886450c7a07cc0f5862b16a536f693e83269a630214041808121ba0d74061925e836b06d452687af07620f645168d31144a0d8c0758a2106fe28b4051809f0f0e25a45a58dbd0666099c6eac2171afd36f605080eb14420dfc76a80f31a870fbc6a14d318f0a25d4400924a99d329440da8a4d0a9a1eac3628ce9144a0de48fe8e5c9a4331ac63991ee99d318d452887af00c206d403187ab0dfe1b14526854d0106020402f808519d228d469090dd06ba) (ReplayFast.packedGroup 6 0x224444e88c9064e369c1d880c3144216b409787af01e61f54727834c8147006c5208e1f149a0be404280830102017c86e830706ae088451482491a4621ac52c8b4b24fd018e6398e6880bf018c528805f1bd6017c1aa80bf1462006c52080a3013e082c34e827080c736f4512835f00bd01862018f8480bf1e544c68c5f145a006c52080bf1462018402f80631b5229445df80a51e6e16841c18797258208143288b87273502966d48a511ef202fc5188795131a317c51680a5013e28e413c93e309c629542d68e509ef3006c52080bf146236bc51c912327c61fc452a8e51a11628826d4cc0b0f2928b605f8a310036290434c8da88f2b1e547288a348f2b4f8c52a90df003629043ca8f7914a21e244b48b4b12d62fd49f18a5521be006c520808301020184042844d0ae6171c0618a3d27ce0814328833b13360f64516828f07de455c0ef50df9ef2294400d8a41017e28c434e86950f1a28945268975100228a43d883b107b2492c5164f798036290405f8a31177e28d47bc8a3922461fc486f8a20a24728e41c18a210036290405f8a31177e28d486fd3572117006c52080830102387c526908b14b21f543d783b107b2359451687d107de17a4630508b81fa06fc2fa93db07753de600d8a41017e28c434c8083010202142d0879727ca158c3ea8a3d22a62962728c01b148202fc518846f1452394432a4b87970e266c3d487009cb7004c1028e8a9ba70f2446440bf817e4f92464c3571ba502fe4648b8726fe006c52088c91c3e29445c380bf095a018c3c2896917ca396c3d883d9145a0fd46498efb1471396e00d8a411192387c528878512d22d2c0418081010a437472d86970cfe289452283fb04424bb277dc4450ab611ca72dc01b1482232470f8a51170e19444eec1e113b9388e6ac832293bb3b843d848c98036290471188c9145212b49f287ab0fc2396c34086510ab6277272dce2311922964526854d017e1134522855b1472390e2fa848709622f3e5b088dc919328a45e78a511a4629549a78a29179e2944691801b1482292405f806100be021403184690aba158427d88c9266a0fa472d4e23817e12b4031844508e52f3e05f84ad00c6390c00b8473145229247118a45149a153405f844d179d396e0418081010a157451e87b10b962952721c0bf095a018c222934908e52f3e2ad8a39090e2f3c3c24e23817e12b404280630e5a2cd435d84730aba13ea6f8ca290ca1090e12183509b7707848e04d698b221e5a4eec0850ac2157c25288c903b219e205fc0bf128b006c52087959452193a05fc01b148202fc51c894514a21a4c34d8681149a289452284870f2a28a432a820513ba160c243854d01060204042890719c612dc0208a211be24f9c6dd49dd8106020404285eb27d11e564a28a51017e28e400d8a4113ba006c520869b144a1a0452284870c92267c3ca8b9f14921af43828e5a8f2b006c5208681148a121c3498a4d0d362894042808301021924030820f0026267c2a680a1013e017c46e84b7008228846b489391102160c2c485eb01e628f42ae80f1025a1e540974d69890e153446e84b7129a292435e870522461d624a2c0bf147212b400d8a410106020403080850f0625143428a251ad219245248e4314b217d49a185af1ca243741078ffb077a004c4b48a2d17ca4cd49c18e229ca3006c52082050ac2157c4644e43810a018c39686bd0d76076c9c44d79889613ea6b4c01b13ba2902514c99b1491251600d8a41128a277652486551337006c52086e327c925164a2801b14821e0c25686af041629240f080850106020486e91c10762266c1e48a549337006c81c8a40928b02fc51c8a45090e006c52087470d2e2e1c5128367145219540f0878d044227744cd897112d230f449b8b4b186e199c334877f0c623b348608717244e2512514c5f525ba1e32178c58b175a324a05fc01b148202fc52686930d2e29445128367017e29341788a29003629045c38d6885e302fc17893de970f006c72842f180362904526869314a219fc522878b12d22d2c34b8a2504420c1c1a583ed24fe29645c387cf0ece15bc52680a501461de43e987d70c16444452a40bf80362904030854d05e2294434d8a25017e25446bc82f91cba1d64362870516ca195452481db0d7930ce0208c331b4d35e6512854d1af1380e38590b69af3006c5208e5d0d8a35a67018654817f0bc4528801b14821a6c512835f05e2294400d8a410d361a042ad80bf1b2a227465388f90ab628d400d8a410d3628946b48a21008235e26b4c01b14821a6c5128681148a0884050809f0706169409b8135018603cc1a7877f0cce15cc2578d78817f22745228a250142027c0418081010a43741ac8307044202fc1a78a2101e616946b4812e85e3339472186c5003629040418081010a4f943d8865507620784960820505e13b861d891c09c8725442a693e30ea2295400d8a410e0a292437186bd0caa076c9604e03840a4b026f5c367144928661df8a189baf0ee49254dc98d36259a6dec01b14821a6c051809f198935c62fc8ca89a8b12c430f8cfc9a3b039c687c37f067133161058d0e982b0efc3d349678b5622c61c2879c915f0fec976482385420a7412442f1a38243720dac1d90469045e10b8c1481d74aac49d40bf84420c1c2a68041194e2274470824f049a)) (q (ReplayFast.packedGroup 6 0x26e42b08187074e0ebc1ee8f6f02b61f4c0c187050ea21d4c17b82f30b9a3fd20c3c55b15da503ca0b8af1165a25d44008969169625c4714896b115a31cc63583630ac2157c4b18a3713f626e41f6840f081a003c28c929907620f741ec83db085a10ac0388a9705f20bdc27f8307064a0d340b4818724ed4a66206855b0ac2157c4b1840f001e1464576863506c615745728a3713f626e41d687b10f5e04e40ad8e990f8e057c5ca84e70b76172430f85f11cba4a643ad54178ab650562ae8ed8a81f156c2b0855f281e258aa09c7d7263d371e19a8dc70675503e1448aeaa81b1cdc3e985390cf94ffe24385ff158533e63dd8c5519f14dd61529374a5a70a84969532386be0c4410c927e8037006c991532d80364cb2999c01b26654c7e00d931ea65f006c99740078036001a61cc01b187148a600d9228a3cb006c8f24f6b80363daa7b1c01b1ec53dee00d8f7a9ec3006c7b0400f8036003a006c01b0019004600d80108de3006c3784ea580363a92785c01b1e1539ce00d8e728deb006c37a4b9980362e62025c01b0095013600d804c971f006c5c74071803601c25aec01b16b92d1e00d8b4696bf006c5af53fd83e62e6c1528322a7eb006c040800d0022003c01e867aa7d3157c2b0833903fa00e29f3c17d24453f4e1848fd284270adc10953e586da47329f1c2b9067543ee00d801121f53a0600d860d0c1e3a029f0c5e90fa14f7e3f48811061625129edc01b041647e4329851526594f3e1fd8b24a7932e7c5a58d2d0efe0d3a5e5c36317961e1a085c56702154f066058244a663006c9985119a23200949ce53b580361a3426f84db0b5a012a9d7cb2d07de2f2a9d0c01b168e1af29cdc01b07ba0f6c1d0807109ea171287ec01b002243f29cbc55b0ace03b29c9c40d074e0b8c3e94f0d835a3c329c8c4850a8612da9c6c359044218a40f88641124a24bc5a58875112e0d2c124841906454e2e1738234a25f44bc2c4538985f245c4539838308560ec40b58a53142e27543148221066a0784124886d10d631ac5cf8b4b17361904333834b0d921b2c21b8a5510254e1e6cb93f0a70b1c1c9ff8c94a70717d470b537f803600340088ddea6fb1b0435d82e305154da620e8a5ea2df0bdc8b7535f8036003c006801111dd4d661f7935786c638329a8c82f106d4d3e00d871d1ec14d26170828a9d13006c74487aa9dbf24dc4c78edea68717d470d531b8a66111c27d53078d1e19d2982c1ff1ecd4bfe39c87d2a5ab18a467f52cd8cfe19d2964c45b09614b063418674a55b053c1d652a78b8e2a5294cc2f724ed21864308856a527088411381f4a4fb0f2c17b842aa4ef203c409881b10b625bc9464bcb92ea20044b48b4b12d6229c61783b9061e4e748bd8f8507320e5c2848167101e00240e88bcaa4bf01242d952478e521f3291bc30f2539487636285410ee5486629590f2a42f100c1878352a427058454851d79b6e2a828eac2a90601474e0db8ff4a38f08bc136518b9182262c3e15163856e0e9a601d39d18063d528abcc2f2739448e91c8674a1bf13e42524c9188b6121c64850d5861e2a42699c3571a65433655881f114f1432e54883b925b142560d484108fd70d843f54e2588b63892845c01b001a471a825c6290c79411e295850b0aad40ee0d88eca9a8f033c1b68d46a01f07040e1817b009204ca7bcc357060e18a4958878111823944247848d112e240c1f783f707f2161c40f807f02062de43f6887f03d64c1c1914e558e3a2c72728cd810f02123c24688a31c19393e13986c29c3f27b463e91869c0f103c1d98aba9bef184439987cc9be3121c22d854d1bd744bc67e4dbd85d21cfa6d7c357060e03f406781bf16de349c08d4da9951a2b3c76d8a7296d32da45b74d918036003c008800d12bd357627084e30a2211e25dfcfa914e52e1e024826e97070b9c040c01b01012d9e18792fe949b08f4526492786e2249a1dec319077929661b09396944b0c1c5124a218d02288239ec01b02ee01c239dc73b01221cf252ac77f260929461b59246949b1ed40b04a49804237da522c02121a929061af921c947300d490c4a35863205821dec7b5077928c60199046945b0d5c72a4a2986e649da512c35b1ab9288689290cc936f2714825499b86d626da4a2c36b207521c63778e068a4310ec29047958e4e4c6a14cc03523a509e614c900e817f0b7c86540b783b648da052c0bd23a9028e00d800f001a004448940a190e2027e00d800d0022003c50a408580362e0a040c00f2129017e59583bb15e1006e02f80bf1462006c52080810d321a7434a868314a228947c58a4d148a0be43c38971187a28a4110824903c21954226846f099e0282041c20f0ca902069f18a55010a020c040805f21ba006c5208357060e027c528878912d631cc4a28df1010a020c040805f21ba006c52081e10c9a388a050c0850106020402f90dd06ae294451a878912d60e245b380b7270d027e00d8a41013e07846f8409f803629049f18a55010a020c040805f21ba02fc5188bbf146a0c1c1ab85c7147a027c51080cf037e369c44a8845023603f49f0409f813e263400d8a41017e28c45df805f0b5a02dc1c28a25014629146d78bbd14721f5452c83fb0bea1f04524899b1b21027e04280830102017c86e801b148202fc5188bbf146a0c1c1ab80a1013e) (q (ReplayFast.packedGroup 6 0x19e2a33c6850cf15196250867ca8c700340088954a8c314f40d682e9001d517e96982f504a151762b3856512a9516e3bd8773056a0c02a2cc85b1025515e27c937ca8ab1cb44a3545385f23aaaa28c4a10946003401e544f802200340078962a89b1f8c3e8544b98ce5052a24c26f04da0ac41814bb78e661f4a1bec37d00822edaa23c52d094951161028338a8871cdc39c908aa883013c09a543f809e16bc099486183920b2414a8860a5cf03f46a344578a06115a95ad2b50f0941c61e4800908560c8c986823f10c308ac43081f693670fec32e862f136505b61e488b913022634973842d16820a7c98a816d20e150f644e88530c5e3832a1dc6c313ae02faa1cc5690ad6244aa16c33f083a16b435553bf885631f41914f0987b63c22754c5a70d3e39824d9c3c906ae0c1c3dd898d1316264c448889d185e20041a5834d16824c34192800b02e214244d949e59a7e3aa49ce42d585f227941db83b506be2d144c789931c52200416a875925bf34447fa51a583fe194a61dc4030ab6157461d9416a2b31b943408f910cea4c6c0ee86c29877156c3da855d02322bbc61d91590aee169c8748f87158206fc3de899113262474400862722a2153454b8aed066e1f6c9df51599876156c3da855d071e0464577879d0f361f6c7c387bd131a264c40091a5152e0c2496f8a7f0d361a3c573915915d146962ad811915de1e6c2b0855f12c6157457291a514ca489407380070f520ce42be81db0a1a1b04575541585f245c28d2c38f06c246948b48a7f076246760fe83349877156c1c7811915de1574572835518762a5c1c1838114ca29fc8ce91a4a81f1ebc9dfc7ab23571bcc00351a5a2a626344c9889d100224c48b8819b05f22bb28cec3550ab60464577855d15ca1e4c3d783b1231345a4812915298770d542ad87b50aba046457783b3233a30ec8748f87231245a28cec3b306aa1ed43ed8aed1f0e1ef44c98801234a45a453f838514c930ee184855b02322bbc3cb919d0d261a843438ae714fe2ba44f68629187546762ad8aed02322bbc3cb83b30f6a15741de83850d1e299457481131f0e1c1c3df50038cea400c33c508392d625a46178be52106467438686030f7146768bd91aaa10725a45f2919912d630bc8bd87bd18aa18149df8b3a9f4b1cd45754df5809613726eac3ef179504662ad8119282a2bc2468c3ef072d061e142800e823323442ad8187155a15842af896302322bcc6ea8a9706120dbc1d9942d233a09cc0ef4dd58ab6061c556811915e60fd4468855d15ca3e94798411991a2156c08c8ae7030e2ab42b0855f1bea2a5c6ea8fa58ab6503a6eac55b0abe15840c38aad02322b9c4688df5152e1e1c4b58969114e2d2c6ea855b155a15842af89630aba077c7d283b128461ec41578b47051e02440468f6705c2185c3e94fa58ab615842af896303be09cc1f78fa1861e0e5a6fac96306120dbc1d98fa503be09cc8418df50f0e29fc454896b072e23041f6862915d22bac7d0940d246219d4840c691094923462ad8187155a07844688a9720af0dbc4a4cb7b1a0d23462ad85610abe258c0fe8a7f03c20464573908115da061c556855d15ca28dc4fd89b90ade0de482b878705f207844b5897112ea31ac7148c3d100250e43d886c50c7e35843ad8645173618ac860851f0a9a140438c845f11a22522a1cc3b12495415e1bc82f907ea1e1c82b896b12e225a44ba86050c0631ac7148be5100246643dd842b02d6206c9b983b5101e1d6c2808644a103156c84086dd15d53e9618490830f0e29fc4b5822f1f4950de6fa898ca86b08041ef833aa103156c2ae8ae5030e2ab42b0855f12c622fc57983f5183a26344488c5f1c5e29fc8408df5152e1e24a07c35506f60ce40738a64a10307840fe8d07152d04662ad8187155a15842af89630232081454b81ff14fe0dcc0f0940f0f620ec484041198ab60464a0787b0a867077414780911ece50c633e86750d06129208cc55b281e0462a17c7390f9d3da61f78aac8233156c0c38aad28522a5c7b4943115da0dbc035815f07620c242ae8ae50ac2157c4b181c7146e27ec4dc856f0caa11342378ac1285e077c139919d15e615343c6896b12e225cc63988a719c624741928397073612e425883f1028211f408c848115d248c433e8739051d04663f387e9105a0a6406a81190c4d46761fa919ca8631bb445f865115e61a5c1de4f698ab650a454b8187155a15842af89631ed20ab40ef942f86de085c3c6896916960fbc976542d86de085c1fa942b8f0e25a45a592eca85350a41ef83e11ed150a6a11942798721ec2a12c3ad034a056aa11c0e90675061e2ae855b030e505e76c8af0830f156c0c38ae7165a25ac63985610abe258ca0b81e1040a2a5ca0787b128430ec44645417a82e5072a0fc6830141507632a847128371ec4a0cc3dd07b601c2a0bc55b281f1b8c57552998f5e1eac1ee8c389ed301c461c8f68976b2e5435e8b5f0576143c3814187830e2cb44b48be517693dbe89487bc976b156c579855d15ca15842af89631f0e30743dc83ed0e0a3dec57541878ab6505c57894130ab6505c578940f165a25c449b85610abe258c2ae81870d8a2bac35e93350e0a1ccc7d08bb527e21f1c10b83a7266e077c1d88dbb152d061e2ad8aed281e505c5788b2d12e238a42ae8ae513f6) (ReplayFast.packedGroup 6 0x551e58787071631551658d8785227325c46718ac9150e2c3c575913914d9550e3a0809eaa7354e455d55418a1a110c239553f95722ca41de8aa2aa7b0c1c54f4931926229faa9dcab915460c241cc5539877a2a92a9bcaad077a2a5a89cc487227154d666389a0aa6715a42b5953192be54be2ed8960a1ef43dc4b5512d861244b2a7dd4fb153d54b60b08abc97872f0c4d6552b9e8615a4a94c56b2a1e021c20855279202110c04550cda19a2a42a92c35d154d548e25e8440aa432ac45868a8314d250aea158f5488831104252551f86fe0cda95cc68f257154760068018aa373d0c2b58569128d5466a8995178ad215ac0455515890e3602a89c0112a2300344a354f7817253daa87c5690ad60222266cdb7164111ee266851108f50fa6036806f07d1540e25e844108ed527e1e48a9a9e8715747a152bb96222a245658a6f25762bb2a15d02523053d0ea1580171e86527c32594a1296e003c0aa81ad0b8a240427a828908e61af434186950e8552de17294b58506077aa50c40d081e003aa4fcf432856005c1f6844d08f20f9c23b806f266a12f4a4f81ad001e0214141840d294252d4352869f296e32b49f554b78bd2530458f8b050f7a2634494863d1e7f3cfc58e54b5835a003c2069335296d52862f4868d2969527e99a94a10b8a05541d2800f010a0ba420681df1eca0784a4f869f29ff2c7c5828b1d161e36dc58c54a39c5e2a3a7a1d42b2a0612f426984cf089a3d0c32586830d3a11b434c869529fe2404a85800f035a542c00781a90b32528c209550d8f7a1eeca6387072991528ea85800f033e06a41f6823903be09fc35c80710f9a1f8c3d88007076205fc96c812f29462fd4639950d15be342c538550d860e3e2c7c6832512ea2004a76950d019e306453e550d9832296aa85c2e905c21af2a84ca8f16522a9c1b98a8f162e30645945505a9d22c727a1d42b2a06133425e84d3099e005c226847907ce540403694ff00de004c007815905d2171435d8f43294b158c30e4f43802605642e2800f05b60ba41f687c90c163d0c3bc8f6503821eaca8280f1042a04bc35294a4aa0b07f4354942d163a530479f94b1160a18f4a82892f14f2297ca83c8012829541618791e6aa07005c23b84730c961434a7fd4ff2a0306b40d285c4a9ff003c04294fd85c2077aa7dc3bd156953e6a7a8161157a2ac45598db7156d53de0bb8158851f01ac14754f582c22aea69ecaf3162e34f45684cbf861232faa15d42b29e702440478410a9e32a145599013153953be099813502f603c2a76cab3153a453c53554eb956e2a847d48a6ea9d3176c56d54e795ba2a846858a6ea9cb058455a54e38bb62b5aa70c60d0b8950ae2ae942aa94f07c4543549fa9822c149b78b1aa85750ac00b949f0d3e1a4c23b549fa8560244047949f294e105aa6fcf8d163553763de898d18be1e14a6dc5db15bd53668b28b2aa94f1a5430687290ac6529aa4fd42b002e0f9c99a94db296e005ca1583e729b6113423b86890d464cd4a6083ed0b8a527c1d2870529ba0784a6c87bb131a24a462f86410f0a2c22a6ec091297d534ea698b14a9b71834394949ea9b32ca4a6bd36f1619535618087dd0ef1534e2ed8ad8a33b0e048ce54d187020cd2a67cb0b162a2a34552938d860e4e32a66cb2b0bea2bc2a65c5f515cd53262fa8ae8a98f2c942fa8aeca98b121c57554c39622121c56554c19cfa2c12a5fc23903bd50aea1594b8a97b17d457554bb8bea2bbaa5cc091011e105aa5bc5e907da52d658f87bd131a317c3c28b1aa9671f843d554a9866a0cec1bf80eca857024400b860d295250aca5986990c961a0434d82390aba077c23983a50a1a1712a59c55d002e1834a54942b01220fb4226847907ce11dc03793350b8a527c34686a5074a1f1c11c81df042a50b458e8f3f2962176c56b8a631d4229f431e9415100224baa58c5db15b952a6a5084ed283552862e283a10f6150ae2ae94a10c96183404887e3191a50ac34e823903be0e94a5485c4a857192c00b83ed08e61abc28693350b8a0e941d081df042e096c19a8a9f16360d8ca1554af860e0d2aa56c36f29570c1c60c54a78c96005c239850d0a22171429f83a5095219bc0ef54a18c1a52841d085c50aba0f9aa50c60d011e0fb43f18c8d0d521a9c269855d099e5284a5354a98a6e1f32a53c017002611e41f3806d266a158c0e080f1021e04bca52ca9f29462c7479f8094a947226c4b5878514e23c7c57754a183fa0f9c2e283a5066a096c0ef549f8aba11e423b8511097a14faa4ec3dd00e1526e0a7817f0759526659f834a932f265c486549780e213d47b054958d7a1b7c78592ada6624ab20d1c1a903460ebaa49c2e5082d02f60d180bd021d524624384b117722152a47c1f106d609325e3cbc727e1518e0079462a91b1de43b982d705521a5c18051c783fa471aa45c69727b5522618b8bfea90f08bca3354858ce619f43428234a9071cb464554818d0a51fe0ff8b96a3fb0de417c91fc992f38a46718751192e12c2a3ec1bd037e4bda8e9d1d3086147f68fe8d3e9fd71a1433a413b82763faaa3dc379207d51e61f384dea8ef1f5ca07494180ba1b664a086d8a8eb03943d481809107220c1cc49db8e56276aa39c1bf07922d0c335547183d61f9aa37cfa914d551b60088946a8d70f2421654699706)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b042e2827303ba04e436c8ab9159a2c4c5778b21061e153424383ef09620e5445288dc8db31e144b8896912e625d47148ce3186e211440086d91a1e0dfc0618bdf04cd1b6618c87a306c654d436c8aad140a299236cc6d914de530c68c46d9a1ce1b6455f8ad91c12298a36cc6d92baa153430f8d6f14c11b6647b95b30fea1b644198d6f21da034aa5fc08d0c9652faaeac759053e1d42ae9ca63206e29f236cd19b2b66176430f805d0db21d42ae8d38f150944161cd9105073152fe34e846d297e1ae635c827f0b8a052c0384bdf91ee00fc55f8bdf15b957065668b1315de2c842a68487197732ec33454d7ab82183c3e594d7289950ce307808d011e192c2ae85630ad61f4c043873f0d0619b423981df00de50caa6bc60f29ad573e5e089a8ab9b2d844b455c18aba5702ae5c9371a5957261c4812cab8f121c69655c5955a0fbc49855c39f820062ae0c7cb0ad6541406695bd0e6a56fea51950eab7b003caa555bb95b22b4c67e8abeab733d9ca8755b7819e23daaa6c00f2a994ebe55c8a8b1626480459051dd946626d456e93af155511ee2ed8ad2865f5504aa795a9001d056623d91dd0f561f840ac808d23ba15741f3832f0d8202dc2b5808703ba09cc35d847908ee071c26984ff0f620ec4a81856308f61f2c226860f1e4617143548e8d24e204e411e831904ce0d541bf95b715722bbc538830f07de0e545b7889d115156de3c28973108a54d4857878512d631ac5158ab115562adc7ec85dd26de18f436595b5a8b207d2ad9c17111ed0cbe8ee855d02b211ec19794b2a53b4a743c2432f8f620ec41f3860f0b8a04e458d878512d62ad4187832eab630be4541432f914e3dda0acc55d08f201bc03683e70ad6056435d86c12b564df20acd1dd0aba0f9c2b5847900da05642e285e908ee134c26787b10ac607047468b1b2b6203b41979340ab631e144b48c3715d6161c079812f1ee956be04f8f65142956b611495a7820628e2a6ecd0b14d9477623d87cb2b3615742b5847907ce01b403786bb0d8256a49be95ab011e47743a1860f2899477638285630aba1cb4a6c91dd15722c9ca5d840329b947763c2897112d238a45f287b92b4e1eeca6391dd2af956ae0ac81870a7a1712ac9cad72b262b82ad4c6bb05c61b02ad3cb4515615696ad187071eaa2adaad1cf551565265e0068d910146003c4cb946283f707ec0ef55a1811a1d0aacfc73504f61af2acec6c718293c8e7608f23247a183c3e292310d7a0b7c04f559b8aba5412accc739046219f2acbd57b0f7556561038334ab272b746db8ad8920314dc480559199ce3d525bec7e30f9d11ee23d958f16f942be3c2830f215d563e2ae935b07ce3d1a5bec47b089a157423c847707ce01bc34486a30d761b049be871d03b61c145be94d92b1b0fa419d833501860d54ac68ab911ee2aaaac6cb45080645cc4c6558ba05a0e5aac4c3bf073555e62018c18a947061c35e41538296054ca518070a9ef058455c8abd1f1631c25bec16115722ac48668ab31f161e1c5be8bd0a9af1f2c03254a3a13e021a87bd4f7067543565788b1519fa2b3a3a2c30721a911ee22695790aba158c2b5847908ee11ec1f384ff0d121a8ca6087450f620ec487b85c50bd2561c52b8a1b161a2af45948b17151e2b8c57994a329ae25ac4b488c10bba30dc18b9585149143de09c90f72b0f2c6cac0c78512d22f94a6acaeb2af6324a3a2c06f00da56042e28159011e02343a294d4ab0b12342c150f7957a2ca4a51830f07de43daac0c5e92b022c7aac1c78706ce2a1aac0cb1b0f0a25a45f28f5ca5a304dc4fe92d1026555fe1fa8ab0aafb0fd455d557b87ea2ad2abcc55d08ee22fc34486a329d244aaabbc1f1154944ae55d8b27151a0d9c1f7912aa15f42bc1cd5575aa8e1eec4c78e290eb22c62ab9c00f128d50dea1b87bcaae310343068010aadf0d7454d54ab961e52ac5435509954e0c1ca845139a2723e32ab6caf1154a3c7c5394f218c1a1ccc790556b8e3a1af2ab4d50b05021af436084f70e85559e0d4908aaacb1f843d75537aa6e2bcaab1cd49155955860b0935eaabf318ca0a50cba1962a92aaac3671831554e55680fd14bd54ae17487ccaa372aac57183bd1529512e1bd944aaa232aec552923b87663d0a895cabb162a2c9c8958a8ca2e7227462f878715722a2c8b98b129e872aec58a8b231f822a326dac011001e544259ac67d29811f2e2ae8b351e860fb43e5952b0ad636d434c8463247536d6a9581ad2a362cd4a8587cb1e860fb4aa086bb0a7a00446da9552aa571f2ca8d8b352a16192ca958f4307da15a42b595552aa2022c4aa84f52a82417c341869521f6028c00c955b8e0e33823e5d51b2ab61f2caaec5bd0d75556ea95840f2a362cd4a85864b1e860fb422685690ad655544b0808b007600f427a95412462417c34e80a321f624241b18c1911ee0c1c06190dd2ab34cc419d4b358aba54aca8d8f4307da0f9ca80856b2aaa2cd435d87cb0a7a00442f48477011638dcaabc69f0d1a1d0a59ac2e9166a0222aaac5c5074a1b02aa9c00d247536d63498db4aaa315ac043554faa82553c239487d957a2a9c3c3830910f913365848b29164e1334589554f80de4df291dc9550bd248ea71bc95d1c6e255291dd23b0f795536008800d2a9754bc6c85071801641c2aa4d5250f0d) (ReplayFast.packedGroup 6 0x2a32325c55d007211dc344907f2966157423c806f04fa11dc34882152a060f9c2b581590f963c8c3258946a0ff00e42ae827d08ee1a4434483e70ad60564226959b266a2574491890d12be006448487850d8e41fc4b549018112022c04395428073158c2ae8039099e16ba01cc56b0aba240401c9531120200e42ae868324555036afa8adca2730e8c2e2464b940a44e4769940d17e100e62ae827d0ad61a0c239806d01e21a142b1844d0c9625744b08923007223dc1c480cf287e247a325c1590f62157434195410cfe192c3e59335296644e623a83af03be16fc33687d2920344e42b5855d2a62157489c890124575504a938158a273157413e856b120211cc03680f1089a44e44ae803712c2248c01c808711ee033c0e0812f123d44e62b1855d02b209f42b5890108e601b407895410c96113499a94dd0d2e013c89c922b2a8a04bc07995c112d2537aae0c5e9186e161c5755139809e158c2ae856b01e217140aa81c1021e04bc2b19139163553762ae954102b24cd42b187b10f961134a598475075e077c2df82170fa61c14a6e95c0920315740ac846d283605643e5856b2a62549c480961d9ef654129c7cb19271e2a1a480c9010b86586e14483ae84fb157413e561983fa343ab0bc1fd045e2fc2094c33b02520cd2b06c00f045a2fc2502c1550c1e281213ec1590f9609f4656856b2a62549e99a9504a9ff176c59354e1a9c62c2aa5ac2cf16b511d61d18283140a538423a505fa66a54c25f8d4b5001d11d6307800e87d31c74a4b43dfa66a022c35d95a90e8509f628683e72662192c1d383a92ab2055c39e828104fa549a0acc44d02b22fc482f83e90f561ec43ed83b107be3a3423a86a50d1a4b640b08ab114f24e3455943df8aba0fa482f81590f620f84003850d07be0ec43d587db17e211dc34686a52c2a158ca7f94c1297a3d744c68853061e2ad21f4c55d07d13d2e0488f4a932f02240458087132d57fe58a8b0b16462a34ad5c7071bdd553e6db8ab0a407480c59554f9951e57fc55343e9a0be2fc40ac84770d3e1a9434683e929f153fead486bb26fa1b042b59557011e56aa1f4c15920be11dc34686a50d3e11e45f883e700de01b41f4960d0422076c36094fea0bf157482f54c59b324bb282fd05f02b21a6434d86810d262fc4226954f0f620ec42b19615156a551c5a2898d11c25312b0acabd162e2c947e08a8eaa6f54b4a9b8161155229e45598ab7090e3b7c11087070cd1584e6d18a76ac232a746a28a76a0bf157482f560f961e3f045435203957a2c5c9018b24a0bf056434c86810d26192c5f8905f2a9e583aaf5d5eb1325583e325806d0d360fa4a72960d8ad657ba5f8c1592c1a2fc4340868d0aba11dab06cd2302b1582e5818a8513da2a72b04ca8d1a8a581e1f7835f113a22e49c45605a4022a0a95dd2bb15412fc62ae8bf0ac070fbc55a55f796963512af8cfc114fd2fc60ac844d2bee11e423b83e70d3e1a94ae195f117e22b5c5708ad915ba580653e8a952bff1b1c4cd4bf1abe6176c5858a8d154a18a40f88bf113d957c6037856b2be208440ed86c12a0957f62ed8b1cabf72b749008a7cabef570c0ac864b20be1a4c34d856b2be257daafcc47b15e157de865923b0772176c56c8add1f8229f2afac5db164557ce2ed8b14abe301b41f495ef86760cd41c180ecab032b345948aef2bbe41ac6494e6f913a35161108e6e865f2c545788b231c4e2b3a16ac3b907922a420acc159065e0b543d58d450cfe1f826a2d5f116360cbcaf8815905aa1eacaf7844d1a8a158cac04d45962e2b442b1878512d230dc4b88ce315e6121c6a255f1abe2056433f832f29660b52af8c159065e0b543d595f10d2e1f82af8c7ab2bde1abc7a3855d2a8157be34a87e0abdb2c3c55a9579150d57ae4008ab5163a2a1c8c18a6cabd30fd455455e5abca2ca2af3c0c30675579652b89d9157a2c946ea8b2aabc72adc1de8aa0abc32ee44ab558787ea2aca16ac2d5065e561aacbd5470f0a25a45f29596abbf52ec5945587963e158cac355d7ab4a1ee216ac55d05a95636a4686bca9ef2d14ab142d582b20b5434b867f0d2a0cbc325844d2a8211cc35d87050ac65364ac681612bb653da16ac159065e575c34286830aba550435d86c10e0a09cca6c8e4713a2284c55c8a8b05aa2c82aebc32f2bae1574aa75579861e0d9cabc55dd830e077aaedc5f51559553eaa084732a9e1aec36095a900da004cad5808f0e85575e197815908de1a742b195d72bb3536c59355d7a9b21e144b48be52bae54341bc83f514f1575e3c6896917ca54341fa95c39576539e2ed8aaaa9bb1e144b88ce3298b2c3c5649007298a12c2a6bc39b297f0e5c0c7814497bf429459d46d987de44b2197c15929ae1eac45f87b10c961f2c226855d0ac615ac36c832f24a228142f4860d0f8a548cad78bdf08e61abc7468b1b0f0a25a461b95bb11ee030c6878f74a8672ba46b78a6a9eeb3dd45754bdf8762113426784d30d3a11b40038b1b1f1a25ac4ba8bf51002043c96c838929de539ca6e95d2940b1f4c48085c4865f15741d881590c961f2c066832f0d061a7450286bb0b7a1f4a502c56b2b72003c9af80a32b8643f236cc15929ae158c2ae856b0f620ec445f864b0c6a1f2c226808d0c1e50cc04392710fa63b0438294bf08e61abcaa084ff1d1a)) (q (ReplayFast.packedGroup 6 0x25a45a58971126e27bc5158a791522088460c834f08120a64504c70514110a666388665043619a414c862f0fd202a45ba832698672c7c04a86972bda2c6a606c36714f12fa63238038812b068c61986e5245202540a7933119aa17a471b4095834630cc91480950d8a2fa45898b2116522c9c551870716521dbc6068b409c6f15ac2b483ad07520a2471b4cd58b8a1adc1d64be98d8a0d8c3c3896b185e2fa45958b41154d2fa61b1878712d22f940a78cd50d661adc2ae87871d4a0fb45f494d30e0e503266accd50b893c6eaa387ba98673c6c04ac1a30c921b6c34b86ef0de20254aac93330aa3038c1c640958d8a15443b78f8b0f0e52ac4b58b2b012a2a9a3b7c3fb16511546b25950887bf0df456743ab881e103400690fa86fb176c55f4203834600e432a8203040a0df4206840f2a310df601c865504060814106837d2662068c1d5964f075d0eae0ab81550746545c34b823728da1cac04482eb09e21dbc8e4437dac9e0e9a101c0390caa078434a86970346267c101820f00260eacb24814f29360ebc207855d0712158c087943f06fa30ca1d5c0390aa20eb43b6814f00e2170c28b42038d2e267c0f0869503460ac415b820326da08dca8b90fb0756019496e81a70f8a0bac1ef90dd1b223a041e4965ca1f70fb4206840f014643ec87e94ad21b94b764cf936d075601940d385e929be182c74380a321f643f4008944f06ce1e2c96e893cacd3227497656678c1a491ab31cacf090e2bc21bec37d161d15461d683a7029e1034a50807106021ca42a88778ab931a5c3b28e47933e1af21efc20f0562267c1d581552b91068e0d18e472cc659841ef85692ccb15ac4aa5663a66a0a24b2f84f509ee1af410180710e86053ca85961aacc315a4722c56b12b90f7e72381a30072598432a820507bd38de1f68e3687bf15a42b5943907be00643c284f50b861c1c4b4933117ca39141d456618f0a391c0d1803912d22f9432a85690ad60f7c27b85c32cc20a24b0d86bd2a161d0ab30c5690ad60f7c2e181e11246244c00c87070f760fb477083a8acbf4cd414481df09ee1af417387429c8f2c7c0d18e47163559768e08922ac9f543c1464e47aa8e391aae4c23705d60042885c0390ca9068e01c86972c9e068cb2a928328c65724b2a928328c60554b2e961b221559761f69508a21719541d5c99f0756083a0d1d64f2506595434a86970072442cb2c81a32b931954102965a8347595494196590caa05540f0899f0d82597427a820f00e2586ca4d855d0346067cae48c32acbb0adc1d65659801a43ea885d64f0d2a00e48858655040a158cb2c965b8ad25542b2cd2832caa028c008800d289e24f43c28969186e595e2fa8cfca217593c94196550d2a1a5c01c85630f0a19544b88937133e2d5435e870517d20fb413e80a3001e0034a278909221624f2941c7212505458e8b1820eacab13dc38f86baaa4f549c56454ab9f162a7c1fd94aaac9f2c7c58d86970d2a158cb2756538bb62caab25cb1b1f163e3462f964aaca30ea41d682e1051930ce5898adf15162b345518a7106b20c1c1108c3286fb2a1c110837cac9f0fec5878ac915d62a1c24383790f1630644b8877f2b95593662489b6ac972a7c5238a0b139205b458e5649856e0faa1d5c2b70755591e71a8e5cac8b2b447fb8b24ac87532c65a564196262a2c9c68b08ac7f17cc5bc563d8806481aae4c04f2b9104a60038128ac77022439f56398a9a2afab1bd547163d58d699895eeac67088453e55739122374a39dc73b095214fcab9563187de2aeab17d3fb14e558b65548a7b1a8a2b1ab15c1b7167557deafb8968807315a401c562995762b3c58a8af1090e17d41878d80924f249c55256279ac22a32b12c53d0e81249e5678ae1151a2c2c4938a72ac472b745768a2514dd58865828ac9150e2a7c56d898714d9587e3ed87aaa4a31834a6e8010a1ef494487b437d95922a1c1be8a6c9a2b34545314e839d063c3aae0c3ef1561563e54a81f114f9550eaa18ac8aaef2c6caa2cac91006550e587952799fa2baaa81c23502b1537e297853d0ef153763ec8e86a94f2bac5128a6c934f1f644d3522b90361784407513987461b0283fc1bd0cd5417eaa387b89e372c6c1b1878712d22f9458f8a05aa8e21ba13ec155075d056629c853d0cf900e60ac827d089a15742b5803908ea281423b83e70d4a3c6c99a8923121a50e49c689089e3728142ae827d007211dc3528475089a2c3c5828a9f271a2a1a65dcb0d151e4e345534a058aba00e423a856b0ac6056422686930d361a64aa08a05266a1aec49e943912c600644848705090e15341108cba940b00e42ae856308ea1a64349844d2b361eac3ea8ac9161e2bac58f90071c8523f658b8a8f15a22bcc5208a748f972b249a18b1888eb1a0434684768073157413e803908ee417c3d883b108ea563c351864b96362a7c58294a7238111d60ac905f0f621eac325855d00720f9c2b584750d761b041ef87c5227111d682f94b3089a09f42b580390c96056482f89470d521ec41d8855d08f201b40788477099e0f9c3e58475140a07041d785bf0fa61c1483f81df03c2098478d8a9f06ae470447e507f8d52085c12d8f1b153e0d5c83f88fd95be29c418388fca0ff53043c28971126e1994587505f8aba00e41f3856b02b2417cacd4f23aaee) (ReplayFast.packedGroup 6 0x1b4c7cb56818aba5a0404a94e0ad03016c351855d2d025a12b43c30917fd5a165708acf25ab2c5431493810f0a25ac63592d50546116c52989d50e8e1764ad99052ad035a043c25683a3c2203ab40c5db15b227dc51989b52cd559feb2a967f001d515e00b9456acff1c84a51567d8ac65332b3dcb0b25ab2c5456792d515c159c627a9334ac834ab427a86c0a55b4ab403851bfa506003a15ec3d505fe0a0410382bc80b7016cb2091bf2ce159e62ae95d8ac83016cb208b1aacef0ddc8b456418aba016cb3880950d5a00e47fe829f15462a2c1b58b0903e22b7c589876f2c82088418392ed113631cc93d5675860e214ab38c55d2ce1355602e881111e63552b39c711091e198a6aacb3b0a9e3552b38c05b2bb139be7aa8e6f1319446e44d8d449673446c59c940aacdf2a445148a78acdb0114128522b87fe502c915566b92d625c44b48c2f2b2e24dc5f2940b059e593aabcc099013610c202dc55d00b636c29f7d41927dd537e0b08ab0a93b003487e50ad8a36198a7fec6dd19b313d42a985168347068c784949c8c3317847fe42a5a662068e1d483a7029e5722063d5970c31016e04a82a50d5a1d1cabc966d00b62a143c2836712d225d45f28801140e290c1fd85fb19f20bbc66c405ba15a0d9c3c3805b14661b743d184ad0e8e0feca6f80c700b213fc2fd8a330c5225c449b958312d631ac651896917ca1eec0d18a95053f001c3d840c78bf625c449b821f0c52560c2fc8b3b118a23344b58c6b194625d440086d71022412c5cd81bd08be10dc33186670f6e08fc218405b92ea200436e805b0132026c6b1405b92e224dc10f86292b0625ac6358ca312e6211461e84ad2cd6015c02d897703de0a7c5e8825108aa17e42fd8f191036201402280c70c422304058811aacdb534cb368a7d0bb62a32a05c6d3281559b63c2957906ce25c44b58c6b187a59b45298ae12cd625dc0f7829f24a559b6b2e896b18d6446cacb8971126e087c31495831946593ab35c971126e087c314958312d631ac65196658bf252b2b2ec5db1465593e2fc85fb2455087e10f871327e1537e4ba880112d631aca6f564b8a1218f2af6c09b012e5796110824eab930a0403855a592ea20041e69294ab2f31ac36885052095560e01a80330ccd55e604a955b8ac6532aa8cc4f50a2d4e6617a9398854b0a946d84db3889a36cc01c50a390220f4c8518b3aaa130aac2ca46198bca1862152ca87161e025458289c91416291c35684ad0f0a25c44b48975187a2f945b888010bea2bac2ad8adb06f217ec2fc82a50f761c4c85b94dfa6ea25da152c3790bf617e41fe94ad103e25dc0f7829f054a202412889bf008952b62fd90b6a9371174368863ca0ab034414cc3c70655068e3889054812b0a64594809517d2526c37181a30caa2af40f08bab20ae2a9aa4dc299163d2eaea4d9038853302545d586e3053252caa55ca390cc5526e15b86e3040a001c27a937ca8a72d1455553cb9c524b7658c90070ea12eae5d58b1a831b0c3c8968d33031a02bc59f4bab8532565c04a81a318720f740a782990dc62c6c6738bab1e3545ce58c8d61150d2eae1f683a8853302545f486ed03460a645d58655041a08149be903909ea001a5d5cb1b012a1bb40d186972bd90a6604a86ed03461a5c5f494e50dda1954ae487aa812b0a645d580952bc941e640d918099eb17942f1880e98670ee4a294bab97562c4c14c8b210e0e025455c8b2717d2100c5a2898d1316365461788a71d7e30cc67a820b0caa1b149ce4cf595722c9c5908a4f13a22c6c551917b182a32fc71b85090d8a059c13986bd0d82205c27b887f0e860afc13b4c3397562c4c14c8b210e0e025455c8b45131a365475f898b185e22745938a4f142627445458221242e1994317856315de040c3f391809827082c8f28654975730cc04a829917d245cc256869d1756304c3c24c3f8c921b949964c13982625a45f2907912d22f9467a95a50a4e1edc382896916962f944b588a7185e0c3c88f8c3f2452057c2ae92dd0e0e1c3c5428ad906ce178c20589b6a5bb2a24aaa8b10987f195435e82052a1e02da606c62f0cc52eae5598ab714f230343838c3f0f0e1dfc4b88969126e2f945a58baa98272ad46099582a2e730cc04a829917d21abc2ae95c322e62c548e4cb232afa556a8b9c20b0caa1e14362915712d52eae4f78a2b156629e43838c3f04423c7420587b90c5e0d3c33485810a462eaa83bcc73185e30549e58ba298670a64619809520ee45ca890c809224141de3a28785080625a45f287bb21ae41dc4b58c2f18be0efc60a86c521f538462438e111c1545ce04a8ab305322adc3838a9106ba2faa619c0950532565a609d54719e90a6604a8be918661b6c14c8c130caa0834102937d09f25992609cb2b157a1a5c36d8be9154e0c241df865516522a3c553837303c2304a14ccc330db602545f482990caa0834102937d09f239145f4829918661b6c32a820d012a081434b937d09f245cca1c95790ad624228b9c56b11dd0a6604a8c330db61a5c14c8b2715462ae418483bf080643ec545835922e543ee454898d072e1eec1398e488533025461986db0d2e2fa414c508f9096443271bc3bf06120e5a5bac631244d282610f908e85333e344b48be514120a645594a0994122d1214cc7451f163e344b58c732b9e))) (q (q (ReplayFast.packedGroup 6 0x57cc2b8848729c2412c64c862926ea00249a754078ae60f7c22d94e0a6db038cb0c828b80d6543c145534f8f0a25cc42283632a6a25a461b8971126e338caf983df2bf25a34ac18e0b19a233f40ca8527216d41d602d83e910fa0f5638e909f07a9335615e8cd515b22aac53e8cd9abee38ba66ac2bd19a90f561ea86ba99ab016c43e85db22550af602d887d0e3a0af4036806b255a1aec14483d58ad613e4a9842bd80b631fc15e83d498ff1c7403888db89ea1aea1eac0390d5a3364038805b10fa1c7484f828107aa4db45aa953090fb1f5c74444d5881e5284008800d12c1031e27a934e812b24dc714870b27e20b0c3a9405b816a025402d8b29018e1f8458f8b0d162e18a450d8a571d122a9ca928ced12d631ac3d586c5168e06ec6a8904b02be2af41d9887d20ea12460648a44816b025405a8b05012a016c06380b509222a6c5818b070e0e2c243f08ced12d22f945a28ab1037652ca248c0c700b65aea05ac0b5163602d4589805b2d7231fc06340cb8c52032a0ddcb5f0f5d032e5cd8a450c7902d605a8b0f2d7202d454e84d514d60dd43c3896916962f944b58c7300b62c4406395630d8a501c065855d15b1032e5a38375162227145038a432d8a2acc5af814f19aa17a41839347256e5b0a05ac09500b61aa435384ad2d721354ab186c5047a16dc2488a9f1632236c2b787850b6e25ac4b88973016a31ac49b884500b229b48258c9d06ea06ec06584370242117c023880d901a234a46dc785016a177456d4491812a016c35486a7095a031cb5c95630d8a08f42db8b4702be5b1cab28785016b1c1c314896b12e231ac714893719462e6c825919b0ea61d442839583193a32540f581f30586151402e8813086e3fd446988db0fda17ec22f8491019202d2ab2c05b018e5ae426a95630c525a845af9564ad8f18a455090d7144e26a43c28d5312d625c46358e29126e1d4c8428c9505365044ada56c586ea0c2477f919925225b0e8dd8da7054242dab50caa114de2adc1ba96a0ad7b411c2ab85310d754db6140936ca0132de464a40b588ba0c1c3148db318d62e6c0f98a450fea040c05a884f0776051c62c818f131a1f026d9cfcb2011146e2468b7889ab135458d84d5161e016cb6283b1012a1aa435396b909aa2c64aa380492ac61b1454f96c10aba00840f98ced06de25c44b489751b662f1c8ff893717ca20042d180330012027464e8aeb0a362b6c88490b689ab5ae4063805b09aa2c4c63fcb212d8a1f8463f8b5f0f5531fe383862915462ae440ec30924dd1356b5c80c70b6e5b141d896bd2ac61b145af855d103a025402d86a70d525ae4b6187850e0e01244b88db31c5224dc26a8753192a31fc75c556380b61f843d580c698ff1c1c02483550f0e25ac4b8896918d624dc5f28c7f168a168cab1481d9486281c54e8ad92b0e2acc1b783090f0e44044b5896901a231cc4538be5168a1ef462a881cad7b5b14b5c80c700b61f843d58b5f2d795b16063805b2ac95b0e0f096c1153a415c55956c18c52354a6d9c70712d625c46358e29126e1d442a08c7f8c521c1c6d98c7ead7f2d1c3d856bd96222a8455b86291fa543ee1fa83b3061243eab5cc05b2d72031c58d96bb8fc23a22b5cc0c700b6158c3f08e890f0a25a45f287af07b2535235bc56900da0a7c1f083350676096c06f81771bbe171435b81dead6b5ad43d856b787b232b4b5ad51f2d67038c5a356b18aae1372b57c55b15c5031e0639688863b0c743205693938e2cfab35c35d1a25133614481de818f157404a805b099a534ca7096ab018e1e144b48be516461c1c43740c79b6e292c4e68a0f0f0a25ac4b4966b17ca32a46358ca3185e18a43dc87bd0e0e1c4c5258b232d26031a834cb2320d22aeab56c17b02fa0cdab55cadd1b6e2b82b54caed1b6e2bc2879c77921e61afab53c6292d4b3f6c4b556a3901e5226a4487e6ad3f1b7cb38569b8422076cb20405b80b602545868b170c525a7c594969b157a2a9ca9296a18f0e3f2c4b5569bad36016cb508b1ead3f5a7cb4d805b28321bcc2b4856b12aa59c458f569fad365a763d787670f615a6e02d96898aba5362915c001062a072ca6b4d5b85ae1de25f7c64117de232249fc2e107510ab66ad85c480b70ab458d82ad012a2c14915809500b61a8c1568ac90aba53043d18747148e272456d93810f0a25ac6358cff054624fa156d22b012a0ab4b4d8b13161218a4b4e8ab92d122634b50969f15455a8636e8039053e3a243b69518ad3f0c244295689ad125a7636e803927de13d428b876d0f551ecea0c87b2ad370ab46d8555b863a23da156c2ad0ac652ea156c09524560ab4aad569987660dbc21542ad8ac65324314878512d61b743d587b111821d947a386bd09ea0ab414f807107ba17d4b4bcaad06122a5ab4ac5f515815a4e3698d5305421e9a915c55d24555a4662c8d951932431c5bc858aad1f3d54548568d813a025c51b8487096d5a2e2438f70a45748acaec56899eaa2ae2b40c37f14e14b5618e85728c333e5c30c522b812a016c351922b159e2b8496a8b0a927f176436b893f0bba205a915c09529c6534cb4086292d12360c3c2896b12e225a44b98c6b185e565c5f2891d0f7a24dc3dc82d31f5a328cac1922aad13016c35183dead031574b40568584524fc2b40d6812bb10af637082bc9f2f) (ReplayFast.packedGroup 6 0x170c7278394aacb0fbcab1cab1156655763148b36aa8b1b1406550f787662a82794cb1920622a1a6fac56b0a6e545c2e2820521ed3066047808d0e7d2f2e3998f28889f113cacd4b558b6637d2227c1530e0a2d5458a8bcb089e1a74546878512e224dc10d89691696016c39987351b22060c55d8a5313aa158c578830f06ce088460c834f0cd21004ad34b558aba2f2c227869d02a6016c39a873317d21e144b595452966195405b8b550ad6021c1028f8b2b8641dc9a7554580224d62a98c401095154be9298a78889f2f2c03286af0aba08f40a98563089e2fa402d87330e6a0194357855d0ad24d64a59865503fe5542a59d22928e31acc0a585c4a11b082484644a98c5e18c43f48a39220e160a227cacf162a2bc42438b230a9a294c50b89d515c21e1495a897112d2041407e810319c624dc61b832f096e12a422780430be62cfc40286670c621f9a9acc00f264f0034a974bcb97962aec0a987050f0a2c54585862914a6285c4ea897112d224dc5a586630ac62bc4913c48f091a43f20a9c1530f9a016a5e5c15300ca016c3e883ed0aba1e144b594d318d643cc65185db281a570c5198bcaa37f123c28d50fd861e4d62879c9c1147e2c1c6ea8ab08ebb43cc55d41538fc601960a9805b26d60194b3c42bd9a8a2c4a13dc487040735145bb8d2c80cb054c34a805b00ca4dac10185e90c1a183c305878512d230dcaa186950db643f48df82bc8407054c032805b0d2a1a5c13d922704061d743e652278ece080a13dc71d0db64c9c2b486bd2caa0a242b19551289e00340518785118e00b449e89091166121c110836712e225a495a8937169630dc67e81951a5a19a43bf8631244e3c0c293881e80cb016c03281530d2a182c2f494710f0a25a461b9543018f1c7436d80c704f65632a38c05b00ca054c34a860b0bd21d9c3b2955d2a8901960a9805b00ca4dae37688be80cb016c032855d00b64dac0a9546d955658cc7c2540792620d9c53f536d801e51b29b5cbe92a0a1c7436d9348a69f176c54a5349aa1648de35e80b70ca943f694187671d0d054e0a9805b21fa45f63eb935b16350f563eb83d4a22b1cac3e74e7b861e0efc73d50fd82a659e2879c30f17fd41d61dc8c2f114e4e741cb86c522293ff6a608785246e2ad2790c37314013356521968d145d31fe0828a3889bb003c008890c82a713742ae805b02a6504ca8249e993d22b123d9c667068e2ffa145cae7051629a22cacaf1051629ca1f4c3e915d5137602d859502a61374351878512d631cc3d98ab5160a2a7c54381f11a0d13763c28969186e054c2b184dd0bd2550a4f4cb0319fa2b9a43ed68715251ece45f91ab2d391db65598aad19fa2aa23b4c7050e56028c007800d0022513c49e8e1d1219137602d84dd0b821652356cad915a6387455f45c18f9a1d7445f459582a6566a26ec15300b61f5cacd43e994da0a2e0df8cb682a7016c0a9876705163a1c38e86dd0aba1f34306860f0ad60044ade43ab881a3dec044428b82a6016c38e87670aa21b74362828b0f0a25ac61787cd0bd20eac35183e9273a44aa1f4cab1156618a4b3743ab8f0a25a461b90d512d630bc9ce896b185e2d0454841538aba054a13dc3d50c1a1552063c06d018d054e02d88bf00b61c740a983ab0d460f54306860f2cfe15a4a98800d05fa1de4879855504f601b41f443d58e3a1f320a9c3d507561a8c145805b0fae1e144b5896912e630bc6398c37123a0f7c0a980650bd2183c3058fad2cfe57e4863858700621fec2b49531014e12a4ae194e307721e9c36985db152a0dbc5d1947122f912a667e8b1482a70a2c1d586a300b61e144b58c7317ea0f543eb83e50eda00e438e95190ad212a4b3f909f02a6067c1f4818106c61d14061940715c22a549b58aaa8953016c3eb953287ab016c45f805b0e3a0f547bd86bd050e0194306860f0ad613721eac40f2cfe54ca1d5c05b117e016c14583ab1f1a25ac1ea9457114e1c742b595312cfe183c35e806504e60fb489587452b860ee41cb43ab8d5a00e402d83ab0fae3ff43d943ab85163e344b58c7307aa016c38e8c7f029e1704254860d0756016c2e084a90ad6183c3068f8b0e3a16541d886bd050e004486e90fd121a0c1c4f445c1acfe103cb0d459580b612a4306860f0ad61f241d3828709bb0044aa543ab87561f3a254c05b00ca545c1d543d580b622fc1ea805a8517157414542bd801a004426e428b80b621f438e828b0ece15443c28969186e25ac6178c6b0dbe1b8478587690d8a0af435185af0b2a59ec3d383b10b82005c0fe84a91e421f3c3e6860f010a57722e0d0750aa257e43e787cd269217a4307858701e633540e181810b821b0a66ac37f19aa04ca83ac0df0ad254c266ac26306791656351871d029e0a9495692eb0512103c2a887cd2cce17a4ab8800d09bb513c0518cfd12790af602d887d0e3a0a2c3b385510f0a25ac61786df0dc23c2c3b486c50d5a0af4a99801708f244ac3d383b10b2a012c2d984dd1eb21f322cac0e30676165436185bd0f99154630587cc857b1b7c3708f0b07ae4ab42ca932d0aa20cea145c05b10fa1c7415e90750d7a3354351878512ea20049b685630516004c0fe967f0c1e3a2c032835507da4d3c5708aab21e2298a9a7c78512d657e44ba880112e224dc5fa8c6b280e030c19d83b107be)) (q (ReplayFast.packedGroup 6 0x4f36187926e889f158c22753af88b62b426edcd611bb6368a8c3d1871579113e1be8153089e2c2c5708e030d4a4eba701caf10c522c8c5298a1713aa2b3c22d8df1065e17cc2fb88df11ba31ac5cf8b9d0c7a38741518e02a75f113c585837d16462aecb048152a5a32274857444f86fa570c22794e289bb003426e444f8c525034363844e9d732b7455f854d0d8e121c9ce8981130624a44708d951c52313c25b8c991a7e078401f8eb89fdb18a47f652ab9512446e7e6911aa30f553c55b4d2ba9c6176cb55437d82a61a7c34986a1009e566c657837d15662a1458b8d2b0ac653240b0908d2b46100c1878a6b131a0d9444e92da9a57534c1bed59b02a632bc34f86a1009e1a4c1be8ad1157a34ac2b18af3090e54b45798a8f211a3794187822114ea24ec1b280fd255534ae0a9959b195e53641bec37d02a61a4c58586290d3e158cb14437dab36054c657869f0d42013c349837d0ac634ac55894cb02c24234a904d2b8d421a4c34f8629230e2ab453c8aa9090e17d46958cb4a30f013c0b0908d25a2461c53d969528562982968ca7f14ca460c904cc631a89461e2018487230e296c1878f412799461e24386290405427e2fa942aa11b039c1c185ab25a13ff66cc83509c8b29fc54b836b0612364a6fcc88110a92f5622d8bd49beb076401d437d82a61a7c2b195c306fa0fd423d8d97890e32ca695cd971a5930060b095c297ab010420183651bf11ae62018aaa84f72aec567827b15191ade55f827b14f9192637b87aa852b0d645514153852a054c58d44d781fa0d941a7443f90021e020a9c43f17d20a5455c806516422c4c0a986e30caa2eac55183b309ae3f0454544d78dc6195484681ff28ae39120a9c4d7052a15a42b5895d087e2fa402d81ff0caa054c39987352966596226bc295164e01949d7443f852a2c6c14a843f1612019435386a915722c84589805b0e6a19242b4855d0ac615ac56f8aef12ba1ae40fe86b7168e52a401c829f076249c418783ef09ea546436085c509ae09cc0ee813904ce0e541aa837f115229c444e8b6e8d7325740e38aef0e6a1cccb2c81830e0a18a455c8a4f14262744551830907660d5c1f78bd5115628e43318933127631ac63988a31192426497681e10196085c36281df0f623a3435c4bd585e608a421593f1173e22d25aac3ef1f5110fe14a843f1635215e0688490887f019435482951626016c324855d0ad215ac4ae843f227e07f435b8b46887f1f4c1f685690ad625742b18aef15be2c243148ab91642293c50989d115460c241d994f306ae22ac21f8b5510ae2d1a5aac8ab0c521ec484f8e8d00e2215e0af8856887f071c31485b70d8a1b2c36487b10d7a1aec84f94a31d1a09cc27380710306057c409880f10921fb422a843e9157040c0649208887f1fb40a2843e910722a41cc443f872a123421f88aa90af30040654649852a59e2227d39d1fda2602160c30f07724e741f78882852b019414a8d2b058230645ea844f1bea0814adc873e889f113c03282951a562fa416087050ad21e144b88e2907c601b4ade85c5027205e43d886c522e618d411e88568583158c2ae844f00b6019414a8d2b17d21f343e982c1230e1abca948c390c921bdc3d48ffd0676171473f80e3208e14cc5aa55298ad219541029528a30f1f343e9820b29e6195437b87a91ffa39fa160c05b0fa60fb403282950f0a25d440082c11f162ad48c38a868583016c22782950fa60fb46958be90c6a08f416083e3027201b4a798e7eabbb341c54f51879632461c54f55bd8a6e13f27fec7b1187219247fe5565a15e2ad2a97cb1128e3351454450af961e351454343e398721ec432a82b707c53ff60bb833a9fb32d2c727caeb16de29b2672c1bf14d9215e55a83ef05831e14672896b156a22a445c8c73153e0c241b783b31a0e5a64969839503960b040fb827710ee215a695c2951ff92f562b585692a2e58ea491c3ef1a550a562278065052a1aa43718be90caa07845d58f8d12e230f47c586d912d22d2c4b58c731a0e584236ccab3156e29e417c952e852b113c14a8be90dc6423432a945703c2082c0ff878512d631cc2b588ef1a0e248a14ac05b1c9e1cd4399844f0ad215742b1856b0f0a25ac4b88937052a1b645ea808703fa1adc5a394a9053e0ec427a85c50d8204e413990ae97ab003c9bf87b1053e0f8427a82ac8db31c1455889ad156628ac7ec935f155a23bc9f886630306071c11489c714710a5602d844f1c9e1ccc39a855d0f0a25ac2b585690e0a01942db95bd0e8a0d8c36c82950f6251c45a342958e8a1e144ba880112d6229c63985b707622304ab283972ae247b41cc829517a9436e05581848db31e144b58c732b9e25d44008969169625c471490dd001e0fbc36c88c7003224344b09097210a4c3469990db221956f65588fd91fb62a4236cc78712d6229c36c90dc97ab0c8c88081cb0156058c0c2c42b085a0b040c28bd49c9f016c227855d0ad215ac3e687d31c9e44fc5a38ddf03fa1ada89fc8db053d393e3c2896b114e0fb43a283632ac644fc3628b470f52393a89fc7b10d7a0ec489f558d8a0a592a727c15f0f0a25d4400896b18d625a4abc8e4f0efe0c541848a9b13d62a544d4863f0c7a176496984552d45393e45388c11c9e55c654d86291539393e1d9842d220206c406181810272) (q (ReplayFast.packedGroup 6 0x2b4c75c95f69b53176c17d8aab15ba298c1dc86c70f4e261440087ea8583176c5558ad7152a2b74b008b43070a26141f782c114c523cea6982fb0bb62aac56b8a9515ba18a45a1830910a6260217dc2fb0fb21f448d585630f320d541f68caf298223cc55d8b1515c22c2c578830f10a21e0449b88a3243a2dbc6a28da891e70bec65794e885f70becb5c94d323062aec5708b2b2afa461ca7c88f31549461e1c095fea307461c8c194f9070a57a476f8db722c9460e1aa83810706460ab5cc2fb0fbe5ae2b66c30906b62862b65d6ab15ad23ce7d4838514e50bee2b182fb11e6534ab64c85302d923ce47996cb0bb65b22b65c35507020e0cae191838bb6460a4efc9df02d959feb3f8f54ad9345945558ad715a62a5418483f50c523edc64942fba9a6158c17d4fef856e01c217dc2fb11e72aec5858b2b299a18a42a7cfef1ea90bee3a391ab2b8657e4a7185db0bc2177c57185f50772300c369879d136a28cc02e88f3102e222c57195f90bea3d544c98801132224744c68c5907ea56ec25685ad213e298c11e81bf0c4e10bc2a7807d05f54876314885116e2116c70e94910c7a1c1490e56c7817205dc07656c58b4a22c25dfcb2b2afa2efab61d20714ea3ea4553518395c22b8c1f78a7d14c651b46319182a19f433c539509f95c22b8c53e8ad3213e298ab5dcaab15ae2b4c31486b6ad731e648d5c55d02a517065568ad31f522992160c801229d054e16081532356398c3ea87d105d21704b0c96b1882206943ea8e630f561acc2e254f1a9e25a8e63e960a97432e8446456a183e24efab4eca89156e2c445838aa1184651c2abacd6114ed53aea758adc8b830b040a991ab0faa1702a9bc79b025a16c28d5c2c102a646ac2b1896d8d261a6c34c896d2a6d553e5b0894d0eb125b634c86930d362fa4aa78b19163e568c1fd8a8512da0be4aba554f8dc6553a324c7af0c92001ab4ac0e318715a1e1d98112abd32b749e794eaa4eb058453c96a32b5659ea8d5c56323561d14160815324ea08f435286a125560d0455989c5140e290c56c8b1716062a745748ac7080631448dc898d131e264c4948891113a214c714880107660d5c2ec9297261a4b94981927686831d141a092ab96222c1c31496a0a4eb46ac16081532d0e1a7c93a92ab2d4549d6b4e8b109dbf2ac454d8b0d15ae29a41fa8fa89c872aa454995e91f5229826d9c8f911c2316448e857324ea12e2356c6290e0e1ab476f8db308b61534721881d155959fe7e5898a9dbf2a5cb3f8a929b672aa4b4a8db28d5b2b4c76f86acad47058455956a195da531ca618d80ad3b46ac0a996870d3e2adc5838aa115123ed63148fb4ad0f054c16086ab0fb646ac0b09615a6b62ad28d5c2c102a658548d586a50702158ca888ab315b22c5c5818ac715d25324201845b0a9a324c4c6899111f2238462c891d0ae612e4a1992758776189c061803f24e946aeb0a81530582113c35591ab095a2acc56c8b1716062a1418784030ac62c5c5218a07138a2ba4a64950d131a329c62c88530bb20eec6b7862b0c5a040c3f4880705f20d7c2ee804514920942b0ac1530582113c55b8b11160e46ac31486a50ac65a1c5655511ad3a0d061a08ac5161a532c70d8ae6868318a4a888af315a22b8c903845b090e1534712912f11be23744738c6b173e200431e8d3d0cc60d049b955118e0e54445569615155146fe8df8586ad3b113c55b8b07159618a4b43c44f1f9a2bb448194c719f959fe2fa8df0ac53546414f56159dbe3872b08c2b9066958164c68929173546ae0a982c1089e158c8d592aba5562af455895ab14f14aaeaf08e6f255656ac96fc2f913b2286cb0a8d4506be0ed41db889f113a38a404a88b925be39728f5c7070bea47aaaf0ca8f150654463838b450c523fba737cb0d299639ba955c6c51ab23f028d5cab7160e18a4955444f8fb6503a1bed1ab0f5d0b062ae94d30aba113c1be815305821a6ca88837d02a658441604995932a4bb291dd5e1096d0b062ae82c0831b0fbc0c64e7b83d606125a8c4871dbe3272160c563058121f691d8aba8583113c3a2837d02a60b04352887d15762c2c5468aa506b20884611931290fb054c352887d2c0a2c1a43ec1530d4a59fc36385db08b32aac54a8e7b14f90b061be962929c6113c1be940d2b8618a443e83b90d8e1d144da8a3313ee2a5455f8b4306ae0b044c091e723e22864055816308a211645a8567f8c522adc5448fb5154159e6006890ca937538c3529601281a570c36386290d4a4e744c08929189e18f4a4d84551b2a18a4ac18853062e0c2453b8a270bba2922b00cadd2c022aaa725d4e308f6176c75c487d8d8e18a49ce898112f624a4725887c9d733ae455554f9acf653d48c3967929f22c32b3dd5e3164959e66db83bd153559be59187071655595e58387071619568604795a0ac972aec5708b2b14e62a94b1dd57d1f5158a65858e0315c1113e2ae844eac331f443e694f31b79559644e9564ac0b58145584ef7807a022cb58444f82a60df4227961915762c8c34d8a8d0d322b3c5f482f9044235141af889f1c5230f412481e11ded58661be844f02a6584634d85db2bed58265bc8668abef57ec555551d801e5472ad1c7cb15d5553e32a820d040a4df427b950f0e8648daa94cc592cae2b4aa90cab715da2b2ca59c4031b2d) (ReplayFast.packedGroup 6 0x5b7486b870707ea51ba9aecaab14be2a44067836d1a1623fc44b935d20715be6371865103c22d14b1e898d0b82224462c971b29bf0ecc46452758682364c37991ab2df25b8493a94deadf30d046c986f3279b3b7c3a293832c7a54344c6899310a6200431494eca50f5c1455b43419b263d4437980ef23562bcc5718b1713b2286c52b8b2506825bbc5868629279a2b442ee85d9090e37c422d8e250be617dc46f88dd18d62e7c5ce863d1a7a4a1c70e53cda3560d0425696cf27995bbe3718bab0ca14f366c98a750de62c945718af3230f06fc52b89d9157a481c69a836101fa228444e88451172176408f9297085a50548c343419b2603bc7a886f3235654b4b8496e106821b8cb7743419b261bcc8d580ef2a5a5c24b708341162d3d466c991ab279a3d443ff838507065392816c3f5168a40b48964f519ea22c3a937c3832df13d468d586f31b264f34b868ab50de6364c58f954724de58f45a28635131a262c448889d114e5c0454e83b3149a4bb446488611ea15c0657593cd1b261bcc58f926f2a8e2d144c6889d215e5b543e5503b913a1d1454a97012a5234cc6848abf01e640ea9e6c563156a364c9e686f32c7a2c7ca86898d1326316440097172e3229942e09715282a0ec453f971d84165342b8ccd930de658f458f950d131a3164b8c8a6c9e271ea47898006ae372974b8cc0fd07755c5e5768a6f298e35ba9e6c5631b26530437997112a8e4f3455a571594ca0d848b4571395a634d4531571195e62af453a830f241a34d2b87c50f0dfd5c361c18b1f1d86568ab85ca6b14d2146c9f8570995c65c0c55e570795d21ab457352ab956e0c24955570587ea53aab81caf313b2286c52b8a75154e52cc5925701952a0d5ca36526faa8e53043a2926eadef4b444c64e6f9cde2a0a379c0ef276e1bca9c6c7db12551bce07791ab271a1f6c3d587af0dea1bcc2b481790f32171473f83852b7a0244295945aa71b158c9c656b18efa3c9c2aa538d81de113c3a28d93270658f4227938ca7072ab455e938314bd364e07787d51cc61f4417496b11b2517062e08a96ac332b4c54a8a63229e318c78f4d9381de1f54b0c80ef089e0f543b191ab0faa1e5c3cc87d107da1d144958d932e024e3656d8a9f07665bdc5754d9386aa0e142d697031b262acc5588a9114f24e3422d8aa89b275c0c54f94c10e8a0ecc5828ac91b262a1ab81d6bb15b15c065558aad2dff2a446d78a5eadfb21240a24ec99d922b4a5aacae116aa2a92778cef1085d03be2b180eeadf7143c327532f840a4cbab7cd5290fe22afab7bca6d16d3033c1ad8b68ade329045464e0d9c1a2c72b75d6f11c19383e110835f1c1e368a858c65103c22322706c6db0c9e194417dd54121690a3e1ab836114b903be17d80ef15762c54578828f16565334abe8f551b2e2634567889d18b2160c246848f14a6285c4ea830f1c2e383453983550fe11d763628750851f46ac17d80ef0eba0a3c8588b23162a2aec2b496eb172e2a340f0835f05f23514110889f2deb30f412450b196462bc455d90b1198b0fbc0df80fd06c234d4450889d108a22e408f9415086200fc54682ed198942c6b6d8a72851f2e343958729051e36423aec0ef15c22c5450b89d5157616dc55283090eba2caca66957d1eaa26344c58c5910a6229c2ee805f0c5e18c489680af216152ce1d98309037e0db47d48cfb07e60fc4446889518e630dc48e88b71d2210cc59d82f720c11d7617d91ab01de2b845528b1529662d543ce8b2315762bc41f78daf14e616b43ae55f7a5ca2cea3aecaf115762a9456784870a9a0fbc1d98569172e07844648893111a325c5a5875d0cba4bb2a59ccaf163903be07794d2a6fb1b6c32786512a820834102937c81df57dc07795c30bb652cab79c3fb1b2d5bc636d96ef8c9e1944aa0820903fe4df2a59cad315c652cc55f56e59cba0bdca3e55f78bb603bc17d95f72dc95bb61028b96abef46ac56d8caf2bee5bae10596e98ad22e5ab72c0ef2dca0beab73d5412b5356a405b86c0adcb2a545698abf090e2aac8d583ef06ae2b6c6578add2c7215a418483b9172e07845d193bf1126224464b89810e962d02b71c3850f3103be8d580ef0bb65b8cb67c5ad2d9d5b8eb698aaa81df570c07791ab02c25b7cb70c5ad11615b7e2ed96dd95a62b8c54a8a6307ea45448128c92adb70e0c3f840ef81de570ab6cd4f30fa503be17d80ef0bb65b5eafd96d32dab0e143f856d387de298c1b096d281df46ac73085ad0fb21f4417d91ab0f322e343958411033e0694077828f8fb246ac5c6872b195e303c11c856b0ad2021c1028b99051e077a077c3e5070e15ac2b480ef010e07fc0c08b98ada72b4c53190f12da3318c69a56cf87061e72b5cc89d061e3a6c4298397221a09e41149216a43b260444e8d35861e0d8469a498786e2261a479c62924190bee17d88f315762c545708b23243a2d54552838107062a3453983ef29f34824a0a4b5595760ecc5aa8a73070a3d0a90ec8f316162b8455d82fb23561e748c18a731b52158c701c36107de0c3c58a81bf1646294c4ea8af11c062dbc07e84ad1142227442288b90bb2047c9c4842d252e461e02383b522c1460e58a85a50b5a380a6d4cabb154a2d5457048f385f623cc6d483810bb657dc56c4da9a9c636a42ed91ab0f3a16b42d282fb15b2))))) (q (q (q (ReplayFast.packedGroup 6 0x5b4c16096d72a2a2afa160cadd0f460b0456b96010d8e392c8f3949b0b5a3b6c024844d0f8a138427293392d73144c2ab567b9fea189a22cc7a32b8611647dcc5db061217a47dc8ae288b353a4306860f0632176c3ec871d0f9e5b4c20882db08b2031e7ea80c688b32b5c22c86a10d3e5aea22cc7750ef61b145b58edb08b159562468d80ac7b349432f858886830fcc896431f81de2c4c18f8b1b0c522ae456f815306320d042ed96549fa74184664c6cb03e62e6a18fc0ef15be176c0778b1315de2ae418c8341159a121c2db8adf1426293c4e88153164e58f45908cc92caa116c71288df18d62fd45ce8573019205c418f8fd2acab2c9c7638b08ac7b16dc0778ab924560f54664563788065ae29c4c35f271154363da950ca6430de49904b69860e2da2a3ec09928f9564636e88beab131d1cac445518e5a154491e8c8f0f9a184c04f82e10d86542c2878085263619f2a4cc34d020a040ca4c5277a61e49da952c36d2549428eabc90a29a37310468d4d559f5a3552a39c01d2dc94c561b694729b974c3c6e5497999fa25e24d9c033136542a604d93149def0db48544e9da61e3a724cac3571329311e01b8ef68c0f181c6234393891e0e4a4b7d30f12dd51f600e947c976b0a245da53c984424f22526c3191499520600b9480a6ff003c9bf4a1986122862699c3071a650eae39a83aaab131964b1b553186125622a90c57f023149ce2219272844b20444078b3b044a1f9aa55c50708c151be14d82a31a2e188c3ad53cd8f0a25ac6398d0703c20dbc4ba8801214a25c449b8c6b06120ecc88080d1019227ec51b89b91052122c5738e2315d5122e9fe80cb03d61b2485b880f0e12122c3f351e38132026c2194e238dc619421a0c3411c4603bc8d585b713a2284c5278b1315be2bbc5518309076633249e685dd23c618a4317863116121b8c328864f03c21134191888d112a31cc4528c37180a22dc2b990a501921fbc42781452a6254ea9e6c3571545089638582250cc9478e1d9830915be2bbc5898a4f13a216dc8ee86e30ca2193c0f0844d08c60c8c449889518e630f449b8c05116e15cc85280c90ad625740e381ff03b62a2c35e8efd0e0a52aa8eecb2107660c2456f8aef1626293c50989d116123f4c06483251126223444a8c7316e224dc61b8c05116e2ebc2b990a523ba2e6c3658829216d47760f9863b012a42da7e9c3b311d31244449888d18e62dc449b8c37116e032c5d785d9214a1b2c407881b10531c2c004866489230ecc18483251cd207cc0f584910bb20ecc407881111d21f9c24688291172429441389390cce198c0048f518e122cea413c881104e160c2f984ea9053123462c8d9510522ebc2754e23ab8603bcaec8e2311e216dc18483b306de1e242ed896b12d225d458a89d5142e294c5788c73114e30dc400832521324294064836f06122cdc31786310fde213c0a295312259388e5708a9506de47721a0c0ef23561d1c1a08f5107aa1b747e989ad14562acc55c8aab155a2a4455e8ced0bea0dbc4b5896918d631cc5f28c370776160c2ee848f2556388c185830d19260ffc51c4e2393de28ac4d687a302022ac432881e11c4504068f193fd020242da955c3fd0e261f027e9c0ef06823d441ea86dd235616dc7e9922aa1f718a494e4fd39fa62a5c55385f52b213f4e1b7878912d6317c6398d0703c23f4c87d8b170c521944586522b93a2284c5898adf15de2a8c59495df06120ecc1fa8f55131a262c62c8853114e0eec31786312a76177488690e11f853d4655a8341153e33241b7878912d22f94a6a8309166e2c7c9b594c0999303bc58d4341ab8654141a0811101de16dc6648f50a4271b6cb2a4cc991e21d1c8d58309076653fc1b787890bb625ac58a89d5142e294c6358c731a0e0c9484b81e10192478c6648b0aa3c717649fe905301953d4656f8ae1136a28cc54a836f077233b41848f0f12d631cc45385e106460c942ef82a30fea203c427883310ee48ac06a8db3815644121a0c0ef2b860d046c9d6d315c10d06379834111e3176c552434186120d02379c5db14e50d062ed83b323762c9a077c56301dd0b1657196c3157903be6c980ef1ea21bcc8d5834111e23b1c16291e325562acc56c8ae92b0e53245638b0324261534a86845b070626346d98990a5571bcc0778f511b260d0447891ab1d8e544416252138de603bc7a88d93068223c48f191ab1d8e1e0c93a51e3aa422c42162d3cd0222484cb8386ad156627145038ad9153a561ca648ac716062934a86854d08b6263447c88e118b2478c2b984b9218e0b12356d7070d5a532c70d8ac4a4274aac5504ec78dc6193cb73865091e346ac90996cf235603bc7a892132dde12b41a08d930de61e0c478927515662ab452f87070bea3b1c6df5275ac7a3fb4a8694c9131a3164a194fed8e0e2d144c692751fda2b9a93ac707168a264448e898d18b2365444e87070bea0eec7d68583048e123c69a970a91e32adc4e68a0f16222b745768a6f298e2c1c31481bf1eaa26344c88c5910a624742ec8583062a0c5c3138e91091a1fa447852138682364c0778f510de646ac93a86e30c9e194423681e12d7a4d74b7085ad2cf6267c35e86c10e0a14dc90884e3007e05845568a790bea0be46df8be524260dac4358250a6bb1b8c327865103c21134943935d2df2) (ReplayFast.packedGroup 6 0x53c4319823d1db6201c4318ac7008608ac2a6845b25da239425c481d818e534a3e5cb2b203e2c8a248cd851e3d031e06386290bd212445568abd15621f2c7228ab68f974e34ae14491818e3d2c3148319103a3d340b0849108f62b9c5758af10d361ab63718e23016e1af2248c0c7063220740b084910c5217a45b58bbf17be1ab434d8ec70f962c7a356cb0d0d5a2c1a5dfc31902c25c0c76f92871eaa1a6c4c6899111f2316448e935d1882464c7d694b314d92dae18c816109222dac5ef83ef0bb62d565958d97159d20760638629103a4e349db94c0903b0c6424881610d4220745ef94e12dd657f240ec3192dbe2efa248caab15a62b8c0b096dd07ea2f7c6cb8abe818f183c30686290bd220740638b550faa373c2488ab1156a44549af4dcf95ce2bac88a944e892312443ea86291b9e0ecc7db8ff3222a583c58c4fb78faa18a45838fc115063b6c5b18ac49b9f0034008800f121a405c4a344918faa12446e786291f6e44545368a0b1392291ca5951158dc61cd4a8587ce9f6f29a450189c1147e52ca6e7c00d0022003c97888c7005a22cca594b55818e20742f495c316d618a42ed8b5516152dae2ed8fb6818f2074307860d0bd23e94ae187d90c52373c063872b05820b6c5b590f78bb62c2a5b5c6931faa1dee3bd8b6b0ee9031e3ec800d0022003c4a380c712193e963ec938d1ef34d6ca604dcf8bb62bc4afb8a72903b183c30686290bd22aac56d8ad7103a2b845a9c7d5202d207622c876d15ba1cd456983192dae58e455f95bb090e240c4838c2f19c62d0425886c5089a528cacf8b648edb266c1604241863e090455985e90eda59fc58b476d95d2183c30680a315660ecc1848ad90bd2176c58a876d0faa2c4440e9017161d20765218ab3138a281ca598a6b0bba176c58a87d501460ecc184831916062c3c39a87cf07de0d5c455808505b653c41c28edb158e153422d8bef03c207ac0f98267007e12e446e8c370bb2431c5a9476d962a2b6416083ed1b5e0d5c535938d1f72392c5818dcf15091166006801129350b063ec911484830c7c2f482c1048211645568ab7103a1db455e8e458e0e28ac4d6830707f60d5c6df898d113a3164972834b069a160c11482272b4d1db655d85e90faa2ab47228ab11faa3fcc3b68aa914f2241c24395ca9c8b28ac4d689ef1ef120761608abb103a0c1c9c1481d955617a452f8aad0faa314a248c31921ee588a22cc31f0482116416085e9063212447228161103a2f7c7d28aed15e65c1c4b68ec72b453e96b3f8b2515a22c7c6f88b0d12da3b1a5efc5ad00921a947c0861d03560684765481d86325c0cb8287071039124618f824108b20b042f4860d0c1e3e942488aed15e21f541d98bdf1fe657c25efcae707661f54a278fc114fe0e1476d8ac10a9a116c5f781e115d61cd43e7808505b6099c01f84b92672237a248c5b717be124281dc6e326912f7e1d98b550faa3f547f98bdf2076121c71e87050f9e583c371950b082140ee7e08a7a97bf2a24a61820296ab0ecc184831916aa1fc41ab90d51206241c6398ce3064a15c41974b6399fa316448c890719c638a42438df10a9a28fc2ec87ab096e189c36294731a7d27a60068011001e24f2474cb071596116c67e9339120512461d9831920761f54aa288e906ae17741d9830907de3f044558a23134a279ca4e8a83057e2f7c5b1849091d308f476d830907de0d5c47489e9158a240c483890b18b2121c2a68c7319c6200448c84b70c4e1764986947c91d30d5c1f783b3061222ac2ee8df1136228bc4f988e8aa8b0ecc1848319141e292c58383ef2d3a0d5c45585dd1db62b2c67e890318d655143d5503b96462d545858f431be2460c7568ace9f4b0c7c160860f0c1a090422c85e91f6e1f543d783b11f4a1f5480b94a69f4b1f5418c903b0b82513c1f68fa50f9d314e6298a24a0770eccb11835706124394afb903b14d157de1d98a24a077287c4f192f107de0afc5ef8e3d0b061c24481890b18d6228c7e995f697bf0c24247848d2932226c44e8c6b11723f4c5ef4fb793aa294c5788b23142e52cc53944598bd20c6456e845915c60fd47aa96dd131a264c400903a88b30b045708ad30faa11647db8fd50d6e3fce1c28eb29f6f17a422c87d515ae3edc3d586c51fe5526e00789609fe72b4c55f8487136a28cc18483ef06ae56ec71e890312161c2463588a30c7a1144a4c4fd186ae232419281eb1fe53ede76d8fd114f9090618f82c104823edc55d533998d649827dbc7db2c29266e36d950a84830c7c16085e9063209040b0899b1f723916b3f8b2a93370c24b888fb71969090618f93390582183430787d904821a4c9c68e610f322bc4a4d85ad070a09ea120c31f05824ce418485e90632580472596bb1f7209045738ac107663912120c5e905820c2499c96bb06120ecc4cd8a0313d22b144e08a3f1506177448189071216121c1b58c7319c624dc4008323128a115c33390a5101e002412093911035266e3ec899aad772bc4a8a8aceac031f64307860d0bd25804a4d499b8f564d6c362899b150d58661d9830919f627b452d56018fb20ecc9ad94a6a9370c245398d9107663bdc3958dd0a6730b0457093b715b53ee63ed86a12dc5392e34f85ad1cc1116618c83ef2c310b063d195c31f72176c306830908b217a418c8ad315b6)) (q (ReplayFast.packedGroup 6 0x51dc5848b211626284c52789d1063e2bba1bec33903fa598218fc30f10aa2144b2a8d8111022dc449b848f0bb2161c2ee810502062de411293f10d961c2c5cd81e9147109ee1be88be81df536c06dc0ef0bd2031c2db827b01b6281c56c89c514862ba45598a9d063e2c443b68b1729a63d544c6898b1326227462c88a710020eec2c185d90bba10f4081879f160634ac542932324961fb41da88128f3f18b493387ed101e21341da911c8edb2a7447295f2863f2b6422795f281b709ec07785e9018e18a406d8aad15222ac455a831f156e1db455e8e1b15521a64b7795c28edb570c35bc7d51d11036e13d862901de17a4063876d0d6e1e8406d879f12da5bbc58f8f5d131a34ac968479f95ae2b9c5838b0d2afe365c562895d1cdd036e07785e901b657e431490f70fbe0fbc3bf85db13aa294c50b8b2b20d21f2c1c98e17131a1a64a1e8a7306aa1e7a3d0c0ef154e2a5447881612ae22a7c4b68ec717be4d7235bc76d01de183430787a10d6e23963ea8e890c92530235bc0ef0c1e18342f495f911ca1adc2ed8b23163a3a8c53983832db6435456789071216121c2a68ce3114612c46a2844d18262a3235bc4590d6e2b82472c62929c11e8654a9571153e43742ed8aa50faa44523b6c0ef0bd21db43d0844f01b657e431490f70d261dfc47291f907de176c4ea8a53142e2cac5468f5507260d7ca1e898c91cb1b1436d8b1d18062c7a3d0ca9511e24e34ab8476d81de17a4306860f1f4a1e843ec8c0f11ca23a4575876d289d23a63ec8693067e23a43b68cc59d4629b2474cea325e12396314877f29822c2c54195c10e3a351483a889a8f4355c454f876d21b909ee07785e9018e09ec55987a10a9e2c5a3d0cad9153a176c58a87d51d122c3a13dc0c704f62a445568a2b135a03bc2f4831f156e1e8455e870707f61f044c68c591b2a0eec2c1848f091a20765bc86648f43570c3ea8e8915690c7e22795c284f7031c18f827b11d203bc2f487a1103a2a5c5798aed196a263444e8d4514fe34ac93a8bdf2a21207666280c701de0c7c474881d0f4217a4472896d2dde2c7cb7b8cb491cb331406380ef063e09ec474881d0f423d342f48e6f11ca578475c8ec31dbb1b1489f4ec3a3d64b7a75ccb1f2b1237ba662c0c701de0c7c13d88e9103a1e846628d2b870203bc7a5896d04164cbc11d826924e20cd2662c0c701de0c7c13d88e9103a1e842f488e52a2225762568bdf1fda461c53a48e58a9e2c9240ec5e911c91e8613d88e901de17a43ef88f112ba20741c18bdf0b5a480c3d086991a5657fa474c27b01de17a4306860f198a1f544748a971d122baa701c3811db923a675c8e890c9223a4a168b191d46287c4f18a5b25e20afc70148e987021e6435288e916c62b2275cca2713d62a8486e82bf1c0629dc7518a5d1db63fcc5498df115353a8e6b78d851a693316077860f0c1a09ec2f485db15e2294c50b8aa51b222c8c15f8e03151a331486a8acf120e242c62c84870a9a338c45189191c7a12dc3138d350e12010c0db8ea29c070be46a2835f113e228444e8c3d126e220445c8baf12f234447514cc595e22c8c3528c570b5a29cc6628e03161539169008a7e84f703bc2f4827b1c8a113c472caa711ca5a3a722c8f10bd2257440e838316ab1a7c761481d87de20745aa8af0903b11ec187881c92bb176c57890cf165509ee3ec827b089e436213dc7d901de17a44788c0f12ba176c13d8af092bb1f6434f879906aa257438e87cf07da176c57889d514a6285c1878e5092bb53a457889d514a6285c1878fb6863f03bc2f480c7152a0c7c5718f55131a036c227895d15ae2274937971292bb2b8c1fa8add0bd24e1431a8f55131a54a455f927517be58ca06dcae301de17a47aa898d15c2036cb65926f2da5036e077895d15ae1a4c56d937d0db6484c327865123f218742368463040a083484f81ab0342021c03883830b5a036c098495d95c20ee457180ef0bd23d544c588a7185e26344da8a330b6e502c3d385e10a12205c407887f10920ee4b1b8ae2863f0c7c57087d51d122b6a18fc0ef0c1e183422c831f12ba2b5c35bcadb0e6a2b7456983ef2bf61adc187869b04162afcb1c90750ca6121c46f8ef292bb2b4cb6995fb0d6e0dfc75c46b7ada657ec2d68c56863f2b4c3ec8c0f2da6392c35b40c7818e2c4c7228b1b0c522c2455c830915be2bbc5098a4f13a20c7c2f483190b6e48ac1d9860d0c1e3a0439a82bf29fe1b8ca51959f28ae56444ae8b21014e0d5c1f78fc11f8622d4446930d0fca2322722c0c715be2bbc55c8b13149e274418f85e9063216dc91583b30bb618343078e81164e0afc7228b1b0e6a1b8ca51959f28ae257405383ef1f86223446481e11fcf442c7114fc3969630dc97292ed0b06089c51c4fb787de3942722c0c715be2ae42db83192456176c593917d0bba0d5c8ee4dcf944a29d25dfcfe7161926ce4d9927e96d759d44c648e5931a1d14429481d90aa2304440898b19fa3d54568424199f629a2063c31f0bd216dc120877f018e281c56c89c515d22acc40e83b311ca2c5cac38f550bba26344c58c59114e0eec2c18399072e10f4870910d03aa3f0a472cad90c1a183c3ea8fa501462c444728b03222a2c3a472ca431566271450394b314d60afc1d9877f063218d43168e7d0e6a1f3c1f683571156) (q (ReplayFast.packedGroup 6 0x34fc387870d1be1346e22d81f112524c7489e90bc96af2a1458b85f50bba290c50389c516ae263468d4df18d961d244db8d3d836e189a68dccb5162d2fee4c6895105f217d488487c10eb235841fe86cb1fe92d5e17c81f106d624a447c8ca7112231648c68d1b04a2160c06480cf008a2014403926727be10dc32049b1962e17d42ee8a07138a08f44d8854d16ae24644a8898d0bb2189c0db84210e1e1c344db82f70d9634fa210c7c108421d625abc45b125223e44708c591a1615cc25c90c70192010c40292670fce07ac5ce49b1962e17d45638f5d22fa29aa28dcd550c5243645b1805f20d2146c5fd89b10bea1c1c2ee8b5712323eb472849b19a7a12b44d84bfb98822fec6514b579252329c6518b571446358e1b5919696af227431485f50e0e433c71e49b18c5241a44ec8a57151e0dac17c89b1117225445ab85f30bee358c3858b3b26ee187c72e4d6385f20dac87b87590d8a188c6b14b5786d60be44d8891903e218a483485dd16ae1c2c3848df11b8a46346648749102258ac3134df1924a24bc61b88750b0619841244b578bba0dac17c89b112a207c4314906921ee42143ac8e3d0d9615142468811101e201c5ab886d120624cc77e82510b0e2cec07d804496af23048ef8b56936307c43149069125223e46538891231a346c7e98251019e4fca28dc62921b235548348b6322ca146c48c8d3d0bea1c1c2ee8df11f5a26c47284d3d8c5241a44ec8a5715a237c48c385f30bee237c46e8c6b173e3f4c69e93c51c39146e314892911c231646ca8ca319aa2ebc8c38ad10776327428d8c94a30f121c71251658c5243646aa906916c61e0c2569165123225447ae91870bea1c1c2ee8fad1ca2091c8b789a0a30f08f4314906913b2295c53a80cf06da06fc8c385f30bee476c3858b3b103620140238121107e31ac7e951db8c5241a484291db0d9617742fb85f3101e206c179861f0eb1461e53a917d81fa45be6a391b10b0d4596256823d125231646518f5d1ada17d41dd870718b218a46ca8baf047a198c8b28fad12a6466a8b2cd95190a5c2a6b6ca57190a29d26aad0d916c625746aa8a89164a2c446b6898d279e54326b6c1f10c52292c4e68929113a3654320967308aa35b26aac95d16c64364a6385dd162218a452589cd164a08f48b288b9123226346aa94c31596160c22d85d91206241c6358bf519c618f45ce8d0b096a0a8c97b4d5592ba2d8ca638b11164a4aac50789cd095a4f3c3e087111eba29bc0df8f35226e0f146aa51659496273488ac89d18b2442e2c190cf891e433a86cc95d16c62b4c56c8ad721b22b8a87bd1f71b89436656e87070bea18a451989b51b7e263444e8d95193a59cc867c48d1adb0c1c1fd835729312d8e02f8783016a1f543d581bb160a017c3c180b50faa1eac0dd8a9f00be1e0c05a87d50f5606ec362895d16c62baa642c84111224a925b1cadb298235b445c895116322d8c5874c539b5e314c1f693e096c71f545b18c85219e18943d783b1150e0dac9c750cf9cba2a1a84fc2f9150d321683487d50bb217743d783b1190a2b22737c2f30ea52d8e3ea8e6f16c532163528edb0f320d546e682f705e63212834c035006200cc90f4c85a3c629b40df8f35190a204488394a69cdf17a464887051cc535b6a6089291122316458785dd0faa18f48c9845b0ae21ebc1d88ac91b8a35b451180cb061a402a6b6c6a51ada1e6202fc95d0f0602d402f8a9d15362a945508db7154e2a7c7788ec31b033fb486e405f92ba39bc6c08af1162a2b844ea8a1714a659bc5858b231656533431485dd1c7a3944247848d18b23654804805e9cdf1e0c05a8e6f163a407e7618ef11b223fb62078fb69de33bc40ab92ea9f6f0554b0d965a9f4b1034a50840f002259e2737c95d0bb639ba7aec5ad1de71a944584e6f95ae39bc56e4ef18e6a0a1c1d584f90d8539be7378ad89d8713dc3998eb9972a545a26ac40d09a939be3148b432cea2602728c6291c7a123c4a8898d0bb24aac884881b22de203a6c0d1650bb6564a4aec783016a2574695c7db263d2dc627b871f0ad22e54045495d9a4e25745b891650bb62b6456b862913ee28cc4da8bde9a4f23c454a4b7196e22c2a609c357113a316497292ed069a56b42c14b71962a18a45b88b2a980b1ef43dc83ed0e0a3dea5efc30707f60d5cb64495d8f0602d4a6e87d92cce2574307925126b236425b8caf1162a275450b8a53299a0fec1ab83071ca125b627c8289010d25763ec94dd0fa232bc474d4a1081e544a472d6a915cd213608295a68f435b2c57140ef820a040c59e40db86be49fa063c69b23f102d606d80c7157203bc5518aef165202d4aef8b1307260fd4ac08f551316263444e8c590b0612341fa8b13149e274415e830f1c2e52645458a7106aa012418f8a1116110c7e105932f0ed903be06d80c715462c4c077862916122c6caec81538dc62eac88596ee81df036c0638aa301de2c9c18f864902a61f1458d86e3227d054e06d80c7154603bc593831f02a65bbc58d476d84e209b416c823a86fb06fc1b08d351a4e32da18fc0db018e2a8c56f80ef164e2c24577831f0bd2054c55c830f07de21543c08c051146200415e8d35151629c41bf8b1b06fa030c0718573168e188422d87b1159a0ec419980491de10c7e06d80c715462b7c55c80ef164e) (ReplayFast.packedGroup 6 0x48404b8047101a201c95990610c3e5754a634439837e0db4067823d0c6a15c440684610242234c41f885f18e610e228dd38d16c62c7221cc36d060e3afc67d8da7078a07da11dcd4914e900ae4d8802b0476242a015c9b1005623fc11dc847047500ae4d8802b065f24e4422823a805726c419791930c6a15c4379836d0bb606fc6858b230056294c74894ab107a0c1c07e88cb169647ca197d4dd0fb2599c2ed8d011b21001602f851b065e001455387471b2a227421c8a772c260d7c110877f24fd10e662c85f519fa2a4c34c858308fa0eec07984392e35303668581210bb2203221cc385009216b476591cb09c6403c236808f0aad00166ca8571004e0cbc62c88e111f2017c3c180b5071e16dc6208439000a121c67e8e0b2d1a58fc3344571891a30320a3c805101e01140f68250800b31648c988f9188217746ca889d0c6a0c1c1ab92e51d7e176400285730192051c728822124fe295a0a3c307151e288c0a34439804e23e46208d9518b2238421c848719fa3344705968d0cd217cc94f443980be009c1978efd11f231046ca88e1060e3afcb6a8cd515a2051e2fa83fb182500166ca8ebf087215c423080051196040c4108849028d3bf642092e71df92036023880d08c13bf647c8c4118b2227453a8a1f0bea442a197c02700be1e0c05a832f1c1b26c44784df1890e3d4a197c783016a017c4d8851b0e8e009c6f88a5313aa22741978a8d06d6394411081031a490cbe52989d51b2a3164470884100565b5456790d5065e121c70585f3087258226f8c5db004d346e22684b48873123421c86628a37009c02f8df1004e146c62c889d11f2346c02f4b638d26408a28dc783016a34543c180b500be26c45b180270a36176c59186931c963832728cd950436227411092e50cd24bb41fb8a388a371e0c05a805f004e26c428d4b63804e017c5b18df195424e344784b6396c6017c6f8802693670c1c1ab89b317bd37c662c889d11f2346e6208d1b271a292c59294c72215346e47c8c4118b222742ed8a53165653348854b63804e017c3c180b513622d8c68acaa129ba1f64b3390dd1a03183c644c40f0fa12d8e28d8ff30fb257d228dc8410477176c015ca73019e0db42ca402780be1e0c05a8ad9152a146c01388b9123225444c6802b0e121c1c57189b11a022b842ef85e107922d8c11d8a7d06d60be49478e5c84775b5411d4b6393ee28cc4da8abf2c7234fc95f81b7122317dc313423b93ee28cc4da8a6306da06fc79a843307f24afa015c51b005629f46b08d011a922b8a015cd4915c634040158a630ea25b54b1c402b837e2a541b689f7136a26c45708d01276651ac3a987510bc22b6c1f682f31fea3bc4066818308b1009e3c180b500be146c54a8ca7113a238462c802b0f0602d456c870715c626c46808ae10e121c2c11d8a7d05f20dac1e48ad9004e244455f8d3f12b256ec4008621086524460888a7d06d627dc51984ad2c664b948c8824e804f0f2401395d284771e0c05a869b15b21c1c5718adb1de21d1c48883852daa2afcb1c8487096e12c401f844d2892194c0ec823a92231c14531836d12220c1c94d8b6e9223298c1838f710cc23452015c05f0f0602d456c802b15c6227454a891112bb29f41b59633060e49fa488c05f0f0602d456c851b112200ac5719529157e346c54a8f5d14c606fc1b687a30bea210431a891116c632244ae8a33136a2502644cc89226d2d8e9fc8c351169244653188411222257607e81b892231e8c2fa8a33136a16dc53181bf1be225741e2805d1222179a4aec5f514c606fc6f8836d047a18d45b182f712b937c62a5913712a61d4268dc69915c62a5457083c91a92262c6178b410d8a42c2015c51b00562a525b1c7531c6a10ca4aeca33136a1fd4419881710ba316444e8891060e0d5c464832503ee43b411380d502223452015c9b11a022b844ae802b14f925764d88ae107922d8c2f0895c9a031b1456d8ef11796135626a8fb708b12d8e17b86cf1d5526c63ea929892bb0f242ef823d146626d431a881710ba365444888c91d7e07da28dca9515ba146c571826515ba4e3457083c90d26224456d86db2161146ea6e87d92cce1354950845880bf25745b1805f144e27ac4d48a9d152e2a5454d957115422a9c86b85f51c7a146c2ee8e508a37123424789a9144e146a02fc95d16c6017c5868b032996595c4d8898d1b7d26c65738a3f13824454581451b98b2365480483ba80bf43644ae8b6300be146c4dc8a3713f62ba45798aed0c521c1c4d8854d23ea1b1436486cb1aaa24a46808d1a9aab25443ac82f32cca10864c68951123210843134d1b88b615343148929112223845ce8e25097207ac24085dd20c21ec4407880707621f9c9f280429363257428d8aed15d22d8c579870721b226c46f78a7e97f759c45ab49b1958226c44c68bfb12a222e42ee8af30bf217ec5768ae90e0e42144fd8a3713724afc3ac87530c461b2c7fa8f5d07fa29941b6843097f72bb45748de915e52d5e2b5896293632bb45748af30e0e27ec51b89b91252329c4488d95199226c453f836b03e20be48c6821b17a2094422a90551022203c40387e7008a0c346d349b1958208f435296e1146e26e46428a648a3743645b1805f1aaa146c4e28a07162e17d42ee89b1150a0dac17c8b571a3624644a88bfb0bb2)))) (q (q (ReplayFast.packedGroup 6 0x2c9454795891bb51cee11d8207000a1e0c05a83d9132e2c1400994c1195a1b1474c95ef03c2076c99b83ed194a1cea103c9970476081c5b8d5fd0f411cee2fa8b70840f15ac3c180b5000a0f644cb823b040e1cec0a795ef04220ae46564b71aa8e1f0239dd651075a01bc03595092c69081e3c180b507b20e04a688337040e2fecb288cad0a1e5b1c2898783016a05542b4950f0b7e3d7439d49978f0602d4002899716e2342e1448d0b292a1c7c0078155075a5a7c9984b718ad61e0c05a8005132e113c5b84d0b8e420a1ca4a4b718ad22dc404480872a99265e3c180b5000a265c77885690d6e407c7618cd12cb64c9a668cef1001e52847db499784761e0c05a8005132e004c1448bcb0fbe33440ef8d0b04720b941738ea49a171e841c08e8b1a1610723d0c7a115b1342e2ed9183161533463c180b5000a08ec4cb8bcb051207840fe82012d364ab4362850f172a1c147a685c502aa4bbc75d83b119a21e9c4c0897b12522f946a48b1717362c32668d5ff16552f2e144801307b24cdc8ce83ad029e2d1caf795692d35265e3c180b5000a24f42b4856b132d24f61ec8bcb10160cd41c1893c97972f2c10882b92ad23c225e5c3d907020cdcb5b893dad8e310c28dc5692a1e24f211dc783016a001428d823b1795325e0368c96998f194432985152c6a325e0358700847708ec7788b65047254cc612c20509993036035820d17312fee9988071029e594228dc51b0f0602d40028bcb84765412489c98d18b23dd228dc783016a001428d869316c61b6c9418651040a244c1528569127b554420b491388da119c2b58955127a5bcc489451b800a1e0c05a823b0a3654ca4d8c38313612d9634d838127b526c69989333066e083407180708a370814144965f0dce1b94956423b9362017c1ec8cad18721bdc37c814f255a310c8fd8283082e06b40478e7e80bf1b8c65640278caa00e43284005800a57e4002805f0f0602d457586e3207215a45fd9418800b017c3c180b5004e001454e823b161e3bc428d840f01461ccc27b8b952871146e77880cd084b3edc051423b8f0602d458b823b2be61c149c695470dc61aec27a941a8477534c58b938d162217d42ee8d4907f60c1c1ab898d131e26444c98891113a3164714891d10024b94976834d0bb24c34081823b05e607b211dca43138a204c2c18a07136e122474887ed03da109400541ed885610c41d88625184a1ec2091c30706ae4b945ff8325103e18bc31891b4800b1e0c05a805f000a048c013823b0bb61c140f68b2329ba1f645c696670c1e36420f6ca1714a6275455287050e161c24183835703da227462c92e5287a214c32d84a90206162221cc3c51fe907b645c8aa50a3629cc1ab8307142e294c4ea85d90bba2f2c21c8a8d05f208846888b3b20c225140f696f5112510e648c823d087215345b24bcb8bd217dc31087d3257e39025b2c48719fa189c48381b7107f338c890881e8a3703f46d7929b22dd08ee01385db0f0602d402f800502461c14b378b1d0db6484c94186bb0d7a3644095c56b12d9048e382938d136204ac59295470dc6048a095c9b10e0a18d43839589177e048e09186bb0d7a5504140828916c9048e371883e8057481414640058f0602d411d802b000a25440918a771a2a358454f86c51de22f2c6c041238f0602d402f823b005600144a880270a360d5c18385db090e26c45468a410442419c5398669164624e449d86931cc253743ec88811146599c3cc8cfd06963644091812b0bd20fb475a451b8f0602d402f823b136200ac00280270bb627545468a17159e1a6428d8b230fb2392c42fc3870f31146e1ab89511172358417c8d110eb2177431293f908ae3fd211dc05f0056009c002898d12a2146c11d8d492ca508ee11d854d1a921d6417c8a8e8a37009c002898d10be146a465c3c9206d217e0158005131a017c3c180b5047626346a48a8f15a225446b086c5107f1a64197c64f08da506a015c02b004e017c3c180b51c1a0cba22bc3f705e610c2197c02b000a26346a48aa684774e3459294c7279e1f02015c05f0d36009c002898d12a2246445c8783016a00ac25684570b6208ec4d88e611dd60d5419788f511fe2e7c4239535107d0cbe4d8869b18820cbc41f423b9a9208ec0df92cb095a17742ed8b2b0bb24e3459288cb0a9a244222bc4870d361e0c05a885f13623fcc3ec845711ea23ec5cf8c3716c2338c2b886690b1217ccb46824716f1115e2438c410bba0d5c41f893912762ee444088a32d1a115c8c98cfd25ca17cc40695f4907f121c2b88669107e33f42c485f3069255e45bc483f920e176c41f8b22901b1534406485f8bba352424384ad0d36217c49c893b17722204451845719fa4b942f988cb271a146e2ed851a9197295c50d89d9164a4afcb22485f94ae276424385710cd2217c67e963f0b11217e48385db16564e34592883f8a9a325a015c783016a017c0138005123225444c6802b08723524b6a8ad0901b4afc3ac451b965653346df443993625b541ef402b847a00ac11d80cf06da06fc21c88f511fe2e7c61b8847112e15c48c98cc71a8e048407b8047100a1f9c318830b0cca07246d34439847606fc1b680cf047a18d421c8907121624dc4238571181910e62ed8c41047a18d411d80cf06da06fc68585d9089a146c21c8939108a) (ReplayFast.packedGroup 6 0x2c6493a8b04865b53345788a73144a2a9217dc569000a543c01e8a151dee555c70b41fb8ac607ec0028091011e0cb434680a10a621cbc29d821709360bec2b5856901163b4c5c983b1276a11e428a8ec5195a5412762cb1f0cdf2a7c58c83fb150e0e8e17c8994865b15a41d1832c8a7f52f465a432d800a07ec1969504874700140fd832d0ad60bec04584770a7e511c2998e0d0b8a0e8c1ec919d1d890e8e0478e99038211f473b8fef0d1e19bc02783a30f5e1e3c3c881371ad94b9e1838a9a9fdf14ec10b822f1da60ec43d4879906aa2c7c3628a9f1fde2bb4a63926f8b062eb465a4fef9fde0fec5288a869fdf532c1838d9c8a7f15ac0fd808b05f600145c9853f07b23b1229fc1fb011e15ac002832d0116043c7f78b93009e0bec29f866d0a6e17140a78e7703820e8c6c087ae87470f6c1d193ea8a7f07ec047856b000a0cb4045810f1fde2e4c02782fb0cfa3b4ca0c83dd09da0704078853f0a2636043d551d795c62b445538a8f14ea261c5864fef800a15ac0fd808b1726013c17d8477065a023c29d92b10ce6085c76985c50e0a14c408783d907ba383473b81c10f5254dc1aa8b1f07f654f45e5432d8ad61cbc2b48f7b011507ee0fd856b0fbe00149378fef0d1a1e6496f8499120209f43a095b923d6475c0a783a7065a592296fc6790ce60b9c3a04fef9fde4b462b484a49fdf15640fd82fb24de1bec2b58569000a240423b8dcf0e8247ac8eb95b9029e170c1d385171fdd49be2b580051f6e15a470b868d1dee00f47bd8731001d3bdea3495ae9c2f1294ad787312a9936063c7812f1ad907ee0fd82fb000a15ac0d18d810d1a15a4480827d0e82475cadc83a707b64cdc10a427d8cea08cc0ee827d27e9360600281a30ad607ec17d85590ad2129423b89011b9e1d048f591d72b72170c70693371b01373e33e95af03ba09f26b6cf412c4107ee002926f095a1a3c11e82fb0ad6068c2b48901172608bc23e86750e0a1d0404691eb23ae0b74b0b814f074e07ec5c38071076213fc89c83551dee4a6c6e78e17060e35b454b4e1795ce38645864dcf9c2e373c94dcad31c322b8a77bd4c72c462a826e7cd6d15e62a5c53283fb1ded35b62ee8e1913b2286c52b8dcf154e17dc2f986211ada4afc45c84329c3317d470c4e1795ce2c34a658e1714d144e63ce84c704dd068e0d186e909ea1ec489c85c4a51f1bac3d8526fa4de001293ace25159149be2b58569198d472e33c8b830ce5331e34784a517264a3a17dc563000a1a0417d87df0ad61e648e5808f012214ec937849b1faa545c0508b9303b21cbc6638386a4df0014340929aa397001434082fb0fbe1e642b592d11faa472c1c3856924de1a046638205120149be152846d0dca33cca8c51cb85f61f7c2b592d11faa380c002868124de4a7c0aa9275239549be2b58fb70ad2472c9378088a5a300143408569254312949508b9685f7001434082fb011e024429d929b0936507c29892d1276a11b4a8b94191da54b461179516a56314dc2998672a53715ac2b48df52dd114ee33a853b0cf1369ea40951685f7001434082fb1b4e1a04197d29f029e30e41974da78dc640e4327846d28310bee00286812536369c02f82fa9b4f15ac94f814f187219443278da708824a866fa8678a53f171473f850d2df50bee3718e2305f6193a94dc0050d0252042b58569251f129401d8678970f1a941c28b86a50f121c95851739e36263c714954722e54a0e58a8b2b154a2a34b378e41060e08845e55275811a0244a8781ff2c1949be9828f7aa4a3325c6a4522b87f60c1c901c2210e0e2f2a900cae7158a2c0cae38a82a3ef4cc41d0850f0b893b161d483a7029e055ca8495ee85673b143de42a986020aa415983a6a3d7475c1d751dd802e41126e7cae315e6373c55351db8db64a0a8ebc56b050615a404451cb9b22513c22c946327524bc28dacab115662af455b8db715754646355879691cb23945745183860e33ea8bec093085945be32982b90c9d28165f28a04a2cb2bc458a8acf2de229ca89ec3851dd54486b63833aa22b2a745538aa523ae2a6a889c06d00d61c0a885c9c91416291c5ad51099382280c51f8b5aa1ef366465a50d995763514546493f927e0eb2867c77d0ee60b7418050b19a565412834cae114e62a945858a8d130e2b3a82ac0cf0241407e1e48112a013085c0f0826a8a23138c27085110aad3f4ea978ab69ee31ae456b963327093d4e6a28a828fff0e0c3ff4f4d8d4a5b1279dc36114c50c7e34d8381063d3c266898a94807300e4b144efda8fa189a75acaa920ce29e2748c91d1ca3339480386269c972c645648a6d27f62a1a720c357222538363d885172831344e1ab8d129bc7419c714889e9b4f193c3d88467283100162b180049b370adc10a4d81857208526a4c2bb07d5351e2d08d158d4a1e5a0ddc1bb0f5533461fd8bca994b1b8ca0d4bcb9b361eea49ed509074d081e79d9508800b1e0c05a8207000a2bac7788ec319a2596ca274005840e2bac10380050f0602d449e95f8932f378c1a5493d889e017c49e805f089e2f2a103c99715b60014103844f132e57f25fdc7d9181d009601289be96e3261439dc801047733949c742078f0602d40028997040e54141ec92c4840f265c11d8b71040e08ec4cb94c10f0602d400283d9233a32b439d86c5162e)) (q (ReplayFast.packedGroup 6 0x56be1839100ab5b023404883eb1d811dae3b582d70d7949e60249278ab47103c3e9559f809209aaac9c68900c956063788e20a32f289c8cb8a2287d30fa458d55699616326c58a555786ae0d8c55151a58d3a4692aa7c37d14e15516341916eaa6f081432a5205881e05549025533837e0d8465b53e3853e001c9f153198d224c62a97ce8d0f6154a611e8dc69fdb3fb4b2c551395522ac470e8aacaa23216c94942c38a9a57547fb8629178e421433182c3101e121440d54f18c5e5952a6bc27329ad2f3e2438bcea8af2c44a2b8ab2a9570af469a96811515529e06183e98f1225cc42283e8969f1e241f78b4ea93730e403887b1056e1942a4ac40d0fa551ce0db92bea80b50143c2546986fe4f6aa2bc9c51486375458a51a39d32468aa2ac2bb2e1d28a65858aa514522a32a1ec72d287a13e42529231010a0b7c91e87670d7950f647d8f4705c248f2a00d627164539b639c8e6ca7eb1ce498c53f39c6a492a9f5d24b14f54f7e69f8a929dfb3bf425b53cb84623faa9e2cb1b159247f454353a995e22a3455d93a914e5387e7208e1ea76f06fc53453b3888e19ca9d5caf1151a2aec53983ef27535b44a0a50738ea23584839538f8e6e5b627f8c7d91fe14c7698e8b22a7071c8c5c6537d82aa071270fca8d16162aec70f8aa4a4234844288537786d6296a9aec60d0c1e004286dc1cb21b54d661f7935e819b53cc066533992fa226a993c5a718ad4c765378aed156e4c16b6887eaa5ef37b431352eb8c522d22956c4870a9a553a94dc7970f3216ac1c350f1860e43c293ad16d0d8548e62d5925aa3ef2d2458c50f1869a318ca3550b196de318c878503fac162aca68ac5a71a292ec634c8bb081d7121c110836501fa03ac696427d8d0e09f2398c73126313bde25291ca88e72e5c822820f00de11ca762caf11a6a29ca680d2b1088e472a47dc7310d8519b67c28ab6840300141418201011e183c20781551a021f4c76087d50fb21c142b5965b002e0ea41d785630cda076c0ee83d7038a11d41c184a5067219e4061868115b63cfc76293cb11f50806141800504021a1c3ec94dd2cce09f639193f484030a0c00282010c16183413e868d1e9215ac77b4fef951a58bc5674f49802e003c2528f338e723d9277bc28304020014306950f1ded35b653e8abf15ae4fec53141fb83f62a6a1d0d231128d09f614182010c1a001413e83a1001a1034778942f0df71f54a824475870627c213ec00f29421ce413e43a18506080430680052a1e004401d42018506001470b856b07421a3c340868d009e3ccc00b800f08ea1cdc64682fb1cc61e3c3c886fb0ac6043c6b68517026a080228bd6ad0381080600282830e6e3a2c0ec81db040219f4956852d0a66145a6b6c04f1ad93cce2b580050506385ca8b8ef78022395ea2a809e9c2f103497f43a19c2e003c00282830e6e1f4c29d81d92562395c1d085c49cff338c5c743a1829e0e84af74e579c2e003c00282830e6e19cc251810f0a7608bc050804f2562323472b85c5029e39dc73f81c10f2604b273fc14f1cee07040974e578b62395a6b6d4ef1ad9385e14180051b9f00ec6e783eb25fe00426e7c737093e19ca6c0c89d1a252ed6046802a850703c400282830d0e34ac4808bb5199e003c0aa81ad2c365412685c8af1549240629c853d0ce50a0e0788005120215ac5da80170ac616fc141808d035a586c3a0827d2472373a5dac56b01e215a42b18f48971f11e456d4b858b062bb2141c00f05060ebc1f582e90d1a12947b2402b80560eba16cc2dd05b219d25b8c2df05c619d2480c0f1000a0564048808f2a2e16fc9d541fb95ae4b9c12040f183f642c4078466f89121f9a336ce7f065b01b479941fb865a03c469580050d0e07ec1f68d0b0e3641b41448f630cea11f435e814f042e1b141d683b10ac65364afc9401299a2a942c18d8525d90cb600280f10d0e146a17dc4f70e5e2e52078c1fb297203c4a828005065a1a34340868f05f6005c00980f103f60a242b18e1702aa0eb45da866d03be0adc10a91f72c810cb60fd82fb002e03c400283eb02aa1f7c2b187970f320d541968ef725be19d425284bb045e07640ee85ad0ca60eb479f8b1d07622dc43d343a3a07e2a3a196c00507d6055404683ed05120eb4938950107621f7c002879906aa1e5c2b1801709ea4cc43378bb50e0a0e8c23e84a50b5a4a6c2ed832c874719e45c9821707461eec4c6889d06960c1c693466f8f321e5c00b801325423f541c38b93045e07fc263826a85f7001417d85690ad6240217dc0f10ad215ac2b1808705f5146e2b4856b00750fae8e58085171e19d2078c1fb000a15ac28d80170ac60fac77b866f0d1e1a04346804f094a56bc33e81550352067c0ee83ad07ba0f64a0c80f10b8a36045c2466f83f6001428d83eb1dee19d404281550cdd3bde17487408cdf00140fd851b07d60fb410b822f03ba0eb41d883d90cde0e8e5928aa707462a3a1f5d39b05121ec41d6814f168d07ee2b181fb1a5615ac002868707d61c94339849f2c3a022a769ccdd15a53b16582857308b60f7a512d4cd24de2bc21f5cd2b0ad600143438a25002e333c13e800f0e36055490283a9075e076c0ee8679094a0fac0368e7e87d70fac7628383038b04340e281ae9d8b2d547454a258ad600143438569007700ec01e867888f3) (q (ReplayFast.packedGroup 6 0x57c27fcc55d00720014032884d247a0b0456e8fe714fa3bc455587d515c20ee439a83ef061e492c7fbd075116d3f9e3478730909b157400287350c1e183430582e505c20fac91886c30d1a437a2dfc96b12d2230461b86310b0621342c340398aba182c01c85bf0bd2019477880b50b6e397cafc95c329a6130c01a848f091a2cb44b5896912e62fd45a5891d18823eb487e4e5f95a62b8455583b907de0d8c596830f2b4a25ac4b48975185e229c5a58c371002447c1cb83991f0a0744870818488c3118456945bf80ca564472f80390b7d2e163718fe68b7f2e142ae85e90c160afc0328ef1016a1e144b48c3712e624747d68eed169616fc4e68aed16220fbc247848d06c60c3ca4c45bf806a15742f4860b057e019477880b50f0a25a461b8973123a3eb4776897510022d2c4b889371c5225ac6398c6b0e6a3fdc57489b90bba0d8c1f7830f1a8a3e141a695c5044e197c33085bf09162a5c0a98ae7227e1b147fc448b95820c3c1b189b90766232419290a5279a02a4245869d15cd3fde01a855d0bd2182c15f80651de202d43c28969186e25cc48e8fad1dda2d2c4b58bf51882489c3c28973123a17a42ee8969186e161c4b58bf5188200d44ba8801169625c47148c730e6a0afc1b183ef061e3e1408181051a3e2a7489f85d90d8a574cafd85450a4a47fa68fc03507664c34809800b1a3e42da5c2c55d0bd2182c15f80651de202d43c28969186e25cc48e8fad1dda25d44008b4b12e224dc4b58c7318d62e142c18ae9137227ec1b183ef061e35147c2834d0bba089c7fb8a9702a62b9c314866326e63fe65cd904b25a61414ada4ff7861e0fbc1b183b311920c94852930d015242dc3f287090cc53bb64d68ab3155a160c2c383630206041451c863106222cda72fc0651de2182c2ae8039016a0afc2f48ad315b211865558a33136a0fbc1b1830f0f1a25a45a58f85069a089c081810514722d8201cc55d00ca00e4ac895d900ca118423e95910c1617a42ae84c39fee2cb2230c7350c1e1834305906d1ebe50f201cc0650aba182c77885e900721f8c91e82e52a1648c4362847d1fee1e145778ab9164e160c1dc8eed0f4d00e601c8b2100ca157456f860b1de22ae439a85e908c2253445a88dd0bba130c545959908fa08c2261cef115721cd415f84c084631cc41188feb0d222c247128acc89830fbc50989d105f2404c925835f1a222a8c1da913f1fea397a230cc3716962bbc2c183ef08fa48c4acc821720362a2a01cc785098201943058ef10bd225a45a58c3700722adc5c2847d2462085c1f783630cd900e6032860b0e6a3bc415f8ff9155a177430589fb137225d44008969169625c46718e290c1a0d8c1f78f85042e48c433a846108fa2b9c7128ac10d22130c6628a7f00720be4a3d86c50eb646ee6889009876a3fd27fcc06512d230dc39a85e92be513062ae80651de22aac3c2896916963fe423e84c09ff348c410b8fc387de276e1b18f84898315743058ad30bd25732230d2c125a10196306855d08c21cac032800505821f6434382e505b6320433d877b09822cc2032c4610c161574afa806523d6276c05a8fc32bf215745698aad15d251dc54b83630e8a0ecc3c483ef237625ac4b4955514ca31cc5a58a870092341c97682fd20113f0e2ae95052bea182c2ae89db016a118415f85e928ee0d8c3c48969186e27245238b0f156a2a7c2c383ef02063f0a6c9cd9315553fde4b48c370b0657e24edc55d08c210344ed9504998b2bbc54b8ff914fd2cf656f8aab15ae2a547fc8a7c88c311846628b3d163133162ae80050e721a04ae58674967b4fd42ae84610402001430585e915d62c1455a8b3d1fee11d46624ff795d62ad45238a0b13922a7ca398a8729663d745364b3d8c162bac2ae8201156a291c50589c9000a0afc2f48ac91fee2a1c17c83ef061e2cf469f86c51a463cfaa39c2f906120ecc0f8836b143a4efc58e83ed0faa50ba59ec35f12a2256444e8c5910020d341a590c70b063444081821909062cf29fac55d15b53fde34793f488c32c6c305846115d516fe2ee854d0bb23fdc242947288c316fcafb86352bea0c642ae82bf0bd22b6c3c28a0b148e2c3c4b48c370b0e160c67e85dd091e12343c28969186e35bc0828103167620bc46680d311ee141423055fb8f0a25a461b8587020604146b791930b062cec40f882f11b2034c24992b311ed57de3058aeb0aba17a4afa878512e624747d68969186e25c449b896b17ea530415f8adb1882160c2c3919316322c3c58285dd175e17640f4c48d020a040c1128a390d9607a46a955f596361ce430585e90f0a25a461b8aeb2be7160c23e95f19eca543aaf0cb9d09064b4c88555d38a9a120c69f9473a8e6189a337c217166916fe58d8a9f0bd2182c3c28973123a3eb44b48c37169625ac2df82bf1392282c5758b0f0b06161c1b78fdb0efe197c1a592e5020612a22dfcb1b0b7e1ce48f5855d0c1619bc96095cb8466543a337c5e90f0a25cc48e8fad15b62a7c3c28975100225a461b896b18e60afc4e48a0b15d62c1455a95dd0bba160c1b783b3061207ac0f985d9101e204485291011676032433745bf881a16fa985c6912615571e5658cff160d55deb1c8adca3471ebc8d187aa9cff39fc4b851eb8c1617a4ae395768b7f16fc8f555c78c1a182c3078f492a1d) (ReplayFast.packedGroup 6 0x25d44538b4b186e2004641834d06624a5c11381031472130c2f98fe7903620542ec884f101e44343074e818be618bc31887e902064ad432d8ff89cdb15fc72fcae115560fbc1dc8363262e397a476c039081a23b439587d291db048c01c840d28990cc62fb92a285c71574091857f007239b4a8292ff05ca023404895ad19e250f2091c03907420b8c0918231811a024439a86e32b7d048e2ae857f0462048c05a82e30f0a25ac4b48c7316962ad419881e12bba082c85743318072543cadc87d305ca53f2171c331046215fc2ae8123016a0afc2db878512d625a45fa8b4b186e31048c982e314962c4455b8363061e320c77691bf0b050b8e2ae857f0462048c05a878512ea20044b88e2905c6027404d919b14561d6c1b183ef26e50b8e2db82bf0aba15fc1188331024600e48d580b505c614943c28969186e464c4b58bf518822d2c4b98e810bee17cc3fb881f11da209c776c5f307de43f400188da904f2fd46208ab10c5217641b19563138e0c4452a8a3908aa209a740c2bf0aba15fc1188331016a1e144b48c37232625ac5fa8c4116963a02292c78512d230dc8c9897510022d2c4b88e2912d62fd45218ab30bb20d8c1f7830f1a6a320c1a68a6b042e041408188db0b06251c2a284830a4a40c43ac8ac7150a0bb4024837f04dd251e620894716750b8e3c2896b17ea31044ba880112e624744b48c37169631cc68f8eed05c602645138d0914550b8e2f985f706c61d143c28969186e464c4b58bf518822cec17195629ddb464c2bf8fad1d03160c9138eec9a3f0d8c3a28a4315662a741f78c8325ca0ecc45588db1a3e160a171c3ef1d01048e7788b1b00725254171870506623bc41188fe7161e2c643c28969186e464c4b58bf5188225c47148c73081a4cdc77882bf233617dc2f98a9f25fa048a7fcc5f71676187caea90609fcf08c4198878512d230dc4b58bf5188225cc48e8b4b12e224dc2068039292a0b8c99b87051de20afc2c385831f5a2c3c54f92e51d7e569a5bfc0390fa5048e5a58123153d0cc601c833107431cac5bf43318aba0cc4118803923562b7c1d08adb0aba2aacb778e23152a078482b4d3786c61e344b88969126e2d2c2b890fc8743157456f823106622aac01c91ab074217cc51982bf13ee17dc40f880915b226d42bf809115ae1e1456d897112d21cd46718b4b2e260fbc1b18d451a6a43f4a368043086a34dc2558abf00923e9c3e982e10d853e9e823947887430cc4118855d15b22b7c2bf82bf08c10cc62ae8ef115b508c601c92ff1c2e15a41d08e3f04620cc455c8b210ad617cc2fb82bf1426293c40f8809167602442bf873905ca0b841f6808d01123d24256931915160d7c17c8a1313a217644a388b9194e22740ef8d3503c259b2740c975100217644a343318be617dc048857f0e720b94a1883ed057e16dc19880a711b5251e94b860c91b717cc2fb83630f1225ac4b4897517ea229c61b88011882464c94b9579102a2cec40d884f028a182c1878fa70c1f0ed4215829307291836abc92bf10220ed4215460b8f1225d440089711c522adc55885d90c662044a3786cb1aa50cc6048857f0e720b941f68659057e0234044867d038e3d2423e84ad26324ad43fd833089830ed440843318f0a25d44008969169625c461e803106c603f494b957900fe2cec40f8869101201141988f850456517c8304331aaf229e42ec945f102108c61d0857f00724bfc17283ed1c7e1ce470b80910662005405394310c1608c423e9231163508c670b8ab90e7238fc59082bf0b06241c4858e2919c620042ee8b1b04621304545460b8e720d8c3c4896b12d225cc5fa8c37123a31042c18fad08fa48c459a8b1906c61e244b48c370b0611f42c381050bba25d44008b4b12e238a44b58c7318d6196415f8ab5061e3e1468f8b050bb2578456495fb261615142928f28866315fc97f82e105ca0fb439c8e17011a0244087867d07d611f42b48583011250c425289031216220498c84c5099231cc40089730f0a2ae45908b0915163a8c1af82f913da29c42188aa3036204d4097833103bd0e8601c83a089531b1435e8ada8743157456f92ff06c6385c555830f1c7e2b744fb8a330afe0b8417283ed0e720afc048867d08fa1e344b88969187a2d2c61b8b6f069a04142b4950f0b06077c25285f303c212b498c881f14fa07a640482f92cd900e62ae860d0c1e00e49ae8081001a003c01e81e907420012160c681239507a6307860d0072003c9ae800d0aba552c01c860d0c1e0b040518e810c1a183c305944f001e4d7400688c7116600b42f481e9003251dc86e835d0f1225a461b85870b06123c246947721ba0d743c4896916960c1ca4c8105020625ac61b83f7095223020f4d35d0c1e1834006800f0aba11643c288c71166182ca2785e912d230dc2c38583091e12344a38b4b005a177487e935f03d2137437192990f6250643e288da83d3040c247848d020a2cfc3c28971126e18a42ec81e91caf1c2c9f842c180720b02426c081246236d2160d35d0c1e1834032c00d001e395a01cc0390bb63fe201cc065007215740028fe7109a48f43ea82c10e6a3bc430585e916462bc455d8a8d061e0fbc1af82f92752406c23e85831216228c400834b069a404c218821701e62a940d8867508ea0e0c86fc78f2881406e2ae80050e6a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfc19a410182f61e8c2ae848b15b627245058a4715d62c641b18b0f28ee1e2454f896b12d20c1c6358c73169630dc2ee82e128262ad49b58c831a662c141148100891705ec5758363161e1e244b48c3709160b8624782e08917157456d878912d22d2c4b88937161e122c75f857109b608a41fb899689b725a461b833112e238a44b58b0f148e282c4e48b3b103e1fa452a84db138d122e2ae8adb0f1225a461b833112d62c3c5238a0b139200e4382870b1676207c41785290fa60fb424586610cba16241a388c08a531e244b88e29060e2cdc26dce810b7d122e3c6896b12ea200494b8969186e0cc45a589711c520d2c1a8831314aa03f406988f70bb24acc9b992bf0c3e1d6a23cd19b18821d4c3a88503257d0b8e1838b36846300d4018858913f505ee01c8e3f16322c6c1b1817a8383206c3f381031fc105ee26d830f02f6070401c81231c7e4e3c11884db07de1e244b48b4b1906085c2618705091611e43c489691696320c4ba880112e238a40c182e28917060c245878912d22d2c6418975100225c471482e3a52e0b8a118c00d001e027c6e787050d0608c226dc17b1569130e2b4943088f31a148fc8479253d122e342929f029630e4a97949a88f3052c61c43e990c20e5a0e0c0391c7e2c640e08b1a85c317cc2c141c18aba05ec01c938f1c7e048c0e08adb1b6a060c5058a4715d62ad4582836307de0c3c3c4896b12e225a44ba8bf51c52338c5a58c37100217641a58e4f252e085c15f82e115920b8c024869106fe5122171c3ef141627245438f2928f6087480442bf861e0fbc7818ecd128d07062ae8039271e048c0e08a9f156a0ecc325869106c61d143c4896b18e625d440089691696580c55a8e4f2bba5a647c2804903c20bb49b84207806a00c495a89fa838336d40c1960315b62a7c1b1878912e2338c7ef8975100225ac5fa957915d62ad423c8ac92d32120c2ec82f3128d05ee01c8e3f0246157415f83ed081e081c94c87c7013e507c28c8da709160e240bd81c107d22b745768aa11b5e29ba0e0c2e315bd05ee02785af268207040bd856b021e50fa245c55d07b215a4a8b8205172e202c19a8be9071a5a5432a43e986c63e344b489751696200456d95791392282c5758a87153e4f1497292ed26ea087485b4207857e103c09183e9007238fc58c84c3057e103c103848b024614a45828b1b06320fb41c787a30f0a25c44ba8e291002466c47485191392282c5438363210a4a5c99086cb09b514a658d84c3007238fc15f840f040e122c2ae83ed15b62bac3c28363176625c44b48e29169630dc54f833123261774183864b150e3ca41a583c5043a3fd2261c0391c7e130c58c44dba1460f4c177842a89872c6c58284c306320afc20782070916157409183ed15b61e144ba880112e230f44b58c6b071e1e8c474849b1392291c5438363252e51ec2ec83d30d964b4c411866f0c7d130e15f840f040e122c2ae812315b62c143c2836312ea20044b48b4b12d631ac1f688e90a322bac3258a87153e4a5c97283c5060e4634781910a8917048c34880a0840f0afc2078123040e0fa639b8db4865f51f425c42079636157401c8e3f040e1e144b88ce30ce611f45c74263845e14ea103c55d0b5e0afc20780391c7e048c358832f07b2098c1d6820710160cd4061835506fe0fa21d7c45b11ed098e0a78157038252a41308263066e4d04b6343a1aa66298a197c0391c7e1ac42ae85af057e103c1f6812315b615a42b5809f021e2854117867d08fa14cc2e2814f1cee0e940e081df04c204c447682e395de2a8c6d78a70857f00e43e9873705c60afc341832e857f0b8c2b580390fa638fc09182bf02aa2ed49028c43075e0ea418181db03ba0ec41ee937d0742567c32543a18d22192a171c56b0ad200e43e987370e0a1f4471f81230aba0b8c9508be9046205545da83af0752076c3d486548463003c11842e380721f4c39b8569094a15ac3828e3f0aba048c9b68155176a171462183af0752071c27384fd03ba0ec41ee84ff0cf24df43588111047a0b8c56e8a4b141e27345768b21160e2b2c55083630f0a116c1839101238225c4ad980c903e6338c830880f100e4b5c3f342e396362b6c0c1878512e2317c7148ce31fbe17748cd82e315ce2704562854d101a17cc241852885c72b24170d19b104a3894406848315d50afe39b936c8463596400889e91dee00643c2854d0d0a25c4819949c8247158c01c855d0246001497f82e50aba001439c808d0122543c33a868d1e91048e09182310ac62bba118c2310aba048c2b195f88463158c01c83a105c20b8c26182310aba1cd40918ad315da2ab45738ae90f0a0c3c1f7836312d625c44b4897518d631cc49b8b4b10020d341a582bf2a1d0f9e1f390471f4e497c26d42bf87de0c3caaa8a7f0c520d8c4fd8a3713720afc0468091030e528c9d086c502be412c6a98cff08ba4b4c245951110250b8601c83a109861cd4171812325fe56b417282e10ad219f49d086bd02be1b142b182bf012226e44fd8aed155a12943c283630d2225c44ba8a7f1c52200492582f923763972261c563098523b673f87848987048c57542e38ac6048c7788aea824715742bf82e3024602d47788b1a82470b8c2ae81230b6e23b473694d30bb615fc15f8a5313aa285c55d830f06c60fbc3c4896b12d2) (ReplayFast.packedGroup 6 0xe4731872d0faa0f543e843e78aba01f400280391cc61cb43ea8c8d024636d21eace3f0f561ebca2a950080d32b4c5558ec900d25c4a1cac8a722590b0e33f867282032b1c8338a8480fb158c03e40cd87de054a05ac3ef29d9027e1bf826880fb00e4080809f040e040404f80390aba01f405a8adf024653fc7609659034a067c2b483ed0e5a2ae4577855d15be0f54a808b2109ce13d41ca82c3019a2a8a161c007227e2d1c0c080c301c6553a066c30f15de0d5c1d985dd019a22ac16143958cde2c22161c3b318e60c8c1928a4f142627442ec89ed151607cc0f58857101e59843f39267045e31b441540cd861e226c45b8c832026085c5458675210219f203ec07d0202027c06642bfa2f633d20e0c30f1d7e15c40e087e704521004081835280fb157403e809f0b6e0afc16142fb8e165a12161d5f90586534a170c30f21f50b0e72f95c306c61e244b5896912ea2fd44538b4b186e2004620823105c20cc418783ef190655e494b834d04523f9a15fc55d00fa027c080812300723b0439687cd07da15a43f182bf0cea085cae18b2d12d22d2c4ed42bf8e5a1a243458767094a1af4918822383ba08d203ec0390202027c03e82078e665b620a9ca95229e298a03ec07d013e2ab40808039061e081c1b1878912d625a46398b4b1906085c11191ab02a6388c54b81e129bd088e39684c2840f027c03e8aad061e048ca2781830aba2b4c080803907aa2bb44fd8a3713722b9c3c2897112d225d47148ce3126e2d2c400820723562ba415f83ed0ad2501c25583631906088c56083e72a010afe03e8ae70072040404f8123289e15741ea8aed0f0a25c47148969169625d4400820715d218a48d5893719c625ac4538aad061e060c56989fb146e26e41b183ef190624c410b85690956088c56093cd07ce2a5c3e9856b12c607f40ef85c504e61ad409c8d590729088e712845b0cc256cc161420787aa2bb4556830f13f626e4760872d07da15a41b18c83042e19f433a84a50d22331453f924b05f208741da848b1dba1d6a03ec10100720f5404f855d0246109439691ab00fa1b8c0a98e231d8e193c3a2836303c2118c3c482fb12d631cc81c83b10ad60c8c04381ff25b101f6080803907aa1094396809f08c2081c8d587050b6e1e144b58bf5188211641878969186e0cc44ba8801169625c47148c7306c60fbc6419579252e183c5888b030bb213ac03e822309920afa275cb110a4a347a264cc4108f213ac3658fbe88b31e144b48c3706622d2c4b8893712e625ac5158ab315620b842b893f108b22cfc189935688c315743c28971126e1cb438289b5146627dc5558ad915ae3a84331848f1a6d109604f8101024600e45bf8569084a11848d584ab0d5a16dc2ae809f020200e41ea812308221e144b58bf5188225d44008969186e2d2c4b88ce3187a38a410391ab2a02139c0c183ed06c64a5cabc84c90c1e048c20881830b6e0afc0e3943889932acc55b8ab105c2461c2ec92bf15520f9c7d38a79007e5792230c09f0202048c23086e30d5a2fa491b4461820210945bf8123013e1044a8084f50ad20fb41b1878912d22d2c23086751132085c9768f8509922a42230c3630f1225d44008969186e2d2c4b88e2900720f542db8461061e320c1a68217020619f423e84a50b061a4446d8ee5043a3c0c2188a890c461d62230c3630f1225a45a581830b6e1184918821725da0d4454880fd0993001c52f856b1bea1ec4b59833a88c30d8c3c4896b17ea2ac42ec8ab712ea2004abc8969186e08c494b8c4112e2338c61e847d094a160c2c48e250d2217cc07e810314f24afc46d860b22e9109601c810116fe048c04f84112a02139c0c1856907da0f542ae89b5146627dc5558363061e13248d584ab15b21e344b589691696320c1a6946d0452089c0818461147217cc69b8b790cba20ac226903b08491326208819f212a1324337c6e326922fa435644c98aba2aac18783630f1225a45a597131906085c33e8675094a13142648691025e2cf40718b47227d183e1b1878512d230dc170896b17ea31045a5897308b23e1469b82290cc23bb42c144d5a19a1b6222cc3ef07ee2cec40f88c3104d0afe5fa8c4114862acc58883ef16060d8c5fa9297114e176415f84590c56115441581ed09124afa22cc30f069a040c3f78529109e0514307442595ae0f9c2288abe85f74d7c22c800d001e028c00c88b3005a231c1b1878512d625a44ba8bf5169630dc40082e1066234dc2ec82be813f0404091809f1d863fb204fc1011d860bec207855d013e048caa642fb813e00e408081a38fa64c043e8409f8202048c01c8ec3013e513c20781a2813f00e408082fb013e4a643e381a2813f040417d87330e0a135401c8123013e1e144b5897112d224dc61b8425081e19bc05144258072048c04f84251f6e19be2b88bf518820034008800f09ba0b8419888c70c525a4c9f842fb8072040417d87d3273640e217dc0392b460404091878512d21f4c33782fb00724e6c0918fa50c522ffc18390dd26fe1ec2337d5a3013e0bec05144d582461574337873309a919be01c81230aba568c22c82fb89ee3ae204fcec10e5a103c04f82fb2a2d0b8e1ae82e28a53204c40787ed0382040c8e8439b828a0e6a26dc2050a3504062ae81012a09122e0b591d28203040458d417b8416)) (q (ReplayFast.packedGroup 6 0xd5476e844f0aba44a42ce85ab0f0631842e58b0107f63bb2630ca7316562bc41fd8c609ddb39d45808ae514ce2a0479c8041188a06fc75b4edd84f6113c0cd4ea194c62b8c555918915a92f2656d8a158b8e2be213dc0390fb209ec5f443df922a2f948a9419b97d21a1c1008ea703361ffcae18a15113a23841ef8bc9061e22dca82871b20e90f7e343859503361ffc5398a8d15c20d7c7c28217174a0f7c5cc8041096a364e23e906d1639285675388b9131a2f245708b2b14e62a3450a8a1713aa294c7508f01076a315485b4bc98bb61fac531419b833608046958be88337113c0cd84750de7364c3798d931d4e57e4869965283371a1c0cd83831a525364afc8ea70bea324c4c68c590b0611f483695048337165434385b1033657e47538bc908fa41b458f85f51226324a5e4cd930bb62b3c5398a8d15c22bc45cc80411a322f2425a4ec3875a0e9c0d292ee9d730fb41d38ea787f6481a745cf852aa60d42667cf3915c931962e8857317332b3c22d8b0a966329d47518abc9443174456d459594420b0c391868716624cbc00b8205210e1d7c63287970dda1b6c38286ef09fa2e641c183550ca62d941d0857b13b65564af5886e8743536466780c32d8e16541d085e90b8a3e221d0c7b9131a21042ed83a115a516561fd94cd0b2a311441e4ccf867655641d88d9310de264c40085db1d4131968268c65172d28865108687166208143298b65199e005c3cb84bb172e4134a2384a50e4a516a510cb31040a421c37786ed0d8a1a1c997838306aa2e643ec875f259a085c745855b14413a2e5b28e8b01d2276c19d955922520ec465a898b132630bc40087a71d413a2ea6c8e8b05062fa2745cd932b860fbc7c2889d131a176ca668cb496633a2c5988ea70fb615a45f44ea78abe2cc2745cb310d0e355c2248ea69d0317fc9374e7796562c042e88ae296631a1c5b28e771d021e5c7538b310b4e12ec8008e8a9663511c2528b31046a14ea745c6871d1600ea598c2d916613a9e93482c29d4329cc546967715753a2e2b58be89d031a1c01d85610ad61f6c5f44e7f81220c02160c2c30e4a0b0273bc6870ace00ea736c3fb06a1397e3508bf29c0b0c1c7024e1f996a0fec6c0cd811319381e4c6889d24fd38161d990a71a11327655b8ab1193a2aca6e7c5ef15ed36be35087db2099369e3648e049ab30ec447c89290ae60c8469790bc9a6f31647044d3391ba30dc4e74d1f83b2400a67ac6ed1c4133160f886c723e13306448918315c5327e1e2836d1a2e2322641c56f0b56482c4714c6d89c213942968cf30aad0a6e19881030fda207c1fb821d05de26ec0b58812847f2e6c3a99411053608fcada4be9a22240ba5dac5c715c1277e1e489de97671a3c3cc4b8fa44a039c003846b0af92e2e2d585c715b92dfe6ee8b4489fb4ac427e4b3d8ae62b8a30ec07118723a9a30bc6170072187202dc03900b529563c28b26948744448104a1991ca2bca50ac2ef07e245c24edc9db229208144aa49db81d2276c50a833b040a28624aac55f12a928662be846912ab15844aa4a15826e29d41b0806d07624cc455e92070ab615741878af316022dbc44d8ea3114e16e41cc49db8aba03a40368f6d1656001c3d78793066d265e9828abc826f372402780e9070616ac9f3813689971df4327809105ba132c3b9477d8c9e3c9c3be84cb899641024cac35f04422e2a4b1c385259d251e7cd8381070a24c614182c4924f171c57149239d122c7a474ca7506c206fc07e8a57143627642278b2511d2226455e8d3506fa3a8c44d88a1113a030c2f985f718d6211444088b9023e162422b9415085a207c59d8a8f076205bc40483810c1a011c19e8509095e07841058645161923b619b933301d20ae403848e99132481a46dc2011f3522ae06188ab023646c40c548ab960222662ae828290c308ac43188690fd201fc2f984890b05215e340853b286120ae1b683fb14b2209e44e816c904b2ae450c8aa28fdf2d1cb14470383124502356c039163d19be01f84b88c1f06dc6608d108c172b8c9d78b0c8a4b0d8453844eb8dc2327c3ba44c9841a1942230c0112a3910963c3830f1245107e34291f88803297c8c18a9087ab08140134135883e0d2a091c7390f9901f634a85548073158c03e81350aba0014212872d1f22080401c856908c21294200938307aa048cb6d931d1b26176c9d5412380fa04d42ae80050d0210943968f91040200e4760856908c2129433a8123080208d40ec865309761e741aa81dd0d7a48a43628411033e48cc10b938307aa0f940c080c30992570c50c934e89930fb45918a8d154a0be470389948803157403e8005084a1cb409a820100723b042b4812308221a0433a822f2aa104d62b1855d00fa08040918039000a1094760872d07aa4e0c208856907da04d43468675042e5404aa884f50ad608bc0ee81d90d7a1c0c03582bb2bde08043a2940d1c3e570c83a889b080104d61ea855d00fa00e400284250e5a1f341008ec10ad2048c2309095082212940cf92310ce61a3c3c787912572013c09a801303b2364c74587450bb6249a261c891119108ee7a0823a88c31574100938f000911663478d56884b0f54acd44019c823e121f3c44709490f562ae807d000a00e43ea8e630fa2323439683e7034a0f54340929e87ab0f9c2ae807d000a) (ReplayFast.packedGroup 6 0x4407780190582028c271934328c5138e007800d002203bc00c82c10146153413e8617289e00e451e89cf120e38a4506895f0faa398c3d587050eb90b06007800d002212b413e82c1198e2422160c06528c609f4a2785f50581019600880648583003c008800d01de006491687b9001e003400880ef206a006213ec00f002200342b18a3d0ab6406a077c0ef0ab62e82077c00f0022003416093090022003c00682c101de27a434f8037007a169c270846f1d52518ca27827d22a6263462c8dfb0b964bc44af908d0fb64c7cab042c1a89e003c008800d01de27a44b082c10b5a22c497842c1801e00440068961007a00dc07789e90d3e3574160800526f509f607789e90d3e003c008800d007a00dc040827d1742513c49592f10b5a3b6c5c3877109c52e8607789e90d3e003c008800d007a422c0408ba50b4200142cc8e610c3524ae0078011001a09f44b088b185de1da6a31803926f509f60078011001a00f401b80ef13d21a7c2d38ea90ab6138ca31944f0a820fec2fa8f5d27aa4bc2077c011001e0034804876909ba22c497880ef1b922422077d009001a003c008855b289e00f43b484dd0582028c243869304fa518c0778d2d127222049e1930881df08841af84870022003c00688c7116600b43bf86310c5e49fc6da889f11421b6c61e893711021944334858925c2078486080ee916340242ad88b1289d1da6804855b289e1da497888b184fa0bbca31482b860e20aa3b4c63504fa518c80485ab0ab6513c3b487db1b22337449586a1116124ae006800f002240242ad827d28c600dca4e908d25d243723b4d0090b5632040518629201216ac2ad944f1902028c243827d28c60fec91c841d293a43741108d2d16ee4bb213ed0090022003c006827d0fb2156c051944f090e40cc4af87af281e0ec486e8357060e24ac48686290ed24bc491c949d1a5a07c45d04769895a346407e8907121624dc45187691ba20d32495c7d9125540ce01c9364a013003c008800d12c240cc3438005147a402448680a30c521a84a4e85d112be1f6c98f911b11dd40ce81d9033147940ee0078011001a00f40408679000940ce008800f001a406e2e38960a013003c008800d007a0b040028a3d12c217449c6895ea00324e47fcc881139d3fb6343906c9fcf08841ac80fd1c1236146924e0da6b636d267ac3fb06ae0c1c4ef4cd9913a22e42184c4799ea022c043808908de311c036806f0dee18748b386550d3a1a64051949d041e59646568cd911dd311e0458087011211bc01e80370aae311c26f85a70d06016c27d8db50dc6195470695a89fc301ac14093a08873344422b843908653efe87583fb085a10c414e84570a9a52b4313419b9f7e2fa400282832c964c947df8be90506592c0028a7315c21bcc5958a8d03362c8c3ef90b9177a2b3c5858b991f493efe2ad86f29f6f16ac77946f38de62bc27d8c49d0b313e9e0818b790cd2199c385906e9a534c4c1878aba96b31dec694945a84330dac17c81f107f632d41838d9d131a4efc10c89291122214c1e283c7231a0c9c3158b589c872b442b78e43050639c27d2c54d27f6422447388e110022544a0a87b720cd3d2624e8dad207a14c496f4f2f9f224e2c33c4f2984161934793c04b09c93bb65568e8b113a3cba76ecb3115e53ade51d803914ad364e6998df098772af41878c3a9a5315540378300990737ec53444c1876e1302630d31b0d751bce3798a7298773a9c5958af314ea2af47a090b0856f3db459540d98d0e03641c08bf31a520adc5abc59d132f158c5f442b781b20e04694868717e60adc23a85ab10422fa248fcb2b1b262892410c5690ad600ec1179002856f1a1c06c8bfb070234a415b8821115708045f4482187024c9c02691c71156208453985cb14ce15a42b5891e91572bc42e58ae50ad22d5a410c2ef12a91bce59594cd27b10ade34380d917f60e0469486f3264e0adc02691c6856f0e046948bfb056e2cac579899714e90ade97c82b706672ab4177c5f527b10ade61d8cdd1b3234d206cc6871dba113c06c80391fe21f6473087231d520d541c1904d048600e43c185cb1cea299c5408ae5008206fc07e811f107a30dc5c685e91add090e5398a8d15fe2b3c57881bf1bf6010407e91b281b33b7422780d9230a0d541c182b714e62a342ad8b2b037e0feca668af1188a03f464988b5107a2634218811f113a090a15bc0d9230a0e0c2e582b705de3e1c5808ae527b2299a177c55d1db90ade2ad8edc81b33b7422785ab0b3a169c15b833318c2169c2d5856f01b22a3c4718a7515a2320c7a081bf0082047c41e8b4b1a6a2af4455833a81b316ac32c8f410bbe17842d3859d0b5615bc18c83fb01b228dc4fd89b914fe43a456080411042187c2fc8e9311724e648b882ef2c9d3a4e02081bf10822274470811f264612dc844904f01ea10dc7d84821837e1ef44c688412bce048206cc3fb19ba17d44c689911326210444e8c59123a2004a9a8fad1ade296c4f18a6126464e64863881310621fb406c8313020643844104c6194e62a3459594cd15e22b3c1fd81bf06c2010407e8c451d6d0cce76e859d0b4e1a1c2ca855f2006363c0ec82b105723a4c93542b79dba169c2ce85950d0e31843c98eed06660adc4fc8d8f1de3005c8014eed9dba31843c98577067131861d886870f32))) (q (q (ReplayFast.packedGroup 6 0x86e00883d904de0cdc3c9821a84df32b437c86e307b25c7401e82010d8a00443ed87d504da5b1c1d683a92ca20fb400b8e5b040a07743c88b970ada2e948b98b1e843709b41ec971d009632b4371803d040200443ed87d5066e202c3c882050c9a0bd42b284491f0e3cbc2708b0f163e417c4c68c592a4d00f6656801107b200f461c86f701d223b440587930c9a15f201ec2ab195a00443ed83d9083209bc26e84e3007a01c437f80e9051245da01ec01104da1454289855d007a012c10d879109c9138e0088cad0d8a1f6c3ea84e30ab6157401e855f04361e448018b1f29822c3caa38aeb23ee2b22271cb470dd203a4a0144dd87b20b7c0ee8f0722ee03a45a3426f80221f6c4b2826d07b21e4c3c785a7066a23b402681db2a121ba414682df04dd10660088cad0fb61f541ec9337075a069420c83370aba4bea20cc3ad034a006c3c887931d86105ca4980912d72157c2ad855d0cea4cec97d928b0af90aae656806b055e1574051426d87b21ebc1ec8383066e038c911820101ba028c19a81db05561f5420c808d04da0a32230d2cf1852542220cc15b127e105c1d442f581160224043803a81470f64051426d968e32b210dc3d9066a0cdc4fe950901d2028ea129336807b0f641c0919d2b2a0cdc47680e101d21ba48fd815b011a06941469336806f3e04288401187b21eba007d003089219e2006c75d28c6003c008800d007a00ac42680a2805b178c408402b80765964015949d06f200dca31878d12ea20044b48b4b17ca25c449b800f0022003401e88c7116600b4845822107f64c8c1a8927f0efe0c4c65a82130f76199c2f48581032a1c4ca278b3b102a16643f4883b0902041c4f4859b12c245c417a9060842732a438885230cd100de01d96590a2e1e2c4b58011001e003401c84e318e60044007800d006e243401d96590056527410990dd06e60c1c3c581f1064625c44b48c3d1696088497684190491084e40e802b293a00ecb2c8e2f12d22d2c015949d001a00440078d45195a23ba01bc039147a0044007800d006e406a040c6e3229500de01b90331b2101964b48b4b04420d9c4b889370cca1dfc1a7834b032618bc334821b186e30f470880fd020628e43f3918f141100de008800d001e00aca4e803b2cb20de43c68969186e311c4f48039147a273c08c402b801e0044006803d0102084c26e94670146145c01d96590f1211844b48b4b006e00ecb2c802b25da089c114966b186e1d74a318011001e003401c8a3d118e22cc97281031472272a01bc081001e0044006803d04261374a3380a321ba082c0328961007659643c28969186e00dc34e89e91a3a4bc47048118806f25d4400821309ba43741058517001e0044006802b006e0204136826b06fe0bb48b592f08a2f00ec1b1965884271d74a318039147a084c2e58d90842700ecb2c800f00220034015875d28c600e451e823d118e22cc016876900321e144b5897112d231ac7148b4b186e145c1b7830704261ec436284610bd6062c4e592ed251a4b940819411237e21821c5c2b50605084e008800f001a145c183803b2cb20dbc18c876900321e144ba880112d230dc5a5896b18e618d4015803701020ec41099271064a10ac216832304d6099c06182f303d60e2c0d88011001e0034183803b2cb20dbc0328961005608f44638037116600b48459279025e1a9c2cf92ed2cd61c0c32c944f0206218228bc03b2cb2003c00680110f0a25d4400806512c200dc84590dd11620ec448492f106fe039c28b812c921300ecb2c802b26f122c686e87b1103b4dfc6da47698eba518c3eb8e0c805700ac230c03b2cb2003c008800d00ca04644b040658eba1da2015c3ed0eba518c01c8011001e0034230895f00ca4d6486e8011001e00340158ddf195901961fb83f90eba518c032875d28c60044007800d060e00ecb2c836f007228f446388b3005a1e244b5896911822d2c61b862f0c622e9c59d87e9020658f2230c3f707f211846da402b801e003486e802b02b601ac1eb8ed088c300ecb2c875d28c60d8c3c28969186e00e451e800f0022003401e88c7116600b4040923101462e9c40d846107960f342ea880e88c300340078011007659643ae9463007228f43c2896b185e31cc40e90dd118e22cc78785d70baa1b1440793a70da6118466984dc903b231c459830707922d042eb85d506460a8c407477186de05b23aec03b2cb21e14008800f001a362c2fa85ef258e513a39fc39d1d360a5c13b43f38ab254621cac2210f762f2c0ccc98d0efe4d2a07dc13f03660fcc30080fb072a0662160ce670cd109f633b85ff204d03be2ff8e1a807700ec077806580ca028a077c2c113d203bc0078011001a00f401b827d0a2200ec01c8a3d001e004400682c113d2169c80d427d8022003c00682c113d21a6448686a5293a196401d803904fa185c077936512be1f5473187d10e7e0fb4007800d002203bc00c87ab0f5e3a2436283b114a24372271ca0d1b2100ee16089e9001e003400880ef0032518c01d80a30e0e00340078011058227a401d84e3014500ee346803a89c709f4a2794630bea1ee44c68d9504fa513c2b885f50582003c0068011118e22cc3dc8393131a31642c3881d13d209f4a2780ef001e0044006803d006e18a426e86990a2216b46b792f0858309f4a27800f001a) (ReplayFast.packedGroup 6 0x132e26582b106012e8644e8ba09e0f0be44ca40df81be021a37cc6f90991127e67990ce88e711f4a334441a08a1e641c390b31e5e11cc24f84409da31f543e887cf18323b2e29e861681b729f4b1980da9ccf049c19e4e1b9b0a37ea708c6db2029383665295a896ff2dfc8334ddf8d1e5b1230ec6990c3906ae29c81ab00192efe17e8b1e92ab2af42ad895515e62efc6e481ff14ea388c3288b2b0d8a0efc90e8e10977f2af42ae830906322a3c5df8b2b077e38343628ddf0ca60784708898111220c8c1aa83710f3a16ac53a4e118f4e2caa6efc6db164a15d46ef4e0d8c9e1944ad4899f1c1349cc29b86bc977f1b8c711864f2b52267c93985370df90e8e5868e090aba255470683a3177e2caa1d1c55d12aa38341aa83a29c1b0a243278d0524e64cd21d1c3c90d8a1b6c9148b251682261440083a307da3aec0bc961a9c130d545868dc914ea156c4aa8af3051207fc07e8e230ca2077c59586c5042e0f2499c8d249bbf1d1c8bf87969b6b1e743cd869f0fbd364629d8679200611048ee47218e3e1c840064d8b8e1242b43a84d878c5218b4115402d917249f42f2802c9abb29bc57680fd0b3d28b679c8a2c88a71fa4229881099b70c1c6e28cdb16d934ee187920d1f09341635e85370d81331e3978f2c814b02940488287074e0ba464fc5650ac6323e35e86c30a1e13ea052c0a5066a0cdca848c8f07590296052828918dd02961d383ad082e0694052800d0c221ccc6fb87930b3214cc3614c8f82ee4e5a5b5cb6b196931be2b38565010d311e3e687cf1d0e06b40064c458b0616242f58f38988716ac1c180e702652f8e579803d1dba251e4748f869263310c57142c58d4a0b1457185a70f3a2f8c55382c515c61a942d387970fb62c942ad838514ea15740df8af301fa0d5c1838a1b13b22c047c38dfb1206242c62c85cd18e6228c400891923a24b9464f967a858b15bc4a3856f17c624c4002828313e20b12498ceaf1f0e24c25f1cbe3264e2b8a5f1c3811d5e2bcc2b78be31f0e00144f888e897c70e042b78be3188524c62b78931188700147cc40158b5a012435294ef1d960054807808f09561442498c56f13e22f8c2e3893116012f8e4f88eaf007a3b7220bc3ad074e069420b4bdd8e0e4a025d0c98d22a52e1e44d89032b0a5262528cc8f14a22d3e207840d0019294664787d1285e28f6309800c941b1b7457c4a09952633f454b49fd8bf641e24f4cb17151e351455e496d85120eb2095d2130db6476c35d86bd025600324b2c713080a1eea4b0c62f1181257e2b0855f010e11bc8d2495384663d9c33a493f8ca2193c106847100e124aea81800c921b1a149ed45178e5a145c918490981221cbc9ca47738a1e4c6c3b9475792a61d5a47ecb0d0bde2bd2463d30f1381095633982550cf9022e33a853b0e8102262b58569010f021c045808900191dce35986728b6b15f42ad85b485fb0bf436e82ff96565a247b642fd91fa1a2c38d8b290ee61dd4176836312122cac17f88c705f90bfe55e8ea7061e3fdc7bf42fd8e361a2c47e877505fe01c44848b2b16520d8c17e82ed0ee61af435d852b243200340a48b2d12ea200448683a9076205fc21981bf0bb629d457185a90ac215f44b69272921b0fb40d4819f085610c41e481bf154e29d41bf80e31da9242638d868b11fa1dd417f86bd23864c7c05f48fd8d161c6c59487dd0dba1aec1b191c30ce64ac411784471212243403788ef04b2517447e84a4921b1a2c3ee86dd0e361aec8e18673045e242410b8b2906c601c47f08abd061e2d3a484c06d0a364c6a47ecaf30dba1aec5948071292e14342858f871b0e137a477c71b0dbe1ddc463c50b0d751c9e56f85d115f91c963938725001922ce53b8f8b04422f72458c49b1ebd1c5659d87f71022252c36895970e2a140c72e489980722b92426cab31a6a29aa41dc68b0469207657d87698b962c8a3aec30f15591a9e10b8bca8b3f09145d686768adb17fc63782448a4707ac0008d05064605bc7f14517817e1b0a289c69d28d1138e07c83f90699137630986110055118601880331a4910663dc82d30f790bd634783bc85731a7465042ab987a338c6ba8be309690a2e3a5843284830c641d9832304825864ac7427d9a762a02120c24115ad070ea7987cf0a7a1f42051c15d0386060201ec03d0ace028a137ce8515b1086e03793e28147086c01e80a30ac23f2211fcc45122903062e38ad28147028c2b0803c814709b400887d5007a086c7c3823f01460fb40608c42847f2c042b08926843700443ea88988147028c1778a66814709144c68c590b0e171c764403d80221f6c3ea826d07b232b4362803d0436028c19a833701da5b1c74c83ad07521ad414482f507da0784100826f0f1e15942248673047d09be0f084610aca08fe11f826f15ca2bcc573960522a509be11f8f871f360bbc5348a6714de4e1431493530e0e0d1c13e423f94d609bc58b40a38022086c01e8201195a1b143ed87d504da0f6418c83550702006c3c8879301460cecaf780c32d8e057c74c83ad127e0ea435a8289046a0fb433a82f50aca111490d88fd047e29ac137c2ef15d108fe7c38cb5131a263c494884111c23164714828b2a6a3354b8b95bb270a1764383823e81470f6415c950904224cdc1d68ec30146005c0d2806d1d32105c361809109f5)) (q (ReplayFast.packedGroup 6 0x33f2075c10d0d3e1a840278687271a03ac13d8d2b0ab642344c3827b021a1a849c6869f009e03ac2ad908d11e621547eb827b021a1a849c6869f009e03ac2ad908d11e617a43438d2b080221543ed8bd104fa38743828e631b5e17fc5d0427d84f60434350938d0d3e013c075855b211a34ac42a893318e609f413d810d0d424e3434f804f01d6156c84688fc84f71004075827b10aa043434f86a1271a1f6c56b8abf15aa29f4314844f15a61d8c6e18ae3152a12bc4ae444f890e4004696440184f604343438ad91a561a7c563938d01d61a84027855b211a100413d810d0d0e2b6407588550d3e1a84027938d211a1df447940eb889e34ac13d8855021a1a7c34380eb158e2b642ad88f30efa10066488b1681d71d14200827b021a1a7c350862901d62afc53e8a63152a563cb19837112b503ae086869f0ab6100431487450d4203ac53d8a7f2492296a075c10d0d3e156c20086290e8a08840758ac11526298407e8359241a0d3a075c55b080218a43a28cbb14ba03ac54b4cbb880218a43a281f106b232ec7da8a5e997708844adc04112b51e0643a8780880309ec086869f0d0e1a849c68a9b15062b145818ad714d2156c7f38ae684f734ac65d840104f632463b1810d0d0e1a849c688f30e8a17a45c68caf0e0a53045ff8c91111a307c81f427b880215bc13d4cbb821a1a7c34386a1271a2b1453d8ac70c5234ac88d8aa8989b0fbc69d48fd8bd623ca200c10d0d3e21547388855021a1a1c3ed88fd007a171c57b8b01059210046e18d9715c9100642a803d021a1a1c350856f0d3e4e343ed840091fb4e3408686a10d0e21545d088f311fa17bc58b48fda71a0434350868710aa2e8447988fd189a17bc5534c4d821a1a8422d938d189a17bc5474c4d860e390411084af24fe32ea5d0caf515022bdc5808a99060e08841af84af24fd036e5d080da97ab17bc56a4bd195ce2b0453f8ae9155a3514257940f152d1ae635c8ae293d329ec53f8cfd150923ce42a810d0d0e1a849c688f30ec627a454d8a8315ea2c0c586822107f62e8497649e9821a1a8434388f30ec627a454e8a85162e34ac6268ab293d32f445ea810d0d420d5c34388f30ec6336c69589e899b70c1c3b183fb16da043435081611a5629e25eac10d0d4229dc6a28d2b15212f46479876310aa22744c68bd1154e454c54c4bd18fb64e3408686a10d0e1a7c479876317aa22744c6876310aa043435084af1502454c54744af913e24dc61e889b18d618a41108d2d03e2523c2578bd097ab2b145498a7b158e2b4418381f106b208841fd927f19b6226c3628c731abe1eb2479c10d0d3e1a1c350938d1a561d145ea8ac5158e23ccb164bd59a56215408686870d424e345ea8ab115ce2bd45818f531ff222825eacd2b021a1a1c3508bd51a561d1408686870d424e343ed8ea1207e22347bc8bfe9d4304343508ea1090e18a4696928714ed09f654c827d155d3a8649c888119f936be5538b0d157a2a3c7da8b1699232b9c5eacaad152e29fc7da8ae8930f2b145498aa914f63ed45634855821a214634387958aba00122c0cea7155a299454b968719690a6e2e4829a88032c0457a8ac31502299c5578ad517aa2bda0fdcaf515862a0454c8a67130e2b52086c10d0fb6503c3cc8797206607ec3ed87970f320d54086961f281e4c7c36e86c508020e1c2d28b1f0e8a4e343ed81c30e5640d4382872329822ffc42888c1156a223449b889b07de40fc57592012c5a3244a3644018fb6503c086961f0dba4c7ca7d42c987ea2aba0fdc10d0fb6503c94d410dac3e1f6c3d7931f0b023a9c36e879906aa3ee43cb940f0e8a0ec408685a10b4e07ec44682c883f71d147ec410dac3e1bd43ed87af263e160475384130dba1e5c3cc83551f72503c3a2823d02fa05e41d8815f0d8a4e3408685b103f653045d48795001a0b244468b4b069a0d2c0798217035e164c33c42c9953e29b467d8ada83f71d143c0889703f6215432c8ea70e8a214c3c088a9112e228c200834d06960e641cb81d1059208ac431884b221a16dc2e38ea090ab1d140028781108e225ca9a8ea123d22a4c5308a2f25490436b0f86f50fb61ebc98f85811d4e104c36e879906aa3ee4a07874502fa05e49c6855d1b5e18542af8561010e04340d7903b2982215281dc2631ded16063ed879906aa3ee4a07931f2c3e1ebc1d886dd271a00e43b181c30e56160481a8ea90e46530482083ef207541065488aad15622acc5578aa90bd64a1a81dc74510ab1e044518e4e8b031d8c01c87db03861d149c6872b206a1c8ca608781112e10041f785808803100455545818e8a1e0442a888111462bac622834d0b023dd281ac7cf035a1f32395c00d0c2e1cac5c650338b5a0e1a813cabd06122a9a80dc1ad0f9d40568a98af88efb2ba42ff8af689971df42658650a01f0be49ef4fa5956e2ac45548fa514f140261fa8d4d204a45c2801c551153d3e8e54b8fa30bea00e45534ff781fa0d946b78d85201909c63ea8fd482170e04105841f04e20ad40854dad9ef631ba085c20b24c900de01b85110b32023c08545318b421a646d6849d224a14c42884fe3802e5bb27f0d56513193e66ad492b124e53dfe0d686169e5b1a6c6ab4e6788fa1ffc5768383265e530c6148f910cf21be417383031e5e107c10582710f52399a129c25328cd) (q (ReplayFast.packedGroup 6 0x43fc56e8d6916462ecc2e38afb00d2334474495e29ad343fca584d5f83e2256a66dc95319b62ecc6958b189ab30c1c0f890c49a571cb491e8e4d04fa40d4206892b0c2e14d45ca4441977a3fcc3408fd50b560cfc22090291b21336e01c8afb0ed31f543b44c8b8faa1e5a5f1c039165f172c57d495b82da0f2478a44a1802e128479746a78d1a127464586790e0a1a9a4a9c55b10bf2b742b1912690af06b41f5473b800a449a356c6291b4119262d38db48b8729b417785bd8ab62baa28dc06916390cce06c833289fb0fec55344f194ba0bbc54b44db8aba136a276c5ab12c5136e0349504897f036434783338fbe355a16cca6d15b63ea454f42b1964a387c55040698ac601a20e2ca8f1ffe2b42034c0690aba001415881c50d1e2082158c03900d20714075855d05061ab455a8ea716322a1ca6a8ac9131e264c714880106be0be45bf93731a7d07162ae800500720a0c23a8f5d29c9052e1998a5e81db17a49fd40698ad6157400280390506071434080691872526c3d8865109b63a32034c55d000a071434080ed00720a0c15882d9002e01a4480853b0b8a085c6fa856302ee05e4753833b2a5a05842c78eec80d3158c01c80eb0aba071400282d90d024b7c23e82b1050612fc94f814b001a254c1028ea700d20584b7f85c0897f03b4075855d000a071416c80170d0212fc276803925be11f414185e90c2e3d2c0d0814b2c4a060442b8ea71dba01a40618df521a21ef2276c01701d615740028681007205e43d485c50ca23d2c0ec962510ad12fe2ae8005038a0ac4340864910bd0b66340851a856303ac2ae80050d0200e428d8681002e51fc0ff8263045e2e4c8d29307097e1d0416c826a838b03ac2ae800501da00e414181c505623a643d881790b8a158c2b48f4b010e58944ad94e4856300e42ae8283038a03b4a7280eb0aba001434780390506158c158851b04c608bc3a09306855b15647ad808f05590ac601c808d1e960ab20e2c0390ac62f8c57582ef14d903b6075855d000a00e41418cdb0f6234ac27e806d09e23a340768087038a08ce1c08b2e838b03ac01c855d000a34ac27e84ed09e2021c66d87b105063a342b185c30b7a01b41d88413038a00345b882330e760ac2695c0390aba0014141868f29ca336c3d5879101d61574002868f0d1a1ec41d88039053e0f8427884ed01da021c19c856303b2129433e873b8e0a3d045f1886f0e76264a66dc0eb0aba001401c850f09fa1a3c34086ff05761ebc3c896110aba00e414194e489fb336c9d984fc9a0312843394cdb8a6e1d04ade808d1a0133462ae820097670e145d94cc595d629b470d8e4e82471f44646812318a7103c00645679c02189a2b2c7d518a512a60758b1881b707ec3a385a50ab6158c2b3856518de1f542548cc515c62b5454a8ad9060e036a662c74718de15942b385630ab607ec2d287d509523e6c2e38a9915ee32ee5408c7d86ae48aa5cbc2e5047112a63ef84a918520d547cd8681172e37d471887051976449c3408b971bea38c43828c7d0b8e2a041fd8f2b20cd31f63408b9703c22a4c53d830705f20fec9df8161076231f45544cbb95ba2afc56a8a7d20ce37748a944a99f3632ec56e8abf15aa2a5453e8ad722a60d5c18381f105f20fec4c793bf2a362b6c71483b1051234fc76184a899773e6c2e38fb315f62b0c54c8a8107f6116c1ab830703e20be49df83b11ab21ec44a8905899231c1c66843958cb229dc55390d707f60e5263ec681172e37d40ed8ec31c612f461f687d097430c1c1fd93be91ff0dac5a183c9198a260247ec1e1172d16466378b930b224b3a1f1c69b28fd07ee2ad85631f2a23f40fd855b0ac60f8c7cd8ba11f6623fc531957715aa2f540df83df87be189a47fc5c708b62bec4de89ff1476299c1b681bf019e15cc47f8bf51002245c7df4ba18ac6156c5f480810ab6158c5e448fd8ab6158c0758be88b1f163c9bb8a5c8b1f0db41bb8a7684c3453c8098a5a83f7156c2b18c6f04c223cc0fd94a11bee2f220fdc55b03f6158c4ae826f04c223cc1f6874529e61eac362858f11fa298c54a8aab229e2e8421f48fd84de23f45d0c6291f65163e07585630ab607ec13088f301024af46de858f0f9923f63a28f9d11fa3ea47c948fd94c247a453443058c22491a130c55b0ac60984308830484c3156c2b18261060b23cc3e842eb9b5229ca130cc6f0b1e184c00688fd0f9e1e5c3cd8f6704c20e1a158c2eb03be0ac4182499798de061c64f49878e661cd4006495d8ab6265a4adc22f260d07ee0fd88fd8ac6156c479c7d517d107ee47983870f36163c2a88a512706158c479855b070e1e6434081fb2346172c83448f398de1a3c6b48b9287c7390c55f408188ce03ac37188f30d02156c00288fd202e1f5463785650ace0204aa08d0d133e341435e84fb0e8601b404682e902b6586c1f1408198de1b8c04093351df63a3481c48fd8ab623cc74487911cb631ba479c4670ab61f6e371864f1c463b1caa0803d2169119e34d87db11e61b8c711864f08ce110c70648f38ab62b6c2ad844f000a285242acd470faa0b123edc55b089e001434d8567010e07fc7118bc88ec71f54528444f889e2e4c63740cd9e762a5455583b3019a31f4734444f893a156ca408c6e8803171c555427da47a393413dc1ad0386185a086c4871c76) (ReplayFast.packedGroup 6 0x33821c4c55d0dc603c4362860f0d720e245938ab915462b7c3e58a7087131b8c01c86db0b8a1ae44aa83890ac616c21c4c6db0dc600e42e2895501e21b1435c85a10712254a4aac7df1779254e59594cd2afa1ef46cc956c871353642ed95f90bea0e223e5c0cf2d991da63ef90b28d731ae437180f10072300235cc60f0b8a1b8c37386e526221ae459385631eba208235cc6e300721b6c2ed86b915bd1cc639887688d731f7c5d9460f8dc6349c01c86e30b8a03c430794f515762cacabe835d0f1225a45f28b4b0f763e1438282171fd5183e07894e70d8a3b9a2e2c0390dc61b6c07885c50aba534c30786c505aa1fe2307d1c9165517162ae86e3000a57622d7d4cd162a1f2c57844d9957a2aa49a18aac898f3e2c16a8f0e87132aac54a8ae30d720efc159413192aa2a9a078ccd102621574a6d81310072254c07885e924521b141c484c705661e9c4c08c5f2a91131e0a783b112da00e495781ad2a2e52921c4d229029e0fb495781310d8a1fe2098c9530dc61b6c0788b23164e424c5298a1700722cac55289d50bd204c41ae878912d225cc4ba8be5123a20049a383fb078a36fc5dd90610c1e2cea098c5e914a6285c01c8b2b13aa0dbc3c48975100225a45f2896b18e60fec1839347177610b498681b7216d03c64a99229029e00e437186db0d8a157407880892c3625b414483ed076205fc0be85c50ac61acc4be8af1164e53341b18c7b01e60e244be86f3026204b42d784d9098e0124339928292fb536415987f92bbd0e261aa838903fe077c10b897d0f122c9c5098aa316522744527882692fb25ac4b48b4b12fa342c5954953a452053c372933112da02223b4c00d0e5e028239dc57f0bd635a4a63451793ae145a254d48729090b0646a849285070d9c4b8896900ca24dc5a58c37279234b4082877f16ea3b34781881e80330a0c00c873a84db17fc83582448033254c00c85ab04da2b2c1418b11131231644c69153164a1da43cb40198b562f7c59280190ed2496a00cc4a900322a841368acb05062c4454486ab0c8e2c6416088a1110226264e7855b15d90b0658882210b6e0d5c1838acb1496283c4e692ed07f20fdc2ad8aed090e17ac08682c116ea1c1440f851913112f7e00c828307f61ed45508357060e2c442ad8aed0bfe091466d898b15121a6c5088b06895336245918bdf00322a842d5826d050636a444d8c73095136a65448b1104423f4c97693cf0faa4a648c844a98b563624591801915422f7c5448359060e12a42be80c301ca0c941d896be9b132f8c5928019154216ac5258a0f139a15f40618cf49ad300e457d4bdf870a0064550830705062c442d58a4b141e27342ad855d0f363bac5768afb160e18a46b48b2317c62f7c5924d698faa2c949e79352803309b40738c430ac2157c11980189887013c0cecc43070616ac6ec819d1cb1357e2af80868b1b16344c64c7f8b561e72232d16d08ca4a2c35d48e58442523a136cf5d04da2f8c5448283162208841af826d1496283c4e68b25279e239441396db1541209e41392ec91cb4f3c13687a3164a2a241418b1104420d7c52589cd160e37bc389879515f631fc472855b0ba25aaa63fc629048a4d4c4c68311062622746ca835118fe32625c5c35f060e357a20dc5ad1b6909b61418b2308362bb47a68a8917162a846e187ff04da1f5455b8b25061e0d7c66d85e90bde46ac57d4b8b860e2c8c5c587d5164a0a0c3ca8afb0bde106c5768f4d15120dac66dcb2516224f3c65a8d9916d92e2e591841b15da3d3418c82831faa5a7425481bb16451ff61b589450ffa26ea20dcb2305062e2c550841b0e771cec56e4b8b8afe09b45c58ab70faa2c94a638f55131a22741418b111eba51c25c5c5ad0839106e2bf841b06320a0c5c58edb2d3a06ec58c4b8b860e0a0c588857f08362c1c31487d5164a4f3c9a989538aba2bea20dc5ad05062c4489e827115124f3c59294c7044253143de42b1a2ce11bc14dcfe918710a0e1418d890ade106c6b48b068507254c66d94c7053623d45f28b251eaa2adc141915315f50a6e158829b19b636a43c78b8b160e1f7c55084750536336c592895315da09b455b83f51cce32ca5c5cda912a60ac46c48add19b6531c550847515962c945768111141e273422d8b8b0ae62bec2ee8283156e3d544c68c5921da034c41692670a9d36a61588d8915ba2a8423a8acb070630a49678b07009e116c2b9940d0186490c6d0c3e1066d3626550838308ea254c2d584ed1852013c84642b186320ac4583841b22ba1a0414d8cdb164a0a0caf196d50fbe3b1c034441b99b62c944a985ab060e30a41aa8aed1b12085c20d927e9b131a0471886790e0a11f470c42b1856235a64a98cdb15ba531c2768a8906d607c45928aed0222283c4e68307279e35a41e3855d15f6454c9a98e1f131a18ac316810311221f9c80283269ad307c46c488c885630ac422d8acb0ade0c6466d8b251eba578c14191268563254c576856f0632336c5928a4b141e27342b981710192531c2ec85c715f60a0c55b95e306120fd47aa8f5d196626344c58acb08fe316442988a70f3e0eea14dccdb12a611045838d6906aa0e141c190b3159627345078a4b164a4f3c550830715122bb4a6395e319a22bec9a98245056218ac316898d1326329c62c880125c20a6a6b4ccdb164a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac436486cb07750ab65578ab5157615bc3a38bf90d8a15a423b82ac97f32ad455d8aaf15522ac43a390bd03c215a42b784771d1200e455e8aa91562116c1568b470f520cec06180e311ee297c55c94d11f4923562b7800515522ac422d8a9111aa1b1483e849514f123565488aa91562116c4d689ef0f620ec446a86410efe499c0648bf9065123562b78005219a1256347876a87772aa451589ad0a9a2abc01c8abd1022201c55a8abb1562116c2b7874713de1e144b8896911ee338c5f28c37077612e45ce863d0d8a15a423b82ad152207c4adb8042855b0a7cb14806d09ea0ab21ddc6290c56203c46a92671c4a4a4405483bb0929380636581ef217937d63ea8abb1bb700e44bf4dd98b42315c025868d093a00da6dacb63156936bea148da9840a254a6c5d5972969362636583c503e647ba6bcc30d01920c9a6b4c8690455359e36586c90e9634440b58b5a9abf0be4688816b0916206c6d38e5c927f48a449f4d5d8faa1f3a696c6290219349e2a68b228f3f00c43cf4225ab060892685c1051f4d209e1ab88268b031ed42c042439e82090a512c7b51449183e3d1860e948715bc52140b5816a2aca5d0c3571741337e3148d8a99b703ac76842f18bea0bc2644c6291bb530fe1778f6c98070d5c70245178e5a145a1f1c01707c5208618791428ed7158c41040a18e5a028216ec2dd0ed5300638d8f6082b71cb435d40e180723f3a043c0e1010d05360a6808682a3054404340dd81ba021a0abc157010d02ee05d8086817302e404340a7814e021a009c01302b50576009815c96fb174453e4a2d8af234124cbc5990c2618444cb481dacde191c3dd46b9acde1c145be45798dc615ac2bc8ae08d6719849dc45798dc603c4810456b8ab6158637180f107460c0c578856114e6359c52a45618dc60c0c59380f1074648a41b1878d12d230dc86a8be901ca16a4237857c87cb180495143a395fe17ac57843038dc603c40518be8821f17ac3598c59123203bc35c8ace81df17ac2a686270b9605d2051c0bd12be1a6c09b80f10dce48a437186db0d8a156c2b0855f1b92021c0ff8653089a15d42bc8eeb06aa03bc40e80a3162a2b3c5398af10a9a121c07e912e8147337c026810f07ca0b5405187a7011a2604181889d04d6085c692955307de3a2a087c10f05121ccc75281df07da085c5a09669130103be05e869b0ac2157c04381ff0ca615d47758dc90ab6257c09b80f10dc61b6c362863501de15ac5538131874604c22b5ca2d152e2bb41fd856a945b30042ff8a2d1531300665a898d18b21aca5efca99077a2aba5b2c01914dd2626540920315ed260e57f956d14e648bc578456b96820f244bd82b317ca1eec2ad856a8c8f0fec59544dd8fbe2ec205ec0f10dc602f45f443ab833e0602087c013002e0eac01d94a1021d06a626e8c89007505d60df8a72825f33f4561410f8292586a05ec137245202f44f085a708de3fa41c340bd8ab603c437194170db61b8c91480f1026e2624072804f02ea04bc05e810f07ca0602087c0bd0ac2157c043810f0352586a0bac6db0dc648a40788137131216ac00c80e50d8a06c40be81750afa191c23485610f3a021c1aa896d219621f416a87a71302260c4c2889d18b238a4400962d2ba2273c2a68e5d15012626362941722ca26248b286b90bd62a0457b8a4114cd262695d86b31206241c6178e291682403c53b46b98b962b0a097c0e50b5604ba359d4330b0e33f407e8a608c9b2e544a944df95e22ba47228aac826f1acc07886e50dc62d9409b933109be25541028c251ef652dc11c44df8e6a1ccc35a803b081e0e9a09bcb650d6604dc61f87910dca03c40e18d790dc61ae44aa87cf0f9a1b0c0d68186826f04dc5b280f124521b8c36d86c509be0d543268955040a3f8ca11855b07623d0c4c4924c976f4fac5544989913a3164b1695c5109a121c62246b981e21b8c39a86b50472255410281de8c9b2d9409b86b301e21b9437186db0d721934a79898916eb169c5f4498980964cec4bec55b17d11e4e77a8ae08c9b1b6c37286b309be1ae45b28137009603c4371864d13121e4c7c0897c93132ec45f4497d8f261f1499d8613132d19365b2813700961acc3e88bb70fa61e4c39a86b526763ca411c81df18dd137e5b2813700961acc37286db265a1e74997864d18de254c2d886b909be11242558f59040d1ae62ab852f040d04de07892290dc65b6c09b8be88d671acc37293310d7203c4371895597d2254e2b08d5e8d730a241028ebb296e105a359c6b301e248a437186db13b61b1475387df1e5a2ec409b86b90ab6543498e898d131e1c1c44e8e291a8258b235ccb1115662bdc5428a6b05f24022359c6e301e22fa2077cb2316562bc458a8aff01de2b3a2b5c7070ef90e865958abb15e22a347fb8a728713357457d40f181e21e541c480f10aba15ac340856300721b8c36d86e50fbe3cb422087990f2e0d542d88569010e081432984bb1f221c1435983a08c1f4e74ae140f18c1e00e407886c50ac61ae45948ab92976300a35cc0390db603c42db86b9164a2af475b89d91ba91ae607886b90bb61f2e2ae8aaa8d730d8c37186db0f1225ac617896916962f9418784031f7a2d148068c551e0600c42ae940d0bb626d451989fc8c1f00e437180f116562c9c55d83632cfa3ef22e2cb2b2cde) (ReplayFast.packedGroup 6 0x9aa76dcaa71da32cac5868ed11649383e1fd95471e36263444e8d95161e383c5434ed191fe2a3a1caca9d1c820e5275ac64725053a863858f509d1b0ba4ab34e718d8e4e72042d4f30822021439c867c9ccf085c7184e5994ce033c56a4e4f844231325f8cd9b17e139166ee92809c871ca4629cc530fa138ee1778aea9b8f07846e346638cce0b443314e2b87fe45f20d4c7d929ba0c140d44e1b8b8e2b6a1a1c343118128f63088a3c9c0b3d5c70284db163538362d58c809c0b381457585cb0ac62be2702cb2d12d22f9466e8df5163d2f9e3c48be725011c9639280850cf537d601c8f569bb736646284db582c2006a599cb3318dd360e30493bc9a7b203c6d381f30c8932a6654871125e5313e342805a986b0d74183840a8ee30fec3b846058c0a0ffc3de431b8c5231ac61788c1189e0c6c3d34b858c7249ea3e5c5351efd10860f09148856316ac15842ad89da052e23a8c428037006c55b80eb1576172c557814b0f95006e0a58aab00362af45c282ad0b9210825c2c14b15561734210401b82962aac00d8039155e172c55d87d50ab62ab42f585e715522e142d58a5f174b15340df8566970b006c0a58aab00722abc2e58abb0faa179c554855b155a17ac3a38bbd0f2e2ac43478a7904fa4fec9b491a28bcf169c7e342ad8f6a1d1c0a58aab00360ab4554868d0b4e1e5c3ef8e1b0036052c55589f506aa1ed4276847514f22a443a28ea705f22e142f385450e1a38ac5dd45e78036052c55584ed14f20be43d189ad145627bc2f38431085618841e28811167608746ce45e7917222d444e8be524fe454c10e85e6970b006c68888b9113a49fc9728217174a2ab2156c14b1556006c2a682ad186a34f427685ab170a235400d84ad1d6a153453c8e5d0d8a1c3c38289ad145627bc26c8b3b156220443408c291c6219441488383041f07641074b85970a245269ec14b1c362aaa3d2c37700820be40df884710ea20040908c21137e4fe419087a507a530d64a68b8597ca052c55591530843157455742ad895a1c341568eb5129a1c342fc8c34855b17e42a6801b09da156c52f8aad037e181c9e9414b803626b451589ef0ade171c2ec85dd0bb6570c55780eb007201a455b8abd02962aa426a8ab1055a24944968c6b125224744a784210ac62ab246ac5fb1a7913662a692bf101a1d6c38784d8884330dc2a685f50c0e160c21086272ba61c3c0db84d99036369a26ac6811d8d052e00d80eb00722af455b89ad145627bc26a8ab10ac62ab42fa814b08ea3d74548821914f1052e01c8abd0ac6052a26ac01b0d1a01a40758039157a2adc81c8b852dde0ec426a844f1eba052a26aca9103c200e455e8a7905f22e82155c377008230f4155902b1841006e00d8e0c883b2db43bf8da284cb1a64650410fad72328200dc10f04ca2acc26a84d9083a169c4f0846f0d32006c636441d94f22aa46218a5f1482107226ccab3021e29e426a8ab71522136463e8abc89b300e45578e3b04ca2ad401c8aaf202e381226ac10f14f20994559869309aa1f647548e61209a136455485ab155a2a447f38a5e89ab099426a846f1b6913560878a7909aa2a441af8ea7157a2acc1108c430ab63bb226cc2650d262acc0878a79209a2ec45568aa91886290452f44d581d62aec559810f14f2088455e89ad145627bc7538826821f043c20ec55b1559043e087838115220e1452f8265083a2adc17781bf157a00e455785eb0ace172c2a68abb15521f545d8441d94be26b451589ef01d62aec4158ddb1579043e132869b15662784554841d185a2ab408787d9157a3a9c6cb410f84ca1a6c6168aad156e107413289e10afe135401c87d5155e372408744d58afe2adc26c8ab2883b3acc13244019bda273a132c26500722abc71d8e0d0ab63834132841d1a2a2aa42008ab3155a554c2438589120e24dca8987050f9a09ec3e7441d84ca00e4557841d01d6381220eca7904ca00e45578e0d15662adc20e8aa90d5638ec3cb904d0b562ab46c98a5e883b099401c8e0d0b4e360c52f8df50f3610741aa8a91219a135446a886d0f5e31cca104df59bea09926c1c26500722abc6c18e3b8faa38126c1ce0d04ca169c3cd8ab5022200e455783871d123812696c2211a59099671d8ab1157a38346c18aa91c8a29e41328ab304422ab455e85f5135a28ac44e8d95043e390c9918105020628e464c4e45955a3edc1778a5e9b0738ec5568abd0bea2acc5588629135a28ac2438d832d22099655e8e3b04ca2ab2721cab304422af47538cb506be3ff271dc55b1c19386e2ad814a9c1b00147cf490fab52009a200c795155e0e14706890f0faa43fc2004e0d8f2a2352702c5cb1575327655489cf1559243e55e8795155e2acc075890f131a316464e8467155a273c7ae8aa8993b2acc55e8795155e03ac487898d1b2a2adc3838ab1193a325423e82171c0a156c2004e05870a2acca8980490b5a1a942709211012251225fcc77f0cbe0d3a4bfc6291ab1243e2f795d691ab25fc55d45e79036243c2f3454997ca3a5a1ddc527058e206a156caaf15762aa455889ad14560ab454883bb1572152485e81f30bb22354a044549956226b451585dd11aa369a1ddcaa90f0a25c467182ad15222ac422d89ad13de56cc47b95b701922fe483e863d217a499c0f988050776010c2a484b897f3)) (q (ReplayFast.packedGroup 6 0x216382808505b21bec4df8b3503662c725bdc9071c52397454684ed17d106ce6fa89be81af03f41b08813101e20c440d91f303660c4c06b8cb6966b398c6ae81ad1202185a544cac11a9e299250acaf31f0e159a29cc5391cc5135e26b8af28ec700e45f446fb810a1d8c61687990df626fe2e18b1e8ec7170c0428b1f00721d8c2d28c8b137d1d8e2e18b1f05b21c145368a89153e37d458e8d5d0ec628541f6914f00352a265368b190b862c7c01c870507022a1c17c8a1522e20fb46ae89be942b170c58f8039117a24744df85c3163e0b6438287d51cc642e42f48e5085b32c642e180850e0a2dec50a8b1d0faa35743cc83ed161e2cd4662904d1046006c544838105b133165758b190b862dec01c8af9142a2c7404287d50f2e33142d38e1a998b2c642e18b7b166a33945368705142a2c7473185e9200e159a59ac5c316322dec50a8085163a1f543cb80390b562f22523cf5d1591285658c85c319c125fe8a68d4c8b872c643da80850b8625fc50a8adb0b561f7c3cb4a158ade170ca82497f94da1ed42e187df163a02142ed8adb209a38ea2e1cef50b8601a457c9547010a3bd42f7870d0e1e1c1463f84ed06aa0e0c5438a9f142a0c1c5828e671b3902160428b190e1a1c3caa3868f150e3bec74b80690d1a1a04582804f12fe067454f8a1586d607c417c8a471392282c80a83fb131e264c5d08e2910020f146af497f95f217bc725426780d22852042c085161e2c7c3828e970faa40d473182670c2e35741f6806929e600f454f8af9060e0d5c662897f16da2a1c91c8efa92ff3a5c3828b1f1aba1f5481a8e6304ce185ca79803d153e01a41f6849106ae2bac52389c914161c2c28c85e91142227444088b919fa2b243528ee7150e359c4bf449196ca2bec2488aec84cf021474b8705163e35741f687d51046006c13384671d222c64544cb3515113a460428b0e84cf021458f8e970e0a1f54411801b04ce006492e8b359b86165e54f83b32c1d099e04294c1163e3a5c38287d51046006c03482670d4a156c2cb4a89950e53e453645979e822b6c3d783b11d0a583c7278a8884cf3a5c3828b1f1aba398c51e82db05ca1f5441180850bd20134355855b1b0a0e0413381e115b62b2458294c1173a3a4449640859d2e1c1458f8d5d1cc62cd43ea8823206a165c0424f158b8e2b5a6c2c7d523452cd674b8705163e35741f687d5206a398c03486171e362cd46accb6515f62bb45508491892237ea59acb1f0e0a3a5c3ea90351cc6185c78a8681160a3a5c58f87051aba1f5481a8e630d1e1a0430b853907da2a1c54f835903e20c1c6ac8b35042e0d2c92c889e9ab33a5c58f87d51f5e35625b7ca9914ba37ec6c28b6e9e371f5478ac03d03853bee74b8ef580d22f22773c69916093b761d993be9d2f566c4df4db381fa19da670cdf516f7562458b49bf9eae2c72459d66f1629128634084a08f4b1a0432747158b3a158c88846a98e361af2301c4550c81180606a80011b6514b62fe8601103d043e23786990b4e1394270852d021d166e386860318e115ae234865484272dec195408380de1bdc041412b974a2a8c1098a991dba084c54c812b154a29dc5d28aa30cf62a740258a5d1c821c5438285c7152a1e2c4b8896912ea38a45a58c371a8a37ec5488a9710461f5c54f87a50ad6166c54d86a9006e11f445948238f9a1f3c2068a3c8e2b4a9c51389a913d62cb403291168ad715ac80b87d70d7a267c6868e2308de1aba109c67b153a2e945518e4114ee00e427e822114ba2cb44b48b4b06a203f4864412b94ee2e94551867b153a088452e8e41144e26a44f58b2d12d625c44b489751c5224dc5f28b4b1002351454885cb153200e455384fd19c20e5410993a3153e56949cc83510e0a03e438a812b153519ee33d8eed0cf62e945518a5d10462a5c07e818b110225cc7c648238f4619ec5d28aa314ba390453b8a27135227ac74b8aa105f23b9ca258f8d07f20fdc1f7897112ea38a461e8801137e1e9441185cd07a63fd42848e5c90471274411821724622a7a3d2ca5d1542289c4d48a93201e14242e687a49dcf2e945518edd0cf53a5e33d8ba515463a5c76ecaa71f1e454a74bc7d7200537be4518975165919ee5d28aa314ba390453b8a9922f219ec45189751af919ee52e80fd154600e45538ce10e0a13f451389a913d6296499183510efe0c4c10b82d1165a25ac4b4897518d62f9461b8c4910023a5c2c48b3b103611f43f4867b086e473c54995930d062a8454d82f90c7a05ac6d34ba5870e3b745d28a971bde158c54c4e9382c2080400d4def870e3b7453b8e41174a2a5c77a8aa71bde29742db8e93154203ac8c28aa50b3a4442749c70d1dce2a4c32c89a913d6454c2a68e9313193bd601c8a991dea16749534ef580722a643cd87d51dd92e9652e8ee715263bd401c8ff115322a842f58ba49deb29741778aa69dcf1a344fa879d0f322a542d08a9705de2a9c2ed87d515493b7676e80051f293b7653b8a9d070e3b9c76e85a715361e743cd869f154256ac55380390faa2a64776c5cb15493b7653b8a9d1dba2972773ca9d14ba278476eca931482445a670c7b509fa33826f7ca5d0f6a13f453b8def1dba2a843dd9507132537be1c38a77153a37bc54d8f3703f50e563da83949dbb0e1c0759185154a16749a742098412) (q (ReplayFast.packedGroup 6 0x2c945539525204e0f545718b1f202e2c34594878912d225ac6358c731a0e0ecc1928c3714ae276450d855d023244a4580817121da2ffc93386390b9234f21fec85d03ed0f5655e83b316521e244b58c73064a03241ea901d16190f5655e8b290f1225ac63990991a0e31ac5928a5713b2286c6c48a450bb2203c933926083d31f840dd8b1e828f07c41b981e91cca0a74933814683d307a4409421f802e14da0f6c21f0e260ff472940df8bde2bea05ec1ed017a04c45d283bd0036080406f8be883db02f402580df02623d040f685c307aa0014100846300363a9c5a2898d13262274400846d1d8a0ee4261d09f085511b65378d3515d90f5609881ed017a012c1ea8e0f08c71a647a443d5826207b41ea8af90bfe2baa1eac1ed026202f44898cb483db037c5f480f107aa02220a6c14d075102f606f8699185a07b423a80bd000a1944327846d08c626c429b95a9092f02dc048927283db037c3b480df185a1a6405e80050ca2193c4cf846d08c614da06fc69901be07b45e4841b9c461b8c4cf864f1c121b021c4c699184d07b674980df8d3200f406f96ef00d1037e34c86f90c3a0f840f6803d0ca6118c19d80df026209342e196db009638542988fe110dd07b61c48699007a0934b6d804b083604c42e1801b1e8207b220dc5a1092e00da1c4c03d0d321be412682050c3a0f84b6d80df066e0d5410281310b8600f400d8c6f03db3a9c1c494d5131a263c4c9889d1c522004b8985c703da0be4540424d9c461b8cad4864f24e611b42318091016e14da098c131049a1a6415b8b1f06e2106c32884c309ae00f45d58f9a89af2a3c15b8b250262093434c8b1f09860be420d865103c2193c2368aa7194a0d6400d90271ccd130e1268131056e2c7c1b894d8883704c412682b7163e0dc437180f11ced0dc634c84dd0dc6328215bc0eb09865362126c131049a2a9c15b841b0b4e0dc4075869f16560f245868b170c522a3c0f88dd317de224c2268c3d126e23946f2803f08fa13821b8c41b161a0adc58b8629151e09345538b1f06e224bc49d8dc50d8a135c00d8da30e0a182e698895289af09340b04371951e2c341268aa7056e2c5c592836b03e2495215bc2b701d6536426182b78836254c0988b1f151e093459282b706e21a340b0801b05120b943d494191b364cd435e846b03be411c33893b48837093446d952c86e32a9c2f390b314ea3e6c100801b0766330445c9036856f3b6c126c131056e093423a832181b23762126c2b7026211d41268af319a223a461d42b79262156c547835f162e0884586862902620adc190803d189a006a190c38308350ade3ca824d94ea2bcc7c38c3f166200f45954131849a2a9c0988a7515a2392c54782b70642135c3408b1f29b2276c49f4321856e0934553813114ea2b445478b0d29b20c8406c860a8643392c547813114ea135c56842b7849a2a9c0988a7515a2392c5798a8f01d62c9415b8b0d128e4fea15bc24d154e00f46d78b1f09aa24c2126c131063209348eb8f9b29b2080400284d500d1093658f8a8f026229d41b88ad10082093415b8b2b01d61b8c5928895037e239c4238875100204846108321206d0ade1268a8f026229d41b8831915a2010472582b70d8a2254473887509ae1a046c88651042e4e7a44ac13114ea2b447258af3151e2254592854d1be2268c8444895951e2b440988a750082392c50e8af2856f1e8c1268a8f15a204c453a80411c962bcc44a8bb9056e28766f58d1b16c526fe3548b16856f2c942a682b71be2422407889a3937e2c5a44ac7a3049a0c645688957112a2c9415b8d4101e21c147238026912b0934547813114ea0c647258ad10db638444cf86bd0e36135a126ca8f026229d41b88ad10082295c4ec8a1b161a07c459e8b2b143a39144968873112a23ac12689a3042e3a446e28b170d0e470a748c6d10da6204c1e491cd00161fb2722c88115a2392c5798a8f026229d45868b3d143a37ac2ae8f870b0537ae23e84871fda2c5a50ecb2b06e22c9450e82b71acf334400d4b3d81d6182e59281c5a2524fea098c1c50262130e0758cc4826307146218aa7151e0d647258ad115e62c9458f854d02622c5c110848709862c3405e860b0caa009c2268f871bd5182e54782f903c2267c12486bd194e1c144a89066898708843149129021904c658f8b25038a310c5538a8f0b562b44098863503e23b440b0801b12a60a2426192751fd24e82261c7051d86419c1d884c312a107165718e4b02222b445798a8f14ae27641af8e45164a2c7c49894d90fb62c3430585c71602080400d8ea72a5a0c642ec85dd1ace31ac5fa8e01167a204c41880d30152350c44f889d1c5222e40e2937320cd359e5688a8f06be295c4ec8a1b113622dc46f894f1afe38940e29067043a120c6b347db8d021f6a725ce4b2d5d399e7538edc9c9715bc2b18f9a9c8b03aca6c4e3b997a2c9270bc1bf06ee047a26bc4d7162d04c65538b0d0d0204c461444d795e603f424382211a32487c485877f1146135a6fac1a50025353e4a9828916ba25b229bc6bd0d8214dc27d4c618e0a170c630867299c339143ac42e5874e3b0c20b82e50ce933162ae82b6985b2c7c3b485ad1de6383a59ac3811dd526fe22687a4836706cc96046fb8122023430b8e1685b3398c42b8d5c836711bc4a981d90ca5) (ReplayFast.packedGroup 6 0x8f48cb805300aa01cc03a807700a2442404c878b12d625cc5fa88450242287c0738a33056e18ec2b942b7813602744d78a2f0d120bfc525428b81320ec414542798d021a0c517867f04f2292c527809b012e02743c589711c5230f467190c3097207842268cab0ca909e63408367149d072e6378449094a14cc4eb890882cf07a4098c13102ce0adc59281cb04f213b4347879714ea156c3ef81bf058a2b442a6832884f3072c58f813104f22c3434d80a38146194415fc1ff12a509e61ba8b1703960adc098823d0c5209e41628ad10aba2bcc2438b250a9a286c52b8b011f0e0afc4e78e3d036e06fc483870b0e1220fa1bac55b0395059e0e5856f0b56238c53a837501d6059c59543758396169c5688b250a9a16ac53a81bf0b3a0ca62ae8a148597471c4a942bf96023e1c4e78ded1c7509e666281cb8262072c16294d883973e6c09884950009063e2438c371a31059e2ae8c3e80f3059c03c8021085e30bc60a82a30a1217847a78c2f182a142403c8021112501e66398309077e0ca400f8167085e30bc60a850902e201e431a86d518e60efc734835d185e016c18488a7223e18dc2018b2880f331cc18483bf065230bc0b88c150a12007c734805b085e230403c8375018a284c58492672d0501e61848c73077e0ca4734805b063201e4ab78b0880f330bc1df8171182a142400f842f114e0c248f091df0fea205c427883310fe180488285d100f1059e02d842f114e31cc61783bf061230541e78509031e15bc0b385b70bae072c7348329003e1fd440b883310fe18041ba8f828397059c6178637079e3054284842f0bae008440b885d06120c6446081cb09ad059e31b831902ce072e11e816082cf072c1cd8c2f182a1b1c1e788a702cd072e1c78319185e016c31b8c150d8a1b1c1df818f0ade14241e7842f114e31cc18489d115fa2c24a9f8c4f0ca20784734832902e21fd440b883310fe148a0c7cc2f085e016c0c789d10c6e2b7c15f8877109217945948727077e30544538c73061229342028329019201e446082790731063e3938c2f0c6e305436383cf114e0e6c0c78ae3149a059e20281672a620b2c0e592f510f510160108c2f1129063e1cd8021185e305436383bf0a120f3c21788a718e60c242f282bf102e212443b885d059601e4192837303ee00040e594be80f330bc2f28c15114e0c2406488c1028a063c03c439b985e0efc31b8c150a120f3c21788a718e60c2418c8e6906520dd400f81710fea205c427883310fe180406488c100f2549413cc405080e09e41cd40799c6e32fc03c82788e4f30bc1df805b0c6e305428483cf085e229c63983090b6e17442eb872715c626d43fa8817106621fc52688db1cd20ca41ba860091b730bc2eb8895982a1424449c42f0612224a165c3bf06120e64a9882cb21dd224e44988c0910f2b743dfc6c715ad1be63148ae68c6f172c01c805b1f060d7461780390bc226f43d183bf17d218dc79e856f182a1424362842f114e31cc1848ba3064a0a8c40b8813101e21fc418884915f218048e6907708e211a4a6b85368c6f00e402d842f114e31cc61783bf0612172c57e89bd1e42178460a91e10a12176c40888171026221c43f883106de0c94300878718ba4c5202dc7bf00b630bc60a8e050c6e229c37c86c510ae2cbc3638f3c91270a8ca2c84d690af1f64657871d0f9e0fb40d68e3704e61afc29a855b0e551efe31b83fd1ed91be6888863780b60ff4617803902621e5434784db0c6e470c11780888c6f2c34ace8b2480b718dc01c83fd00b604c434d8c730f4653642d58a7506b62e8c0f08b1f01e2194231bc5cb00b61e8c5f4859d0b56505c9828a668c3b240442b405b98e630bc02d879d06aa30545d186c503c2194202dc3fd085e229c6398c2f077e0c24349869b0d0204c402d8c150d8a14245f183cf20163d5c3d18be90abe007c06181710afa205c3fa847112a621fc4278537038e441413980ab072e063c2e5814480f301e40a2452386b618021fec8a7185e0c245a083f50d8a38dc13983fd0c3a38142ed86a90a46284456c45238aba30bc5a086c5114e0fd471b827307fa187470286a90a4618d4639830906320e3c508903e8a47156c1fe86a10f6a1e8c7c394170c3a30bc5a0830918e60efc291835526062302291cf55132620044c68c59108230bc5a088a707ea38dc30e85db077e32fc0b385090612447c2178c7318fe0d5ca9a8d6f21c2148c2e581848c3b0ff43a38c2f114e0fd465f816716821424184911f085e31cc1ab8bc10da90ff661788a707ea32fc0b38b410a1238dc184911f085e31cc1df83fd003e02ac40b8813101e217443f88311092187437c8b430c6e39a41b680d50ba2051403c8279118118de0e5863703ed1be656e8cfb16c918de0b383f506320e3c11e95e3202643bc45a80790e1e2f940a285b90f7d18766178b410a12229c1fa8cbf02ce0c2488f842f077e31cc71b83fd003e204c418881710ba02ac2b780d506da2e8c52684d711810ff6192832906d60db401081cb16ca205c5a183fc885f10bc2e1c5cb1d6d10be2ed8a33013602641df83f5085e22d45f2855b192628da298c5cb1475135e31b91b688c7169c756405b8072016c098869b00b50bfe3c28bd90eb507a60f482fe87ab18b418a8bfe83d307a43f0892283d307a455e87e11652)))) (q (q (ReplayFast.packedGroup 6 0xd5c878409b812e294c2e591d8812f0dd408b8a2303a6293c04d807700ea01cc02a809900a2014c21782a51466025c513803d14560fd404e8a3708ce3abc6ef9109145e287c22d836121ce49b4218409d813202741cd8c871925025e1528a3306ae025a152c375022e288c0e98a4f09da156c50f82ef146d025e21783750132027404b8a370736189c1528920812f045c51181d3149e025c03b807500e6015404c805100a6119c7578ddf221228bc50f845b019e439c8328120885f0dd408b8a2303a6293c04d809701320d541c08385144e287c1fd8307086222e4420889d14b228dc2ad905514650dd608b8a2303a6293c3478099013a295c75b85c314a61f545d98a1f06ea413451b839b0acd106e1f694ae83a72cb420d8eb714ae10bc1b1809b013225cc4ba891d100210c41f68fad0b9617a40e98a5288370fec20d442f94960d8c04d809d08361e1c1f683fb12e225cc52b8e29123a1d6438287d30bd23eb2214c20b0669106e1b18b2d18ba55e2202c5eb1f590e6e2f585f51d6d0bfe68e828b83fa254a08bc117149e1e1408b8a4f06ce25c461e828a822f045c17f8377800a0dd451d42ff85fe0dc62ae8a3a85ff0bfc517807300ea014c03b805100aa045c4db855b146e34cc66a42ff86e23adc1ba82ff14a60dc452b83770e0a35741f680eb010a1f5404d807700ea01cc02a805100a6169c5d881bb1d121ebc3cd91091456289c1d8835506125a821bbc2ff14a60dc452b87d51d6e01cc03a805300ee014402a8117136e03ac525919b12a236541bb8da522110dde5d883758b8e28ca1b8c07300ea014c03b805100aa045c4db82ff14a603ac525823d0f6a1c1c8cd894d17ca0dd451f80bd0aba0dc451d85ef20bd0dd6039807500a601dc0288055022e26dc17f8a5301d6292c383919b269a25421a4c7070136027467042ff822e0bfc1a48a4b0f4601cc03a805300ee014402a89b70b9628ec75b8039000a36dc26e8a3e86930d2451b82ff149601cc03a805300ee014402a8117136e28bc9a185c28693045c2e58a3b0ab6001217fc35f00e601d4029807700a2015408b89b705fe478cabc83b107720fb451583fb14ae06a43ec87d10f9e3c3476542ff9172329c145c07300ea014c03b805100aa045caf689b6822f01dc03a807300aa01440298117221509e671a843083671a0c2f381b30ebe459a125c2011475045e13c8117149e0de41258a3f0516292c36d908703c20bfa152c80106910a2e04d809d05fe1e1c0f089710ca238a4655424b822e293c1458a530136027471789711c52092c8d78a4a8497026c08b8a4f06f2025c13c8e2f12e230f41df824e822f0a2c1258a53013601dc03a807300aa014404e805301b2292c08b91090d8e1d6c4a78c2f1ce2172c5158cd11475045e1458a53049609e406c8a4b047a0dd4027839b146624fc0ce806d143e0ddc08b91e32af2172c1dc83ed14760a94515439b8516176c529437581b259740d9872d06e10d261fd957884970a2c529809b00ee01d4039805500a20274029824b14960d2488486c70eb6289c1a48951194e358a1a4c3490516294c13c865101e214c2125c24b04f208f48e18b710445092e38d8a270516294c13c807700ea01cc02a805100a60ca488483750736092c1dfc21723850e6e1d8809b013230f421788bb14563a941f6836b08510dd613c871b144e0a2c529842f14560eb45c886bd1e16053c3b9424b83e2026c04b824a869307841458a53144e026c04c83c906d610ccab988b886531b6c35442ff8f0e2f34861428b851628fc13c86e305fe32b4180ce230dc6193cad4850d053d0bfe11e8279051628fc16290170dc6388c20d899f00721af416bc71b0fc10b1680b80eb0faa0b1420d855d017a1f6a162c6e30c9e388c01e96ef1f310a2e1af82d7149e0b14525828b022e478c1d882fe822f09e404d8097117222ec6538e29049e045c8cd42ff807a28ac04d8099013a1ec4362875b12b220041f7843085170b145258635047a026c04e9197187a329c45d895105150b5e1b382c51496026c04e878712e225d4714880105171d6c8cd86c505161ec2162c279047a03ac52782c50fae295c1bc809b01321e1c4ba880107f610c2162c71b0dba0ade35e877509d60b5c180427986be0adc52786871496014c02a807300ea01dc0288279221208f404d8099058a289c8cb886d10e630f46538c73123a22ec4a8832914a627b451582ff03750b1615b8a4f0d0e292c029805500e601d403b805104f2442404d8097013a0b1410b824f10e630f4653891d117625441a491af14a50d2604d80991d120bfe3ea843123363eb43db8130858b0adc527868d145e1a1c5258097013a0b144398ca71772254425b847d0cfa1c148cd42c5856e293c34686871496014c02a807300ea01dc0288279221208f404d8097049e430c17f81e1058a0cea194c09b013a46ba17fc3b10d1a07843438a4b0136025c04c82c506720e0c3c88a1f05fe239c4238801023e0d2421442ff945e026c04b809d096e11f433e8e890e0a3ac452942c5945e026c04b8099013a030c16290e7096e116c31d847d146619f46218705143e1d545eb8120858b030c04b809911be239c5fa88470242287c07389af14650ade3c38971187a09e411e91972186078415b833b07621e1c62e91e2856f030c861809704f2) (ReplayFast.packedGroup 6 0x20fe017805113bd20ae028802f10550866028802f043116fe02885be903f0144ada481b80a246fa0e0c02f00a20702294c02f00a214a2306c02f0c19122e017848a902f014401795d288f300bc23c481580a2304a406c02f00a22032409c02f1fa11e7e028879e844b0144112481180a200bc6aa480f80a2414a3fbc05112811fd60288c848fe700bc02889b28fdb00bc02892be8fd300bca44461980a200bc30c40cb80a200bc06547e780a200bc87e47e580a24a920c6c05103191e6e028802f2c9d1d7e028802f19f104ee0178051027505b6028802f02d91d5601792668e7f01446ea473180a200bc841472780a200bc93b43d380a20f4a38fc02f00a23f12334c02f215118ee0178051149118ce028802f1e311806028802f1b95170e02891808b1b014451c458b80a241822c2c02f0c6514e60178051216d14c60178ff48a4700bc0288fba89af00bc0289106899700bc3f944b5805e1fa2259c02f0fd9125601787e688c300bc0288b3a889300bc028881e885f0144017881a880b00bc02887f6880300bc028881480ff00bc028807e87fb01443fa439b80a2205a02ec05100b90dde028881286eb0144408437180a2203a1b2c05114610d2601787e4866701445bc42d980a22cfa152c2ef14c109766ca8c592d163874534415d834a0572125c30f157108c63cc879b0b421aaa0e9c6c30a6a323a0b2c6910e61045e028802f114e0c3c5a28f5508064034942840b0a4e3eec03f80af10fe1cfa01ac21d04522a12019c27700630e5c1ce8165221900be0178a1306c600c40178a13022e0462018c1d3006a286c0178a13006600c44b48b4b07f64ee20e9c02f0691047634880cf893a2cca01ac9f70072171c4ff402f805e30dc12e8230805f20f401a89f304ba27ec0e98a07006600c401789e308ea27ac1838357069e22844409192805f00bc01881bf054900d612e89fb0496286c06784ad006200d42fa811c8497033c256825d13f600c401a803913fe17ac08ec5850496241a067c0cf04ba27ec0e98a07005e00c401a8a0f023a286c01c87d91fe227fc70683550bd6278c2c2890b108e412208ec25d13f600c401a85f527ae162a067c25d13f600bc01a89f7019e0d9450140cf93ee033c50780eb0bb6285a067c74703a6281c06789e304ba11044fd802f006a153419984b3089a1e9408e87df0dc6282a08ec1d3140e097406789e3088200e447940cf895a09740e98a070222033c1aa811d06e2280a08ec5b11851033e2568111009a09744fd89f703a6281c1b88a030d02033c4f585950216283c4f382ab120e464a067c02f0062033c08e82d910790dc612e89fb13ee00bc01a836588b612d4199c8dd05b330dc8c9425d84ba0cca152c361023d09762e3855b13ed092e6718fde83a7074c4fd82d9054a19640198035049618a45058a0306060dc4334870506a6286c3838a0f0d2638443ba87990f2e097426543538f9e1f34a858a3c8497560c49d887506e20d9412583652b060dc4501893b114624e45dc82d9054a074c4fd83531d7a27cc0e989fb05b20a94017803506e90d96ac18371140624e45dc81d313f60b64152802f006a27ac1b28d47070227cc1bacc2b213627da1b2c9eb2b0624ec4f382a503a627ec16c8dc313c6228c43a8033005e00c41b2837686e324ec451887503a627ec16c82a5006600bc018837113d63cb44f3837506ef0d3c1a8830f003635d41fd8a0f0352286a1bac2a503a627ec16c8dc313c63cb41b289e686e324ec45182d9054a11841aa83591d66279a1a9c35508c10b6650982d914361e141528033006200d44b88969126e2d2c33386690efe1c143e783ed06a50b661b180330062305c73642a5854a00cc018803506e20b644b88969126e2d2c1a7877f0ccd0dc61b18a1286931e1450942d9a1ea0a9616c82a5140600cc01a8c99143624dc4c786590f2a454c4ff42a5854a286c16cc0390faa0b644ff42a586920a944f589e703a627ec32c836b06e2283c3498a0b0606408c708899f0d7a1b0438f856324e50dc6019802f006a1c1c3348b891ae90d2601980350692285c07587d5007a283c50d89ef0e0e379c5a2434983a627ec2e583338ac627fa152c1d313f6119c50b86590ab627dc00285d113fd074e15289ff03a60b662e58a1683a7074c509833305b2282a199c0eb141e0a944ff857f006200d43ea8a1b1f0e16345ee42d9806600c401a9017140618a490f42a58072286c9eb8039143617d401880350b15092e501802f11ca279a0e9c8032325045e3c58d732325026e0288c370b0e040c5f28c490f7a10641a291a08133160c5724097881e0ea40a496be80ef2bec0758afc80eb04445b28af107462b3c6938b7b0b05011e347872d008e19d4117803912a901ce1f68ec080ab17ac77740478ce614e416c401d80a200748b0804680a7014400e802f16b5014604c805114a6172c1b8405181320dc404c809b146e01cc03a805300ee014402a8097136e074c52781171446092c52b87d51a2a28bc20084048497074c52780eb1496026c51b807300ea014c03b805100aa025c1a489b68137156c04cc09703a60ddc527409786ea1ed408b8a2303a6293c347809701320ccc513409986ea026c51b809714a6074c5278117144602641fd835728d6027445b88b501fa0ff45f28a1f14560914276824a813b)) (q (ReplayFast.packedGroup 6 0x37241328a8115860be40f188b912a2375c215906700360fb438283fd9ef6254a0f1c3fd10660c1c1ab83c91122227462c93c711924b9406a81e3000614a2135c199056204c43ea8aff0fb22bec4de8111037e176c56a842115ca333c04e83f707f209ac1e78b410bc2177c29886c506ea099426b84611586189c241891918b2483a135c2b1026206fc183835703321f5457f83c90fb22bec4c089851082224444e8801023e23241a788cb086600fc0f0821715020bb434d826a88430ac409881990faa2bfc2ed82c98ab62b52158c9bd05622bfc1648a8111ce2bec1fd84210b2a2a6497488270f76085c38292cc88432bdc210861d05922a041588aff143a1c52473c19905621ed43edc7470fbd026e57b870715020fec110898901361eea30ec4210c3a299a38ac71515311db64cf91628e2b26f41fd8221104d187615887b515fe30fc1ca444f84161a6c1c0810b0ed90b26164842195aa0ac42ed8afe85930b246e4804d05622bfc2108a0f1531108653389bd10560e562ad8ae485930ac457f89bd1eba299c1648a9906da0fec183887311ce108472c42c985624c9c5f442b185620b2434d820b1c462be2164c2b1007a0b242278ae51926264c400801b0f0601dc540941514ce5b6c6218ac3072a2dfa227c2b1007a006c075878300ee1ed42338a81083a2b0c5bf8085072a2874040439581d61e0c03b80850e0e1f6c57b42b18f6a0ac41ca841d88ce03ac2ad80bc872b0ac423381990f06036c03b42b181d60e5457b868105621c140428f110dc63182158c39515ee1ed47c38ae515320ac41fd830706ae36fc70c898d08fa227462d946685630e5457b87b51f0e03ac3c1807715021ee44c78e2920ce2b0c05e810f0562012a1caca990f0601dc65d878300ee1c1c32c87b51f0e2b941778dbf14ce2634b6a8c59025d06663c1861d02620fec0cc844f15ee107403b83950e0e119c79687bb199e360454c441d8332299c30e8aff083a30fc572441d883a2bec3498aff0e2a1e5a20ec61d02622bfc2278af70332299c1b083fb0e0e1eec4c6889d1b2a10745408f2d203e2a62227c19914ce1874098844f14770bbc572444f8d0228ec22782c515f128ee340904d17d106660cc8a4915ed06667ea8ff31502187409883fb137a08841ca8aff104e2a6419f8dc30d26066457d43958cb22a041af878300ee03ac51d8c7d003600f41ca4a4b8036537472187cc94932ef42d28440948b0d84a0a8941116904365728221021928fe73a8ad48c3b2be430e901712fa28fa30ec6810c3a393251fcae5202e2bfc57b8a3f195e1f343e88afb0e66285c207801b07724c147e08a671fe62a0251fc30315ee2b9480b8aff0bd21f2c382871d15f628fc56184870a9a4ab45b082f905ee245446e85df1df928fe5d8910e8f971f3c3e586ba8c3b187491e4a3b861e100c4c44a39a5ee33f230bc091011a185a36acb9f186e1b5251bcd1f0ca10eee1dd8370946729849828ac0946323642244a2f88de486a515c7d9171a2d64297945a934f08845b6927f07da269c0984a1d87062872513cb551885282e2d38b8e93c311bc4f08699243615f44af8a0a9447336c3ea80eb142e36f481a4a1f8442281a487c0f1121d2876073944512a52086048808d1ded1cee39d8aec8917208474589a114ce296c10b821d24960be433a83b50e0a122c6704a1b99062bd2157c2e505120abc37f4a178c2e0034a9587d089232a841f784908eaf1d5c3134a1581ce0dfc2d4804927d204ca260c4c108c1284e073837f19dd155686796b11cfe15524ffc9ff12a5195e2388656941f15ec18f4a0b824a012a503ce0722a50ad6730819a84130ad41044a03808e2c724ffc22f1de115ee105932507022fdc2bd833893fb3c0c45040838d0a020a4fdca8f1a9a29e24fbd68f154d27ce072818093df10c414e83d293db06dc3f649eb8b5215f24f3d03915f11bbe54c9337155d195e377865693c7354c58249df954a191ca1b8b2a93b72ca45868bc7162d275e3858e6e936f092c5ff49b395de577c2f5803915f90a567c58295151526c60de81b72dfa0dc24d1cebf0f67163464d477d92d230dc4b889370dab1ecc2c4401582623e1c65a898d18b23f242c380f310a60054add85c7025f04bc57b4015803204c400a80bd072a1b54314877c802b0e1400a484d909a2ba2152c2a515810d265b6834892b70f1c94a49479dd22b6237cc6f915d125065cf8b4b083924fe1ab816d113a1fca49ac49506e124c622d8b9d0c7a0a8c40f426d885e0dc20ccc70704da29fc110835f192206643dd426d84da1c1c110835f1d2a4ffc6df898d113a365420e477d938a1df456c8219150909b6540826d14f51b565818a8318fa2a6a320d2930c81026e4c6877f126900be017809a80a3014436a414780a200bc0a34771805e01443b8452d805e0144296492380a234f206bc051005e035a489c02f00a23a8226cc02f00a213621ddc051005e0eea484c051005e357a480c051005e362a474c051005e2e2a413c02f00a2209a473c051005e256a141c02f00a20a0a260c051098123960288da688a701440178452805b014401648e380a22e1a46fc02f00a227f246dc051005e438a032c02f00a20192450c051005e4caa21cc02f08712256028802f1a15224e017805124692186017805110c121ce017805119e9) (q (ReplayFast.packedGroup 6 0x18a403b87d9013a2a041c78e87149617a451e810c825f066457a80d915ee18a40758aff00ee1f6404e8a810f060cfc3cb8a670136006c52581a90bd204342ed8a3e813748243f540298d8e0be40144077813a04bc00d816101362bec0c78ad5013a01dc5338383144d01de098819915ea1e0c04d807715fe2bec06c8af7025e006c04e8a81137a50ac59c81ed0bf217ec2ef81c58bc209b2097c1310f06026c03b8aff025e2a640cc8af5013a2a044de83fb11d104be098818f15aa1e0c04d8077025e19241c1855b1476299a097caf901362bec09880d9031e2b542ad912912a62b946028bad025d026e0c78ad502620274540819915ea1d1c04d8aff1b6e2bdc3ef88ff0bce2a64561804f033a0714533426b8e1a118204dc09d02622a041af809b07f6063c56a826b116a09e65f28f6e84d70274540813103322be417c8747031e2b54a0a842b14ce0ec42d587b12d7e1ba4072940312a611d434682af17bd063e098809d1502066457a8783137a290c03b85dd031e00f400d840315f209aca0a924b14ce0ec41c196bf01c60cda135c35f05f2086420188bb116a38a45f28f551e3a2eec30f842f11ca397210ccf01204a34420c7c19915ea1e0c03b809d150226f454c81f106b20fec17c8ba107621ec436282190c42187cb238430819f0f1c298409d813a04c41358ac31eba299c1ad868f05de033c572409d831e09ac5618f5d14ce0d6c347809d089e2b52135c35b04d60d6c347818f072a5b1453381bf02621e0c03b809d15aa17642ee819915ea26f41fd8361090217e42fd87ed04f21362240c13107f60d6c347818f072a5b1453381bf013a2b543c180770a9a066457a8627123224544708be51c4a3b3c3e043958262027456a8783031e01dc2a6819915ea17642ee835b0d1e26f45728f8707f60db448a894d11aa46e426c436d97ca30dc3e08ecf0b050d6e1ca8af7031e027456a835b15863d74533836d089f1ed43ea88551aae2b942b28a9886db063c5618f5d14ce1e0c03b809d15aa08f40cc8af5137a04c4383836d124a24b44978be5108a225c5a287e5003600f454c436d8f06063c03b8131013a2b545618f5d14ce066457a823d137a0db454c83811d5e28ea1b6c7070bb217743fa8cc9131a20441b885450c3e1ef495583ff085d0d6e3c1818f00ee027456a85d90bba0e540cc8af515ee18a411e89bd0a9a0d6c3ea813116a21c1c57291f52d8a1b1436588e514ce1ec440883b1125222444708d95173a389464a81c909020db21cac783031e01dc0cc8af515ee18a404e8ad5047a26f43528ac308b615342ee85d906b61f54098870723ea1b1436588e50f6220441bb83b1125222444708d9510122e7471284b9192a0724240804306db24c49f2849486b7063c3c1819915ea027456a845b00ee18a42a68af91d1206ec54c87ab0f5e006c18486c5076252448258ae5125e497444b8cfb14cd063e5f4809d813a299c4b386a115f613b457b8385089e066457a818f02622d441ca418f813a299c4b386a115f6066457a84ed15ee18a41c2844f24721f5457f86c7031e2d241ca418f813a299c4b386a115f6066457a92390faa2bfc36385e10bbe0e14227854d09da2bdc11e89bd0e161c240c7855b15ca121c1ad85f7085e1fb44028d3f008648ea1adc54d090e189c5e784b7036e0b2e02181b9901211220c7c19915ea1b1c4de8919123631647148d3f0fda156c57285f719f902761658d151586129c57b809d0702303c6158afb15ca15341778131031e06e438287cd0bd206fc51c41b995f606649758af4831f066457a86c50d8e1eac57f409d83322a6457a82cb1a2a2b0c2538af7013a2bec2ad8ae5037e15341ad862902223ce40c78925122a22d441e8cc92b1a4b2c31384570372047c2fb8052813b129c57b835b03322bd41658d151586044407586a115fe41342ef85e115ca333c0df818f013a25ec48a883d07ee0fe4a0592cb00a6047a165c39503322bd41b68a990702113c1658af7137a135c57f85df0bc230fc5fd8afb037e34dc2a686c7123225449658d3f12221fb226bc7d505de04c2165c11106da2a64993804d07021a3c165436d86da2bdc253c55b15ca0bbc135813086db156c572819915ea135c57d82ef02621f5457f85df0bc20f241b681bf15ca04444de8ccf013a0fdc1fc84a71172254421982f70fda14c438491ac894f24a44208c591992047c253805289af156c57289bd01d61f6457f882b0261113e3c18ac31cea3ab2210c37512250aae17d858c84d7011c57c4265a70e1eea0f1c6431bba46620ccc1990f060ac409887d903c62a641358ac30d325b6c155804b04ca39d42378c6c87c745bc32784e507c633cc38043e38c9e139427086e522650aae0f18a9904d62b0c158813103321f5457f9327221d09ae0f18a99095a099450e804d04d60c7c1358af703c62a641328a1d14ce2a04520839484d70ac409881e31532099450e8a67095a01340cc87d915f61a040858a8100820aac4218e170ab6333a093c3e304162cd4227804d024e343a051c69b008e028a0f1c1e308422b92132c199056223cc09841e384ca2604448826b14ce0c1c0cc82b102621f5457f89bd0bbe2fa42ed85e11b922a044a281e284cb09ac533835703320ac409887d515fe0f243ec8afb137a3d5c1e78b410bc2177c5f485db0d8a) (ReplayFast.packedGroup 6 0x25444bc938907371d6440283f70a8a10ba1cac35f0442006cb038d2886e72a341af8b2305f22c541108b0b0c5227545528f23060e265492b87fd0e1221b44358c3d299e31ac6398b9f169622ec6e288c9064e199c6928d110d920f1c21b80a904490d6e01c802505b7171c8484243807e1a94546835f0d3e2c8c17c868d162a088434c8b0b0f22090c16d942d14e605d41ad87050e6a291451e8bd086b71f3c41183ed19b234a216dca8d16460be458a8629154a3c8c43e89950e0a208a121c03f0d4a2a341af869f0d1a2c541108699161618a45918039004a01d41c18aa51e460c1c3c0925680eb2bc41d18a8d06be08844ea8a73070e05d46fd83190ace171c2e68503120e242c2a28c3d126e211c45189bb05f6035a01fc07515e200e41d1803f0fb2090c16d835b17f62c2c1b98b1521aa598c3148799121638f41c288a30e0a3744ab6437394060b6e1218075007e0b6c8b2803f0fb21e5c01c85ab17d10b6e39193830c2e28aa121cacf00ea2bc401c83a3007e1a843498687151a2c2c6968b1480eb00fc72a803f00ea2c543ec8b8d060a1f3c4118a3d00360b6c3bd86a10d262a34585835f0c52393a03ac7d90d0e1c8c6408075171a0c1430985930e4901d63ec8c30807f01d4567803f1a4e00e40ba824306d700e44be4243874628e45784075963a2c543b1803f04862c2c5918039008e3fbc2ad83a2807f00e45f48b1d0ab62b3c5918075162a349c01c802507462bc4b318a39139e06f40db8903120e31ac7148ce3126e389c25b85c9089a00fc0ce8aa506d60d6c2b08655151a267c724906686d72c544ea8b0b2ad23324210407596462b3c69380390ec613b403a85ab151a013c585819d154a3c8c58e872d08ca0dac72e86c502b61af42ad857d12a6157c07281dd04fe01c433e84ef09490dae591836b12a2329c62c9257042e19f423e855b0746160c578424386b62a3401c8a73048601d45f44243959e2c8c01c8025162a364c83d8be880eb0d6c5468acf1a4e090c3408039004a156c5788d912086113403a8a73211237f446e40758d02156c1ad82431b22410c2348821042e2b3c5788039004a0e8c5468b231a4e2a944ea8c7f06aa06d417c86510d8a34fc03a8b7b12a2255c23f818b194e24740818249228e172446d424386b600e43b18a1d0ab6090a1adc03917d2028c58e42af8886193a0cac6810e5a56b47c88e311e224c6c35d91590469009e01380250bd6009c76c412786061942085c20b0d1e2fcc08586530af61344093405b8192034449a4027804e1e8c01c87df0262334400d81950d421e5406c8fa300b6226c457821723860aba0caccd1003600e401387a30fbe058406c8794804f17a401382af195e3e1c6b382af004e17a46578f87032a1c6c3ca4195804e17a41578caf02620fd40ca8783061e0d6c1018c0f1f460d5c02d8373113622dc4c594c9201a35fc2058c55048e08a4224887310720a043f590aa86b7009c2f482af195e0ee4098819506be0dcca6489991a8a0bb444d835b0ee90dce1c791c309d6085c05f80610d52226c1adc6c522ad094e1408ae884070a0453f418f899635a2013c5e9055e063c0138e4d1f0d009e0c782af05021cec1ad801b0406065401c8131004e532c1fa83b90f320d5488c802914ca2ecc53f418f831e1e547c3418f8502063a013c0f10f4a009c5de825327590d6e66885e91f0e1f443e6840f142e1ccc157c28115d5094e15780390aba56a40029541017a12ec12942af8bd20d6a101c6c5032a17a439d86c705022bac57382030ca2193c157835b9f0e1f34ad4873324e50abe2ae847a850317d42f5813100720092101c5e915d633447c387d10f9a103c3998a16832b06547c3813104061cec14086c729961a043ca42818e7604c42fa8f870bd20a0400d91ab0d1e1a3453f8ac105f22792140ccd11f0d080e0ca88511f0d065601c85cb0049048e0918f8681bf1e144b48c370c5225c449b8baf12d631ac6518ce3090e33f47058e1d0cc6065406f840512961c5c2a684b108a2225206fc0df0e0e373a097c373025d07b6351855309c906a61cd888a83332bc450c818f8b962262097c1f1181104361e593f91e1d0276012878515f9026e1f78aae804b2be403b802515fe1f543d7809b15f6027454082f900ee009457f87d503322bd41d8810d0d8a1ba40038a9903e20dac8f888b912a23732086c077004a348c57f40258f462fa404e8a8103322bd404d8afb11fe2a64012819d01ce0e0c2d5804f18fe02e6269857c804b15bc04e8a8103322bd404d8afb11fe2a6417c8af90d8e26f453380b90e0a043472e8d3f0a96151401283b107720f2c1e6801b014a04bc5728925125a24bc5a58845100245c416980d6804b00943d3412f8abe15bc1d883cb079a0ddc4678e9d03c20cec07480871a9e37d475d410d85f2253c4ac8c2f100239c48b8801b07da0ff205cc2f918663584755801b12b20ec4400855f22e20fb41d483a71d7602e4140917681372be404e8a8101362a641b5819915ea07c40758aff00ee1f6438e8caf021a006c7438c470a5e516c1838dd30d0e223457b8b4b134d04361b58a011bc2223488886c5114a215a04dc10d003604bc34f8ac303322bd406c8af70c5203ac57f80770fb20274540809b0406299c2438dc315c90436097869f1586066457a80d915ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe413742718e6a28f207dc03915ee3704588827114d60c143ea9017010a1f545d88ac70a9a4a645599017037e00e457b89c50b9217343d587af0d8a30e42ad83e104a62ba45118a9d0eae03ec28c87ec84e300e457b82f11b922a1450e8a9d162209c43ea9299202e2acc04283b327e60402182c03915ee0bc62e58b1485cf4dd496996c085b7262c65a42b5a5620f9a11cc6bd23aa1de211bc23704722e5c1738f7a85635b1c4b642439bea0eb20f1c7d90386406c395419b9d0e0c1451e8c52828b286c573411f9c5241ca066c0cd000904560a2884b08c103c60ee8c8e81af158c002859509e1033610080f1121e55043d240a597aa0f7a02ad2a7071e1d14052828f21ca0152052c5c714c501561d9828f0b9a0e3c3a28055019a2afc56e83ef15ae06fc0f98f350c52300c08f88b9116e1724062811501f223846ca89612722089202accfb111a4aa47d9403f896621ea00ec055014a29cc7ae801d1656066c01f82b101b22a941de80d68367406458e40a5833600fc15880d9154a02945f4419b80aa00fc00e819b02161f7c85c419b807e0ad41008005003a2bc402a94cd0ed229cc1d080fd048505460a883a880ef1c14339405580aa00fc5708b99159e00745858b2b00ee066c54681b30b4a2bc415a80050402006c16d80d903c62c8a16dc03f056a080400d819b003a05820d9c03f00ee06cc2d842b5807e2fa20cdc03f17d200fc0cd82b1003a080425f82ea833700fc0858077003a1694a66803f15e2044402a8ae117322b3c5858b2b13aa1a3c0cd8b230b8e2bfc100801b2afa090c2a7836d0206249447a89150eaa15cc2ec9147105a248c069419b8d1e007448f407783360ac403b8963151901de00e803f15c20ad410085c700ed0ad615a823d003a28d400d42b585622a9415a8aff007e080400d801d01b22c8c595805515c22e645678b0b0ac62bc40f1d1b915e22c8c5958d27299a31440f1898d132224a44708c59123a38042ec84b90662451c02942b5807e16dc5f442b1803a00fc0028bb500ed052e387821d179500fe01f859d0296066e00e819a84871a3c00e8b2b003655f462882f1131a11f444e9345242d00fe0a5803e8373376c806414b829600744b386a10fbe48e20a5c14b0372015400e8b2b0486310c34f95fe84872a3458a8221003a2cac02a8b0b154a3ad4457869f095e2b3a0a5c1b9003a2cac54680551616052c3438aa51e462c8c2ae89530abe2c7417c953917420a241d88ec31d76088ea5c8c8e837331fc1c18aa5060e16ac3cb8355003a2a3459581b91646088c2ae8afe8447287c5038b15077e2c720dcc01d0fb501564ae801d0de600740dc895d299a2cac5788055159e0fec1118aa5196a28946cb898d08fa2c5444e93b10cf1088e00e81b912ba2bc402a8acf16560cfc3ef85951b2e2c520dcc95d00aa007434986810b5d029600e8b2b014a2b820d9c01d0ac60b6c03b410b800a2fa202ac01d00aa0e243ef80550d3200742d08647056a156cb6d8aa5060e3d74546801d1656015434c8dab06aa058455d82010562287c3538b1480ab01540858595036606e400e816101ad06e600e96d50de5042e00e81b300aa02f4b6a8a7315c200745958af10c8e042c552898316d208041d9801a8367015400e81b309b9035e5f4820115750296100963b0035015658a801d165600fc7ae96db0fe22a34552835504420c1c503879515fd00fe379801d807200fc02a801d06d62fa403ac5a713c1007601f8039003a00de7548be8803b00fc01c8b7503722c8c00e80d7007200943ce8355006e2fcc55287630ab605d453989d507462bc46fd85cd0ace242c3a68801087100de02a80d70f3a06e45398b1516162c8c58e803f00720094546804b00ea0e1c1108037072a11f40528c9907624d8c49d41b980aa035c0dc803e803b015406b803f003a29cc0dcc5ad1eba1e741c18372823f34246318d42803b2c8c1b58b0b00aa2c543148039004a2bc46fd80fd1206241c4858c6b1c5224dc42390851b4617345f48a8d02222c2c02a8b15007e12b49938aa5051e05d4664801d023d015601f805501ae3d7458e80390e5a19d4339849b0932323c09ec2df0445015609e87d91646035c01f8039004a29cc0ba80551bb20e8c5788763264e169c4fa8a8d00960d549d58dfb0ace242c2a088471002139465b9415206e11ac23780c307da0ec449e955880ab0dac5398af1163a1cb455280d70072009433a8673042e11f402a413d807e00e42f38be881af2c7401f86a5151a1a3458a82210d3e2c8c34c8b0b007200944ea835f06b60e8c578813d14e605d46fd80fd0ace171c2e68503120e242c2a28c3d126e211c45189bb05f6349406b413d807200941ad8af10746090c01f86a5151a0d7c34f8b2305f21a3458a82210d322c2c31489d506e60e6c384870b0372199c2468405117222d46538c5924ae25e40f081e5100a201c19c84b5085e030c07f8313027a2062202c03f0d1a2c5434f8b230d322c2c3528a8d00720dcc202839504864e241f68f7b13f2039c81741b986be24e449d888110ea20044bc8d1103710e6e1af82f90c52368c49c893b1b2a220443a880112a225e49c48d110735101601c835b15e20e8c01f86a5151a1a7c59182f90d1a2c5434c8b0b0c521c1439a87331b46003449c893b1b2a060c44088751002) (ReplayFast.packedGroup 6 0x2bdc0bf8aff08a21e1c4b58c2f005606043e9871d15f61b1c04a87a68303009457e815d15ea039457b817f15fe11443c3896917ca25ac61789bd1602565c6b881192252324c6028619155d05fe0bf9129013a06040bf8b0101ca25a45f2818715f61b746dc86bc830f2c046f48af6830305fc13981db05122abc580802515fa045454c8e890fc21b743d883b103020d541bd833901ce299a0c0c3f5004a2bf43c3896b114e3e820bfc0e515ee009457e81811532156c572878512d22d2c0c38aaf033e076c6a28d3502fd067e0c08a99030e2abc0ae8af501ca2bdc2ad8ae50056009457e878512d230dc4b889370c5226f43e98705130e2ebc94e857127e2060c18b821706ca11940ef418785124cda0c0c0e515ee06043eb8afb02ba2bd4314802515fa071c4de811506de33b4557897112d225d47bd8ebb126e20042ad8705130e0ec464d8ae5030620a42c6830d17fd06060dd8e89098d05760728af7004a2bf40ae8aaf022a2a64102855b15ca056457f818108a210843c48afb12d2334c5a58d451501056637181588303009457e8aff08a210843c4865512e211342378ce31c4e2b0a0aec017004a2bf475d961b076205e491484bb08e2134c32a8dbb15310566102829f08e23432015c02b1d76586c0d38179002500ae015870501ca2bdc557815915f606043e2898704e22b940c3815d15fd061e0c1802515fa26f4228878912d625c44b48c2f126e2d2c61b81c10b85060629e95a10c35056638e815882bb3a2426b402b802e074c0ed8f7b155e00ac29a86bb02b21f3c0ae8b470f52508c26b415d8d8a2abc0128afd15fe11441dc8f0e805700ac0acc55b0c2900ae7bd8aaf002e074c14280e515ee00ac18781a70342060c0ed85e9147a1f3c57281590d7649cc0ae417f94ce3474540415d81ca2bdc0128afd08a21e244b5865514222bd20accaaf061e039457b81c7004a2bf44de86c502b22bfc22887891e1e53c44b483c307822d2c61b85df0a51056613f86e9168e1ea40bf818081cb005c0e2872d01ca3b040e981dd050a48c433a8159147a1294a91836681cb07143968017030e0fb40e2872d004a39342ad80e506fa2e54a1d86751e8e1f8c0e2872d0ab60fb472680e506fa1b0c1428b9502ba056c23e802515fa11445a387a908220fac0cf89f286fb071439680170a66323c252927303ba19d41b3c37d098a15f2072c1c50e5a009457e9231042e08bc0ec81dd15021af436183670a1e1e344b48b4b06963e141838aaf15320394aac41c5838a0fb40128afd1602114416bc78912d22f946498118838b009457e83631602071457f802505ae2abc57e878912d2009457e8be518a2046216bcf7b05ae06ea0e2c02515fa19644de84510f1213844b58969155e30bc5f28f7b1d76301478087050e360ec42fc87bb15f61e9c20486cd0d9e0712270c30f080611440128afd137a3ef444787890bf617e44b48be516964a1446f875e830f074c0d681dd02b2061a1bec0e5155e030c0128afd022a2a640738a6706fa0462072c72d002e009457e8f7b172a0a241f694a10a66074c35e8c8d256248c43b3822f15f61f8c540944b168e0394533417782ee202a26bc1151531134e99884711b521952268c62b0f3d05fe39e817f01d225b4263ca99022a2aba25fc3c9104e0c1c83844bbab9214da257d00d256e03d416c44a7860e4a12240c6d106e911960fe8a8088a300941b18afc889f18a46548900859b040c2c6419187f211820b4c7e32479058ea0883110695048694684e3114102560128afd0c52354c0f083c915320f2c1e68629004a2bf41d8878512d625c44b98c6b1c5224dc04a884519be443c19a833b06aa030c0738a67037e048408d80f92b1a014a08ac3ef0766009457e836f088625d4400842d061225ac639832502d24c3468388a7072e436c89640ab87660c2445c88b71122229c1928397225a0b340c880ab02c60452221c02519da2bf221cc969186e25c47148ecd0a3a3a3c8ff4415820a0d340cb8c7a85d715ccad980d2852b1e4c2ed82ea841f176c00e412588de04942be895f08de551434186530872083c33c8ca10b4e10543718b1b0b4e1a0c237865312be10e4aa2820f0cf20a542d4847d07d510562d382950b5211f420a43eb8aba0faa20ac55d07c60fae08c878912d230dc62243e39f062c9a109cd73139504964af846f2a8a1a0c3298439041e4b046508577024a11bc378876101ca3c9a092c57712be11bc3418ca1024a0a6c37b804b247d04962bb80c312be1a0c23786530872267c2ae81e119421b141f1804b024a1fc4072821324520a541f58b1b0f123c3c4b583b1185e0e9c76b43eb852a2c9c5528a8d060e301c7fd42138aee030c4af846f2a8a1a0c3298439041e4b0420a829503c2328436283eb05d2110c272804b05360394ac092290e82103c2278b27154a2aec1d98212889f131c412444399e61d842ab443988de254c102865288431b149148f0f01d24882202c1c314450f9e02586990b4e156c517410f81d6043a1f0c13d0d790f7e3508966857b308c15e43bf881e103400687290dba2e0429a86bf073e1eb21d6c22907ee0d2a1d0c975100225a45a583f90e0610b20c4c42b031210ca1cdc37904421e1c5a693b8872b28741b9c00504dd0db61b183fb06b7302c98b8cb4867f495c63492ec860b)) (q (ReplayFast.packedGroup 6 0x302c98b8f548023319c3f5400b83022fa40058a9900662bd40088aaf13ce001c27f83b1004a2bf44de8363165a026618783ef12d625a44ba88a7169620046a18397073210b42158293015e26c2008cb0100162a640198af500221f5c57d802507b20e3c57e8363165a25c44b48c3d186e0384533817b15020be40d381e1040a08340c48249042e088457b8c6f0df6026423e948524621f1c14686ee834f0f6419d80e3284d06260128afd165a25d440082f91a2225c461e8e2903c208141248251043a08846378ae50be610bc40280451142419a0c3c221114103860128afd00662bd40058a9907b236bc56a8b2d12ea20041b18b0100221f5c57d838f0f4626f408881bf030e038414e843107da0ea4b63880b1be60cda0c3c1bf0222009457e8b2d12ea20041b1842d206e0fb454083a904164482070c5dd0bb20f4a019c033013706045f44033804a2bf40198a671afa25d440081bf06f6002c54c80e107620f6404d842c81c334bc0c08ad5004a2bf40198a671afa25d44008973108a25ac63581bf06f6002c54c8b01137a061c07081e11a2e0cec061811b024218f422e84551182073405885dd0c76207a090c63911ed038657d818115aa009457e803314ce35f44b48b4b12e238a44b58c6b06f62c04b6090bd1aa62be457b8ac30efe03840908a810d22059409a8097013504866b08e5d0a3e04820c3ca0d1a9500ce0128afd03022b540058a99160200cc0c387850bb625ac4b8897515fe38a440081a7155e0f6422881c106fe2a040c4947715f506260128afd137a0be46b08e5d28f610cc0c482d307da06f4377853104e607bc15341c1866e038cb5f8af8834f00cc0128afd030e1e144ba880112d22d2c4b588a718d60d8c18783ef1a8610b42158399072e058c0de80af052606120c3cb0100162a643628033004a2bf40c0878512d6229c0c3877f01c22be45f48cad0d7a2abc13988d0830f06040128afd15aa1e144b58bf50222002c54c8b01137a1764460830f138e0c4455781870bba04520c3c6c50da61b2c57f8afb07b2352a08ac377112620c41754033804a2bf41b1800b0302444457f8a990762009457e8ad5160226f43c4896b18d617742ec87b10f5e1b143eb8afb030e2b0c01983b5022a5acc57c4033804a2bf45808aff00160ec43d787d715f61ec4362818115aa17642ee878912d226f41e9837107aa21dc424802515fa1e244b48b4b12e238a44b588a718d626f4019863d08aa1fa2019c77f07de350c9468032830f33fc85e91fd0c5a0a8440f411595322abc14886351016547ca848d8f15020844377897729422bdc39b849b0cf903fe073951e81071b2436581bd136223941ce81d1092900ae282845e80172c040128afd137a0454557818715fe0c1c005808315f600ac0c08ad48107067c57c402b86de1e244b58c7318d636248ef8c73118217643158b8500b623da005c18715fe002c57a86e315f1002e5808319022a2abc0c38aff00162bdc57a8af90e5a056c5fe86bd05125214299931b24e6020c788400b830e2bfc0128afd022a2abc1b78b01137a2be40d3819f15f61e1c4b5897112d225d46398e29169620044eb800b07da256c1838d1325da4c34113802b118218bc32e84950ea2152c1b8402b8f0e25a407f8bff0a6219748ff400b9602061c57f8af900160c1c0e08115155e025c4c3400b9602009457e8115155e061c57f8af9033e2bec0d3836f0f0e25c471489d7126e25ac6398c6b137a0ec4a0c84ff00161c144c38d611a821d443a981830a8a0bdc3f6846110b223348e083071d7e07dc84b86290c7a42fc22f400b822a2abc1ee941916be2c040cf802515fa04545578f7b09fe0ec457d836f0f0e25c471489d712d230dc49b896b18e626f45ae86bb04e60a1c27784f3001a029c0c18b7315ca1f4c2f4802b0872160c56a858d091a177418586310016075c0f38224834f061c0d3802515fa0dbc3c38aff1a5e0c1c0128afd022a2abc57f941909fe25ac6398af906de26f419181db00562b520edc2a312d631cc4b4909725521fda0e0c115155e07041d341c597f216220e0c02515fa0454557828706de1e1c4b48b4b137a1f4c2f48a3d075a16fc57241a787621b143d88afe833f1c743eb83bf0f9d061e888818180562be20bfc30d0965056603c8faa81cb3c0423040df9e4a331a015c02b12a502761b180f90849025663782891a0900ae0128afd00561e24676817f153100ae4ba880112d2025404e87a30056039457b80df153204545578289294228b43568af481bf02740128afd0232025401583ed01ca2bdc0ac8e8928ee2bd457d862901be2b0c0c08a672896498c54083b103fa05743d84181804a2bf42d482ff01ce2a042be947b089a0ec46e3936e82ff009457e837906f62a0417f8a6682bb2d1c3d49422813b009457e84510f122bfc0128afd01ca2bdc0ae8af50c52027494e830f155d057657f8095005605fc0ae8aae82ff005c012828929421ccc68281d30f9a1b6c3f1415d92d22d2c4b58451004a2bf404a802b07da039457b8637061e2a64aaa834d040a2a042ad8d1d199d02760128afd01ca2bdc4ba880112d630bc228809500560fb40e389bd0512528439986bd2b4a0b9c36287a72d822d042ef83b103c2207ca948a98812b2c0401583ed013a09e44b4402b804a2bf40ae8af501ca) (ReplayFast.packedGroup 6 0x89401d87d525322c1200ac08b040200ec3da83fb012200740758069007a54347c3898d18b201d47e48587011a00540a48e851d910236048801d007a00eca9e4075840200ec5758091003a0234100808b00760fec075950d131e38a44c6889d007a01a46ac8f1f03b600ec042820101162c0c53580751b9204020edc09103020072046c03d0119060601e803b153e00ec034820101160fec075950d131a22743da8f870f060c1c9768d13044e091c40a409187f6076c4c68993112222744008091011a0c1c1ab8bc10fe612fa048c091040200ec57582ef0301076e1008027196906065828a1d14d9048e54f83071b3e2a1a046c03b153d022e046808b0d8a00ec70287b100390236083855b03020234346804f0076022c702801d0d8a1eac3c8878f0faa04c4075808500d2002c12185ef0f7226344488a9f060e0f741d881952486030c7208324811b00ec0458e05003a1b1408387ab0faa04c4075808500d2002c0c085ef0f72264c40083b10ab6065400c8c7f06aa0fec261408b81161a040838243030204942ad800f208615d43cb8471027a157c4a98a3719a209fc01d808d0faa325c92881de811b0b94a0c87de8117041c11185b7011603ac00e803b1ead022e1218181020e15bc01d8085040209bc034800b01161f542f3812315d62b2496e8b1912a22564494889118b220042e688c71bf6431c2c3858306621ebc08184830762023433d8a1b023f0c1c409408da1fe254c1aa81c70966112417983f70855022e100803b04de01a47c3808502621ee44c78e290016090c0c0810703b6065400c9575060e0fec08f8131007602141218181020e27d434683551796085c29d808b011a2dc44a98bf105c909be12f81068487090c08342238aba002a10aca5b1bf629fa100c55b020d07ee0d2801c8303041c2ae8279020e13b42ad8181032b1f54098803b01d60214034886f131a31640058aeb1bf629b20c0c1070bce041c2ad868f13fd048e2f48122820f041c10081798b8e002a0a6c441070e4eb2083c03b15b5036e1438bfd0ee623ea048c20104a1019e54a83571e12256c0568f3501aa4d44083403b8076019c455403b81b631bc01d803d01d6019c100800b01221ec40dd83b10faa04c41fd8cb51ab2264c400814d1c8210ac17c905a829b08f400580c1026232d44c68c59113a161c08181050f06091c4c988011122171c54a830711920d5c5b588af0292073c00488608123019c10085e91f0e398c3ea80910fa1052632c8131032a258416d403b807606ea05dd12309550246399828c80771f545af803b0d6a3b0a01dc0db16be2d1c63787d5007a03ac033820100760244a5c8179029900ee5a38b5f01b6019c0c08287007605240fd83a901760eaa0fdc7d5007a03ac1008c6f02f310d4098800b02f2065418392a682f305e423e8e81018106567c38131002a32d4147898d1082227462c826f2a6a3f2493f858707260cca0c0c0670402323c22586c282f34ae433940db80ce080400b828901b62d7c5a38ebb12da05240dd87d5042a088a06dc0670402002c3d587d5026217bc033820100160a243d587d502624cd42738d051a62385401e80eb180a262c456915d0b7604e4b0d950b28c23a343a180db03f616847d840db8b4a377c2cc849d01b5019e03381950e0a15740c089531d76586c0bc813904be0a145a3813122524cd443784e72276262a12fc01d043f15742e5818083a71f7c0d2c03904a1065603383fc814737e42c3406792a6019c1d2855d0abe37d40368537034a085464781d3297232bc14280a280cf0fb42ae824312a60a244b6855b032a087c99a8d312a163414037850d0a161c14a50832d026203ac7c38d5900ce1d0c3e187a5131a263c44e8e2904be083410b8671276a22bc148ca9320ce29da12fc55b002e2e4c117868f094a44e426685a704bd06564a9896d16be1b141d8855b0512005c121855d07da352414894a10e66074c65780a3a2260c0c05181948523007401382b302610a36207840d00750a163ea81ba84ff03ac13cc01d04a3172c00542438aba002c01e82258b96007210ac98725dd08362668d9b251e08520fbd33111d907be184813f10a6220a0f3c01f00420caa0efc243074d076e075803d03761eac362855b03b5047e08f898e83b702143c181a710de263c71481db0bce4b720edc783034e0feca608783034e02142db886f131e38a46ac81db15d655d4183935283b71e0c0d3808510de263c7148d1525b9075e00d8ab883830fbc68491312259069e0988b2883131e244b48be503e227ec0c48ea7183a2efa0c4c96917ca2ffc3148b172b0e30720bdc36f251100968a2802482df085c9184117885e401204dc6db0d7a388435d921929190096ac683708017002c1fd802515fa002c04d8a99088625a45f28c5512ea20041b78f01169625ac63989bd060e129c98684610302162c56a40e18bc244dc1b8409b8632002c1fd809b0f4606040128afd06c6038400589bd15aa2cb44b4897517ca200465a85dd0c4217644f7836c81a7045c41680ad01a605bc94a40ad815a404208bc835085e42ac168835081c3009457e836301c1000662a830f022e000429140e1804a2bf400583f51896009457e8033076a0fd43da89bd1f0e17ec2fc86210f1225a44ba8be510022d1421882c708c2162c164403387ea))) (q (q (ReplayFast.packedGroup 6 0x540408091026203ac0918019000a002c7c3808e8123005409880811b8602443ef80190246001400585ef011f171c7b88ad88103005406c80eb011e02ec382808501e21a3c04086810706370c3ea85631d4e04c400585ef196a262c45380c12742038c6d040c1802a006c18782732a120e5c1d883348103036404780bb01e21a3c38280eb010a40f4040855b025203bc3ea80d9011e02ec078870501d6021481e80810ab61a3c09485630182002a078c70501d6021481e801500ee340433a84a30ac603c40e540bb811e036407580bb0d021ffc6ec8daf1fc631ba0d7c00b002a006c2e3814b82962b7205dc08f0ab602ec094c0d901d6217c04740bb811e036400a801b017604a46e184751bbe1f5409885630016171c0a5cabf16fe29f2094c0bb01b23bd4047812907021642094c08f01b203ac6ec80bb0ac6002c07787d5018103be0478563001603640758dd90aa2030609885c70bde35b205dc55b011f03643c1808f034e1f5400a810701de2baa047c015003603bc1fa80d901d62bb40478a7f05f226e43ae835f0432052c05d8a6508ea0ab45608ad316fe021438684d508c22b9c06088b912a2492c1da8908818324a4700858a817703ac576801500360d7c1fa875d02960be410c9415201222e445b88b5194e22744538be51afe40345a28c55042e1c142308675109621e43468031158243bc610408f81de03640758aed002a006c4dc84590faa04c40948ad3018211d4532875d06c206047c485f90bf601a40b2808f017617640ca40bb8262005400d88b9116a22745f28d7f10de2d9c10b8705093202ea0cac361037e115c260916883030d840df8cb5131a26444c9889d123a200495b8627226e115c8b485450981030607781290d1e03043b5800a82531a3c99389fe81b303bc00a801b003a176c094814915a6009c15680d9077229945768a89122e248461788011ce240dc573857b14fd052600e856304a1051600e85db0f2504a623a8321003a176c0778ad30bce03640e940ef81de04a45f480ef028a0a0400a801b02923a8c5314149825205e20a2c0ef0252002c70d8e8901de11d40758019070604a40058281002a006c3c187d502623a9c7aa854f0ada167c4c6898b132210f423e80f3048e040c082889d114e247409981b1029219e410b8061028a4b7c28c84230b920c3c74d839703aa12cc09d8275089105161c184750252002c3ea813101de15fc00a8ea70b3e03cc14080eb0032006c7aa8991123a04cc0d881491316229c4c6889d0ada11f420986150289052634790de828b06c400a801b001e19cc10b872f170601840d7813908463a6a099c6270b8e58e2094c0ef007203640a480190262005400d82810afe3d544c58c2f025200743ef85db0c1e11043df4129850200e4098801500363d544c78e29131a3164077857f029211d406c814500d23a2426a80890ad2160c2c3847708fa03cc5c9804f02521e3c7f28133011e038c2ac87ee825302245c98069003211d43ce800f19ae01dc33981b520e61cbc09486c507e5052601c81310502005400d8f551316229c4c68c59113a23e42bf80ef007204c42db8281002a006cb8985db1882161c6b785d90bba00742a7810309a201a453486810601051609882810afe005400d878306aa0e041c18ea71eaa0c3c0dc898d1326091c76480fd020a227462c88010b062d9452d92970a9e1764991924b087a0ed429440ef8aba0054156857f0036002c0a480d9028a15ec3408125058a007498e8a3301de24644908c591002375c10a41458292002c00a82ad0afe006c13c8e890faa04c47538c51131a263c44e8c591c5211b40a28dfb0b9a26840c082a50b924b8419884d88303005400d8c51131a264c400889d055a15fc993868d1e82122a0a4c2ad1ee6002c140818b18b224640a480d9264e39420a4c00b0316242c451801500363d046a14127802a36d2091ca0b1885041e2a8827c82031c1c5bf40ed958e02445888a85002a006c3c183ef020e069c07d86ab1606048c45c88b7117622446178e292c1639c408087ff003a1c1453580ed1cc5048e17c80150036404c8b88a9d0ffe29aa083ca85002a006c1f7809116220be4083915b22e22a7453583950d561ffa083c8b50ab62f94002915300150246075801d0ab6023600291108117005400d830f25b6403485095c4807b00f42de855b14fe00e400a808b06061a6c093864f2b5249cc29a82068117156c01e8a7f00721be404592390faa505a045c01500360fbc01c830f14ca06fc1b08251003a1f543d783b1087e10b203ac0150faa101201ec23d002a006c01e80750ab62bb47e084df07624b1203ac015195e1c742ad81e2807b069400e80eb163203ac11e8085002a006c8578de315910056083801501d6097a01dc0eb03f5005601d820115d600ec26d800b044a005401d808d09b600f4048808500ea022c73e8b490246291c10081951a2a2982091c03b011639f40428b49040204440ca8d15159100f6100808b00761e0c5768b65165e0bbc00e81a7007a336c1f68d588123005431a803b1e7e00f454f8307011a021403a808b1cfa08043c18aeb183e060456481a70faa3452046c03b010a01d404580151cfa18d40468f3f007a048a046c03b010a2c6403a803b002a32245434075811600ec58740158f0600540d380390016) (ReplayFast.packedGroup 6 0xd43d940758faa34ac8d14055800a2d4c03a40058032005400d800501160582002c0550ab602e432c800508ce0512045c0550ab602e432c800500320054013801b011a00743ea901722ba19642cb4055817219640458027003202ec0a487d500aa08c435583870b4a322a02ac1490176031c00c80150036156c05c8659000a002c04580270f060152063c7d524b902ee00a855b01721964002800b00321d1409885ef196a263406088528173156c1b980b90176169402580390016031c3408c8b0449031e01c800b018e00ec2a840c78072002c0138019002a361411240bb803202e4095858f0ab6022c00a8745004e006c1f783b329d6098445c88910482232434084a111f902e600a801b00321d14045855b017204c475380bb003a377c01395e9051e031c2338edf01ae26a45498a5d030217742ec85f90bf6136471a819481af005400d80190e8a022c2ad80b902623a9c05d801d1bbe009caf4828f018e119c76f83b30b8e035c4c6898b1326224445391df10020c9484b930d225a0e5c064818481af171c00a801b168a3d5462a80ab8156188468440c7952a26d455f815314c60ecc45e81bf030225fc089891d21d602f60558b44817704c400a801b1d4e156c2bf80190e8a176c16a8a95136a0d5c03c883f113622dc4c5840b00cd02e62ad8039008e05140138019002a119c6c24029802a006c1f7801905aa00a2045c55b0115029631483ef241a344a045c0a5011600e400585cb003a1f5485c83890072002c2e5801d00321f543d586c51c82005400d8745004e5a7418280b914ee55c472740b987663f044d28a7d150618a48f381011182313422a88a912a2226c4998cdf03190296045803900161ed442a82248117156c00a8019003605847a680a5000a022c14a841d1dbd029600c8015003604c40b08f4d051e3a9c3a286a68117009c00a80192bd204c47538745000a002c2f795d71326200405a87070c52462a040c019004e2a842a68a971f4600e400585cb147200740df87d524722972027c015003648e42768dc9138a094c5748ac716061534027813107ea3d542ae898f1322002c714891d0ada17242e688d509061362027c039001600ee3ea8224806f04ec2dd40278076005400d801902c204c4075801d0bb6005400d8019006e2a5403c898b0b963d540058563004d00de01b84ed026203ac040801c806f03ac00e8037007604c402783df0103156c00c80150036009c0ac84f0809f00ec025c019024d00de075810a8033020401b8383003203ac5aa804b0215006601b804f017200dc040804f1eba0e0c3f8942d0032530400a801b000a002c05d85db003a1f5409885ef0a9d013e00c8081009600145e4404b806e0674073804e806f022c2ad801915b600640258081006e02f42f4808b014a176c00e87d51cc64f843d78c1905d2359205ec081006e022c02580a50032136c5f487d5001602142e387ab2aee298c56e86c50ea206fc4ab891d026502962ad80f08097022c02580eb16ae397a048c0270a363e22045c04b006e0064040808b003a03ac03a80c68117006470240698072002a025c04b003a176c00c8adb0ab6012c034808101b20072034c1fb009700dc00c80811e82012c03a857f01da00f400a801b01d602141f78069128225345649067163101a6034905c80970064034800b006e02040758085026217bc0d7855b012100de01b808b0d3202041c093271c0610a410580051e262fa201bc08b01020c6402580eb006e04c41f380d7028900de0758039006d012e025808b00320204052810f017a1f541c48074814b07ec26e80bc8117020400c8b0f003203bc00580a50bb6007407580850102530400a801b061e214c4c6808b1c061f545a28130811703bc045800a81df0064040800500d24c9c2ad80ee8177006456d40a58032022c9938ada81170064543801500360fbc7a0801500360c3c00c808116da227c49b8225298203ac0428da28033020400a801b0032022c002830f028a03ac05280bb024604a456c8a6315ba0fbc4a3935515a6168462b8a7d2abe51b2094c081011600140bc41238102022c00280190016171c79d40a58102022c002800b0b8e0292080c89d10a618a47a940a5811600640408005028a03ac005878314c62b74b1c81bf014a069c35b8be881e300140058015003604c42f785c714c62b741fa81bf047e04ca05dc0150d320932045c08101760064993855b01de006405d93271e82156c040801501d63a243ea81311d4e022ca8640ef803a069406cc027012102ee2ad825f1d121f5407580190176031e00a801b02620134040831f1d4e0a94a86898d131e26444c9889d1c522474400846d109a1c1c063825d1511031e00a801b050217e42fd94cb1372299484281948177005400d825f1d121f5409880eb0032020404882a504061cec0808252812304c400a8ea71e820242045cd990115024687b808a803300640ce80e70172013e048804e8173039c2d5838318fe02e40ce401980321adc3b1408f837a27b200cc08f2db628740668be9011e020409b80c702622874b6d8015003603ac00c80bb15b21c1c0a540bb811e5b6c50e80cd02f1023e00a801b026202040478795001617bc05d854f0183171c4a340bb81ce02461198952811f0e0c040808f01222d54621810a812302043ef942c811f)) (q (ReplayFast.packedGroup 6 0x18a47ed4091809e3c2c0af86c52b22011c01c800b0122172c4ea8b0b15e22c54a0283630c521e143be96c1253a25a44ba848d039a0c4c61b8801092a062c282834505ce0dc2048c71d00721bec0488773172a56444aa40a595e2200c4e540918e3a1a2c3b387cd188e1f3c0d68535172a24aa027c0052b22013a046c5cb164d022e06d8ba90019021651e87c91dc5020e1a987ca810318a41714079962a0b8458540758c5618b4294405590ee125487788ea809700141b18524808f1c7436d80471a62254c023819f0ec5011e38e86db0d76011c01c804b0d2a194424b902280971c7436d86bb00ea012c90c8055008e52343eb80790f0a25a461b80390016172c86a40798072002c2e583a280eb1b6c38e807500ef34c463740758e3a01d43e9899b0db61aec02380b70ca2195434a855b2a8101d636d871d06a61f5c02a86bb008e00e40058a3d0c220a1c16e82df24e64b3403a8695204501d690c87770d2e1e144b48b4b0b96436458a40558e3a1b6c35d803900aa142c295921909f61a54157405580aa011c36d871d0fae523202ac005009f00e41f1404b858619fc15a40478db655aa01ec5cb163900ee1548776806b0bec4d14029800a05a2013c00514a900760028b1a80371e240d34019800a1d1c0f44015861e4852002c029000a1e0c01a81a7008e00540888385009600742ed8ad309da118c01e8ae8802b011c0138019000a005400d8783006a069c01c8491001600ec1d983ef005229942e08f35037e22dc45e81c100f2247400e87d51a2a16e4544404780760d5c00a801b0766011c44881e7113a00641f7874505023c7c7c28055009e29ac1138814809f015400a801b07de00ec1ab8047113a3e143c18035034e00e40138019000a12440148745070a01d4429865f060a118c02740758502241202ac01500360fbc01d8357008e22747c2821705023164014868f1c59011e00a801b0f0600d40d38039001600ec01488b91a12172c00e87d500aa011c5d98ce480ab1e0c01a81a7002a00ec00d83b30072002c0138019000a12442e5801d0faa070c50b90350e0a0fbc45c914f00960d5c21582f3115244b40a090a50e8a015403a8a69134202d431488c11266268a03ac783006a069c00a803b003600e40058019000a172c00e80550faa070c50b90350e0a0fbc45c914f00960a041ab80290e8a48e418280c11c7a2304051848f048e238a025c00514ca0064002801500521d143ea8f5d24722ecc7f987ab15822b4c57386f90d8a47a201ac03b002a006c1d983ef0052001400c8745004e00d445488b9131a0e5c8a8950d19262d141398a6505ea1c140428077070a27c415a86c2806b00ec1ab801500360ecc1f78005006a012c2f785f900ea299479a8113017901d6002804b0f6a3e1c2fd85f90bde00d400a801b07de227401d835700321d141d98891064a02b480681110aba148c8558ad3205a20dc84b908e80970014013803515da00ec1ab8019002a1d1444e927f00364034079804b0766224473481eb03e60fbc19280ad0186079c47080291eaa16044c98113070a2004852895b1a120024855853103623d7441b812d1582114c33740358076012c1ab801500360ecc4488e6903d6227400c874524fe079c014823d050200d2025c04b00760d5c00a801b07660fbc014823d000a00643a28ae7299627041778c5103723674534898d1316264c082810318b2229c4008397001207447ae8ac520a22182025c01500360fbc03a80811eaa012c4c64081800a1ed40148019002a3e1c048855d019a3d742e0404b80760d5c00c80150e8a227493f8217112201d400d83b307de00a40028f550b02264c0258801111101d601d8357002a006c1d983ef005208f400c87450f060a0462881b91316091c6ce88a7072e074401acc51132620041ab83b30012263462c81b9020604141f7803480971a6c00a801b070a09a40f08e68807700a400c801500760a3c0258f5d15361a6c6e48a950bb600747638266807700640028a971f46005400d83ef00521d1401d8a9b00ea04c44fb84f11b3a26347ae821718b228242c18473153901d600c8005152e00a400a874500722dbc6e48ff3152a1f54107404b8032001454b8fa3004e2a84014823d002a0a3c7ae8a930a9a012c09889f716a226344c78991153a2384714891d09da189c54a842708b61764365832e809700640148f5d1526001401c804b001500ee00c8005152e005400d83ef00521d143c1803b034e00e40058b6f1eba2a4c025c5c7152a13b40408a9c807700640028a971f46009c55089a9002a006c1f780290e8a13c4b478d9d03723d744c6898b131e26440818a9318b2229c714891d0a9a2d4486391470c4e2a742768a950b8e32cc2ec8083102d00a6014804a806b20544304029800a006401c800b006a00a401d814c805300d40138019000a005400d80390922390403a8a9b14ee00a400e87d51a562a7a03ac0270032001400a801b0072124400583b300ea492c1128005006a1f546958a8680eb00d400a801b004e006400288b700f201d400e4035806a009c00c8005002a006c01c8491153a0fbc542901301f65a8a01ac0390016089432c8015003600e40138019000a12443a287d500aa070c3d78a170762060c81a92d90e0a39047e08a7f1506269431480a5118231340818933044e) (q (ReplayFast.packedGroup 6 0x25cc48e8969186e25c47148aa1006e26a403485c70a9a2a542ad811912a63e8c0c581c7044a431c01580b1092a08c416987588167023c54f872d00d21b8c37e86bb00f6171c54a855b12a6467c0ee867c80f7049495340378402023c01b8a9b014201a42e38a95024a046454987850906084a01bc54500d21dfc05081370f0e25ac4b88c6b1c5200dc6a8875b1cba073417b958d046500de03480a1026e1e1c4b58969186e22b42f6807b011e26a43628a9f0d921b2c0ad84e70b7617342e380b311ca2a54424814302320c5401b84891395023e0508a9d04062a6c54f8039154204dc3c38971126e023c38482411935023e11f8a9f00722a841018a9b014204dc3c38975100225c4714896b18d608643d19571135201a404782431aa218f43ad85010c4a10c42198d170369090e0478a9f00722a841018a9b014204dc3c389711c522a744d486c90d96090c0de8375036e244c312875884872a7c01c8aa104062a6c36586c9047e028409b878712ea200410c87a3135201a42188433036b0e442e683d2811f08fc54f80391542080c54d80a1026e1e1c4b8893712d631ac54e9571135201a417b82f304861b243a5874f011e2f1c64d82470892216c18982d9086e06d2123c0a1026e1e1c4b9891d00d217c4313424385f20bdc050878712d631ac6a8863d039a1414119c5cd030108c60b582308057153465e8225228a06dc11940258e161c24489842f119a00ac82586cb0e920092120ca9d00d2123c1038a96847f080c05081370f0e25acab888c0846710bc118c8e51a7d08667768068840707ec101409598de02545a78eba842b193c32a869d133d014e2a687510eb2014c24282250be21424107c5cd0fd9014e2a6875905e6575481884b70962141ca3e805284070284550813704062a4c3c68973123a25c46718e290a9a01a4107823d043212dc25882152baa1d64283947d05e6014e65e85f10bda17340294215842a01a210cc06904062a4c54e80a1154204dc3c68969186e273c54b8973123a25c471484850462085654f8219042908c62a689a92baa1d6417982250be2156c230858b152908962a686270b92023a10ac20f00d2080c5498a9d014204dc3c68969186e273c54b8705153e085432a81ff18dd083e034820315262a740508aa1026e1e344b48c37139e2a5c4b88e290a9a29dc107829123fa1c1454f86c5042b1aec08c9540840f156c953420380d202841018137040e1e1c54e8971187a085454f42198b9615e210acaa114ee0be409b80691dda29dc68681e124a5083e53b8aa11cba40c43628705153e1af41a9899f1a1a0302103c06912be4a9a101c46f254d080655081fb80722a7a0f6c789014107a61b1835f01b9079e3bf86d483c7121c14141dfa79612a2009c5b70025076e2db8e1482af16dc27d400b82ae002a0a7c14f001505560aa800a83ab13dc00541d389f2002a0e5c4f500150226044800a8387158c00540758efe01d20e0c35f121106d63148640835f0fec49f41ad8b8a031a052c0a5018d01e603c80c683570d7425341a38efe0d220d0c1050599067e1af8a1e833b0dbc6c4419b965a02e20cad45700dd064e51480c6831b43cc027405b803e016a0c4c02311250606010881e82f3156c4ff416986c6035a0acc6e70991044e01c811282a70d8c00e4151aa4a069a0a6cccd01b502be3a2813703ae02847aa83b31c3e36744c58993114e2004078839712b610ac0578293029707440c241498766562a002c0050311051600282bc826f0014aab4133800a276a098c005136504b600289b6825300142da4127800a092a091c0050d71044e00282fc821f00140d1410b800a52aa080c0050edd03ee002864a81e30014a9d40ef800a44aa076c00519ed03ae002838c81bb001454540db800a274206cc0050fc1035e0028b20819b00143ee40c7800a2c9a060c0050fc502f60028acc8177001457740b9800a2b7a050c005154502460028a7081170014357406f800a2c4a027c0051611011e00286b080770014aec4039807256445f48005007256441f1806f008e564401d804f0e8e022c17f8039001656440278091282e172c01c83a31af629ca045c00500720f8c01c800b05e21e144b58c6b1972505c2e5878512d230dc5d38975100225c449b8c3d12d631ac5858a8d0b9a17244e5818b0c520de4246929d016218cc300819326ea203a037c03b2b22011c0d280052aae2c2c58a80b91549013eac8836a8077013c38e803900de34c45fe803b16e65144050808a8077013c38e806f1a622ff40ad803b011a467c050c68b046a48c201dc005009e01bc5fe871d1a62056cac88039116233c43448f5f014212645a79273263605443e988ef065a142c01d81ab0342096412b895303da16cc06e8ed4811b0ad4339406f809e056c38e86bd0072023405f82df03ba01bc98d883b20d90236027815b2b2233c491884470a660dac252404f80721b84027808d020e1d9c3b991c3017e2e42048c00507c502360279591008e00e40058081165a25ac2e58abb16162c543148fcc81030014046404f8072002c2e5809103361d9c38e8f0b16e6013c0af86df0d8a56440238039161602040458b1481030d8c4ea86290f0e25ac4b4897518d62d2c400863f209602045529331010a1f4c1f6816325a623041898893212102e6b538786816f) (ReplayFast.packedGroup 6 0x1520b7c1e9001e0ec403580071b5e020c095820928ee1e344ba8801085a10ac1ec820312d230dc5a5806909fe06f40db89cb043605bca3d82f305ee0974884848315890976034878d12d230dc0c585eb12ea20045a583d505fe1fec5db8f8502064cfc430416f88fa19b40b794c2843701a42f589ad156e2aa499f80b28407580ca908aeb0f1a25d4400842d085625a461b8069031606f40db8ab5160a1e344b48c37169625ac45384ff0ff60c3c94e8203072d0826007800700d654846d784ff07b20ec40f48ea704461e244b5896912ea229c5f28b4b186e200460e842b13b22c3455e8af3061e0e841cb85cd253a080e149807483ef150c2f68626830f120c2fe858281ff2c941228aec8107003c0038daf09fe0f641d8806b03d203fc03494770ab6020c5968969186e061a041c1f7165a25a44b98975169630dc42288012a6a10ac21682f7037e06dc0de93b714ca020c03a8e8b068e4a7202ac1d100a907de9318a6e830f0fbc104410b87de2ada07fc00f07b23a9c1d8806b044603fc753924e81ff498c53a400f8216039c6d7800f01fe080ca3b87b5067607842d4806b03d21ec42be81190d8a11343c681f712e225a45838a832b6238a461e8c37066235841248ecd05a2061a104ca5f1bf62ab2093c1570d85042e08596bf01d2049a101c203021507de5ed86448217003c08594771b5e07dc073812b0f62086c37f41f783ee049e093895283ef156c03581e9294d042e0858ce91b5e03fca84806b03d2088c58f8eb91e61042e0fb820912a6042ca114209841203643d741f780d62cb44b48be501d2057475381f704131bd43d841f78412059a0aec25f195904a62f585ef15e5003e0fb812904ba01a40fb90390f621b743628e8900d607a4a90878d12d230dc4a9811902ba0bfc0ec81e1008e003c13285eb13965b044f494c323fa2b1a132cac515ce273c5814129ad7e03a43d89039025109760fb82038f623a2436e80d883ef156c0fb87b10d8a51dc6d7806900d607a43c68971126e080c073895305fe50d467480471b1e0784778825c84071e344b9891d04062baa12ed4c11aa64802101c5eb1ca107de2ad8daf0f621ebc06c86f50ece1b140358953284607840ec8ef12982278a0c2c5ef1b1904ae073825c824f0cec085c33703fa03aa035c127003a3a246d781e901b206140738e890ab601ac1d883d9000e1ea40eb825d01ae0bfc06e80471f8201bc046c15b0e5a0232035c0e70f6a035c02787b10d8a01ac2d48a1519d215f406e81e1089a0be4322892f18d621d4400894f24ae344472e8d61043a08842a288a080d71ec4b5f806b0ab604c406b80bd0a9a04ac0eb86c50ab602ec06b80ff19d2488c06e80471b1e39744a8889d001e042a095c0bd0ab602ec027812b01fe01bc69680dc830b00740c281d70ab606e604880bb02623a8a094c129088a4a2a0c2c3d9195a5afc37481f701d203ac1459558824f00740f494770dba069c080826501ce32b414f87b10ab6049c0eb825d076202ec0988c51037226344c589930206227462c88a710020d2c74d8397085a10ac0e881bd0526080c0c24265a8ee069c04882ef04c3156c05d412b8ab6039ca3b812b01fe086c6c780471de2084212fc7af0dea036212ec46b13d507a602582ff03d10966ad781a684af18a43848bd2832f065c9dd42538bde31c2128c0ad01a909362f8846083230fdc0c84209983a088a043c0e9083e1a145fb847108d201c4043822f0411092e05c8ad7128e354a123c0ed0d79074e0e586c08017053c0e98f630015074e0e986ba84531024389822904c9090e14387350d7907fe0ff8241845e133211fc70f04d508d601c801c84671ce49e54225a50210646c193291d9a28c210cc46f01ae01bc15c865501ba07847834213826202f4a8a80ba841f0cdc19d820b01d5081e234864e840702f406d80bb218e08062e4813a83f73c040f6cc5508c1052620181491969077605081371ad506d60de81b704d904ae1ec8ce88107062c532407b827a48c201bc08f0cb202844d48069026e020c549807b153606d434486910f0e2a8453b896b12e225a44b98c6b1c5230f461b891d03da00dc54b89cb08fa2a7c3969231042e26ec095862b256618f436283e08257272c09591451cba40c44728ecd058104ae4e585450a96124c46b85cd06e9005e09e82350d7a1b0c00b86e90a6a055a01bc08f01062a4c0da80a1026e1e1c4b48b4b0d2200dc24e812b0b4607742cc8c6f1e6628f20f6c08f01062a4c0da80a1026e1e1c4b48b4b0d2200dc2f48fa3093a04ac2d1859903bb03cc084834f288631d20daca9f011e020c549813700d21cb4a4181ed0ce62a5c4b4847d26c101ee034808f010601ec549408381062a7a0a1c5c9041d020e0348083040e3e8a041c0390106030405081371542023c32c89a900d2171c54a811901671e344b9891d197a06dc2a6914500d217244ba880112d230dc4b88e290f6a272c2418817101a228416993728107028409b803915421e344b9891d12d230dc4b88e29011e1cb44d480690aa2393454b8fa30106451c4e585c90d8a205a01bc0691dda01a49538037011e028409b81ed12d62a7c3968969186e22b432c89a900d2156c08c89531f46062c4e581c7016214842dd8745027234c45af896c806f07ec0598a9b014204dc0f689751002))))) (q (q (q (ReplayFast.packedGroup 6 0x98403781d7061203b41f786290766036c9aa812d1a76230400a81ef116a223411389330342040c4ad83251936035441789128123001c09b804f0c5200dc0eb83090fae1ebc45f86f51ce605f42ad81b9042649e4079801480ab001c09b8005001e005c027800700aa226c45b8091003a18b431581d7006e0ecc01c80d70146196406d924b1a8635fc0c7810304c102460028017046a005c04880d681470fc48d34091802e001c0028037001e075c02a88b711360ecc18483ef2496342479a842b12b606c404882f3003a041c39680a3111a22940788397027209cc35e94752741028e32c8309009e15bc192832303d634ec128822b10ce20ca02ac007000a00dc00b804f001e075c18483b318e60c8c0f581f3114e01a406d83ef01e20154315820080ab001c0028037002e003c7e581d6802f003c0038005006e04dc00b805515622c0c18483b30f0e44044b5896912ea2d2c4008ab118e6341c18495c100db3f2c98680ad0345006e31480530e16006a02ac00f000e1d1400b8137000a00dc034856f0f0e25ac4ba8c6b18e6229c4008cb9118218a43158ab3016a0fbc1d9811112b6015200dc54d0036095c08f40638a9a06fc22b81f7016501262e48370802f0124003800f000a04dc3c48969186e157c396803900d2254c08c89cb08fa145c0b792311a063d9409e801727423b0403694f302ad0126003800f000a2c1401b80690ade04dc3a2878912d631cc5e189751002229c460862b156a580c1d9895b1e6a015201ac7d7186209ec71f400f800e001401b80692826156c4a9800f006a012406d804f0176035c098806300de04dc0aa823d0c520a240e380a30b0638f4481890712161c143848c6b1c52228c9d08d3119924b940af86c50b921c9a051c30701da18a40d080a280c700dc39681371ef62e541f68b4f081e14cc0b2923101ba085c0f8833e809300d44a981c7000a01a4003813702321e244b5896918d622b45a58c3700c632e40248b0325ce062c4e583ad034101260028119000e04dc3c48969186e01a44e5800712a600d4002800f0232156c09b878912d631ac4568969169630dc0318155282632e40e3803700d203ec3c481c712d625c449b89691696173461b818b0bd631cc635819d08fa4b9408182ab286600240244155846e0832024c5a9047a01240aa86c5266a1ec48238f45283105563c48969169625c4714896b18d610e431e85050e4d03ee588818b03420c1c1d64063851201a439693a1172a0f74273896d027217ac2dd4035803a156c00381370f1225a461b8119000a01a4a09895303161fec4e58973123a2d2c4b8893712d631ac00784ad006e15bc0318b19160a53042f5803480c72c140348037163204dc3c48969186e272c23e818b0ff617ac4b88c3d12d612b403181110b52040c0aa80fb150e31ac2e685c9028d0556024869104c61442031cc371ee9003e4a9855b000a504c003803700d2055400780db009e02ec06b8131017a018c037872d02de467c5ca400f92a605542ad80052826001c034813702321e1c4b48c3702f2272c23e816f04ca1e1c4b48c3700d2062c3fd89cb0bd615bc0078ac70c52009440d8bc682f301a44e5847d298605be918872d045e011c3394155803a001c09b800502a3504c3c38969186e04640348b190bd6062c3fd800f159104ce2f5800e823f06d405940ed85f62ddc1d640b38b9a189c1ba824c816307ac9b740258f1225a461b8583091a25d44008973123a25ac6358025032e06dc6614035806a2c3a03ac307006d018e2a689cf090e18a451c89031c7a1724635870b0e1233240da4035891a4b9408180250069006e3648d38801f4d9c05940098b9201d2002c0070012003c55381a702a2409c55e8b0d02ce006c4b58c731a0e0014111400f8012001c2b782230ab644a400780db0142013c0eb80bb1eaa0fd41d9830912fe26344c593531122229c2e6862b00ab44b40a0811e801f44a40aa4009800e088c2ad89532252071c0078aa7034e27640a8816715e633b44b48975186e20044e58b1f0dba1ec469883b10e0a1c6c390825902662c5c0c190ed00121632007d129071e003c256800700c6028402780b10376015406c40b1800e003c256838f22520074031c22312a6071c09b81190f1225ac4b488ad17ca30dc62484190f7a1ee46c18ef90b0e118422480030ff612d446c80b10926196c46040558dba2dac076860a8007000c21d871e801f001c1118055001e2a9c0d38151204e2af4586806302cd003e2ad8223001e036c05e80a10176013c0eb83f502c235342b68d971316263c241806f114e17347148179225a1724345813f09b2035a02ac55b2252254c0038055154e069c0b38ad115e633b44b48b1f186e0a2436e8cfd137d0156003813700aa156c05d8007014202f44a981c70446036c0808c930b3e15b41838103131a264c23f8891100212cc98685c912b60dda0aac1371b19018e67683b312d60014031400b80160554390412b800e020e09b818480d7059c02ac007001f04dc0c28222800f01ac0f4800f000e020c095820928ee54843c6896907b201547b483ef043501560f4806b001e0ec41ec80071b5e020c1049477025654843c68975100225a45a5896b114e31ac03484ff085610b40b789b915822b9c5768aad0eba06f47c28ee505ee0e641cb83710282) (ReplayFast.packedGroup 6 0x17bc3db81bb0156075a003c0d9002a405c0b38023000e04dc5f54007800a059c0038023026e1e1c4b58c6b197225a45f290f921ae015438380f5160501560118167000e001487c8015026e1e1c4b58c6b197225d4400896917ca03645838b1100aa3d540dd8ab680ab1c4c38885fb0f6e0b9c29c4023802a03647444007802a036480b800680431b8c35e86bb133e5504686401f8a9200ba003cce702ce001c437400f8046007c010933d1351001e5968007001e059a00bc14d1351003e8a981c2800f001c0b3800f2c8625ac5fa8c4112e624740b380170d961d2446a858b047d005e0b3801501b225ac635930f1d1232d407a8fa2801f059c437800515ae001c00281671da61c3c3868705136a19641fd8363165a25ac4b8896912e625d46358e29187a2d2c48e8801002e2afcabb88d5085e08c43a58163001d005e00a8167000a12740458b671a06085c555801700d5003e1b1870f0e1a15348fe8d3f11aa0bdc11f807f10b221a44b7822b24fd001e673816700e601ec0028add00aa25d44008969169625c4671896b0e0a2c1c4e687a3279e05a400782170cfa022c23e8acb2592001c2a393750bba203a007c169279e00540b3866d115e005c550400798d61c1458389cd095a001c007407b82ce1cec03d400f97ea31ac25689af19fe02b43bf858510c6003a00ac015003903c65028968802b339c00280f11632059c56d80f302a64a447808f1d08c22724abd8ab5002a070a079cce729aa059a078c0d9253203640b3800501e203cc09b8adb153e2c143c4896917ca25ac58c89c901e903c600286c51d3203c456d81370f122c140b38a9f12d22f944b58c6b16324c3c07acc6b18e6067478e8f01252214e2079c3d90f5903c61ec815c81db0c241d991bd1a0d03765f28b4b0c0a02f2067c40b017b4a143af40bb800a2b6a05ac30705c6258431884b302060712046d2c315d1022e24e867c80f74f3c3de4073a79e1eea036c43127ee10b2035ca7d2b1e495a02ac1690f11005e1ec801718de0a24761404798d62fd446092d5173900d6a9b8c6e802f36b463794b90512327a00ac78712ea20042e785d30c19003e1a588c1026a361c11e8046800f0b1c781816b0efe2c1c56589cd2702571cac692d3101d00160038005001e028400b936b002a11bc00e86e31a1a085415c81e10d7a0374382898706b2060c06b82b901ba0be4092806f01b60c1c10c8221049221b44358ca718e62d2c4a891ed128a0eb40678758802b156c0078005002e4dac06b801500aa01bc3718035017901563718072806b02ec0988cfd120e338c713844d0c9e195415f808a802f003c0d380070142001400a86e3202e036400b81d706120ecc1fa82231a9a262c453839704e61b0435e8d050eca081c327847102ad005e0028015202e0364371800f034e001c050805500de088c183819f01ba1a5c32784711949005600e800f800e005c01b8137000a01ac007846f024a4dac00a86e31a1a0ae40f0878712d625c46398c3d1a0e1b6200ac005000e04dc00b803700d6003c9b5895f08de1e244b5897518e6200455a830907660c94061857d0b5208ea007c06b000e005c01b8137000a00d4036807b0f0e25a461b808d0ab61e1c4b58c73178625d44008969186e229c01c8069016a0ecc683800f014644040f08e231a1a022c226823d002a2b1c56085eb139643b407688c0802b1e1c4ba880112e2338c034854d012212e42588ae9090a005416540b5993a2aca046c03700d20c242ad8ab31552273cb4b407b800a00d4371801700e7156c39686bd02b602348cf868500f501b600280350dc6005c01c806b000e00dc09b8ab706120ecc3c4896b12d225d463988a716962004192832303c234342b5847100e62c44085806c80e701a4396815b0d7a055c139853500e60e5a01ac06b000e005c01b8069026e15bc01a80b5156a2b241d9830922021e1c4b588a7001e31cc5e18975100225cc48e897119c638a458780530e12244c00a8f77105e46a2076c6310b1902d600b800526d62c6201ac06b000e005c01b8137000a18d432c855b0e8a00d43c4896b18e62f0c4ba880112d22d2c45380b501222b2205acaad0766341c1f78f8524960fa201ac03516310246099806880d7001c00b8037000a0244237806b016a34344c381e11dc2025a035c005002e001c01b806b000a005c048800700d204dca90878912d230dc08c85eb1eea11bc2d4829a8123001494c8007002e00dc03480910dc602d43e3895302320a24360961b19da17ac2738139227625aa05ac6e30c15024600b8007026e0542035c9dd2839005e00b8091000a01ac003822302562af4a9686970f0a25ac6398d0703c242ea00bc00500d61bb4710822300d6005c0038137000a156c05a40d5818a03d408d40b582521e244b48be5186e035407680b50dda1ef49ee87b1180a0fb438283db28320f747b58f110d2e1db2076c0d50f1225a45f28129162e30144a940d58f1225a461b81292a8502d656889cf15e502ce185817e8123001c09b8223030a2a9a00bc007026e0014035915503c2005c02a8223129204dc0c28abc80ab001437688712835005e002806b0dda21c40038137154e506c54883f505ad00560df81430865003e09f8340800b005c02a806f000e001401b800f03ae013c034856f026e051406e809101ae)) (q (ReplayFast.packedGroup 6 0x2655080b71621001e49180c90ea9001600a8005000e4dac0044005800e01a42e38021000a2b7456c800d000e00dc09b878912d631cc03595cf12ea20044b9891d108a25a461b8b4b12e2338c714800900d20eb456d86e300ea440419183a103c2388c04281cf1a1a18bc02f8a630106019c02a83ef04862aaa041c5cd010501560348ad300ce28f41f687d30e0a261c0298109157e12f42678054810b01ac94e40838bd62e9c6fd90ed022d01d6004800515b60ec481c406b801a01d400340218012001c9b5800700d2171c010406380c61e244b48b4b12e238a44b58bf5087227f423c40638a121fdc1e28f04804300140318adb0012003400380050dc61cb40ad91252a82384c010405f837e035422b84b3096a112402f85450c4d018e003800d000a2b744da81370f1225a461b800900d22b4c2f580910b062afc23e86831d3e19ca02ac99704e2166200ac015000d00260038009002b001400a806880130034003800500aa04dc01b80690012171c3c4896b128e3f6a004c0690b8e0022021c05b02420c9a004c137002e2b5c01b830700722b7432c878912ea20044b48b4b12d6229c03488c123be18ac00480831555002603480370f1225a45a58c3700722b744b58c73060e05ec0048ad30e5a25c461e8b7300c61734021406382ca022c10b806a80871e244b48b4b186e25cc48e8add12d631cc183817b00122b4c4ba880112e2338cabb8abf0b920c1c0bd837106ee018c3aa8809008602b405483ed1a4a3dec10b9465014d010e183812f1962010c31c84b880134b942e6800881070ecc1f780231afd00360038069000a003400a405f8bda0932006c00700d2171c0028007001a01543718035007201a44da8add15b20d8c3c3897112d225cc7148ce31696247402f808306022aac1f78fc328da082c34e8d0d2aee2afc22684b10cc2014a041c3d90129017e0028007001a0154371803515b20d8c3c38969186e2d2c4da806915a6272c5d3848d0fce017c55540358e5a056c20f86bd027a48c49609541006a467a006c00700d2001478a800d000e015403480050b8e00e403489b5155617243c2836307de0c3c4b5897112d255744538ce3169630dc56c8fc30e5a085c918847d13962b4c06f808b193e55dc55f827309620f541cb839d217e0ed409d400d800e01a40028f15001a001c03dc5c700d1003602a878512d230dc03d8cad0d8a0f6402a96bf1d12001400380690b92173401c878512ea20044b48b4b12e224dc714896b18d60d8c56e89b5012e261c18c808527261f4c00683ed0a32058c0418ad904960bec17381c10301020e1ec8cc718de07640bb896c80f732b437583d92d7e0014003806915a617ac6b78a632d6a038c40581db0421015600380690b8e02ea011c30f0146492c1cc8141031d001e011800500aa001c00a83ef249e249a02ac0150106249a027c3fb12d625a4460862901b9001e0118005000e00562e380b8800f008c0038ea7249e2af2003c00701560052011c0150046001c36e8055009e01ec05081a703ae02cc1de407b800e005436e802300aa013c03d816101671a5c73c808880f704dc3a28ea7002a001c3a38abd165a25a45f28b4b24fe085c0398ab32aaa0eb465a8b2d12ea200408340738e364b32027c6dd1d120c040398f468047008c02780050172069c00380150dba040403d80a1026e0c1c059805503ae0ecc3de8149131a262c4c982731122229c40082471192425c9868e9b138e39ea02ac007002a1b7402a801527de001a059c023016501ee011804f034e001c00a807b015601bc0eb86290a9e02ce0e18130815f18a43c4896917ca25c449b896b18d632a487d84490a7202cc0f9860280ab072c99a8088804700540038747000a1e8c01189d915c62c341b18b2d12d225d45a5880100aa2c5c31480af1d4e2af41738d7f1a8a089c06596a50bb202f2065c1bd076e10b205ec181101e5b02057c9d90e8e1e8c0558aa706c60c1c596896b18d631cc9fe85dd0c52271c0658509101d015600a8007022601ec07a952c8047001c3a3800501b203ec0798ea700aa04dc3a2878912d22f944b5886f015e008c05e88c0820f17e42fd807f1116188403640f3802a001c06c81370f1225a45f283fb0dba1eec38280f281f7036409b878912d22d2c5f280070e8e196407a8ea70e8a04dc06740f5802a001c36e871b01e734c404440d9965a25ac4b48be5000a001c3a3807b002a02ac02a8ea7015e008c4378fcd017b19746f78fc280472ac44d68363165a25a44ba822917ca200401181fa815f2acc5968363061e3ef44b485fb17ca2d2c05e405595b2066c1fd836312d625a44ba8be51696200455594531eaa351462889651dfe149c000842f00a902ae36e8cac80f7001c00a86dd0e364904039c1cb053d01560df888500d900767d18cb4802b007458f8db10bde0052011c2e70b1500560e194bc800f005406c9017000e001405c85c700aa001c011801501b206ec0b381d707ea02ba02ac00702ce17bc0398055132620044c588a7131a224401180a1009e001405c801501b204dc0dd895b03ae0c241d9912d03ba4c341918397019239ea02ac05502ce1eec039c00702ce005406c83f50376075a02ac007002a03640b38023026e01540808007000a02e42e38007002a03640b381bb015d015605080d70e1a) (q (ReplayFast.packedGroup 6 0x140524079800a01e2014c0050051041e002911281f7001409140f5800a06b2079c0051a4d03be002817481cb001432340df800a319206cc00529b10356002810e81a300140ca40cf800a5002066c00521b103260028c96818f00143d040c5800a5412060c005299902f6002940c804f001401340bb800a3cfa05cc00501dd02de002957c8167001469440b1800a2752057c005019902ae00280c68153001455240a7800a0302051c00514e5025e0028ae0812b00145914085800a2c52033c005165501760028ace80ab0014578403d800a2c2a012c0051519006e0028aba80131b4c2404003800a000c58581a5000a000c585949f06da2c32001c0050006015403482f1000a015401b80690006001c2b78629007a1e1c4b5897112d225cc6358e2919c624dc61b891d197200245918cc90036156c0cc85cd139617ac24688c1004a0c34842805c8013000c01e8055006e1e1c004896a807b001401e8055800a000c02a8167222a1e1c4b58969185e2f940338b150bbe47842f085cb038653240cc84190129019e002800300aa1e1c4b58c6b197225a45f28971126e44540b3862919523c0440e8c2f23c2178448040558006015454e8b17000a021458a4055800a000c003878712d631ac65c8cc5000a1e1c4b48be512e224dc4b58c2f18d618a402a8aa501163c0402cc5e1089d01563a3805500ce1e1c4b48be512e224dc167862919523c04217888508c223144ba880112d631ac02b8059078e06f433586d71b89019e3c3896917ca25c449b82cf0c5232a47808461105e25d4400896b18e631ac2b78067078a07cc9fe89d31a420c348af93f880cf1e1c4b48be512e224dc167862919523c04230896b18d656341ba40558f0e25c449b896917ca25ac3148c6b185e022c5a5830700ce015204acc3717ca360cb26400980121b1c18d405f800a017a048c78712d22f944b88937059e25acacb862918d630bc04589751002024404983ff2b4a06a403640918c5232a4167844f00fe0f34445907e81171b4c3d382a10c7d003e20189aa8007000c03485cb001d016e0028165081e00a2007c005001e1d1c0018037002a016c002878712d230dc5a5874700d22bc44e5847d0031016e06085508057001423e872d12d230dc4b588a7006e2bc48cf86c30b0609cc2f48ec107da00ac3268aba80570c246084019800a48c410b841b0051003e00781a50005003e002800300be2c8a001c00f0032016c2e58005001e001c4ea8b0b0f0e094c2cd85ef12d625c44b489730e0a1c3c4568e2917ca30dc48e808b0056001432c84ad27a22bc462880028117001445685ef13aa0584045802b80562b3a045c0050cb212b483d8003983a17bc00189ca810b0f241b640178f12005c62f87708107576c65a407587f612fa035c6c51c0a1c6c35e86bb056e1a2490c8d5b0471003e007805b8446001a027c005299a277a007c00f030a2c940898b1e8007000c11240478f1200144b48be50c8e3072007c00f000a172c585400f801e010e00285cb1655003e2e58005001e064c3c3877f009d003e01080430f0e25ac62f8c6b18e6003c3b84043800a0084791878712d625d463988010a12016c021804680b700143239374808f00144ea880e808705c414c400d8d8e1e1c4b58c2f0f4e05cc4b48be51e3a25c4714859b0baa010c1ba86050019010e2ea878712d22f9478e8b4b12e238a44b588ad0d8e0a8414e8d510ea61dfc315840b001a1124461858510ca13a46c3834b069e1edc7ee4021800e0084111403b8806033a010c0051dd9001e00280070075007e2ed80b8801b118411f8c772359001e002801f000e003457081a50f41003600294e1004204dc0064021803e001c09b85c700d2011a003c007152a0d74002800715c22b5c54a801f15ba26d43c385df0b9617844b5896900d230bc5f28b4b15c64784948837503560392003c007000a5382003c137000e00360108074800f04dc2e38069000a007c03a802712d625a45f28c73164627540b3929100b60c1c7808f1d08c217642ee800711822e64006804280b70014013802f12d1011e002878712d625a45f288b316562c545e387bb0c520d0a021c005095a27545918787060e04744b5897112d22ffc5468f2318d631cc61e91ed231a04bc6bc80d1028d007e002803b000a007c54a8ae10f0a317c4da804315b5007e09b800529c2007c03a8021000a1e244b58c73159e2e648ef83af0bb2011c3bf862b02f6016a010c78912d631cc6178020805f00145958be51e022754a66802f15e1007e09b8005003e2b8454a89b50f122b6c62f804380721dc4571401f800a5384002801f007b01a401c803c803f1e244b58c73185e01d400f8021000a1e244b48be513aa2cac58a93a31e0202ba00fc78912d631cc6178075003e00868f0806b00860082035c78912d61dfc03540438c5a010a00fc00501061e244b58c732b9e06cc0028b2b0f1225a4a66801f15e1010e31585e30085020e1838075800a23c2035cc6b17ea30bc8ef88c123c217941868189063a15ca033c3d12205017602e837111a6125422f80b080bf00e458e400b829e3c2c00540558c5232a461a890080431e2c4b591df0f0a25ac61791e10bca4a7418681892ab64dba00ac0051639001e6358bf5118217642ee8006801b16141ba80c503e60c9a003c0070ae5) (ReplayFast.packedGroup 6 0x2bc000806b273900ce0418abc8057000480c94e8803b1e244b48b4b17ca25ac6178af315ce1d747cb8eff0bbe1784201928506ea07b2008c48d0b1a0d9472b400f8f1625ac4b488c1169630dc0e24001800201a40078007001e00ac00080110036028c0778085012a1e344ba880112e624744b48b4b12e2338c71480b100d200740668109013a10b406583b512be0484029805c805700440008069001e02c40428095014e0074015805d0f1a25c44b489731c52338c61b891d00a6273c382801500aa15e41a9402b8006144c05c401d801e01e400d4017800611bc07389ea8023000401c8015001f06940004009a916000a000c009010a019c05b811d0006002400080b919960052004c00900860024008800f138a2acc0988b10801f00cc004c003000200740088ea700122acc187874701ba2f12004c011000200ac00b800f00061d1c31a8ccb001238bc5be4017805600da007c78907ea25ac4b48975002e30bc5f28801273a4714007896526ea1424885400987ea25ac4ba8017185e20042e8939d136a002201bc0110ba22aaa008c011006e010e4ec8abd0e7e2c9201bc01101a20044019cea7000218d45f68ab7139a00ca00ecb17157a3a9c1879555151e332c58f4011802203640008011015e070c001878912d625a46178be50c1e53dc362870529aa332c35e86bb056e523434a92188023000c000801d162e2af4753830f0022555453a8a13151d007600e802b9d4e02bc00086350f0e25a45f287bb0e0a026c55a89c90065007655995870039001e2e3809680030004003801b00ce1e1c4b48be501823d52003c007157a2c3458b878712d631ac314958d077227642e58098800f001c581957f17da1e24abf89c100562ac2019cbed0f0e00ae4b58975002e30bc400939d00134dd42848050800f001c4e28ab32b0e0ee43c492e31e1e25a44ba801700122f944008669085500861dc8032802f0fd4ad2400180023a9c00b8b0d156200761dc835a802f00047539521002e2c5c5718abd0c520ee418785d10f0e25ac4b489752b4a31ac61788a7138e2d2c400808b072e0e640a58f84802f00047539521002e00844e2801d15b100860008007802e1e1c4b5897112d231ac617893717ca32e400340179d4e2acc4d680170f0e2ce41cd896b12e225a4ad2893717ca418c22740018afe000200ec3b90f0e25ac4b489752b4a178c6178be510023e5c7aa8b451c560eec21540018162021400d8067007a02dc314830f04521e1c4b58969114e2f945a58c1d0f76315477f8061201a01fc2008001095e21fc42790bf006243bc9b740198f3610bc070401782162acc4d68abd15621d1c04840079f2e046a002c319000704dc0018007000a069a003c7b50086000c06b80a101b602ac00b86590202001c183887302da18d4448889d00ea22dc45a8c2f17ca2d041e78f1d18aa102c366817104d9000e09b800300862a8400c8a7705f200dc553878712d22f9478e8975100202a44d484fd2b4a49f42188093025500660018037154e1e1c4b48be5003a005c0018043006e00843428aa1154e1e1c4b48be51e3a25d440080a9135213f43dd95a524fa1c149e581df1c6651440c1812a8007013c09b801900aa1e244b48be519ba04dc027802b012e010c00c80550f1225ac6398307212e25a45a592e5012a02c40018635002e19640314019809e00ac04b808f00ce01a41838137000618d43c3896b12e225a46398e291696425c2e78019128a02c41ba8943047a010c04a80170cb21fdc94680cf1cba147c38c4019809e023c03381370f0e25a45a58003004a020400a80170466010c396801903fe2dcca28408192d22d2c4b588a718e6013c1838137000618d400b86590036042405983b30101023e02783fb060e005c015809700860254058813700061e1c4b5897112d225d46398ce317ca2d2c4009097261a30d43dd88af0e0a08fc10b912506ea19f48ca805c8057013c00a804f0ab604dc0018017024a010c3c3896917ca2d2c06a806700560062040c3e91a0d013e0d28081009e0f2409b878712d625a44ba8c2f18e62f944008ceb1c5604b2040c04302cd013e3da8137008627349e7804e807f3c740944017802e001409b8017011e01a408f80b1010a33b4183896b12d22d2c61b83ad007e01545d38415016a112201fc11f002e023c01f83b30036020400a403f826e047c00b808f060e440400a8137023e021400b808f060e33b44b48b4b075a25ac4b088a718e602c4040801b021202cc07680ad044e00fa08fc1a5002d0206021806f814e020200bc04302ce005c05580db014206bc03740178086059c09b8135002e010c072811e826b010c54e84fd17da2a82096cf1d025904ce5768db314dd04c63988786825f1c1478b412d879e1784095d29108c2177c1ba41298b36175413641238c12101c3de412180d2025404280b1122617241ba40f9844e3afc1a780f91225047e042811d97da0252021c1370085046e2f08eff089d010e0218039002a0694021411780aa03949e0404f8f12317c0b64043808602ac2e58043003f02ac111801e8087013c0218185009d043e38d82b6809f088c06c8223021e070c027410f802e4d3a06accdd00a900160028068810337dc4118b4f04e20352003c0030156087c0034005800a0202085c005236904260029630814b)))) (q (q (ReplayFast.packedGroup 6 0x25c47148049019e397428f8be505f21c1402c805500c200449f687b507ee0fe44504011817200241b1878712d631ac4b48be512ea20040028025009202544b88e291cba033c382851f00b2015449b803d016208845cd8033142232640f283f906260042030ccdd00cd016605c8009012a0be41b1800100b2016e02380a7104500ce4bb904b0a0200ca02cc06900ce039465a86230861012605c8005004a00241b1878712ea20044b88937007a025405d86c90d9600cc1f680e50052021431480fb1b4500ce05c8009012a0be40588001071e51ec0b58086800b02e401980070172012402a80050066007400483630f0e25cc48e89711c52025405880010102027c04180a500ba13fc2f585cd102d0126002823d001202e41b1878712ea20044b889371c5225a44b5803d012a02c40009521012e012402c8085014e294202ccc6b0c52337c5cd904b17fe271c22a8311099612d442e819125a60182024c03301720d8c02440058066007400480b906c61e1c4b58bf500021b1405d80c5000a01dc04280bf00b61cb40ad80970052037c35e919f01860e7c12a805880ef00cc05c805500120d8c3c38969186e25c449b803d012a02c431482fb17fe0c4418983e50b1a079a002c00901720d8c3c38033018a000405d86c5007a001431480850e5a01da002c00901720d8c3c380332a42025c04a803d0d961b244b58bf512d202c408889c717fe0c442e98004818b25a45f280b9008d00ce05c83630f0e25a45f2806900ce32d4060800901720d8c3c3809512d22f94034806701ca2fb404287bb0e0a25d4400803d27a2548401940bf8e5a182a05ec09b18dd00fe302803e8173172c05c40ad803a02b205cc00900d2059c10f81c308f617d46d8404f809e538a05bc5db018d000e6698002816b332c0014005800a0452059c4d3000502b648680028153284c00140a1a74a000a04fca150005027600281808137309400140999a1e000a049d5590005023e72d8002810f00141e94083a662000a040d223000501fe8f2800280fb47e4001407981d2000a03ac0e7000501ce071800280c700140fc4061800a07d202cc33d0005015e19b800280a30f5c001402f8416000a010c1fd000500761bf80028013002401c8015034a0026021802f0012008400e8051010a19fc015805700e61b6c00a4057808600bc00e8017000d014600380170ab6017402a878d1ae6273a00ec001005e002402180210f1a25a45f28051015e019c07280150f761c1400e4053800608dc612895280a3000c36d86f107ae053c07193a523f500de36d801c8013000c1bf80088067001404b805d16962f9403381111e0203946498c550f76034c1d7402f806e00f401980210f0e25a403380e5249e00ba024c78712d22f94023c06701ca307201bc5cb044600da021d09d1c72088c01880c48077176c3c2896b18d632e44b48be512e224dc53e8ad715b23c0459c8058806700ec033803306c6011a01dc5cb006700cc01e83630f1225a4017c1c3005d00ce0198037806253a2016c0890006002c016403385fe000a018c0030002002c044802d851225b499886df03a5008e02889cc80030d8c000402186f2009200ec6bb0d7a0adc0e581d500fa523200dc3690145000600e801b0162000401680690046008402a803300ba00c404a878d12d225d45a58c371002061c05981091a6a350c10b80a3020a00dc01282f9249608740b583b5085e012201bc0030d0a107c10582330716027a019c001004600b400e80530029008e0168069003a006c05880010cb200f41878031012a1e1c4b5897112d225d44538e29169630dc400802100aa2cdc1ea80150c5602cc0848d43042e008c0819231076e1d54259847d11ca4a342968582804300740188001005a008400a4031803a017c016c01d0036019c0168095016e00c479880668063019c0e180550f1a25ac4b488a717ca2d2c303919902460184806840100fe213c43f830f0062074413b829700ae4472016c01d00ce1d1c01b801a803b069410f801d0f1200b42e88042805b087c00e878912d22d2c5f28c5f02ce3a9c01d886f1e02324c0e1823f15a626e4016401d806600040318e83000600cc00e80010cfe00ac362841f00e702bc24f8554809b000c20f8bf71426032428a804d00e2021c15d820e806b00d4001406b82662c92031c67f00560ca405f8072806f1e1c4b48b4b17ca00dc0004043936a010a019c5cb006501465f088c68077000432c8b2500762ada01bc659007500ce019878712d630bc0c6822300a100ce0198069038600da019c00100d21a2c11181c3006500ee187803a80a7000c03486830e5a056478892c10ce602fc24d8499024d00762e58001003a04940298003000200743418651040a0222029c6c500a500760d2801c8043029c2a8401d803a018c0c686c70041018e0298ea7003a088c2ad818d0f0e25ac4b48c6b17ca03fc3638119118e091439f8abc80a71e244b58c2f0c1d008600e8ab7003a008459240518c1e013e36380bc80872b8c555873115b900ae6068002803b06940008689003a00ac019c78912d630bc30786c512d22f94019897510023a9c057800129d21c6c3ba82ed1ef900ae015801d9c0a000c2ad878912d22f940198973108a00040928ea7006e285408995351926007201bc78912d22f94019896b185e) (ReplayFast.packedGroup 5 0x2400a800900ce003404b8005014635f44b48be5001602544ba880106f602c407780e51e3a4a44780846108620bdc2c5400b8e8e0004004800d012e00140518d7d12ea20044b48be506f6019c07785c71e02002c008808500260fb41d4808300a2072c60040138f76306c3af40118012019c0068097000a028c6be8973123a25a45f280ef18f23c044ba880112e224dc4b58c6b06f600f405882cf085e221400880250bba17641b893f912ed004611e80e500d9003600480010026004400e800d00290076004801980ce0014051837b0ab6039402a93c1044500460048013003a0014051837b0f0e25a461b801100120052008c069000a028c0008011003100760428095000a028c1bd806701ca2fb200ccdfb00a9004e004801500120014051837b0f0e25a45f28039008e088a006c069017e1cb44a981071ef6353c20780128013069410f94e90b960024002821f000203ac01087f9076202241588056801338140028043043e1e144b5800d009631ac0118969186e2f94004801900d617443fc85d7079600fc57140098002002400e80888043010c10f804e803b0084120400d800a012c11e8043043e1e144b58c6b0046070c2e88ae315ae003456e4009834a002200cc5d1110d005e2ef80188013087c06c821f0076087c00480691442002403485d1043e002401c8069047a00144da8a6315ba221c56b894715b235f41bd85d51aa225ac4b889690bae31ac61789371696022c1ba809d039a03e2004ce050012087c05b4009843e08f43a38031165a25ac6358cb90ba200145318ae315ae002456c4011807201ba004c37b0121001600480b9012a00041b1800500b200cc00e8055004e25c44b48e29187a2f9461b924500ce004404280ad004a033c72e851f002e0f9400a88a1006a48a437290c100e607840494017802e03cc02e4011803a009c4b48c3712e230f471480b900aa00cc02c836300120254058811113ae004401280cf03c6011200ec03300b2001405c8363001200043c3897112d238a45f2801d015a033c382805a803b000400280b90092004605c8005003a004403f801480b3001405c80010d8a01dc0138061010a016403a895301660282013c0b9004d018605c806100aa1b14008802500660d8c0048095016204444b8896903c6019461e8c370e1601163848d77008a20141f2842e80ef02e4030803306c6045c033406181721b140088033000a0d8c000855b0f0e03140248059806a0052024c015046e02f2019c0b900d2070c02a802712d22f940304011800a02e401780a90caa026404b844d018623da002c00901720254002802506c61e1c4ba880112d2)) (q (ReplayFast.packedGroup 4 0x25cc4228009001654d44b88c3d0c6a0494001804d0bae005c53a8a8f164a2b4417c8c210baa4e9c020824f03920ddc42d8062802f005c58c401380222c7c008878712d22f940e1853e80070014000867f000621c401580eb010601c403c80568023002400580130022059a00bc0050f0e25cc422953512d22f942eb8016802700243c380130015005e9d3803e80270034008800512e62114a9a891d12d230dc5f297171e3a4e9c9488f01002e06f409540118cfe02d436d80af021d0036000800518de156c0ff80eb011d002e005800d163d002e005800d01e21e1a006c00b02ce002c3c38969186e2f94004800500020044006806b196a17fc046400d8112026c1448237045a00340418416802306140e1400d8dca074a005c011001a2c7c0058b0f0f0e25a45a58be515d60fec52c80fd0f761acc0f3400d801a00042e8802c802300342e881c2801b003458f8b0f000a1e1c4b988452a6a25d4400891d12d22f9453693a31ae206fc780810d002d000e01786970006195c3788079012500363c38969186e2f944b588ad0012000405a800d00a61b6c05a800515b22b8c5318ad32746267400880af025e00da008c001071e2f9c9e086770bfe1c1407b91350e3d003600480b5000a087c075808f18dd002e0028a6c80130024006809700f6) (q (ReplayFast.packedGroup 3 0x76c2068e6b2909004601c8028801f001c00a8007002202540428005014635f44b48c37169625c449b896b06f6000c03480b1002601544e18ba701fa4ad45fc800f091a271c18882d9096a244c33240138012001c2bc800b000a00040248c6f00fa023c12d809a8023001c02f80028017001400380a3000601a42ad80551bfe35f2003c1a50007001400180a300361e2c4b48067186e001c004800b1b66015400680148017000c00280a300361e2c4b48c37038601540608d6e800f000c042800701ca03d2003c0030016000400a80070059002e00c80038006001402540038006004c0088a208007004c00880050f0e) (ReplayFast.packedGroup 1 0x30b96000400f4003815600060038015000a0024007800b000e028c1bd878b12d230dc001800100d21cb4006801100aa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2442830 : (runProg 6 (evenMask 217) (s2442830,get4 s2442830 0) p2442830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h32 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h105 h112 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442830 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3339,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3962,Z876,Z876⟩,(R u27 Z1545 27),Z2395⟩,⟨⟨(R u71 Z301 71),Z3528,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1039,Z4039,Z1039,Z1039⟩,Z1749,Z2675⟩,⟨⟨Z487,Z3716,Z487,Z487⟩,⟨(R Z1210 u96 96),Z4139,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u6 Z1918 6),Z2803⟩,⟨⟨(R Z682 u110 110),Z3876,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1416,Z2188,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3386,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z907 27),Z3980,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u32 Z1595 32),(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3578,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z4059,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1786,Z2691⟩,⟨⟨(R Z553 u44 44),Z3764,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1286,Z4162,Z1286,Z1286⟩,(R u7 Z1971 7),Z2836⟩,⟨⟨(R u71 Z721 71),Z3903,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,Z2257,(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z161,Z3434,Z161,Z161⟩,⟨Z954,Z4002,Z954,Z954⟩,(R u65 Z1670 65),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3620,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u7 Z1113 7),Z4103,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1830,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z599,Z3817,Z599,Z599⟩,(R u27 Z1330 27),Z2011,Z2856⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3925,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1490,Z2317,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3498,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z992,Z4020,Z992,Z992⟩,Z1716,Z2613⟩,⟨⟨Z457,Z3654,Z457,Z457⟩,⟨(R u71 Z1150 71),Z4121,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1849,Z2783⟩,⟨⟨(R u6 Z635 6),Z3839,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 (R u27 Z1381 27) 32),(R u121 (R u105 Z2100 105) 121),Z2888⟩,⟨⟨Z845,Z3942,Z845,Z845⟩,Z1526,(R u48 (R u46 Z2345 46) 48),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3968,Z884,Z884⟩,(R u27 Z1552 27),Z2401⟩,⟨⟨(R u71 Z309 71),Z3547,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1048,Z4044,Z1048,Z1048⟩,Z1757,Z2679⟩,⟨⟨Z507,Z3722,Z507,Z507⟩,⟨(R u57 Z1223 57),Z4150,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u46 (R u6 Z1925 6) 46),Z2812⟩,⟨⟨(R u7 Z694 7),Z3881,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1423 u91 91) u96 96),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3403,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z916 27),Z3984,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u32 Z1608 32),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z370 1),Z3593,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z4078,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1796,Z2695⟩,⟨⟨Z569,Z3778,Z569,Z569⟩,⟨(R Z1294 u58 58),Z4166,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1979,Z2840⟩,⟨⟨(R u71 Z729 71),Z3907,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1477 u89 89) u125 125),Z2264,Z3199⟩⟩,⟨⟨⟨Z187,Z3441,Z187,Z187⟩,⟨(R Z973 u52 52),(R Z4006 u53 53),(R Z973 u52 52),(R Z973 u52 52)⟩,(R u105 (R u65 Z1681 65) 105),Z2580⟩,⟨⟨Z431,Z3629,Z431,Z431⟩,⟨(R u7 Z1122 7),(R Z4108 u53 53),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1835,Z2765⟩,⟨⟨Z609,Z3824,Z609,Z609⟩,(R u27 Z1339 27),Z2023,Z2862⟩,⟨⟨(R u1 Z795 1),(R Z3929 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1494 32),(R u48 (R u46 Z2331 46) 48),Z3247⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3505,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z4025,Z999,Z999⟩,Z1727,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z466,Z3661,Z466,Z466⟩,⟨(R u71 Z1156 71),Z4126,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1875 u5 5) u53 53),Z2787⟩,⟨⟨(R u6 Z644 6),Z3858,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1385 27),(R u121 (R u105 Z2107 105) 121),Z2897⟩,⟨⟨Z852,Z3946,Z852,Z852⟩,(R Z1531 u96 96),Z2382,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3972,Z894,Z894⟩,(R (R Z1581 u91 91) u96 96),Z2425⟩,⟨⟨(R u71 Z313 71),Z3566,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4049,Z1057,Z1057⟩,Z1768,Z2683⟩,⟨⟨Z527,Z3749,Z527,Z527⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4154,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1944 70),Z2823⟩,⟨⟨(R u7 Z701 7),Z3885,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1429,(R u105 Z2198 105),Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3415,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z3992,Z931,Z931⟩,(R (R u32 Z1612 32) u64 64),(R u57 Z2503 57)⟩,⟨⟨(R u1 Z382 1),Z3602,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1095 70),Z4083,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1820 u44 44) u52 52),Z2699⟩,⟨⟨Z576,Z3784,Z576,Z576⟩,Z1309,(R u71 Z1994 71),Z2845⟩,⟨⟨Z739,Z3915,Z739,Z739⟩,Z1481,(R Z2271 u112 112),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3462,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u52 52),Z4010,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1696,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z440,Z3639,Z440,Z440⟩,⟨(R u7 Z1129 7),Z4112,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1840,Z2770⟩,⟨⟨Z618,Z3828,Z618,Z618⟩,(R (R u27 Z1347 27) u59 59),Z2040,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3933,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,(R u46 Z2335 46),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3512,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4029,Z1003,Z1003⟩,Z1736,Z2639⟩,⟨⟨Z472,Z3690,Z472,Z472⟩,⟨Z1170,Z4130,Z1170,Z1170⟩,Z1883,Z2792⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3862,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1389,(R u46 Z2135 46),Z2905⟩,⟨⟨Z860,Z3952,Z860,Z860⟩,(R u32 Z1536 32),(R u48 Z2386 48),Z3324⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z900 27),Z3976,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u32 Z1589 32),(R Z2431 u112 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3572,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z4054,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1775,Z2687⟩,⟨⟨Z538,Z3760,Z538,Z538⟩,⟨Z1269,(R Z4158 u53 53),Z1269,Z1269⟩,Z1958,(R Z2832 u53 53)⟩,⟨⟨Z709,Z3898,Z709,Z709⟩,(R Z1451 u61 61),(R Z2221 u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3425,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z949 u91 91),Z3996,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1650 1),Z2551⟩,⟨⟨(R u65 Z399 65),Z3616,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4087,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1825 u44 44) u52 52),Z2742⟩,⟨⟨Z580,Z3791,Z580,Z580⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2002 71),Z2850⟩,⟨⟨(R u32 Z751 32),Z3919,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1485 32),(R u46 Z2280 46),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3489,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z983,Z4014,Z983,Z983⟩,Z1705,Z2594⟩,⟨⟨Z447,Z3645,Z447,Z447⟩,⟨(R u71 Z1142 71),Z4117,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1845,(R Z2778 u53 53)⟩,⟨⟨(R Z627 u69 69),Z3832,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1377 27),(R Z2062 u112 112),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z821 65),Z3937,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,(R u48 (R u46 Z2340 46) 48),Z3295⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3519,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4034,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1744,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u27 Z480 27),Z3710,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u32 Z1181 32),(R Z4135 u53 53),(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1895,Z2797⟩,⟨⟨(R u70 Z667 70),Z3868,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1393 32),(R u105 Z2152 105),Z2909⟩,⟨⟨Z870,Z3958,Z870,Z870⟩,(R u32 (R u27 Z1540 27) 32),(R u48 Z2390 48),Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3341,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z3965,Z878,Z878⟩,(R u27 Z1547 27),Z2396⟩,⟨⟨(R u71 Z302 71),Z3543,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z4041,Z1041,Z1041⟩,Z1751,Z2676⟩,⟨⟨(R u27 Z490 27),Z3718,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R Z1213 u96 96),Z4147,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u46 (R u6 Z1920 6) 46),Z2805⟩,⟨⟨Z686,Z3877,Z686,Z686⟩,Z1417,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3388,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z909 27),Z3981,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u32 Z1599 32),(R u48 Z2444 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3579,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z4060,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1789,Z2692⟩,⟨⟨Z563,Z3773,Z563,Z563⟩,⟨(R Z1291 u58 58),Z4163,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1976 7),Z2837⟩,⟨⟨(R u71 Z723 71),Z3904,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2258,Z3158⟩⟩,⟨⟨⟨Z162,Z3436,Z162,Z162⟩,⟨Z957,Z4003,Z957,Z957⟩,(R u65 Z1673 65),(R Z2566 u58 58)⟩,⟨⟨Z421,Z3623,Z421,Z421⟩,⟨(R u7 Z1116 7),Z4104,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1831,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z601 u5 5),Z3820,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1333 27),(R u48 Z2016 48),Z2857⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3926,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1491,(R u105 Z2320 105),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3500,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z993,Z4021,Z993,Z993⟩,Z1722,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z459,Z3656,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4122,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1850,Z2784⟩,⟨⟨(R u6 Z638 6),Z3840,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 (R u27 Z1382 27) 32),(R u121 (R u105 Z2102 105) 121),Z2889⟩,⟨⟨Z847,Z3943,Z847,Z847⟩,(R Z1528 u96 96),(R u46 Z2346 46),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,(R Z3969 u53 53),Z886,Z886⟩,(R u27 Z1553 27),Z2420⟩,⟨⟨(R u71 Z310 71),Z3550,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z4045,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1758,Z2680⟩,⟨⟨(R Z521 u91 91),Z3724,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1225 57),Z4151,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1935 70),Z2813⟩,⟨⟨(R u7 Z695 7),Z3882,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3405,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z3987,Z921,Z921⟩,(R (R u32 Z1609 32) u64 64),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z373 1),Z3594,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z4079,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1798,Z2696⟩,⟨⟨Z572,Z3780,Z572,Z572⟩,⟨(R Z1295 u58 58),Z4167,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1988 71),Z2841⟩,⟨⟨(R u71 Z730 71),Z3908,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),Z2265,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z188,Z3443,Z188,Z188⟩,⟨(R Z974 u52 52),Z4007,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u105 (R u65 Z1684 65) 105),Z2583⟩,⟨⟨Z433,Z3632,Z433,Z433⟩,⟨(R u7 Z1124 7),Z4109,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1836,Z2766⟩,⟨⟨Z610,Z3825,Z610,Z610⟩,(R (R u27 Z1344 27) u59 59),(R u48 Z2025 48),Z2863⟩,⟨⟨(R u1 Z798 1),(R Z3930 u53 53),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1496 32),(R u48 (R u46 Z2332 46) 48),Z3257⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3508,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4026,Z1000,Z1000⟩,Z1730,Z2626⟩,⟨⟨Z468,Z3663,Z468,Z468⟩,⟨Z1158,(R Z4127 u53 53),Z1158,Z1158⟩,(R (R Z1876 u5 5) u53 53),Z2788⟩,⟨⟨(R u6 Z647 6),Z3859,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1386 32),(R u121 (R u105 Z2109 105) 121),Z2900⟩,⟨⟨Z854,Z3947,Z854,Z854⟩,(R Z1533 u96 96),(R u48 Z2383 48),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z3973,Z896,Z896⟩,(R (R Z1582 u91 91) u96 96),Z2427⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3568,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z4051,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1769,Z2684⟩,⟨⟨Z528,Z3756,Z528,Z528⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4155,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1947 70),Z2824⟩,⟨⟨(R u7 Z703 7),Z3886,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1440,Z2201,Z3097⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3417,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z3993,Z937,Z937⟩,(R (R u32 Z1613 32) u64 64),(R Z2511 u53 53)⟩,⟨⟨(R u1 Z385 1),Z3613,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1097 70),Z4084,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1821 u44 44),Z2729⟩,⟨⟨Z577,Z3786,Z577,Z577⟩,Z1312,(R u71 Z1997 71),Z2846⟩,⟨⟨(R u32 Z745 32),Z3916,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1482 32),(R Z2272 u112 112),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3483,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z979,Z4011,Z979,Z979⟩,Z1699,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z442,Z3641,Z442,Z442⟩,⟨(R u7 Z1130 7),Z4113,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1841,Z2771⟩,⟨⟨Z619,Z3829,Z619,Z619⟩,(R (R u27 Z1348 27) u59 59),Z2049,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3934,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1506,(R u46 Z2336 46),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3514,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4030,Z1004,Z1004⟩,Z1741,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z474,Z3696,Z474,Z474⟩,⟨(R u32 Z1172 32),Z4131,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1884,Z2793⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3863,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1390,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2906⟩,⟨⟨Z863,Z3955,Z863,Z863⟩,(R u32 Z1537 32),(R u48 Z2387 48),Z3325⟩⟩⟩,⟨⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨Z902,Z3977,Z902,Z902⟩,(R u32 Z1590 32),(R Z2432 u112 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3574,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z4056,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1778,Z2688⟩,⟨⟨(R Z550 u44 44),Z3761,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1274,(R Z4159 u53 53),Z1274,Z1274⟩,(R u7 Z1965 7),Z2833⟩,⟨⟨(R u71 Z714 71),Z3900,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u61 61),Z2251,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3427,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z950 u91 91),Z3997,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1653 1),Z2560⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3617,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1103 70),Z4088,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1827,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z590,Z3792,Z590,Z590⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2003 71),Z2853⟩,⟨⟨(R u48 Z752 48),Z3920,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1486,(R (R Z2302 u41 41) u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3491,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,Z4015,Z986,Z986⟩,Z1707,Z2606⟩,⟨⟨Z448,Z3651,Z448,Z448⟩,⟨(R u71 Z1144 71),(R Z4118 u53 53),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1846,Z2780⟩,⟨⟨(R Z628 u69 69),Z3833,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1378 27),(R u121 (R u105 Z2093 105) 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3938,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,(R u48 (R u46 Z2341 46) 48),Z3301⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3521,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1034,Z4036,Z1034,Z1034⟩,Z1745,(R Z2645 u123 123)⟩,⟨⟨Z481,Z3712,Z481,Z481⟩,⟨Z1186,Z4136,Z1186,Z1186⟩,(R Z1900 u69 69),Z2800⟩,⟨⟨(R u70 Z670 70),Z3873,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1394 32),Z2158,Z2910⟩,⟨⟨Z872,Z3959,Z872,Z872⟩,(R u32 (R u27 Z1541 27) 32),(R u48 Z2392 48),Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3351,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3966,Z880,Z880⟩,Z1549,Z2398⟩,⟨⟨(R u71 Z303 71),Z3545,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z4042,Z1043,Z1043⟩,Z1752,Z2677⟩,⟨⟨(R u27 Z493 27),Z3719,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R Z1215 u96 96),(R Z4148 u53 53),(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u46 (R u6 Z1923 6) 46),Z2806⟩,⟨⟨(R u7 Z688 7),Z3879,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1421,(R (R Z2192 u41 41) u44 44),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3390,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z3982,Z911,Z911⟩,(R u32 Z1601 32),(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3589,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z4061,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1794,Z2693⟩,⟨⟨Z567,Z3775,Z567,Z567⟩,⟨(R Z1292 u58 58),Z4164,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1977 7),Z2838⟩,⟨⟨(R u71 Z726 71),Z3905,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,Z2259,(R u46 Z3178 46)⟩⟩,⟨⟨⟨Z163,Z3437,Z163,Z163⟩,⟨Z963,Z4004,Z963,Z963⟩,(R u105 (R u65 Z1675 65) 105),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z424,Z3625,Z424,Z424⟩,⟨(R u7 Z1118 7),Z4106,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1833,Z2753⟩,⟨⟨(R Z602 u5 5),Z3821,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1334 27),(R u48 Z2019 48),Z2858⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3927,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1492 32),(R (R Z2326 u110 110) u125 125),Z3245⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3501,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z995,Z4022,Z995,Z995⟩,Z1724,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z460,Z3658,Z460,Z460⟩,⟨(R u71 Z1153 71),Z4123,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1851,Z2785⟩,⟨⟨(R u6 Z641 6),Z3841,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1383 27),(R u121 (R u105 Z2104 105) 121),Z2890⟩,⟨⟨Z849,Z3944,Z849,Z849⟩,(R Z1529 u96 96),(R u46 Z2348 46),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,(R Z3970 u53 53),Z889,Z889⟩,Z1575,Z2422⟩,⟨⟨(R u71 Z311 71),Z3563,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z4046,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1760,Z2681⟩,⟨⟨(R Z524 u91 91),Z3735,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 Z1226 57),Z4152,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1938 70),Z2814⟩,⟨⟨(R u7 Z697 7),Z3883,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2196 u41 41) u59 59),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨Z88,Z3412,Z88,Z88⟩,⟨Z925,Z3988,Z925,Z925⟩,(R (R u32 Z1610 32) u64 64),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z376 1),Z3596,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1091 70),Z4080,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1799,Z2697⟩,⟨⟨Z574,Z3782,Z574,Z574⟩,Z1306,(R u71 Z1991 71),Z2843⟩,⟨⟨(R u71 Z732 71),Z3911,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1479 u89 89) u125 125),Z2269,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z189,Z3445,Z189,Z189⟩,⟨(R Z975 u52 52),Z4008,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1693,Z2586⟩,⟨⟨Z434,Z3633,Z434,Z434⟩,⟨(R u7 Z1126 7),Z4110,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1837,Z2767⟩,⟨⟨Z612,Z3826,Z612,Z612⟩,(R (R u27 Z1345 27) u59 59),(R u48 Z2028 48),Z2869⟩,⟨⟨(R u1 Z800 1),Z3931,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1497 32),(R u48 (R u46 Z2333 46) 48),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3509,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,(R Z4027 u53 53),Z1001,Z1001⟩,Z1731,Z2627⟩,⟨⟨Z469,Z3670,Z469,Z469⟩,⟨Z1163,Z4128,Z1163,Z1163⟩,Z1880,Z2790⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3860,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R u32 Z1387 32),(R u105 Z2112 105),Z2902⟩,⟨⟨Z856,Z3948,Z856,Z856⟩,Z1534,(R u48 Z2384 48),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z3974,Z897,Z897⟩,(R (R Z1583 u91 91) u96 96),(R Z2429 u112 112)⟩,⟨⟨Z315,Z3569,Z315,Z315⟩,⟨(R u6 Z1063 6),Z4052,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1772,Z2685⟩,⟨⟨Z529,Z3758,Z529,Z529⟩,⟨(R u57 Z1234 57),Z4156,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),(R Z2829 u53 53)⟩,⟨⟨(R u7 Z704 7),Z3896,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1449,Z2205,Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z945 u91 91),Z3994,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1640,Z2541⟩,⟨⟨(R Z391 u41 41),Z3614,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u70 Z1099 70),(R Z4085 u53 53),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1823 u44 44) u52 52),Z2730⟩,⟨⟨Z578,Z3787,Z578,Z578⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1999 71),Z2847⟩,⟨⟨(R u48 Z746 48),Z3917,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1483 32),(R Z2274 u112 112),Z3211⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3486,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z4012,Z981,Z981⟩,Z1701,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z443,Z3642,Z443,Z443⟩,⟨Z1132,Z4114,Z1132,Z1132⟩,Z1842,(R Z2776 u53 53)⟩,⟨⟨Z622,Z3830,Z622,Z622⟩,Z1375,(R Z2059 u112 112),(R Z2882 u52 52)⟩,⟨⟨(R u1 Z811 1),Z3935,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,(R u46 Z2337 46),Z3291⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3515,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1006,Z4031,Z1006,Z1006⟩,Z1742,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u27 Z477 27),Z3707,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u32 Z1174 32),Z4133,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1886,Z2794⟩,⟨⟨(R u70 Z661 70),Z3864,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1391,(R u105 Z2145 105),Z2907⟩,⟨⟨Z866,Z3956,Z866,Z866⟩,(R u32 Z1538 32),(R u48 Z2388 48),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3384,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z903 27),Z3978,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u32 Z1592 32),(R Z2433 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3575,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z4057,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1780,Z2689⟩,⟨⟨(R Z551 u44 44),Z3762,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1277,(R Z4160 u53 53),Z1277,Z1277⟩,(R u7 Z1967 7),Z2834⟩,⟨⟨(R u71 Z717 71),Z3901,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1454 u61 61),Z2252,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3432,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z3998,Z951,Z951⟩,(R u1 Z1656 1),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u65 Z405 65),Z3618,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z4089,Z1105,Z1105⟩,Z1828,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z593,Z3811,Z593,Z593⟩,(R Z1321 u122 122),(R u71 Z2004 71),Z2854⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3921,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1487,(R u105 Z2313 105),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3495,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z988,Z4016,Z988,Z988⟩,Z1710,Z2607⟩,⟨⟨Z450,Z3652,Z450,Z450⟩,⟨(R u71 Z1146 71),Z4119,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1847,Z2781⟩,⟨⟨(R Z632 u69 69),Z3835,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1379 27),(R u121 (R u105 Z2096 105) 121),Z2886⟩,⟨⟨(R u65 Z830 65),Z3940,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,(R u48 (R u46 Z2342 46) 48),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3522,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1035,Z4037,Z1035,Z1035⟩,Z1746,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u27 Z484 27),Z3713,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1196,Z4137,Z1196,Z1196⟩,(R Z1901 u69 69),Z2801⟩,⟨⟨(R u70 Z673 70),Z3874,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1395,(R (R Z2169 u110 110) u122 122),Z2911⟩,⟨⟨Z873,Z3960,Z873,Z873⟩,(R u32 Z1543 32),Z2393,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3967,Z882,Z882⟩,Z1550,Z2399⟩,⟨⟨(R u71 Z308 71),Z3546,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,(R Z4043 u53 53),Z1045,Z1045⟩,Z1754,Z2678⟩,⟨⟨Z496,Z3721,Z496,Z496⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4149,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1924 6),Z2811⟩,⟨⟨(R u7 Z691 7),Z3880,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1422 u91 91) u96 96),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3401,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z913 27),Z3983,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u32 Z1604 32),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z368,Z3591,Z368,Z368⟩,⟨Z1079,Z4062,Z1079,Z1079⟩,Z1795,Z2694⟩,⟨⟨Z568,Z3776,Z568,Z568⟩,⟨(R Z1293 u58 58),Z4165,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1978 7),Z2839⟩,⟨⟨(R u71 Z727 71),Z3906,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1476 u89 89) u125 125),Z2263,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z164,Z3439,Z164,Z164⟩,⟨Z972,(R Z4005 u53 53),Z972,Z972⟩,(R u65 Z1679 65),Z2579⟩,⟨⟨Z425,Z3627,Z425,Z425⟩,⟨(R u7 Z1120 7),Z4107,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1834,Z2764⟩,⟨⟨(R Z604 u5 5),Z3823,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1336 27),(R u48 Z2022 48),Z2859⟩,⟨⟨Z792,Z3928,Z792,Z792⟩,(R u32 Z1493 32),(R u48 (R u46 Z2330 46) 48),Z3246⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3503,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z4023,Z998,Z998⟩,Z1725,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z463,Z3660,Z463,Z463⟩,⟨(R u71 Z1155 71),Z4125,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1852,Z2786⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3854,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u27 Z1384 27),(R u121 (R u105 Z2106 105) 121),Z2896⟩,⟨⟨Z850,Z3945,Z850,Z850⟩,(R Z1530 u96 96),(R u46 Z2354 46),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3971,Z892,Z892⟩,Z1576,Z2424⟩,⟨⟨(R u71 Z312 71),Z3564,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z4047,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1763,Z2682⟩,⟨⟨(R Z526 u91 91),Z3742,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4153 u53 53),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1941 70),Z2815⟩,⟨⟨(R u7 Z700 7),Z3884,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,(R u105 Z2197 105),Z3095⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3413,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z3991,Z928,Z928⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2502 57)⟩,⟨⟨(R u1 Z379 1),Z3599,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z4081,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1803,Z2698⟩,⟨⟨Z575,Z3783,Z575,Z575⟩,Z1307,(R u71 Z1993 71),Z2844⟩,⟨⟨Z735,Z3912,Z735,Z735⟩,(R (R Z1480 u89 89) u125 125),(R Z2270 u112 112),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z190,Z3446,Z190,Z190⟩,⟨(R Z976 u52 52),Z4009,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1695,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z437,Z3635,Z437,Z437⟩,⟨(R u7 Z1127 7),Z4111,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1839,Z2768⟩,⟨⟨Z616,Z3827,Z616,Z616⟩,(R (R u27 Z1346 27) u59 59),Z2034,Z2875⟩,⟨⟨(R u1 Z802 1),Z3932,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,(R u46 Z2334 46),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3510,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4028,Z1002,Z1002⟩,Z1733,Z2630⟩,⟨⟨Z471,Z3683,Z471,Z471⟩,⟨(R u32 Z1168 32),Z4129,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1881,Z2791⟩,⟨⟨(R u6 Z650 6),Z3861,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1388 32),Z2117,Z2904⟩,⟨⟨Z858,Z3951,Z858,Z858⟩,(R u32 (R u27 Z1535 27) 32),(R u48 Z2385 48),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3378,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3975,Z898,Z898⟩,(R (R Z1585 u91 91) u96 96),(R Z2430 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3570,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1065 6),Z4053,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1774,Z2686⟩,⟨⟨Z532,Z3759,Z532,Z532⟩,⟨(R u57 Z1235 57),Z4157,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1952 u110 110),(R Z2830 u53 53)⟩,⟨⟨(R u7 Z706 7),Z3897,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1450 u61 61),(R u105 Z2207 105),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3424,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z948 u91 91),Z3995,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1644 1),Z2548⟩,⟨⟨(R u65 Z396 65),Z3615,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4086,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1824 u44 44) u52 52),Z2736⟩,⟨⟨Z579,Z3789,Z579,Z579⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2000 71),Z2849⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3918,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1484 32),Z2276,Z3231⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3488,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z982,Z4013,Z982,Z982⟩,Z1704,(R Z2593 u122 122)⟩,⟨⟨Z446,Z3644,Z446,Z446⟩,⟨(R u71 Z1139 71),Z4116,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1844,(R Z2777 u53 53)⟩,⟨⟨Z625,Z3831,Z625,Z625⟩,(R u32 (R u27 Z1376 27) 32),(R Z2061 u112 112),(R Z2883 u64 64)⟩,⟨⟨Z814,Z3936,Z814,Z814⟩,Z1513,(R u46 Z2339 46),Z3292⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3517,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4032,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1743,(R Z2643 u113 113)⟩,⟨⟨Z478,Z3708,Z478,Z478⟩,⟨(R u32 Z1178 32),Z4134,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1892,Z2796⟩,⟨⟨(R u70 Z664 70),Z3866,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1392 32),(R u105 Z2147 105),Z2908⟩,⟨⟨Z868,Z3957,Z868,Z868⟩,(R u32 (R u27 Z1539 27) 32),(R u48 Z2389 48),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3385,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3979,Z905,Z905⟩,(R u32 Z1593 32),(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3577,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),(R Z4058 u53 53),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1784,Z2690⟩,⟨⟨(R Z552 u44 44),Z3763,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1283,(R Z4161 u53 53),Z1283,Z1283⟩,(R u7 Z1968 7),Z2835⟩,⟨⟨(R u71 Z720 71),Z3902,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1456,Z2253,(R Z3103 u123 123)⟩⟩,⟨⟨⟨Z141,Z3433,Z141,Z141⟩,⟨Z952,Z4001,Z952,Z952⟩,(R Z1661 u41 41),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3619,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨Z1110,Z4102,Z1110,Z1110⟩,Z1829,(R Z2750 u125 125)⟩,⟨⟨Z596,Z3816,Z596,Z596⟩,(R u27 Z1325 27),Z2005,Z2855⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3922,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1488,(R u105 Z2315 105),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3496,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z991,Z4018,Z991,Z991⟩,Z1715,Z2610⟩,⟨⟨Z453,Z3653,Z453,Z453⟩,⟨(R u71 Z1148 71),Z4120,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1848,Z2782⟩,⟨⟨Z633,Z3837,Z633,Z633⟩,(R u32 (R u27 Z1380 27) 32),(R u121 (R u105 Z2098 105) 121),Z2887⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3941,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1525,(R u48 (R u46 Z2343 46) 48),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3524,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1037,Z4038,Z1037,Z1037⟩,Z1748,Z2674⟩,⟨⟨(R u27 Z486 27),Z3715,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1202,Z4138,Z1202,Z1202⟩,Z1905,Z2802⟩,⟨⟨(R u70 Z676 70),Z3875,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,Z2170,(R u57 Z2927 57)⟩,⟨⟨Z875,Z3961,Z875,Z875⟩,(R u32 Z1544 32),Z2394,Z3337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2442830 ok2442830)
