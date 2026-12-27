import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3490073) (lf 286739) (lf 286739)) (lf 128104984289445) (lf 141300197728441) (lf 122610245099679)) (node (node (lf 117110136316053) (lf 3359063) (lf 117110136316053) (lf 117110136316053)) (lf 12819226791) (lf 1477237857080344584) (lf 128108608643271)) (node (node (lf 4093878299) (lf 117657945423896) (lf 4093878299) (lf 4093878299)) (lf 4362543145) (lf 5839167571) (lf 68726792429613)) (node (node (lf 12013838499) (lf 138552827412566) (lf 12013838499) (lf 12013838499)) (lf 35738221977629) (lf 136354006220952) (lf 1121531562716496056))) (node (node (node (lf 1679517) (lf 3424553) (lf 1679517) (lf 1679517)) (lf 102815948431523) (lf 13356277955) (lf 6778806339)) (node (node (lf 118208171548823) (lf 3375461) (lf 118208171548823) (lf 118208171548823)) (lf 1466419) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 14832607389) (lf 128654135607336) (lf 14832607389) (lf 14832607389)) (lf 106115288703145) (lf 14430134419) (lf 1135037413527748780)) (node (node (lf 10773132750418941878306) (lf 1917034) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100906021021) (lf 122610245066907) (lf 7449862207))) (node (node (node (lf 5570224147) (lf 3473719) (lf 5570224147) (lf 5570224147)) (lf 4094042157) (lf 6778626117) (lf 15772442787)) (node (node (lf 101715094462613) (lf 3285391) (lf 101715094462613) (lf 101715094462613)) (lf 1482805) (lf 14027432133) (lf 128108541542568)) (node (node (lf 14966595743) (lf 116560715481146) (lf 14966595743) (lf 14966595743)) (lf 34638710399003) (lf 990910679573217428) (lf 811059)) (node (lf 1026919682631073957) (lf 4362592315) (lf 6241820749) (lf 3260675))) (node (node (node (lf 46732801122323) (lf 3227973) (lf 46732801122323) (lf 46732801122323)) (lf 1433647) (lf 6912860231) (lf 130307766132933)) (node (node (lf 87421711769747) (lf 3539321) (lf 87421711769747) (lf 87421711769747)) (lf 828761849185206420) (lf 7449862223) (lf 130307900137643)) (node (node (lf 106113677910169) (lf 136352327729216) (lf 106113677910169) (lf 106113677910169)) (lf 855787295844221098) (lf 118211661586583) (lf 25233924152)) (node (lf 126455515504802) (lf 35738356260921) (lf 1135028616763703452) (lf 3162383)))) (node (node (node (node (lf 1335443) (lf 3244315) (lf 1335443) (lf 1335443)) (lf 128104984289417) (lf 141300197630113) (lf 122609909481630)) (node (node (lf 954862087250813074) (lf 3490135) (lf 954862087250813074) (lf 954862087250813074)) (lf 1450033) (lf 12175256455500821782594) (lf 135805324288199)) (node (node (lf 4093878293) (lf 128653061865496) (lf 4093878293) (lf 4093878293)) (lf 8120639529) (lf 6107619411) (lf 139104127639781)) (node (node (lf 15235080355) (lf 1785946) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 51133398278219) (lf 208915598770268))) (node (node (node (lf 647199) (lf 3309867) (lf 647199) (lf 647199)) (lf 129204361715875) (lf 13624729795) (lf 6913024035)) (node (node (lf 117657945956498) (lf 3506533) (lf 117657945956498) (lf 117657945956498)) (lf 3557187603) (lf 5167996997) (lf 8121032807)) (node (node (lf 2214846487) (lf 102266661453876) (lf 2214846487) (lf 2214846487)) (lf 136901614280873) (lf 51132995624981) (lf 7449960527)) (node (node (lf 125905424130211) (lf 2064508) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 999920078253867162) (lf 7382745150))) (node (node (node (lf 10403094675) (lf 3391803) (lf 10403094675) (lf 10403094675)) (lf 7315365933) (lf 117111747289283) (lf 59930162520101)) (node (node (lf 88520954912905) (lf 3391859) (lf 88520954912905) (lf 88520954912905)) (lf 11363464596172608782356) (lf 15906480325) (lf 61030211084387)) (node (node (lf 12819095703) (lf 126456320278586) (lf 12819095703) (lf 12819095703)) (lf 11584825526706189451290) (lf 1761367) (lf 2023635)) (node (lf 56628003282983) (lf 516155) (lf 8389369885) (lf 3482023))) (node (node (node (lf 46732801187861) (lf 3195211) (lf 46732801187861) (lf 46732801187861)) (lf 4228243499) (lf 118211393151171) (lf 1062977070778040516)) (node (node (lf 120409073885339) (lf 3391869) (lf 120409073885339) (lf 120409073885339)) (lf 4228276263) (lf 13893198023) (lf 1071986469458690250)) (node (node (lf 105563922088088) (lf 125358553464916) (lf 105563922088088) (lf 105563922088088)) (lf 855786745484361882) (lf 9076798002144061571270) (lf 141303956299993)) (node (lf 89464347826477860678582308) (lf 35738356162593) (lf 6376087639) (lf 3293455)))) (node (node (node (node (lf 2751668233) (lf 3244321) (lf 2751668233) (lf 2751668233)) (lf 8560118005452542083208) (lf 9445602264933595480224) (lf 193520355475536)) (node (node (lf 1677910035) (lf 3440987) (lf 1677910035) (lf 1677910035)) (lf 97318524526761) (lf 120410282221763) (lf 135805726941383)) (node (node (lf 10537361557) (lf 98967321215016) (lf 10537361557) (lf 10537361557)) (lf 66524816023605) (lf 6107586579) (lf 139104127639725)) (node (node (lf 1351717) (lf 128658162139236) (lf 1351717) (lf 1351717)) (lf 106115557187765) (lf 12765561280206010400794) (lf 141304224653533))) (node (node (node (lf 1695919) (lf 3391797) (lf 1695919) (lf 1695919)) (lf 1053937981860438178) (lf 15235375299) (lf 15504023779)) (node (node (lf 18143619768341) (lf 3424615) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 7315529805) (lf 66527500738601)) (node (node (lf 4228112411) (lf 119858847760436) (lf 4228112411) (lf 4228112411)) (lf 136902151184537) (lf 1531270608053633044) (lf 13503516619794991923246)) (node (lf 99517413531813) (lf 7084401006900703232156) (lf 1810525) (lf 141304157634752))) (node (node (node (lf 12013723795) (lf 3277117) (lf 12013723795) (lf 12013723795)) (lf 15906218155) (lf 116561924366530) (lf 13134568226422340206628)) (node (node (lf 7969714099905612644488) (lf 3539315) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973740197) (lf 5436465227) (lf 61030076801067)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 1540282755446358038) (lf 1728691)) (node (lf 10847144907794660253730) (lf 516127) (lf 139103053766869) (lf 3178761))) (node (node (node (lf 86321931657363) (lf 3162451) (lf 86321931657363) (lf 86321931657363)) (lf 7449600047) (lf 117661570228418) (lf 1062977070777794724)) (node (node (lf 120409073868947) (lf 3506557) (lf 120409073868947) (lf 120409073868947)) (lf 1396146674166186006) (lf 16040714439) (lf 1071985919098699946)) (node (node (lf 2885984291) (lf 136353669906516) (lf 2885984291) (lf 2885984291)) (lf 35738222026781) (lf 9076798002144061472918) (lf 136905775325369)) (node (lf 97318121824421) (lf 11806208975238511067168) (lf 778319) (lf 3195157)))) (node (node (node (node (lf 1376393) (lf 3178789) (lf 1376393) (lf 1376393)) (lf 10994520702001000833058) (lf 4765294659) (lf 193520221159456)) (node (node (lf 5838725143) (lf 3440993) (lf 5838725143) (lf 5838725143)) (lf 97318457409704) (lf 129206509461699) (lf 8781695141208057757862)) (node (node (lf 12684894365) (lf 117659019165736) (lf 12684894365) (lf 12684894365)) (lf 35737953443865) (lf 14295916739) (lf 1135037413930598572)) (node (node (lf 29140078370853) (lf 128658296356966) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665325) (lf 121510733439179) (lf 140754468831452))) (node (node (node (lf 1812111379) (lf 3522869) (lf 1812111379) (lf 1812111379)) (lf 3020251173) (lf 6778560579) (lf 15772475619)) (node (node (lf 10330428896601853558792) (lf 3178861) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12148170899) (lf 14027432139) (lf 128108608659625)) (node (node (lf 6375858207) (lf 1474612) (lf 6375858207) (lf 6375858207)) (lf 1116998273120764056) (lf 121510599237781) (lf 131407344877742)) (node (lf 810742502202319010) (lf 9298010295745849426076) (lf 6241869853) (lf 3187075))) (node (node (node (lf 7748434236364146507923) (lf 3408193) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12684992677) (lf 125358554316997) (lf 128108474425541)) (node (node (lf 7969822190145161560200) (lf 3424633) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447589) (lf 6375989323) (lf 131407546245347)) (node (node (lf 4362346525) (lf 125357211287616) (lf 4362346525) (lf 4362346525)) (lf 105015911276715) (lf 122610110881991) (lf 16577781975)) (node (lf 127005338427555) (lf 105565935583390) (lf 139103053717709) (lf 3244301))) (node (node (node (lf 117108525670547) (lf 3424597) (lf 117108525670547) (lf 117108525670547)) (lf 16040468655) (lf 5436399685) (lf 13208364209916567371846)) (node (node (lf 981886983952621714) (lf 98966247473176) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362543157) (lf 663629) (lf 59930565189677)) (node (node (lf 6644129827) (lf 126458199326806) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 136903762043033) (lf 136904835801273)) (node (lf 128104984289447) (lf 141300197744825) (lf 6376087583) (lf 3211543))))) (node (node (node (node (node (lf 548883) (lf 3522841) (lf 548883) (lf 548883)) (lf 128105521160357) (lf 141300197728433) (lf 122610177982670)) (node (node (lf 117110136348821) (lf 3408215) (lf 117110136348821) (lf 117110136348821)) (lf 16040452263) (lf 1477237857751449608) (lf 135805726957799)) (node (node (lf 2214830101) (lf 119856968712216) (lf 2214830101) (lf 2214830101)) (lf 4362543129) (lf 6107603027) (lf 13429720636300764741676)) (node (node (lf 15235063971) (lf 125358956118106) (lf 15235063971) (lf 15235063971)) (lf 68723839311925) (lf 136354006204568) (lf 1153058409375531192))) (node (node (node (lf 1679533) (lf 3457321) (lf 1679533) (lf 1679533)) (lf 129204227498147) (lf 13624713411) (lf 6778806307)) (node (node (lf 118208171532435) (lf 3391845) (lf 118208171532435) (lf 118208171532435)) (lf 434227) (lf 1053962173398221003) (lf 66527500755045)) (node (node (lf 8117414157133615939732) (lf 1376296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703129) (lf 14698569923) (lf 1957999)) (node (node (lf 10773348923201055662114) (lf 136355146301546) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557138605) (lf 122610245001371) (lf 901214))) (node (node (node (lf 5570256915) (lf 3506487) (lf 5570256915) (lf 5570256915)) (lf 7315267629) (lf 6778691653) (lf 8634112179769926238370)) (node (node (lf 119307280507029) (lf 3309935) (lf 119307280507029) (lf 119307280507029)) (lf 29140480991253) (lf 14832771277) (lf 136355080093864)) (node (node (lf 10671579287) (lf 117660227125306) (lf 10671579287) (lf 10671579287)) (lf 11584834534455804051498) (lf 972894631594852500) (lf 679987)) (node (lf 1368103) (lf 532543) (lf 8389369941) (lf 3350935))) (node (node (node (lf 29139004497941) (lf 3227975) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 6912925767) (lf 130307766132901)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 846776247694688404) (lf 14027448519) (lf 131407411962027)) (node (node (lf 106113677893785) (lf 138551351017536) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844221082) (lf 135804653068487) (lf 206716307046456)) (node (lf 1384489) (lf 35738356260913) (lf 1135028616763637916) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3277083) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 7121298999747529801888) (lf 6376104017)) (node (node (lf 954862087519248530) (lf 3539287) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737416622121) (lf 12175328513094859710530) (lf 135805324288167)) (node (node (lf 6241361941) (lf 1245208) (lf 6241361941) (lf 6241361941)) (lf 8120639513) (lf 5839151171) (lf 130307900350669)) (node (node (lf 12013887651) (lf 136354072559706) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 51133398278171) (lf 208915598770236))) (node (node (node (lf 148439304618014) (lf 3178801) (lf 148439304618014) (lf 148439304618014)) (lf 129205167055019) (lf 14161600707) (lf 7181459523)) (node (node (lf 117658348617879) (lf 3539301) (lf 117658348617879) (lf 117658348617879)) (lf 483379) (lf 7315497035) (lf 66527500754985)) (node (node (lf 4228128799) (lf 105565196386356) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 46734814781461) (lf 7449960495)) (node (node (lf 99517413499043) (lf 138555109113976) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 999920078253801626) (lf 7382745150))) (node (node (node (lf 12013707411) (lf 3440955) (lf 12013707411) (lf 12013707411)) (lf 11879686315) (lf 125907840311491) (lf 59930430971973)) (node (node (lf 119307817394325) (lf 3424627) (lf 119307817394325) (lf 119307817394325)) (lf 11363446580124630417428) (lf 15906611405) (lf 61030211084331)) (node (node (lf 14966579351) (lf 128655343566906) (lf 14966579351) (lf 14966579351)) (lf 11584834533905444192282) (lf 52232641470487) (lf 2023603)) (node (lf 6912548903) (lf 4228341807) (lf 68725718556749) (lf 3514795))) (node (node (node (lf 10182836931263069331474) (lf 3244363) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 7449468971) (lf 127007486173379) (lf 1062977070778040484)) (node (node (lf 102815008776339) (lf 3416479) (lf 102815008776339) (lf 102815008776339)) (lf 4228276247) (lf 14966972619) (lf 1071986469458690218)) (node (node (lf 105563922071704) (lf 126458065109076) (lf 105563922071704) (lf 105563922071704)) (lf 1548349) (lf 8191327264458147414166) (lf 141303956299961)) (node (lf 89464347826474012186542088) (lf 11806208975238779568176) (lf 778331) (lf 3326223)))) (node (node (node (node (lf 145138219417609) (lf 3277089) (lf 145138219417609) (lf 145138219417609)) (lf 8560118009301034123400) (lf 9445602264933327044768) (lf 193520355475488)) (node (node (lf 2080579607) (lf 3318163) (lf 2080579607) (lf 2080579607)) (lf 106114751783085) (lf 129206375243971) (lf 131407143297191)) (node (node (lf 12684861595) (lf 102265856147496) (lf 12684861595) (lf 12684861595)) (lf 31339638497305) (lf 102157552558725185994768402) (lf 139104127590605)) (node (node (lf 29139809902627) (lf 1867876) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187757) (lf 122610379350227) (lf 141304224653501))) (node (node (node (lf 13825851550) (lf 3424565) (lf 13825851550) (lf 13825851550)) (lf 1053944579064430763) (lf 8338874188302428700867) (lf 15772459235)) (node (node (lf 13745439023113) (lf 3457383) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 6241755205) (lf 7047258153)) (node (node (lf 6375596059) (lf 125356405981236) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 1531274456545656852) (lf 131407411994831)) (node (lf 125905692598437) (lf 9298023808194401697964) (lf 6241869909) (lf 17249042624))) (node (node (node (lf 14161207443) (lf 3309885) (lf 14161207443) (lf 14161207443)) (lf 11879686309) (lf 125358017388738) (lf 13134550210374361710628)) (node (node (lf 7969822190145161576596) (lf 3252619) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973740181) (lf 5436465223) (lf 13355938164705535475786)) (node (node (lf 2214846489) (lf 116561118134336) (lf 2214846489) (lf 2214846489)) (lf 103916399648939) (lf 1540278906820018198) (lf 135255098540210)) (node (lf 96218610196643) (lf 106115691405487) (lf 121510733455517) (lf 3227913))) (node (node (node (lf 99516071190675) (lf 3277139) (lf 99516071190675) (lf 99516071190675)) (lf 11879702699) (lf 126457663250626) (lf 1892455)) (node (node (lf 837756402579759250) (lf 3539325) (lf 837756402579759250) (lf 837756402579759250)) (lf 1396149973103722518) (lf 16040845519) (lf 1941613)) (node (node (lf 3422855203) (lf 138552693194836) (lf 3422855203) (lf 3422855203)) (lf 68723839311931) (lf 9076798001593970114710) (lf 141303956185305)) (node (lf 101716168335525) (lf 11806208974138999439392) (lf 778271) (lf 3227925)))) (node (node (node (node (lf 630813) (lf 3227941) (lf 630813) (lf 630813)) (lf 10994736874783114616866) (lf 5033730115) (lf 1859683)) (node (node (lf 10256777031044749778962) (lf 3490145) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 105564995961004) (lf 129207314800843) (lf 9076843046387410583718)) (node (node (lf 14832378013) (lf 119858042454056) (lf 14832378013) (lf 14832378013)) (lf 66524816023593) (lf 14295916691) (lf 1067481769849749676)) (node (node (lf 55528357437477) (lf 1884262) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 121510733439131) (lf 140754468831420))) (node (node (node (lf 3422724115) (lf 3359031) (lf 3422724115) (lf 3422724115)) (lf 4094009387) (lf 46734412128323) (lf 15504007363)) (node (node (lf 10330428900450345598984) (lf 3309933) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550824099) (lf 13758980293) (lf 136904835915945)) (node (node (lf 10805829787) (lf 136351522422836) (lf 10805829787) (lf 10805829787)) (lf 1116994424494424216) (lf 119311307415701) (lf 131407344681134)) (node (lf 1026915284316102818) (lf 9298023808193998979228) (lf 68725718605909) (lf 3195139))) (node (node (node (lf 1220629) (lf 3440961) (lf 1220629) (lf 1220629)) (lf 15906218149) (lf 1630279) (lf 130307497681093)) (node (node (lf 1269787) (lf 3449251) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 7449731147) (lf 131407546245323)) (node (node (lf 4362346521) (lf 126456722931776) (lf 4362346521) (lf 4362346521)) (lf 105015911276699) (lf 135804653084887) (lf 136356019618006)) (node (lf 95668787273890) (lf 105565935485086) (lf 139103053717661) (lf 3260685))) (node (node (node (lf 117110136283283) (lf 3473749) (lf 117110136283283) (lf 117110136283283)) (lf 11745452199) (lf 4765294601) (lf 13208364209916567371814)) (node (node (lf 1286173) (lf 102264782405656) (lf 1286173) (lf 1286173)) (lf 3825639465) (lf 1712334) (lf 68726792478797)) (node (node (lf 87650737709102135901454371) (lf 128657222615126) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860077) (lf 136903762026649) (lf 1153058410315186392)) (node (lf 128105521160359) (lf 141300197744817) (lf 6376054863) (lf 3227927))))) (node (node (node (node (node (lf 548899) (lf 3162395) (lf 548899) (lf 548899)) (lf 128104447385737) (lf 141300197728417) (lf 122610177982622)) (node (node (lf 810733705035423890) (lf 3424599) (lf 810733705035423890) (lf 810733705035423890)) (lf 16040583343) (lf 1477237857751433224) (lf 131407277777095)) (node (node (lf 4093911069) (lf 125354526933016) (lf 4093911069) (lf 4093911069)) (lf 8120705081) (lf 5704933443) (lf 13429788191944845393964)) (node (node (lf 11476983971) (lf 126458467762266) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 1794139) (lf 2072701))) (node (node (node (lf 13691617436) (lf 3522857) (lf 13691617436) (lf 13691617436)) (lf 129205167038635) (lf 14161584323) (lf 7181492323)) (node (node (lf 86871620378770) (lf 3424613) (lf 86871620378770) (lf 86871620378770)) (lf 3959857203) (lf 1679437) (lf 7047274597)) (node (node (lf 1302559) (lf 136350717116456) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 14698569875) (lf 7449960551)) (node (node (lf 95119098552483) (lf 138554169589866) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138589) (lf 120410684874907) (lf 901182))) (node (node (node (lf 82814444134824463330082835) (lf 3522871) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094009381) (lf 55531042086981) (lf 1876069)) (node (node (lf 88520954929289) (lf 3482023) (lf 88520954929289) (lf 88520954929289)) (lf 33538661720085) (lf 15906513101) (lf 136355080077480)) (node (node (lf 12819095707) (lf 119859250413626) (lf 12819095707) (lf 12819095707)) (lf 11584834534455804051482) (lf 990909030104334484) (lf 203416228479026)) (node (lf 2751782947) (lf 4362592303) (lf 6241820701) (lf 3416479))) (node (node (node (lf 46731190542357) (lf 3457353) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 56630687883331) (lf 128108474179749)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163456660) (lf 14966989007) (lf 131407411765419)) (node (node (lf 88521290514584) (lf 117661971955796) (lf 88521290514584) (lf 88521290514584)) (lf 855787295844155546) (lf 122609976533143) (lf 206716307046456)) (node (lf 26940786663461) (lf 35738356260897) (lf 1135028616360984732) (lf 3244303)))) (node (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (lf 8560118009301034123428) (lf 9445602264933595545776) (lf 6376103969)) (node (node (lf 954862087519273109) (lf 3359067) (lf 954862087519273109) (lf 954862087519273109)) (lf 1369121227842879528) (lf 113813212455107) (lf 128108608413863)) (node (node (lf 6241624093) (lf 136349643374616) (lf 6241624093) (lf 6241624093)) (lf 35737953542185) (lf 5839151123) (lf 130307900350637)) (node (node (lf 15235113123) (lf 138553095848026) (lf 15235113123) (lf 15235113123)) (lf 95507501207548606221221916) (lf 12765570287955625001034) (lf 208915598639164))) (node (node (node (lf 1433759) (lf 3309873) (lf 1433759) (lf 1433759)) (lf 129205167022243) (lf 15235342531) (lf 7181459491)) (node (node (lf 117658348609682) (lf 3359079) (lf 117658348609682) (lf 117658348609682)) (lf 417827) (lf 5436448837) (lf 7047274537)) (node (node (lf 6375612447) (lf 116560312827956) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 1531274456545771588) (lf 7449927759)) (node (lf 125905692565667) (lf 139100905971885) (lf 990912328639266970) (lf 141304224751809))) (node (node (node (lf 14161191059) (lf 3522875) (lf 14161191059) (lf 14161191059)) (lf 11611234469) (lf 125908377182403) (lf 59930430971941)) (node (node (lf 119309428007061) (lf 3473779) (lf 119309428007061) (lf 119309428007061)) (lf 11363464594523139899412) (lf 8707854109071898132676) (lf 59930565173323)) (node (node (lf 14966841503) (lf 1523770) (lf 14966841503) (lf 14966841503)) (lf 105016045559987) (lf 47834326425623) (lf 1859795)) (node (lf 6912532515) (lf 4228341791) (lf 68725718556701) (lf 3547567))) (node (node (node (lf 10182981046451145187346) (lf 3260747) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 4228243495) (lf 127008023044291) (lf 1044961022799544484)) (node (node (lf 120407194820755) (lf 3441021) (lf 120407194820755) (lf 120407194820755)) (lf 1396149973103820838) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 1335331) (lf 128657088397396) (lf 1335331) (lf 1335331)) (lf 35738222026805) (lf 9076798002144061571222) (lf 136905775456473)) (node (lf 89464347826477860678582280) (lf 11806208975238779568160) (lf 778327) (lf 3358995)))) (node (node (node (node (lf 11275534473) (lf 3293473) (lf 11275534473) (lf 11275534473)) (lf 8560118009301034107016) (lf 9445602263833815416992) (lf 1585318752055590944)) (node (node (lf 5838675991) (lf 3375457) (lf 5838675991) (lf 5838675991)) (lf 106114751783081) (lf 129207314784459) (lf 9076870068535266394310)) (node (node (lf 14832345243) (lf 105564391079976) (lf 14832345243) (lf 14832345243)) (lf 66524279119913) (lf 14430150867) (lf 139104127590573)) (node (node (lf 55528088969251) (lf 136354743648356) (lf 55528088969251) (lf 55528088969251)) (lf 106115557187741) (lf 122610379350219) (lf 141304224522429))) (node (node (node (lf 1204243) (lf 3473717) (lf 1204243) (lf 1204243)) (lf 1053944579064422562) (lf 1613893) (lf 15369789635)) (node (node (lf 18143619768329) (lf 3539303) (lf 18143619768329) (lf 18143619768329)) (lf 12550840499) (lf 7315497029) (lf 8121032745)) (node (node (lf 4228112407) (lf 126455917625396) (lf 4228112407) (lf 4228112407)) (lf 864792845361676440) (lf 121510330785941) (lf 131407411994799)) (node (lf 125906229469349) (lf 9298023808194401697948) (lf 6241869901) (lf 17249009856))) (node (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (lf 12685025453) (lf 125358554259650) (lf 13134568226422339960868)) (node (node (lf 7969822186296669536392) (lf 3375481) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996995733) (lf 6376005711) (lf 13355938164705535475754)) (node (node (lf 4362346527) (lf 117660629778496) (lf 4362346527) (lf 4362346527)) (lf 103916399648923) (lf 1540282755446259734) (lf 16712130791)) (node (lf 127004935774371) (lf 106115691405471) (lf 139103053766861) (lf 3178765))) (node (node (node (lf 117108257235091) (lf 3375445) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 126458200121538) (lf 61029808365639)) (node (node (lf 981871590655615122) (lf 3383707) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396149972701069334) (lf 8781650092566125297862) (lf 68726792478821)) (node (node (lf 6644080675) (lf 119861129461846) (lf 6644080675) (lf 6644080675)) (lf 33539064504365) (lf 136903762043093) (lf 141303956185273)) (node (lf 128104447402149) (lf 106115691421881) (lf 6376087639) (lf 3277077)))) (node (node (node (node (lf 147339658756124) (lf 3211559) (lf 147339658756124) (lf 147339658756124)) (lf 102816082665643) (lf 5570601027) (lf 6913040483)) (node (node (lf 87421443301523) (lf 3514795) (lf 87421443301523) (lf 87421443301523)) (lf 105564995961000) (lf 129207314768067) (lf 9076870068535266164902)) (node (node (lf 12684861589) (lf 125355600674856) (lf 12684861589) (lf 12684861589)) (lf 66524816023577) (lf 14698602707) (lf 1135037413930401964)) (node (node (lf 55528894308389) (lf 136354877866086) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021045) (lf 121510733373595) (lf 140754468700348))) (node (node (node (lf 5570207763) (lf 3408183) (lf 5570207763) (lf 5570207763)) (lf 7315234859) (lf 55531042021443) (lf 15504007331)) (node (node (lf 10330428900450345582600) (lf 3342701) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12550824083) (lf 14832738507) (lf 136904835899561)) (node (node (lf 10805829783) (lf 138550545711156) (lf 10805829783) (lf 10805829783)) (lf 1116998273120665752) (lf 121510330671253) (lf 131407076245678)) (node (lf 1026919682362613922) (lf 1564735) (lf 68725718605901) (lf 3219847))) (node (node (node (lf 29138736029715) (lf 3522881) (lf 29138736029715) (lf 29138736029715)) (lf 15906349229) (lf 5839052867) (lf 130307497681061)) (node (node (lf 10404224882845128286226) (lf 3473785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163571364) (lf 6375989319) (lf 131407546245291)) (node (node (lf 10625612834976808796184) (lf 128655746220096) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 105015911211163) (lf 135804250415303) (lf 25233924200)) (node (lf 126455112851618) (lf 105015844126878) (lf 1135028616763703500) (lf 3293453))) (node (node (node (lf 99516339658901) (lf 3490133) (lf 99516339658901) (lf 99516339658901)) (lf 12819226795) (lf 7047094341) (lf 13208337187768711561254)) (node (node (lf 2214830107) (lf 105563317338136) (lf 2214830107) (lf 2214830107)) (lf 3825639449) (lf 1712332) (lf 68726792478765)) (node (node (lf 11208532131) (lf 1753174) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 136354006221012) (lf 1153058410315186360)) (node (lf 128104447402121) (lf 141300197744801) (lf 6376054815) (lf 3408153))))) (node (node (node (node (node (lf 141841429446674) (lf 3195163) (lf 141841429446674) (lf 141841429446674)) (lf 128105521225897) (lf 141300197695649) (lf 122610177917086)) (node (node (lf 954848893111279762) (lf 3473751) (lf 954848893111279762) (lf 954848893111279762)) (lf 8781505959783715651750) (lf 1663051) (lf 131407277777063)) (node (node (lf 6241394717) (lf 126454038577176) (lf 6241394717) (lf 6241394717)) (lf 3825541145) (lf 5704933395) (lf 13429788191944442740780)) (node (node (lf 12013854883) (lf 128657491050586) (lf 12013854883) (lf 12013854883)) (lf 68723839311901) (lf 52233044189259) (lf 68726792364093))) (node (node (node (lf 385055) (lf 3195179) (lf 385055) (lf 385055)) (lf 102816082649251) (lf 15235326147) (lf 6913024067)) (node (node (lf 963857191877664914) (lf 3457381) (lf 963857191877664914) (lf 963857191877664914)) (lf 3557187619) (lf 5436448843) (lf 57731273498665)) (node (node (lf 2214846491) (lf 138549740404776) (lf 2214846491) (lf 2214846491)) (lf 101716973658265) (lf 1744981) (lf 61030076833839)) (node (node (lf 99517145063587) (lf 2031736) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 999920078253867210) (lf 770110))) (node (node (node (lf 10134659219) (lf 3359035) (lf 10134659219) (lf 10134659219)) (lf 7315234853) (lf 11953940565911115702338) (lf 59930430972003)) (node (node (lf 119309428007063) (lf 3359091) (lf 119309428007063) (lf 119309428007063)) (lf 11363464596172608782372) (lf 14832738501) (lf 1925227)) (node (node (lf 14966579355) (lf 125356808634426) (lf 14966579355) (lf 14966579355)) (lf 11584834534455803985946) (lf 990910679573102740) (lf 2023651)) (node (lf 56627600613411) (lf 4362592287) (lf 8389369933) (lf 3449251))) (node (node (node (lf 46732801155093) (lf 3162443) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 12027736550504854511682) (lf 130307497435301)) (node (node (lf 120407060603027) (lf 3375485) (lf 120407060603027) (lf 120407060603027)) (lf 4228325399) (lf 16040730831) (lf 129207851638955)) (node (node (lf 105563922088092) (lf 119860995244116) (lf 105563922088092) (lf 105563922088092)) (lf 846779546229620890) (lf 135804653068439) (lf 141303956300009)) (node (lf 22542605918217) (lf 35738356228129) (lf 1826911) (lf 3260687)))) (node (node (node (node (lf 13020446866) (lf 3211553) (lf 13020446866) (lf 13020446866)) (lf 8560081976655523119240) (lf 9445602264933595545760) (lf 6241787937)) (node (node (lf 1237015) (lf 3391835) (lf 1237015) (lf 1237015)) (lf 1369129474381430828) (lf 120410416455883) (lf 127008828350631)) (node (node (lf 10805813403) (lf 138548666662936) (lf 10805813403) (lf 10805813403)) (lf 35737953542169) (lf 6107586627) (lf 139104127639757)) (node (node (lf 8338730055520019054755) (lf 126459138850916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 95509714830349899919622172) (lf 12765570287955625000986) (lf 1711436585126035516))) (node (node (node (lf 1695903) (lf 3375413) (lf 1695903) (lf 1695903)) (lf 837765199746654370) (lf 14161633475) (lf 106993846205060452603936802)) (node (node (lf 1253401) (lf 3408231) (lf 1253401) (lf 1253401)) (lf 417811) (lf 6241787981) (lf 8121032805)) (node (node (lf 2080595991) (lf 117659824472116) (lf 2080595991) (lf 2080595991)) (lf 136902151184553) (lf 1531274456545771540) (lf 7449927727)) (node (lf 125906229436579) (lf 139100905971869) (lf 999919527894007962) (lf 17249042680))) (node (node (node (lf 10403111059) (lf 3178813) (lf 10403111059) (lf 10403111059)) (lf 12684992683) (lf 125908377247941) (lf 13134568226422340206660)) (node (node (lf 6789122479188201341064) (lf 3506547) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363464596172608667668) (lf 1695823) (lf 59930565173291)) (node (node (lf 8191210140627843104918) (lf 136351925076026) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 1540282755446358086) (lf 1859763)) (node (lf 6912598055) (lf 516143) (lf 121510733455565) (lf 3383707))) (node (node (node (lf 10182981059645553156114) (lf 3342667) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 7449468967) (lf 127008023109831) (lf 1062975421309026468)) (node (node (lf 120409073901723) (lf 3473789) (lf 120409073901723) (lf 120409073901723)) (lf 1396149973103820822) (lf 14966972615) (lf 1062978719843958954)) (node (node (lf 2617548835) (lf 1736788) (lf 2617548835) (lf 2617548835)) (lf 35738222026797) (lf 9076770979996205891734) (lf 136905775456441)) (node (lf 89464347826477860678565896) (lf 11806208975238779502624) (lf 6376054815) (lf 3178773)))) (node (node (node (node (lf 1245321) (lf 3522851) (lf 1245321) (lf 1245321)) (lf 1400875) (lf 1597507) (lf 193520355377184)) (node (node (lf 5838659603) (lf 3408225) (lf 5838659603) (lf 5838659603)) (lf 106114751766697) (lf 120410416439491) (lf 9076870068535266394278)) (node (node (lf 10805813397) (lf 116559507521576) (lf 10805813397) (lf 10805813397)) (lf 66524279119897) (lf 14698586323) (lf 1135037413930598604)) (node (node (lf 55528894275619) (lf 138553766936676) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472891) (lf 122610379350171) (lf 139104127525053))) (node (node (node (lf 1543675923) (lf 3506485) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 5704818755) (lf 15369789603)) (node (node (lf 10330428900450345598996) (lf 3391851) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12148170915) (lf 7315628109) (lf 136904835916005)) (node (node (lf 6375596055) (lf 128654940913716) (lf 6375596055) (lf 6375596055)) (lf 1116998273120764072) (lf 121510599237829) (lf 131407344877774)) (node (lf 125906229502117) (lf 9298023808194401632412) (lf 8389369947) (lf 3162371))) (node (node (node (lf 14161240211) (lf 3375425) (lf 14161240211) (lf 14161240211)) (lf 15906250925) (lf 1026937276964839618) (lf 130307766132963)) (node (node (lf 7969822190145161576584) (lf 3408249) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99517816152213) (lf 7449747535) (lf 13355929156955920744490)) (node (node (lf 2214830105) (lf 119859653066816) (lf 2214830105) (lf 2214830105)) (lf 103916399583387) (lf 119311441748167) (lf 16712130775)) (node (lf 127005338443943) (lf 105565935583406) (lf 139103053766813) (lf 3195149))) (node (node (node (lf 99516339626131) (lf 3391829) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 126458200178887) (lf 61029808365607)) (node (node (lf 981886983952629915) (lf 92369177608216) (lf 981886983952629915) (lf 981886983952629915)) (lf 1515577) (lf 663631) (lf 59930565189709)) (node (node (lf 3422871587) (lf 125358687682646) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 119311441764505) (lf 141303956054201)) (node (lf 97318121824393) (lf 141300197744829) (lf 6376087631) (lf 3162391)))) (node (node (node (node (lf 1417373) (lf 3408169) (lf 1417373) (lf 1417373)) (lf 129204361732267) (lf 6644342851) (lf 7181475939)) (node (node (lf 118207768879251) (lf 3309923) (lf 118207768879251) (lf 118207768879251)) (lf 105564995944616) (lf 981897982156300482) (lf 9076870067985174806694)) (node (node (lf 14832345237) (lf 126455112319016) (lf 14832345237) (lf 14832345237)) (lf 66524279021593) (lf 14430134467) (lf 9298226494919463764140)) (node (node (lf 55528894341157) (lf 138553901154406) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021037) (lf 122610245066955) (lf 139104060407996))) (node (node (node (lf 1812127763) (lf 3424567) (lf 1812127763) (lf 1812127763)) (lf 3288703013) (lf 5704884293) (lf 15772442819)) (node (node (lf 88520954929301) (lf 3162479) (lf 88520954929301) (lf 88520954929301)) (lf 837768498751226002) (lf 15906480331) (lf 136355080093924)) (node (node (lf 12819112095) (lf 105565599039546) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 990910679573217476) (lf 811091)) (node (lf 1026919682631049378) (lf 4362592315) (lf 68725718605853) (lf 3227907))) (node (node (node (lf 46730922074131) (lf 3547567) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488486564) (lf 6912794691) (lf 125909316706469)) (node (node (lf 10404368998033204142098) (lf 3506553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163571348) (lf 7449731143) (lf 130307900334251)) (node (node (lf 106113677910173) (lf 1572928) (lf 106113677910173) (lf 106113677910173)) (lf 102816351084699) (lf 119311441649815) (lf 206716307046456)) (node (lf 126455515512999) (lf 1581121) (lf 995415378645057692) (lf 3326221))) (node (node (node (lf 117108525703317) (lf 3539285) (lf 117108525703317) (lf 117108525703317)) (lf 16040452267) (lf 1477237857751449668) (lf 13208364209916567142438)) (node (node (lf 1946378261) (lf 116558433779736) (lf 1946378261) (lf 1946378261)) (lf 8120639541) (lf 1728595) (lf 68726792429645)) (node (node (lf 11476967587) (lf 136353804124246) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 119311374647448) (lf 1153058410315055288)) (node (lf 97318121808009) (lf 106115557171361) (lf 122610245099727) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a2c1b14b9195de1ba25c7c6f30c9d2e360ad86129717019c1654b89839619ea3e7c7cf118e0a8c3a24a5d83961d1433d8a5d119120fe46d883e9163236c4584a4d949a14ba5c3c067163e1d8a5c2c3c10f4d2e0e08186129703222444e88428c870024005864296ff220c47588c89547140423184430a9e27b429648d98ec2184c55188d896fb0dac3c64ac995922da25bdcac711a92de635a8762910321d404a87cf110215425b7cb6f05912dde221852c96eb02542a84b738a0214b25b8c7230cf12dbe563882e96db14940794aeb8d5e2bac5114b6b86521df25b4c5010a5d2d9e575865096cb1d94501865093871d144e1876296c70f043d24b618942169a5afc4a10b5d21761e08a5a8f9b1f3442e4b5d8bda1e8a5adc9c516892d661518b5787860bb24e2c9c511492d56351875c96a71ac43ae4b518882193a5a7c50b0f6d2d3604a83bf05dd2d2e2e1878895db056c5764b498a0a141c4ee4b478c3e1bdc222864e968b1bd43c54b438f461c8c34a47bb91ca1eea4f0c9e100552c9659286d696830a8c1774b3f8e4a2b5a59ec06305912a060338a8096771c9433d4b3986da0fb259bc311054a0db41634b358faa0072599c3bd0f492cc61c18311165f2c743c649c7938e2362596c5011657019c2974b298d5e110c3274b27862e1d82592c26b04312c8e3d283bd06c11ee6524864e8f6f1ee43db4b2188c6153a58fc8df0f9614ba58ec8ed0f8f1f1c46c876096371e243e2c7c511d12c661c1878c962f110c3278b15938e2292589c4430c9e229c2964a7f8a3a29fa588c02b0e621fa444988c290cf238c43343b5884612ec22b43b3876a007c1d94b0f8a2e16a2586c051014921f61d5887c9617131426086689613282424f4b07898e1142582c4c708ad2be657c899296032bf4389871516012c0e318866c960327a40128aff87561e7257ec7990f360ea44f44afb8626004405e4af98d66248a57bc5eb13152bd609e8149082127a62eb89e895e70e9c16f4a618aee2982578c5e715df1c8c3d14aed877e0fb2575ca030eb92ba614b821495cf225c30947c58f8a231646b875c90cb23144324ae58de619a2571c1c30d3d2b861e48a8c95bf1a3c3a94add9486235a56dc25900492b663918ad787861e9256ac61b03861a5a569c32b0efd2b46195877c959f18e434a4acd8af21e02565c6690f2214fa442c8db11092b264f6854e958f23d44404ac587862a32561c8ad11412b062318678953b18cc3a944d589aa2a723f5c2b507220b723e1c02b0f861faa55fc37906892af63a786ea90ef21dc47588969577179c55cc3c30f4d2ade2108472956b03c41b44ab3874e1e72412c7cd10492ac639687a29043236c4104aaf9492288a556c9c510652aae4e288789553187433e4aa78e5e1e92552c28100652a8e3e38898954320c442c4a9f8be2185c54ec4d70f452a6e427838e906323ac41848a391d6228a54cc8df1003227440048578eae286a41dc83b11ea215a54bc7c711b120164718804952b236446d885a952705341ed4a918f4e13843d24a8f8056037c3f1880791ca201a546c5ed0f4d2a2e1de87a695130e741b14a8785b619ba542c5f50f4d2a0e227802495031404298482386e61e323e4c7c9104529fe2ff849b0b5d29f6224853e94f71c540124a798d7629de197877c94eb1cb4539c5f10f4529c640388e50ff129be2f387a294db1e34535c8d714d323ac4744a678aea1e02532c5750efd298e192877c94c314542b74a5f85da275c4174a5d8f8a22ba52dc5eb0f4d29662f3856c94af18042b94a558bce1e9a529ca4f058d294624e85ae90731f3441c4a4d949a21da527c831149b1f1446b876090fb0ea401247cb8f9621f2525c7ad0efd292629888a7914e231443d4a478596291643e889d106d290e475887694830ca43c04a3f93ea20d251ec6250e4a19e251dc5b70f1928e61a188478f9e211a51bc54f09be1e8a51ac6b70ef528ce384879a94631c8c3d54a2f8e461e92431c8d310c528b6312874494571d8c500ca01106128a61528379058d289e15182fb03960b2c33e882f115b23d44564a25898e0092511c4430ca5288630e8650943f113c29d8a1d85c60e8e1d283a30049282625e8a08943714542ba856c943319b433584c908a1283e2788a0e942f08b43784a1583aa1aec34d4a138eaa1d4a508c61f0dea1b4a507c2850065283625f82510049282e25f85ac941312fc3cc4a078ea20d542d44a05843a0d92501c8a3140323ac46b49ff8132025c0e749fd908222ce46288b2839f07340e789cb9396001a4fdc1910cdd27e61b1814d0b5127de07885a893eb1f2445349f3812a0bba4f8c1cb05d927b64f6888093df18e43a949ed8f9e21d24f5c66f0cd21af40dc49e98baa00924f3c3a113a9279637586f104ba278e25f802493c31f8c3dec01d0f7a1f5a3dbc7b7000d277e31f849d0ddd2776003801d0f6e238c3ea49db85da276646a89d791ea20ea4eac7110e1e00924e9c2b507220d8a4e8c3c90f49273e1c1878a939b125c21949cb80561eec47287e293931f8c01549c78f1227163e388ec9387231c47a88d49383109c21186e8937f01ec2a149bd834e0b824ddc0810a8526e64af89b7860a1d824dac9b3136a0c2418281b5122926d617b82dd13670bfc182892a9363269c4d7c9930d46266a4d6c1110049) (ReplayFast.packedGroup 6 0x10ca668c14b01552cee3128b3a99932ed46644ccf828e03ca666cc1519971bd43274cc9957224fa663c61f0c9d33164d086f51325330e30184f30c0e00b40a5873d0d0a15ba660c4f30e7a32fe0168608997b1904302c2b70ea5180e302802f0c0532ee28c863f0ea532e60a580ac996f18ec34a4cb5856e1d4c0c182dc99670b7c17282b7037532c6180830311ed32a631f8c1f8c82003a5f3ca150bc614fa50ac543023e14fa47ac2b90a361d4a467c5cf119d23ae14c825704961baa472c4230892234a466c00905722332471c6c50d2d236e556878a8a9b153417848d38dd2227c390489d82fe2272468c19d1451233e2ca85d3113e0092466c07b11970b8416f82590375231e28b849d092a1654229853e91831274219489f8dd20944378489d849a06e2449c19b1441223e28f8be6911b1d5450a485584e632a200ec855003900ae449802a902b224c40a47db91821f6a3e0c8c10f81001e460800690db230443647bf91a61efa40dc8d310351fee46987fa8fe7234c3f947d391a61f4a434c8e510d1209e47288268fe323943f847df91c61f7a3fbc8e30fed1fb646d87ec911323ac60f487391d6223a424c8eb10911fa647a87e8808b23d4022485f91ea22320bdc85f02f5213642f884c9007217c4014871913a22223a2c8d10e89205e46787448fdb232c3a247e9918e1d123f3c8cd0e8918be44f862e8a2721cc28947df90e2144a0bdc81702f501163f6804480571fa401547db8fce00aa00ec7df00391f663ec801c8f831f6c00e40078f82001a3dfc7bf000d285e3208a16958718745614b138d4a2c4a321c0550c852e1e18b8b8696bf14945af4c8d8c66323253bc6bd14ed2a2615a8a88972f1a9c5cb4a158c7a285262ac24d18a90f663ab83d898b31eb462c4caf864a1faa622c3211889304625d8c10995b1af43c04cab834e06c41184ca984960a6a653c15b061e0fb2652c1210bca328e01183ba9943126c2d34a2d88de1a7a464c8eb119228b264fc49b0c721ccc3744c9d89fe153a64dc2fd13e53266210869a9917322c3b04c978dc216b264ac2c71067236c4194c938eb21d4a648c1b30cd522de47588b6991f07c434b4c79821e103a53cc5ed18cd1f8e3aa8a788faf31f4394802b0fc623943eb8c790dfa1bec00e4c8d8e161ba425d8668991723a446b4c89822a0d8a643c14706c532164ea879a990708941b047e18fc200aa640c251046131fe12382c6888f120c2428419088d31f62e48c7b87161e3263cc78b0f120e2c1c485c7003931de138826f05d931d61e88c738be61e9a031c06307160b22638c10b059131be0bf83608fbb007444987dc98db17d4284854e98d71d441b14c698b6e259a633c2a3012a0bf41788b810aa93196534888298c71d5c2bc877e98c3171c3c447bb8f76001a62fc5e70ae52af655e836090c3234c4304c5d84560d8262dc74316e931661cb879a98af0124088808a98ab05fc0df4c53830e06141b04c5195de1a5a627c5b70f1123a647588e90f1531361268360989717ac5db4c49845a0d822b5c7490ad5311e3ab8780988b06d43f54bdf857a2f7a621c51d0ea5310609d810f02c930fe35e877c987b0dac3c54c3b893210ca61cc50912cd1c661b483610226279238bc71700461c62321c0570c8530de1558c3587920d12619c021003e1c6a618c5170ba21e745878c2f8b4e0974616c1131437282401243d98292053450d43d787b200b41eb4b7b8d52118c3ae8b7b0aa92fe647688990b922fe43c645fd87a217f43d34c2b94020b1a614c5db0bb20092613c02100460ec2612c2e105ba04740434c2392960dcc4ae4b138c3a2c4a610c30105560efc1764c1f91921d1260ec50316ed306e28a85750a8130660a48572982f002c0068bd6885f16a42d5842f0941305630e861f1331304e08985ac8fc3238c3f04c1188461282561c6791586193a5bfc74516fe153a3eac01d0e621f5445fc8e3117d303e15282c6981b14b4453865298172f642a74c0981622da2603c6f50f11154e04a8552980b16643a9487991b621e2601c35f0ea5229646d88a498031c8c4e847ff91b61ffa5ffc6e70b5d2fd61518b1905f22fd25fec7430a5d2fee58e878897f304143094bf78c4a1c945c44bf591da20fc1774bf380f60b7a422c85f10892fc60478b4097df0ef42084bed8dce0da25f5c3c905dd2fa602a80f297cf1d64005846d014a15ca5f2c7230dd52f8e196840a979f23ac5e74be19666102a5efc04f06c52f762318bdb8a9e19e45ecc8b3110d2f5e15f875297ab1c8c3744bd3856a2a725e8c6b70d2d2f3e4748788979b17d455c4bcb8bd62ae25e4c75d15ba14b25e3c2b90ea52f162f587a2978714542b44bc18c6206d435c866c973b2e743374bbf812a0c0c5ba83c3177b2e041774bbb8c3e19425dcc6b90cd11f963f2802a976f1c943d14bb587921e9a44dc89d11352d7e00580f116bd2ece3a8849d13be0d7c2d74895912a184a5d8c3790f192ebe0478058975b1ba43a78362912b2b1c44a4a658eae29925d5c8f310720b1a5d4c73d0dd12e9e15a8362974b020406c49c7938e1d7a5d1c6130f1a29a444b4ba185460b1a5b8c45b16e12e6602d8b98973f01ec1714b9d836a1b0a1f2c3e50c252e6e19b808106792e6621a85428c87190c3a94b97833a2882371c6e306d12e562bc8ad29727)) (q (ReplayFast.packedGroup 6 0x35dc16287a1079a0f2c67b880f02ba019c6aa84d515621ca430885c11ab21f74317c8890a62107c3174d558ec2235c5218d54858b1d843d385f10be61e9446b8831172e21245218193054a35e44248a430332064c0ce82a50b82357c6ac87dd13922224395872f04d618bc20f8343058a14c26bccd7b1af214142968d7f883e22226bcc0070f7e202c3f280df1af135f658089949af309ac1a54d778ec2235c4188b9714861e8c3d285f30be20f2c6aac7e10fca272459a8d5f087635ec3df4cff95fe16146aa8d730bce17cc2f885ed1af225843b088d71afa1e8467f8d771afd33fe41888a3054a0674358852b19fd35fe3b088d710622e5c42482a50f361e641b585b1068a0d0c6bd828a9afb1d8446b883106ea2e5c46f889b14860a943d283cb0fc21f944e4880d166a357c21d8d7b0f7e064c16580671ab705746ad4d7b8a0e0184526443b8a0a10ec2964d798b0a35cc2f985f10bda0f043d282a506da35bc1528d79105e275c42382ef1a0600fc1a24d79854a2e5c16480611a0635e441e4d0385de31dc681809a9af321241a2828b068535d6296861b086a19ba6b9c7a71adb0f044af480f901a203c3f08d5f1acb13543084d55854a1614492891507820db43b087a50f4e235c2f985f1106221245cb82c9068a0d0c030828a95ff248c17d892313a235cc6ba8bb50bce17b43d08afd054a0cfc57f879d06d6303c4178847068a036c2d58a0910f92bfe2d88d650c8a1bcc57f8d6d00ce3554165873f106a27d457c86509adb27a42ea87231ad935d649189d11ae60a945da85e70bda1e846bd8d791aee212c42d8d750f3a0dac6078345106e036c3e585a909fe14744aa83ed0c1a2dda6bac723067e17542eb895f06da35d44f44d7b867e1e6c3cc836b184e175c60783b1106221643918d7512bd35e64198c0f06da257a6b9c19d1aca06745da85e70bda35cc6bbc9930e2a27a4617851d12f935ce19f879b0f32309c2eb83b112be1e6c3cc85d706d61e842f685e70e460cfc6b9883110b235d66538d6c9ae71e6c3cc85d706d61c8c152833f0592019c6b6c90b1ada25f26b8c61f12f52bfe2eb8afe98c70cc46314d6f80ce329c550caa1059135b63ab851d0af215b42b480a1013e03cc2d784e9085212840078d6b93aa35a632082230dd5346e2808550972f0a941bb8a2b80d20b22471c1410821079e35a89271356238c2f685f10be60c545bc88d71062357446a89d711ba219442482a513a21e840f383770fe30b2407f834483cf1c8c4c08831124e26ac18a81e705960bbc1768c77006e070c0e589c9133e1fc43de86310eb21a7c036845b016628aa0f3c723124e26ac18a82ed18ee070c0e581e71392267c3de86310eb21a7c22d8a2b89f2120a471c5ed130217c42f9892713560c545bc88d71062357446a89d711460a944cb819d0d6228ac1bb89d10e461e8468d8b97134a267c31c875905da070c4714d498c661c3433740fd91ae238441888490f9a03f25cbc19d0c3a2e5c3978d489a37187c3958d1a8c2b057430a40fd854a0f041b680fc9acf0c544d34d659602264a515c19d0d6228ac6074655833a1952618cd3d135230c44b74a8f81fe0a2e1358a8e81fb0b241a283eb194e0fb401c80fd051601b43f987e4985f1e743cc8c2f0b51344668385d50bae3442618c33f182717443ce879904ba145c6188c130e121c4c0128113023a16b42a28d6389d63042609c5d10f3a1e6412e85171862304c08e8025141216b40248cce9827097428b85d10a8a132422980250846304a6b0c6270c52272a6afc5c50b821ef26aec31506eb0a941ba4d5b89f21862295c2cb0e7e14ac3294d59832606645a44d57888614ca51fca3f05950d062d98503054a0c4c0338b2b10ea21fc42f88390b1e0d041644d558626291e0338a471655354e28285070f6d35462e08d369a9f140c2d98b769a9b179c04788569a9714443df4d498ca6272425a87bc8e0b1c1400e88bc9a8f2e1448a4d45931a350e2f58bb49a8315d43ab877a9a7f11e43084b99914620c43298b99059534f66988bb49a7718ac2878888838f07240e389ca9a7315dc29f45b58b6a34de27c86109a6b19b4334825b03710dd61ba8d3383320b1a698c5eb13112c263848b091a5f30a43cc4b098e2a18cc3cd8259049e19bc37586ef089a13b45844d2d879233c2695c6330e121e643cd8669098e04842ef4d29801a05f450c4d2780ce16cc2974d2589e211c2691c6310d6e1d5434a4d218a3211342194d1f99ea1d8268ec6310cd1346e32889c90dee1ef268cc3cd0796278268bc3150ec1342e2bd8d0a9a2b1fcc3ec4d139a0e176c2ec8d1193aa21f43cd4d0f877a343667987a69a170cc43bf4d09825200fc07e80dc9a0f1e643ce8d0587562752681c7fb0fc934060ae87c1102533fe1528a43106222241658c0f0c42188c034806106ea1edc59a85c1088a14b267ec61d111133ee406815c99f3201c4e44cf78c262a7c2e089e0862333dc18d8311122133de48a8315125533d618482ff122133ce2f585ed12e933c615582ec99df087c3764ced8b6e262a675c00f085a15ba38cc22d0e3133a604183a505bd339e04a855499cb0c2c18488f699c7051c07a4ce18282059266fc44f0cdd337613f8283031d336e0ec869e99b32ed44a74cd7806213ac66ac6f1113e08ba669c4ef09d6) (q (ReplayFast.packedGroup 6 0x170c6d1486387921fc429383c91b41204e337880f913a1bba26ac6410ea5017e02f8bb4895f0ddc2d64483828e16b20aec15d0fb6204a233c617095e184a20cc6b5002213521bbc1110092021202fc05f134d079e152836d194e0d1407ec84910b1017e02f852701fa079c49340fd924603f418b876111ae237443287c90bd6017c6ae83c90f4a262418b8831167a21242f382a50ba22c3c06d834b068a0db413580110d6a0c5c2f685f10be627243f2802b0f7a218c41684f9051e120c24281ed0832072c233434193aa1e7a07ec05f15f61ebc07e85eb131216c41a085e7161e036c28b85a70bda0cfc67a891911ee1d842bb88d70a7e15044248c37084612ec03f807506d603cc3cf802f13aa12821a0c3151a2e235c41882c511aa275c46e8865109235742f385b1161e036c30585ed0be217cc15283c90f4a0d2c13589c90fca1ef443184b319e2340c35a847f0396000c23342c5854a31c207ec5eb131217b42f382a50a2e03f4493890f13020c5468b857711aa275c1e48cf105de072c047899f0eb215b207ec5e70ba22c3c06d8923062a345c46b88df113621246ae85f10be6149c15280fd07921e941a2834b06ee09ac4e487db0f7a204c6ad428b854a0b241a2834300c204cc145405f858a34c4491880f12de1e9c1a08daf131617142e0805e901f25bc40789a6858b2cdc1628bb48c5f1c243cf405f80ce0c4c3d383cb079a1e8c1528b271aba235c5218831059606740c9805f0fba2ac43948d590c5d31c61bb8c70858b16c415285e70bda0b144928917123214742d480db0be217cc1e487a51b62212c54b8d1e9b630d2c1a2823b04d6357c4e44c31896e1ef259bcbb5054a17cc2f885ed058a249448b8cf50ec20f244e88d7b11ae2354521883113ae340c6788c7700ce2cac4e482cb02de20da162cb3712de16144d385f10be6017c1e582c4966f25bc2c289a707920c5468b88d710622cdc6184daf8f4e0f2c1e689a7164e017c46f889b1ac936b6384866e967b0a941bb8b3c99ff0a9467f42c580ce0c4c1528b2711ae20c416282ca9b0b160c2b6405f80ce0c4c1528b271aba235c52188310596064c02f480f8f4e0f041e583cd1aba36b468b88df1136203a618c315186236126d6c3150ec228045cb4d5d862a35726d5c37b0f1608f41a144d589aa137c24148938e02224a5f5c2ab17d536a61e08cfa95f72bec49c4da78f4e0f2c1e6878d0f1218446b2837b0962278269ec6ab0396276e4ed875e99f70dcc0ad83ec98d3170c6344afb95f634f2081cd650c261f840818cfa894f28e402e84a69b4b14542a144a78bd6359430889c90f7a1eec253850f0b192bde2e18bb111da2a5c3b08af70f4d368e58e8bb0825f04bc01f80de9b231874353865295f736442c28afb0792368c48b85171b4a1e9c17b85ed123233d453289249b4b1e9c3f882a506f217cc2f88da511da239c419884705920d141a187a500720a2a6d2c5ed123217c42f985e70fe20a941bc8bb10f1616c42e3860b1afa1d8449287570aea306c6a0853f1786016c350843508b60b2441a886508fd35f615288d71062212460783430f4a091c6be4da385f61fc46d048bb91761fc615283790fe136862c282a506f2368447688e71066211c16483450f4e00e42f980df10121fcc468806c9b4322ec3d347f198fa23b44738833108e1fc251ccc7d155a018a468c5f10be60a941bc88bb11da239c419884705920d141a187a500ba0a2a45dc5f10be60de45d8878b0b8e28e43de87dd139222ec3d282a506f21cac13583430e06212c41988d094730a9451c4d159a2a01b26cfc8f11136184a69bc5c71a6d367601b850d0aa134063de8d011391366e2ba857b120134062f88d6509aa171c68086169b331b3c10d4d97889a14fa6cac80b01bd144e00080050a2535765278d5c9b2717c426a815d0c2d364657d83c91b2128e61ba823d147220ba368c6d1043536462e18bb111ce1e9c2f885f30f4a0de41528847068609ac1a288ed106621e42c28d8d0fb6272440580df00d20b342978171106d363e2f885f30b862ec44768a971b1e347c4924d8f8b0a170c5d888ed106621e415283791392201c6c680df00d20b342978193106d363628380610a5d362e45987e68bf717ec2a84a378bf628da6c4c5fb156135962f88d6495f72bec49c443b8eaa1a7a032c79d0f361c544f4405f8fc227246af805f106e293202fc06500be2cd421d87ba9b07188c31087ba95ff17b468d4afb95fe26a241bc5050a0e1eea307c83710021f2c41a886513ea019c00884431b062bec30784849b0f10d43364d798c6619aa6bbc6311a4611b450c4d6f830a08ba6b3c83d05de1e9c52cc08f14b12cde1628b3698631d8446b883106ea2e5c46f889b03260b146bb83cd07961e844074aff98622bfc69e4cff86da35ba67bc7e91142194257fcaff19ee33fc67a892499ff33dc57f8d6699ef2bfc1528cff07be248c6bc89a70ec2235c46f883111362e5c1ba82cb00ce36141e683cb101e17c46c3480f901e057467b4d85854a1d8446b88310596019c1ba8b9711be226c46e87c90f4a1e9c2f985f11b0a361e3f089c9101a2cd46af8d5a9b0b099c13786b503d1360e22186b30a5a1cfc5114d8184ce09bc0f44d7d84d627826bcc3df054a16140ce8193033235f43b088d711be290c418889b172e) (ReplayFast.packedGroup 6 0x3ca747c23504bd3a36126822e9d17110c5e44e89874e046c3ce4e878bea1e8a742c11b02c93a0e08a80f498570bfc1518c2b0ebd3a0616f82e3065206ea73fc7590d3d07260e48d810cf506560cd819513b939f60cb82a7059502de04a80b695bb2b742984a4580ce2912705c6390e6a382a73dc7011cf30e143c54a49958e39aa522c6b3088629245224e778c0215b273ac5090bea2c82739ccf30f4539c63d7840e948b067452287411445188621c86210ca539be0ad80b69cdb0f1c4f04e6b8a1217a42a84e698b862dca733c7ad0ef939962d3812d89e61ba2095c12b025a1e9a731ca6910b136b63198dac855f0abc28388889cc305bc1764e1f9c3e0b8a6fac4431bea2ca272fc0951a3539761ce82e29cb716ec3c64e598a0616ec297437f86fe0b1c11fc23f07d5395e2e18bb09b4b15dc6d24e5589ba19e2729c28507b50796419883f0f9a0b1c17681e51ca30e0c1f54a2b870228aa54ac761152a0fb259cc2f9077e2ce2727c0d51c9b0364725c13d0159392635d87809c8f17a45ba4b2d8706019c2e182c9106623b458c48818a062cb42fa88808c1f019c3074e45910629a4439878d06d638ba721c1cb18cf118c6334a45833a1acc5224e4183b61a7a71fc7290fc104de1e882ef026e1e9a71ec6ff0caa38ee25987889c7300e406e4e3787a2024c1774e358c6619ba719c5d11c63145c2a24e2f8bd61e9c2c783bd01b60d8a428c38f0f822142716c61d16fd38ae17083f505c52cde17f8b369c53106c2444e27908a0bc2712c0990aa1388e3e08851071938863f488d49c3f0dac6454e1d874e0b8a70dc39106c129763128a5c9c3309e414c4c73879a31ca6bec3171af9385e1f8810507d538560cb883686a70d4c1174e1383ae0a541434e1186f2322a707c7c50f1538361e78c770f49382e11586ea9c13179c6644b658d622d925f2cbe50f492d9618a819d0c3e2d92703c14d028e0d92702c149019d380e2f38bb49033354c40c81a09c0302840b34dff8c42188c3db460f833a183c1654dfd8422085413a829a948b110c51182cb0e7e29126fdc5791bf30ccc3bf4df7805e11ca6fac73f0a61236e46d82c896df14040338b6f16e937ce06c80d5027a059a43bc8770c2537c6238869e887b111421e89dc9bdf1fa44734ded8c4a2f6a6f5c73319a937a627585ac9bcf05040b34de58bda33225ddc19f1775378e386870b004937860e5862705e22f6604b87be8e3f020416f45538042007c38f43e997b219f20f6c1cb012a118c35680110aa6221c44587c9100621140f680bb07d20bca6efc3ad075e0092512c79b0f320eb41d78a249bbb1e6c3cc866b02422b6a6edcc130ba21e743cc839f0742376626480249a4f140c6934dd781d216b26eac8891079374e3a5836306d2093c1dd4dd186c6093c1b44dcf974e0d9c13e8c809b9b06d43354dcb8e820b1a3f3c7e70c9d37260da8dc78e1a1c2c16e82e11b8b04740124dc387123706380878a9b7f188c15388889b7b275c3f482ef05da189c0488093039d36ee19187ea9b73050c0524db78c7636d631e800e9b670bbc13682f09b63017415482c89b5f15042a18121150533563a78cd49b4717dc5584da18ade13bc55b4d9b89e22ada6ccc5f70f45363e281858e9afb019c5938a0194020b226bbc1710472086a6b5c1750345356e4258d5a9abb095414c4d5b86861b2c3d24d5991ce217c2c6484d909a23ca6a3c7cb102d35162108452946b1d5451a4a7b8e4a1e92522ca450a611f9e4fa87e684c71c4c53d41ef83de07ac131828e9a3f19e439f854e9a2f0c646d44cff8b920df43c64ca791322fe469b8b349813221443c8c091a3531c637e878a816b02d40f64b978a7e2bee2118af78976114a556c5a914e30ddc2a2405f80be24e222ec5030a59079e22e81e6947300dc04d49278aee1502468c5170ba21502022c135008905e60bc8d98917720cc164405f80be248a3f8c4510cdd0dd655682c88517145428b8cf283cf142c2a7405f80be2ed42f685f30bd60de415281e707920bec45d87f111da239c419883f108e0b2417783450072026c538812e83cf0a941898a390bd60f24468405f80be0a9457d8375124e1eb448a83c106da079c48b8af70bd617c42f6891b12321d5c28e8c4711ee15e417c8d67106221245cb828b0f49311e1878cfe95ef1eb46a3437580be2bec0f383751351218e2bc8c46894f14042a743758f5a0dd42538585054a25bc4af890b07820db418687a7151a1e94548897d0eae14742bc8d67106221245cb828a894f0c4c25347b183221adc6bb44a792de257c1e08cfe83cf079c6a28afb00be1eb41ba44838bd633221bac98910ba257a0f3c9a907921e9402f833f0e46079c28b85d10f4e2a342f38d9b0b4e2c3c2a0853f0976108c1bb807f00ea26b4079802f001e35ac60841e78ba22bec02f87ad015e079c3d38a8d0bce0dd44aa41e78ba2079c3d380db0bce2c3a1bacc1b06ee2c3a0c9c4e90941040e24185a680bf2bec02f87850f6231c449282fb06f20a9408183c912e22bdc2e18bb111ce211c1a283430f4a329c3d34103924a0f7c1bc82a510c6262c67685eb14b62ec41e683cb11da239c478883310be226c51482c906ea064c2538102994f09ac6c74c7199ea017c59ec3c90f4e2a442f987610fe20de446b8a6917621e2c2e38d7c966f)))) (q (q (ReplayFast.packedGroup 6 0x5147414ff78a0a141c0e74ff58d46067c5108249058d3fce30e86a30c9d3fc62e985cf00493fbe040811902361c7c3a885409e03187c7804fed84b206fa7f5c021010d3fa608980f49fcf18d431b800e9fcb377c3cd8fe384b60b8a7f0cc290e393f7e3a68fdd8992132c2a24fdb836a373433684c91d953f661e1895e9faf096409083b69fab097412d82e49fa701f41918cb2970f1d7446f889b11ae29a42f685010b862d7463e8613170e35943d3812b04e205727e8c5c3180d321e4ea86ea95370e841cf8351004a27a424a85aa915704547ca482587c615b428a8521010d0f8e02380a48483053464341c985f6072c353861d033a194c45088ab115a275c41288391e7219f417682f1039207a416382cb09be04d412083e302121f8454d4fcf8e961d3c34d8cb71f9b0a0c0ed4fcb8b9e16b27e4c6ef0dd209fc1174fc78dd21bb43208fc584fa08ba7e1cddf19093ade75b87989f83047c16f4d118f5a3442724c7551c913efe0e586ad0cf93ef62748429093d3eee3aa86bb0d2d3ee615e8fb78576003a7dac6a30b66140c7454f9582863e527d8c14d1f613ece357844308fd3ec60a285a89f5f03a41b34e398b2216340998e389387187c4e14fad8146003a7d5c14900b12ef61e482ab17790bd61e482ab05e9027604e800e9f53017c4944fa783aa08427d2c0a301da0162561c72515853e8e42f87a70f46163413884db1621332e30f8cca9f43118c3528ac29f3f0aac4944f9d897a12826f7c5011bde1e227cdc947033a244a7ccc5af0b4e04540794f97803e17927cac04f01e53e4e1818da89f230ed42d785a7022a3e3e26385e49e27056c43b8b2a9cdf019c1878e6e9dbf04741dd4de5850600ca571c2ab15c533ae0f1805e962f1a9458b460f8626183a666c3df1bc92eee31f8ede96df0c0c789473985462dba39bc6c719991ace37c8bba8d3b1d1c67546998d3a1a622f0c73700621ce22eec5dd00421782307c6b30c1d07b618081ec9e5f0b0402f4bdd8d522f7276fc48d1dbd2dbe17e8b6e91cb109c4724b2d861e2cb266bc4f319ad33ae3a68cea91271a9c4494cdb8c7a336a769c6411da505e611e81789a4318d46904d6f84f635ba776c4e91e5d196e32d8eec86a7062c1a94e8d82fe3a326dcc04f1b713e3603a80589f17170c536ca6d0ec93e260dc866e9f0f0e5c3ce4f85801206bc6124ba185f22e827c1c4250a2a11427c0c2bb0ea53dfe3d687989efb14742d34d1999fe34627bdc5eb0b6e18427bcc00901093dde2e18bfa91b70de446d4f7580ce0bf41644b8b85fa2e2a7b9c1e104253dc62f38a8a9edf02047b6c32705c13dae04085809ed30de43c54f67836a3d9619082dc9ec7306c02388569ec30f0c74f4f5f830e076a713c54d16e922d671388b49ebb1adc3aa8780962f187458b4f5b82fe06ea7acc39d0f3d3d5e02d82e49eab08b437543f381020b8a146c3ed07e609941464f5385460bc27a8c62302de19427a7c5450a8e14542c04f4d8e5e1e941368f389b830dec6e04f4b9146193a7a4c5470a8214642294a3f85f628fa64dc2a319353d1e00580849e8b318c0524bcf8bda14042e18bcf0a9d0b3e41882ce9e87090c12483f29e8312dc25886189e7f09041464f3d8be63cee1e387a69e73187433d4f378dea187c5a286511e6b0dac0c882dc9e671db429f4f31842a084c0be81be9e5f10a42394f2d8a421d4a795c10707d9239622688e4979f2f3c4414f298a022f22793c3870b9b17343c64f258b9610fc29642038cd219bc10186c29e471adc3be4f21877a28ba78fc5230ea53c765638a3693ef14944fb4f1b835e0b8a78cc3c5154d2aae5558e589df73bec46b4f1786e61e2a78ac08705c53c4e1e189f29e2312742d34f0f845e1bc2786c4250ea53c2e0a986129e1310b42394f0784860faa782c75d1406194a781c0f106cd3c0637a86509dff1bfc3c44efd8b7a1e2277dca691df316ec3c44ef78a022f7277ac6070ad93bce21384569de303c42d64b178b862c5a777c42708a53bb62138e969dd7222441e89f29dd3314c0ed405380a601443a94d978a32365a572c43515ca1e2234ec7470d393b9e3dd8ee58bfa2722771c0d701b2011c0564ee18102150276fc70b08961ba427884329dbb1ae43904edb873a3b6615a83608a9b1d0c2a64af793822bda76bc11f160e3b5600580869da708b43774ecb85c20b7408e8eca9da30ad416e8ecf87320e6c0124ecd856e18dc17082dd0cd619b408e84c91d9709740124ec98d762902763c74b06c60da4090824f0049347e4568ac71a3d3b1614283dd005e1cea75fc5151d7d3b0e31b866e9d83149430080ed0b513afe2ba853e9a97132c09080248a1f143c6a54ebd856a1c7a75dc10f01e93ae61cf879a9d6f27541d7879c9d6b151433382e29d67075c34b4b518dfe2d42758cd370c22184c27b810513c13abe0a580a49d5b2c743c68a958c1a2a52755c2b71d530ae40074ea78f4a2a44095826713913a9615c86390e960adc00782b519aa12fc21184290d3e076c5e087209d47007445e870295c70f244e882ed0e462b8a750c07b010603d26f4c5171bd22c3a436c48b10da202a716c2a31c593a7e15182f905d93a760ac85c50c253a6e08e80849d33048408a83649d2f13242294e219c421d7274ac4bb093d0d4e12783529d270f0c3d44e918226) (q (ReplayFast.packedGroup 6 0x44861d18b9f85722e7a88fc78d223b170c4b751138ae615a42bc8db8a19f444c1ee80311822427481790cea23712ec2118450a233253c49d82a50689445e03b8058a22b434c4a18b7511f5444e0178c1121d14446797894ca21f1d4c2d485a700aa4436211800ea2170cbc3604f9b9f3624a2884c94d11b624e2883c42108e1441619382de9c831aec3aa8e40a20726cc17c8960a1ff1d9c3a950e580924392426c2a31099439e662878aa14f008401183b6a13b427485390fb0066439c87f51018c6e199487b50ffa13a429c28b8c11219d390e4cd89231216390c4be50fd8ab211c287dc14d028a2c3a87cccc51351439e32090eea14f427400690e7214e18dc33290f7006603bc0a685ab1822125422850f785760a0487ac227031d43ce4ee875ea1cf427487350f1a1721e9a6bec94f128235f447d50ef850a09f437550eda19643ae4928ceb129d439e006845508a218dc33280210976439c874c14d028a16aa873c00900662a94079827d0b5a1d440c750e5822203ca84ec02f213a438e01883dca1c31af486fc05f1299437602f8950957f0a9455f4add95ba1d7286dc0d501ae045c045467b8c4a19ea86cc94d12be24e4623890aa1af25bc280897c950325bc49c8a811215435643e879ea1a7250c2808940a1a3170c4b450cf9ee2169a866c99112ee263c2318a3ca19733d43af50c986461c7a4cec9a314f62672863c7a5218b2644392898ea15b1d744ce50a9933e26744b5893512f20f845c3509d857600c4854909d1bd2145c1ae90b7215a18dc33290af8d7a42ba856c2bb2152427428b90b71bd20d443cf8435215a17fc2758ed30d422b0e56189a8a1870ca480f50c186520b72561ccc5133626844c9897d21662b0a856d09d0a2e003485685a683930a8c0e450bf8bda260285ec5ed12ed42ee2f68978a17317b44be50b78c7a284a84ed0a71ee242726f6c97d1336268485987251bd942d64cd8bb7134142ce231899a982b30544c88625131d42c64c8898f17ee2472857c1df031d42a615d802f215218dc33290af1bd2145c227835d06a203a43a9818f004a1a2c849825f052e1b0a857cf712152427685786650c6e0aec0068451213a12ec76985ab0bc20d74343818ea15f003428e85a7091e1142854c00d215242b62478452a15717b44bf4b659342248c4c989a716ca24e2854d0a71bd20d7415d84351da61a8435f86c50c7a07540c781912141429e0068454a14b1e7c3cc83970f69428e16e82e3064e021a850c9a11326269c84fc61f1e09427633286370576003422884bb098216ac27a835d08ea1a340c7509b856a0dda84cc7590add425e53785a69b7b03a408e83669ac336f43f483cf1ac1425607780329f5f3b3c7d7509385020f6a848c143009e02b2847c9d112a142362e98c1a8fcf187c3f3508b8042008c1dc508981b232b400c5087833a0c340f55085857a0da2788c5231e21420e0da832105c942063a686310ade15b42778f089cbb0ad472e4e27910620f4713507f8a2e37a460885ac949f151402d8a4f059141f62e8851700ca1e643848263022604746f485ad1822151283dcb730a5a140c4ba43e5804a0e8c1f24fa7834e3e9a83cceab0ea541de3a782e0a0a718c40ea9052a0eb18c434a869f0d72076a839c521014615ca838c6310d7241be0d48a18a0db0ae415b9054a0d740242bb8ee0a0d315dc83280810a82131c6148ddf20cf06c4172506581023692831c69f0d3218c436250618c621ae434b505f8502076a82ec09f00b121361bc8f69109a0d1282dc543142a021282cc2950415415e0c68c80a0ab11b400750538d721a6a828c46d0d3d413e43b852ea09b1cd43998032a097206c3ec5049893a3f22823c46f00654086265802490b30dcc67d902110b1411608f808695330c7c0088765153202e2821ce970a8941061298298a07f06bc170503d836e3b2c337503b803215f406a5039830e060410750378b5a169c0a38608a06b14045bf4e3f89961eb471f8411081a046c198802504a231041b24e3f8996095c0128e9904e60a625eec32f081a103c14b811b004915c63958e3e87cf1c943128bdc87cb01f416f43e18bda170c1f3878d07c21d8446f889b07ca2a321f0c3e115190f9e2e185ed11da23c454b889b0ec22a341f386128ad715ac2b845918b7616426eccc1b1d7e04746ec4e519ca216a2819c517161e39462d380e9092a0092618c3c30cee1e92121c38310b623b472883ed139e2c641218ea7020e30c2818c6f1113e35ba817c523205b1494007502b8eae15d45e15029873e320a4eec30b060a23f2159c24f04650ac61a5834705620acc1be837b13b9409e1d3874b05ba1e6c812cab304b6132c38d50238f5a344a810ca691475407e0d382dc845308a4019501d877a296a80dc2ff125d40663a881ab075a0b8a66fd019075a0ebc66f50198ea20b8c809853504c61e7a80bc367028a03d280ac5b71c5d404e3a8808305c540461ca83930049403e3cf900d87420e7c012500b8f3a1e641d08262a01314544be4cdf8e9a00941318cdea00f1d3450b86eb13ce097425f8720a00b33cc55c500385ba2e6c1714d258d2e349434d50018f4a2a445884f0784923c1a11fc245047d3ffe11083609ffb0d747e2491f923e2474355898e923f1a8c358891e9ff716cc4c54ff98492388a741c36706c2) (ReplayFast.packedGroup 6 0x44bc8ddc5e7234d115e8c48456a3730c8417051b781e608a427985aaa36b46cc24a91990dd6087c8c951b38dd209fc3774cd993a2251a22bccd908ae1afa8d8cbb5129146be4d9875ea35b087c8d4800ea3571bb4018822ea353074c0c751a592720bfc1645145805a1cf48c64b05805a1cf222bcc9f0c72115c57d845322fa1ba47e58735028e00ca22bc639193e2c1422b83b500461bbc08182291f9144c687c91a499b3451421a845519b244c28c1c1b105b933662f389a90d4233648c1875ca34f2ed44a65103a20624e28c1c8d723061e9a8d2c9a7118a1d7446b88a31352193c86851a389da3042665c8ed114a332a8d0c3c3127d467e1bc8348a33b15bc8cdc047001d466632082290dd5465e32082230ddd463607180ed231a00928cacb5d12a9464e012919180f2003a8c7c5a7230a16b28c6cd69001d462e87282e29f3f0a8c7cf51898a2e11528c3c94921762e144ad5185828e43928c1c8a3199546061e4895099970f246654e4b81b2233472580d493b325444d58981121e0aac1e4875d19ca27644f94ccb9996251a8bfc94f15c225fa665cccb129545f657d8453098e169a666c963199a26028bdc9510782258a8aec94b078225728a7c5d11609451e1d190c9184731042084af79f1625b2240d14f0f1a301c61140c5877a1204062914722ba2bdc8a4c6b722771e94896c99b0e4a268257bc481228e4574291913d084e1084211800d018a2bdc2d883bd086a1a8489d85d121f245ec019912d0eaa39043a984f3229145ee87c83bd0d420a14140843b225945e619282dea28f2bdc26380c509020ef48a386590cca1fc428b8fb90ea61d5c8785165a2ea40aa8a4c35b0b5d3e3615a9148818b120457b83bd018a148c2118f8d0cca45e44f4839f00ca1ed41fd825f06ba4592540ca8112f945e67c68af7098e120406284230a4611341de85e501d2459652a85ae9f1b0314213842115ee0ef489d85370d7e3e34878515d884e108c29186ef21de27041ae85af22670534899510192de25f479489a69f1b148c8b28df78eb215a25f8c64f13ea23bc4d48c071341159e1ad87528ac70bfc499434d844a1bba062c48115ee131c1de86a11a7a457428b853d0ba23fc48bc87af228e196433286b91f8e43ec87885671bee0f541c9829704be0d341ae82210ea6158c0f080c517e22672062c41504163a140628f8d001d2fc617b875f11aa1e9c4eb85e712722fc42b545678cca19642408af7098e00c413b9101001e0d34078805916be159c3a95179a2ba145c24083bd228e1964361917321e145de2f6897aa2eb17fc019513d829a44f28b9c75922573ee43a94d719ae225da2b1ceed0ac616ba6fbd12b1bee0f6a8b8cdb90ad5452615d81bca2871d3c3209150a2570f6c0a4814d0ad543ee15a90fa9f8f43bc11286eb0dde38ae24d873c869b0d641a6825e89032bdc26391490cb219948a190ef1f8e34f424086b70d7a1fc400c85170a7a0f5c1ee8149027e0f6471580d100be319e48989291292250c47d81cb0bda319a7e3c00d22563f1a240caf70902145c5834481a286452432c90ef090205341ee516f8b2a1ba4876c4f30e7934f629b8b068903450c8a4865921de199457b83bd086a1a84583853d0a6e0f5c87183dd029204fc71584810d7211cc2b590f08903006402f90ed01a2253c489892911ba339447d82a310ca34f40088481151a252422d9099128538ae8b3874b1c5545b65ae8942a2d70b7417282b9010d3f1e2918fc6a2d30c2469e51678ea632f47544fc7801612747e34b018f5a2c028b2c14d0eb217fc5528033050a1a7a8a1cf7122852ec65d8894ca2872bdc8a1800b0a46108c7e34bb1976224e28b1c11f02420b8a8a1d14915ee457429b85d30a2e0ef48b190e308e6450c87850e3805e438a8b1c53d0cca131c35c83d721be44847159161856e003a8afc3a3210545765838af6a2b743ac02f91599282434c5e45157831e003a8aac9411e5e24b28a9c37906e624aa8a8c059001d453e4a3882312b145361d182dea2970e8c17251499ee22bdc263913b0a2e2bec229800b1f8d44b689689a8a28f2bdc8a2c4c708a5450e8a0856b1822052487151418ad63e542d748c5934e231489fd0f921d13f1e7e385aea27b00bc0a28c110b5d44ee57b9139898e116289bc7ad18c52f5e6ef8bd6a26b25a47948994a25b30543c488ed114a193c86350e994d242763c489a89f8f04540a280f295ef0ef484e8af721d23f1c2268a55219f27dc0074fc79ee2433c57b911b1f8d43ee76782e2a1d33dc48988af7219e42741da90e91de23f1c87d912d226713cc019512d8dd21bb43a6835d0b5943ee14289c1001d3f1e2d385ab0e9a0d743774af795ee3f1c84e90fb219e19647b890ef077a2c3c65080f3003e3f145f24fc7a19e2bdc32c90ef213a3f1c895c14d19ae00ca7e3d0cf15ee196484e8f111de532862928ca100653bce88d912d08a12bde895909d219e3bcc87d91311f8e002c01984f315ed3f1e84e90cf1de643ec28b8afb0b5a03cc010801f1dde3f2257bcaf71f8e114a898c517225f2bec2d3512ba19e0a1457b912a9de70ed4874912b006640bc2d38cd709e63bcc7e3c0231f8d44b60118fc8a2570a146778fc6a19f427486783bd14aa44a64fb9125224f148c007512593ee44342d35123806613ac778c5251de1))) (q (ReplayFast.packedGroup 6 0x33362e189a896fb170c4cf4af585c60b74195808686231d442d6810317d105a60b483110ba22c1a22bc5e721690c464d3845715ea05a4583853d0d72131c332865906222df486f43118d7216c435083110a2e16c43508ccd1a7b1d6483c4ccd999a1d7446b8a6915ed2df6890916114392bd64d381691a7a131c2d884570cca196406286a1160e1b0c2e9853d1fe21ebc7be8b7d052e2bd41b589a90d421f163e2878c95eb081c206832d02ca33840178af508e615aa5becb7d0eba235c5348ef713512df675582e31eda093c8798a9720c623b43758b7d0e46423a7bec75d23d6235c8af8a69176226a2188c3110ebe235c5348ef721b930860e58c209def1e348a98929163224fa57bc94d1046257a0b4c45702d21e643cf8af70d721ed41d390de95ef2bdc83143e792aa0f9c4ad4d7d8a3a425a5f2c55b0ea52bde57b8c9f08ae1ae40b487990f3e0dac32c87b521aa0e9c1d483ab080212ec2278fc90dd21bbc8e0805f0012062c3418f9f11c624a40458c43207635f257bc45702d219648db844f229d085e10b8be487cf17b41f349a395ee42b43ae89a312e225fc39286251ded2bde46b8a430f461b94392899f12f239a44b546e5934a25ec734896c87670ecc392899f1f1625aa1d9caf713490ce63d187a722ba1c948454169876605a422b80c50dca3df419c91d721bd26d62778472904b0f244a643398f5e2094227851d074626d4103833920fd26d641286650cb21b0c3ac844f224214742a4906b014a469c2f3910f143e15b2412c6650cb2476c36189a70eb226d428e854920d60cf466485e7221e400c170811d0a7620927bec6e52376446c7be51db8d724766896918d93a246843d249b5936a4372372c6e523ae47ac332865921be46ec28b910f089e2874872907ea21f1d2c15b910e8dcb475c2288021223647ac33284350d42269c8c6875d11ae29a48d385e70b5643945f482e305c20dac37251d78d72418a8dac94b1e5e24da8cac04f001d46368aa90dd0b86456a8b6d0bb2361295e28e8a56a28b25442e18940a11725241e0895a876705a40178c1108ae03141d985170205418e8968ef393a22532471c14b11c50ece0178c1107661ae40818a61a25a14745ae897c91c7050c2d543b3805e304422888e30765276646a8ac7176a4452471c6a102061ebc0168023053214744d3875d11ae29a447185ab0bce05043d3841123020dac88f48e38f5e00b4011829902761044209836b21161b96191911f13b10ece081851d23d508be8ca8b6322d905a622b86650cb2031435083b302d21ae464f822f0a2e113c37288e31de61d4c3ac86830c1246645308b0e9de71ae464f86e50a2e1d2c75686eb233200cc13d8a61236a418c58790fd0a813ab639a80329ce332f40074a61a38a00948f4803291c71a8422b86590cca0ecc0b486b9193e0314117844f0dca145c3d788e30d06459c86f48e3805a463447588e3161d1b9637290dd21d626d6188805f125224fc664838307863ab2372ceab200508be21a911b1de6470437486ef232e1c8c70c818b045e1ebc2088141027616aa117c1030a3a476c4da875f11ae290c56b91d082d30ecc22b86650cb2031436191b70a2e113c7328169045e1ebc10386e50ea629848dd8b0e94c3043c5f446e58a2e1d6c19c8b0f0ab6150408b802519c20a5c196840c867343944938c40840f39c41038410845f145c732802d23ae451439e87af0eb62c3c37587530282062c1178297082105a68ec847323ba1824372874b1d560ce402580510066477c53081688673145c15f80330316061c8cc827904be0ce4012857723a701fc2a046e58a2e1d4c8e9855b006615048d98079236a0094372827904bd477623991d90a2e2c3c872854123d615dc6dc85730e96474c01980e723b947ae85c8cc8a3b300bc8a291d89ccb126c73251e9843e479e149825ea3cb08a48ab412d893604b28f1c5ed128547868a290e4a3bf46cc2d1812323bb009410f829104bd0ece22b8659018a1a841d991dd0d72327c8ef844f0746437a8efc36b223611448e086e90046422c08187231c3214748ef8a6f0b55477e3d7813b08260c8c4ec917f0eba235c534878d16ba470a8eec3b308ae196435091b7089e46ec1d1851706d6169c2d4849b01b6451408980330772098411b824f0dd61c8c8ed8f9f0eba235c534884923be47743d151df92a246041a251dd8f161e3425b87a5027217242f889e0a36f446c2288ef30dd21bbc8d98021001246dc017873c9373044c5f443b388ae196485383b31372114428b8eab0ea61a0c375824f004a044c8ecce09161d26e61d990a708ae199432c864508a23aac28b83b3214e0dac36387530eb6475c8ec807b0a82156c2d48113076e08dc12786eb0e4626e48edc9d1129d26e64dc88d714d2423c3c5878d096e172475151d99d2237a48e951d78a3a00bc8a286010b51475666085a6a3a7455c114800ea2af1bac6f29156a3a3254c4b18e6912a90ce600b83390415473e4bd8b75121109a61a4834504d2086a63cc11318f147360fc840aa3970cdc06751c992d62c844b251c78ea2337481751c581ce003a8e1c5c312c9470688d91bfa36600ca8c4c40d08220cb46204457a312115a0d0d04b034146f60198cdb001d2806500875e977f0aac5df514f8f3243543da512f877e254a22bc457229e) (q (ReplayFast.packedGroup 6 0x3b4c2d1864297db1d3c2d18bec98930aec62451f5a3d212ec8abd1e90b46190c8ed8369044a08ac012811d001e455c89151f39f1647c62d191db06c547a62d683570ddd190e15d8642a2af052c02c4c1fa1e629840b480c50b4e16a4728849b044a307c7dc8360983f089407789f7140e096460f9156a2eb09e439e50f3950243cc35f46e58bfe1b924d1c5e713450ece1d987a2a1e705a453091e91502081c06290a50cb20aec3a98665086a1a843618b8723de179c6b185ad020603a4012844f22ea43cc4d1c5ff134545d60e991750eb547be2d385a9097603a40124b8785761a841108b8706c2070c1c989a70cf726cc3af88dd116644b43d291470cf647b61e1895ca3d329840b4912523c3358c8a9cef1001d4286077836895032a04850863914c22bec8a9917ca3bf0af43a950a1950218e45308169018a428415d87190d062a72850ca61150205a47058639193e031485085e7172212ec2d191df0e960d8c1b4824f004a0474019814b22a1477e54e91db857a003a850d0cf02d12a065408a6102d2081c21a86a123b641fc07780f1001e45f42f391df0eb2429430490f91352133c3d383d1079e26844c9893921421f8430f864f033e229465351df8c7a3e028eec4ef09e61a7a8edca8108a9475e15d863d21e607640194a8194c205a432c8665150241fc22780f101d200947db875320771a2c0078b878442063a540c6b902d2298432c8207086a114488d80211de2040c04590a51f6e1d4c3ac80ad0d4224e44d38a8120760cdc1ef89a912de2e1c4be4a618a2e14940b4911b20fa29825f2c9a113363f6453d4a6197ca145c53091d18d6e115287ac1f5050d1b9637290f4a3833f643d251478786256a5f2cbe5086a451a540c75d11ae290c54051478a2e13fc35089a712de2f24898cccd12dd313600787510e9a44c25f2d0a502d1190e1168368840f05a406282b50c86081c263853d1fe23b3c62690fa840f190c28b8169056a081c5f291470a761de43b68afb05c21d4c7788183001d451e0b486430a2e081c15a854100f6451c8dbd0b7001d451e32185170a8201ec007820702d2190c28b8be522fa179c57d8ed321692f9615a86590cca113c3a9876f1da1081e0b48643040e14ec8a38afb1de21afc00782b50c7a2f942c086c5034e3db28b0c2b5072243228a3c66515b3113c87d42078c86145c2a080831dc203140b48f5915b2451c03d917d19c2179c57d84531f96003c36282b50c7a069c0ea818f0f5e0d5c103915d9fb21e9a8a3c083056a199422786b91da23b3c0128b9b0f5e0d845d3824b228d2b660b486430a2e03142a0808300f62b628a5cab912b92b6635f82b5089e3b3c01283610442003a321cb07018a05a432182b515b2115432c8be522961adc2be51538bce2e428a5c169056a03143218ad908aa19645f2857d0eda35f4530875297cb14745f285a6a26b0b8c06682dca26300cc0e990f295b32b6422a4b5b8b8625b2372c9a722621d7430f88d714861b9239bcb5b0e6d43d64cb897721a244d2863c5a106d125e64bc8955167e25ea56cc169018a190c77882b50cb2199456c86b70d7a1fc46578019004241f453087530b4e040c3ab876f1bce3b8c6124e71a25a2d726becef120f92b660b480c51eb235f421a86430cb21144778866500423c543508ad90bce431c8b98e70a18f179c28e8e71934e1d7446b8a431572474256ccef10cca11440108f150982196415a84350d42169c2d584ff0a3a40bc07789a70eba235c52191d1218e2b6427a868d031e0d5c171805b1ce1431e28e86650cb2441c86350f3a1ea00ca863c749237a471c0194f15856a0e446dd8f149afb05a47ac80c50c863bc421a86a120fa44b46be90b9134541f6769800e9f171ba48d9873c9ce3269c56e896e8c870ad425d83b51d9e19941b08ba721f603c44d68221221905a64dc81691ce2190c35d90df15f6114c01084c706221aec28b8f7f0a761de485b88ca814f238c0534cbf806232fa321c1691ce226e457d84530042008c2638642999f02fc20546438a2e3dfc2ba876d0b4e16b40818cc1199e182400491ab0c853dfe28b918f0a8139c64dc84549ad30f2486349b982d2196435b89b91ce2145c2e8907d0f3e113c87f8f7f0ee6150484b811d00963994012800f23c235a42d487230bce2744749893e9ce326e40b486b70cca19643f88b07223600847bf91b70f320c443b38c43215926e60b486b70cca19647c5844f137214f487090f31ce20c948a54e719ce24762887d12d13a139c628b8e70a1e71d2c3b782e0937326e48708168a12f145c8c7907f1822400e01790e493733e2c22781690cca26e419291210746458416e49b99f16145c0b486b70cb2400c5d485170cca41fc081918f212e26e42a0877905c92ea68d98e651751400e0b486590cca1adc7c5844f1dda400c60884eb205642b6896822ea12f145c32c907f0ea643943b68540a007145c24d8e710e961db43ab876f0a820b7404191e1076e2c3c1278cc10dd539c647a8e709f1705a43328659018a1fc4011802122362c1c35e86652006437c88d83110d7a00643328659064a3e2c170918f0e9214742928087212e1dcc0658413053209cc13a818f205d425e1928ad3080a3b8c47180d6a007008435e90a721be3e2e1888af505c614948c74e439c8624e27becb7d12d5) (ReplayFast.packedGroup 6 0x30d44a58949167e24fa8e5c019239544d66ef91349f1f059c4dc84230a46164c2d783b3022a081c7c749a38ea2166c6e841678cca196410385930766131c4d186bd0fe2006488d800b0a4610842d7811501de009490a920b15fa0e7c0b380650ece1dcc3ba91131dc6390a90cc5ed22b9390e85c8e42a42b3b3c15a8af4a12b44b456b49a38cca196410385930766131c90a89e90bae0e7c03287b51346446c22884fd069a148c21085e10b5e13d484a52158b260ecc26380c5242a0094074812106c61d4415d82bd221a16ba90bc49d001d485610383b3098e3e5a909c78d12720e0c4af52118766131c88d859308a2148c2d7920b822a17928fec1cb122d3ffe0d882e0840f081c2c983b3098e47f46a2902b0ba6145c7ff81690016108c21385af01e600bc7c592029fff081c2c983b3098e47f46a2902b018a480c7f88fff044a277a8fec20707663fc428b8593018a196422681691586281c07892030eae003c15d91e4a3f713d401950afa1f60ad412690ae840f081c35f4fff9fe22b0c3a786411e8a3742103c3b31fe2145c2c980c50cb219942268169040e2b0c5c38a071e8b03c40074ac395860d32503c5af140e374415e910c958716745614ccb8d6e1162578c24f0ddd164e2c991fd0bfe2bc41d985950bce131c22c86590d6e3e2c7ff45938766174429b8af123fa18043ab85970b2a164c2f384c70b62031421a86a1241635142298eef23f615bc00591b308ae481c7a287b3241a43e42f387a72302332c3c4520da0220d927a2cf4522b9482e1d98ff115e21d5c2cb8593018a47942268169140e476a57ec7ad15f947f61d984c723fa116465f83b3098e47f46a28af11fe2482c0068427241a484489f8e40a4230ecc7f8920b15e2109c06289c113be04b43918225049e092c3048141045f08bc907c4110eea102a906c3b31fe2179c660920d2169482e1d98597018a482a906c3b30b2a2704376822502d147f657883b30b2a179c26386590d6e330465f86e9241a47f4228520d8766165c062844d1fe2482e56181689d2310441174af19d2203141d9859715e227a48ff8a05237548263ae89a6a40f09fc13d8e7e9e5303242054e918766481c2d884350d424402502c39f14092bc69038af11d220ecc2cb85e7098e031421a86a10bca048479491ff0d4210d479484270842469c1b2827b04fe39fc85a4f299e52269a903c3b30ba23a442268af1240b16c435088c495e33a4457889c09d230ecc0628169098e11442cb8ff11587281c8ed8dd0940f0aec11083688767281c00585230846109c1d98e911586169a901d0b92169480639d8e409d231e7c3cc85ad020643fc1aa8e9095872b0c8dd51ff8bfe180401951fb8c02459289fc4f30e752b9e15a8752958747bc50384230a4616b407481030bce109c53083b3018a2b0c8ff80310c1247ec3ab91f5084e10840058753056a0d54045801924021dcc3ba856f1b7203640a89131227e2b9a900c75718c63104052840f0ef215ba8ffc5e7006613cc8fec4270842003472090b49587281c21185230b5a03a408185e7084e29841d98421001a10d4350844d23fa00cc27985ff1c822b0a39cc96f12fa1ce448551f9a3f2331c49b51fd884e10842268449004a47ec10e86c10eaa1d4c1aa8f8d04be09e413a843aa3f71aec85a51f9998e195449051f786c209cc20651f58cca112c4d1d011134600928f8c3a323160b8c16e80e30646021a1d9ca070766108c29185a6a3173a448c551e9879221321d9d1bb214a0eca496c3c312551b96496819d122d0ece5038423084e298429185ad0206179c1d986e522b942be76783608dcb1a8421a80e9215e47a43728033084e148c06291f106aa0d5c362875303ae0a543418286a3e31a8421a80e9215e47a43728033018a1b1414a9188a3d311242f391e9202245728f4c0e90892009485786c5018a47a48f7c5e722b947a614b91898f5e4622857c4350d421994226844b004a269c2f3915d215e479e1c989a2a15f00cc2ff8f2992de44c4794897c934708748f343b38d7e281c211842714c2178429185ad01d2040c2f380c5086a1a84226844b0d86268c0128033052242bc1b58ecf2022269c4d983b2a3c30f0c4b051bf9572256272fc95512a6397c47e50f58a022c82857c21d21ea097a6e9c305061224525f6cab912c52a063d387a3228e1c948a54a618a46040c73291be940f2a04530816917da374c8f085a70b5244948f78a0718220d5c85b8259006245f432c90aea3cb19643a951e182d229845408dd317da358c2d6835523c242dc22b4fff8d6e42d26e9cbed150229840b480c51ba644948f782bb1ffd374e6b181030bce478415d8c5306c2089c0c6803309de13cc21d90b497db29840b48bed1ba627dc2d385a91ca2281c07782590936003c32091e49ba72fb40b480c523ee374c1d0839f004a12ec8a94dd397da03140b491f722a62bec062816923ee2a0453082070cb247a488d91db0976168c1b48a9d202208943b68dd3023a36ba5f6c169018a31245f690cea1e71cf435b8afa983f0d7c3774bed818a05a46248bed15f6454a601cc030ddd2fb6062816918922a0453086590d6e47c45d44a81a1e629840b480c5183e47dc5408bed23e92a06062816921e6307c8fb8a8117db2fb48a94a81a1e629847328a81018a05a460f91f323ef))))) (q (q (q (ReplayFast.packedGroup 6 0x44d63d7840ca20317848314a719afa3fc453850e98a4a2f1a1f3c51701060f9a425c0e70b51085e425821706853e5e1bc82a5068537863148de09ee326b42d44b938612244a4cec66102cd178610186630bc21c2c6f1870d133a03a415a8ecf22c60d9c87486e10bce2e4a4cec2030bc2378c386870b134e03a437986a1133a40447cb90e90bce2e4c3708f7124192e4e2d68751172543a672885ab0ea21b841b34f978d4216c43ae88d714d21e2432b82ff1279267637989b3133a45742f390332262195a4cec5b10caf1d7c87488d68bc3195c10186630d8631147cb871d097e132c26285e123de26727cbc2b50732094489a4c4d872609441b0465788ae1b0c2f082030cc6195c38e84bf099613144cecef10b56169c07785230a3a11d427a8c4c8caf1b0c880820300460e4c12b82510cae26747cb5141916e1b4a7cbd1892419195e8808393040609447818257003e1b0c33086f30d42195c28b8f97228226a27cbc5450a7e021419680cb170f1ebc20a46578406094488086630cae25bc1c98f030d4244b43ae87a5077a2e1c89688d711ba1e9445983d11f2d45062d88b1aa203080c37986a1220144d61b09123877a44ea880d101135224e44e7895ea20323b454b912d0f4a46bc8f04d7d9fe22c3a599d12313ed2b0e1ad84970b5d080e0628203166618cc3378b9d158627a431783a1004a12546be4ac38c6609647e38ac30c5d42ee1cf89e8966742ec8968203214a27a41cf8b330e9e0d8c0788fe6a177080c062866f0d8606cc4f490a4933b0ef44ce4f15877a3c52854c1cb17ee0a8c4fe8b569e2b1e9c85d8a7b22ed3c0e15e8f029c6b3d640db89e8973b148c267467b9d9e0d8a101c2030c6619ec7b8812d1f1612742d1859f0b2a1254321915723e519ee10186330cf6148c292907d09361694817822d0c861bac877873c8cf703141018e350c66133c5ce907d0cf6125424d822d035a1bac72880250e7a43bc74c4b9d857a03c47c789f70b5e3f1c87784950936009478a80328cf7031400784cf893a10cc374835789e23e2a101c203099e115c15a8356899f080c0628b9c87cf3fc42a242038406115c3a783578e9a44b47f38b331f1d080e896845716661b0c06286a106ae080c33781b3040207d44d3875107ce16a42d784bd0f5e0094090840d17c90f9e15e82bb0ea2178407480ef06be0d540128287001e124401985a70866133c2348ff121e242a485a918902720f0c33d91ed07ce3fdc4a9435786ae269a7b5c00f1d8f148c2d485a701d2124401243578d861a848808f6b03520d5c1b4836101e203a41b58025001e148c89a89a886af40bc3a98f8f06ae16a42d784bd1d8d0d5e8178356a26b12442d385b10f890d5e074802504620d5c00782730922169c2d891890eba235c53492131351440636180c5036619ba81dc5b1090e169a7cbc99b1342003c3128b3b147a105c1578461039d3e3e07889f71ba20d8c2d78ff1024212f42f24f6b818a19ba117c89d045e06e21f2c32307c93c560a4811f00b13a463a883689d1f3a642f24c5da1de3172638c38918e1300e1c4878c97e314fc7b5854497b71cbc3f04bd7836e43ea415cdd11fe10a3e3f0882b051d2cfe12c8ff095c71c945ed48c5892e00ca2c9c0231f2d109e5d3836704fa08c21d9c243134908be12c836482d30c9446540c582ce05a41d984c71996174c28b86b715f6164c2d7842708a6002c079813b005a00bc777800d1a8a40ac7f880c5240227044ef8723049e092c117442782ce05a43aa83b3098e332c28b86b71dde2bec2c985af0ba23fc429e86bb0b62031421a86a1180642bc87c829d0f1226944cb861f17e10a7647688a523f2264a11ac523006603bc2d7416987660a742e884c708b20ecc14e85d102ce23140b484210bae148c2c984230b5e3e5400580f3040e04ec016802f084e00344f484c70b62031421a86a10cca1ae48ad8a251bbe1ed48f8874b20ea1c8c39d89df0496102c3d182f7046a42aa462c3b3053a17442638459018a0ecc14e89e913460e7c11b85d10bae059c2c984c70b6210d435086650d72019427e911b08a21ed42d7800b084247d478a80ef0066133c27a87230d06479415091010ae6023c4d390cb11ae23544eb8a430f461e9409c8cf5124625bc49c85331ea636cc03481c51aa90a760b385930766131c062829d1a8a23140b4800b0a46108c2d781151f2a03cc012813b040e48144e089df0e46093c12587af1d21231614e8afb2422145c0b3859307660a747f885b10b5e03c446284271b692316350834d118926e64b08ac512fd196685e91be853b164c1d980c52422145c7f8844d02d20a742ce8a06853b0ecc9088167089a05a428b86591fe219942c985af01e23edc81d91e4846b45643af88d513ae2b8a103c75914ad059e10383b3098e11641d98f8f040e059c4dc85930a46108459f85d7084616bc7ca8c35098e2bf435e800b01e600b414e800d027600bc4f486650cb23e2c11a825f1bbe022c7478bd6a21f17b44b24e8f80321db4068910f18cd30d63ab8572967f0ecc10385b1086a1a8488083b3098e19643328167137200342118f8f13d2002c2eb85230b2616bc079802f005a30d47ca80db0842081c2b991410e96160c89a8b3e986b21f43618f8b052e3a3a59fcf9f0d423e2c3da879b06d6269c3ae88d71092) (ReplayFast.packedGroup 6 0x30544c989a1135244b4508897c88ef080c194851708ee2bec8be80c50b4e1124390853d1fa911de1018aaf0652145c1f384771ffe003c32082b7197a069c861876d0a7e173c7f883a31d9646b48cb8e2b24fd3ffe63582b900f63ffc7f8447791824a4423b515988161eca0b7d063040605bc4ce8f57207b18cc3ab851d22b241e27c2c2b71f09016610186330d7a00644ce87490e961dbc3b69159207a371c33781af1f92126c24a9271004a00b4007923900ee039c77180ab00b12f1e319866f173a06bc8178bc7001d49c639e92709eaf3d5c4a6416f935205bc4c94b17962e25ba0b7c6c103c625343508585058225bc1e4816f0f4d4ab64c9897d12de333485c8aa29eaf42e45da4e4b81020cac2bd8e4a955f1d5c2ba8fd090e321c440b48a188862abc15087e9114221d45118f570a612abe22182df05ba016c0c88aaea55305f40074fd18a3a4aa42b64bdb97b6369a508cac1142222ba4e2cfd1138a331a953d2a716b94aae00580a4a55315a477688aaa54f1c944b652a58a2e1744617524b8e26492a951c2fb127522ae2d388ab0b5d097e0d9825e8e8b1f343a2459993d2166438891969bdf170c6f752a18e2a06b4337529f93d21e4494ec1b70cdd4a6e27684a0a53338c41f38263150f2a1c3cf52979336257c6108922a52b098c3cf866f04b20ec2737c96f12be24e4737890aa52730cc3cf5291805e002c24b80f30b5d4a3e31785a904b2044c01251ed896647b2946c4f109da10cc007528b8b2616a2944cf110b263dc2943c24d13bd3dc624e8f111ee24122938c63324e21baa942c5d31fe2378c6a4824d0dd54a0e24d889ea503126c469527f93ca093c1db527d827e052406b527b8642069c172514d86424532937d0d724dd49e614b840aa4ef253478b895ea4eb00842658b6ca40b14949025273897a16ba8fec94123fa33c2938ce8d0cdd49be15588889057165c415526d839e19f2935c00b094139865ad89a49033398440c4481890245148688b5b0dea3c5c7e88952a4d330ac4944a618c7e12745304bff8e9a03c45ff8f02980b190437586e9031630121f3c01f07cd0b4e1698cbaa4cf1d2c16f5261864e498406a52658e9601f48825263864e0364930c20505c9230629188c0a4bf027c007525d8ba2145c3ce8799073a377c26484bf24b7463c718525993aa175c92bc9e70f3949562a0922906ee41fa929c2251e0549464f48791052e1032927c27b030a0782926c14b0c11492e2ea8798a493096412a820a9d2717b474952478e2221541488c870dde13b439e5245874e0b7417282b7074e1e7c38789d50e22325c03b9217231d325e0748c971f5d490e19083a70ba227a42eb916b836245aa158c51701e20af415852419faa3fc291fcff10a7d41660e99058a47b0bfc5a0523b845a063a101c2030d7d48e608b811905bd48de15d8366a46b09f41b14b6d8b4e2db42d552339f2a15ca167c2cf11ad14ae45188310a562222918c009010d48be19081b1041548b64f485950b2e4172915c05b140141761cf8225069a1d3c1b34e159146222470a8652851b27444a04107820e0a324ffcb7b0eba237446a88b3158e2ac459081e70e7e27fc33e4f39a02209926cac4df09ae3eca68ccdc11a310ac603a905c82df110c30e84450b862c5c3808bdb11da239c45288791162211c511852d103214140b781711e721e8427082b1026636525a4c5330a5a01a45a44bdb8be217cc67f8d19166a2f6c3d252298a2e14fa913c39903620ad416e4d958e86141c40c816f02e23ce43d0872f06960d0c3ed81011b2948966e18b349eaf06447ab5049801a18fc82441a5834a088c12f52238c7e127444f4f6d80e63db2910c9491046256a7d5c4951da53e3e15e8f8f1f5600ca90fcfaf092a1bba7d7c2b51f5e009290ed1470f49486e79086eaa42b147407882bd1f1e29fc1b492138c02484611580328e33190415d8718a4173b4c62484952021481615e8f8e9cdb0f14736489391261c048fc44458dfe11148fcc9c5169539ee44989c51cf540ce7f89032a3eb0f9c01251f3856a3b3c1324d8180be251a136cddf0f3d09961b1836101d246ba0f4cd810f4a099413681e8918318fc46051f18be217cc4e487bd0b920e1c3c651ed896e193a8d7c22500493cae47087cd11ae29a41c38f2b0f1938ee53488a30dfe38ec7f94eff892a13322e6c38b0b992e3e2e38efe82cf1a8421a8b8f02cd3d6e1268f5a9cdb3c9c7364445888a1bfc327518989b238a2508cf370ea2284279bc8a314d23cda81dc19d1e01284645b8a69180e40ec5084b3b93362cec4d0503d804640f28bbc31b063a23da635c07b1c61085e8bb91888407267410b8c6b0e1218cc33782030d8606a40d98fc913d212548a75189836e27a4317517784b21c2431981af1bbe12547e44c6ba0c6080e10b820304c60e842eb80e90e1244ec85a85e7077a31ac2d4515b8bda25528acc633093a133c7888f718b5e04546f14217842e269a6e3c6631b8d26ee03e82e48bc3145c4dd4217842e17844ce86a10d86418c4a689a9036a3524319866f0eba1c2c37988d714d21e2478b85b11ee21d446e4832112bd3dc68d3895f0bce3dc48af5101942a378a4fdc6f313f5085e88085e10d4245647cf86330eba0f2449c89a911ae29a454b83791ed21bcc10b51598bc225328abc6f31695)) (q (ReplayFast.packedGroup 6 0x30c477b52898b8a4a160ab8612a1771e6485d879aa4ff127411a5271893a1bc2937c59302dd494655c8954a49724bc562892aa4931e9c3d183bd0e461c6277bc2a307860be477b522f8bda2a8a78fc63f1e3d48a601680ef0b5216bc25e8ca50b2617941b3811f1f1e48a4250800d046148a624e822d001d2b962e18a4314d22b947345221836a3b348fec215042209d40f051f79c12085a5dfcbbf120930c66188b56a38f2e0464d51ad9d1a1baa61fc333187d2dfe005800d057d1196285846516fd46ae03485c50a5d1f5e39587d6984b309494c47978f2e31627e9c3a51fa54176388905ca0e318fc8384fcf864e3f3a2c8c5030b21376640c8dd8853b2be414e4c97992e00927c7c0f11f1d467e40c9250a1e713b4879500787a647da213c2b5084d2a6635a8a989c7f08b480347978f2e38fa7f2c0231fc93f4e00f8fd2a3131a8c7a64dcf856a373a675c2c119d5450e3199284984b4a7c61250af804642ba84bc53d212d444e3ab9112a0e31d348a15069801a41c27e7c51520d134ae0068fce91b70a9446d4b09961234aa87ec297245d430e152919ea1030adc8614dd984ba3762835c747210140fe2a4906a9fc3132c7f04fcb8a2e3f2a744c3fd1d113df61ef8f7c9fa318dc9504ed78ba248a2254c4a923113aee3a691c69d2b13bc87e4e29856e40fa6bcc4a91c51352e29e8ed6984304ec75d4a2388463a5240cc25d1a9518663848d7882ab17bc0aa8612888b00e41344217888a418c02c91ab235a085c3ab8fd10af20b04688894d12de264c485844312be0f044cd86a50c3a39bc2d889e905560c0c30c8d8b046e229441f8a23184220628d6c44520c646ac3ab8d111fa215e486c51ab888a418c68891eaa30f18cc38486691a2e19aa10bc6330e12085c335517d8e9a148c50c517ba1ae25f448590b916e944be25f871aa07b0cc42bf460f932624e4485860f1245398e2bf877a981b30344974da99046398c6d44445a0c63d5c222912f0a3a4a247378b07207945d620182148d5b1ab4491516b9d9a06d410a8211052a0782897d0631eae1d5c22280590a3a18cc94487531432060415f851d00aa014453f8473186943d63d9877ca15312fc3344b4f8a1a2d3a766c1af1d99422e2f691a6a06b44b45b14fc1a236203a7bec6a7060623e2715c07305bd361e0d78a189a2f446c67dd1b31d1a1bba5edc1911b0d2d3631a8668959b046c0a74a45877e23f241dc83b05560c0c5a64893907e090a421c31314891a9e17c82fd11f911164218893088a1a9c8c344459352224c4a6844521be0ccc86c444585ee0ca419584451a2d210e4cd88430f6601643be87572559224e192832f21bd210e4cd89a910864ab4449894d12de170c7cf893912162ec41bc82fd00ce0dd2449c75700b22b32421d2ad162e39bc3ab851d197a164c0b79049001e0ae43a98e2b097a17941d18fc08d4f14743ab82f7133e3df4845922119f629a42bc832b1f3e359a222c5c3088a208c47688f3107e1f346d48c2111ed11161e485c312b2245430e88930d4e072c2228cf1107a210c534889b19fe2f6a77bc7ed048522ee45d82428e6f1a9439b4aed8556222441e8b6e90b7012408880868c33056c1e4885b11322bb41f88d650c3231cc4e8836f06e2099c27c89e099f725244cf895b2116241c9108e6319f5345e4b9912f122e23fc4a991fd1076345a623c61d0886362a032c3a5023e499a02cc20300b2019428b8c130ba21dcc2a08b0f0a7e044406289d5212d30364a1896512aa311c4804bc78efe033c2bf49138baa27a46ef825b0f35019602c8203181a2c0435e899d0d422f1c3ab851d1fa21dcc0328c25185e27a412c8d491dee24e402f8913127e252c6c0c30121512f1e35e90df160226746128767215a1c245e34c2580ca492c6ef4c0d984a01641018d810eae30347378fd10ef21dcc2bc8017206a43664b78fd921b140d64f485d515fa21f414b825b24a2082c20a90e3027e2a92606c2031b021d5c61286a11cde3f442d88579181a3bda6c0cc251f3e36027ffc9471f532b844bb4d81933625bc4c9861d1b013bde02f89489b0325f485c90b3206930366068d809b17351c2964c0d8c3a017c7d4894112263e6c47d84430c1e1d0c6064c25929a266c4c986c10c3a3094101832900b21d5c7378fd10baa175c4f485791bbe45aa612c96f24de25f444190b921e9301612d8fd505ba012c0434477834e309202cc99b00b2080c870847695831894557cd8b158111de1018477155e3d5a23bcc05162e11dc10192ad1cdf1d5c28e85a90b4e3bb48894c0580b2437a58bd0f913522c5c4c94b05850207823ffc02f160911de10185b100b2164c956816f0eae14747e887790ee615e423b8c051c563bb461a808f0ffe25444b9890f12c624f48bd8c468fff3bdc47687ff1cdd38ae320851d115630d478484f1235530160b790490c82003c3ab8fd10af2301424d8eed097a41cc0128e850066048414a8414980b1d5c7e885790a3a22ac2d78c35022a310478483b921c6103a23bc7571fa215e400b816f209214743a98477001e3f240288a119dda30d223bc18b030230140c386ef09da45d4105416f89961c8202cc20302de11dc4ce83e7155e016490146058c6e181202cc99d1bc601645e34189856e32d43a98189249111de10186c1065205bc3508477155e) (q (ReplayFast.packedGroup 6 0x4ba410b86b70eaa1df451a857f1f820cac61f8ca51dd13bfe21787b3240a085c35b87550efa28d4318857f065630fc854800d0a4634d43a9844b1dfd42a6318847121522862217c2170d6e18c43aa842f1c6a4ba401892e525ce3f02974c4ed09d21a52973c5d5201a3ba27e0c9f70b4e148c954917c9c6b1a5c278869a885f085c35b86310eaa4b9c974842f1c6a3f02974c2170d6e18c43aa85d513d2268c3a992d11dff11448838d2a885f18c44fb842f01d2098c33586691dfe441c854d2a90d3510be2d5842f097642a27e0c7090c323f0433452e7842e1adc972c63120d22ffc4fb800f1d8e1c5477f52e388c638b2970c49109993ede91a8f031f6d2ad615e8ab486a33b3c1a88819097e16aa96fc25b037d3a467b58e910b514b760068d349ed727dc113821d1ed54b6e31982251bc61bba96cc0170429278e96889e30cd14b5e01184bf13d53dd61518f74a5ab28bc37852d18cda096c334527f85460be41ba522fa0fa03bc9028643001d41f6016802f24fd3dce1998cac84cb00bc914421784ca46ec10b4e6f8042007c390467585061bc222bc4012469099633a845704c92c5e2bc856884cb41f41328e6f0b2619d47b984cf0eae147458b8f81242a48bc31a800f01e248142d783d3097a08c48088f02a45f14743ab8f810ea60ad40dc866b133a27aa90ac4cb0e3919d683e84cf04ca1d5c28e86750bce17fc30092148ceb19d483e82650eae147426a92d0a33f0f4c8ff467584ca41f428e87571f0219d454e82bd233e18042ff84cf245e4b4e1e98032a45f099483e851d0eae3e0433a8a9d057a467c30085ff099e4044019822b001e0d9424e8597245d467e132851d233e39ba83ec4cf1ee61e5c1de8d1122753dce7b985e720fa42d2967c93d054624f45c5890ea0fb09943ab84cf0c0217fc2f3907d0a3a485626a803307a608ac90a800f0c7e127490bcaef0de13dce13284cf20fa485c58b8265065e39bc83e87570a3a29dc65686bd1f0215e400b92cf07a60fec7b952cf84ca14743ab8f810b26481411a80a5142215cc2d7800f01d24b3c21085e5099619a211ac02f005a03bc0078235046212f4906521784ca133c83e87570a3a135490b92d184ca14747c884cf1cde49bc968800f242a03c41ea83d314fe00ca968d2cf1739485e132851d0eae1354267907d153a0af47378675233f179407492170b5d41f619787ad15fa0e5c7c38c6313d2467c14b907c8f2f1eb43cb8f869f0318dc7c05235a46a0d9a967c431085a4b2a966c78d0f16398437a90d0a597147488985ae89ab0aec26a4a0b8a3a15a42b68eed14152cb61518b2ca52f4a5c4a652c98656218a963c2ef17d64682910c33310c547de35e83292441133e26791f6a57f1ab44cd4f9d8b5e3e742d44b17962e266a267c4cf17c94a7e2d384f50baa13f25a0c2f9168145be0d986709b0324e44918d8113413bfe334879f089640325ffc5d713d2098c6484a0b9b7216ba267c2650eae147426782b5197a2a743a98f1f192e003c90a80f122de29fc30080331ca608ac7818ecf0732125450586ec899f25bc77f8785099e18fc320800f23de2ffc65289f6a4b309640e0521384b607027e3c51d0ad23bb42d344cf9dfe3f1c13287570a3a133c7c09212a45b09e410952138eae1474908d1df001d133e3c284cf24de47bc78850bb84ba282a6fdc7571bf5424e26484589dff3f1c1328eff1352484485d874f195203c48498a7f06ce484c5ff5211a4221d5c28e87530542183a908d0bb0eae15e428e922d18863c7c320800f013e03c4849856d14fe484c7814eff84ca4a7c4d48eff2177496485d50938f2a403424a8ef09dff09947e392bf0c8218fc3ab851d002e11548498777001e03c453f84fb1e123bfc2b785691e06052c90850938c8218fc3a7800f01e229fc27d8eff1e062ffc1b18c5510aa1804849820a9dff1e5480687931dfd4afe3ab851d245a1d4a94fc9a90af21d5c28e8df9245a310c78f8641001e027c078856f14fe11ca916c51d05760af4007849d245a27543c88dd6a45b29849168bb29f8f3f1c132851d0eae2a7415e82bb0cea003c24e922f0bca03a495f522f8c662ea496585ac9f8f19d43198709201a3f1c3cf520ba53e0d3283ec41507aa3a12132c26512f90dd61ba878c995732ac7ad42659ce209949508d1112de26a44cd85c3245e264a7d5c49b205e16b2132ce7112de09944cd46759f5641f2132d2a11eae43c41de826524164b2c3214265a54218cc96490f1077a3d5c83e901104ca0a8415e86750de64b1c00746758bda37bc5e786750f454b2e0748de2a0fb40bc83e4fab8e163eaa964d2a1160226a2963c49d1766330437452c5836a4302953d2a712d54b0e5628962a58344b43d4516f81e21d345ff916f0b5d2b262808ac8a57f47bc2d752539eb606ec12c8f02992f0e7464b9253001d325e4f48f590e1e325a8b7c4951d9d282e390816f1415133e291849d1752133c8d9916f1f214af6010801f0e394aee31982b5035e48ea95ccecf004a03a421352b7878643c295ac32b256141f6319870b092a46cc7c58ba922de2eec2d780f120f94ace35e83291fb54ac615a8ecf1da20b7c0db807d00494abe3858fae9c6b18cc3848e35255b19bc062866aa54348644be4fc793d208941a68fc7253f16741b252999ba208c2618c2a305f2) (ReplayFast.packedGroup 6 0x85c4d2851d0eaa38d40ea817d195e45f4561d131141d269624d89a49537070415d90b7042d283e87c89a913261e2414e87a70886443a503c78911da21e45bb49a58e66285a39cc1c10576085c3aa875306a223142cd86e5857617544f4900d0acf08841b341c1846a022c10b8755038110be235843286a308d40458265806200bc1ed41c1a05e26943a98ac3001d022e10b808b0e9a18e437292ed01e249cc5af408b846a0d7404582170ace1adc35d823504ca0ef41a881c10a3a43c20e0c2bb001a085c7c6842f23ae0704011859316c10d4610b85670d6e1aec13282bb001a002404582350eaa08b439c851d1d5a03bc1b38e3f0d0e063c12c81c106a2487a39cc2bb042e3e34217803323ae484c7054567846a099415d800d0116085c3aa859907aa10bc28e8a07042e1d542cc80ef05760ef41168367042e14742b38a2f1c7d159e3aa800d001242a2217c2171f1a48a2132c23504ca0d761ea92d284cb40bc10b82350eaa159c10b823504ca0d7474785af0b5212f42508429176648021aed02f042e1adc0458235085e03c41ae800f1e2249bc4ef442f842e1adc04582350b5e16a425e849d24de1794877811f1f1e003a132c08b046a085c3aa8599085e4bd481780ef042e3e3413285af08523ee2217c0ef20fa003c292842e8b333bfc5528a0f0d2d10be10b8f8d0b5216bc65284bd093a1794007811f057a0e8691a8f8e8117085c9788235042e1d544d2842f001a0aec85b8c430b323a3c54d86bb003211c48de843b01de052409f818506ce0dac1d0839d201a022c2ea85ab0e722822747c2850e752a6e10b8755046a10bc15d8c43001a42dc2cc8a0788e24bd22ccc2bb15361664116879f06ce03a44ea442f8eaa26948938755134a10bc3a9835b0b5216bc2eb8a07001e10a4900828517670a0421d4a079766003a4d2c52523bd10be3aa800f0a461d4c217835b0bae16bc5d9842925e9268e961898089cf02a40b5814e885f169c2d480ef1dfe10a40074235842e10bc5ef9205046a1474273802f08de37dc61a85790149139e10b82350a3a4bac10b842f17be08d490286e509ce269428e8f91140e268c2d449a58a3a481410b92f924de169c78886db25f5139e28e8bdf240a1d5435b8f81134641542d48e9125e908d610b842f17be4814372875509ce164c11a802f006226949838e8f05763ba471a86bb05323dac90783631d0a166c19890ff08193ba65ef8c5303aa3daa747c6e5042e40bc0078f91180f11ac4e649a58062164c3aa86b71c6a269490a866b0cd205f426382311d1d269639987191a4611ac00746e59b6e085a11ac4e7042e10bc5ef8593240a3ba490a8c6f046a003415d86e50d7611c47b592e506c209fc39d46e58576085c3aa90a10e7609fc1b4859b216d08d67748217085e2f7c90284e70b26485463790f90b62003c11a852300663e3437286bb1352264c98287888dcb43e43aa92f508b626944d489930dca301a7c6c2b514251b9647688a5037e3e3457c829d1e02110c3724f8d865e075c14a820c98df1d5435b866b0cd24bd421084c71f72003c8088c6e9dd3139c10b842f17be48bc748926f25ed3a465ef92f90e16378c79c80e91d321d4437085ae97bf1e5c5e7c7ad0fc5139e217821713ee4bb45e792fd2602003c5ef8e910b5603a446287171f721d5422a8ee90d763dac629836104420094271c4cd09ce138c21d4f6b9352264c87c836b07224c149664ee99c6a314c80884cd09ce138c34a4e9180621d5427692e9091e13a435d90111dd210ea5efc2170eaa1adc71a92e91f812f3e21788c517be3dac38b8bcf0a4627dc27d84711d213dae10b8bcf0a461d544fb86b721513b1e595892e934b26944b64bdf979e10bc46289f7245e148c10b87551d592f3e21789f7042e169c2d480ef17be00cc7638fb9236d26964bd8bcf13493b1e7b588c50eaa3b1c214839325ea3aec1b086b71f1a1c5c8f34bdf8b5203bc4fb82170eaa4bca462c7ad1f0d10be10b842f2542147494f88c5240a49bc7c88db72416327c5ef52eb857642da905c2172542147446292051b6e10bc7c8929f24de4be45efca070576284a503c593001e415421984bd0bca3a649038230918b085c950929f0a3a10bc2ea900d140e11bc61a8bdf1b6e2312503c5d5140e18e49774a0793d2175428e87552416310c5af82bb1f72268c82a8a0725d64bd294fc51d13ee16a46db89a38eaa1d4c15d90552225231610b8031005e1d542ea89e908b2268c3a982bb057a3ee4946846b118a4a7a983cc9f241649ba982c29d2607110c4b75301806200bc29188c50b4d4bfe15189388e731dcc0688738a5fb27dc3998f1125f71c6400752f9a45e4bde7058032a5eb1a6c34a82830e753aee3aa86bb03ae1a6a748c2170eaa3ee400784550ea64b9439d8e911ed63aec07485a506c2133456d52f39e223ab62388ead23794bc631c92ed0baa4bbe5af8db6a5db085c4fb8db6a5d727a44d1920b086616745029200a5cf1a5c39191c0a1431a5c0ec8185214200ca972c755087646f40c290a0a417175480689e90bae2754112920a8e7342e439c89389d27257c749897c976727545d94eff8d36379434a442f842e1d5431886b7085e14747c08753057a003c82a869b0d2a4b2c69581d709da127439d442f842e1adc3188755085e1ecc77f80311c6a)))) (q (q (ReplayFast.packedGroup 6 0xdd2929c0ef1f39490615a82dea45b10d42995229856e310a90ac18503b5484e17f8938a42318f4465520b835e40ba900c24d046138960da832705b934fe07482628bf71f843db80970bf5346e31e81d51c692da62218adc9097269c2f7c6af1325134e2f78e24877314941dc436f86de1ef21dcc6390dd6321c3c8884a825318e435d8a068163170c46b88d511be2a5c5218ac711362fe45b484a71a36184430984d301610466206841320220e8c12e8119077102c609480b102b9329669f8ca4a3bf2ca44c951d78d52266a502c9e90b2e28128dec91f0ebd449e89385ae9fc720647f151b785fe0c2c47c517d8096003a620cc410815449e27484291f393b0e0d78ec2816f056c18180b69a9326a449c8379129912ce1368ddf1fc512b625984ad0c21347e613879e955b06dc6a446278c664b4226bc51715591196313846488ff1aa43ae88d5158e2374459886508c62dec0f38b2108fe347c02080990e7e135c936510f8c6e06b433550d384c600943cf82590cd5431e04082e49fe72d545018ff281db03b47ce50bb93ba1d82850c661018940f674b80c49d233a4434c4fc18c76301c019429387260a4c2054faf8c6211347c0921097c705845f14f8f83ae4182455c8ab09423e740108f949ed7075c34c4ee982b20fb2759c2b521f60e6412683669d5b10a465b4e918c7611c241dc9a91076257a747c63b0ea523de18688f694e3145c5384e41870649fa713c57b1ee534ae02d85b10a81328e005800d057e32ea647c0331bca48b2637c0750a8517862bd85171dc2020419592410af60cac2f080c50f012ece4768a69110a389c67348e986e623a441e483b921625f44a6883b1f252dde57d86ed16c32bec32d86f096bf15ec6fc48b58652489a0f6c90b124622d43a181ec9687196c0624b339bb63b5a58bc5170ba249743ce8ddb1d36151255ac717018922d623181cb060e025445a8fbe941f0ae45094a078e6a3aca4d2c7332501114650c8d350372008c22847e7a5d210a477f4739842e328c06246e58eaa11b458b888e8b37250486989471296110c3f344578de619a487c429d8e6a1bc213fccf1129907de10b808b03ee18ec31e863904fe03bc0a6843a84ff1ce410b81f70c6218e431e874f011609fc35d84570bfe36dc078803324a60f4c91a8caf17be0dac87c829d1351115e10b827f0d761ce40fb86310c7218f431d874f011632fc00780f11666494c54d85b1195e0ef45078afd072e3204781427f8e72085c0fb86390c7a18ec3a7808b0eaa166c2ff827f001e156482380f10ef6115c3c0459b8e72085c0fb86390c7a18ec3a7808b0eaa182465f800f09de13cc0788b330d322a6c0ed832f0fc6399c1fb85930b3516865048ef08b330f6c54d427f84fe2a94747869884ff09fc0198699001e09ec55a427fa27e09fc55a800e887700b400782bd15350d4681e877c83ef022c21d80ef029a0d44321902f011610ec0a680ef06a2190c10b873917be1d540fb86b70ea60af45bb41f781161ce421d814d01de0d4432189d30282052c30082170eaa166454e82bd001e127408181f7084219b43348d351bc620641978e9908161b7464741f797be1d5434d8d2b08660cbc2258cad202217942bf840b023e07dc0674599811610ec300873906a2085c0a68bdf005e179c2cc84710852040c2c9816f1721166604582170bce1d545a14351811610ec0a680ef0c0200b439c821706a22a6c3a8859886a300bc006847106a1166610b8739011610ec0a68bdf028200b42cc86bb0d6e3dac703920f049608c22ccc08b0876180410b802d029a03bc54d8fb9057a1ce45ef802f0eaa4bd4214810312de16c42c9921518de43e44d4899321ae281a21dc08b042e10ec2cc85230a4a147400789a50c11166639c843b1a22022c10b85990d6e2d7c2d089a50065168610b808b0e7210ec68885990d6e2d7c0198d110d6e2d7c35d87551d2116663aa8ccb1dfe2d84304443b8e72022c10b875508762f7c46283d30b2e00cc89f86e509de3904665443b8e72022c10b87550b321aec35b843b0ea2148c292851d0b42003c5d991dd030a3dac1b3443b842e4bac10b8f8d0b321adc38b80c521f21aec39c808b0eaa26a421d8fb9001e03c475685ff006648d41b5829da59a0a7498189929d5b182465f8e9183b6477221dc00b180e00cc21d90550c1110ee1e9843b0866168c248920c8b33022c10b8755199600cc2cc88431d221d448634e91842e4bac10b87550116332c2cc803310862ad45614e3f8786258a665c4ef09e61a52652c97d21ae153a651c4c919952ece3aa8033044e0da4142847119b52dde007849d020649bc37480c50d0a23025b0c46d22e52d7e705873504561bc42d1849d21763eda21dc27b04fe10ea561c60920aa3bfa54dd29906d109d613c82750d2d210e13d827f0d2d1ce68f7808a8b3708c478144e39326242c421892286a30aec0068009005a0f5439d92e4846b11c434a41c18042328a045c217011600c40e0874d0c7618f431c800f01e227dc2d784bd046a164c2f2823102423c0a11ac08b03821d3410b863d0c76003c07885af13ee12f431c8031005e08d48068f03190231641ed41c1811608d41de82170382003415d873906a22a6c28e89a516be1aec35b91d10e2e3dac5618caf035605f40bf83671f5e16942cd84e296bf) (q (ReplayFast.packedGroup 6 0x14543ab875315be332c303814b213211b422985430096416a56fc5750a2a40ac42b846d00a2114c82d44af885a06249108b5f0aea1d5c3c080a3002e29043d685151d7e306c57d84af167231bc210846f08a6008401180851ec6012c303802d05362b7c1074c6f8a2a15bc2b4814b18dd2ce60f98b3908a63bbc64c4b398042008c0428009037d10b60c4922116be15d43ab80a3002e29043d68515167218c4227844d19c6306c2168857213213bc81c81b30352464a81cc44d0c62145430c866b1ac6098c38a84af00f22814303800f207200b414d4ce398521e44648442da3360f8c0d48d1b03aa00b430c873b20c1028e0c4922116be1eb42168b39089a36840518c1b0b334a141f140a39b7230a43ca87910366443c3358619001e1d3c05191d9246a166259cc18916be3afc614879122dd2a861b68aa1167110b60c492210eae15d4520842c9683403445acfb906c519e691a83da885b15d4989804683132d7c35e86bb03123f3c35087ad0a2a1d5c2168c291d7e306c6d0807f00ea023c01284c90892003c33c84d51a3d19e660a8b41225a21044598a810bce40ac22d8679243910b63d685750a2a1d5c216856f0ad2027c05085e7116a2a025a0cfd912be2d0449c48b5803e275445a80c51dad22d600f89d519c6181c275905d11692ffe2d88ebe885b008c3d685751dda35142308ebf1dae1e445ff9247232e0d34216800ea48f44b43d187a5078617ac4ab45678576159a5ffc0231a8a3afc3c88eed0f5a1d5c5ff88b59946465c00741898d762d7c3d68575262e3afc0238c29116a0624704885683134c5c75f8c290d7615d40238b5f0eea1e548c1874f036214543ab8017031222d450a87ad161a00b40f0820b248e2ffe8968cc913a22ffa98cc5eb13094c5e35d86bd26274c4c6d05315a3060092257c8d10ba212ba6d0c5750a2a1d5c6d04b5f8aea14543ab8d410efe2d7c35e86bb0652011c9898da19b42215a989c5750a2a31bc942c02f02962ade55b902a98df0f8c05285410016176422940478a2a1d5c2a1905b008e002c4dac857136a15ba5b8cb71244511862bd851b18dd117e22f8461139516e62dc9284a6231d4428f92a905b94c3e634898d0b6625ca986c9331306140c2d98f12854f36fc15387030c5b18b4444530b8a1e1f9245dc38311754c263aa86bb0ef941ee2c2857b12de110c2d9907a94f3250c4948a7911f54c1e97484a08ceb35bc33a53058426084414b81be9ff725c47fd89750a5d4c0e3a7875108654c06039800ea5fb18745b351fd836247f297dc4cb0bbd4166050809f065a147c00781a720b236ec1ee52f9865a01f405f92f2a5cb25d4972852e92eb140c2808974a147069c15b83a721454bce1d1927900494bc60eb829504254bbe0f8869aa5db2624735897ca5cb31a42d9898ca5a700c4016829504262a9420550678746419c01252a5864a33a27f7c083065615ec7f780d8a50f0e9c3d6879aa317027c6db90551cfd448615a82df1da2020c12d8024a0f318cc384918720f213c4342873d1dda46ca83cc6330dd21bac2148eed22361d6435c866f02fe227482a852120f107961c183c31632090c0f288f29c8f15d475f8afb1efd38560c3874b0ea21d3c71a86970e6a1b6c08180329a7f14247234c258c66378c33781b7035e3f2425e802497ff17445ecc5eb1289293e9439048940b18c46494239935208644c989a1254a1ed411c86af0c3e145c2e885a70eba235c45188b7140a10d425d8cc70de64352502c5170ba2169c2438b0f1dae38cc2bb804909ae36e41d3879f0de61b4c89687591b6e281211cc993134217444be90b90d5e08e2502d22920aa15ca10cc219134d0bae0e1869884c317fc3ac855925e9086610c91ef1352098417588d50eba1d8435082f705fe0c2449c892317fe475a175c9a10bce469c85a87a30f4e31d41cb87290e560ef43f282eb0c6218042ff87590066310c5028fb9214a11b49038d3f06c90bae56390d712fa0bac2a881e70c5a2f62130d1ef043226a44d083df0bce17441308939149e1a848d390b50f4e0e5c8528631077a098c074836506c61d2c15d88431901293e15182ff0ba2145c3d1875f11ae20c48d38bb518ea42942b88263109e03ec074907f1c66293c02d838f048a0b2a5ffc631074e2f04622908317fe3f6c6b18751231d09862e88517074e09843cf87470c6a19743028b9f001d09862e88517074e30943cf844f089a358c83f866704c64484007810301d20adc8c54219934e26a42f390b50432264c357896f1342187c2f3875d11ae23548d387a7077a0bac3ac8e1504c224e270ac7a30e5231d439589c90c3e0a8c2218e1485d72b1c86b897d0aa20bac3f44261856a2a249698c42843347bc4c986af134217442f3823912fa18042ff8759006608643af830b05fe242c81f8938843309844d0861f0ba2161446b88a3116e469c5da87a318ea42941e987290de64b944e48651198e24e441388690d66065c6bc82190dad08e630f85850eba235c45188b7234e2ed43d185fd214a1ca439586f313921944663882710d235e436b817104720862972c517056a2a243a992d381e236da04cc3d1013248f294fc30312194a660db866aa4ff1ae46e6431f922a0c7c47e4ad591122b5417652738c6241e2937c747255949b635d8b6aa4bb458c57a437585fa) (ReplayFast.packedGroup 6 0x1a7415a839d0cba1d5c2908753192e25e43188a9d12b6241c4b58985225a056c2d985eb0c26225c4398d8f0f52036c90e4c978cba1d5c15a81ed0a421d4c29a800917221a741ce934b192e12cc02d885b00ee0d9c741842713aa18e47ac890712d626142d8815b0a0617ac8274e83804609442ef8f58896714d40f68009056a0e747408023003e177c2594c97844207b429087570a6a2e443d682b5073a2e7c2ba804b07b23d6c1ed83670062013c77a465d8cba25f24bcc1ed17220ad41ce851b00f62e7c16f81b70eee30a42a0465d97222b149a5453583da002c00481f70a2e4d444fb8ef118d6325c6b1422183da002415a839d151201248578e8083db2e443d6869d056a0e741108f5903da14d49a5865d05be021c42d8c3306ce48d45d386df045a003c0fb83db048205244bc87690ea6147c8024979a00a1d5c28f856c8cbb2e4429a81ed03ee08847ac87ad0d3a0ad41ce83290ed619741718af510b6008400f8c3306ce415c1168753001e147c466ccf322b9197615a839d04b63d6c0dd8edb06ce445c80b800d030605140108c3307b61bc4018849e8a6b14d41108f590e2a1c241ce81ed17221a7442d8427001a18dc7c281af0eea286229ac39d056a4b141108f590e1207b40fb8b910f5a0b7c72e87750ed606bc32e800f0ea6147c2158cf326462a020f6c2211eb22e441ce81ed04c61c4c04191211cba1ddc333854683db14d41108f591d063a847868b9126963d643d6869d248e1c6c2648ebf1dae14fc9a4874d0e92146446687751a4a30544cd81ed12f1491e4ea870f01063d22786c2b5073a09ec0c28c811d023af604189d49d432e443d688550d3a0ad41ce87770ee60b74890801702fe3d6c387823104f6084a741cb910a6a08847ac87ad056a0e7476d8367028a3a0c16f91211d4212fc26485170b4e3afc65f83da9d070ad41b381450eee2d3428c85171d423a5c2a34b4d8a7e150426489ac8a6b08847ac8b91056a0e74011801f04a21c5489090170eee1dac28b8ed71dde1d4a110cb910f5a1a7415a839d0f224d447418b4d18520894126822105ba0b8c007876b0a6a1d4c31d9246969b49740bf824d001e2d3408f8ebd05be18d43ba876b1e1a19a25a6c00f010e009416f8e81098e1dd45a64b91873a1e749a68b9126a317440fb534d873a1e6c3ce84cb268a0ad40048ebd190a00946e780491fc93af600f811f1d012e461ce879b0f3a132c9a282b51d060944614802524ba047c0bf8e808d3b0ad41ce832b1d7a0b7416f81f700fa01cc80b824d004a1a743cd84cb0f391a7615a839d06560b7c03982dd1d7a07dc03e901702fe003c12680250f5a1a74679934d005a08c44ea84930c7e2e429a7ce491eba3d6a9a6c2b501ea48d41ed8ba68d3b0ad419582df00e601f475e81f70eae15e400782b50a3e1d4c34e863f014203d42135017856a0e7480b534b8f5a257a466c2b5073a0b7416f88cd1eb6020c80bd0171db54d2615a839d065242048c182df224201ec041870f1b9e03d4016814504623b6a717c85f1c5d4d1e4398e2ea68b0ad41ce879b0f3a28cc1318715022a458c0d78426a687098c33189baa6830eb43cd533f8df61e2299ec2cb058e04241248850895b12b4296533b8612072c69644dd95621cb426e867e9bc304dc6f08d890fc92e263a1873f0d562e243d0916890271c2431988129aeb290c6ba8888a67328bc34c53378fae1e943d183cf0be21f8299ac3cf02b94cce6b2933182ba184a523c5b30a06291a605cc0b0cfd22ee1e182f9054622ea997c6990eb54cb600f8225190d18ae285862b1111106669b8bf9194e340420c87e0a65714fc2ca8432a653413493853278f661dea76fcda10a8526362a184c71835117676f845d131915963ac856502963bfa992c503263716cc2f58f12972b1d5c5ca4adf856e2c3482a8ade9c0315d41958fef01024c6c06a80d90f5a3802991c7550c62348c7e6cfcd0d35415e3a78ecf21f626b41b392350dbe415a990c74b0e8e0c847ed4eb58e961d240418eb4a63f2a344a1467b8e9619ea578c819024218fc57852279032048431f866f15e3131c2118af100491b3628c844d0a8a206433745918642489a153ca691486140c72d87890a5a092408484b5166a1f0400e87f5117a290c281852d096a21cc22184370e060a9c035803b007222243668590854f290c29684b51b1a0a9c3db4003800600e42c88d8f09b31364245531d8a2a306c2a1844f0bc54c6e28a87570af63fbc2f090651dc24c5e26385e2a627114c2638540a50b007c2f14c53830a0ad41ed8c5306d20e6c07a436f86e20dba90ec3bd174d468628b8a12846b3ab46da92e90469465e3a685230a4a003c0ea8d2498b72b144ab4b6f98b62dba8b7d16f12a5464e4e88944a2df2f2c4b344a78bea129a88bc36706c205147294b8d877a0d847b14975971a25d44b250398e4646327b1c3c923413b7e22189969d630f0c4ab4c398bce16ac6794b8d92ea30e2480c901171a2552070c2b901c2445a550c2a31541338e6e88edf06c532664768891176a16dc284858f0b1a2d7e3c4878d09562ce60808ff895bf052c2b444af809610b62ba87570f020cbc0c4c7b31a81028e3d383cf1d61012e2ba85150eae2d7c3d6818924422904051842d095e17642e8804b0c7618f47778543233647bc42b404b8aea))) (q (ReplayFast.packedGroup 6 0x373c8cd91bb1b093a26190874d0ea214847ed8af31866021a628c791074e0c8431c89d518a201dc74482dd0ea6069c7ccc51f001d3a264ea879118a201dc31c87090e1e04643a882b7001e415434a86db08b210ca60cc14d1831314631c8a0713aa0e9c19082e505be49ec15a82b9001e41546f5869b02be07c4744442f8f220e9c190842f0c7227545038f9905ca0b7c93d82b50572003c6f5815f02460514071840b19e607c46284f99885e18e450389d50f220c840888077022e3e643a882b7056a0b5c00780a9248a180c6798deb1516053a6f5c63900661f9c6f54f99885e275408b80770c720e9c19082dd0ea6069c817800f19e610ac34d81f11516102a217c42f074e04641908fdd1f3245363188fda9f332f043a782b505723e6488392f49f331d443a7802f25d2332c7cc8ebc9fbb30cc602871a885f132425f914d1fba1d3c3a8842f1d553f76011914d00621c3c68d82310e2612fc010811915d21e4419086f31fb9453608c87130e1e12fc01180210f221bcc5748321002e3e9c978823100663f743a882b502063af27eec3a715e60b7442d808703220d9c0268753231e186c6f885ef16c32d9c4c94ae98eaa1aec5314119864204642a984c9097e132c90e8ae9074e0b740d3800f0c761464219853f20aa2d845f8875514c71eb45314b6186420e9c38f8b6095d304642a984c9099648745e084bf06421bcc574836b072245340ea81a70c7a0b840c787170dba3eec92385170a2a3f72923cfbb231e1d4c3ac8fdca43b01ec28d8544a29b2ba41c8836b0232154c2648bc1099612fc007863b0a3210cc8a6905501020b6c00b91750de6463c7ee517586421d5435d917514c53f766f88de58bde1d7446b8a690f1626a2574c11906420b7c16e807b034e2ba40074b618d761602574c1190c76146450981190a32154c26483210e3e12fc31d84cb0a7e0b7c03d82dd034e10cc82a85808d0f17bc3ae4553864233a41d1931482330c8415b82b90232003c6f2868715d21134264855320ce020416b8fdc95d31a1c08c8de517821c5a343c1191bca1d2c15c82b7001e0c847338687178230cc90e871b20ce096c0408ae90e351a1e190844d099230cc38d906704b602047ee4119856a1d2c19086b9023213246a2868716c230cc8339097010214ec6378ebd99e6469a5b0cebd16c11a1e35c84c908a61c5c76e88e516c21a1c040801721f9046635d8119243b12fc265921ca4671ae438b83210d1a1a1410582951d49487615c82b70ea21d3c007843320aa2fc208cc6b90d760ae415a82b70e961d4419083a302321c5c619871b0f0a003c83382970102005c87e868d26064874251821924862fc49198b0ea43b00bc8718165081504661d186bb05720adc1908b61010602044ea8025002e0a5c87e81d70d1a003c981849900661ebc20a813f023137c64c5894f12fe17d45da4de596c20b5c15b808313aa020403d8321001e3f746f28df0a3731b6c34a4fdd899237c60128ae9802e2ba26f2c74b0c72281c3a88023097e3a942198693002e08425b0c6391be237948a6874b140e2d847ee8d04a29b0c8416f914d103213242a24de58ea2146c8dc4d0586423f548af872096c337c41908fd50c721c244ea8d050e1e30a457982e524ce49ec89087510572003c746854508422d8434d873303e237940af8e89824605142054df186423f546f88e89243a2754682870f18520b9409191210402102c0a283dca43b37c435c83211faa18e40b78721243a1324341854511ea1d448dcc519237241ce0d3800e9be31ae41908fd50c7200c439a81d720e605bc39084c90a8a1d2428c85151be141ce7ea86391a0a1c3c6148af324ce1d4434f8d450a893a2635d86b920e60c840198733243a27546828e8915e6043c93d8ba70572003c24c8cd4a43b1ae41908fd502de1c8475284c92372151487fc1a72137146c28c800ea0e70c847ea815f02c22754833816f09923d3a835c0211bbe499225cc4b90dd123a64748d2ca0af038c2d6504fa0220f542085005866215e43c14f0d94fe126c2ff851d0b4e04543998639193e227c4ea816e9e13092c14c49a595f6169c08186091cca13244d24ef5a31e426c2d64ef192b61aac48a4b818bd631d4051454b93ae2ed42a58bea94b329645f549f3812a27cc5c08e6a9d4305f40ed4e838d5e256273ec4c70242178a6eec07d076d19de15589d705ea19dc0e6850f0fd127f65fb89fd267534560cb80011cfa0b1c0848d149adf35bc3784c978d5e1d72561c5a702062b0a5dfcff124b52e463a5877e95c71e8c13887a695031aec79749798a122aba3d4c5f515c5197631987090f3219a42638ddc896725dc4ac8bbf128d08861928a4a83db132429f4057873a0ad45c881ed0012002c02b82210a3601ec16f8e810eee008c213c4530a85088602b8221077a2e4432e86730a6a07b43d6869d056a0e74259885b009a48d421387531a1a0f6c01782411e1241ca213c7571a19015e29a81ed001600245c882b5073a25e402b84270c5e1c243198a8121fe1ea2540c00b009a0b7c3ba87a9960e19a202bc5350f522e4432e867319e60e7415a81ed0f5a012402b82df0ed62a7454047a9873a0ad44bc853503da00245c887570a421d4c54e8427009e012416f877720d5109e15a839d06ce109c00f8e828cbb14d40f68b910f5a) (q (ReplayFast.packedGroup 6 0x41146824477876a18e408c8321074a0e8c40c8391097e1a441888a130a4a11dc8174691872217be69891a6876b032407081f9074620641c884bf076a1aec9108ebd0d761d5431c8311232e284a1dac1f9019203846f186f307690ee639f8adc876b0dac6f289a683f30c841da807303f2003c15b901e83f307e41da805b023203240708de3212618e4236842b08520ee412d82d702de1a444f787550de217bc081918f04563f022f7c975135217bc4b746918c721a443a943b983f211ac214842b08da03240708de306420ee439187350d0a1a4c019820d052e05bc0818e7287730c844c581f9076a18e4471869705ba10a4235800d0c72032419082b50de2227c66a83b924660a5479448e383f210a400681d71eca0ad466a45ef934e17bc3ae8add11ae290c72c898283f30ed40398119019203846f190930c720c840fc873312fe262c34f81d5001e126498182dc83f30ed40398119019203846f190930c720c84471897f13161a5434f86bb03ae07e40198161170d260e221898293171d2c16e497f84b6069c0fa8721001e1d2425f843291c70ed40398119019203846f190930c720c8439186db0e6a00cc47187490e9610cc83982dc91c718e419088e305ba1d44981916691c7058431c832117c2080610092ee87bb0f541b043b58c720c841729267076a05841ee904d03e90f761da8161064203240709067097e378c7ea816f24f6046437983dd00621ccc23584ef1d4a003c6508e81134e4c3c4d486898bde2c6a1eed27b0642499c01983dd052a04a489a43b5864203240709067097e0b946f18fd502de499c31c83b5052a08040f881ff0d2e1a6c71a80cf01b21c8c01988e30abe39ca0fac69503ea1a7a1eec63907720a7401943b58642102c93d83b505bd0ee67e2827d07aa00ca1dac3bd0c720ad47e292d481c3008400f83a500fa420c39040c986420e9c070898b01921c3c4ea871102c641ac03e83e505ca49ec15a82b9001e0ed43c881230772102c7fe814507ba03e424e829c87730a5410081ff1bd6050c06743b5882a103c14a820103fe38146f540c9864203844c58ae9074e04644bf879101923f54172908305be499c93d912f1866424c3a882b91d564c0c1da9055040a15f47269260819325fc3c8832101c2262c57483a7023201f403990a3001e03241dc87490a3e465c2158cf30d36075c6409017234d0ee613190930f0a082c1da874b05ba096c89783b91b9e1a2410c85a68d13405c07a802d19550ee68c78ebc876b082c0078753056a07f421483111d79082e3ac905503fb1a5494692f481930464070807d04c6424c03990a3001e25fc3c8832113162ba41d381fd01921d6482a851f086612fc97992f9019615ba064c119074e2ba40708321131625fc3c8807d00e6428c0fe800f01921d4429182dd19e608042058c2106c6469a064c11901c201f4131909300e6428c007832113160e9c06482dd0ea6096c344912f08650326070811900fa098c84980732146003c15a80c9005e00c47e08ebc81930b5c08c83a715d20384190898b12fe1e4403e8073214607f41dc83b500660a5420580c904150ed61d380e102322ba4190898b12fe1e4403e826300e6428c0fe83b9056a1d2c0b09279076a3af21dcc1d703f22f8c01941fd80e6003c03e8321077a0ff41dc87eb05ba3b1487187510e9627642be8adf0d3e07f493e8aa495bf10a41888d0c93b3415473f8c1915490ee6190820505ae276406b857d0eb20ee24ecc32101860524771875920b21d4a4bfc0e1074e0c844bf86b91866276415a8ab30996419c0128297082a1034064816121c62a9487e49d992fe1ae419083a7204a0b724c5c74f0c7618f49808af292ff03844bf825b036a262c38d497f874e0c84172807d1566132c0128297042a032420a40e1874e0c8407089d912fd27b634b8e350e7525fe4bf80e1074e0c844f68ab30996490c833811b1a1e103a4f6c0e102324114559497f95d204644f68adf0b0625fa56fc75901c20e9c08c83211566132c82282e505be49ec833874f20aa046c34d81f1082927b607083a70642276615c8af305ba01dc12d80251317132c559442f8eb23612070cae902320c84217858301c21d644bf800900160ae42908af30ea61a048ce497f874e0c844bf898b05ba069c00790550a3e42624c5c7590ea20adc82a856e92ff1d641d38321014a052409e840b04020b743a88ade8773147c3a940e195d204641d3832101c20ee467982df056a37c44ec8e888773016c42d897e81c30384217879115d20e9c3c2811906420ee417282dd10b61d442d4924504310ee635c825b034e07d41dad02f0f221e141da85a7225e127437086db0772003a1daccbf043218e43a991dd057200cc007849d02050386574842f002e1ae43c883a702320c843a4874b0d16499c34482dd21fa016c42d81a712fe16b42d484bf076a44bc65f84eb19a2009446080e0885f1e4457483a702320c8421787490e961d64933932105ba016c42d825b034e25fc2d685a9097e44bc65f84eb19a2009424e80e180660384007497f9fba24344bf8ffb131627b469f4fdd99e63a2446a8ac70f4e0ef454483c922293a263b08c518616242a217c3a702320c842178c511d1232d47ee874f05723aac82a92f5005e332c4474fdd874e0c8465a8ae902322bcc3a9885b0c76) (ReplayFast.packedGroup 6 0x18cc2268da100a2003c0c580a50dde1bac01690f285a31c243a287570c32251440785750a2a1e0454e82d1030245f47dc88d11445203e31987090cd218648c3911b00ae203a4a2c6330e1219a430c844d0896108c8c3805720b11d1602586bd244215643a28635002e25148fb87090c3219a4225842320b125160258559128a259c4b649458096156410b89890d7a4884485875714ee156435e9221002e47dc4c389388e8b25143a286bd00961d5c3198619255238148c349458e8a156435e804b120e2c143ab8a770ab21d1402582171e5a07840078031005a09ec2398607222642148ec49318d7a241e31b906e8e8b1af4910875714ee156449b86a7120e24c47cf804b042e005c58581911432083c30d8289189624e44a28c6f11f629141b6874507d525160ad8067177a2a844a24c4b91fa24ac4ab8bbd9a4e140c6a346a79efa1a9c4954b0b9f3e291e4c4890b148e24e249bc6bd2442005c8fb493180961d5c53b8559042e45ba483c04b0ab2085c3ab8a770d7a4884585863322de012c10b8057126e241c49849859a4e242a483c04b042e26144818c4b120d24c649885b3167126160258217130e26147588a7a930f140c2d985eb1e26257a49bc95d1212261c99289369617012c3ab86bd1c0a41bc007455980961d5c31885591c0a2c2c834800e9617156402b804b0eae1af45ee8631244200342368cb71d761a4c31890250e12112c58592d709991a4e89f873b005e223a2acc6310eae29dc35e92210096156434d8d231d7622340e18f2d002e461c6fe895f227e3e7c2b98693001e2864028819118863642349c88f005e4bd22acc7570c6215644718bd08ab3012c31886bd08da28640da819120d23cb4007846f24421d5c0e1869303e6399c6568559177a1d5c3a98e05054201547ce895f1b233644521883122de421c42e8903171624c2843c945128223ec69389289b2320f47be8b5696430ae482a8fcc902f0a9440b43e988c60fa45904c6f91fe140c48148418ad215bc637814b07c6150a23dc84111661f2441e88a30c3a072c7df819d210e11ec6c8525b8a124b8a60bc73f1ae2187c60b52478b66362a60bc94b1242282448444cf899e16b42d484eb094218ec60b42eb88b60baa922c32905bd490e15a839d1cba0d9c0248111202d3136226866e8cfb132c40c8c4c82ef18a444481770cf948e622188fe9f9b3f3434a5237875e007c384862f1b5a458c840c2b7210126ee19389ba991b1e7497d879a977b32348124a09812a0c1c5de8b748fe328243f84dfd8c620ca40da927f042a095c6fe52338e323cb26fec1b51bf9487623692729b0f003431b8d86a3b7053430451b98d7a2daa512d3450e123adc5198a250242309203bc077001d453638a9298a20f18c469a932308a211ac883513590b60b7a897c5eb21694456279860894ef1eb453b496792d6085c6258966a19f1d5c851cf2d15cd420615a82b9221a3f22839c11720d7103c20a827705311fc6319870914661e64090802504b2489c3f850598c661bbc67d889d201a2f7431750258c721adc8c386190e12015c80686690f3e446c5ee880e9ffb1aec9104a098e1e1e6450484c710253fee35b89e29f6f3edc91a818b23b53fae006863d1a49288e31986690cd633ec44e8a2309da1baa7d7c63309aa2a7469a82bd089a003a05dcfaf1a6901be05d80bd006e01ba7eece350d36349488392dc86a31adc1a88a349f8b3cb450241d18c3a188c0e84fc1856a0d9a6eac2ab1baa33c27ccc74d1f1b1bac27686ee945b1ccc5164f6b8e9a147c28e8f658dd61bc425f849e9e5b14847cc4f29898e150a787c07f02421502771c57b0656020406a4ea58eae11bc665902a9d1323949118ff11d7d323e2ff86010ab2323c7b580329cff2ea425d90d315f539ce1de8b409c9b30149a04e05857a3cb259ccdf11672311449c4b3997ba23141ef81f7067e1176698898908ba35444d48deb10f223b45fc87891ff2396a22ec5031132225c43c8a6910e6117479287891cb62ce42c74df183ee37226f5cc1d132537965e589529b93257c6c2cbcb131135661b38361028a0f6a436cbcb12bd05560aa861101ba1344436487790ee2414986895890ef24e4221890b12be019c0ad88770a6534364c38bcb12b92f766688bdd22b934162f5896699a307dc6984bdd83ee26242f581f70bba1eb462c84cb072e2a2c5ee4cab8ba6085a626c363189a04540124ca1872e231462c87ad0f2e1c3c5ee4c81872e0d825c5c2a31715308678890ce97c3221443c897525ca4722555caab1df1059691c816494a3148c5284b87845a48da1e5c72f07961e92574c5b71ab2313a56fc13d02452b7631e81d919ba1a5a4dfc453137e003a2b2d0990aca37da541c66b0cd206dc5414aa589e6181a4f7c25b037527666658efe92ff1ae48a646918c7200c43998f0e88ef0ed431c80c902320c843aa86bb08ee420434889d912fe3e3415a8c450fd60b7c12d804d1fd61c824ecc639097e3ef48dc497f876a11dc84083210d761d543c08639023225fc26489d90ea20ae4007843308da15fa4ecc70b0046008484086391d02021c0268a0e9307259c6a1894092ff11dc84080c9064225fc16e8dc904b61c824bfc75502523354471c7231de51a463aa86bb025218e4064811903ee40bc5078753001e37ac24e81030996)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21f462183a90fc62acc92c8add0466063c0e180a725ea116c02f8a78814f00bc6659274802b072410b8db7053e1d540fb80150d6e029c131831121a61e7c33587532416309a053c1c9042e005435b8db7053e1d540fb80a705aa003416c8ccb1c6a169c2d581872552147408881131ec60b8c02f931e85b3072410b829f002a0b540068db70d6e1d5416c8c430302286216cc29f0392085c00a82d5001a1adc3aa90a885ab1adc6db8755001e40bc08185a713b2332c2368608814f072410b86b70eaa1564053902f020627dc2d340a78d6e003448340158392085c6db829f03ee00540538c330f3e044c2d585ad0a3a148c65f800f227e259c86f40a7839207dc00a82171b6e0a7c86f81c9042e1aec0fb83110eaa310c3a9871b205e346c0ea873b1f75005614f81c9042e1d540fb82d5010e0c4400a83d7014d0b560108c3304d9005614f81c9042e1d540fb8311002a029e00785231d1d005614f81c903ee0c4404382170eaa18f462180150f3a0b7c171877502fa3faa00ac1c9010e085c14f81f706221d5431e8c43014e0052159cf63146100560e48217001a07dc18890b72032009422a91d109fe1d5431e8c43002a05ac38d8f630566139c2668793178e0bdc16c818f03860b5498f85ed1baa305c25944558392003422a859e8e3700b465f8b6c8b3f072410b81f706221d5431e8c430b3e1e4c3bd81c90afd0b566b882d48b3f07240fb84cd09cf13ec01784e516d90b566ea8942853f072410b875503ee1c6c3cf8afd05aa07f40108491184e021c0078eab053e0f5e19489bc853f072410b875505aa07f42478491001e18f438d879f03ee2bf46138eab188642dc2d2859f00420f5c27380331086076481c829e85ab1c6c3cc87750392085c35b86bb0f3e2bf43aa81f705aa09b41d78491091e021c0078eab24220b84621817d08e240e434f471b8392085c3aa84bf03fa1aec35b871b186609743ce8775180a0b560e4823583ee437a0fec1fd1d5a36d4983421188da32da0fec4ed0e764a6c0168db70fcd072628b85d10392304c1088ed71d7e38cc2bd87730ed2463c16a879f03fa098c38a808300f229c42f38cbf227e08d485a41fd8ba2145c0e482111c66463c16a879f097e3b5c2bd81fd06ee231455041fd84223b5c2bd81c918261dcc2e882d50f3e145c719918f097e1c6c12d87770ed231ac7658cb503fa418a16ac2111dae15ec2e88517039238cc8c78c130ee63afc3d687930a6a19c44988c6b04da0b54248800f216e42b2498c5d10a2e463c1bb8aa1184e23166f4926a8a6b047412c82db0761084646281c918261eb42e8909720fe234460d857b0ee61ddc3b480171262113c29a82111bbe044c1d8825904aa085452242118ba241fc29a844d002e425c28b879f0cb6098c333875301ce0b9400781870422291681a8c669263174428b81c915f6169c60987ad23dd2446562897a918b07249a58c128a6b174428b844d089e18c469290d30ea6061c8e241c98ba223144af85a10a6a174428b893103922c4c2ba87730ed2244485c8aa11c6641fc57d80ef148a169a0e4c931132614d449c85d10a2e1e142bd853f162e012c49181c9157644920e4c57b0a7e10d419f92eb0392266a58bd0b90ba223148ae49318ba2145c58b857b0a7e234403f8930962f14d45858b138ba2145c92a4b0b8aea4ada488c5d100122442550c0851d364a4a522ccbf0c1244fc27790b525d632dc00749f799961822498c44f04c6403a0fec00f0c76145c71981fd08523bd2488c51701e20af44fb8de9197e18247d88a9a8b434d440fb8b330f3a15ec80685a1162d23e6199930891ef402c61487151d7122366c0895e90ff0a040ef42278632145428e83df226e0cc44318227111a266c35b896f1312017c41cd30f08ba26a44918deb13260a8c17d887f148621e40ce8839112e23b41638dc31701223618c8ffd1335089e28e8319226e145428f8f2d09fe089c498896f12720a8c401d30f188e264a113c3190ce60cc4431851d0a2a15e42908f2d0ea2006436090db0142437c11381df0066200c339880e900708b42abc7510e9a063c3318f98861b1dec3f886c083cb0a8c18681e48633145418c896e89a334143d143198a3a262427f893911ee0c6448585eb0b66019c693887510fe290c42f8803112e16342c786110c26134409389230626004405c805f15c633e468443198bd616cc28a851f1e5a13fc3a6832f12620c6443a885f0b1a121c2ab88f91325155e796888d0aae392247cc5eb0b66266c58987a3216a1bcc5ea48f791ee24e243bc5b30bd621da47bc5150a3a13fc4af898912164c6c4b74319965614b491c8904844f089c1e983691fd20d82187c30f11fa23dc47c430f86320c4c1878914863324ac18c8910944723e479788fa853f0a1c0c78253053d261e79682291ed5259e0ea8fba901f44bc4c440a58e8a1d5c319870905a21adc0528217101e1fc43d6877312ce2514796851f0a42261c88d8dad113a3e64375849f0e7a008425e802d050a03d43219294930f147c796870910263b4c7c18b07184e18ba4b3c7090c663bb44098d9b0dd125162b4856f0296330c30384eb0dd1203e05282d10eae015c51287750ee641e47c28f2d153a15a42b782b91d5d029616886b70e121d5c2ba8515153a029475f8047142a015c61240a58d6e) (ReplayFast.packedGroup 6 0x1a84062801521f206ac738897d1d7e16c43c488ed116226844cd8bb7032a28f2119c015009e10b4089920283e30cbc3d941ab802a26a20cac5e708b640aa089c04f002a1d5435d808d032a15d400b81ab16d60ca47d387170f664bc40f8821502260e447ab411382260ae45f94113839206c47f88517001e044c1198e310842169c89f81f484673fc428b80830a76009460384fb25c107c628b829708063fc40e489ed03e20b745cf82e51d56044c77a41c98e9e2fcc6db41ab809e06542ba87550d76023400b81ab065e07240e18015135224e411982fd121508ce2ba890b04663d4c04a897c846720f45348c750417268485c81fd8fae1e8a0e4cfeb260906ae027808d032a15d435d8755002a07244d18feb002e43e40fe820f032231547f692e70e9e082c6ac8f9f127206ac4af420b80621d3c31d8b8d08e24ce20fec1fd053600c413c8e9104e907f642a829104aa27b43a78d59107507260ca804f011a070c2ba924b002a15d44d186a7039207f44ae88fd12aa17b45d985fd0fad07f62ba801516b220f441f8a6907061e2c55c83c307661bd485e41c98aea3a4a076c51701da16bc886905a837f1aec25741958d761d543bd8e49065e00543d9408d8af60ccc72440878a3a15e40508e76809f013c10b8ffd002a07dc4d4899321f2021c30f89a0810f029c4b78def12f9013e043804f0329021e04382170d760cbc0e480fd03fa4b6419785250016002402782170d7607dc00a81bf0046007c2c984a1011a0c4400b92f11f4a00ca0fec1c9065e021c2928009009e085c35d80150bfe11bc8898017042a4a2c0df41c9865e021c2928009009e085c35d875503ee005414a8f570392005c4d48033208e4c142ff85732226070c04785a90b622ec4476883f05ea25320e4c60101db1494005802f01d906ae4e783831efa2eaa043c217010e03f40068db70d761d5482a82111d761a4a043c2171b6e003c10b86bb0eaa346c0ea86970e7609e402781f7002e084c19790d8809f085c35d82d9009e36dc04382610afd021e0278087039216ac82281ab0a4616ba043c2170d761d540fe81130042021c0d541c9842e013c42d81ab0a4600346db82d90d7600547c8820b0afd06ae755818787ae003a089c49103f9013e02780090572044c740805b002a43e44d4818711da44c43c44187802a26a443c899312de170c6ab4113802a085c3aa86bb16d61ecc15c81130a4a43e419481f706d60b6c20180171352084c3c581c311da239c41f8847129a30dc17a80db175d044e0278217002a0ca40fb90c105c204741db801722e9013e19482170eaa1aec5b580150362013c15c90c104aa4b62027c01f0046021c83387b2802b072400a89e9009e08cc1d6811303620ca486082e505724112089c1c9002a27a411983ad0356044c02785d7042e1d540fb818723d60a2416a856d1bee36e489342d5875a1de43b98e4c830f07240fb811323d608cc0e482170eaa061c14fc74f046b0adc59041878512072400a89e904660eb40d58217216e061c018846f03b64b2c2768698830f072410b8755188636dc31d861b051200544f4823504660eb40d58113009e07dc4558f9d030e01247f2877724210a2608991ee846b00542ea85d713d2072410b875503ee1adc31887150cd2443c8178753046a332c97a8421160d08d6817823508424a4497a4235a05e4c1c00780550b5d08ce089804f039206560fb90d88227013c00a85d513d22bf43d6887d04ae044c19287ad0392085c3f1823482271054206813f1d09013e00a85d513d2072410b875503ee06540278b0115fa1eb489b8e67149621f4379825711f21a8420a80cb1faa044a027c195002a27a40e4821704660eb4027874f1c5636da027c01513d208cc1d681c9042e1d540ca81ab196a1d4c5078eab051244e4027857920aa37dc2ca930285131adc8a641ab8ea2148c292925d0356003a119c1c9042e07dc86f8ffd23d506560e481f706660cac86f40d18ada379c0684015802a072410b81f7046614747fe81950d6e18c450292c916fe28640c08450832b07240fb8015046644dc7b182171ffa15e428e875515f226844af896f129a264c49180a70886187c1808d671146290c4248889055e2d1c3298505032a0dc42e2834501fe14ca119c1c901fb07dc7ab40a785562532027c1c903ee47aa00ac1c9042e0b5411982d906521aec02780a703ee00543aa800b1d563d8c2928a0f002e15fc4af8c8f0b5215cc06d80490d1e4914109836b05122534485815b186e03f41f74233809e072410b8015014e08cc14f82d500163aac2928a0f001212cc3bb88cb10b61152259c1c903ee186c10b8755030f25344af81870ada179c6b9404f802a029c292804f08ab47bc2d442d98eaa3b2216ac0a7002a149416a91ef0b4d0b5605381c903ee0054292800b042e1d5416a84a109d613a42d4804f0ae607240fb8f632432303216ac4bf1a3d0a7e05380150a4a072410b875503ee18c4507875300aa16b42d484cf1ac600847fd42338392005405381f70a4a38246174187929a25f448590d715d9029e0e4821703ee1eb43f18ab321bd00560e482170eaa07dc14f8db7002a2c0457e87ad0fc61bcc6198ab30622310c05386a102273e7c02f859a814f072410b87551b6e0a7c0fb801516022bf461983110ea6148c00787ad0f3a)) (q (ReplayFast.packedGroup 6 0x2fe45468ae307be04d6309813502b90ac603e90b9076d0a6e158828700fa25f485c837112de0ecc4c983ef13521ecc14d8e6887df24e41dbc69d234d0ece1d9807d05620dc485c907b131207dc8d343b380fa0ac41b890d712de24e4195828712fa3d7472489930032110c5b985312262016c3d68df3003e0ebc659437192720b66195807d0af602347ae80191c950ac6143829107be0cc43d682b10af63d74105874d0c7636dc23080752625082e2bd8f5d1326023457c80191352248c3aa878100fa42e44be867304160ecc16c8899112e0edc4528a69004e00a481d8e3d1b8631f43ea8b5c85b33d744c9807d217225f433980af1a6e184c16c815106e10ede0ce8899112e22944428a690c42194c71e8dc318fa2b8c39f86230bf62cd21d9c9a90b6216dc4c485170a7e269455a43719eba264c0ce807d217225f406c80d700b6023c2a8873f0e8628fc329420b8af63d744c9808d1246067457c801913520b0486f807d217225f433980af086a110423082d90766225c1b88a8d02a204ac1de80d901ae0a8c17d805b011e02b40a582cb25da48bc41988ed04150ece057867300fa25f404689230af63d7457c899308820b6429388a314d220c481d8dc318fa2cd445f8b5d15c61cc415182fb146e34545a74371886a184c30b85b108f2327429f42d5804e0b5216cc883110a228c534889917f240ec6e18b5d15c62cd468088bf05ab00a439842b1850e0a443d689a900fa25f44b78e690536110c4c9429b850e1eb4898896f00fa42e44d4897d0d6e18c45728883112e329214acfd915090a4603e92a0850f01f4950807d12fa1d5405783df0662342c079896f21ae264c1438443135225bc8988e69051317b443a8a4310f23c7444b8bf90bfa2b8c998428780fa0cc43aa90b911f2248c73386a11a16435c4b780f312fa0a1c4c9844318b23e1c34e85a10de616c449c89891bd6229c32a42879326110c3aa894d05560f2413c86391a0e34442d889891bd621d4563885f0f56153c2c6872308b6121c818869e84f3268400a861f248e2622130c2a3033a33da12ac755146a30fc35b86310af62b448838d291fb908ce2bd877e81e71d5479140d592de26244d485b714860a9c972407d80fa15e43aa823315a64b2416c82790032380406a87ad12be2f2c4c492291886005439c8a0f1d56415446040d5846615e43aa8ad30f6625bc2bc823305b2006496486b7058201f41ef8ccd01aa03cc1e4845d03ee253206ac57905b24b2435b8fd306561d54569856f01aa035c237868d08da1a140398eab04a903ce4b78233199a15e416c92c90d6e3f4c4c984431352006403e875515a60cac04f80a104c237ac299898900b607dc06c80f3080a32cc2c98a550b510986050887911da1e9c3d287890bce34c439186f3198a37dc64f91990d1a462a119c93904663ff4491857906623d7457c80190eaa292c4d4807d21be098404389890b6e0a1a043c57906621d543c082791eba292c04382b125d645cc82a86e522ca4cac90380c526521c5a143c57900fa1d543c082791eba264c0ce82fb13520a8c14382cb00b6306c6d280d9098e046c2f14287906a20cc4fa88ed20761e244d086f322e611b44a242619e5e0f7c4b781f710722622119c95f046615e403e87551ffa1e0486f92eb04f2381482a826084f336dc340809f213108ce49c895f05f23f64151807d0af21d54199892304f21d3c31c86310c7a36dc4c9809f033a15b42b7823308de26a400a90df0c0e00b40a3814d153509e64af83330af201f43aa90df22e611b4130cabb0ad108ce1218383192905f6168801480fb01f4198895f0a3a361203ecffd124614544b78f2d0a3a14843a884ff0e9a15e43aa8f5d13262be4221807d01421584130869f19b605f40c2823326220b8408e89e51342187c1438a4b04f10a1e0e1895f0602314c7ec8dd5129909e64d490f9138908ce28e823284c314744c482538e462f12119c2271b9101f628a85791eba3ff400c87550efe1e0428e89890a421d4486d80d501ae01f411982530ad611bc342886d04ab10141fe816108122bd40198f5b050d094e28e874d0eaa05048ee86068467148434693110ad610146f341ab874a102a0a9c96f058208cc48581ab00ce1a8435d86bd1336085c4c9861d1312110c69385b30a0621dc3e587b9102e1bcc4a68c5902a626a2119c96f0466262428185b30eae15e47b989931bd621d47fe899b0c3a1f3a119c7570af23dcc10b8087009e3c340948032835706ac160875712de242c03382331cce26a48988153131207dc4a68d49054a0dd20a9c5eb1a4e290c43c889711da184c72d81530712028a119c96f12160b044af90d9165a07dc4d489890e8a21da0d5c2c106660cbc485895f256e12bc4b790d903ee4c944c440858f0200543bf87b3195a06ac10b8517214214fc2a18a15134244b402d82171fe242843508015133618941198191113a096412981ad1ce242d43d285e7077a01649028365241e0214007859d017e0d84981885708b624bc5138918846744b485082170a2e005485a87a50bce0ef402c920507263e04042800f0c6a19bc12b920f017e215c85c41ab842e145c3c090a10a7e3fc400a877f0f6606dc3f591bb00b1065602786c082270ca428b85e10af60204770874b220a2cfc170404f8226013c00a87170466) (q (ReplayFast.packedGroup 6 0x3cb428f8751042e4aa40c28c532622429c3d28ecb1f3244b20b3c95f00fa036410b898912de26a42dd850313362c64476883f1861036603e899b0af605b449c818701b2257c17c81e51312145c1498fd9044e03144ce8993032a18740b389d5114a090c4d442278af601f44cd816d127203644af8fd905f2089c4d487b304161e0c0e583331245089e2bd81e51312145c149818700fa234400a85d113aa01d46548e7e840b266c41f88851ea639d40478da112f9079643680d9830e05b449c82a300fa266c2bd833103ca1e0435080d90d7a11344ce892321be203c4c482fb040a25f428a82bd09aa003a102c5eb0396118c2848e7518160fa4445872f108a37820f2c1e51352061c03e899b0e961d5c4be80d9089e08144c485090b6e39d46a18883044e2532102c1870af6081406c844d089e1d5c85c807d0e9205b41498025052a378c85a4295a4de443c12c81b3049a003c78190de852701fc2e98540840b1d5c4be81e5030e10d403e899b040a2624062899d0de6264c38b83110e463e82102c75712fa1d2c0b6893903ca26a40c382a300fa266c28482050c3a264c35e844f0b6e39d486f8883044f40449a342058d42266c3ab897d08c61d1c55788890e4644b445782b11f7e1af449141e58662061c0b68939054615ec03e899b0f5a44dc6898ddb0f0625f44d0912d13121a842848ac0830f15ec03e899b030e1ab40f289a91dae262410287ad226e344c4be89a108c6142431287a8840b15ec0f289a91dae37220f2c187003201f44cd86ad08c205b449c857b040a079402d8da50a86151c113897d0e9a13fc28c85b10662118c007895f07060a4c473882f0f1e27ec5d0429392be266c49181cb054622b44eb87e90cfe4a5c74f86250e460ef438c89a083cb061c0b68939003211842bd81e50a8e089c2d883310411079603f81e500fa266c0b689391176257c6318187040a1ab4230829483cb061c102816d0f0a006403e899b0d5a11842bd81e50eea1d9c113805b00fe437c14a85151d7e0a4c042880e85273f9c6f184d505262e7400742959336248c0e5893912fa42e423190b51952378c3378191113a289c375873f0e46302a113cda51c9d07960c38205124601f40b689390af6089c2d881e512be0cc43c0886321721d1c3a490b5220219a2113c16d127215ec29f85470e92016c3c088bb0662257a102c16d127201f44cd892303961ab44c980d912be11ec7ec8e9e830f05b449c857b00fa266c102853f142a150c2d8805b052a264c0c38dfb0536089c4d4429b92fa118c76b90b91312142471641878af6081429f8a15052a150c02d85b1044e26a40258ed712fa061c4c442958af61af47b9874725a24084334422782da24e406c82099c82257a102c33302da24e403e899b0af613fc3a485150a2e1dfc656897d1312264c30e81871352036477b895e830f1eb414a416d8af60204056816d040a150c3a88519030d0816056816d01020cac2bd807d133610d410487510e960adc5c88ee11482003c263820505ca0dac3ca8af11352268439b8cad132508160d882051fde0092104c081065615ec7b7871f07ae06c4007842508923c3c012416d8af6002400582b90a3611847b68ee1036a131c4df40ad81020cac2bd80191fde2e94771813d02da08240568e4b0572113c38f8adb05c108267008b9482db3b8c195857b174a04f42309065015903662bd807d06620a6c0b686c1044e008403f81631e9203642e981210412262480e920e82db0a6c198807d1336264c2bd878110c642e43a3874912fa2d7455884631ce21c8c39782b108c214fc2a1816d010238b449c416d8a12142c28689891fe2488c007816d1dcd0ac657d82b085370cc403e899b13261874352857b0f5a292c89b8d13166625f4896902713124bfc4bc422780fa1b04113811322c217ba143cd431299089e49c82270e8e1d243ab897d00fa266c4c9857b053617b45ae92e30e4614244c48287062214fc2e78ff1119e234c91180590b3a003c8088566862303144728e96850f002c81e8460844f01f414d8287044e262428b875319522d0c23042279272264c03e899b0bd6089c92d897c844f01f411382bd19521d4a15ec09f1b42118214dc195101d0a465e28988850f01f42bd8939050e1d443a78291052614fc57d829b0563239474b86e88537330c6cd85688527178c25e84cb0dd20d5c4a2429180fa15ec49c82871352266c4c9861d0d4a0a4c4a68c0105210a4e3a8874f066215ec26a82bd001e127414d8fc70a8214fc2d691ff1b4211244d6835b017e0a4a14dce890e4612742d88ff1069a1bcc3d187890bce23b496588b116e10a1e3a8899b132625f485c8e7116ba4b8c391850913120a4426a82bd050e003a148c74f00b2231c4678310850f2394911923e8417224c74f4135839624e41518b57107a2224464861d13421fc44c9408d811a0e7c4f38d2e811b1e742ed8c8480fb0a1c14d887b13ea01f42bd808d06e2248c09a89a90f660f7c198820b1eba2be431c89932076268209ac2870f5a0a4203ec07d21720a6c521889710ea21e4143897d015e25bc86b82b1127204d44d487ad12be2e144a683b383ee361209acac715fe23b45fc85c3151a2b8c78e8b1902690ac603e897d053621d4563896f15fe435c85c8a43112e21e414380af146e0ac44d487b32262) (ReplayFast.packedGroup 6 0x310c30082a11ee216bc2d48a19001e1b6c2d8811b032201447dd814f03860ef41868973127a243c96782fd14bd0c363c488ed107e0bb448582fd127107c672481f114690af603382fd11b50ae624d87331ade38d211cc1e504710a6e6f180e320ae16a436d8e951a450a5624d8690847301cc4d341e592721c240aa806503ca4374113c95123020bfc5da8761217e23543ac89d70f4a33c439181c320c1079603286f303ca250417f8f7683cb2cdc4b741558e12019437981e51352266c0aa894c83cb01944d3894d1272085c79786bd095e3d5a0e3c605001d055649c8f6911da2a5c354875c81e30c2449183050616257c070890a8117145c24e844d177d019603280f103ed01964d3808b0bce1e9c6f180650e121ebc09680e90de60ef40e3836b06ca0d8c37087510b5a16c45fd82f702aa26ca0e3c065025a1bcc3c588ed152e24e46f1808b0e1204b407880fb0de6179c3c588f111362c9c57191311662184c6b2812b02b903c60458de301d21c34078412d8e1226a2078c5171fe216b46f4849d0dc23ee41b483671b7a2a740a68daf0ab61822045c0651bc603a4386870b0e121bcc6be808b01e2190c5c383bd06d6404409085a90a3a268c3d390ab1366322a078cde301d229447dc870d0e123084078800f1032047c29283a080cb378c074870d0e163b3c0e38b870dc201942d78a512059019638681c70dba378c074870b1d9e2e1c15a9235048200cc8178a7f025a3eac2778a9d188a01948b18ea1064a198c99741c78c664abc90f412d8c6604b4385826523e503c6610902f093616bc08a80f1004a2eec00741878a023c720bbc2a3127205dc15083a705ba0644579805b134e1d040c3896f03ca235c5218bfd0b6626243cf86f304b6071c5b38993035e18bc38992b9014d071e4d381c7132626c435880c91245071e0e389a683cb269c15082a312720e9c16e875d1096071e0da81958d6a248a0c3c2a312720e9c150817715e6020c1a081870d4206544c485eb216a07244258263150506561a08785134e1e7c1318238830f269c1518939074e0a84579808302ee0b740c887410f3e1bcc1318b6082ef0a841518939074e0b7457980a70b62016c4d3874302da25bc5268bfd0612290c49188d7188a1a1a0b6c11f1852174403d824d202d059e1d38ab30f36047c489825b13aa132c7f085de82ab132c207840d0236095c01241358d62270a06ad05320e902c657180b0813301cc4d3854907be02bc2be852701aa248c35a83090eca235c46e88d511be2a5c4188865158e226c04c89a921722ed45ae85fd15c6253420c813522c224e41518199059502664918073134e0c2435a876511be226c46a8ac713ae235c41885270a920f7c3c290b9176a25348b089390546026206ac0730a9215f457080d481b318c435c80c91b99035606c8549217201f42938073134e0f7c4a6916112720bfc15180d511ae235446f883113ae2b1c44d8099813201cc4d38939015e2b8c09a91a5059609140aa838f109e214c3f088151b250556082810d0c2504d65718d9d026a042c5c1413580da1fbc3f987e11022364a06cc549217201f403989a707be02bc06a88d711be2a5c418889b17f217f45718bb51a6e34044a6916112720bfc151838918fe322a06ac9a70eba1d8442582ff0c6224e404fc11924fd01f68598073134e266c3548549217227fa039c0af00fa266c06c896f042e262428180730af225f42318c6d0b6617a444188851546290c44c899316e6027c06a86110f5a11f409a86bd161237b209ac92313361ab41ef896f042e26242d9846318da220c5218b73087e10dc4428899110e22cc43985e91592140c6c7858d02ee03fc01c87b70f7e20344358155026a122c09886c72581055601484f70c29027e06c896f00e615e44be807d042e26242d9899b08c631b44418a4316e610fc21b85e9110a22644398ac9013e257a09ac8730a06363c2c6817700721efc0e3886b0fca19fc393848a813f17a42d985031b1e163474e8bb71ae600e40aa407380e601f406c82171312027c3d6886c813f01cc06c896f00fa085c4c485031336027c3c182f706660cac1988923026a257a04fc07d01b2085c4c4807312de140c4cd86a1013e1d5c4be8e750bea37b44418a4310e6457468385b116e637ac2c684350d7a28942438812813f01cc06c807d13361dfc6fc8ad306620c34446407380fa036410b89891336027c44180731cea25f2039c073259224e4431833102cd027e521807d01b2085c4c4896f135216ec28180af02d901ce04f807d01b2085c4c4896f1352266c057819512fa0a1c0398186832b16ec23185f5094e2b241538882830f24e4151833100fa036410b898912de26a42dd8503133602bc3ab81531006248c00c880f0c66072c17d8e0521b6023c7a9883d148605b6153852e80e71d5c19f833107be01f406c8217131225bc4d485bb058236ec15a839105be117403981af1fce428a04fd15d00fa03644b78217131226a42dd895f1fb244ec4cd8a8512fa1d5c0b389390bce17dc2fc816d0ada023c04f8ca915ce25345b181870e5e1f920c3c82316c619dc473416d8e9a1d4428f8f2d02da11cc2b580a10066261c66e81a7035e1b020b6cf2d065605b43a88187044605fc11682e11bba0b720c3c7510e9a155c0c781a70d8105b6018802f0a42)))) (q (q (ReplayFast.packedGroup 6 0xc3666f81af21350bee2b887a4857f38ec8c489e0857b0f143d242b98be604ac30942a78be63c2a14dca43054e396214cc73f0e8614aa14ac63b0c7a466a09ccde3150504ce09981392231046608c8dcc852715046cb807484ab426c3a942398bda3262113c7850901082e35589fc840b14748cb41f181d610ea0f2cf2d2339038e15b80e281f3145c14940f58a46273203dcd110029003e03d800e81cb039400740eb81d6003a038c071001d01d603a800e80ab0154007405180a2003a026c04d001d0126024800e806b00d4007400b801603d2054c00b01f1022600580a88013002404441ab801203d20c7cde31f3105563af86ab1245043e19081aa811701e438486f301160554087818e838f2b5c0e38956831f04b4987897513521e244b78cf311da367c43c8c091d8d043e38489a90e1201e40aa810f01161bcc98786bd24421e24476887912de242c4c48e5900ce24e20afcfb91539055608786bd095e01e438486f31352266c4c4897d1cea3194627412d80e6242a087c70913521c24087807901161bcc02f812d0f4e01e46f18cf305161d5c2ba8a150cc23ebc5ec412da61e248c3c4893911da20fc3d382a305f627c498c410f831e1c2403c808b0e1a378c3858633077a079409682050bba437c8088c4903e234d422881552236002c2108089021e082c20581230eee1dac6dc856f153a33cc1af9216821f13f498786f302a2043c0af920d04561b7401984f50bce367c84e420b8e1a1c2c31990111892104469a82991c3209cc88d86f0840b04b41de818f011601e43868de30e1618cc33090df202207c4907810f02be0d8c9068fb904561b84019930308d2390a0f8c2991c3209cc018802d06c21bc43038751161a2844721412d877a063c045870d1bc61c2c0b1812d21be0cc4808840b20d60a6413987670ee60d944d69088825b063c1988de302c600640f283bd0e1201e4045870d0e16218c2ee8cf3234e4044096840b18ae0a64139920c83cb209404580790e121bcc31989a91272248c4cd80731312072c17d8e43189e1d5c70285150aea23b4102905a831f1c240458fd9031d071e7438954831f26a44af899b00e624e4491830f0396082a0aac451084a34d2029c053015104b60919091019d04a61df885881e332c447e83071229039e4d4894d1216257c6b688591311038e0d7818e816723d465d800e811702cc319808b0e163b3c03c80e3219e2332071c2b50c6608b40d78c4921ee3562059c63301160ad438592b51d9e1c2403c870d1bc61bcc952832505be016c4d68363261e0ef4059875719e62f84476909c81673e145738f2d21e1022e03c8de30e16022c04180b3254a0c941d1875105ca199c50a85751d7902ce0458de30e123d8c3d990f10aea14546a086611429022e045870900f21bcc05980e70d7a038a073c7b32372039c3be40b38e1226a438583a3064a03c4150808b0e1201e437980b30cc60b9402d812881670e8c1928781261e1e244768ebd234e24dc2bc8129257e016c1728191025a0554059931882ab17ac48d40b3839602ca096c5eb120502ce41f8821060e07ac05982f081e3022c38480790e161bcc31992b301ce371c07883a305be016c4d48129a61e1e244768879234e341472c898881e34acc87a80e7864a038e4d48c690f1223b441f9296811701e43ab8ebc80f31c346f1806500f2038c07382171956145c1f380830116199c2a0874b0ee20b82073c0e300f201943868de30c66039c3aa86b7011643a415c80f108ee0c947ae8ecd205e003c24e8129158615fc00c8cb90c12050408f80ce81e31c34032807901c61d5404586b701ce1c243d982551cc5038e09680e3134e080c078851d038e01e4032870d1bc61bcc0aa88d714d21e2c3c4836b0b623ad46c391a70bce04a48e285a8838f03c428e807900ca1c3431990e90c0a003c8dd812882ab475c3ae40f181c6080c09680790e12019438686f30eb6269c04580f11d9a0bdc3b088d714d21e2487883c9228903c6319807921d20194386800f093a04a478f8cc1197e3352045c6330a2e022c47a81c681c704b403c80650e1a039c8bf807900ca1c346f186f30c66038c0788c8b1eee0dac4a085171fe2022c75a916681e32e4c185830511f60ed449f40e380f21c246f180f101c504a62918f7081c71bcc38480650ec2235c53487890b6223544eb8c8b06d601e43868de30c660aac1e48bb505da179c0e18f112262145c1f38eb501c6428469240e78a3a038e31980e3093a3dc423691ff240e0a72071c6330eb2310c3028ea880f31c24032815500f204a44d590dd044e24f203cc63302aa038c28b870d00ca022c7f88de30eaa1adc3a982b91c2a0afc07380791afa1504846829b0c1104a6071851700ca378c3798129052615dc4a6917f03ca2b8480d41e59c222b84497412980ca437c38680e31fe2145c0aa80650e161c243198edd025238540d481d5140a063c37085811efd04a6386806501c6022c7f8851702aa378c3198295001e039c03c8d7d0a82160474a87591d823bfa071c70900ca1bcc0f2823901c626ac4a7893b12e20af448640e38c661bcc38480650472055435b80e321ba017c8aa8a23228a24a45a5806711da21e4419853317b62e2a071c6f30e1201940aa82390c661c3435b87550572378c094803301c607c42bf90690a3a) (q (ReplayFast.packedGroup 6 0x33ec24d8a4f08e215ec4a684950a2e03cc1898f2f127206dc0d781f2862706a40d981f3804a47146be40f38c664ab467d849b149e32fc74686eb0e7a1d5435b80f30d36459c0f98334856718cc9568cfb092a145c3d987690ba24a3c3a9879f0bce32fc1a982b30dd50c1e226815e85c30204170430381823682175c5150aea1d5c815856f0296109a140cc5d0e7909e603a854084eb0ad4059822d13ca2e1a130c6eb0dde13b424f41eb8a5a10d4259419b801e0b7a0a9c74f0c7a18ec0079210814f14542ba8c1b0876150a031c1eb225a1d540968063135200544c480a712fa02542fa85090aa2222c4228ac512be399c53182f712722fac64d894d077a2f7a053c063135200544c4912d0eaa07ac2f580a70336054c49c8a6300ae33220cdc063135207ac8968755002a2624053896f0a0617ac391821100e609844a680571f7224e418c8a05033509860968923060e1d5403982ab1ae6298c52387b10c1d029e03189a9002a26240f585eb1a821eb48ae406380c625bc09680a71272019c4d082a304c207dc4c48503155639643648d4684c304b417e82a300ce1e144a68d492212133c1e488331ab5076e5248874814f018c4d0912d0eaa1c8c053863117a2070c0ed895f076604b41818fd9129a09fc15588e906e620fc6ad41db8e4644b43aa81eb014e18c45e881c300c604b403983250f023b341308eab1fb6248c0ed8307005a09d4140816508160dac1c8911f129a23b415583c9107e0bb2053c12d014e25f404a806312de1e1487c8f5703ee26247358c651df1029e4d089930c3e0b04031896f225a110c13c804f065239244c484850a06362c59c80a684f3264c031896f0886268430f878521f22be48fc864e84c301cc273857e80c709844af806304f20c941758885025a25f485c912d0eaa07ac391809519ce4bb422d8695196e348c3a7863d009e003c46542eb83d644b43aa826112be09e4192878100c642e43c288ed234e0e4415a81c905be0c3429d898908ae313a13cc12d03d644b4031897d2172268449c872308a20bf404a883f110a3d4c175855480c707ac896875504c2257c3c289a10e521cac0968a670aea145421682f7064a248c49c8451054620cc41f80631c6e1f5c3f088f114d2226c6b387a11a6e2cd41c48d3284c31e14896875503d60f7c5859326844318ec31e800e83d704b4896875503d609e405c831312be00544c486b713261aec35089a11246187c2f584a70aea088449c82610de631648d344a792fa44b405c8015131207ac189895f0d76248c2f58a09129a015c5ef8939077a055a189c3df017200546e441eb817200544c4912d09fe140c284896f03d625ec68685750d6e1aec3aa9137044221048da846d0d0245ca0f5c0b9002a2624281896f0a121d0c39f84ff225a1adc4c986bb0d421cac394812d124625f40088575094e24e40ce83131732207c41e81eb1c6e071498544a7817200544c4912d0a0625bc284897d0bd615d43aa8057129a08846b9427984f202e4253893900ae029a13cc96f225a1adc4c980b9088609e2253c96f225a1adc35d819a887f30cc646419b80e6138a0abc12d1312055c4be41698b6637aa0abd1c71a7d02f628482fd05463baa05cd12d0d6e129c4c989a11352187c38b80c521f21aec350872b0e5204b44918011017225f428e81691e02331c5a8819b088625bc2ba8543087e016c3fe830718ea02f43f08157166905a605c897d225a1adc25389a90e2e031487c89f511de1e242d88ebf226102e64d0812d225a1aec4918011094e26a435b89930d422b844a681f70a2e4bac5628307012a257c27b88a9114a200422880b91272016c15a816889ef40ec7808939032232ba253c9a1135244b435b86bb0d42264c30f872b0e5204b44918989132643e42db8c4f0bd6129c27b88f1114a066c44d8b51054e16e44f044fb92ae16dc4b144f7a1f226844d48b151e01139e391912d08da348a267c3791ee912ce35b8d1c894f2264476878d0f12092415385eb014512162ba911c890307dc77942358eae18e46218eab046a12742368739260501de03b915088fb11f491a85a90b5a13ac019447d81de27e2222c7510a7d0ebe1db87e10ae23662170c26d036e36bc2a182df089a3aaa136c2e104da0b921d6c06d00021112186d1a103ed09b63a786cd1d5500a60148c29075a11f2014c30d04da098c04183af0a8a199c226802884db12041368a87074318dc1d04481861a1514136c44f04d911f62ed8c2904c606dc23e82e30e9e3134755447d985206dc2ed82630a7a19bc7e883a088f716dc601447980461c4c7c444738c7a1d4a231c1b3041d109e1f192ab084d118608e836488bb09441b244558b7e1f62228c8ed18ea1f5a21fc8a314d2193c3c4843517fd0a6e2dd829a81a3497c068443b898e3bba21bc5bf18f510667a29150882303bc4e943ef855a18b209ac2ab061204d20d5c3ef028606aa1f7d1950286002a022c7a715c61f84098804487d32ac43968e5487af110c357873f1e0a2ca40ce819f032e354c3e88b35096e12c4299848500ce004a1e2c6b904050efe17f82a3026d0ede2fc8f3a876b32f400743a18c6a003a1b8c5b70bd2225473a43578226085a14cc197053236fa188c5d1229d00a675582e28007140c2c7858d00060374014848a861f1abc64b8a03198d) (ReplayFast.packedGroup 6 0x2e63aa82170e961d1c06f80f5002a03cc05c86f304ba094412d89a902f20b74171876f064a4b4422684e082f3018c3a5817906ce3bca0bcc93901b605e48f4894c82f3018c3a58b22817303cc07a801501be1d2c3a392ad036e093412c81790cd202e459190e082f303cc06f8747255a06cc12c824d036e1d2c0bc836721bd05e63aa821701be11340798747255a06cc0d681b71e8a437a079c0f501be1d5410b87471fe206e407992ad02f241fc227844d004a471407481a921bd03ce06f80f503721d5c3aa82171fe200543a486f301e641fc2278b4d004a1da43b880e90626304481b4313929a0f2406d875721c631e44d1884d127103ce06f80f503721d5c3aa82171fe21d2c3a487471c6214fc3b4876d0ee215ec33684d706ee179c65f85ad1bd200cc25f84a1029a0504079800d1536103c19c41b98eaa085c7f8874903720c4c2d6907f097e47d2189c7570eaa085c7f887490e8e2d343b687711d9a0c4c1f38e3113c6012481b8cd30b4d0c4e3a5844f0cce3b2a0dcc755042e1d1c95681af02f2428483f844d238a2a0a0bcc7490e8e3ccc33440f581be1d5c3aa82170e961d243a3807902f203d47f88a611cca40dc24a80250372020c0d78379238a49346be41b98eae1d5410b80df0e9201e43a380f51fe2399481b849514c205e418980250372437c81980e923b6190a07ac0df00f205e43a581b3036e09340d6825913be114486f40df8eae1d544be8e7101be1d5c4be84e7158a257c84587570eaa085c3a4874709d2008c24a8fcb1ca22ea481b8cc109de132450b8e3101ea0122274c7570eaa1d2c3a487471e720f4c1ea80332502126c8ea44e78bda1d5410b874b0b9e2b844a6915d15163ce206fc755042e1d243a380150ba2037c3b48ed715f62ea42d6871116990c4e3a58749062606cc0d4924d0b4600948c8915089c3003c84b874b0e8e356487b8ed889570e441ee423b8d821df20d5d23315cd034e0b080a101a501060d5856e807f212415589d1176a0f245f58e0d026e1384681802b008200fc4148889186e0d2c11d86d08307060c980863503750f361d3906b079a4d0222fc2731e1111561c8924088570e9c1a0862f1fa510565718bf9266504061a1834b020204ba1e6c41504ae41aa1d6c5b7189e1e342c6858f049212ac0808ea286f340bc8e29150869300b46ac41db9b1a025c0ed433398aa4b7c37542fd872e1d2c7c3867d0f350b3687f8f6e858b1d742d98503163d09a63a98f2d085611c4274889f0d2108f6319929883473aac2a9413386421faa089c33301021c7c77081130a863c3c98b40df811a304a030c75500bb1ecc9364043893a3ee201ec45f1551009e030883114d20de43c6802705fe0b12013ca691ed20de43c684b7007a091c42482a50f82202c79781e309ce222402e8027000205c41a18349079a037a013c03d14d23da412383790f1a12dc3ee88290fb2206c3e0880b10920a940d18b4504d2010c06f8027026214d2030ca6909da3da41bc878d096e00f41528ced0b0a31f467584e7111200f45348f6906f21e3425b82470f82202c276884905820cfc61b804301be04cc5da405d807a29a47b4824706f21e3425b852108a900f653483790f1a3da425b8831054a0b3402e864502160184751803d109222241e486cf1f2d018653482a51092146a01ec831054a0de41668a690f1a042c7b48c0f109214a401e8061047a36ac1a481310b16037c40487f305f9018601e8529021612dc3e087f505f9017641882a506f20b34534878d0216303c02e8529007a018417ec2fd00d9018653483790f1a3da425b8849054a1fbc3fa88050f8208f46d58349079a162c06f405d90620a941bc82cd14d21e340858f69096e303c276888900c20c5c02e89951bfe4892030c2a514d23da466286c710620de41668c0f09da0b0403085631329018653483790f1a042c7b484b710920a946e18dbf0f821f7440587f510520eb413485bb00c105e631992ac80c329a42e683790f1a3da442482a50a52018444480df02623e5c55f84f702f1148653483790f1a16fc7b484b710920a9429085248a6b35dc7cb452589ce2222291c5bb12d114862c5850f02e2430a273c2472096139a28dc3c91b5513b6424883114d20de47b4878d096e13b46e18b45025a28ec2e487dd0f8220a44058c3707920bf47cb8a291b6235dc27bc02701bd13b628d8a6906f21e143c685b11ed21bcc27b8831054a0cfc51d89931e5e1af421689890a2e13b42a2844f089a147c31983130cd6330465f91ac8a3f018c4e8451b8f0a13dc28d8a811e5e10b47d4451b86f229a47b486f310621adc318866b0322303c17e812c896712cc68b92ac89ef29a41bc911e89db016c1668191255a19c4319909689cf19246b5441d883a35fa271c5bf14d9129e7f8882b1ba236e442b449f9976003a22bc37314d911467a28366887740bc8948d630b590c4e31983132559109e3848a331b5a1e649138b068767495c3cc4353a05e048408e9057093a4542159c0750a8507ce006864104c106062e8879e81e709646e240c58c664ab40f980c50f66174446885350f3d031631992ad19f6293c28b81f3018a1d547768757092a06040128ff101f2150407989ad1af906064a681b3036e017a062c5170ea606048be88d10a861ecc062877a83e715d41598633255a))) (q (ReplayFast.packedGroup 6 0x2752136c0310ea63d7c71a42518ba240da125c751059908e643489c8843311b469041f181020c9c0da826c83331d240cc909a83b7095c231419983aa3faa0a5c08307424a74012414180fe048a09fc14b1619040e7a2843a81e718d431b930081db01b453b40cd83320e2461540b9834e04ca032c0951531013e28b802d01de019409f800d009e040c05c82b5153605340a48b0f1afa16bc89385b10ba2173c1cc84311d663f043a98539049a01b44c5856b05ee268c07689b88173040c07780b90f0a174400a8219161d02e602791ef005a03bc08180cd027a02e4027813f001a00bc28b8b0f0b5e174c608843104aa0504079857b02d6053c1de80630f4903ce28b854300b603cc8ae4141811215ec08e87b3172104f628b91ff224e40aa066c103019a019402780ef0a2e00b48ff9127161e16c409e8759220626c487c8657134d04f652b808f014204f485d88d711aa29a44eb818d127a38fc91e413d9356258449d91e117e9040e09f851720fa127431f81031fe208941a6825d1c0d0336032804f1372440c0778125019a179c85f8b0f0b6203b658e818c819b2fb44dc91030f46452c3d3892d0ec2235c53487d6809f04fc006806501de00b428b83d50822076c54d874f0e9603345878d7d224e16c42e885cf07264834125814102c204f4076857303e210342c08773009e08e20f8c15105ee07c4197877904733f3490141f183e2063447688f1152e226c3b090ab0c2507c64d590bf11b105061ea841101de033458785cf241a35f412581db0ba200bc28b85af18220e4c09f800d029e413c205811d01da1ddc3d7411d818e03042a140cd83b60f54208813f001a03bc28b814103e2040c21d84910a8a14fc08e9011241a007c1258f47019a102a0f8c13f001a076c0a083d501de00b454d874b0e9e17447f885cf07264834125904f081607c47af832f0f5d081e37b933c83e30504300802d24061ebc90789ec83cf247c4e341db87aa04fc0778517093a040c7e58ff1044a48320c6ccc50f1104fe09f80ef031a35f41128b0f1f7237441ea83491032076c3a3921a83b703bc0c68b0f1f7235f46e883d5027e052428b84d522a214e42b692a081e7456c56280f2831b04fc7dc8517029a052c41581e7020504fe7dc80ef005e145c929814d06d207c40c6813f01721d4a09fc5171f7200bc929814d01de0da40f8818d030a0904300875314de1c8c238875b0d320dac03286a10432439c4768a9724110196077802f0a2e076c09f80651f7208e46e883690e8e3fc46be81030296079c25081f1097e05fc95641e781de0d8c6e884950c860d4c012406583ce01944ef8a61044a3fc20f3c44d0c6a00340ed813f01de00b454d82b503ce04746be41e7a5a20f140f3411d801a00b428b8ff10462040c2a28e070922403408e90110775076e077802d0a2e02e47c081db1fe235f4081814d040e151411c8491093a0094118811d1c0d08e67c0815f03e1081e28b844d02be41fa0edc0b901de145c0ed844d1f72057c89e8dd083b7145c05c8f8101de076c6e8874f056a4b4435e81e7845e19bc12e845c83b703bc28b83bd029a2c3c0f386b70ffe450c89d413f81de05346be8517047209440f382030a2e05340778d7d047209440f383c50a860f5458781db029204fc10391cb0b010946077814d1afa052428b90a1227a11340328fb9221e4542103c207140a11b47dc423981de0f540a68b0f1afa076c28b85390a7a079c1018239078a006419b927c8473145c0778d7d161e14f40f385390ba63de47a380ed02be1a0c8a141e7805e4b44313863524a5076e2e78eb3036e3b445cd853d07420f1433641ad85fe294a0bac6fd0df62cd20abccf525462492089c51708f903d60d78dba80db055c0ba81db2586076c0ab817501721d5c679875503ce255c4ad84fb0a1201b44a982fd01ea221473a406d817205d40f38957035a02bc0ed875719e6149c089806d1255079e56281da822706b42bd81570e961d2408980ac835b05d43ab81571346076c05c8cf30eaa08e462d81e7158a16dc4ad81ad125508e60ba81db158a23f20f3c2c103b605d405c809518b62b1473588850471076e3ab897c82eb1d5c4be815702ea26a20dcc223004906b61518509176e34fc0e388830c3a29a443983ac82eb06e428480b90eae33cc3a585b71a8625340ba8e4516e905d60dc81db0a4e06b41ef80b90eae33cc036c5b700da220c4428a6911321e3423d8b8080db0a8c2db81c70a12079c51b8e6b09a6025c1518a8d15c60c4c17387e510661fcc3df81751b960b2c1c5806c83b706b40dc850905460f7c05c81570eae33cc3aa930f04a225ac0e3888103b60a248d58b731e4a107c54685fd15c60c4c4198885146e39ac3f289e105ce1efc1c48175058d0c4e44c841484a30f7c67982510a12362417e91c9110a0dc45468bf902564cd217ec1db1b120a8c23281c70c521efc2fe8ae30fc90946440896e838f142454288890fda0f4444188971a7e10520d6c1ad037302e44c441ad82ae142449c89a9035a34fc09641ad81721d5c679874b110621cc8d383912029055e3ab80b919e6055c8ae4007800e202a0bcc3811dd1055e0bc80b90eae06b402b8157127106b63ab80b91d7905e63d683bd07920bf44a640f5912223b42c7858d176a2d7a079c981117624ba06fc063038d) (q (ReplayFast.packedGroup 6 0x322a1c0c57113a10d4e7069000868b41b42b442db9d9e113c33781af05b60e02037c01100dd0cde42d8e5c865b0a14899431f97d638dc04881ce862f0a8c7064311898a12e2177d09b14fa0a4215dc61d07d20afa15ccf51055a0bb215bc1091c450ace15d923a854b01844d4425186420942148d09b066d0a3654b820506250466318811903e22772144cd970a8214fc03a807f089e18dc8694283913223b45fc86110f121e346d384b11ff10a0631c8ae684f7201c01c4261a2ee0c7a128cc45036a4c846e68fdb0cda1bcc26487511d56457c22684230842016c42d80171a9645ac2d682cf196e1c8c847828d1556464a079c0f320ed093618283c3152a2ae2111c2a31b65081646f889b0571080e3518f07047e4bf20acc159174507ae01986070ada0f8c6dc85410a8639f491a41df8b8e4cfa0eec50d039d05a617282dd04063aaa01bc03705dd037640380dc8263018c8c64127833a2e2a06dc1dd03be21fc14187188147216c5c340618a4e0184051898900f2018c2404079842e18c403c40a38bd6140c03085c30146036c72c852d00b610d43d1872322ba42d48d38633011619a433786eb0d7a2274192845481b7018405185030b86036c37981ea81b717ac57187a30f4e140c2e18c4f15d2239c26d885f0b1e04c44e48807176a14bc01cc03901fe0372051c5eb0a06170c051406180c226242f585030b861e9c3d18bb5077a1c8c4a6816910ea21e442f88ed0b1a163c3c4818d0f1a121c06d86f306d62eb207ec0630f45018603087850a4e07dc4a6812701fa033e28f8217019e08d207ec52701f9033e10b863903ee01b435d820508ee284c75580cf14c1049e29381f7129a24e472b88ed1066133c09640618f0a149c2e1806d024e262410b81f7044625347b188f314d22a343e6824d12b225dc1558f930a3a24142bc8d6706020be448e8061126509362e181271312088c478889b11ce211c47688790a4e07dc7b1894d088635948c68c730a5a14cc3a1850712be0dcc1a28a8f0685049e2e185030bd646fc60e80a390ea290c43c885f112e23b42c786130f121e3409382490145088e29381f715ed06160c28f6480f307dc03c84b2841b29ec75142039daa007c83941ff80c62d8a0f0c06315ad068e0758362833f01b43918acf00c5062e1db8ae31391060635d842c82db0ce4007415393ae10520a6c27b2429050e532910b1a8105066ae840e821f0adc78d40bba5d601b431886b70175033e2c99048818b01e406240a9856a1adc35d81f7061a145c5a1822102a61de42a1407d860a257a022d0231a2601141d3804300fa1e4438489d50e1e1c440418143085643244dd83231f9e058c0a081a30ea242442a280cf084607fc08790e3028a0944054414381061afc00b81431e9e196c22984210846003428c89ef0a820c842a9858124ce053420482130cea07820a6c12325a636e466a90ed0ae5050e0419013143a0b942a285410e963aac20384210b02048c8d38db918bd044e19190c680fb01141d38043030217ba021c3a71a26408c15a804300fa429461482252052490c1fc816d15e501f615a8d130e1227543878ce90106154c1fc8e5d1eb63b6a022d023134e093403e8143072e010c3ae88df113601142d88c29046e242c4cd8d3113120a442da82a71b4616e439789e0808b09340a183970eba24e446f889b11aa2b1c46b88a30086408c85283410c5e1bcc07d8989133634c44c985b5156239d47f98a21201210d421c8197033e151459a87d900b61edc28782a90089010e28b85d1068203a46eb80430225050e2f7807d002e408c12685d1028618bc1a0879f01f61bcc4d3894d12721d7446b88a310620a94485899b132631cc53a831707963fcc7fa87e108822cd20a1cd1306d6408c10182230286017c8758f9b24d1050e1d4840308023cc203ec0f700fa25f207bc5151a2615dc14482b3028630a42ec85d10f2a03dc28a8225069a4cb41308fbd09320f145e18df70e960a020a1cd130a2a0a2481190a501ef437c19685150566344c81180f70f3e14fc2a0840310fa112422784bb00ea1bbc67d8185031608343a987590d7d03de196851505660c4468990230bb630a42ec81430f2a0a5c07b853d00ea087c0a680330c0e43bc8d992791f7a02fc2b5414d81422f8c0a68ca30ad61d64228421f88d230ea07bc297065a14546d280d301ee087c22684230dde33ec65187590d7e493c106421fa4be09848a8821f0e9600cc66b856c856718cc31f864100ea0d4c15943118ba203e47bf8341092a21f2167c3a701921e7a126d0230d42212c111d0230c661c2430c8669089e113443e831104c218bc1268c2883e70b3c3af41438bb230a42e8822303e504ee3ee882c81af04ec0a180d688bb0e147a18c8a887f10fc3cd428b80da13541459248879b1eb419283a7079a3adc08d8c8c883f3afc20f8c1a88a310a42348f8a88774c0c7dc4431856a386a20fc5991b4110565da8d4d17d5104626383e79a8a0baa195c2e100ea18d44f542e18af60cac17042398472122a1e2ce070c0d0eb63038ab68703426c2a243798a2a249a1b8c023250904e6319813886a73bbc2ec854086730adc23942fd8eb21a0417e4337801e1502166c63905990b8604082e11c52426a17ed06d0ea50b3639986f0858f35040258a670f5a0cd2144c79123a6) (ReplayFast.packedGroup 6 0x13438c909b014e089401a874f1f7200f42ba805300ea009450a844d08420bac03f837918520ac203ac4cb03d9014e37489c109262854012403d814e00f4036804d0e320794466403d814e00d41af8fb9056a1d3c036804d0e320794115909b2046180c01e857b00a601d429d8f470042045c0a7803309321ba421d846b0116234a03ac06d006a1d3c02687192136029c11281e51f7200f42bd80530c060d7c11580750a8a02743748493093200945668032813b013438c909b00ea151403680350e9e029c11281e51f7200f42bd80530c06408c1af822b0dc2132c21d80250236053c019846b011605ba03ac0351f72408c472403da046239429f8be7099612f4374403580da013438c80a703ca08ac84d8cbb04aa2a7431c86e701d60d8c03a8279006a0a4429f85411dde13048cd841f08ea02740e082330c0600f204ec06d009a1c6412a863900ea32ec13c80a7006a107c23a909b0a82466c8c88a9d0a7e3bbc26080eb0dce079411590230c0605ac01ec4f5029e00ca01ac04d0e3201b403a80eb014e09543738575006a408c61c915c806b01b40268719014e079412a8cbb01d6186c84d803522a20ed46718575135202744c440358aea26a485c806d009a1c6405381e51312095431c8cbb00ea09e4075861b006a426c54e808f0156049401e809d8b6e071a01ed2510a12154413e8a85110e0ab417483c3079e451c45989590d4a00f203ac04d01d60d8c1b5806d0e32095430d909b1976029c0f28989045608942d88121185200944d481eb006601d48a88275011e027485c81c709021e320e3c9a92172262402683df13a6071a13ec50910e215420e3c97d12720a8c0e34075814e08ac0f5803300da013438c81e5044a30a407583630242009426382550c72426c65d83b5233601d429c8ce30466053c0238602846701b41ff84050efd07ae036804d0e32029c1128c29135203ac1b18121004a16c41b5909b197600bc0f5805b076a01d449c890b05460dd20f5d09b09424542075c0a700da013438c82550c721b9c84d8cbb03ca08ac11280e5009203ac012803304ea08cc26181ea846701b4026871904aa18e484d8cbb0092029c11280e5004a09d411580eb00661b9c0f28545098207ae23a860309e907961158225009e40cc7f8803309d637a48a9835f1e3d029e026871900da029c05e874f24e23ee205eccbb1e8a0da2053c04d0e3201b405380bd02bf32ec0248368817b02f4053804d0e32426c3a782b51f721bc4211853f0af63d1c1bb8460817b029c0268e9902be02f44ea85e2817b1c6455e86eb1d9e4034808874f0c7e012467140a7817a029c0afc4cb097a1bb2053c04d017a3a6405340bd809a1c6484d806d0a8a0c1c5bb40a7809a1c6484d806d014e44ac64388e50bc61512053c04d004a1c6484d874f0c6640a42f18b770a890136036804d06b60a2c12a8cbb1e8a262484d8a9d00920ef4053847a809b0cb40268b87045a19044c480bd072a094c4f240bd809a0cb41168641001a09947908f64809b0cb403680bd009a32ec31f835902be0f6472986f108521264303902a82bf0cb4687404d877a43c47dc806d213644ac0af86e706ce0134046900d0f2a12ec75f415f9e4201b484d912b1f7202f4132804d20ba30a40af8033029241c48c889d506820d3c376415f84fa48d44f386ec809b02f4132806d21363ee4026832d077a057c878857507b207aa0afcfb9213601d413c915106e205241dd8678817b426c026832d13120ef403683d503ca44ac0af861b07ee0fd41198a650156180c05e41e586ba0cb44c4806d197618fc24c835904a61bc20afc32d20460f541ae909b009a01b47dc815f22560d9c30d82250dbe1b9c0f29151094212cc05380aa896715ec2298be68943426c13a80ab0af63ca413c42758aea26320f2c989077a01b48c8919b00ea009405e84e509de09d429c81e484eb01b4266853b03cb079430140bd90ae24e448580bd12f9013603682b5197609d41c89179170e01341da427580da0ef4250874d21362e1c1cd8a2f04e9128603682b5197613545738bd3076a45440a484a11ca612cc112834f1d0112ce7e086ed1fbe3b3a250c6e71f823b3c25e84bb0a890cb6036851709aa128428b835d1f56126c2e78ff10b5e4044112832d06ce1d3c94144a180da145c26a804f077a09941ed8e5309422c3c2d6849d225609e431c804f083e1822250c06d0a2e3fc4911912b1f6e18e440c8cef0b2a1e9c85c85751dda15a21ddc121077509e684d857b04f10ace32082b289173b3c890448191da23c4442889b1cd6240223ec5eb01f911ee542897c88ef322464644738c7e1b7c072836688e331746ac44678c823d52179c7e105e6118e5fc846716690bce8f8806b9e82318201dc2f30fde00dc03581091dd100de01d803685e71fdc3f08a3904de0bca22aca4d17fa141c681403f95220aac01f80011a0511061e08a9517090e861d0865f15b110e610d8100885b0204882440f811a1e44207442b8f3e103e55e8225185110260fe85f113910b562f982d50f4507f646b8a6903f907ee23687590d3e08440fd91cc880f1d6431c83bd06ba1ccc2378a2d0d2a070c35089da880702446b04401879e2a9a1c6c249109e22e41c6801b0212355c38141bb87220ad417182df064206ea1e2c5c70df6271a1d4c6fd06f6))))) (q (q (q (ReplayFast.packedGroup 6 0xdb417c899b011a0b2402d8056811b00c44a68153105d015e28a857504ea150c229846d157640aa026c04d002b00540188130802b005402b8087842e01e605f898880af015c00a806d00f2018c0258515014a32f4360808d14ce0b4c007407980c61ecc0188057002a29946a083290d8203140534063a172021a02ec2d7093d015e018805705c201e42f740578062005402b83570139015e0188f6321e2015c00ac03100ba021405680bd0d76018c16c80150139018e02e8085015a02f403180a501761aec00a80a8817f00c414340bd8e46018c31c803100da067c108869708de3aac621818504d102ee28a857500da0ce4046884108da003a056c0312319005611a8014815737dc09f9098810b02144be405d810a25f402e86b70d7600c44d487b3172a03c405480ab15ee16c40568235044d02b635b80311c8d02ae018894d11da20fc4e88415046a018a054c031013b120c4c4405d80da017496480f10139029e078803101cd02764d480610062253403687b30ef6350424289531b5223fa043c03119910216018908a80af1b04964404d8062437a023c57514ca35046fd8329009a1af42088046809b15d428a85411d7e0c0c20f4035838a272a018c03500620134901405382fe4802027c0cb02c900c601a8031009a2f92018c031009e15d402981f7006a0e5c3d6843e809f00c40268035009e00541cb87ad028610fa027c9a900c225bc054898900e6013c02b804d00da107c505919f094d015e28a804d00da0ad47dc8b0d0ade108402340318062015c4b787450549015e01881f71312013401a8063257e014c02b893913360a8c4b789a11246140c52e4053808226a2018c03500da14542ba8031001a18d42268d97142a150c02d808705c2389c69a8019010a014c00a88f704c61dd4337809d01ae0f64117409d809a00d4006800b224608ba042c543004601d4195405380da0b842d8804d006a26a42f180850662014a043c031089a18d428a806d0aea28542a18ae71e8d014e1048938806301b428a8f8100a615d428a804d006a01b4043919b1f5a150c2a0809d003e174c09083ad006208c41b283bd07b6029c6a083f914cd029e01a9148813b1454043919b04ea00945eb8515010e466c13a8025013a15d42a1925f1f7201b48f2857500da0b1c98e409d810e497c28a919b002e15d42a0854304ea014c7dc804d006a01b44ce8085094e04f412a8eb31a822c141fc82770cbe083c19a40878aea1454026806d1369014e2ba8515009a014c02491951dbd014e28a806d1f01013601a8087009a11f44c4404d814e014c02685170175021e04e8035014e014c02680a91312005404387b30155021e0538053009a145497581bd006a005438b804f0aea021c046837707c604f484c91e708da3fc4081853e815729940398334815300d423e40a780a6013405682b5006a029c6578391064a0724031830d0f461e942f38cf3077a215c2ba8db9269e0d92053c05700a6013405682b50f6621b44c48517009e02a418692eb1a82088431d80ab0831014e026805300da1aec1978a67013b00d485c80fc80a7014c950804d0d760622046c5750a2a09d41f3854280a701340258035002a037a026c04d00c226a402b81f7006a01b40298df117be1eb41cb835d087e18c435b835104da401418c4053809a01844d48bcf12be00d40f0404d806a018c0fb84d0808301844b74035808226a4030803512dd0106026804118b24572026c03519a10106020803503ee01b44f389d50116014c1d9804d0ea611dc79681f71a1d01364ea80530766045438489e70ea2027436e8365050a029c046802f09e613c4026408d8db63ee401a808d0e79029e01a81f7131202744ea8053076604544f386dd06ca0ef423d409d93aa014c1d9803517ba01044f3808b03ee02744668fb90f2e0d641ae84990de102767dc804113ce00d402983b317ba275408a80a1011601b4828809c8143053482f8364813b3ee401a805307662f7402089e713aa022c384805700da08ec04e84290d821bc43bd83590af2328419a409d8ea200d40fb806d013a028460c8ca11b9102863a886070099027601a87091f721d4402089e713aa022c849821e811b11b4849930281171d3c2394053806a1eb46f8404d80da15a461a85791619010601a81f7131217ac924403d809a023201ac03d008200d2026c795185208941b24041a1722bba01ec035009a01b428a84d5007a0104072809c808314542ba8a15004201b4226842105d615bc2b480f901422a9201ec03d00da145426a8035009a0104012827500a6022c04ecfb90dc644aa045c06d0a2a00f4020802504ea00d43918cbb0c7e112424982b5043e46cc7a38033014229bc42b4053809232ec31f8493183d010601e806d0a2a13542ba804d044a010429f8c1b02be1d3c7dc842306990106036804d0a2a15d401e8041073e089401180531ba23ee44ef85e280a701b402685150aea00f4020839f044a008c26a8355017a178a020c22506c20d943a78fb9069a277c2148040807b01b428a8575006a013436c80750dba3764573912b06ca00f401289d504ae26a402985b10116150c02d837706e224e42cb885704120474667408b8aea145403684210ad2165c1b840538aea1454036853f183610841bb856f018202fc8ac877e807b007c74c8b4c806b) (ReplayFast.packedGroup 6 0x30a486a41f38cd219bc350819103e507de01180210682275431c8397028d05b6065875e828b296c0b781bf03ee051443e839707561e9c3d285e7042e084425d817f1f2a14fc2a2912d02da42e20a2c1450f4d09760df879f02de0d0438780e905d213ac0c0835d1681051652d81bf0f3e05bc2f38217042212fc12e81932172051413181110a8a44ec32d8c11234619843ac80d504d905160df816f0422085c0fb8c3315f6283429f85450aee05141bb8edb1f2a05b489d425d837e05bc1a0862f02222bec2a241f7837e05bc0548a55030b1e643ce825d042e30b41084145837e05bc1de81850f4e179c10b8211028a43942a284bb15f621f431790e3182106160df816f017e0d741e98f8707f20614046854100ea122c1bb821109d608720c2c1bf02de062410b8211030a07dc074848b05b2098c7bc9042865f066410b41db810603ac35c8bc1089e1134012800f03aa076a196c6d70daa1ca4244432b9d56407c007419b8e9e190431f819a865305fc37742f587220bec705835d006603bc5d341cf839e1f9417a87fb01350c960bf8f8a863308a47c681e084531d3c31f820906cd051e17d817f1f92087410b814704510786112834d06ba0784906431783320d7218ac5c50b822142159c631177106a60d481d50565097e14b8393044a097a023ce0b0c72119c3748199030205fc1ae80332022011a17dc6390e660bea186c7c3117a1f842e18b4b04920e343818cff060f05747a0430382fe0092180c1a3017d061e0c38ee485ff0f3c1e88d00845300cc11480fc80e3058c0f280e9170e048c0be80710302087217ed21301490bee0cc86e885f317ac2db828c85d705fc10b42e981d20872073c2c1062a039a170c35d06c50b661048210854b23b41524049801a18ec2368f2d0865002e0058048832710a40c9423187022cd208ad065089a3aac28a857720ca3b84263823122c604540d7804085af0b7c17181b501790b4e3ac8fcc85a3402c3cd81a320190b2631a844d0cd10b1e31886b919210ab628a8d38854b39b453d428583ca0a1214fc20922a10a7642d827c852b05dc50242918bd60a0a145c487042d09e63d2872b04f10a160d1802484fb3f0491a805284f33cf454889c8828300b40298140806305dc3ac8f59056a0ce43a981e5034618ec0128209027e00c498082950312034213bcf3d05f506260cf8189006505b62bb87590ae60ddc236816c84eb085c8c2821c84d3358c60890030421095e77d875c84ab025c3dd40bb860a0c0405d423d8d5e2da211dc515108101862e4806082bf11b40af40b18bda02c208cc6b9023108d63a5829e81ab3e3c06a42338c6648da096c7590259007e00f92da846316142f1422f8b0a177a005c5850015089e2c284a2843f1614301421d8b5a262210bc5a7131108462d4898884133d144c441ffa38a26220fdc595131107de24b898883db173c4c441eb8ba626220f2c5d7131107862ce8988838f168c4c440e981d22622077c0ef131107062d28988837f17444c441bd892226220d1c5d51311067e30089888333126c4c441898bfe26220c2c48f1311060624e898882ff12544c4417da05e26220bbc51d131105be28b898882d718ec3ac800d08da3f32001c5bb000505a617f831682cb18ec0fd415f8c7e11420acc7852599055e5c78d1882a74694052414da3be0292020cf2d0081050e3ac921c82830f741a4413f80463aca09ec63f043d04c628a8198813f18c404f412d8c764142094c2b5095504763a7908082370c8483341038c72281a07ec639053903e603e80a481e31c3411e40e38c6e038a076c759042103ae318927e81cf33d405d40e58b5e2622020d25f0081005600a910281bf00540ab40d7802a3d3a068c015085d033e00a81768197005442540c5802a2d92060c01517e102fe00a90a4817b005419e40bb802a2492056c01512c102a600a87b4814f005419d40a5802a269a04ec0150f5d023600a8580810f00542c14085802a1d6a03dc0150d8501e600a86be80e70054362406d802a26c2031c1a7235101861c3815880b31abc7454019803240fa02bc01513ba4a7c4b0404b886a3d2a023cfb903450106038915080630e6410e8fc080334194263842d1ede3f3c7678fd6802b00c48d38041002a0064192803100da179c85c851514ce40ac2f5898905fa0162020c073002a0064192806d008201844d487ad14c60e9c02380ed02d2198c9434047932600640368015008201844d48a6300f6262428186a1074e0c94450861d0c3e005403d8019133626845e783cc808300540188041135201ec4c140418062260c3c28015003200c44a680cf0109006602380150062253400c89a90082012c042404d8282104a025c031129a012c3c28047006225340c0805e808f00c48d38079042e00c42f390b900b212bc86f4019979e017a00ac063003200543398086802b266c0268019002a00c47fe90d880330064023895b037e005400c892b00624442025c9a90096017a00cc019008f19cc026804b0f66011a00cc99b011a015c28a8575002a01b451a86b70c623a942b2846d013a262405289a900960b1c5658289003214f461485db0f22443c06840a58062253417c8129025902760be87b2811b015c2ba8015126a28d435b87b30062253416881fe80af015c00a893880af00540188f9f129a)) (q (ReplayFast.packedGroup 6 0xe5c06b8341047e05f208bc037072e07940d189d5004a089414b81a50631035e01b83970f3e0d04174818103321b847dc835d190102264b7868711ae290c4c28938807b469c01e91e2807300e4029c94d007b0f240a24039806e014c022803901121d6428a86391a260e5c895846d0476035c3c8853706ae04f42f3835d0ae636e401e40d780a600dc0228639007202243ac851522560e5c3a982a105fa1d8446f889b11aa275c06b82fd0ce61b1c49c890b1c6e101c0b48bc516221c8c54f815102c9035e01b83970a2a09741a6408985fa1d8446a8ac7011a01d406b81bf0111035e5e28a5b0f422ed41a7408982de14fc2a08afb04e901d60468037008a18e41cb80d7178a296c10f8723077a1c64996840f0856426c5a6853f0a820d0403a8e9706ca2bec08b84fd084202240a7835a81af00dc1cb81bf04ba0d6201cc03700a6011400b83a70642010c16781bf1852176c2ec829721fa460c0d8811b05421d2c10a85390d1a08ec485830b0071014e02982fd0ec2237c44d88d513ae235c45180cb1326268449c890b077e1acc0b48145077a0f244a680d70b6206fc6b285eb139216e42da87bc81af00dc1cb80cb017e1bcc6198cc7086a035c1bb8f471169014e01b8321074e05141de83c9129a04cc2188a8900a609cc620418b806e0e9c7b341879342266c105892281b3036401b4185832a1d8a0bcc93913360a8c67e4097812e39aa01cc94d12fa242c1e489f2800f290c01c8d8d000d05363dd87f91392026c1114121873a2e1c0d3833681f317ac28188d711aa237c1028a4310e63e8c44d80f90a5a16345718da3083608e2054c0a90422079401240ff8c3a1a8c3b088d714ea0a647108837139103e62e084ac8073140c521803881bb228c06e86b31486187c14c8d5311120aa421e85310586427a01cc8730a5e00e46c740dd968e0bb2047c8d711aa275c5f5803f011e02bc06840a983460baa01bc0a50152037401b80f90e460d2451287090f3228cc0908bc507320ec412c842681f31c243cc8a33024218cc37586e9049e286a01bc95f15ae03e401b8939069225bc06e801500da1d7c46b88e10f9a02a44c9899b1f6a03fc6b9894d076607940d1900d190903fe397872d0be61e8414c81790406355207cc03700da0374054834912de3adc2d8875d11be226c6b280f8806f037405483490c7200dc512865d0d72017c07f8723178a0e644a640ff8e121bac374889d223636b201bc03712bd03e63ae88d710e63adc02c85b11e7a21742f582c51b1e09ec0c540599d6e07940d18fc2806f4704950834912de1a1c47087cd11be226c46a89d711ba219446b87590e46264c06e86390ce61b1c3c28fd901f201640e1826f0d3e116c7d98d95006e13e45888f070be63a74382405981f23f6406e827f1ec206ac49c403791461c8c4c980591486228c6fa8b29006e1cfc3a08d83103a074206ec0a512be42544af80ff01ba02a41aa894d029a296c3d381770bce06140d181e5004a098c163934100bd05364d080dd030d03fe1a480dd12de257c4d0899306aa25340a686f70df21a1c46b8a4310922d8c13b82790d962cd41b78d5f06860d1c07f8bfc829b268434389930c3e235c451836c81bb02a406e814d10da0b420a6c0a901ba402c131886d03c90376054834901ba0e5400a896f029a24e44c9876111c21f3446b883112be268437b8f3d06e1037606e875906921bcc619814d073a0ad419884cb045e00940bb8fe306a21d4c1b4863b260105364b780150ec2264c46b88a31342187c0a640dd867e02a41ba82e30a06096c80593450b6200543b08a4d11ae237c439889b178a24e452d895f0f4235ec03483c71aca062c06e8d8e84b70dd4054834904b60dfc1cac39d0f35096e1ca8c330996096a171c0a905c60e6680582d103ca098a171c0a9072a07940d1900d0f36096e1ca85b106ea0d241bf802504b640341a482b505c63b2c02d82f721ae29321cac37506920cc41bfc93912fa140411e4331873a0cc21bac34912dd0d16112847085db1acc59a40ad85ee0bf47ed80ac84cf25b430f896884cb0fc479f83ec84ab1d643a8834483571d6431c82b5073a2b9c0d58f2d045a445a0d5cae703563cb4132822d1ed50746176888915aa07440f18072847f03a45c340599326099c63b8e170e821d0c02c899301962bac0a691ed047e1c120c3c34912de257c1aa897d21ae1e94052872b01f21d8446b88d513ae061c4a680f905564b1c1f7862b04a90dc64af8fd90f4a0a8c2b8837f14562cd211ec96f1342264c30f80cb1c422bac161823c86db05344b74369a462216c6e742d982fa0b620f9c6330e12119c996909b185218cc384879f06d64034227854500b607ca1abc7a70f460ef4391842a869b0d6410882170aee0ddc57d80d680ff03a41a685450a7e01fc0464349869221b405491ef06ad0d9e074826286bf151457d821c86b71b7411591fa86b305bc5cb8216851314fc144844f0cc2403a1abc16f03090d561e0894c86a31d6419c426982de09a42a0434f91f634fc4a1434d843a358c108426982de09d4134853e844f0124236822709d62f0a017c049044e00bc275888e869321b40df433d80f2493c107433b99760ed417143359b722b7c586433181521e72159c08d0a8102ee00b8079042902b605d8dd3015909b615982c7089e) (q (ReplayFast.packedGroup 6 0x5dc00d89d100bf023c896401b848a019c693803707be1e1418a8b2b1b1a3594299873f0a0a1f843f287c3109e22e43df886f071e05c46bc801b0e0e1b5a02cc02f12160c2c3b088d5158e45ec4eb88d71062290c4b78009006e1b1c0388939074e017c31789230b6203e402c8075129a4cec4cd407180ce3dd45c5836b00e1014e2d8922c805f0024014800912160c2c045803700a605141cb83bd005e05bc0df879f006a098c38985e701d20ba485a87a306c62d040c986310e461d2c00680d501421a7a017c90b12722c9c46a8ac70616022c69f912f0bd625f480486310eb21e8c5028f810e463ee4076844d0d7211e4017408b807200a449c90df0116094c0f94089806e0e9c9a28089056a0fe41b1885b01d242bc1318285017d01d60bb82950286021c055401f8c6607840cc801e80e318bc0c885b1245a36b202fc18b1d5600dc1d39083036a00e41198ed4808b002401b86b904da04c438a82630e263f845a6807f1b2e39cc52d40398e1200dc1368044806b00dc1cb821106ce1e7a004c037001202bc01a8993129a0f2401c80cb192e235c46a87a71486275c2f585ed0be617c40298ef312de00fc22183091246010c4cd82cf0b6207940d1853300b6046a021c2ab0c3a0f2c71082af0a0a073a01cc2fd127200e44d0805f006a014a01cc03513260bf47ab894d0556002401b803901ee05dc4b78761176a17cc04780ba807b00f40df857704d100d60048037132600d44d0861f008636ec8b0819115d625ba021c035134200dc1cb800905fa24e4021805f92de264c3b088d71486228c06580dd05321acc5a384430b8a2d22021c9391342264c02181bf0f3e1bcc02f8435061d017e0b781bf006e0ab429f8051813225f2021c993019617ac151861f015e1d7c3d188d711aa1ca469d888913ae13fc284851118ea25f40a68577032e2e6201ac993001200dc01a832300860ad46dd80cb12de2bcc0c8844300b60ee457540359326002417e8939054600e40458117006a25bc57c90cb1246014446b819d13361874295403985fa1b1c01b805f01ee00e44b7405f92720bf44be8bc50ec2142446b88d502f2275c2fe8f1d0ce605a4588405193aa00dc31c80bf05f6068c0f08024806b00dc1cb8070806305dc0c480548013002457c8ce5006200d44c9875f1342248c485894d11aa04d40c382ab07923d5c4eb84ff1c6e0514047403580620024491894d05560f2402f8bb51eae45a42f5899b02ee18e43ac875300e608d2018c00919ca2be401b839700a201d415a89931342248c4858b5311ba23544598ac717ee266c01a896f22f6033c018403595f2248c4c98b5311ba22cc5fb899b11aa31d456389d7056a00dc0a283bd079e10c47ad8e1d018a42e44be87a319ce2dd4394854d0a16143401a4031856a00dc1cb803102ee30cc1a8836913de3872067c5030b6638ba062c5150442324a03ac051067e00246728af9006e0f7c3c280a72196235c41889931342248c49c80c5019e0674103405180a201d406885eb00b103460048af900ea1d7446b883101a101d602885eb011501460048af900ea1d7446b883100a20164068c993124625bc49c81271215016601b8397056a016406b81e50346009411290291f820fe489a405180ea1b1c92487a7077a0344028896e81a300dc15a89d32052216c0dd408b837e035a03ac037072e49241ab909b13aa022c03a8037001201cc022816b22e502ee17e876111aa275c4c98939133605a407f40a9848a0c5202ac32f042203bc019405185fa00e63b085b301f1002601c8037010e002402883210112469c2f385eb0bda25f40bb805503ca068c08d80251daa48c48cd82970362034405d4055806e0b3c02a4089806e0e9c15a87eb053a2bca028c03900120bf40448051234e17cc2f6897d02ee418c343808f1299014601b80390112002434388d7114624e446f889b11ba21945218087002e25bc09080a902be07940d1802500a20a5c89d85e7077a04f43a58c8118aa0cf20afc93900aa179c02841218d0e032646a8ac722f502a634388d7114624e446f889b11ba2194521808702ee02a40d180510bce03446fb8db903260392054c1770d0e235c451893911be226c46e8865148601442f382111b720342028c993121608f494483d6801300e434388d5158e45ec0908051006e00241908039010e005c0648079015207940d1811b004a48c48fe40c982ee00dc31c80c9059e1d6489c8753029e3aaa090c05100721a1c46b8a431a86251c6a7894080a300dc00483210072005c15a87eb02422bcc42d816713a60ef41fd80510192296c17a405180f22c14109400980721a1c46a8ac722f600dc01c8089022e00240f281a313aa009443e8297034a014401b8039011200240d181e5004a275443e8297034a005c08b8087234e179c09e874700f20bf434388d513ae25344e88d2d0e46070c199820e829f05dc0c0815f086504f60bb85690ada3bb46dc80e480a305dc31c87590ea62dfc02880d1031207ec8d940098072022408b80090279023e2a48bb513a20f242f3808e827b021c054d1bb00ab05dc10b82111dda45c2004c0371a0e00e40448177022e18e43ac81f70ea621f45bf879f0682253402a8009066a380c06840558e2205dc01b805522fa02a410e812303121b8436d83fd1c25045e08b80d7806e) (ReplayFast.packedGroup 6 0x237c44d80511336100453a82a301ba31d44d089c901fa1ef42e3878909623dec0bb80de81fb0e243c582470359037e25285c720221e2437984b104be184401285e701d203f200fc17705d5004e0108013015e0f7c49c80df1336248c0aa86ab0546072c8b488d711ba237c066801f07a20f3c53488b3113613740ae89c900d61ef204cc0bf21720a32009c02112720f7c0578013026225ba009c3df015e004c04282fd0ec20be4028816f133642e44be8099216a11fc1468a9d086a16c4222401383c602bc1ef813112de0bf4028852723ae1d8446b8a6918fa237c44d88dd10ca1914057899b14ea0a8c63a84010fca1f840ae87d310c2004c09a806b1a02111c1c4860b165d04d63b08a97015e0a3465385b1071248ac1bc413185fa170c59783890ec2237c44d8d65040a235c5348b4b18fa0144322899b01ba10041838ea2825724e401082fd167a2532093c1ed089e05fc18884cc824729a467f8c73057504864b28bcd12a5045e3b08a970485042e53487cd02163c5a08aca69116e1e2436985b10515042e783820c820f02c44aa410582ea3bf459a40ff8b6e237c44d8a970bd61e8c57182051aca2c440fe828281fb03940c081991f720b8206ec8d714d231f406e40fb83d6009206ecc7103be037207cc1cd043503de1d483c50f7903b60f581ed0049039e31c8759189e038411580fd030244aa070c789189e16c401840dd966a31d499b4007800e045206cc0071cdd035e00382b081a3001c07040cf800e4af2061c0071cc102fe00391308177001c87c40ab800e4602054c00716f90286003871c813b001c04e409b800e267a04bc0071301023e00385e48117001c3904089800e265a03fc0070e2d01d6003895080a301444c94071800e313c4cb40698ebe1e8c4e388d70b0e4502033c31704390146008899b000e004449c89a900da1d7c46a88dd1166235c4eb8a691b8631f4028405f8dfe171c4e340598d461d7c46e88b31e9a235c71d861d114629a402988e10f9a016409583c71e5604ec13240598d4618741f48f4d057600ac1c3882d020e29b2029c7010f1609143284051877e0aea024c38709c5011e4eb83c914b21e9a008c007002224e44d4895f0706032c1268a6c808b0bec97b401193260044022893900420124023816d0ce6235c46a8a69004e275c6e18b8f18fa1e244a687bd0b6231d40b48409200226841de80310e6a08ac70940478de6331438086ff01961d7c15188d711aa007c01389d7166a253463a8169008e1f843918a7280930f7c85c897d0ec22d7446b88d511be2a5c5348ac711362fe46e18b8f0f4e2b8c59a85fd05fe1f8426f8ce68023264c00383df127219cc57c89a912461d7c0ce88d711ba237c4518a690f92226c81d8dc3171e31f40f48b350fba22fc41682d503de0044680404593261d84010893911ae29a46e1843711be226c46a89d70b6e17ac5c78ae30f7a0efc6b289c8805300a44be4039876e00e201ec5b7138d00e62b882bd075d00de26f8b10806b0f2409b835280532b1c2848a851d0e134c51b82711621008600389a8803f0e2c536810b1401006e3ae829b11ad002e10b818105b100260c08048800f0294004801b000e007c014800b0042469c2f390b9129a061c0bb803706460e9c50281430eb2095411a85732686030c3cf82e5036e0a12010c03706464ac43898300801700dc19183a7050e03d415a8dbb256209f457981410042002a014c01b006e001c1d380091ece03640da908303e21d3c8eb89bb00b61d74131896f11ae1e7c3378a4300a5007e00d8037000e0e9c00486c70e1218bc01485b1006a00e400f8285155a2c1c47189c0807306543ae80f912dd00d60148037074e18bc31987091ece03640da8c450ea23aac4dd8dad2236112c4e08f8b045e1ffc2798be901c9001e004801b007200f44b789390546268417e876111ae237445988d518ea001c41888df1136275c0b480af00a200d42d8828507321e446b2804512461f943fd87e1046e35ec0ca8bf71336016485c85ed052a026c7dc8f53082e07140a6405992720a8c6a88613166a01a40828152808b06cc1638d751336475c7fb8b3a806b31d4057803707be02fc02282631aca03ec0ae86130bce42e40bb803480a331d44a68ef307922b8401f404592720a8c17e803707be1e1419f8397017e098c0b180e90246016c0a980a9059500f617e8007003602bc004801f129a3d5c1e485490ec22ed446b88d50be6275c01f8ef2803f1c2401b80d7050a068c00f4039800e002401c801b007a06fc0b780bf0512098c2bb807e807306fc01b80390c5e21f4227817f1025001e022896f00a226842d985030bd624e417e8761176a0a8c46b820507de34ec0034051808a25bc2d986c701f20bf43b040459272011486f80e70546002404589a1124600dc00d802f0bd62de485a87a30f4e235c46a872b0e520f4469d8ac70fca01444be80970a120fbc3df40518c6214543ac9173051211342ec8226808b00dc00d802f0bd6002401c8bb5129a1e8c89787230c621ae4022813101da45ca017c57700a1006e004890b061600bc4b7876111aa2b1c8bd805918ea006c49c8067011205dc4a6805f1de5019e01b83a7050e140c2d982b51c5d006e185876111aa268463a88df1136275c46b88b71062290c4b780090c8a349c7ba8b8b02d2)))) (q (q (ReplayFast.packedGroup 6 0x1514060816b001d011e0088015003e000404f81950ebe235400689c711ae29a43c5810d06d616c446f88010a4e0f7c05a806f008e06bc761810f0226113c04191a7004a025e2f985c70c1a17c411b80358fb22cd471187f30fc227443958034808f00440b780970a8a038c060400d802205bc379806f01e200340d78ec31d56287c8d385ed12fa1d64023894c81e30044379816f0c62025c33781b7234e17b44be80e301da1512071c011001e052c0de821880df00440b7809f0c6219ac33482c9150606dc0d7844f1d56003c0ff81eb07ca45442a0806f011902d6008816f016a0e8c07880f7012e1814087868b010606e407140f7802205bc556814b01f61512078c01102de18c4335866905922a0c07881af023a003c0f58fc507ca0aca073c0150ebe235c5218a6d056e14ca037c55f05a500d600a890900de248200fc0e7198a032c3af88d714d249dc07380cb0ebe235c4518a6907be007c04c80e7198a271c1bd875f11aa275c08680010ce600d407b8cd918ea1ca439585c713c103de1bd875f11ae228c086861f23da31cc118401f998a06343c5810d1296251c30f91ed003d039e065875f01c323544eb86c7000219cc01a894c81bf00440bb86391a7900d6155803481bb02fc0c640cd952e01aa05ac16f0c72008c0f6814681571d84053ca6b189d026e5a588fe81331d7c53590e6807f006c4b7401f802a251c0298e22800300844cd803f1ec6257c0008645129a475c00f403f807e008204bc011089e1134332802a812b4a9c4b2403fa3ae00fa044c37b166a0e04751405180a21d7a03ac011004605dc319817f23663f240c4800d1d862c1c10b403f8ebe00fc028ca9707be01aa01fc99b129a1d7c1e588d714d233fc6398a751392201c41380f711aa275c46b884914d22fac09782ab079234b41a58dab01f100de1c684010fc100ae755800f1439007e3af845711ae238400f8a690f9a3c5c53d8f07096e3a8a00fc3c11e550006000801f013601d404480970c3a1a8c155875f11ae23542a58888803f00047ff8001129a45b43b088d714d2370446e88b30d46048a000c001003e00fc7b1802b131e256401b8946805700ac00fc549003d013600a8e5b056e396201fc01507be00043b088d711aa237c5218a6913ae226c015898f128e33644b490d1079631d453a82ab1a5a2fac392878d061a3fdc201402b8ec2237c44d88d513ae235c5348001007e25244b5802b1b82170c67f8c7500be359415580a6807f1d8446e88b311ae29a4451861d0d46014c091894c806f25a44d7875f08ae235c4708f2b0b96042a015c76111be226c46b8a6914862384351894912d637047bb85c319fe31cc6b28b8f0f7a2cd4325864d0c8e27240ab852d0f4a1d0c6a9826b04de05ea000c549003e00044a6891f237a235c46a89d711ba22cc015898f26762472015ca691b8200ac8d8805f19fe31cc15580b4805729a401b401f813601d404480ab0d46187415584010ebe235c46a884913ae296c3d28a9114f631cc6968beb00561f6c01f831f1052202c20e81011aee3c12000c001129a26bc1b983df1ec61d7c22b88d711c23cac53487cd1e2e0fac1f68f07096e1ef47534001929a01346a189af00220c840f185150a921d7c46b88dd11aa22cc00080950e8e1d2c2a9802303da05fc048801f043a46cc2ad8b4c800329a46628c15031a35a400a8a690f160dec1be88a30a4e0144327865123da0a8420e81a1166a1fa400087de812b004419086c70ebe235c46a89d7109229a404a898f079629d463982ab1a5a2fac1e489c9039a36ac40388270871025600886c70ebe23544eb88d714d2370404a836b06fa066c3a982a1013246c402f8c73016b17c4053ce0d13c102663af88d714d2370446a89d711ba22cc09b82ba812b1d7c46b8a691b8223544eb88dd116629b43c584b719fe048c3ee91b1118617c41558e0d0e622742049c011010240fc0f581ed023502460f68189003d01ae00a85b7052101460088a6911463cdc4cc8053024501364ad8959127e1a8c5aa88d711ba29a445980379b82048a00ac2c10023029449c8021006e004400a8fd9022d00de008895e805f0e4c64140278bce0452008c0110149004e4be8d3f1215000e26c80028023008417e8939009a004c00886730ec2235456389d7121642e44be82a31c1a0efc06e8ce7006e1e8a008c3df015e00440488760802301343b083df015e0be446b80130022009c54b8099129a42e44be85fd01ba00bc0b78313134216c40d48292809b0bf449c87610126014405388df11aa065444d89d711ae29a400980110c8a027433983df21be248c07f8c7d054638341df80dd019a05dc80089a1077a039c3798ea31c1601ac0a8804c812701440c280af07be024646b88d511be29a44eb889b032a248c63e82a3019a31d47068d010b8e01ac6b2815c80a30bf449c87610026004446b88df1136009c53486b90c8a1d6433983df129a037463e80ff054626840bb80fd0206038406f8ea28027008449c805100260f7c8db899b1246242c35581550546033446e88d511be2a5c3e488b31136072c4eb82f10122024c8b486ab09ba0f3c6b087e1051e2e2405a846280a324e40098051236e1d8446a8ac713ae266c48590b912fa29d4151809518ea2dd423281dd05e101460958013236e1d8446b8a6918fa) (q (ReplayFast.packedGroup 6 0x383c3c4836b0b6201742a28f5b15f6356465f821680f70464076816f06bd01b604083791b4a05ac0f6845280d7001c00080e3016204fc09b815101960dac07f806b0f8a02ec2d885b7008a05fc077821c808b1bcc02280ba8033038c0b78752802b25bc4be83e112bd001e01592a100da00ac6e98007002a16dc000833f0ec202ac4b78b2f11ae140c1248a430a5e14b452d8109096a0f0c08a40158056005400c8be4802b00ac03680070a92027c0498ef1136e170c46b88d511c2081452189d70f9a2a4400a401980020064036817701b6045c0158dd3000e15243af88d711aa238452189d70f9a45742f3800b0b6225bc0158c750be200544af406d800e006400080e302a60dac8eb80bf0f89001e00c802b000204f4040800706f236946e992bf00f607ac2d88155138e1bcc0974019803201b42a4802b12de257c2e1875d040a235c46a88df11c2290c4eb889b0f9a029e6b28015815e0c141e187a5002a115200cc02b0002038c040801906f2369405384c70de602ec07f810b1eb611c44af8bcb018b19041144011818a00420b2c2f50021058e19d801082c3066c008415f86a200420aec32b002105660ed801082af0b5c0084007800e0042031c063002102ce059801080bb0fcc008404f80ba004201dc04f0021005600a803a82ab0e8400841539c4a00420a8c42d0021053616d801082970bbc0084147837600420a2c0150505050e1408010827f25fc00840b98172004209ec1f1002104ee19c8010827310c4008410f821e0042099c133002104a60948010826f092c008413582720042007c00f002104c60e48010825f2a0c00840eb81d60042095c5530021048e2c88010823b19ec008411b802a068208cc13f0021045e95d8010822b005471141139e6e0042060c0c10021042e87d801082073e1400841019faa004207fcecf002103f638f801081f73b4400840f9988a004207acba7002103ce5e080108107020c008408181020042078c9d30021039e16f801081c70ad400840e18736004206fc391002103760db801081ab06d400840d3834e0042068c321002102c6193801080d700440158001056a10b41b5806a814f0044040802b00020ad400c83791ba616c40f3401b805602bc00d8de4813f0f0c7784093922e1aac4b5407580be2572030c3e90549017e00a861f0f120434000833f198e47b4029801d0fba388c437882907862ae456b84a905722c92004c75d11ae23744598a6912a6245c4b4800912d63cf478c8e7b00be018415d406b9c1e02d46454061a3e20182015c021002201ac0008391056a00ac71283df015e065417c875c80d700441918001056a0e4401582df01ea4c0495881bd1c4a008c16e8183089605f4219809d20d6401c0b09041006610342358bbb08d23c52015c021002201ac000916112de264c1ef8af90b8600ac049406b80d6008201fc0cb007d01365218a69009901ae00880cb000245841ef833f0d0e235c54b88a314d201d4053806b013d029e0088001067e0f7c8b080cb0d0e235c4518a6900ea1b1c46f889b148625bc2e18b4b040a1f1401bc0150b863594000833f006e266a04fc011072207e417a409394da271c1248001067e1bfc22180e680eb00540c6815921a204345ad861f00a62d447114065814e1d72021c0111c1e3cd45b34009813e254a000c00100fa0024000802b8612248a00fc97d12de02c401040098022000417b809d00860024318804702321ae40758bc1036a286400f874b005603442648421004a0e8c06a82971d8a1032004cf5700023144010801100020bdc02180650d0e235c53483df019a037400480750de630f40fc407582fe18e447186e88013116400480de80cb00443ac8515010215dc81f906500ca034c263874f1d5609541d1811b08da27640b19262808700040218c5080df01ac0104043808643c48b683c900dd010e008804320c601d40688de280eb00448eb804303e21d741ef8021019a418c0bb91a70bce06d400082f701e619bc88d809300ea1ffc07290e522bd024e3749062808715248eb80af129a0f243ae87a714b6235c46a85f10be6024c4eb896f1336010c4c940b5860a3a0a050c01109861304060407780ee004204fc31b122d025e482831d12b1006600c801081131944866406f8002478c4a187a705ce2dea032c0110aee154c77084c720c9011e008832112fd007e00886b904a100060008020801b004435c8bc1036a04e42268083008d000658e8001001a49da000c011001a007c00086f3129a03ac0ca875f11ae29a457b87870882257a023ceab1c3d00ae0088de3074a18c435c81f904a10036006876111ae29a401586f3017e1e22015c011001a007c00080eb032a00ac05f89c6805700343b088d714d2007c32280470056253488f8c7319fe0222023c0e10ec100d6491890b00ca25f2015c6fb13410036008800d003e000404f819500a10036008801f0002027c0ca875f11aa235c534852707be05bc00689c70f1616c41b5810d008e00ac33086630a8a044c0418de3234e17cc2e3860d0be200d41bd894c806b005446f8801006900ae0088015008e007c000809f032a1d7c46a800d138e235c534878b021a0dac2d888df1002149c1ef802b035e043c58181130106132409c80a1012e469a015c01100de13242268667005501be008816f013e) (ReplayFast.packedGroup 6 0x16c4018873503ae08ac0319235025a0822008c17700121d64003800101c6011405f808701de067c3e2856d06d605241b1400f801e00440138cc5000e339401e400f801e0044003875d003b23545638012801f009c0048001001e001c0088027198a0102007c5150eb2038c06f80d1017204ac099813101ce003c224846d086608040fa848d097a0d7439d814b081600b401d4011804e0024003800101c6004400e8ce50ebe026446b88df06d6200401480bd1326039c089805b1212257405b897a8053009c003801d19ca00240088099198a264c1ef875f11aa2b1c4eb88d7116e29a445189c700be04340038001067e25ec2e385ed022a473c39f8052803b0024013801100fe000401489930012004400390bb11aa275c46b88b714d2228c6628057013205bc00e8074805305bc07180df01a202e4095802b03da052c0ae853b037a0284266401180220002013c0270002038c00480150d8e0024339875d00522352017c09d0c72000400380e300b2059402a80d90bce090488a8ce10f4e23ac5f740278012001c000802702de038c00a86390eba235c53487890f1616c41b580c1011a035c1ac82412099009e31c801902de038c379804502ca382c077802703da07ac07f83450049009e02a821d152605fc08e401f831a228c45b81e3000b043466280c321a23c0430f824523da2cd408d8867000a05c4196401d998a001c02b89110cb2187c01f40118a2a1d6407180190022057c31d820900f5005631c87590a2a04ec0594003800625ba004c009003e331400a8007009e098402e802f0ec6079c64588d711ba16f42df838511662cd400e803913310026013804f0086005400382610ec6235c451801f198a079c06190d100122d1c04a4027802a007c6628043000e013c130876311ae228c0f38c1502ee009c8f68009802a001c130876311ba22cc54b8cc51c1e00bc1c281e7182a030c00480610151010e00f8c15198a0054003816f009e09843b188d70086009e60a8cc5131e26448628027176d010e003800101c602f4021402f802a001c130802f12b1013e00f8015000e0f7c672876311ba22cc858802f8ec6235c4518a69182a331400a8001067e079c707805323da043408a401f802a001c027801f07be00540038ce5237a2a5c037401f800e00543ae88d711be238454b8a6911361f340328069005e007a034c001002a00bc0348007009d01a60b780e301be021400c81631eb60312017c007002a1d7446b88df11c22a5c534889b0f9a00bc032c261009500be017896f0eba235c46f889b14d2290c00086c700b200c42d887c5000e1e241ef890b054e00da017c015000e00bc027c261237a235c46f88e1152e29a444d87cd0097257c003890b02b63cf422e8a9f05e63c644cd402f8002038c06f805900ca024401886f303d60094017822506ba03147c6401d876e0aea00dccc5031a012c29140038a0616ec000833f0eba01343e28bc911ae0e1c1c28a4314d221cc72c8789096a00743e0886f101638e420d8002802b013c00389dd0ebe235c46e88b314d2006c4b78b4b14d225bc4af915d1e4e17cc2f88014809f006c027801f87be007c3ae404d8eba235c53485bb009a1e22027c04f198a006c88e8b1a809f006c4b7804f04ae01960008059000e00c462885b1138d01661e9822b0271013628185bb00020cfc3ae87c51792235c12484b50099013e363801b12de0f7c003890b18a21d7c46b88df1486226c05f82a7006e2cba025c5bf0b7a1944029811b02e605c43f485090b121b5c4bd403f800e0234025401b803600fc950401b809e30540008133032200fc00d875d11ae237445188b30111013e00080e301be034405c802b02ba00fc0428cba807f013c5f2804f182a145400d80070002038c06f80d1017204ac099802b0322057462889c7007e16c40de814b0282005c03c821700764b4c0c4404f9326000400d800718a2271c2d8875f11ae29a43c5836b009e145429385b714d21e2c1b585b1000215240f180e30062016491a822b0c36445c3788063038e002a027c51501c6034405c812b026600ac0b0800f0296013c29d84930aba10ca02ecc15000e2644862809700d1012e4e3875f0b62235c025853e80b329a43c5810d1146194402991ed02361f0428981731111010602b803c807f1d7c46b88a314d21944038402b8246051a00dc01b1336264c00381e318a21d7c02c80cc8037331437981e3000e00044cd89930036277402c895e803705bc07180df01a202e40958123028e05840f6815d064a317402a844919a5001e0038020802b264c4cd8701057d001e003803f0c620054015800101c6006c0328c4f0d4223b405687c68037001c01f86f301d6065402e801b002900fe00a805d015e00fa00ac001000e038c02082950056017400a404180821a2402e80be8083000402e800701c61bcc05d80450c72382c09280ef017e01ac0bb8031033e44e4072814f02fe03fc0478b87008101ae02e802b12de01ac3b080b50eb901ae01588d711aa237c47081071486275c44d87cd07c2029a02ec02b10da0204003800102de0174318806d0a8a01ac2278667021501b60f681eb02160374012406b82de020407185410a8a053422680fd021e031c14f405d805601ac6e98001032a1d7c46b8a6902de020400380e300e601b403d80ef008a))) (q (ReplayFast.packedGroup 5 0x13240858007002e0562005c0cb00050026071923501ea2a4c1084005a3ae000e0108005000601f4000800701f23392002c005001600244af80490ebe235c53489a1007204140ba8e78800b0f7c002800b8016003c001800101c60a54950400b801e000400180e3052a002c00380c90ebd002e00780010006038c14a804707be1d7c54b816f000e023485c80351a560512004c0030ebe003c00580090022001c00e40098022002400380c880130004318800701c6006400680bd0012004c070808302ad004e3188de3026a00943418126801b003437980ea8017003c02880010006006c0b286f30e16378c4e3800b01d216c403340118002001c0718fc5002a28140d48103022e08b40ec80bd025200cc06f818f170e0444087400f8006003c89d8fd9077a000400380df01f204e4078845f013a308a007c75f11aa2b1c00180070002038c0078085153a004c071817d022e08b406d81d3003e03e407f8d58801f003c43683df000a003e3af88e10f9a237c44d88d714d22a5c025800f00021b1c3af83df00b200c42d889c714da237c44d88d71486081401b400f802225bc0018633000e0004071800f0456007c07f815718ba020c6f1401f8c661c2c1944011800201644b7800f800200c42d889c70de6000c003809100da352c07b400b81fe038c07a836101d246ba004c02301ba03ea002c0cd0ebd000e010800f12de00a400786c7000600140038009001e1d7446a8ac713ae235c534800101c6004400f80bd0016383c3c4836b004e05f405180e6804f16c4003802d0002001c1088055042e216c705817f0202022a005c005003e001c00780bd04c2002400080e30de6011470580ef017e29b41b58d5904822e1c112817d0016039c072811f0605007e0088001000a00243ae88d714d2037c0b286f30f1216c4017801b81be05f41168b8718920704166835c80230024000875902ee050a002c00f0eba235c45b8a69114623540f180050022063400f801b0b76099a00fc00f0eba235c5348011003e439a008c0070eba001446a8ac7002600040048027001e001c3ae88d714d2001400888d5158e275c0be802b0f1216c4005802d8bce397c8e18b6f013500ae0008009004e05f40088007001e015c071804501de02fc536836b04820d8c00580e5029205fc0c08077011d009e31c80e301a6075491d40118012003c3ae88d714d20f7c4b7804d0022009a014c75d11ae29a4013c5c303190046000915702c900160f1800f0eba235c5348011031a00142dd896e800b003c3ae88d714d2063487388a3116e0012008c00f0d8e000c004863900021d7446b8a6901c60044707878906d6) (q (ReplayFast.packedGroup 1 0x18c407c80d501d603cc85d86f30992235c07f810b148629a402d87890b62003442d8a191daa1094067800900223964090400d8002035400280eb01e6) (ReplayFast.packedGroup 0 0xa50042000c0ca800500061a8400380010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h27 h44 h48 h56 h58 h59 h61 h63 h64 h91 h100 h112 h120 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u36 := (R (R (R Z4109 u56 56) u100 100) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R u1 Z15 1),(R u1 Z15 1)⟩,Z990,Z1626,Z2421⟩,⟨⟨Z463,Z3716,Z463,Z463⟩,(R u71 Z1153 71),(R (R u36 Z1823 36) u44 44),Z2623⟩,⟨⟨(R u6 Z641 6),Z4022,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1380 27),(R u57 Z2067 57),Z2771⟩,⟨⟨(R u65 Z826 65),Z4130,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1493,(R (R Z2274 u100 100) u112 112),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3510,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1035,(R u65 Z1670 65),(R u57 Z2496 57)⟩,⟨⟨Z507,Z3775,Z507,Z507⟩,Z1216,(R Z1901 u69 69),Z2647⟩,⟨⟨(R u70 Z679 70),Z4043,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1412,(R u121 Z2106 121),(R Z2805 u120 120)⟩,⟨⟨(R Z866 u2 2),(R (R Z4158 u56 56) u120 120),(R Z866 u2 2),(R Z866 u2 2)⟩,Z1517,Z2315,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3577,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1071 6),(R u36 Z1705 36),(R u121 Z2532 121)⟩,⟨⟨Z556,Z3823,Z556,Z556⟩,Z1269,(R u70 Z1944 70),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u71 Z721 71),Z4079,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1431,(R Z2166 u122 122),(R u57 Z2927 57)⟩,⟨(R Z897 u66 66),(R u63 Z1538 63),(R u48 Z2340 48),Z3323⟩⟩,⟨⟨⟨Z431,Z3635,Z431,Z431⟩,Z1110,(R u36 Z1752 36),Z2579⟩,⟨⟨Z607,Z3864,Z607,Z607⟩,(R Z1319 u122 122),(R u7 Z1978 7),Z2736⟩,⟨⟨Z771,Z4099,Z771,Z771⟩,(R Z1476 u125 125),Z2211,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R (R Z950 u67 67) u91 91),Z1588,(R Z2378 u112 112),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3445,(R u65 Z31 65),(R u65 Z31 65)⟩,Z996,Z1633,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨(R Z471 u66 66),Z3722,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1163,(R Z1874 u5 5),Z2628⟩,⟨⟨(R u6 Z650 6),Z4027,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1384 27),(R u57 Z2076 57),Z2784⟩,⟨⟨(R u65 Z834 65),(R (R Z4136 u56 56) u120 120),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1499,Z2281,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3524,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1043,(R u65 Z1679 65),(R u57 Z2503 57)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3782,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u57 Z1226 57),(R u6 Z1912 6),(R u36 Z2655 36)⟩,⟨⟨(R u7 Z691 7),Z4049,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1416,Z2124,(R u63 Z2820 63)⟩,⟨⟨Z875,(R (R Z4163 u56 56) u120 120),Z875,Z875⟩,Z1522,(R Z2325 u125 125),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3591,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1077 6),Z1724,Z2548⟩,⟨⟨Z564,Z3835,Z564,Z564⟩,(R Z1292 u58 58),(R u70 Z1950 70),Z2701⟩,⟨⟨(R u71 Z729 71),Z4084,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1453 u61 61),Z2170,(R u121 Z2937 121)⟩,⟨Z905,(R u63 (R u27 Z1547 27) 63),(R u48 Z2345 48),Z3335⟩⟩,⟨⟨⟨Z440,Z3663,Z440,Z440⟩,(R u7 Z1124 7),Z1783,(R Z2588 u122 122)⟩,⟨⟨Z616,Z3874,Z616,Z616⟩,(R u27 Z1333 27),(R u71 Z1997 71),(R Z2747 u125 125)⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z4116,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,(R Z1480 u125 125),Z2217,Z3084⟩,⟨Z973,Z1595,(R u48 Z2383 48),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3471,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1001,Z1637,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R u27 Z477 27),Z3737,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1190,Z1883,Z2637⟩,⟨⟨(R u70 Z664 70),Z4032,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1388,(R u57 Z2083 57),Z2788⟩,⟨⟨Z845,Z4148,Z845,Z845⟩,Z1508,(R Z2301 u61 61),Z3198⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3564,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1053 u69 69),(R u65 Z1685 65),(R u121 Z2516 121)⟩,⟨⟨Z528,Z3787,Z528,Z528⟩,(R u57 Z1234 57),(R u6 Z1921 6),Z2662⟩,⟨⟨(R u7 Z700 7),Z4054,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1420,(R (R Z2141 u44 44) u58 58),(R Z2829 u56 56)⟩,⟨Z882,Z1528,Z2329,(R (R Z3313 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3602,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1093 70),(R (R Z1741 u66 66) u100 100),(R Z2563 u58 58)⟩,⟨⟨Z575,Z3841,Z575,Z575⟩,Z1297,(R u7 Z1962 7),Z2713⟩,⟨⟨Z739,Z4088,Z739,Z739⟩,Z1457,(R (R Z2193 u44 44) u59 59),(R u121 Z2944 121)⟩,⟨(R Z921 u3 3),(R u63 (R u27 Z1553 27) 63),Z2361,Z3351⟩⟩,⟨⟨⟨Z448,Z3697,Z448,Z448⟩,(R u7 Z1130 7),(R (R Z1794 u67 67) u100 100),(R Z2593 u122 122)⟩,⟨⟨Z625,Z3878,Z625,Z625⟩,(R (R u27 Z1346 27) u59 59),(R u71 Z2003 71),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z798 1),Z4120,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1484,Z2221,Z3088⟩,⟨Z978,(R Z1612 u64 64),(R u63 (R u48 Z2390 48) 63),Z3413⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3488,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R Z1025 u5 5),(R u1 Z1644 1),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u27 Z493 27),Z3760,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1212 u72 72) u120 120),Z1890,Z2643⟩,⟨⟨(R u70 Z673 70),Z4038,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1392,(R u121 Z2098 121),(R Z2801 u120 120)⟩,⟨⟨Z856,Z4153,Z856,Z856⟩,Z1512,Z2307,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3570,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1063 6),(R u36 Z1696 36),(R u121 Z2525 121)⟩,⟨⟨(R Z551 u44 44),Z3810,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1252 121),(R u70 Z1935 70),Z2677⟩,⟨⟨(R u7 Z706 7),(R (R Z4059 u56 56) u120 120),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1424 u91 91),Z2156,(R (R Z2854 u120 120) u127 127)⟩,⟨(R Z892 u66 66),Z1532,(R u48 Z2333 48),Z3318⟩⟩,⟨⟨⟨Z417,Z3615,Z417,Z417⟩,(R u70 Z1100 70),(R (R Z1745 u66 66) u100 100),Z2570⟩,⟨⟨Z579,Z3860,Z579,Z579⟩,Z1306,(R u7 Z1973 7),Z2727⟩,⟨⟨(R u48 Z755 48),Z4095,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1465,Z2201,(R u121 Z3039 121)⟩,⟨Z937,(R (R Z1583 u91 91) u127 127),Z2372,Z3375⟩⟩,⟨⟨⟨Z454,Z3710,Z454,Z454⟩,(R u71 Z1146 71),(R u36 Z1800 36),(R Z2615 u59 59)⟩,⟨⟨(R Z632 u69 69),Z4016,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1376 27),(R u48 (R u36 Z2022 36) 48),Z2760⟩,⟨⟨(R u1 Z811 1),Z4126,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,Z2259,Z3098⟩,⟨Z984,Z1620,(R u63 Z2398 63),Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3439,(R u1 Z16 1),(R u1 Z16 1)⟩,Z992,Z1628,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z466,Z3718,Z466,Z466⟩,(R u71 Z1155 71),(R (R u36 Z1824 36) u44 44),Z2625⟩,⟨⟨(R u6 Z644 6),Z4023,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1381 27),(R u57 Z2070 57),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z828 65),Z4133,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1494,(R (R Z2275 u100 100) u112 112),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3512,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1037,(R u65 Z1673 65),(R u57 Z2497 57)⟩,⟨⟨Z513,Z3776,Z513,Z513⟩,(R u57 (R u27 Z1220 27) 57),(R Z1902 u69 69),Z2649⟩,⟨⟨Z682,(R (R Z4044 u56 56) u120 120),Z682,Z682⟩,Z1413,(R u121 Z2107 121),Z2806⟩,⟨⟨(R Z868 u2 2),Z4159,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1518,Z2317,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3578,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1073 6),(R u36 Z1707 36),Z2537⟩,⟨⟨Z557,Z3824,Z557,Z557⟩,Z1277,(R u70 Z1946 70),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u71 Z723 71),Z4080,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1450 u61 61),(R Z2167 u122 122),(R u57 Z2928 57)⟩,⟨Z898,(R u63 (R u27 Z1541 27) 63),(R u48 Z2341 48),Z3328⟩⟩,⟨⟨⟨Z433,Z3645,Z433,Z433⟩,(R u7 Z1116 7),(R u36 Z1754 36),Z2580⟩,⟨⟨Z610,Z3866,Z610,Z610⟩,(R Z1320 u122 122),(R u71 Z1991 71),Z2739⟩,⟨⟨Z777,Z4100,Z777,Z777⟩,(R Z1477 u125 125),Z2213,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨Z951,Z1589,(R Z2379 u112 112),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3446,(R u65 Z32 65),(R u65 Z32 65)⟩,Z998,Z1634,(R u48 Z2437 48)⟩,⟨⟨(R Z472 u66 66),Z3724,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1168,(R Z1875 u5 5),Z2629⟩,⟨⟨(R u6 Z651 6),(R (R Z4028 u56 56) u120 120),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1385 27),(R u57 Z2078 57),Z2785⟩,⟨⟨(R u65 Z835 65),Z4137,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1500,Z2283,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3545,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1045,(R u65 Z1681 65),(R u57 Z2505 57)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3783,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u57 (R u27 Z1229 27) 57),(R u6 Z1915 6),Z2656⟩,⟨⟨(R u7 Z694 7),Z4050,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,Z2126,(R u63 Z2821 63)⟩,⟨⟨Z876,Z4165,Z876,Z876⟩,Z1523,(R Z2326 u125 125),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3593,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1086 70),Z1725,Z2553⟩,⟨⟨Z566,Z3837,Z566,Z566⟩,(R Z1293 u58 58),(R u70 Z1951 70),Z2704⟩,⟨⟨(R u71 Z730 71),Z4085,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1454 u61 61),Z2183,(R u121 Z2938 121)⟩,⟨(R u27 Z907 27),(R u63 Z1549 63),Z2346,Z3337⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3665,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1126 7),Z1784,(R Z2589 u122 122)⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,(R u27 Z1334 27),(R u71 Z1999 71),(R Z2748 u125 125)⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z4117,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,Z1481,Z2218,Z3085⟩,⟨Z975,(R Z1609 u64 64),(R u63 (R u48 Z2385 48) 63),Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3472,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1002,Z1638,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R u27 Z480 27),Z3756,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1191,Z1884,Z2639⟩,⟨⟨(R u70 Z667 70),Z4034,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1389,Z2086,Z2796⟩,⟨⟨Z847,(R (R Z4149 u56 56) u120 120),Z847,Z847⟩,Z1509,Z2303,Z3199⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3566,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1054 u69 69),Z1687,(R u121 Z2519 121)⟩,⟨⟨Z529,Z3789,Z529,Z529⟩,(R u57 Z1235 57),(R u6 Z1923 6),(R u36 Z2663 36)⟩,⟨⟨(R u7 Z701 7),Z4056,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R (R Z2143 u44 44) u58 58),Z2844⟩,⟨Z884,Z1529,(R u48 Z2330 48),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3603,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u70 Z1095 70),(R (R Z1742 u66 66) u100 100),(R Z2565 u58 58)⟩,⟨⟨Z576,Z3854,Z576,Z576⟩,Z1298,(R u7 Z1965 7),(R Z2721 u61 61)⟩,⟨⟨(R u48 Z746 48),Z4091,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1459,(R (R Z2194 u44 44) u59 59),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z925,Z1562,Z2362,Z3353⟩⟩,⟨⟨⟨Z450,Z3703,Z450,Z450⟩,(R u71 Z1139 71),(R (R Z1795 u67 67) u100 100),Z2594⟩,⟨⟨(R Z627 u69 69),Z3879,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u27 Z1347 27) u59 59),(R u71 Z2004 71),Z2753⟩,⟨⟨(R u1 Z800 1),Z4121,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1485,Z2222,Z3095⟩,⟨Z979,(R Z1613 u64 64),(R u63 (R u48 Z2392 48) 63),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3491,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1027 u5 5),(R u1 Z1647 1),Z2488⟩,⟨⟨(R Z496 u3 3),Z3762,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1213 u72 72) u120 120),Z1892,Z2644⟩,⟨⟨(R u70 Z674 70),Z4039,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1393,(R u121 Z2100 121),(R Z2802 u120 120)⟩,⟨⟨Z858,(R (R Z4154 u56 56) u120 120),Z858,Z858⟩,Z1513,Z2309,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3572,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1065 6),Z1698,(R u121 Z2528 121)⟩,⟨⟨(R Z552 u44 44),Z3816,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1260 121),(R u70 Z1938 70),Z2682⟩,⟨⟨(R u71 Z714 71),Z4060,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1425 u91 91),Z2158,(R (R Z2856 u120 120) u127 127)⟩,⟨(R Z894 u66 66),Z1533,Z2335,Z3319⟩⟩,⟨⟨⟨Z421,Z3616,Z421,Z421⟩,(R u70 Z1102 70),Z1746,Z2573⟩,⟨⟨Z580,Z3861,Z580,Z580⟩,Z1312,(R u7 Z1974 7),Z2729⟩,⟨⟨(R u48 Z758 48),Z4096,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1466,Z2202,(R (R Z3050 u91 91) u127 127)⟩,⟨(R (R Z945 u67 67) u91 91),(R (R Z1585 u91 91) u127 127),Z2374,Z3376⟩⟩,⟨⟨⟨Z457,Z3712,Z457,Z457⟩,(R u71 Z1148 71),(R u36 Z1803 36),(R Z2616 u59 59)⟩,⟨⟨Z633,Z4018,Z633,Z633⟩,(R u27 Z1377 27),(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),Z2761⟩,⟨⟨Z814,Z4127,Z814,Z814⟩,Z1490,Z2265,(R Z3099 u122 122)⟩,⟨Z986,Z1622,(R u63 Z2399 63),Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R u1 Z17 1),(R u1 Z17 1)⟩,Z993,Z1629,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨(R Z468 u66 66),Z3719,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1156 71),(R (R u36 Z1825 36) u44 44),Z2626⟩,⟨⟨(R u6 Z647 6),Z4025,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1382 27),(R u57 Z2072 57),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z830 65),Z4134,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,Z2276,Z3158⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3515,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1039,(R u65 Z1675 65),(R u57 Z2499 57)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3778,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u57 Z1223 57),Z1905,(R u36 Z2650 36)⟩,⟨⟨Z686,Z4045,Z686,Z686⟩,Z1414,(R u121 Z2109 121),(R u63 Z2817 63)⟩,⟨⟨Z872,Z4160,Z872,Z872⟩,Z1519,Z2320,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z391,Z3579,Z391,Z391⟩,(R u6 Z1074 6),Z1710,Z2541⟩,⟨⟨Z558,Z3830,Z558,Z558⟩,Z1286,(R u70 Z1947 70),(R (R Z2699 u100 100) u120 120)⟩,⟨⟨(R u71 Z726 71),Z4081,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1451 u61 61),(R Z2168 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u27 Z900 27),(R u63 Z1543 63),(R u48 Z2342 48),Z3331⟩⟩,⟨⟨⟨Z434,Z3656,Z434,Z434⟩,(R u7 Z1118 7),Z1760,Z2583⟩,⟨⟨Z612,Z3868,Z612,Z612⟩,(R Z1321 u122 122),(R u71 Z1993 71),Z2742⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z4113,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,(R Z1478 u125 125),Z2214,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨Z952,Z1590,(R Z2381 u112 112),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,Z1635,(R u48 Z2439 48)⟩,⟨⟨(R Z473 u66 66),Z3733,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1186 u8 8) u56 56),Z1879,Z2630⟩,⟨⟨(R u6 Z653 6),Z4029,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1386,(R u57 Z2080 57),Z2786⟩,⟨⟨(R u65 Z837 65),Z4138,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1502,(R Z2297 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3550,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1048,(R u65 Z1682 65),(R u57 Z2506 57)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3784,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u57 (R u27 Z1231 27) 57),(R u6 Z1918 6),(R u36 Z2657 36)⟩,⟨⟨(R u7 Z695 7),Z4052,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,(R (R Z2138 u44 44) u58 58),(R u63 Z2823 63)⟩,⟨Z878,Z1525,(R Z2327 u125 125),Z3303⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3596,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1089 70),Z1727,Z2554⟩,⟨⟨Z569,Z3839,Z569,Z569⟩,(R Z1294 u58 58),Z1952,Z2706⟩,⟨⟨(R u71 Z732 71),(R (R Z4086 u56 56) u120 120),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1455,Z2185,(R u121 Z2942 121)⟩,⟨(R u27 Z913 27),(R u63 Z1550 63),Z2348,Z3339⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3666,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1127 7),Z1786,(R Z2591 u122 122)⟩,⟨⟨Z619,Z3876,Z619,Z619⟩,(R (R u27 Z1344 27) u59 59),(R u71 Z2000 71),(R Z2750 u125 125)⟩,⟨⟨Z792,Z4118,Z792,Z792⟩,Z1482,Z2219,Z3086⟩,⟨Z976,(R Z1610 u64 64),(R u63 (R u48 Z2388 48) 63),Z3401⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3473,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1003,Z1639,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u27 Z484 27),Z3758,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1194,Z1886,Z2641⟩,⟨⟨(R u70 Z668 70),Z4035,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1390,(R u121 Z2093 121),Z2797⟩,⟨⟨Z849,Z4150,Z849,Z849⟩,Z1510,Z2304,Z3200⟩⟩,⟨⟨⟨Z368,Z3568,Z368,Z368⟩,(R Z1056 u69 69),Z1693,(R u121 Z2522 121)⟩,⟨⟨Z532,Z3792,Z532,Z532⟩,(R u121 Z1249 121),(R u6 Z1924 6),(R u36 Z2667 36)⟩,⟨⟨(R u7 Z703 7),Z4057,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1422 u91 91),Z2150,Z2845⟩,⟨Z886,Z1530,(R u48 Z2331 48),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3613,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1097 70),(R (R Z1743 u66 66) u100 100),(R Z2567 u58 58)⟩,⟨⟨Z577,Z3858,Z577,Z577⟩,Z1301,(R u7 Z1967 7),(R Z2722 u61 61)⟩,⟨⟨(R u48 Z749 48),Z4092,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1460,(R (R Z2195 u44 44) u59 59),(R u121 Z3027 121)⟩,⟨Z928,Z1563,Z2363,Z3372⟩⟩,⟨⟨⟨Z451,Z3707,Z451,Z451⟩,(R u71 Z1142 71),(R (R Z1796 u67 67) u100 100),Z2606⟩,⟨⟨(R Z628 u69 69),Z3881,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u27 Z1348 27) u59 59),Z2005,Z2758⟩,⟨⟨(R u1 Z802 1),Z4123,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1486,Z2252,Z3096⟩,⟨Z981,Z1614,(R u63 Z2394 63),Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3500,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1032,(R u1 Z1649 1),(R u57 Z2490 57)⟩,⟨⟨Z501,Z3763,Z501,Z501⟩,(R (R Z1214 u72 72) u120 120),Z1895,Z2645⟩,⟨⟨(R u70 Z676 70),Z4041,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1394,(R u121 Z2102 121),(R Z2803 u120 120)⟩,⟨⟨Z860,Z4155,Z860,Z860⟩,Z1514,Z2311,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3574,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1067 6),Z1701,(R u121 Z2529 121)⟩,⟨⟨(R Z553 u44 44),Z3817,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1261 121),(R u70 Z1940 70),Z2688⟩,⟨⟨(R u71 Z717 71),Z4061,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1426 u91 91),Z2161,(R (R Z2857 u120 120) u127 127)⟩,⟨(R Z895 u66 66),Z1534,Z2337,Z3320⟩⟩,⟨⟨⟨Z424,Z3619,Z424,Z424⟩,(R u70 Z1103 70),(R u36 Z1748 36),Z2574⟩,⟨⟨(R Z601 u5 5),Z3862,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1317 u122 122),(R u7 Z1976 7),Z2730⟩,⟨⟨(R Z760 u8 8),Z4097,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1468,Z2204,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R (R Z948 u67 67) u91 91),(R (R Z1586 u91 91) u127 127),(R Z2376 u112 112),Z3378⟩⟩,⟨⟨⟨Z459,Z3713,Z459,Z459⟩,(R u71 Z1150 71),(R u36 Z1811 36),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z635 6),Z4019,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1378 27),(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),Z2762⟩,⟨⟨(R u65 Z821 65),(R (R Z4128 u56 56) u120 120),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R (R Z2270 u100 100) u112 112),(R Z3100 u122 122)⟩,⟨Z987,Z1623,(R u63 Z2401 63),Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3443,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z995,Z1632,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R Z469 u66 66),Z3721,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1158,Z1852,Z2627⟩,⟨⟨(R u6 Z648 6),Z4026,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1383 27),(R u57 Z2074 57),(R Z2779 u56 56)⟩,⟨⟨(R u65 Z832 65),Z4135,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1497,Z2278,Z3178⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3519,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1041,(R u65 Z1676 65),(R u57 Z2502 57)⟩,⟨⟨(R Z522 u67 67),Z3780,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1225 57),(R u6 Z1909 6),Z2651⟩,⟨⟨(R u7 Z688 7),Z4046,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1415,Z2117,Z2819⟩,⟨⟨Z873,(R (R Z4162 u56 56) u120 120),Z873,Z873⟩,Z1520,(R Z2323 u125 125),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3589,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1076 6),(R Z1718 u2 2),Z2542⟩,⟨⟨Z563,Z3833,Z563,Z563⟩,(R Z1291 u58 58),(R u70 Z1949 70),Z2700⟩,⟨⟨(R u71 Z727 71),Z4083,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1452 u61 61),(R Z2169 u122 122),(R u121 Z2936 121)⟩,⟨Z902,(R u63 Z1544 63),(R u48 Z2343 48),Z3333⟩⟩,⟨⟨⟨Z437,Z3661,Z437,Z437⟩,(R u7 Z1120 7),(R Z1772 u3 3),Z2586⟩,⟨⟨Z613,Z3873,Z613,Z613⟩,(R u27 Z1328 27),(R u71 Z1994 71),Z2745⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z4114,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,(R Z1479 u125 125),Z2215,Z3083⟩,⟨Z954,Z1593,Z2382,Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3470,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1000,Z1636,(R u48 Z2450 48)⟩,⟨⟨Z474,Z3735,Z474,Z474⟩,(R (R Z1187 u8 8) u56 56),Z1880,Z2636⟩,⟨⟨(R u70 Z661 70),Z4030,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1387,(R u57 Z2081 57),Z2787⟩,⟨⟨Z840,Z4147,Z840,Z840⟩,Z1505,(R Z2299 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3563,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1051 u69 69),(R u65 Z1684 65),Z2511⟩,⟨⟨Z527,Z3786,Z527,Z527⟩,(R u57 (R u27 Z1232 27) 57),(R u6 Z1920 6),(R u36 Z2661 36)⟩,⟨⟨(R u7 Z697 7),Z4053,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1419,(R (R Z2140 u44 44) u58 58),(R u63 Z2824 63)⟩,⟨Z880,Z1526,(R Z2328 u125 125),(R (R (R Z3311 u112 112) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3598,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1091 70),Z1736,(R Z2562 u58 58)⟩,⟨⟨Z574,Z3840,Z574,Z574⟩,(R Z1295 u58 58),Z1958,Z2707⟩,⟨⟨Z735,Z4087,Z735,Z735⟩,Z1456,(R (R Z2191 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨(R u27 Z916 27),(R u63 (R u27 Z1552 27) 63),Z2360,Z3341⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3670,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u7 Z1129 7),Z1789,(R Z2592 u122 122)⟩,⟨⟨Z622,Z3877,Z622,Z622⟩,(R (R u27 Z1345 27) u59 59),(R u71 Z2002 71),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z795 1),(R (R Z4119 u56 56) u120 120),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1483,Z2220,Z3087⟩,⟨Z977,(R Z1611 u64 64),(R u48 Z2389 48),Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3486,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1004,Z1640,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u27 Z490 27),Z3759,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1200,Z1889,Z2642⟩,⟨⟨(R u70 Z670 70),Z4037,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1391,(R u121 Z2096 121),(R Z2800 u120 120)⟩,⟨⟨Z854,Z4151,Z854,Z854⟩,Z1511,Z2306,Z3204⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3569,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1057,(R u36 Z1695 36),(R u121 Z2523 121)⟩,⟨⟨(R Z550 u44 44),Z3803,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1251 121),(R u6 Z1925 6),Z2675⟩,⟨⟨(R u7 Z704 7),Z4058,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1423 u91 91),Z2154,(R (R Z2853 u120 120) u127 127)⟩,⟨Z889,Z1531,(R u48 Z2332 48),Z3317⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3614,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u70 Z1099 70),(R Z1744 u66 66),Z2568⟩,⟨⟨Z578,Z3859,Z578,Z578⟩,Z1303,(R u7 Z1968 7),(R Z2725 u61 61)⟩,⟨⟨(R u48 Z752 48),Z4093,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1462,Z2198,(R u121 Z3028 121)⟩,⟨Z931,(R (R Z1582 u91 91) u127 127),Z2365,Z3373⟩⟩,⟨⟨⟨Z453,Z3708,Z453,Z453⟩,(R u71 Z1144 71),(R (R Z1797 u67 67) u100 100),Z2607⟩,⟨⟨(R Z630 u69 69),Z4015,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1375,(R u48 (R u36 Z2016 36) 48),Z2759⟩,⟨⟨(R u1 Z806 1),Z4125,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,Z2253,Z3097⟩,⟨Z983,Z1617,(R u63 Z2396 63),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3509,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1034,(R u1 Z1650 1),(R u57 Z2493 57)⟩,⟨⟨Z504,Z3773,Z504,Z504⟩,(R (R Z1215 u72 72) u120 120),(R Z1900 u69 69),Z2646⟩,⟨⟨(R u70 Z677 70),Z4042,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1395,(R u121 Z2104 121),Z2804⟩,⟨⟨Z863,Z4156,Z863,Z863⟩,Z1516,Z2313,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3575,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1069 6),(R u36 Z1704 36),(R u121 Z2531 121)⟩,⟨⟨Z554,Z3818,Z554,Z554⟩,(R Z1263 u91 91),(R u70 Z1941 70),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R u71 Z720 71),Z4077,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,(R Z2164 u122 122),(R u57 Z2926 57)⟩,⟨(R Z896 u66 66),(R u27 Z1535 27),Z2339,Z3321⟩⟩,⟨⟨⟨Z425,Z3620,Z425,Z425⟩,Z1105,(R u36 Z1749 36),Z2577⟩,⟨⟨(R Z602 u5 5),Z3863,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1318 u122 122),(R u7 Z1977 7),Z2733⟩,⟨⟨Z768,(R (R Z4098 u56 56) u120 120),Z768,Z768⟩,Z1471,Z2205,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R (R Z949 u67 67) u91 91),Z1587,(R Z2377 u112 112),Z3380⟩⟩,⟨⟨⟨Z460,Z3715,Z460,Z460⟩,(R u71 Z1152 71),(R (R u36 Z1820 36) u44 44),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z638 6),Z4021,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1379 27),Z2064,Z2770⟩,⟨⟨(R u65 Z824 65),Z4129,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,(R (R Z2271 u100 100) u112 112),(R Z3101 u122 122)⟩,⟨Z989,Z1625,Z2419,Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
