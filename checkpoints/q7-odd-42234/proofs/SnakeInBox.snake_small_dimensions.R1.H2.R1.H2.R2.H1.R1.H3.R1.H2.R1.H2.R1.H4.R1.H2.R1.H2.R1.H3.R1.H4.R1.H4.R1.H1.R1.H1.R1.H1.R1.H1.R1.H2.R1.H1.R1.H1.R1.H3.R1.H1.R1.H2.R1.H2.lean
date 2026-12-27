import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2473764 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303419363537) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 105565330604086) (lf 30239321546787) (lf 30239321546787)) (lf 864796144299262110) (lf 122610245001371)) (node (node (lf 1695903) (lf 1157563659344150720) (lf 1695903) (lf 1695903)) (node (lf 12685025453) (lf 131956428636256) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 123710025162911)) (node (node (lf 118209782145171) (lf 3187075) (lf 118209782145171) (lf 118209782145171)) (lf 12685090981) (lf 14832738501) (lf 468430992672604198)) (node (node (lf 2214846491) (lf 16107044871) (lf 2214846491) (lf 2214846491)) (lf 105016045559979) (lf 50583239688212) (lf 62129722712141))) (node (node (node (lf 303109) (lf 6577340466) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 123157785346106) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744825) (lf 68725718605853)) (node (node (lf 1812127763) (lf 3293453) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 1035941177349128326) (lf 123710025212121)) (node (node (lf 101715631349909) (lf 12885991488) (lf 101715631349909) (lf 101715631349909)) (lf 101717107957927) (lf 16040714439) (lf 8121032807)) (node (node (lf 1318945) (lf 589841) (lf 1318945) (lf 1318945)) (lf 35738222026781) (lf 51682885648454) (lf 139104396091597))) (node (node (node (lf 40134926082057) (lf 140754200363192) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831894059) (lf 14227767368) (lf 58827831894059) (lf 58827831894059)) (lf 5033730115) (lf 139103053766869)) (node (node (lf 46730922074131) (lf 3244315) (lf 46730922074131) (lf 46730922074131)) (lf 62126769446953) (lf 58829979607107) (lf 9445746397716005191840)) (node (node (lf 102814874558611) (lf 16107217008) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558553) (lf 132506252353743) (lf 62129453998121)) (node (node (lf 123708011454621) (lf 16643981329) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021021) (lf 999917328870719638) (lf 61030076833871))) (node (node (node (lf 1679517) (lf 140754468831420) (lf 1679517) (lf 1679517)) (node (lf 1417261) (lf 138552693194836) (lf 1417261) (lf 1417261)) (lf 46734143692867) (lf 53332690034775)) (node (node (lf 47830433718291) (lf 3309885) (lf 47830433718291) (lf 47830433718291)) (lf 11289668611578869858322) (lf 1679437) (lf 15504007331)) (node (node (lf 6241394717) (lf 12885426183) (lf 6241394717) (lf 6241394717)) (lf 16711688377) (lf 14430150867) (lf 131407546245323)) (node (node (lf 12013838499) (lf 136349643374616) (lf 12013838499) (lf 12013838499)) (lf 4362592287) (lf 51133398278219) (lf 1076488969238724782)))) (node (node (node (node (lf 1335429) (lf 141303419347153) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 119858981978166) (lf 56628540153895) (lf 56628540153895)) (lf 2398355985748246003744) (lf 999920078253801626)) (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (node (lf 15906349229) (lf 131956831289446) (lf 15906349229) (lf 15906349229)) (lf 56630687899719) (lf 1008928926708973726)) (node (node (lf 7896026202252887867526) (lf 1187845) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103366442500260) (lf 5436465227) (lf 131407277777095)) (node (node (lf 3468267126628559306774) (lf 16912449543) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 103916399583387) (lf 117112149942421) (lf 8389533805))) (node (node (node (lf 1351813) (lf 15168323762) (lf 1351813) (lf 1351813)) (node (lf 26940786663433) (lf 136351925076026) (lf 26940786663433) (lf 26940786663433)) (lf 141300197728441) (lf 68725987057741)) (node (node (lf 3025491222364862709779) (lf 3244303) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819226791) (lf 57729259987013) (lf 123710025179297)) (node (node (lf 7969714099905612644488) (lf 14228168788) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107859607) (lf 53331750412361) (lf 62129454243913)) (node (node (lf 35736342732825) (lf 14362001425) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311917) (lf 423386199232135190) (lf 1080994218401956012))) (node (node (node (lf 237585) (lf 2072701) (lf 237585) (lf 237585)) (node (lf 102816082665643) (lf 15435874376) (lf 102816082665643) (lf 102816082665643)) (lf 3615931174303144902723) (lf 123709890928845)) (node (node (lf 10182981046451145187332) (lf 3178789) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 132503030849709) (lf 120410416455883) (lf 1859683)) (node (node (lf 120407194820755) (lf 16912523388) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136281) (lf 1080987069898670224) (lf 16644907238)) (node (node (lf 8265006124671624773776) (lf 10200875032) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472877) (lf 136904298930391) (lf 7449927727))) (node (node (node (lf 385041) (lf 7449862207) (lf 385041) (lf 385041)) (node (lf 7315234859) (lf 128657222615126) (lf 7315234859) (lf 7315234859)) (lf 46734412161093) (lf 6510338127)) (node (node (lf 30238650327059) (lf 3227975) (lf 30238650327059) (lf 30238650327059)) (lf 1466515) (lf 6241787981) (lf 7315677253)) (node (node (lf 10805813403) (lf 14227767303) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 14698602707) (lf 130307900137643)) (node (node (lf 15235080355) (lf 12885426216) (lf 15235080355) (lf 15235080355)) (lf 4228341807) (lf 423388948615282714) (lf 508967238281003088)))) (node (node (node (node (lf 1597575) (lf 9445818464107210014896) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 131953610063926) (lf 100617059360931) (lf 100617059360931)) (lf 292768064398032928) (lf 53332555817045)) (node (node (lf 1187977) (lf 3260675) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 136355146301546) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 1843297)) (node (node (lf 31338296188951) (lf 10201636888) (lf 31338296188951) (lf 31338296188951)) (lf 103366442385556) (lf 14027448523) (lf 131407143526567)) (node (node (lf 14966595743) (lf 327697) (lf 14966595743) (lf 14966595743)) (lf 102816351084699) (lf 121510330671253) (lf 68727060930605))) (node (node (node (lf 188423) (lf 991288) (lf 188423) (lf 188423)) (node (lf 3837138962656239321096) (lf 117660629778496) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 141300197630113) (lf 105180088500219139439820828)) (node (node (lf 14161191059) (lf 3178773) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 360328107062231048) (lf 123709890961617)) (node (node (lf 1269787) (lf 14630821978) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 62127843418185) (lf 8121098345)) (node (node (lf 87045020344130017658339344) (lf 15033171985) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12953559227) (lf 122610110881943) (lf 62129856929895))) (node (node (node (lf 9887797121271134814212) (lf 8389361724) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167038635) (lf 16912449608) (lf 129205167038635) (lf 129205167038635)) (lf 15235326147) (lf 139103322218653)) (node (node (lf 14295408787) (lf 3162411) (lf 14295408787) (lf 14295408787)) (lf 1080961229026328720) (lf 129207314784459) (lf 811043)) (node (node (lf 981871590655615122) (lf 10200743943) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 6107603027) (lf 61030211084331)) (node (node (lf 2885984291) (lf 10201137176) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401632412) (lf 123709622493337) (lf 132507192058063))) (node (node (node (lf 9961593105864873607174) (lf 141304224686305) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009381) (lf 123159932829786) (lf 4094009381) (lf 4094009381)) (lf 97926090784102505085681668) (lf 52232909938719)) (node (node (lf 84022336846697872777953286) (lf 3178833) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550824099) (lf 7315628109) (lf 59380608024644)) (node (node (lf 10805813397) (lf 14630469639) (lf 10805813397) (lf 10805813397)) (lf 33539064422427) (lf 14698569875) (lf 1071986469458690250)) (node (node (lf 1351717) (lf 14630469672) (lf 1351717) (lf 1351717)) (lf 106115691405487) (lf 122610379350227) (lf 508967238012370992)))) (node (node (node (node (lf 873787397950718084) (lf 9445818463007429755056) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 819750800901554310) (lf 12482838586) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115691421857) (lf 51133398294605)) (node (node (lf 1204243) (lf 3178765) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 138555109113976) (lf 4228243495) (lf 4228243495)) (lf 127007486173379) (lf 53332622934048)) (node (node (lf 252219172996694024) (lf 12214902838) (lf 252219172996694024) (lf 252219172996694024)) (lf 279253966913945622) (lf 13893198023) (lf 1071984270166769830)) (node (node (lf 12819095703) (lf 12482723857) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 990909030104334484) (lf 132507057873101))) (node (node (node (lf 1237127) (lf 141303956185273) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 128655746220096) (lf 1400875) (lf 1400875)) (lf 9445602264933595480224) (lf 123709890977997)) (node (node (lf 12013756563) (lf 3162391) (lf 12013756563) (lf 12013756563)) (lf 62126769446959) (lf 1663051) (lf 141302345474209)) (node (node (lf 50031738707987) (lf 15436128358) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552431766) (lf 101553901283135817486237712) (lf 8121032745)) (node (node (lf 106113677910169) (lf 15704342545) (lf 106113677910169) (lf 106113677910169)) (lf 12685107373) (lf 999917878962176198) (lf 62129856897071))) (node (node (node (lf 1286277) (lf 141304224653501) (lf 1286277) (lf 1286277)) (node (lf 129205167022243) (lf 126458065109076) (lf 129205167022243) (lf 129205167022243)) (lf 14161633475) (lf 9298167940976811278492)) (node (node (lf 14295474325) (lf 3211569) (lf 14295474325) (lf 14295474325)) (lf 3691405347) (lf 129207314768067) (lf 7181459523)) (node (node (lf 4093878299) (lf 12214255623) (lf 4093878299) (lf 4093878299)) (lf 106115288719513) (lf 5839151171) (lf 495455339819909162)) (node (node (lf 6644129827) (lf 123155503644696) (lf 6644129827) (lf 6644129827)) (lf 4362592315) (lf 1117012018962530456) (lf 1080995317913796814))) (node (node (node (lf 1302663) (lf 141303956250817) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 136354072559706) (lf 11611234469) (lf 11611234469)) (lf 954875284410613892) (lf 123710025195735)) (node (node (lf 118208171548823) (lf 3342685) (lf 118208171548823) (lf 118208171548823)) (lf 12416606357) (lf 15906480331) (lf 59380607778852)) (node (node (lf 14832345237) (lf 15435874311) (lf 14832345237) (lf 14832345237)) (lf 279256166205636634) (lf 50583239802948) (lf 1071985919098699946)) (node (node (lf 10773096719422698307588) (lf 16107044904) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 105015911309487) (lf 121510733439131) (lf 132507192107217))))) (node (node (node (node (node (lf 548899) (lf 141303419347177) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 12214403126) (lf 56627600613411) (lf 56627600613411)) (lf 864796144030826654) (lf 120410684874907)) (node (node (lf 1695919) (lf 1157563658807279808) (lf 1695919) (lf 1695919)) (node (lf 15906250925) (lf 136354475212896) (lf 15906250925) (lf 15906250925)) (lf 56629748359235) (lf 122610245099727)) (node (node (lf 118209782210711) (lf 3219847) (lf 118209782210711) (lf 118209782210711)) (lf 12685090965) (lf 15906480325) (lf 495452590436827174)) (node (node (lf 2214846487) (lf 16107233392) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 121510599237843) (lf 8389501035))) (node (node (node (lf 565253) (lf 1859795) (lf 565253) (lf 565253)) (node (lf 31338833174565) (lf 126456320278586) (lf 31338833174565) (lf 31338833174565)) (lf 141300197744801) (lf 53332555767885)) (node (node (lf 3422740499) (lf 3326221) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 1035945575395639430) (lf 141302345490653)) (node (node (lf 119307817394325) (lf 589829) (lf 119307817394325) (lf 119307817394325)) (lf 101717107957911) (lf 16040845519) (lf 7047274569)) (node (node (lf 35736342749209) (lf 1187912) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311931) (lf 51682885648406) (lf 139104396091565))) (node (node (node (lf 79790579942186610048679940) (lf 140754200232120) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827831861283) (lf 14362001480) (lf 58827831861283) (lf 58827831861283)) (lf 5570601027) (lf 121510733455517)) (node (node (lf 46731190542357) (lf 3277083) (lf 46731190542357) (lf 46731190542357)) (lf 91880723694654925561987088) (lf 12175256455500821782594) (lf 9445746397716005126304)) (node (node (lf 120407060603027) (lf 16643981317) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023607) (lf 132506252353741) (lf 66527500509225)) (node (node (lf 123708011454617) (lf 16644186232) (lf 123708011454617) (lf 123708011454617)) (lf 12953559213) (lf 123709622509781) (lf 7449960527))) (node (node (node (lf 1679533) (lf 140754468700348) (lf 1679533) (lf 1679533)) (node (lf 3288703019) (lf 119861129461846) (lf 3288703019) (lf 3288703019)) (lf 4899512387) (lf 6510338139)) (node (node (lf 30238650343447) (lf 3350935) (lf 30238650343447) (lf 30238650343447)) (lf 1499315) (lf 5436448843) (lf 15772442819)) (node (node (lf 4093878293) (lf 12886007872) (lf 4093878293) (lf 4093878293)) (lf 16711622809) (lf 14698586323) (lf 131407546245291)) (node (node (lf 15235063971) (lf 138548666662936) (lf 15235063971) (lf 15235063971)) (lf 34638576148527) (lf 51133398212635) (lf 1974385)))) (node (node (node (node (lf 1597573) (lf 141303419314385) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 123157516910646) (lf 56628540137507) (lf 56628540137507)) (lf 292768064666533936) (lf 990912328639266970)) (node (node (lf 270353) (lf 3195139) (lf 270353) (lf 270353)) (node (lf 8707709976289488486564) (lf 136354877866086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834057990211) (lf 1008928926708908190)) (node (node (lf 7896026205551489900678) (lf 1089553) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103366442500244) (lf 5436465223) (lf 131407277777063)) (node (node (lf 10805829787) (lf 16912539772) (lf 10805829787) (lf 10805829787)) (lf 105015911276715) (lf 121510599237829) (lf 7584194637))) (node (node (node (lf 1613957) (lf 2039929) (lf 1613957) (lf 1613957)) (node (lf 57727649128487) (lf 138550948364346) (lf 57727649128487) (lf 57727649128487)) (lf 106115557105825) (lf 68725987057693)) (node (node (lf 10134659219) (lf 3260687) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 57729796874311) (lf 141302345490641)) (node (node (lf 7969822186296669536392) (lf 14362001413) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642841255) (lf 62127843434569) (lf 62129454243881)) (node (node (lf 53328528777241) (lf 14362484822) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311901) (lf 119311441748167) (lf 1135037413930401964))) (node (node (node (lf 368657) (lf 68726792364093) (lf 368657) (lf 368657)) (node (lf 129204361732267) (lf 15704342600) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 139103322218709)) (node (node (lf 10268876947) (lf 3309861) (lf 10268876947) (lf 10268876947)) (lf 132504104607919) (lf 129206509478091) (lf 843875)) (node (node (lf 120409073901723) (lf 1187847) (lf 120409073901723) (lf 120409073901723)) (lf 35737953443865) (lf 1080987069898653840) (lf 16644964585)) (node (node (lf 8265006124671490523280) (lf 100065759117336) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139101174472861) (lf 123709622509721) (lf 132507192090855))) (node (node (node (lf 647185) (lf 141304224751857) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 131955757547606) (lf 3288703013) (lf 3288703013)) (lf 5167980613) (lf 6510338079)) (node (node (lf 47830836371475) (lf 3162443) (lf 47830836371475) (lf 47830836371475)) (lf 12550856883) (lf 7315529805) (lf 7315677221)) (node (node (lf 10537361557) (lf 14228185172) (lf 10537361557) (lf 10537361557)) (lf 34638710399003) (lf 14430134467) (lf 131407411962059)) (node (node (lf 12013887651) (lf 589864) (lf 12013887651) (lf 12013887651)) (lf 4228341791) (lf 423388948615217178) (lf 508967238281003056)))) (node (node (node (node (lf 1335443) (lf 8892402629997261095088) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 136351656640566) (lf 127005338427555) (lf 127005338427555)) (lf 292766964886405152) (lf 53332555817037)) (node (node (lf 1319057) (lf 3326211) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 138554169589866) (lf 4228259887) (lf 4228259887)) (lf 98530627489893313900199942) (lf 53332689952801)) (node (node (lf 18143619751945) (lf 327685) (lf 18143619751945) (lf 18143619751945)) (lf 1499191) (lf 14027448519) (lf 1071984270166999238)) (node (node (lf 10671579287) (lf 1187880) (lf 10671579287) (lf 10671579287)) (lf 855787295844221098) (lf 990910679573217476) (lf 8389501005))) (node (node (node (lf 319495) (lf 8121024568) (lf 319495) (lf 319495)) (node (lf 3837174991453258285064) (lf 119859653066816) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 7121298999747529801888) (lf 105181121531399715726917660)) (node (node (lf 10403111059) (lf 3227925) (lf 10403111059) (lf 10403111059)) (lf 62125695688749) (lf 468414498119122952) (lf 141302345474265)) (node (node (lf 32437673631771) (lf 15033171973) (lf 32437673631771) (lf 32437673631771)) (lf 855785096552530086) (lf 62128917192781) (lf 7584161865)) (node (node (lf 88521357631641) (lf 15033573472) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187757) (lf 122609976631495) (lf 7584211051))) (node (node (node (lf 1286289) (lf 68726725247036) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 117661971955796) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 139103053717709)) (node (node (lf 10537345173) (lf 3244331) (lf 10537345173) (lf 10537345173)) (lf 1080969475564863632) (lf 120410416439491) (lf 7181492323)) (node (node (lf 1286173) (lf 10201653272) (lf 1286173) (lf 1286173)) (lf 12953526455) (lf 5704933443) (lf 59930564976683)) (node (node (lf 2886000675) (lf 116558433779736) (lf 2886000675) (lf 2886000675)) (lf 1564735) (lf 136903762026649) (lf 132507192058031))) (node (node (node (lf 1302673) (lf 141304224686273) (lf 1302673) (lf 1302673)) (node (lf 7315234853) (lf 126458467762266) (lf 7315234853) (lf 7315234853)) (lf 117111747289283) (lf 6376087583)) (node (node (lf 100615582834835) (lf 3211601) (lf 100615582834835) (lf 100615582834835)) (lf 12550824083) (lf 14027432139) (lf 59380608024612)) (node (node (lf 12684894365) (lf 14630838362) (lf 12684894365) (lf 12684894365)) (lf 32439015923739) (lf 8043744303020015894674) (lf 1071986469458690218)) (node (node (lf 24741763391523) (lf 15033172008) (lf 24741763391523) (lf 24741763391523)) (lf 106115691405471) (lf 122610379350219) (lf 508966138500743216)))) (node (node (node (node (lf 1089541) (lf 811091) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 116560715481146) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197744829) (lf 68725718605909)) (node (node (lf 1543675923) (lf 3195149) (lf 1543675923) (lf 1543675923)) (lf 11879702699) (lf 127008023044291) (lf 436900847076114464)) (node (node (lf 252219172996677640) (lf 12482723845) (lf 252219172996677640) (lf 252219172996677640)) (lf 252231819058266134) (lf 14966972619) (lf 1071983720075411622)) (node (node (lf 14966579351) (lf 12483436602) (lf 14966579351) (lf 14966579351)) (lf 855786745484361882) (lf 990910679573102740) (lf 132507057873069))) (node (node (node (lf 1368199) (lf 141303956054201) (lf 1368199) (lf 1368199)) (node (lf 32438747504683) (lf 131954281152576) (lf 32438747504683) (lf 32438747504683)) (lf 9445602264933327044768) (lf 139103322218715)) (node (node (lf 14161240211) (lf 3277079) (lf 14161240211) (lf 14161240211)) (lf 35737416605737) (lf 58829979623499) (lf 123709622460577)) (node (node (lf 10404224882845128286226) (lf 15704342533) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855784546461073558) (lf 101553901350691461298487312) (lf 7047028777)) (node (node (lf 123705863954585) (lf 15704662122) (lf 123705863954585) (lf 123705863954585)) (lf 12685107357) (lf 999917878962176150) (lf 7584211023))) (node (node (node (lf 1417349) (lf 141304224522429) (lf 1417349) (lf 1417349)) (node (lf 837765199746654370) (lf 128657088397396) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235375299) (lf 9298154428528259072156)) (node (node (lf 7822122132367603810436) (lf 3227955) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405331) (lf 981897982156300482) (lf 7181459491)) (node (node (lf 6241361947) (lf 12214919222) (lf 6241361947) (lf 6241361947)) (lf 136902151184567) (lf 5839151123) (lf 486447590205374506)) (node (node (lf 3615787041520735256611) (lf 126454038577176) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738356211759) (lf 1117015867454570648) (lf 1080995317913796782))) (node (node (node (lf 1433735) (lf 141303956119745) (lf 1433735) (lf 1433735)) (node (lf 12684992683) (lf 138553095848026) (lf 12684992683) (lf 12684992683)) (lf 116561924366468) (lf 123710025195727)) (node (node (lf 118209782161559) (lf 3318163) (lf 118209782161559) (lf 118209782161559)) (lf 12685041829) (lf 14027432133) (lf 1892455)) (node (node (lf 14832607389) (lf 15436144742) (lf 14832607389) (lf 14832607389)) (lf 279256166205571098) (lf 50583239802900) (lf 1941613)) (node (node (lf 11611185315) (lf 16643981352) (lf 11611185315) (lf 11611185315)) (lf 105015911309471) (lf 121510733373595) (lf 141303419363561))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132507057856721) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 116560447045686) (lf 30239724216359) (lf 30239724216359)) (lf 860289795624386718) (lf 999920078253867210)) (node (node (lf 927837191354318982) (lf 1157561459784024256) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992677) (lf 138553498501216) (lf 12684992677) (lf 12684992677)) (lf 47834058006599) (lf 122610245099679)) (node (node (lf 6715326495144419672198) (lf 1105925) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416491669) (lf 15906611405) (lf 128108608643271)) (node (node (lf 2080595991) (lf 16643981319) (lf 2080595991) (lf 2080595991)) (lf 103916399648939) (lf 119311307530389) (lf 7315742797))) (node (node (node (lf 1122437) (lf 1859763) (lf 1122437) (lf 1122437)) (node (lf 57727112241189) (lf 128655343566906) (lf 57727112241189) (lf 57727112241189)) (lf 106115557171377) (lf 68725987057749)) (node (node (lf 5570224147) (lf 3162383) (lf 5570224147) (lf 5570224147)) (lf 12819226795) (lf 1035945575865442438) (lf 123710025179345)) (node (node (lf 119309428007061) (lf 1089608) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091751) (lf 8781650092566125297862) (lf 7047274537)) (node (node (lf 53328528793625) (lf 14227767313) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860077) (lf 47834259308566) (lf 1135039063399416012))) (node (node (node (lf 684626317392527492) (lf 136904768684216) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994520702001000833058) (lf 14630469704) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033746499) (lf 139103053766861)) (node (node (lf 10182728842672787832836) (lf 3211553) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 91882494582086001678942224) (lf 12175328513094859710530) (lf 9445746397715736690848)) (node (node (lf 120409073885339) (lf 16644087928) (lf 120409073885339) (lf 120409073885339)) (lf 31339772715033) (lf 1008921229322190992) (lf 136905372803303)) (node (node (lf 7084274890716363292816) (lf 16912449553) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953559197) (lf 136903762043093) (lf 7449960495))) (node (node (node (lf 918828892453732484) (lf 139104060407996) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3020251173) (lf 123159664394326) (lf 3020251173) (lf 3020251173)) (lf 46734412128323) (lf 6510338135)) (node (node (lf 47830836387863) (lf 3342661) (lf 47830836387863) (lf 47830836387863)) (lf 1532083) (lf 7315497035) (lf 15772442787)) (node (node (lf 6241361941) (lf 589831) (lf 6241361941) (lf 6241361941)) (lf 136902151184537) (lf 14295916739) (lf 130307900334283)) (node (node (lf 11476983971) (lf 12214255656) (lf 11476983971) (lf 11476983971)) (lf 34638576148511) (lf 50033349713947) (lf 62129856946225)))) (node (node (node (node (lf 1204359) (lf 141303419314353) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 126456051843126) (lf 56628540203047) (lf 56628540203047)) (lf 292768064666533920) (lf 999919527894007962)) (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (lf 56630151012419) (lf 1008928926440472734)) (node (node (lf 7896026205551422750854) (lf 1187973) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101167016476820) (lf 5302214727) (lf 128108608413863)) (node (node (lf 10805829783) (lf 10200743953) (lf 10805829783) (lf 10805829783)) (lf 105015911276699) (lf 121510599237781) (lf 7584194605))) (node (node (node (lf 1105927) (lf 991336) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 12885491776) (lf 26940786647049) (lf 26940786647049)) (lf 141300197728417) (lf 68725718556749)) (node (node (lf 10403094675) (lf 3293455) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 57729796874309) (lf 123710025113761)) (node (node (lf 7969822190145161576584) (lf 14362386518) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642841239) (lf 62128917192783) (lf 66527500754985)) (node (node (lf 53330676293661) (lf 14630469649) (lf 53330676293661) (lf 53330676293661)) (lf 11658630518499585654812) (lf 119311441748119) (lf 1135039063399170220))) (node (node (node (lf 630801) (lf 8389492828) (lf 630801) (lf 630801)) (node (lf 102815948431523) (lf 16107044936) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 123709890928797)) (node (node (lf 117108257235091) (lf 3227943) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 120410282221763) (lf 876643)) (node (node (lf 120409073868947) (lf 1105937) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023593) (lf 1728595) (lf 1925227)) (node (node (lf 1335331) (lf 102264782405656) (lf 1335331) (lf 1335331)) (lf 16980091053) (lf 136903762043033) (lf 132507192090831))) (node (node (node (lf 385055) (lf 141304224751841) (lf 385055) (lf 385055)) (node (lf 4094042157) (lf 136353804124246) (lf 4094042157) (lf 4094042157)) (lf 5704851525) (lf 52232909938767)) (node (node (lf 47832446984211) (lf 3244363) (lf 47832446984211) (lf 47832446984211)) (lf 12282388643) (lf 6241755205) (lf 7315726373)) (node (node (lf 12684861595) (lf 14362001415) (lf 12684861595) (lf 12684861595)) (lf 33539064487979) (lf 14430134419) (lf 131407411962027)) (node (node (lf 15235113123) (lf 14227767336) (lf 15235113123) (lf 15235113123)) (lf 4228309023) (lf 414381199000682522) (lf 4169459615997977296944)))) (node (node (node (node (lf 1597587) (lf 9445818464107209818288) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 138550679928886) (lf 127005875298467) (lf 127005875298467)) (lf 106115691421881) (lf 68725987057755)) (node (node (lf 1450129) (lf 3350935) (lf 1450129) (lf 1450129)) (node (lf 3154468903) (lf 136355548954736) (lf 3154468903) (lf 3154468903)) (lf 98531217785703672605851654) (lf 53332555735073)) (node (node (lf 252219172996694036) (lf 1089576) (lf 252219172996694036) (lf 252219172996694036)) (lf 30239992635415) (lf 14966989007) (lf 1071984270166999206)) (node (node (lf 12819095707) (lf 12214255633) (lf 12819095707) (lf 12819095707)) (lf 855787295844221082) (lf 990910679573217428) (lf 8389500973))) (node (node (node (lf 581639) (lf 8121024568) (lf 581639) (lf 581639)) (node (lf 3837174995301750325256) (lf 123158187999296) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9445602264933595545776) (lf 105181121517887267174711324)) (node (node (lf 12013723795) (lf 3277077) (lf 12013723795) (lf 12013723795)) (lf 35737416622121) (lf 468418346611163144) (lf 123709890961569)) (node (node (lf 50031738724379) (lf 15033475168) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552530070) (lf 62128917192777) (lf 7584161833)) (node (node (lf 106113677910173) (lf 15435874321) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187741) (lf 118211661586583) (lf 7584211047))) (node (node (node (lf 1417361) (lf 68726725247036) (lf 1417361) (lf 1417361)) (node (lf 129204361715875) (lf 119860995244116) (lf 129204361715875) (lf 129204361715875)) (lf 14161600707) (lf 139103053717661)) (node (node (lf 117108525703317) (lf 3260715) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 129206509461699) (lf 6913024067)) (node (node (lf 2214830107) (lf 327687) (lf 2214830107) (lf 2214830107)) (lf 12416639129) (lf 5704933395) (lf 495455339820105802)) (node (node (lf 3422871587) (lf 117657945423896) (lf 3422871587) (lf 3422871587)) (lf 35738356244535) (lf 136904298930329) (lf 131407411994831))) (node (node (node (lf 1433745) (lf 141304224555201) (lf 1433745) (lf 1433745)) (node (lf 7315365933) (lf 128657491050586) (lf 7315365933) (lf 7315365933)) (lf 112163408068740) (lf 6376054863)) (node (node (lf 118207768879251) (lf 3342673) (lf 118207768879251) (lf 118207768879251)) (lf 12685090995) (lf 13758980293) (lf 57181181870116)) (node (node (lf 14832378013) (lf 15033171975) (lf 14832378013) (lf 14832378013)) (lf 2287666513556575436826) (lf 1744981) (lf 1071986469458493610)) (node (node (lf 2751766563) (lf 15435874344) (lf 2751766563) (lf 2751766563)) (lf 106115691372719) (lf 122610379350171) (lf 132507192107241)))) (node (node (node (node (lf 73733) (lf 811059) (lf 73733) (lf 73733)) (node (lf 1035927981061849222) (lf 117660227125306) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 106115691389105) (lf 51133398294557)) (node (node (lf 1812111379) (lf 3244301) (lf 1812111379) (lf 1812111379)) (lf 11879702695) (lf 127008023109831) (lf 53332622835744)) (node (node (lf 101715094462613) (lf 12483338298) (lf 101715094462613) (lf 101715094462613)) (lf 279253966913847318) (lf 16040714443) (lf 1908841)) (node (node (lf 14966841503) (lf 12885426193) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 1761367) (lf 139104127639757))) (node (node (node (lf 1630343) (lf 136904835801273) (lf 1630343) (lf 1630343)) (node (lf 58826892337187) (lf 136352327729216) (lf 58826892337187) (lf 58826892337187)) (lf 9445602263833815416992) (lf 123709890977949)) (node (node (lf 7748434236364146507923) (lf 3162395) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695672361) (lf 50033081278531) (lf 9445746397716005191888)) (node (node (lf 10404368998033204142098) (lf 15704563818) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 123709085573325) (lf 66528037642313)) (node (node (lf 123708011454623) (lf 16107044881) (lf 123708011454623) (lf 123708011454623)) (lf 16980091067) (lf 972895731106496662) (lf 7584210991))) (node (node (node (lf 1679493) (lf 139104127525053) (lf 1679493) (lf 1679493)) (node (lf 1053937981860438178) (lf 131955623329876) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8338874188302428700867) (lf 9298167940976408625308)) (node (node (lf 1237015) (lf 3277107) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 1053955576194228418) (lf 15772475619)) (node (node (lf 2214830101) (lf 12482723847) (lf 2214830101) (lf 2214830101)) (lf 136901614297241) (lf 6107586627) (lf 495454789460115498)) (node (node (lf 11208532131) (lf 128653061865496) (lf 11208532131) (lf 11208532131)) (lf 35738356211743) (lf 1117015867454554264) (lf 1080995317913600174))) (node (node (node (lf 1695879) (lf 141303419248833) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 126458870415456) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 123710025195679)) (node (node (lf 100615985488019) (lf 3285391) (lf 100615985488019) (lf 100615985488019)) (lf 12685041813) (lf 14832771277) (lf 495453140528414790)) (node (node (lf 8117414157133615939732) (lf 15704342535) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 270248416591036442) (lf 46734747664404) (lf 7584194667)) (node (node (lf 94569074278532) (lf 16912449576) (lf 94569074278532) (lf 94569074278532)) (lf 864796144299327662) (lf 122610245066955) (lf 132507192074449))))) (node (node (node (node (node (lf 1204357) (lf 132507057856689) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 117659958689846) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 999920078253867162)) (node (node (lf 1187857) (lf 3162371) (lf 1187857) (lf 1187857)) (node (lf 15906218149) (lf 128658296356966) (lf 15906218149) (lf 15906218149)) (lf 56630151028807) (lf 1008928926708973774)) (node (node (lf 7895918115861830975622) (lf 1089543) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12684927125) (lf 8707854109071898132676) (lf 128108608643239)) (node (node (lf 6375596059) (lf 16644104312) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 121510330785941) (lf 7315742765))) (node (node (node (lf 1220741) (lf 1728691) (lf 1220741) (lf 1220741)) (node (lf 31339370061863) (lf 131953878499386) (lf 31339370061863) (lf 31339370061863)) (lf 106115557171361) (lf 53332555767837)) (node (node (lf 3422773267) (lf 3211535) (lf 3422773267) (lf 3422773267)) (lf 16040452267) (lf 44535120453701) (lf 141302345490649)) (node (node (lf 6789122479188201341064) (lf 14227767301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091735) (lf 1712209) (lf 66528037642343)) (node (node (lf 53330676293663) (lf 14228267092) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860061) (lf 51682885550102) (lf 1135039063399415980))) (node (node (node (lf 79174032212100) (lf 1153058409375531192) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783114616866) (lf 15033172040) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644359235) (lf 139103053766813)) (node (node (lf 10182981046450943836164) (lf 3277089) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 106114751783085) (lf 113813212455107) (lf 9445746396616225063072)) (node (node (lf 102815008776339) (lf 16912449541) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136297) (lf 1080978823360118928) (lf 16108036326)) (node (node (lf 8264866511433774596240) (lf 16912621692) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 16980123837) (lf 119311441764505) (lf 7449927759))) (node (node (node (lf 253969) (lf 1153060608667254972) (lf 253969) (lf 253969)) (node (lf 4094009387) (lf 126458199326806) (lf 4094009387) (lf 4094009387)) (lf 5704818755) (lf 53332690001951)) (node (node (lf 47832447000599) (lf 3211591) (lf 47832447000599) (lf 47832447000599)) (lf 1466531) (lf 5436448837) (lf 1053968771877191842)) (node (node (lf 6241624093) (lf 1105992) (lf 6241624093) (lf 6241624093)) (lf 1116998273120780440) (lf 14295916691) (lf 130307900334251)) (node (node (lf 12013854883) (lf 12482723880) (lf 12013854883) (lf 12013854883)) (lf 4228341815) (lf 423388948615282762) (lf 62129722499121)))) (node (node (node (node (lf 1335431) (lf 9445818464107210014928) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 128655075131446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 292768064666468384) (lf 1810525)) (node (node (lf 663569) (lf 3227907) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 131957099724906) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 1004422578034032798)) (node (node (lf 1253401) (lf 10200743941) (lf 1253401) (lf 1253401)) (lf 103366039732372) (lf 6375989319) (lf 131407143526599)) (node (node (lf 12819112095) (lf 10201735192) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 119311307415701) (lf 68727060930637))) (node (node (node (lf 73735) (lf 8121024568) (lf 73735) (lf 73735)) (node (lf 3837174995301750325284) (lf 116561118134336) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115288670369) (lf 68725718556701)) (node (node (lf 12013707411) (lf 3326223) (lf 12013707411) (lf 12013707411)) (lf 8781505959783715651750) (lf 468418346611163204) (lf 141302345490593)) (node (node (lf 7969822190145161560200) (lf 14630469637) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 100617327796375) (lf 53331750395977) (lf 57731273269289)) (node (node (lf 53330676293657) (lf 14630920282) (lf 53330676293657) (lf 53330676293657)) (lf 11658900734477227884572) (lf 122610110881991) (lf 1957999))) (node (node (node (lf 630829) (lf 8389492796) (lf 630829) (lf 630829)) (node (lf 129204227498147) (lf 16643981384) (lf 129204227498147) (lf 129204227498147)) (lf 14161584323) (lf 139103322218701)) (node (node (lf 10537312403) (lf 3309863) (lf 10537312403) (lf 10537312403)) (lf 864788446912544912) (lf 129206375243971) (lf 811075)) (node (node (lf 837756402579759250) (lf 1187975) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023577) (lf 5839167571) (lf 61030211084363)) (node (node (lf 2617548835) (lf 105563317338136) (lf 2617548835) (lf 2617548835)) (lf 16980091037) (lf 136904298930389) (lf 132507192090799))) (node (node (node (lf 647199) (lf 141304224751809) (lf 647199) (lf 647199)) (node (lf 7315267629) (lf 138552827412566) (lf 7315267629) (lf 7315267629)) (lf 5704884293) (lf 6376087639)) (node (node (lf 47832447049751) (lf 3342667) (lf 47832447049751) (lf 47832447049751)) (lf 12282388627) (lf 7315497029) (lf 7315431461)) (node (node (lf 14832345243) (lf 14362402902) (lf 14832345243) (lf 14832345243)) (lf 33539064487963) (lf 14698569923) (lf 129207851638955)) (node (node (lf 8338730055520019054755) (lf 14362001448) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405495) (lf 423388398255423514) (lf 508967238280806448)))) (node (node (node (node (lf 1597603) (lf 9445818464106941382832) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 105565599039546) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421873) (lf 53332555816989)) (node (node (lf 1712273) (lf 3227913) (lf 1712273) (lf 1712273)) (node (lf 4228243499) (lf 138554572243056) (lf 4228243499) (lf 4228243499)) (lf 118211393151171) (lf 53332622934096)) (node (node (lf 252215324504653832) (lf 12214255621) (lf 252215324504653832) (lf 252215324504653832)) (lf 279253966913945638) (lf 16040730831) (lf 1044962122311188646)) (node (node (lf 14966579355) (lf 12215001142) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 972894631594852500) (lf 139104396091627))) (node (node (node (lf 1122439) (lf 141303956185305) (lf 1122439) (lf 1122439)) (node (lf 3837174995301750308872) (lf 126456722931776) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 9445602264933595545760) (lf 123709890978005)) (node (node (lf 14161207443) (lf 3326229) (lf 14161207443) (lf 14161207443)) (lf 62125695688745) (lf 468418346611146760) (lf 123709890896033)) (node (node (lf 50031738740763) (lf 15435874309) (lf 50031738740763) (lf 50031738740763)) (lf 828762948696850582) (lf 101553310987325458780586000) (lf 8121032777)) (node (node (lf 123705863954589) (lf 15436226662) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472891) (lf 122609976533143) (lf 62129856897103))) (node (node (node (lf 1679505) (lf 141304224653533) (lf 1679505) (lf 1679505)) (node (lf 129205167055019) (lf 123159530176596) (lf 129205167055019) (lf 129205167055019)) (lf 15235342531) (lf 8265136760400524181660)) (node (node (lf 14295441557) (lf 3309867) (lf 14295441557) (lf 14295441557)) (lf 3959873587) (lf 129207314800843) (lf 6913024035)) (node (node (lf 1946378261) (lf 1105960) (lf 1946378261) (lf 1946378261)) (lf 16711622839) (lf 6107619411) (lf 495455339820105770)) (node (node (lf 3422904355) (lf 119856968712216) (lf 3422904355) (lf 3422904355)) (lf 35738356244511) (lf 1008925627905638552) (lf 131407411994799))) (node (node (node (lf 1695889) (lf 141303956250849) (lf 1695889) (lf 1695889)) (node (lf 11879686315) (lf 131956025983066) (lf 11879686315) (lf 11879686315)) (lf 116561454579844) (lf 6376054815)) (node (node (lf 100615985504407) (lf 3277149) (lf 100615985504407) (lf 100615985504407)) (lf 12416606373) (lf 14832738507) (lf 59380205125668)) (node (node (lf 12684861589) (lf 15033491552) (lf 12684861589) (lf 12684861589)) (lf 279256166205636650) (lf 46734814781461) (lf 1062978719843958954)) (node (node (lf 3020234789) (lf 15704342568) (lf 3020234789) (lf 3020234789)) (lf 106115691372703) (lf 121510733439179) (lf 141303419363565)))) (node (node (node (node (lf 172037) (lf 679987) (lf 172037) (lf 172037)) (node (lf 1035927981531652230) (lf 119859250413626) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115691389089) (lf 68725718605901)) (node (node (lf 3422724115) (lf 3260685) (lf 3422724115) (lf 3422724115)) (lf 12819243183) (lf 963883583311200390) (lf 53332488618016)) (node (node (lf 119307280507029) (lf 12885426181) (lf 119307280507029) (lf 119307280507029)) (lf 279253416822489110) (lf 14966972615) (lf 7584161895)) (node (node (lf 8191210140627843104918) (lf 12886089792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026797) (lf 47834326425623) (lf 139104127639725))) (node (node (node (lf 1122313) (lf 140754200363224) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 138551351017536) (lf 58827831877675) (lf 58827831877675)) (lf 1597507) (lf 121510733455565)) (node (node (lf 1220629) (lf 3195163) (lf 1220629) (lf 1220629)) (lf 62126769446957) (lf 58829979639883) (lf 8302034753247350751392)) (node (node (lf 120407194837147) (lf 16107044869) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558569) (lf 132505178595533) (lf 66528037642281)) (node (node (lf 123705863938201) (lf 16107315312) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021037) (lf 999917878962077846) (lf 7449960551))) (node (node (node (lf 1417373) (lf 140754468831452) (lf 1417373) (lf 1417373)) (node (lf 1053944579064430763) (lf 136353669906516) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 1826911)) (node (node (lf 30238247673875) (lf 3277117) (lf 30238247673875) (lf 30238247673875)) (lf 3959840787) (lf 1053962173398221003) (lf 15504007363)) (node (node (lf 4093911069) (lf 12483354682) (lf 4093911069) (lf 4093911069)) (lf 12953526425) (lf 6107586579) (lf 131407546245347)) (node (node (lf 11476967587) (lf 131951596797976) (lf 11476967587) (lf 11476967587)) (lf 4362592311) (lf 1794139) (lf 1080995317645164718))) (node (node (node (lf 1433759) (lf 1157563659344281824) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 128657893703776) (lf 11879686309) (lf 11879686309)) (lf 43435608825923) (lf 123710025162959)) (node (node (lf 118208171532435) (lf 3252619) (lf 118208171532435) (lf 118208171532435)) (lf 12013838485) (lf 15906513101) (lf 495453140528414758)) (node (node (lf 1302559) (lf 15704580202) (lf 1302559) (lf 1302559)) (lf 279255615845777434) (lf 414377900465750036) (lf 68727060930667)) (node (node (lf 1368103) (lf 102266795671606) (lf 1368103) (lf 1368103)) (lf 864796144299327646) (lf 122610245066907) (lf 132507192074417))))))
set_option maxRecDepth 524288 in
private def p2473764 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eae1e3830a9693171c5a44b9d8cfe1af25cdc1ff04652e661ea840c972f1f443894b87842a0cda5c1c6af02592df63c1893a96f70d8c4214b5786c62102258c6dd0e2508c64a184b104621f9c4878b5717052db60ff8336968f1734422423189620cf44a18b6d168e0cf45b6871d01ba008400e840716f6245c5b18b0d03fe2df449f823112252d1e48f887b126620dc19e87e7121e0374484890500362d1a118c2c104612df641b87e7121e03744848905003621dc023812d025605c40c781c896f70cfc4894b6d8fce243c4228b578b9a2d5c49544b18962250a5a3c0470256035c5a38926896312c45b687e7121e0d8c5ab884296db12c45b688370fce243c1b180dd1212241400d8b67124e035c5bd4b6d8fce243c1b1884516af174c5cb44b192561f9c48783630b9a210c06e8b57123e21ec43788791266251c258893e96af24ac3f3890f06c6173442280dd16ae2db448b4b378e3a1d1459b4b7b808e04aa5abc71d004200744898b57127e2d6e160823696af1c74010801d16fa08ca29ec53d0a0d2d1624486fc8fcf1f9c4a18b4506a2244a5a2c7e716ad2c661a788309623008c00f8b44915f0b941d88308912b01c444a88ae8fcf037458880e7122e1f9c0888b5b16312dbe29a869c96b72e745cd47e79622039c48b80dd16b62dbc5bd891f06b61f9a5bdcb7b035e2e644994b6f971a245a5adc91716b624cc586835703fe2dba5adc91716f606bc48f8b0d03fe2d6a5c0c8250ee52db638e8021003a2c340ff8b6c962715a45c34b11925603745888b81173a247c5c185c5124e1724589893297070cf44214b81970217242e28933124e2d1c5ce891e968f008c00f8b469703008c00f8b9d123e21ec4378933128e2e0c19e8023003a15842de8b8110892c464958bab1622172449985c5124e2ec448f8b138046007c2c0860f0c4a2e9c4a34b1197562c445c4891e962303744958bab162220fc38e85610b7a11f4011801d16252ebe22584a0975724ac06e8023003e2eac48f887b10de21e44998947127e12c42e28b828963008c00f8923170614d4011801d0ac216f423e84b0975724ac00f801d175617245d78932975724ac06e8bab1623249c5d88b1112652ec600f801d175f06bc08d4bad86ae2112588c023003e2c425d5c92b01ba007c00e85610b7a11f4491811b035e24cc43b893f00460074259874112252ea60a6839a974f0f1c4314ba5855210025d1c77b109d2e163d08b8497431ed45cfc6cb0df92c6619e87e78046008400e8b0d03fe210438e891304622c6449b8745124624fc25b87e70df12c66011801d16312e761a589129737247c43d8879126624fc332869d0a6a248a5ccc5cf172f2d9c4934b958d961ed438f86fe96e30fbc5b84b93855202125c8c6150d312e3e3a2883e971b0d5c4214b8b83fe2c325c4c36110852c462be8b110a9a24bc5c3c6790b752e163d1806497072d144934b818e3a11f458947038f7e1c0a45ec90111792dfe1ce840c96fb1d1449b820912252dee00f801d02352de60ce8402917f240c45f4b5b90f224fc010801d12262d6c1194b7789b2182a5bac3c706a610da5b9c3bd07292dc6175833496df008400e8b67124e173c422871d16db08cc4894b6b89122da6365870096cf008c00f8b658a9e15f25b1c2e306ae0cd25b0c3a310a12d7e34184d70c192d76239859296b71d044914b59893617025abc83112852d56329885e96a717245a8c87b107d2d3e2e28844969b17144214b118046007c5884b4b86c221025a4c5610b792d1e4378947168b18942c04b4385c60d4c19a4b418d0a170259ec56316792cfe26c860c967b18dc3034b3b8b922c1a59cc3c900c92cde5988936966b21bc4214b338da61efc37e4b318d96008c01086f4965f20941844b2d8c2a2142595c4870df92ca61ec840a964f0bbc1768018919b23fc4664b2590de2c8e1ad884096430d6c4214b1f88fa168258ec36110f22102474c8ff11d12c6e36988209633248c24484b2962f0d4c5874b1588fa1bf2589c4b312452c462a8857c961f0f1c21e4b0d85c60d5c19b4b0b8b922c263a28b0790ee20fa3e0c4910da61f0437e48d5918623f446a4b0588da1bd2581c6cb0de52c06068859495ff0f0c0324afd8aa22082571c4f715c52bee2b085c50b752be6147824495df14845774af784b21de257ac6cd0efa1d5a579c7cb0ef12bc636687830ea92bbe156808495db1b8400c4aeb8d9a1d72574c4f904fa0192573c4f90c152b962d189d901ce282a571c4f910bd2b8641383870c0d2b7e124839695bb03bc0768adb84160834557caaf00092b6605f857a95af0e540ce860695ab05343034ad381ce0c62568c209062d2b3e36e8828959b19140324acb87822ada564c2f105e60062563c7730ef20a2427c8064958b0aa40f748a7914e226e028888d911a226a561c7b10dfd2b064438004957f1b8c26c8776957b1b8c372801895770014028888712022262478c8f111492ae647588f1920223c255bc79f0f3a019255ac2e507620e52559c46d148d2ac6269845c955f01c44458903114d2ab64538070955711442268770955303ec2de4aa78e6220ba552c0d70b2d2a8e1a188308e4f1c9c4164a9f953e2804550c34d13c92a7e1a3834313d12a7654e8a8b0e3e2a5254ec7210e622a2254dc027015a05ac0a7807300c9) (q (ReplayFast.packedGroup 6 0x322e4d3865f1915323e1b1812e991b024c0488073129e041c0868355025d322e06e8c899356321e2a785a290671d0c4194c8580e6014c641c0bb02a1320607385a2816f01cc4a780b7020d31fe3be8c6d137d31f616087ea98f711b42bc4c7981ba2d8c4cb4c778f061bca63ac54f0af131ce2b8814e983f26ec44386cd183d31be3668c6e983f307c4df8c6f8efa1bca60fc88713761b3437989bb012e025403b80750ef631b441b8c1e97cf221c4dd86cd107620f45f386f298db1e0c5f3886b138d306e05f8c1b131e31b44d38c6f0b9a26ac4d1854f18e311b42be4c6f938626ec4438c1b131e31b44d386cd13461cdc5824c6d8ba631ae4e18c699346319e39b882c98cb30544df4c638cca1a5a62ec54f0af5306e60d8c5c98c3085438d4c5f842a1c5a62ec9bb110e1b343798c5b93461cec4c94c5380ae014c6294c59982e1bda62bc63b10c531562a8857a96df06bc5b74c538b1a195a60dc9bb0f061df44e389bf183621ac43989c3189f2c644cf4c1d89ba183260dcc1b0ef626ec3c18861138d306e4dd8c1b1386313c3c189c712063072627cc1b1386221c4dd86cd12061bca60ec3c7133e0d3c4194c1b910e26ec3668c1b1356305c37b8c1d1375306e1ce89bb18a6313c3bd877d1835313e44389bb0d9a315462789b298ab0e74629888713761b3462a886f133e06bc332869d0de61bdc25689a298ab221c4dd86cd06061bcc38e884098a726ec44c89c698a3153c312857a989f173c4d189a708da1bda204c34b023608b42044c4d8b9217344d989a3131e312e0d780410696046a624c7e90a6a268a623c2d70631311611087ea98870e74620c35705c60c2261fc5350fe530f6390882c984f1c744164c0386a610f25f6c7391059221e44389c313261ce46018bec984711ac3784c2188c612042594c018ab22b025f6cbed110e270c615859d13261ce40f88c011841301e07383d506313006049809100e6253c06b830d024e0ba4171810c97db30ac0f889bb134e2fb46008c0697db26ec0f88887138630ac36689a70a9e308c5f689c70b3a309c2ec4bed934e1b345f64c27824a0d541878c27132d2fb63c18bec987718944264c2b910e270c4c987391356300c6154c398c1e117c2cc4c378ef6219261ac1af07b21032618c2090e013086610898e97db2fb44d14c2b9326221c4e1873903ea07dc4dd894b1212021c615898f0b8e172c4d189a7136611b46168c31017e16042be86271867154c2aa8aba9863024c048812701f6265c1a388329857264c4438c2b138530be17382e9003130b6366878508de1bc2615c73918430d4441a4887932626ec366888713461cec6104c298e8a21ac4204c218de230763bd87830efa271c60dcc21137d301e366854f184615f405f830c97cf025c04a877b0efa2f9a44cc783109d221e4d18c1713561bbc22f899303ea07dc0f8846d08d6118c4d385cf0ba626cc4c78041183a26fc60d8886911306bc08c48878b9e26cc4d5807700e6015c02a8053111215342ab8887135e1eac320886b10c616641de80d1029e1a345ee48898ba626ec366807500e6253c02b8055180e308c3d5830d061221ac2c280d1077a041c4cd882105ae265c19b884110521d140f4821a910f252c48480870ab600144438889113201446148c21138d30a6315884c980f308c184839d180e308604b809500ee01d44358819183f20543a287e0983b264c23689a70ba6263c02085cf1366118c2358c1713561bbc0fa81f703e226ec366805700aa1f8c3d48c1d183e265c6118c1b18420c244e38c27877a266c612c2d71041306e1b08c1b035e267a611c2d510413086410884f05aa0e741844c1f8ba601cc4a7835705c60c3418480d1073a041c5b18c0700ea01cc1de83c7080130762e9898f0b9e26cc4d581f112962424043855b000a221c444889900a206ac60d8c1f183a265c171830d061216341ce884f10be271a60fc98f135607c403a8073129e30744cb82e3061a0c24068839d020e213c5b189c708360ef42004c1d868a306260dc33d06ae265c60cc0e70231305e2e289a308da269a60ac7331345304e1ef831698230cf441849038e6e268a445c9031115303e29a8c0d8f661fa2605c1ad114f229c0384c098cca168a603c84f138d301623e85a498070cf441a4c0188da268a5ffc7ab10252ff629a87e897f71d743ab84e509852fe60d383dd08212fde41689c297eb1c8c4d14bf38f7e26ea5f8c7bf0dfd2fbe44c805097d7197c3318bea97db1cdc5f24beb8c0a26ba560c88915812fa624485a097cf20644df4be588da1bc25afc56916bd2f8e11f82430bd2179c09a8139098212ec55d4be19572130a475c90111d52f7e22684f508f12f762b1860696ab21cc5ed8b390f422d525edc86310c219545c24bd9816a041259cc3cb16712f5e109871697ab1f4c109871497a72b8c26d4bd18e82293a5cbc49d172d2f3e28280650ca21eaa5e6c01709361c4c38b87d304312f2e52385c914852f262808478976b2ed4399873513d52f1e3e98816978b024c04b89ab136617243624bc38e3e299a5e0c73b13452efe39d8924977b2ee43d187a1159a01945ddc3cb10c52ee642f886107922b325dbc04102352ed6526873b13f12ece5d98a490e7627d25d9c7230e4a27aa5d8c5690c1a18142e080b30c8e053a566c6471599) (ReplayFast.packedGroup 6 0xe525f9c1af0d3d12a635080970126014c02b84a917e6195c32d86c510e234246784bf397e631aa629c097012a1ebc3df88150f2e26ea5f9cc650c9626cc4d7866318de12a43078c53137e2fcc5c789b70d96346c4cf8cad1942265c68f8842995b025c04a807500ee330c65688189a3f0d7468eccbf131d346e6378b0f18c92fce04b80950f5e2054636879717e626da68cc6cb1041314e62989ae9a2b0b042094cfd858230fa662c71f174131be632864b136626bc331886b198a26fa632c4a90d42025c049805300ae183c4e386590d8a31946378cfc99731cc44164c6f90fa21dc4cf89c3197231ba632c6a1012e12a4049805300ae19643628d1518ca34644e14c6590ee319268cc9031a29345e04b80950ef61e0c40987cb1375345635080970952024c02980570cb21b144e3860f105e270c689c87719f9344639486fc9a1f21f443d8cf1937e33c44e14d0d869a20d2685c6631975342643686c49a0f1ca45a24ca18e3a328437f4d05891214d42574d0185ca20a267ccac904b533c64d1873d8e7a20b2629c66319812f161748828895715842dc44a98d42014c02b84ab0d221acc25489ab178a170c2e589c30cb6263c4198830895312ac4d7860f0aae12a44e185cf1966269a587c09501260d845874be78026005c2b944a9935e19bc2544b178d9a1bca454c81d062d1cb64548070895320c425589af0c1e1cb432589a71346155c2bc85a1095220b2419c34f0692267c58b89968e5b0cf425586b300a6015c30789c70cb61744679898f069e267a255c9af0126024402980571366195c32c8c530e5a20cc093833d0ba6270c2e389ab1346183c2ab86610b4220d42558696906726cc3078833138617144d189ab0aae19846788be717d226da5f3c86b18da1d143e5884113261cec5f34cf18cc233c2419c98f1366183c33189a3012a024c65d8699137e06bc4cf8873078e10f419e883313251cb606e872d0cc6171c67c472d8cc603743968cf99356313e2ab85a28e5b263c2c1860f0b8a268c4e1872d189e21cc678ccbb137d1cb64e1898f00e6253c307872d19e22f644144cf1962e337a396ccf102022bb439689b699e3263c06e8073129e265c0828cf1002602cc67c8d011336340e1f38c469a0320941ca83b7189d33e6412807500e601542018405076e0e64430876704b933d63bf884c99cb00540a68c1c99af209c26c8abf07221832665c09301220d8c2e98ce8992707c43794c8d8aae3202637c343069e324c4cb898f01e6035c64646a198de1a8403b80730d1a18dc3474c6f8d4233e46378cf5169a270a637ccf918de335c4e386a10c1e0cf46658ce5138533b604b809519d9339604b8095105e213438e877b103233944df4ccb932e15842e2883f199616f423e8c318e3a21343c489bf0e8a264c4db86cb1861332e2e2856116f6332a67fc81d0dfd33e66378cd70c1e01dc03986a30d1617d467a89c3138e33e443c89c719fb21343c489be99f71f7c3b84cf980ea01cc4cf840310a20e741d1899b19ef0b941ca4cf58d4231bc4cb883119e3024c048833d0692263c2e38ce981ae04ba637ccd7138e1a842b0860f012e025403b8075129e243463789c319d226fc678833d105a1c74428884d073a1dec40982e3061620a40688aed157a1f82679c0950126325c21e4cf198de33be41889c299db2064675c77b109933a666b89c70c1e338a39fc73f105d339e4178ce58e7e264a671c789109931be66b89c70d42158432f860f129e24342e28cdb131e0d5c42288430d4626cc67089bf11060b8c4148c6f073a106c5b18101157a26ec3bf885298df1c744a7890d06160c2406881f1157a31bc4dd4ce190f2337e65f899e99bb20fc422835b1105336e049809101f633661ae812c99af1a8403b80730c82192c3454cd58f62333636986fc999701cc4a78057121a041400a80ab08ea165a664c2eb0725331e068830e9973024c048833d06860d3c4cb898f01f6171c0964b4981f62d22645cca310511a8664586a1134e197c65c89b3198e26fc6648797199a332c4cf8cd1878e2182665cccb0c1e3342669c76d0735334638e882d13861a640d7898f199f17345bd4ccd99961c744358bf699971e5c04b809519861f2c40c89b710d6270c396c82d0e5a264a664cc2b1375330e04b8095102e215c4094c6d812e02544358745102d30ae63489c310d61d3404b809500ee01d43668c2b0e3a1d144d187e108da3166661881498571b343a6859d18da20fc6158c58998f32e44d9865f198b183c6604cc38ef61bc2660ccbb134532fe0d78698997b082437f4cbb8a6a1a5a65cc6a1134e183c33c8cb5135d32de2368580996b1544659cc7b134532c6160840a995f11b437c4cad8f2e1f82655c0fb06b204b2654c0bf0afd329e029890d01f6040406d4b17812a024c58b4c8b8d42015c029865d0cf2196a350c07700e61a343508c8a994b153c63d4ca3802600543734ca18412264a64ec54f17d12bb64a7890d0dbe2bb2649c09301220cf41a7812d131d322e4d389ab1926270c645860f193a327e4c7883106a2264a64ec093012204a464dc0bf18b9324e03b807319261a8c3464c939926210a64bc39d10a1324e4d589a70cbe324c3518c96993312244d14c978a9e2e341b189971902263a64ac2c10469324e03b80730d1932462a7865f0b45))) (q (q (ReplayFast.packedGroup 6 0x1926a3c64f0ca20192214c42908360cca6a2c19d0801350e29a87b10e521dfc3f44d3f861a0c240bb80da9a7b0fdc07b83349a6b28941d18a389a631b2c5f24d2b85ae0f5418b4d2988da29125c9c03b1725349e013802b0b2d348e2a88c7a99db15842e2859499c306642e04cdf8c0e182422c84dc98631b2c3668a86985f05b430548a5920222925fac44d09b9240e013802b0b310cbe0f589c312062fdc0f5c4a903d619044d380b50c7626cc19789b70cca1d9664e89a283d730c44df84a9185e18dc4d989c7016a183c0f585d3131e1d9441e88370cca33cc66f4765938e19946708cec83d730c44df860f0d4212a405a832f185e18dc4d989c70eca26dc36589a3091207ac37e4abd8f0621323b2cbf5136d07ae4db87af0f7e26ec332856300ea0154486894f0eca33ac0f547658ac6025c04a890d129e015c55e86e308ea165c06680ad131e18343b28ce1102934860ff87009a270b043f94d118e3e1bc2618cc2f134602d425486371366183c576432f89520cbc3208c2f816a183c4d3854f19652ec6486894f185d0cbe66189b318620cbc36e84a9016a1a8402980570c1e19742b188291a221b742ce894f00ee268c24f87130f962ec2688c6dd00aa015c26c860d1a4e0e4466b8af30f59330e4d180b5095218dc4d38cc18a9e329e3078c7a98df0e444144c31895202d430789a318de26cc31b8c3098df1d144df8c6f138e1e2402a80570f5a268c38e832f0dba12a403a8053121a253c34885350cba158c0f587af0fd131be4d180b50952183c3208c31994a269a5d8c9bf15db199465d432f895226ec197871d0e8a26fc4d186cd0efa2bb43208be5134d2bb63be8b27138d0cbe19780b500a6015c3078aed107e2ec443b8879136619744cf8665199634725d8c9bb065e2bb44e389bf0efe2c9e307884c95db02d4254860f0c7626cc41f886b137e19946604ac9937631fc4264a9b8cca32fa197cc5b183d02d625486a100e624344a789ab0ad231a44e18c31016a173454d85c1159220a45ec832f17622bb44db87170e8a3482576c4a9186226ac63489c3016a17342b48ac91052253c3508a9b0b8201cc5ec890d176226ec3698aec959326ac3508c69138612a454d80b5164e1a8425489ab0ad230c454d85c1159226dc41286c9134619044d3890d129e2af408080ab132e1c8c6958b0503e226ac63489c3095202d42e6898f186218ec4d9830f061a0e741e3833d133e30ae0d7840c964f15a42e08ac9136e1b24576c9a3182e1c8c44386f4959301dc02b8aed0dba34c254dc9ab18d2270c05a89a3095230c431d89b3129e01dc23e8ac908ae2a6a564c47d186212a44d585690d4201d4486894f00ee20a4593860d1a4e0e44564849b136e30ac3bc8abf0f2e1f7a615c9ab095230c432089a7134626ec61587bf0da634444df4b27895226ac6188c69138611f405a89a30c7626cc4a7807708a62a6e2508cc3137e14d460b8733095d02d625489ab0ad21a8463489c30b7211f42dd890d129e02d40808b2710521b2455e89bb15da2a6c4db883f0f7e1c7437e4a9b93561a8425485690b7602d40808c310b722c9c4148641194e216c54d832706152c9e6918d3d164d2a6e0398053121a253c03b8057104a34a46898393029d02d635084a9135631a44e18c310ad216e423e85bb0126024403a807300aa24344a78057132e2c3c4cf840307be34d442d886b137e31bc422871d016a20a436487051a5a1bf44db40b5816a2f6409782e505ce2a6c00c8d3d88a61832637c99701ba0cf418c899705ae266c1b18c6e9a6b1a8425489ab0ad231a44e18c310c82269c2dd85b908fa18ec4d98843107e1c7469a8cc3137e268c69bc53508da12ba69ac073129e34d41b181049a6b253c03b801509412c3e4378b0e986330c463489c31356014c02b85c50b921972689cd37105130c62548d130c6e26cc63489c30d4226ac2b485bb1a6a01cc4a7860f1996263c0828bd90ad216ec059899700ee015c61883d307ce34f44cd4c318ad216ec05985b9132e271c6188d3f1a8321e45c44d3f932e01d4039807700ae267c20181af068234f44cd83a3081934f6672839b105234ee3b7860c9863271c23e89bf18620cf41b0899f132606bc69cc2c1082130c661888449a271a8463489c3138e025c049805300ae183c32e8d130d8934d64d58c69138612a42b486a11a6a18dc2e485bb0b720404653890d129e0d5c171830d10522bb455e845703c61b9a69ac9ab18d2270c25485690d42014c02b865d0b8a2bec2dc81011a6934de55e8457183934d62b4894f00ee34d42b4849b15da2c9c4144d358942115c68f4d2980ea0154486894f1a5134ce36987bf197933e6068830a83d720a43b8877309b207ac67c4cc3895215a4350807500aa24344a7807700ae126c66188291592349c30684dd0f2e1f2c3b981eb04b5330e382870f198534c600a80b3183934be3b7839a9a5b1ed43d989b70dba26ea695c825095201d402a890d129e0f4c1f383df1336267c1db839507260534694c1ed157a0972693c07300a6349605c814e964f24344a78b269a4701cc02982eb05de053a5d8c5690b82040417582ed1762136400c4d2180ea01dc414832f0fba1c6a68fc2e31051346e3658d098f122f92678c2eb105132b6486894f185e20a2637c073129e04145ec8c658166) (ReplayFast.packedGroup 6 0x290a715c6231c5311bc2bc436b86d617a2713ce2514e219bc5324e258cc619945314e2385ae0c5a710c24b0ee9387e2cb844b0b7938766fc84570b79386e1ea83a3081538664f487351475385e12c87a69c2b14cc29688a69c27289451c83d506f1384606c83c50615383e07385a69c1b38344f28351139538361a483471391382e3c18a0e9c1306440e34e07854e0aac0f74e0584261c6a701c2591b361dca700cd9b0ee137fe041851b1bfb1de44b3825a9bf7147c28d845c9bf300f401c85bc9bef066c0854bf18da62fc26faca7f0c2a29d26f9c0810a3e04142de4df187b20f9c5004def832e053a6f6cc311bd71e0c3784de99202379e36686f09bcb1e243c18a8e9bc714d46f0c0410969377e29187df1bbb01fc3464ddb8052009c18646898dca0b9c41446878d1202043434dd980fa01e43464dd78ff6200c3b84dd58aca374e37188289ba3066c0834dcf833604326e6c6df0e25372e173882903c60c226e4c30b06220b9c0fe40478122011a6e3cdc513ca0d044e44dc586960cfc4e54dc393ae039c5044dc18b2e05e42c94dbf85d2159c4144dbd82020cd26ddc2770ee52f3646d8615121911ce2268473130525ee00982e912f52e66030814e931700a40138310930f00f401d871a93071dc44b387ac92ff0cf41b1835713be28440d78b9892f703444bbc30d06160a140fe49738ac6136426885f308ea164a4b7c3d5067e102a4b5c4d908b9259e3b8827d0ef1258e0d7834b0825257e16b83d5067e2b424adc4db0ee1255e0fb8b0292a71b7c5e64019928200624a7c92d12c52536494895e929324844ad493d9232255a498c94912a5243649a894e920b25144a64901927a241247fc925120123f648888fe91f724e447e48e3922a23ea46ec91d11c5236e49888dc91a3243446d48b99216234201bc025006d00b6483802c810b006c45c4047804a011a022c0250089010e044802f008500460088084801f003c042400d801a021200cc9830031258e4b7801892bf25ac00c495b92c600624abc95b0031254e4c58018929f25dc00c494d930e0062482c97f003124064b3801891ff254c00c48fd92f6006247dc9570031238e4af801891bb25cc00c48db929e0062468c94d003101ee03d801880f301e400c403d807a006201dc03b003100de01b8018805b00b400c48b9920a006203ec07d003100e601c801880a3238c028400591c6001245bc8e3116d01c647d8070913f23f444f489391fa224a448c8fd1121228e47f88a2911f23fc44748b391fe22ca44bc8ff112d22b648088d09157240445c42e191ba0b82451c8db05c101c64568070913f22ac03840519146014244ec89d00a1224e44f8050800b224c002489191220012447c88f00092bde3728af69ab31b3457e4d318e4634c25e6c01117992b760188adc95b700cc56d4d4d807a3532645c0b91915346e3948d1a99cb15c46724bbd90e62ef2381c6d30e05352e01e8d4a9a7b0bb46ac435986b234f25b9c2e516e52f563708bd497af1b845eb4af38dba2bca162c08d058906c604581b0818f007c06341f9804207e2078c03101e1083e019820e892700d42494495806a1252238c02308e114de04785368087007402140c9803e032229dc08f0a7514e60478538818b007c0624d8390de360a6dcc361115d336e2e68cda975f00f45d74bc980562f225ecc03917b1152604b8548893f00f424f44a3807a128a252c03d0949128601e84a088ef00ac23b4047806e011a2a5c0970a95151604b85448a8f025c2a340db804e036a168c09505a10b3e04a82ce85a7025416941c5812607120e5c0930395011601b804495f3098c57c41c78126071a577c03d15dd041601c8104820f00e4083410b8072042a084c0390211087e01d821e843300ec10c410d807204320e4c0930391087601d821c843700ec10d4479805611e223ac02b08e911ee015847a83fb00a40fe4d6b812635aa5fac4f517e92f7e0158bde9b6f0c7418c81ff103e301438c4db5997629026d9c49d0e3536c636186bd038617626d7c79710c136b64088517103136ae6338a409b53135c36e87d50ee1369e64089d29b4b07fc23e87169b471da43054da18cde29526cfc169086d36760cb83949b371e643cd80649b332adc4304d9784a20e4a452c8a500e1365613e825c999b122466648a180a223ec4504d938cde36462ab85a09b1f206c3784d8d904e0e526c5c77f109d362630a8a549743204427f8816911b12245d0488b91160012161c2c300a2223446c4b8197020e4a149c29305220c5a6c3c2570725361640f8c809b070edc4304d818efa296a6bfc1e703ca0e4a6bec615109935ee30786989af3039c4e94d7784f20e4a6bac20b0dae1bfa478c8f100e135ce12c83929ae3117c37a4d6f8efe296a632c2f318c935b62b488289ad7062c0b481c69ad312243804d67891229026b2c39d109d358e3c4884e9ac31e243f54d5f8aae29523d3c39b072605b456347a58f4a018c3d34c8b8176322a6aec73518f9356e16b83e706f1356610a833a9aaf018402f87a89aab158c320886317ba354e302828902da2b8c03243ff8332067457d43fd87fe01fc1fe4c5f8dc2317a6a8c0e70b492ca61608b289a9f045c08a81af13e601045234c8385d620a41c9839907f6320a6a6c49f0a2614844094d4b87f62bba6a4c6550ca6)) (q (ReplayFast.packedGroup 6 0x3f7e4c5886303d62b3242ac795075221527c0c5c31f013f761b18fdb81ae0c2a7ecc06100be1eaa7ebc39d061d3f562448fd38e5e1c027e8c4891aa13f3e2478491155d3f361e683cf00c93f2e1df83c11a920194281885e9f9330bc320886310be0efc1e0850300c93f1e0a2860a9f8b0e5413d839a852b0a540e982449f8733dc1cc82a51b293f0639a8de69f7f0eac0d484129f2f0c6414c83dd1149109e325885f10c60a247cb806509fe1af436384271f7b06440e24f9782e605dc7cb4fbb86ae2c3419980ab07f6041a7dcc9b3001e00344864e918dba3a427dbc357066531163da871f0d961e2458186f116622e54622884d109e3e1413881cf09da059c7dac8a1119607e27d9c35f115d3ec60c9810486371b7c370890085330c6414c831a95ff384457f4ac38da62b0a6fec8251bf93ebe007801100713eb60e1812e9f571f2c38a402b804e00ac2cd4b9d8a822e727d4c5bd0a3e2eba7d3c5cf16413e960478089096e26827d1c5430d8d3e862a885e89f3f0b3440a426583a209941234f9d8e561ed47c24f9b90f639127ccc87b16413e5e436864b0b361b1c360851509f6151a7cac54f13d93e4e22584749f23158c31b85949f1f11f45994f8d88a6146424f4f8b8aa22c6a7bfc3cb0ca23dfa7c4c0bf0af93e1e3be87e89f0b023c04687f09efb1b6c41046a19efa024c04b86a10d8d3e0e3258f818ac21652655c1c30b9632aa7bfc3cb1b320f246a34f7d8126025c3624f7b8c96218a7bcc035006216927bbc05111e93dd63668f738efa1bc27b8c6190af13dbe24486fd103616827b6c74510893dae1a58f009ed33d847b38bef0c521e3c4264f678c563d961d388509e2f0bb478b4f638a6a32ec297869d0c563cea7b0c3a50f22213a622cb950f1231145814f5f8f161fca36bc34b035e1042101c6d704061bfa7aec5931eb711347acc4f508e93d5e24484ae912f225c44e4f558aa215e27a5c4811e953d4e2e385949ea3158c32085949e9f15842b18e269e9b1f1c5954f4b8ab216827a4c71d10893d1e24485a69c2b023c70a4f45825604b40b881c89e8703746434f41945e28cc33186111e7f32ec5164cd981f6173466c4f3d8d3a39bc79dc1a5114d3ce6023812e9e3b3c743024f3781420de279ac57105de20a2799c5351e493c9e30b8f269e631b345484e2f8d321a5c0c181b10a6638ba797c5351976058434e4f2d87ce2b4a5e8cbd113f51e0629887810fd13cae1768f298dca20a2793c1350bd13c963a08e969e4701042594f21832e02f278fc68d1e3b065c30548c78362227c4634f1b842e1c6a78cc4b90ee13c5e10883329c8700d40178e4312c93c562ee85ba9e2708e43b94f11811e022c34f4269874a213c13483769e1f02846ad43eb8f7a0faa786c3a50f2a213a785c529090a12d2784c2d71e0f0d145694f05840e1c02781c79512ad3c061ec8eff874630aa77eceb508da1e4c0fa8c330af136263128d88830b15842cb40a1830a028409e4efb8d961c9437a46318c62224c47b4ef98ba6210a77bc00f11c53bd600789048a5f18a42974ef38136156c2d14ef18f7e2a2a777c5290d393bb62948aac9dd702fc6764ee98b8a174c4ea4ee7803e00743f381169dcb13cc2a24ee38ab602842d14ee1918604f276fc5690b9a39ca76ec6750b453b6e2428ed69db31e4415e87ea9daf19d42d04ed58186046a769cdad0a893b4636886cf11153b3e3328c869d9b29f43df8a7e9d972a043d98a7e9d93154c2aa888a9d8f1994762c54f19013b0e1008465914a2ab4396888f17de3a2c2324ec183ca096a75fcc7114a13af62e68e489d7715a475c82150b821a0c74c4eb9842a127474c4eb78112023411b4eb588da1cec2bc8eb390362c12232c55308ca15e2758c997131e336c4d54eaf94d238e44ee48d5827a23541234ead94721ecc51d4eab8d9a29a2754c64717753a9e65d89249d4b1fac3f482b71c293a8e2a986d910413a860d3840c9d3f039c4e44e9d8a9e208274dc1ad0d313a66008800d00753a5e02084b69d2b1e2c29987e89d272a5c3da8a8c9aa7218c42f8d530c0d38ee1e586450c8e38ea6aac51b17e930be320886310be0a242b189031aaa30bc0bb806515c6182c0568dee985f0a242b1864112061664281847500ca11346174e298c3238a2748c7cb0e253a3e51a895f14153a3653e87b515013a2e3138623113515de40d85770de93a2640d86f29d0f154c2aa8ac09c73173471c4e858e762c12741ccbb13bd3a062a8861118f539fe39c8d0c9cfb157c4474e7b8efa303a73cc5c5107d39de4da8979114d39d639c882e911301044444e7381f616ea738c20704062aba737c6130a5f14bc34b4e6d81f60cd2107c237046a073c10749638582258a735ca8f0a6a292a734c8eb17dd399e4168a829ccb282c731cdf11c4539862a785a09cbf2fa45234e5d8412388a72dcbe914a139661b288469caf148424f4e5599022842729c74310590fae15b87f087d30fac1f488a69ca3155c4104e4f904a0cd2726c7451081392e2e98e4986ba210a723c139157539162e98e389c8714d425a4e41811e022c34e4e3f8d9a208271ec3cb0caa194c71dcab7167221824d7c9af0022003400788da9c730d944214e379a5215e21e5c85f10c60f2c55b4e35894e1a5a719c5d7108538c60d88e2f9126231a716c57908da) (ReplayFast.packedGroup 6 0x248402d802700523f5c20650438582410629a87f0a07f09ac20541858b8e061244bc2570735010e44b8042a07b0a8c3b9503b84ae1de281cc2ad080540de1028316a06b09741cc5033831a0432818c557205f1984640502d8f662bd2815c2190e3540a63e188a4a04f0a6455643ed87da2f3607183189207002c0048007126a240c5e650258c82408e2b1859891bf224c46f502187ce0b5c569501fa02a20c2809c62d1099240e0058009000e189448185631299304602d802700160024003802920260c346088904882b0c3420a830ea03b1104261501b81de168a80cc89311be0eb280bc4a10b81404e02d80270052404a80ac05b067a376a809c361061940461d88392a01f18145e6500d8822057c2054161a01a10340b0815d18b940360b3816318b9402e3308cbaa01321d44314c0784ae1dca481c00b0012001c30786251206253202ecc071099016e02e833d00b5301e41086e90af12a8e4168904931706740cb839680b7002c004800700b624564188904845703740d0812680bb0b94171898b073a017448a822a923b2a8c482491580ba24540058009000e0b8c48c898b073a0b9448e83c71262002c0048007104e21446ad860f0262240c30389290c36236a48ac2e5123a002c004800705c624644c5839d05aa209c485801b0cbe08ac1e3893104d221444278d5b0c1e056c278890317de24a445e86250c3624d446d80a10cf2321c496422b80160024003805b120a246448e89210686388c20588e3045620d202ec2e312320b941f3891c80b70b94171891d1232301c4c5891500b60f9c02e405b80b60164435887907a1017648a8c0705c62464172891d00ba002c00480071082210c3a285cd11c623ec47e8fe5868a397248ac0070012002c603898b122a25241e38931073a01747f28929200e3fcc49a50078b92401643d8b88922b002c00480070032401448a48c99d0e23240fc500585c62464603898b05ca24741ea839d1f5b0cfc6584c0785c62464172891d00ba002c004800706c60d8447e88e312420f5460385c9126a3eb402e8c07124a3f94494883d08da002c004800711c60d8c47e8041177e0b8c48c82e5123a0d8449083d5067a397449c8ff51fff11f42594ff5904a34e638987170fa60862603c2e312320b9448e836112420f540058009000e238c19e8ff5180e25043a28e5d11f5301e005800700120d8c47e8c07126a0d8449081af05c62464172891d07aa238c19e8d38980f3fd441c82e312320b9448e83611242002c004800711c60d8c17a833d00ba3f944948c07003224942368fff1262218c307863b1eaa236a603c2e300ba209c0058745180d3ffe1608e1a9feb0b9448e83611242002c0048007107e3fd44368877126200647fbc3a31ac53fd602e8fe5125220fc171891905ca24741b0892107aa002c004800711c60d8c47e89351fee21ac7fa89309fef24d40058009000e3eb600c8f2d85821b5a6f9c0f90391330636786d11581301e60385bb0b722f6404084a0980f209c00580071be61a042508bd90b79244636188370d7d0176603805d004e009466089110baa3fdc1b18fac998324b4171891905ca247466082d51e5925be160896e9983001c004800b180e017402d8059067a0b94171898b12320f4443d8b890baa23f41a28914980f0174496800b0012001c4368cc11ffe210c2ea88fd180e0b8c49e4cd589123352603c86305aa0f1c490834105ca301c48e4fff80ba21b466082f510c53fee3378c809983002c004800711fe01743258929198224b27f6c66f19393fa62448fe18cde1682693c12f025606340e4405d925a3fb4307805d1ff624a202ec05d125a24d4003800900163ffc49886651fda183c32088db124a155c6938fe89d4f1e5c3b84d278cca002c00480071a4e1d141904d278cca002c0048007108221ac190ccbb003101764968935000e00240058fff126219947f6882700ba190469385d311b6249447e8557001600240038c8117d2168449e893908fa0c8202ec9350cca183c0058009000e01744358ea70031017649a89290a9e017402c86570cca002c00480071fc223f41718c8112313f8602d8fe086432094190883d0e2d400e24f871a9fff24d44968665125a24d47f6860f00b201744248659104e1974693800b000e00242e988fd1ffe249480188fb09120b8c7078918a00724940058009000e400c4268cbb0f0625043e58900a007209c41280590016001c389849f0102147c28c860d05ca053a7ffc925001600240038fff0e8a2bb400c5001988a00627ffc00b000e002447d86cb124a1c7416a88e3104215642ad86650d9612247a6890b120e006c2d3870101ca39c27fdc54f1ff53ff63c480189ff731ec4924ff98c4a2d827fbc05b00b20b941b183d113153fc6237846715753fb649a80070012002c7f689311fe22484413890312523fd6312800b0012001c5b082e511b93fc649a8827120624a4003800900163fb44988ff1073a3fce31288509fe30d844c54fed9fda3fbe4378ba69fdb0b8c4968935104e240c49489190a9e1994640891100b2009c012800b0012001c1b18c8701ba049c0d08feb0d32184446d4feb904e07240c58fe30c0d3fa65f488fa9fcf146c3054fe5904e17146934fe3832207227f0c3631fbe0f3c30786410c8a07ac0328929108617344928ca51259)))) (q (q (ReplayFast.packedGroup 6 0x14cc3118c62a0db06b43138698a0d7209c199833720d306640835063a0c20c5c18c820901ce276a830ca671cba28727e6c30d01622f6a7e4c2bf114d001e0038fc89f97001c7e54aff800e2bfa7d7c0071f993aee0038fae9b33001c6cc4e3d800e38f2213c007084d354e0038d529c77001c71d4bb9800e2ee275cc0071d713a660038e989c3b001c75d43cb800e0f2a701c0071c05385e0038e1680f7001c03d4dd9800e3762700c0071c0101e600380788073001c01c407d800e01f201dc007007537e60038df8807b001c01e4987800e261a6cdc0071c3935260038d489a8f001c6a347a7800e1e9a69fc0071b352f6e0038d3e979f001c5ed4bbd800e2f3a5c2c00717092d560038b549673001c59c4ae9800e2ef2566c00715992b2e0038ae880cb001c0324ac7800e2b1a55bc007156d24160038aca8e4f05ec0b78396806f001c01d803d104a418438b88fb0e4e23fc01b886320c62414190886b129e0064833c4891989418e003803b007a20948308717187a23ea01bc8270e4e00dc7fa9066a0c341843938037104e418c41b8ff510c6419e17e8598a0c7309c48250618e4e00dc41385931feb140c23a4cd58e52335248ec4750b311c9e47f8007006e234442b885d17b60064325890d0c82236c30787272016253a393c007104e00e401e85c10cbe32ea01bc91d00321c9c1908037129d0c8600388271fe900de47f80370c82236c325890d0cc2183c48e8320806f001c48e8019104e00e401e885f10ca0f1c4a4906111b6419c4369063121a1704331894f0aae23fc2d08007104a00ec01c803d006e122429a88fb0d3a1c5c0d081af106e20e409688fca0cf247400c87278e4e2412832c4f509b54186003885f10ca01e483090650d4e0bf47c85065800e01e4432906110be0f1c48e9063800e209c03c807d110a1a347fac5c51bf1247648e885f10d63fd44825061904e181c570905f82da053a7fac007007a20b438e82e31fea1c8447d491d800e23446a48b5512920b8c1e6893d17b621ac48e505d90e2217a82dc27904b53e9e0038fa68e4f2094003803b007a20b4393871d0e2e23ea82cc27f05a1415e1e3817510c540560ba81c697a705bc0a84957800e234455b83cf17a6241480a87970032255c4a48aa7067a0d3c18580d311f940560038bd3120a234455b879700320b8c49e895712920d0c5534fa78f5e1ed44c388fa9bfb07f41874bd3800e00e401d8b0d127a234455b83cf0f2e00643cf895712920f7c5e98dfd03fa0c226fec3cf00320d8c47e88e303fa0b04187817910c621b436b890c97a7001c3bd879700321e7c4688ab712ae252401c803b161a24f41e7807b00fa209c1728fa705f20d8c47e88e3202a218c5668bd31bfa41563d78d5ca02b001c42b886d107624346fc8595129e3b1c4a64fa7800e00e401d8b0d127a0f7c3cb80190f3e234455b83cf00f200f401b807d1f4e21b44868dc901a623f479688e29fbf153c7e84fa7800e209c1e788631fbe210c32a8d4702ea05e434581270b82175a4abc007079e01e401d803900f632e44828b0d06c221bc431817502f210dc18582e508092456003891480b72c0c4ab805a9eff039433b85a2922b21d47bf411583ee016e0fa8aba8037039c08a400b90f63e9a004c6dd0fae301a003d01500160024003805b122a006a829c7950752213a828c193020d413e3fc86c2a09b1224494504b8aae3fa20c4c13707ae0622824c725091211b47914b15962a17026edc0411bb540f63108850922b0d5c48a487f90fe086a80fc29d087521fe155903c901b10dc219880d10fd2efe2ab8bbe96db03745b64ddb890612ca608c0dd02292efe33785a2928b198c65f49358cc61a62496c5570cc2168a494c5570cc21682492c62518e92486437884080b7016c6ed49198a9e1692485c605120f148c3b849038552086a230c2c10e561faa02cc1bd0d7d00ae16d8555104100a6285853a804f073c18b402588c22aea00dc00b0012001c00d901f1209006e608892112320f7c00580070012016c0138029061a0d8c47e830f073a009480a801b129e17246158934803700ac608892112320f7c00580070012016c0138029061a0d8c47e88e3202a242c483801b01ce19d433b8925177e010418e83190402081416d872d1842223a015cc11124224641ef800b000e002402d802700520c341b188fd061e0e740129015081a06bc49a85c90b9e24b47628928804b001c004800b1232009416b88dd209224c402d8027005200ac1878903192d00ae00380090016246401282d711ba4124498805b004e00a4187839d0056358c00c402b80b6009c014830f073a246400380090016009416b88dd209224c4428805b004e00a41868c11124224641ef80070012002c01282d711ba412449890150c1e00ac494861b11b6407c4a2836310ee2e3c47188fd11f6082402c8679208a24b202cc00b000e002447e891905ae237440f8c1100b21b040e2814b124a181c7e88569129d412602d80270052411e1de830ea08b039c18e40259822248448c83df202a00927ebc61b10a125064358b8e804b246418c8025062d24e62a8861b0af5009606e8c111242009c012800b0012001c7eb81a1025223f40d78935122a3044490891900b6009c0058009000e00a4187839d11c6102c10482c112722c244a04fd79822) (q (ReplayFast.packedGroup 6 0xeac3178850991332247e489c288d318b423485789913024c05a85d5012207ac04b86bf0cbe0d8c09680dd19b63222861c35d1089336e04981eb012e02d42ea86bf0cbe12a44e3840700ea01cc03b8cdb0cf2100c4d7861b1fae2d847d0839d133604c467b4fc9a18620c265ac2b91f9102de2f3884d09721dec3b840b5816a025c0498cb521c21b0c32f80b7137e1a842a780950b4211f486a89a317d226dc3a288191d22431a870c575196a1a8405a859d03d6176205bc0b5196a1a842ce85750bb212a44e380b5196a1a8404b8095012607ac36180b7133e0d8421e8c79873a358a05bc54f1346197c5f489b70aea101c32f859d131e01d403980b70802320463c85a2816f01dc039868f159201d402982e5105215c42b780b70bfe036c468849f21c20c3441e83570e2e439620181e507354386172807500e6077c0ee839b21a32c342014cb5931e12a44e38575159201d4039805300ee32d430d89af18d2270c43d8877133e26fc8688997080643841ce83a313360b941ca8393029a036c18781df11a2438e2b78828a1c30f7c1a08cb11325434663489c310ee26fc25489c700e601d403b8cb50c3626bc2ba83571ac60e7486850df8696264a86ec791109e09b43f54ad58ae22b5265ac9a3194a02d264fc74116b701041a58b5a816b12a44e38097012601d40398077135602d464f89c30b921afc33c89af0c3632d286dc1f1046543661d1884ea1af209c2b680db061d339e1d4840a895312a443689c310e2339a86ac5750b3a1762869d0c5132d4346564805305c60c2c867c8290ae2036a862c3df15a520ce26c860489531a84862877b0952270c8678833131e17444d189a70e7a26fc3cb888708da1cdc37c50cf895233ba866c25b0ef112a635085cf134e17242ea898f1346431404b809309521b0c03980770d1e315c8638797137e264c1ce8b0f077a267c4cd83d921970b04864c34b0815431e236877b1376221c36686f6a18b217c254c63b0951339e43a899f137e339c861c34d132542be19e8c34a1570c340558bda9eef069434c4efd88ae1282696c873174d1f963bd87e510ca34761ce840a9933068c2064c7f829a0e6262cc8b3018931363c9884c9837187c4264ac99592270c4d1873715922fda60bcf770a7123ce4798538982b1e243784beb8c362132564cac903d6015c5f58c9918361b9437180d111a12fae4d389a318b62b243648beb110e2c125f5cc15137e3134564883708da316c3648097012a316460a89bf189a264c564883708da305c4db8c5b03d61b244a5808712121fd43b5885f138e31fc4d98be517d618943ca8c9d135617342c08efd0186263a63fc1eb012e024c2e486c31356197c64e4c4d982e26dc62d8c15137e2b2404b8095189a26ac60f854f091231fc3af85a11032199443b89b298ff025c04a88130ef634c2626cc5b182a26fc56486c9012e02542e485cd1366263c6268c7f10261dec5f24c7f982a26fc0f58097012a1d7c3b5881917d621ac43c89c7133e189465f4c4d98b61b244dd8c7f17c9305e62d8c4c97ff025c04a805500ae31b45ff4c15982a305c4d58c4d2155346e3328f6f1345313668e8ac8982f2b242e489a31366305c4db86dd13761df46964c17959217144d389a3182e07ac41286c90de21bd468d877b03e2271c42f8b0f1076267c18680bf189a264a855d0ab136d347636e8c1e9933208c85c8598959307ac41180571592269c85c859298931a2c2dd4ac9989207ac41186c900ee32644df886b10f221dc4e3899f1366268c31290af159226dc3918c9d17ca26ac3c189bb0dca1b8c46884a10b7a03d468e4ac9938e1b743a28ac89a5b34b45fe50c18c4a33d264ccc9913461b243998be4a17f114423c508d8e664232857c823012e024c03a807300ee015c32f90af0d7e26ac4d985b90b76198c5f58457135e137430386e50166234264ccc4903d61dec3c4877d138e26ec437886d10ca1b7437286e3133e26cc1ce89b711a23314411847d193226ac2de810101ea265c4c783df068230aa5f5c82317d542f63bd8c3aa17705343054c49907e42ec4df81eb217a271c42f877b1a5a1a844d9871d189142f685d89bf1a5a1a844d9883f0e3a1e2462450bb907e1c7442181eb10461b2404b809500ae2e3c4db89a32172164c4d38be50ef620543d783571942265a85cc45108e942de2288ff4a16b11b430d8578a1670bac6ea88290ace2342170c89105c142c6097812d01560432857c0970126197c33286bf136542b606b8594a157326466250a9938e31144df50a787de429c0b58ab4a14f0d4c18550a585ca0b8c50090a3874627fa850c3bd213f0b941c9509d8efa1d527accaab1eb1426e19b89030669426600a80daa12f09643bb5091861a0c240bb9090a12b0b94184909387720eec032509185120192562c6e50ec20a1c56287a6a11f2134428878f074e2fba846c77d17c9422e2b085c50b254226282817b00c939f62ae8e7ca10f0b947ed5085a10619446a38b85077e2182841c86310be0f045c25081956e0f3c431507f8f26308a0dac87920fa10dc0da8064a0fb21e483dc2cd0869057e29786970d3214a40af88a6a0f3265c007800d002224f2190c2e705d20c8283bc02300421be283ac02b05b2223a839c0d101b205427f3c5631fce2f72838c98f001e004400688fca0df) (ReplayFast.packedGroup 6 0x271c43c89bf016a26cc4a58087121219945fe87bb0f7a213c61f826d1ec501ce02b89a300a6267c5878361138e302403a887900e61ccc4df4075812a024c6b2843c80e701544d385c51356307c02b8053133e2c3c4e38c09016a26cc33289a300ea01cc03b8879012e26fc24f8bfd0f5e32ec2b28c6f0c2a26ba04bc9a300a6267c05a89b3159221bc43c8837138e26fc3898c090e661ebc5fe4057934601544d381eb00a6267c5648057136e1b2c391809712b61a5400a856708ea166405788288d2b26dc34a89ab134612242e98073020e0254049807500e60d8421d843d076210146908b0c92b7014c4cf809717111a562e28b88812f014c4cf886f10f242a202ac0b5136601544db8097138e302461d409780a62c3c4cf405580a6267c02a8b0f138d0156029899f016a26cc6228625137e21e41b08cf280a71a5402989ab1592264c02a80918ac2347a02ac9a71346015404889b70f7e26ec365869500a626ac1718c5b0f5e2b2403b805717ca1dec04b85690ad6256a04bcac91051024634a831318d6014c7588c5b00aa1ebc05a89b31592268c020846d1d2e12cc29a847d137e1d14389405380aa31ac3d780b513662b243328053131e268c4c9809116de269c4df9049136e1d14389847d0ec9024663589a3016a26cc029898f035e19942ce869500aa07ac3d7840713260b8c1a580410e762dbc4df8091136e1efc62984891376271c780811b0966266c05f845f1f921662048c1eb1592025c04a807500e601dc3a2881717fe1c4c38a849f0896085400a85652166041c2c9840110760cd2029cc6b016a26cc66589a70a9e014c4e386251965014e20380b513661a5402a87af18d602444db82e306ba33bc4df87b31376332c4d3854f0cca01d403985a301ba2d8c20083bd00a533be05a89b315921d14389847d0eca269c642c5d31ed91d963328e6081231a54635835d016a26cc33280910eca269a048c0930122174c09689a301ba3d1a5fbc26f04ea104a4e1c6691ddd015662d805517ed234636586fe80ab02d44d9805507b2266c34a82eb07a60c4c56488d1134e20a44e18ecf190703745b149c3816a26cc4d58eb1035e320a468c69521ce1a541758ac910520bac03985630ace159464288d107360794199833b06ba041a02ac0b5136601544db89c31a3626aa4e1c82d138601544db86cb0d2a0c4c05a89b30b3a3ac40d786ff03fe320c870840700ea01cc2008ca185c63eda641c0b5136601d403980770ad215844d789a718db198c3088698865f15a4678405593261a5405a89b300aa0b8c73f89c3065e271c604884d1aba213c31289bf073a0e8c4d383571eda0c24185899b199617140fe81dd1f7530263c489bf0e8a345a029cac9105202d44d9805500a60c240fe81dd04b20cdc64180dd0ac615a44d38ecf13552f063c186cd11321bcc4cbc39d03e20c22443c61515791cf60ee81fc865f1a5473f89c305c60cbc56488290e7a266c1de886310ca21ac3bd8d5d137d1cf634a807300ea101c1b48401016a26cc2a68313110e2d8c4df80dd05821b5c6048eb08d2b265c4c9833f0e7a431c4db86951cea270a58bc78d17dd1a564c98bc10d2a221c65089be910f025c04a8c6d0e8a21ac4a087cb1032221c4dd877b162d32864c982c10e7a1a541978997067e0f7c205839d10ca1dec6ae473d8d2a265c4c9833f0f5e39d44e18c53136e31b44df87350e79314e3da89bf10d6314a39ec695016a26cc4cb8993067e39d44e187af065e0f7c63689bf05821f9461f89a28d2b265c4c9833f016a101c04b8095138e1cf434a87890f0626fc4dd90d31026205438e8881106e1d1441c89b713461b2c1048ca10f8e1f241ef894b01260244043890918260c7438082d905b60374241812d111e263c071872c99431d1465089b68d2b1cf44e3899300ea01cc20384030d2a26ec3668bb1137e33bc4278757073a0e8c11c909f133533be05a8097012a1ebc3df8813102a26dc3a2888097631ecc6ae4695816a26cc4cb89c713260cfc1ef8bb1137e1cd4160884d1a261a542084bb180e601d403b80b51366265c4e38d7d135e264c39e84071592025c04a90d3102620543b8871d110213643a28bb1136e268c41486cb17ca158c4d3473d938e265c4c9833f00aa015c3d687ab0e7a33ba656c2b511491cf64cb89930ef602d44d990d300e601d403b8d7d135e101c2018ac9012e025439e88170e3a1d144db89a30d962f944d3856318de32b239ec07300ea01dc05a89b30ef635f44d7873d05ce213c1ce83a31ae6266a869c7af0f9626dc863c6cb18d31c9465e473d8e7a1fdc6348c6f83d62b24029801509b218143bc860b18de37ba634cac919591cf62b8856f11a11a8622984a089531e5c42f40b5934631ac634899b0e7a1a841ec80b5134e21dc4df84a9138e0e8c4c982c1218e102a661c5d119d131a639e80b5134e31a44e18cc3218f437c8694cc38126330c04b80b5134e31a44e185cf0d7e1cf4564807300ee435487489ab0d1e158c8638828a1d302d44d3856115923402873c56121c32b2467850d5816a269c869cccb131d431e16a82eb21a53f2603b80570ac6159c2b284db15ee234239ec6a1133e21ec4e1887d0e7a26fa687c7df0ee53226009814e8d4302d44d386a10b9e31aa05ac0b5191217546354c899912267c68786a099b7))) (q (q (ReplayFast.packedGroup 6 0x117c27a87770df21df45345179908621b4532886b14d63cb44f751778ac245c4518836922c629b419e836306ae275450389ef22ee45e4532886d0c960d8c213917f90c645f642f917b8f423eba8bcd0610dae25041608a6aa2ef0cf42b0916314da160c2e7883b10c629948bac39d186945c62b0916314da45c453291738b9e40128b8c5610ac6298c8b18a6d104e45cc537861506c245c41858585108621e46718a6aa2e715848b18a6d10de2d5471e8a6b14d21ecc1b0856116aa29ac8b18a6d10de2484421871d0b06217c521877b17f945c61ce85610ac62cb4531436d90420db43ab5163a2c620b212ac255001d2a9e1a68aa6a2df209c0fd83cd061d202e40586c0a2db0e640ca8150a2d7209c06c830ea2d30ed41d98064a2cf0f041df8064a2cb208c57b8773120a0a2427c87aca10b21c484251638ac227bc3a18a429caf1c5472b8716a2c30fbc199503f84e240fa8afc33f05b208046094ac58f9a1f3c00647218e421ce44fa405380a62b120dac053036942260299088a123014c848509580a64252840c053210142160299084a107014c841491580a62452003c053000d3f2e0298fca95ff014c57f4faf80a63eba6ccc0531b3138f60298e3c884f014c2134d5380a6354a617c053185d38ee0298e3a9773014c5dc4eb980a63ae270ec0531c390f2e02983ca9c07014c7014e1780a6385a700c0531c01003e029800e801b014c006401180a600426a4c0531a91352e0298d4a9a8f014c6a347a780a61e9a69fc0531a7d2f3e0298bce977b014c5de4b8580a62e125aac05316a92ce60298b3895d3014c5744acd80a62b32565c05315950116029804495df014c577406580a60192563c053158d2ade0298ab6920b014c4824bd387320e4c0ca8bd2a2bb154c2aa8adaa2b7014c629800d0022003c01e8718a2b31e5c3ba515780a6190c31f8064a2ab035c0b981751fb6209c2ca4133913a04cc3964c778d9a31da8a9c0531f5e21848a8c287061d3bd602980111de9453e3c18d30a29b208c28185050b31452e1ef8a3aa29316dc6fb51479416082453e5145868620ba8a1c6c10d8a13f42a3509380a6424a8a0c285227f05ec1e8513d85120a1c188513b81a60d7c6e451398c4a2af289bc6df0dc2238a89ac053156e1dca899c05307820efc1c18065159a1344304504f8fee413a77bc05300223bda828c053066e1c5c8288714a26305bc854512fa25a16ec2b0856d01b544b605581049b3b06746ce512b87be0f9c51f8db9145544a624385290969449e41287171b9a44961558218a247014c324864d00c944861778013161a0d5c0558976a23f18fc305511d8eee1dc4153825aa237014c007800d0022237288cc7710eea1b94152825aa22f014c32286471f5e366288ac0532102217a889c17906154446029886f1c75443e3328be89fa708247e94f21904a208c0cd8f20a21b146422984daa217040419d5109802a041a854c1932151202636088090d7d441e0a28398a20b0ea415f840a895f14c423584aea20707fc4685101859a10f287fc0ff00f143f60cc80bca1f71dec293880e982f18943328c9d0a9e31d462e85a1109a2144631846f02c612443ca8c16a1f3144477250f787ce0b5c18f50f58a8e1af2879c81121e309dc16746ad80a61ab40e08d3f102943be053813aa1db08e43ab50eb8b9216e2874c4891665439e3df90c69bd71b346f550e189122e7a86fc48921af1c8c5cf50d589ee1372869c6610d2d431602f865ca1671e2451350a98166053a84fc34107aa3bfa69bc7331a6d3aee029800d1d754276365909c9a231b2c688509d8dfa425e392871f13f142366c48a570c3629c283acbdf0c1a18140b785010cb9416e029800f00220034498505183322bba7e7c2ab18a53f2608185ba98a7014c6294fc19b1221327ddc77d1f813ec62b090d69f070d048624f038e9a37b26dec2ef1b791f6e029816b00c91f663ec80830fb538be7208e2e9ddf207483a4ec18e662ff2684c7331a11045601081149d6300d47e74e71806639c274cc2eb1f75231e04588c688e711442394e1f8aca387a73bc9371ced3966366909c9bff148c6ff4d9b9046366a702c7251e05363e366908c9a431b847024d1b8dca425a68bc5c31f05344e1518ec08d4314643504cf383be416a677c0b31f610c6e36e831a9997014c007800d002223ea659cc7b140531be029800f001a00444a44c6b8166414262dc053001a004400789869727014c5c94c53801e3a6260fca611d9e29ba607c3b710c5302e1f38e229813207c6094bff835e0d2c0208b0f82322db41194ac9861602fc2c049c78cc6185465d49bf85e220a24ddc663136f184434b49b3834e302a4d5c6630c2a1a5a4d3c49f0e2d268e0ee8716933f2074609499b85c603ec1aa833693270b8c5ed90ab0026426a4c7c015029d256e3a08c0e92970e8c4b745db81ae176a0f3c1e70431242643c8e5891bf077c0fe4695877a21921d7c8df075d07ae05f8310816b09643b9409781ae0c3a04ac3d5188d024e00981dd17b5021e6c7857880eb1b440e786f280e716642cd85610bb501563dd87e880a731ac029899f00e601545c440578b3616542b2847480ab268c029899f10f226fc39980b5136614d402b886f138e30240f58055134e332c4c7899300ea26ac03bd08b08be3a5a03ac98f10de) (ReplayFast.packedGroup 6 0x3dce7b9882d1e6149564179214a4a70b8c5d5525197be48dc8f08bdf0c1615bc23b524f8ade15c403e4b99802200345cc8478a4932a4c36691eaa48f004423b5245a0be21927b9c82d15223dcc54a5231815a48c2906c4511051482e2b7857100f548266f2884ea40f1c6c3a351e59516311454a51e188ee11ec00a8b98a28b018403183d0869347948f0924b001e491c92491e523c2492c00791cf0706158c178829f055a0d248fd8017228a1d1c40a84fb08e9451641c8dca869349248f091cf070621948f2924b001e0fe41f883490e3a117c9049207147e451450a520788be481a1a4d24923ca4784925800f0dc249148e7838310ca158c5fa860505e20fe41f8829f055a005c23a84fb0e96205490686a703e2158c38e859501ae0d249058a9886930d2463b8a90a49347948f0924b2492003a926ca1718fa279a925c19d032a2f72924d24700fe478400b801308ea01840a791cea41b07c414f82ad0e3a2054440841b241e0fd490652478dca48ea922c2f10552490e12981eea4833794549877d152d0d261a4882ea47f296c5028a5d14b227b491ec7b3218d48ee15682a50ee548e643e8814a46f06740ca8608a46b288c919cc45144d48c60b5814ea45f147440a51e5810247948f08017002611d4030814f1fcd48b638e9218a45715a42dc52298da61bfa913ca5d0a9e29aa8a3d14713e5489650c8a1d1446484c5f4522394b648865f88a58a43f460490dc3530611484e50e854f143547968f091e5002e117c38e92130e8a11d403184f509f6346c90d81f1243b30c437a521b8ac618142918fe707060bc46dc8083059e205441c8308a43320b49045213a426478290bc82d242b2a446f58a98a427158c3a492118dc226fa20ec421083a2052906d20b2419483e1af8fdaa41b2a4463b8a98a417383441a520995223c0c54c4ef19de22a42903c82d1e062a428f2c2f123c2158c8fd8fe70706219422f91e50d06146c68d871d240b48148faca5123ea2a5a902cc311bca1bc28f2d1e10ac6005c8f28604a4070824468520194de199454251ff94fa199453351fd94d6199454051fb8dc220a28fcca3714fa47de4fa8f2d13b547d65378a9319aa2a328f9d1ed0b4147c65448bf1151d47be5288a6f17d22a328f6ca89091229328f5ca971ee62a4a8f4c5631051479e76289e2a3cb132423a51e394da199454151e1802e11da8efc86510be0edc44251dd988a29f26a1ca031422283c5068d431415476e3128a34a3b30f040324fa79f4e1ed43d9831b11f513a62748630a3af14143b851d585ca1dcc3cc8d3f220f424c883483385e60e6a1f2c56f10650f8e1f183e515593e8e43e8fa2a3a70fd421d51d1879a1e8c430504785ca411a8e7c5631fce2fd430551cd902a0a6c87851cb98ea15e42a88a62a39302fc09751c7904a0c3207fc56d01fe17028e2c5c72159010e0d681af0085061606b8184a3871d2c38c4e47826a391a8e0c6e10dbe24f201bc2ef05da00da6f1c9e3152e378c542510b85de003410b910aa37f1a9c3518592a37b07b46ca51bb893600f28dcc6e10e361f443e9800ea35712741fb83f5235546de24d871aa36b0fbc1ca51b3853e20528d8c523033a0ab40074ed583523b528d7c1010ada17028d6c3f717260b8c1a983f51d760cda8d5c00f233946a63eb87d51d75469e40b880f05060b3a8d2c39d1659468e26c911ca34343b41c9519f8efe31f28cec49b093a003401e519b80220034007894ea3331dfc3f55197842e3ae42e044c7898e149427d845c986f183c61b4029896600a425b51958dc21b7c01c519397b6036c8c8c05f03f9463e7fa8598a31b144c24f518b8ba2448c2ca5189808e04b28c3c60b0c0a065c34651858a0a21bc8c28439086a05d41b2806504fa0e5c1c98d6b03160bcc31d8150a30b1414141806502de1c9c1ca829b05e20b443cb825ca3071dd43b881ed04b540a63e29028a3030f141e18064a2f745ec303517d8ac62f748bdc605028a45e626880649a27208c3bc89671a2545de2b7857111f545c63a38b569b2f1714255434f877e365a1a4c349139e0d0c4e54349869e0d245004fbd8d8e3ef435e5163979e45ec869c86110be194c7d74b918c22434a12fc27b04bd160e1bf837b05ba0b7c1d383a515750dae2b0916314da159c2b2894f104e208c2c183d307b20f9c5188a0706b60ccc0ff81e5042a27bc533836b0e4a2fc453487730f5e23421b5c5610ace15944a7858307ce281c1e9882707b228c48b18a6d06b60ccc10a8a6703fe158c0058e2714ca298c4d4896d125615343bd836b14d21efc36987031e4e1d543ab850d097608fc1f4436b8ac2160c1f38a0707b228c48b18a6d0ac6002c7138a630a9a0dac537885390de38f21b5c77b14ca18541b588528b0715342b0856322e228c42c18a6f16c20e8c8bb8b9122c629b42b38565129e073486c917905ae281c5c688770f1229aa8bcca630c42187c4d4896d12560de4410826902722274367888ea2ef298c5968a64972315848b18a6d0ac6298c2e78ee914ca389c0d78b908b0715848b88a310ac6458c536882722ee45e42c185850b9e3ba45328e27148606bc34e853514d60c2c435917ca2f345dc2b09171146215848b18a6d108621ac53588450e3a159c2b2894f104e208c8bc89d51fba035c7d7885b10b20c342cd81f103be)) (q (ReplayFast.packedGroup 6 0x49ac195871d1eb611d423b860b00c221940988def21520e7405c925512f60cf441a8a291ab6284a92ac74910521c1c19d521594a22a345a28a6e9c1b485492a92cf0ba23832967d255215a3832819c12f12f640cc09552cd9eb611d42808604909730c43788e0b25863c0c4258d5b14494b2e51583d9147d4b2651283d914712f263208bc8a58f00340a752c58c6e2f22961c851157a34d2960d2c1257f4afc3da87b3150d4b063f88a89149a29ac6668a8ea57f2a243df8a8ea5270d84185432b86564a4c95ec56f08a23402958c5631b2e4ac42de52bb854a0a7c145503587f20bac81a52b984a21dda95bc7b3256b1dfc5fe52b394d2199453f52b18d063aea957c82905e60bc46fc440985ca1022956d23b04a24aae3b9877709ae1f7a954c1991d754a9e2f987710a461f7a952c58b17912a8e2b78aa2a54720a434482e900f12a8e00a84d915454a865278a9519762a0a94fc63d00c94a760ce868317260044156871aa53329842a78a6ea52b0b9c1748df8a51f05e40bd830ea4bb0204947524b943a039c4e6521f9a4a183290bc2e3243d481e16b8b1aa40b0d5493a434994c20e8c517432b86920cac94c819d0be64a349498aab0a460042202c2e324b90cb6280929508f50cae1a485011f261c7492585630c6e19048ab9299033a485c196868d010614542918401080a3e7c22f90b910520cac38d9204865b4a640ce83492496162c2b185011f261a0c5c985bd1d760ab41968f932172481a196d2990d0606741a485011f26492c2b1858b242e16f475d82ad0c6e15148ab8f9f217247a419683fca3670ab48d9529b91062e3294cc3490a02492c94ac5631eb64a5423a52178692492c38e845f0c82485a94bcce315094a5600a8aa29f3f21e47cf529386924a462808474a51f020c20252719456285451f8a8d12be27f25ccd24117312a8e551860ca4970d24923c50108f547964378b20985721bc71c4bdf905a297c63a8a6c973321348f54aa382de06540a74409a1260c3a1a4cbdf17324794923840906921c7492592890ac63d6c947860b0f5e148c1c780110eee23fc55186c90dba332c5a28c2b2335491e5cc8409055a3d6c94751e5a4da2f7e5cc840906922f7c91b90bb23ca49c49478523248d4a3e3b8877510460e3c3055271855a2aac03d51e58c0a1824411838f0eed44662b492709eb3065403c85710c0d2e668f2834908122e64925926d2232005400685231eb144661a484091732492c2b18f5b0c16053c030805f217244727accf59223211d28f2c409055a3d6494650bfa3ca2a625cccbdf246e4a345cc924f0c0a37fc29190bf2233018c88c4b9997be2e64008860b08f2208c031911ca51b0ab4710911895470034551528b95aa106c3025289801a146c85dc5712175331e1748cc69e47292c4fb8a8714d23c8c4ee526fa44e153c937528795264a1650a8a8d1a6627f2941c5c10b72173467752818efe256a93fc54b0a4949f63ee8c5aa0c3281c83089eea4f72a0453e8a7f1416495c4f95279a3020c3a93bca6114de294464e8a8ca4df1dfc5344f2389123c8a932c2e321560cda773cee7121d498650c8a231fa22732928ca5b14a6290452c8cd514b948b69098a1d19022732906ca31145a28dc66a8a3a88130d2422f871d24a2158c9258409239e05341c1838d10ca106c302922d07e2498420e9173241a3762930c68324c148b6928856308120d248e7814d083618141c18865071a492c38e922d080601ec22891e89fab08247ea522d88be0fe4916867b24c30044937522d8ac6107441484511bb230ae2e28df8883b117c90b441b97ea113403e4409a4a2492c2b183d30e3a102443291cf10be0e74918816d08363d440a790a9106e02e47ad86050d4e10041fe808305521a342e38337067a20d451e8a8318562782204d2512496158c1a48409083a48b4202926124ca492c91685630e961014041868d0e8e17148568595225a03448dd85bca45b117c38e922d0b1e485c1ad92410df207c493ac2e30619499e22f92638e3a485a92cc56324c6182220ed2512496499c20282ad24c2107414f9258a4331c7422f9218a4cf1074204925124960d2422f871d07ea499c33d8011001a49be82d8deb1201499e9369250a4bb0d4c4bb441d88124944925841d080a020c15682a9053e49842a2868d102a21e4916858f0b5e4974412871b0e9148b69259266883b1024928924b08be1c74936922d0b1e49bc34685230a2a107490b8879102a0b3420b8dc8a4df1a0c8d6522da4de48b4939c879164149c63418011001a37e2937c71d0e8a485a936c56324d73d6c3025269905a28a28e1c5bb09563aec080849700791026928924b0ac610041fe82ad0552498420491c324cb1d2c2e79264a387020c34687471106470c2e28b8ca387499c2d791c2a4cf158c932d1cf24c748c42ca4409a4a2492c20082ad053e49841e983fd0106102492cd259239e48c47c852598d4a1a9c40a44098ac6117c38e85450d1a496440a888119da1d1405f8baf0b7a037407d8409243b28fc4fe89e31a9f0d2c6a744099e0634d490e8f0313ee28e453f89dd035e1022930d2510ac6020c5fa8604a4bf0cf492a525d8a8a205420e841b0615496e54987bf151949662a28815106e22022a2c4fb0a8949469288bdf08ee15bc228860b071a20a292bc2091585) (ReplayFast.packedGroup 6 0x11449cb924525b92d963a2845f10f24d5423d806126662e2441e8b65066a0ccc98a85b10436020c3464b65907a018c0fe871d250e25dc5ed80bf0b9a497c7818b6514d14d569aa883d0c16367c6f7539990d6217a9b1c56f1a01212e20e887710be35dc22684510cfa19ec00892eb083a491442552bd9526294454690e914dd212e226856f0cfa212c8f0d1e10c15212e43b869108be177c2ba85cf17121c743a28c31166e1bc437a8273171a4a1c4258f0325861e4c0ad89b90c61497e9cd8a5aa48b4af46bb5219905a28a454c8a91147a3dce3c190d8883b10746bb844d1c1b15bc302480b90161afa20ecd77089a15bc00a841d1c1a182c78e92449c1b35dc2268451272e383422f871d1ee5383622f832b1aee10742b7844d1e3a11449cb860b002a417c6f7816924be017c030844b0e3a11ec90c8e0d11024e6404187d30a8a4d8c38d4e0d8ade19ec00887d31e36383292fd3a9101b203438e925ea75321f433d93a788720b2c00853a58efa4e8e3d98ec0883b10746bb8451089a15bc3058865070e20a29d0d09307254e7e50983df14794e7676289cea737294c52090e914b14e6600882cf273110766bb844d0e3a11449cb841ca73314542918814a72f15bc78e890b25d600429cac77d26fd4e4e5438a4b14d24afc5a25391941e29a476289dca71f07b4414538da28e2fc29c5cdf91bb14e261c887769ae742ec9a94d2f904a18046974d0f85e235ca1c2c2f3070a01ec687538787121dda6f4c2f11bd14e1650783df14714e0e0a5839aa7030bcc41448fd929a3b1447e537f8f661faa9bec51f0a461c6a921c2f10dc2490c109800ea6f709340f7537985e24dd28fcca89259a47e29bbca4b221e29fa9bac07b00fa01e493e53738f6631f29b2c7b3152d4d6e8a58a109b6321f46d852cd946e0f7c5065285a66e2972931c1af13b534565478a391a2a27da6f4c259073535de12d832b05ca11dc6f485010b22455c8498d77081137a623b856304b60b9493193651bd2163c2e2883d1eb64b3418688292176078c6ec4de984b611dc2b192630d2a0b9422f871d0b2a03449428745105247ec00c86dd12621e246f4528588ee158c2ca80d1215a4d9412d926305ca0cac7ad8475259a447c9ad92851bb14d6e34184a126b633bc2de5285a4c6117c12d84770d2a158c856832b0b2a3d6c68d80d10e3a4b145b18f231e064a129b2c25b08ee158c93182e508be173c7c880d126e61d1441491fb11c64d9418d537388ee498c2e78f9101a2036419585632646096c34a8f5b08ea4b3478e806309f619ec9b9935310ee07f46dc8fbca6e70b94007825307260ec47de88770e8d4dc617283b1241d4dbe3c18a38a4c7096c34a845f0e964b3c931536d8f664662092c30f024a0c229b5c62514b54da60f2871aa6cf07c437c53659f7600629b1c29d10294d8653389ef14d2439c503535f94b227b452d90e714094d760a5867d0c114d6e5b18357262a49aa921d243001d4d6668d807d106b1dc497587de84b720d423b825b1eb611d403085012666158c9ab858f107a47ec4bb4997a412265c37c52c5a62a041a12dd2c5106a11dc2b1874708ea3d6c03080630a024d5c2e286050c163c746f7868d0026322c04187cd04b537760418ddca6af158c9aad2d10b29096e12d8774a6a701ec03e807920014d465468a9713fa28549a7c7b5218d4d369438f03264d4d2e10b8332a58b20d423b85cf1f224b142b193499eb64b429a3c209068a0f9c18b53458ac64b448e78bf526870204918534192be27da67dd2eb121633ea99fc5d520094cf6171835724ea20a40f18976a4af292c92b89eaa6770b046b05339a5da296297cd2f914dd4cde54b862515014bb69768a8ca66b0c3c184836301b54cce413860b1e3a3492998cb6114794a564139294a65f12842df4d05951a29bc54b8a851a0a2942996c0f71d754cae5b08a3aa65315a433c8604806f00dc4145327944a2a4c53f8a3913ee3dac4ee532594320f6451653238ba242b219ccc531d760ce2990c0bf061d4c7e0598038968315a45a0531d945628843128a1aa637288c1ec8a36a62b066c98a531994161994503531787be285a98ac1930c114c4e33e860903161b0a988c1691a494c3e19e882f149e2a2c7b78a6c9217135c485490789ae241a986c16d1a494c2e5338c8113b54c265349303990227724b1c8270676314c981803a84df1fc413787e886fb274c4f68963145d0a5e1be8379052e091a982ca031416281c29a93049b3f05b46cf5061943a281c51883d520c14c1e5018be914194c165018f5714194c0e413821106754c0652c8a5317d2290297fc8271c0e482a97ece4113614bee4af8a12a5f329943128a52a5e34bc450252f785ae284a97acc5b1a42261a916d22d13fd4bce0558038a5e30f5451752ef86ce25da41ac8350e954bb63128a7ca5bf4b7c53052eb8ee20a9c3bb5001801a416c665800f20014ba63ba92e78106096a972c07f0fbd05260a48078a5c7311450852e1988a28ea96fca5d188a29628eed1dd15014b7693691cf1792165296dca1707be27fa96cc6e525af09543b952d58dca093c3bb4835a59e20d2969c5bd105204043728038a5a318145e4860aa59f3d6c3a487cb0dba1dc241ac8350ac611da935c335066600e41088ebaa4ab0f9c5024bc9832e48c241ad2671792))))) (q (q (q (ReplayFast.packedGroup 6 0x84643f93c304224aaa8bbd177178a23ea44ac56301b2498a29dc89511ea14ea9e1c1e510fd14ee25984b509ce14ea9e0c1a9114d4efe2b1863726454ef68bd8609104e1da41cc43b3876609f41c951b585d646d29ddd15717b94ede9a68a50a76712245f487010a9e0e129a6ca410c4a291a998ca51091229ba987c01109a70e34269860ca59f0efc56652cd87f60fe40074c7f85e631fa958c56f253f136422e87710a4220d2931d1570b3149162b786070c0a05142668064a453183c42852238c1e12e43025219829a2b547e283950c1a455c852817b09ee197277ac00d1de94316413839a980f1f3c6034d87a476361a852c639253d405e0088ebb202d3e7e26b87cd0ee1176e2c985db0b31375e7e291569683134c008480d80c6431220ec9f314fe34cc505432b9516297c5278a6d23c63272145ccf707320a9412e425b86c225da094c12904b61074280847b0c86158c7ad828b0c1a49148548475002a053c0c5807f010242e400b8f931b2e18dc32091570e8a183c195880d157e09ec13b93b5276e47f46719200901b1d149d945f18ade00440a5860c84b7107412d8641248d096e145841d0a02183c195871d1f26491412d80150ade1134306816f2152053c5a085f1259e11ec31b882d149e2a5454191e3197517c6280856f089a18340b78015029e062c22f871d08f618dc90c9181101904a609485f09b9f295c3328a52824b3ebc0924db5a51e19726bbc9ef14ce29a4503820924512e669988a288fff209c2fc8fc48b17295c29a8a408a8b424c1729334870b27b41048a0482530a2c20e81290c82190c2b1860f08be1c741c2825b002a1134228860d029e020441a8b98870b107409486410c1e0cac22f871d1732455c1c28251157d04a63a4828b083a140423a8015008e3d6c31b864122ae1644321858b0ac60cac22f871d0c1a1ffc55590a9029e020403f818b0a8a1f840948f9f26992aae20482e504f24e823ffc7491eb6158c145860d083a14047c98d97008e42e423a86370c82455c2c886430b16183c195871d15562afc97592b91bae1ebc3e687ff04f609e400890a903164ed40948b8d061e0c4419e8d77150a29bc33292629aef0b5442890a520c24a9487089f5259a418a1c2c64122ae0e1441286e51f8a05349a94385a57209442fd84d71aee3f141c28396991f00f401c85be883718346bb8fc505e6106a145c28b0be3491c20e44799b6a295a191c9ed14b228141049222858f27e45448a11041247c2145c41d0c82455c2c584791b9e1a1433c8c8f0be617c4280860f08be1c747c9847521724ac42de801510524bac987832311060b1c5ef918124824d9c14553b9a2d20e5a191c84306460d8c082530f8e3a2e666188b989c3f292c5438c9d14b5373e20e85011b9e190423d4bb990de2ee26e7c41d0a0211ec70f8ddd083a14047c98c8f08f217c42c891571b9e005c228930f27724eac99e902aa773387c20e91571b9e11e42288c8f0cbe183c1958abf120e094413d82770d1a06449da93b7a5424cac5288cbb152d4cae42690b30f124caa9dac439107210ca987ce1f083a455c647860f0e3a377c9878c3123ea2af49c94dcf883a17d41958dcea61f10742f98aab0eea094412d4e1f883a140431b847a9b9f096c6bb8fc505e63762647c479083a17c4280847508f6011c00a858b0c86164431b8dcf0d0a387c99e8d41020a3f8c6474dcf883a11e4280847b0c6e19048ab85910c86162c23a8015008e1d142fa85f10656117c38e930f276a4cf46e78d411fc604a49a653b585ca3f12987c41d08f2140423d86370c82455c2c8858b008e42e423a87450be617c432f860f06561c745558abf120e375c3d787ff04a209ec13c868d033606440948439267a0c4419e9263a0c24a9493192a0a54b28644f58a491406257c51652639ede1a649318a36a5432a14933ca2116c228d25efc2a705461c6a56fc3bf15bd11e620e850108f61074320926708f2114420e85f308be1c7497593ad2542183c5ef52a188f210742f9845125d64ea455f865f0c1e1c742c8915704f609e49528311067a20bc95052a588f210742f9845125d62afc8ab827904f64eb42c88aab0f5e197c38e87cb261e0c4223cc41d0656096c28084790bea4a942f891570c6e35dc7e282f3271535de178824d073510766bb80150ade11342288997083a18129d9c7dd0e8e2d8c81553b1945629bc50a8a61275f0b5c74e539b8ba642b29ccc5cf1015265e432860b1e3a20a41c3905e909735744fe441da48a212c6bb844d08a24e5c4cb841ca493036c4bb51e1a4824e6c54b4997a492265c226856f00fe478296ec36106114926226856f002a4b724cbd3ab0e3a4e6422f924924820b8c1ab8996a75b1a0c3428010a5631a142e292b0a757148c3ee52dd8c163c7496892dd1bde417c41e805f1b914ea633d867d002148369068a38a747282c3128a04a7372a4c52893a315094dae9b58a7ea733114422580172056117c38e924124bd4d5652e8a6b14223b144ef4b6585ca0ec41b08b64a4bf30c43784b6587260a6c21a484b883a4e646bb844d08a24e5c922884b083a15bc00b801506562d9492f847b00c2018c8a2933303fa4cd292fc32b1aee005400b856f089a10742289397109649145b2874508be1c7492f85d30b8a37449a6cb632699497e6bb856f089a) (q (ReplayFast.packedGroup 6 0x37b45348a7f2843199464e507d94a62904a579432865b1d2419685630c6e173c35e8593100a04a2196c71d29521d24196871d20fa50842e48b8ca8435084a568a6ea8435084a38846d08322e342ea8f22a8e329845178a1b27333dcc52d507d8e921c7483e856921d611f49cc5421949628b47b98a18a7332ccc9a0d3411449497651794a3143541f692e94a11aed320e00a8104865b1d2438e94b7065a2cf4a5a8c8329512cf62b18637167a173c9cc94770b29320e92e835b1906292c520854f16360b5419a8333267e42ac39e83c320f9320e6188b45091252bc2a78c830b49495692a8a1a883311b4781432d8e3a1d24a5b832d083230c4a388a4314de29a4a108a52a96f17242b48b13296716e43509130a8e330c4a38925d295151c61fa83f720b6003c0068011129a23fca108900865b18dc1969470a4bb30c492e8b4513d6292c6998a02a4bb52c43df848913ee3f4c50744198e921c7492e800b083252cca5aca4314de29a4529878324bf11b492f54b38b9215a4589922b0a3244c2a50c7bf14d110663a4925d001630c438e94a10e3a1064a56ca9314a2496c6664419a95a1d2492e835b0e3a1064a1993d9149550ce6188b4488331d2492e800b0a8252bc2a794b118f6183c35e86c30baa070420c943300c952c63df8a4aa95f1efc52d54ad8102018431c84c918e552ae51589fd147e257c50a54a99862528654394a11519529e5a292a4a94b28bca51ca0512be27b2a50ca5928422922a4fc543230144c630291310c194b5656685f70f3e4b52a4ec8230bee475c4c1549b9d3a29b2926d24d144d526628e84dca92f2a24a4aca3b1422257c4fc534194724d04507549394d22b4c4ee549194fe06bc4ee548f9aae219246ac28502da0192147c40b081a0a3c0c088d4a91b13443b844f189da13c2a45c5210a3a117403e548984f22afaa43c4d712cd521626b8982a9071244a40c48f15b909ee563827b07a151fe0c7819902593ff6006800f1ff951f6544933919c551be9138c251421475e26891d6a4db49b4a37547b80c2141463952fba5f62a2a9fdc57127f551e652c92ed281951de0c59230a8eb13dc306547394360e147118a04a8e32f748118195246151be5ee923120450cb6196926ca8db34fc7cf4f13874643641bb877b1e2551ae4da941b134151a65298a65227229baa33c0ef1d61375e2fa8dd6a8cb408c4bb830d03f6455aa31d36b1525009e01388c8803728fc5428a1514de006c4f152c794b2294c8708a40983b4b1c0088c1ca8c34b0c98e936b0f06436451791391469006e0d7801aa72f1b8c26c9396a8bf2c145304d3b9046053469d8c7ea8bb1dcc412839a912b017c44a545b85f23752a04ca51276e5022a2cc69924cd25ae2b7896aa8af29bc97c945594622d8450e545381ea00e2a28cb6114411ee63dc88d105221faa717ce2f190d513e9689022a89b2adc323890510c5512e1288c7ea8932adc4324da3828a368c88354478ad20b8c739899b1cda1a0c3428b92a22f445c88a48f9a27a455a319c05111f218caa22c17102e60c2aa21c9cd139e2d844f1544194ba3114530543f94d631145374ee5902a3b943ba543d8f325012a1dc1fd03c6077ca00543990c6200c432537b85e24deaa1bc2f1073150d615283948d5b0b2c3e786aca8670d4c17180630616485c06d80ab03f6426a639c60518e61822a18c54f140950be3d183c910cd3ee60088fb8a85b34fc3e78e20a857004c06d542999464e02a13cacd0be617d41df8251257220941cc48698d961bd44348578a84b290c3328a469cd329a449589a91cd1508e49189a1149639a63df8e69166550863c18be4a83f2af4543541d8912183c8ab82611ede169c42886990f92060c0af541b811e02244d48489096950662448e0ea82f41fc40d8468a7d7150c9f554158d421702770c5630b25227e03e84dc90d3207c2aa88c9039e074446888690f920dfc1bb889f02b23b82a09c6e51f3e5046a08800e83d707c40f551a3802e1b8c8d154118f9e4b62a07c6e309b2259aa06ca2328172d8451b540994322d845165407828a42949de81730d8550162688d1aa80713440bc8064a4332534312890ca1fb0bcc90c90fd0019500688384d10eed301e37184d91f3e301c2f853ff828a1832883c2e5220e01929f0c54327c14ff62b4814d05e648645af839b0d0a095c0064e178dca0bc470b53fb85e648629fcc7c709221bf29fbc3fb07f23bd28bed15722f94fb6172909327d94fd6045808d08213bde0068ef6a3b34fb41a791d8a7e73ebc4324f658c5e3d929f8c29b0ee94fbe3e782cb07e21ab421c53ed872a0e4c0a293e2a7d71e6409493e092d71b8c4b553e98cd219ac556889b0c564f9e1d58850a7cb081c3e488d089e313c437853e384a201929f0c79909a218e428353df806a00cc38053dd959a45ea750c4d10a0d339e15d8ce6989b18a462643af91360ebc7508aac91bf09e446f501d88de1e4c3784e69957a31dc781889915e213b413881670a1a39a480e53db93de19944f953d99782209c91153d7831605a40e25223957a488c57853d581ba0cda1b6c36d1b154f4e8d68334a7a3150c03253cfa1b228ea9e6c0d120454f2e5478a7f1cd61fa29e4c58b0fd14f1e040867d19bd4f163328a30a55718bc3168beea4c703cc01c46d58daa1bf2552c5631549) (ReplayFast.packedGroup 6 0x53e3da8a96817318344b380b9029e4b9604092e4a9b729448708a6ea5d31b942b491310b823bf429092e8911b2a5c528888d14dd529e28287ac9aef529c6bb54d98ac618dc2e785929d1f3a3c4f9436d8efe0db2561cb0d03fe2b0aa6bd39314d2206c9bb51f394d6489c8fe91f2a9ab295c52994d18cca3dbaa62ca6b244e29348878a80a97700e458654b5a5e625daa56c27f05020c3aa0ecc450d9651ba9cdc9ed18fa28ba7dbc32d0e8d08461718211161a3edc0cc9341a4761002682ca5108da341290ac0dd03fe2c3450a4d6983e202fc93a4b3d88320d5c8b885710ade264c83581dd26a52bfea1f9441188a24fc4de8c1715010cb63a48047065a2bfc51189f5167a158ca628419141a40cc1f38d68967b1d2457f832d13ea288c59e8877296e52a450683e7299e288c6b4c2d713b60d148314b3d95fe2a341968749273629645248a7d08da24945334aff865a1d2457f8a51167a158ca628a6f09121b2c4fe84191fa6285259ecaff0e9228ac196871d167a4fac43b94b7297652a4a554b3d95fe1d243658a51065a2a1459e8d69083248549d84d698a9a15a48878a6e967b1d241968879268252b49d84aff865a1d246b48b3d298a2bfc2b186cb296a28744f38a1909125072a5ac047083240cca6894b513d628b45238f6b13a1534653289ef14623dac4ea54b59be252d44f289e913920b5c6e38ad2a96b37c4a6894a51e0e28047b58a0aa067035c1b185d320653c261f38f0895ff1d2443c832d1ad253142b18aff13d6286452184191c8a280ca5a89d0a98b1714a344aff8d961d241968d6915fe287424489e70ac6507620c8fd313fd2bfe3a48879065a35a459e856306c2106472294cb12f6122457f89e5139227cc936c6651c1d2bfe24486cb1fa6158c38e8917132a25645058665283a0f945ee926d0c0a24f46b5819509a20b9c57f8436a94b207c16b910f14153e7e2ea8e489ad30cb43a48f9f0d9652dc43b871d295252944ff8a1d13ce28641048d68a94b1d241968f9f10ee52dca5494c5254a5294a63c9ef1462257c50354a590ee1224a5294c7299e534c4f28d511391534e82494d1939e257c4e554cf8baa2deaa54cb8d06ae10642ea85710ade52a44c954c58d961d24a5b93eb0e3a531450d9213143253361b0918103d553163a494b727d61c74a5dc877008e0d848c094bb299253144e889eb1486280ca5ac0e729695316a6294cb93de281c7f289d4a993070c2ea812d2162066421b54c58d961224a648f950a9e5312a64c6cb03d627b4a62cfd3140907ae2368b0503d615f2a5fd4a3061152ee1b08419242e4cfc2b8856f295341ac9e1c1dd00753e7e3a4832d295220e441b887910061feca3494b929863c0420c88230a9a15c42b78f9f0ee652fc48692d927862c3407b906aa9531d24a5494b9065a1c74a5d94c51e01531e2a794a4a98b530c20c854d2981530e516934d16c15306a5f8a6509122da40ff8b0d01ba1692a5fd4bd0746443c7f98a52a97b28bca108a30a9771d24a5494b9065a52b478054b9943a286c50c942114413c063f18f01124626845238a41182e290a780c6cb1e0252ce4f98a651faa282a9d9c66527653c0638e94b3166e41fc7ca8f0125f23f549d14f019ece3c347804f959f2a27ba780c6cb1e0219ac34c93b30306281ca5ac20921ed3c0636593df27ca3c0424484871352229aa59c82105ae28149d18c7aa95b0d8459082e30832175c41185710ade0d64251926b09ae1f347cf88050a4949ae17191ad24d552a63a4832d27374e6c90ad469107a2cbe2b4868908324854350860d0c0a05bc4068d3f07a207f4597911ca8d315a4a5985ba88330d5c20c539b8e920cb49a0c56906c21a2420c92150d421834302816f101a34fc0fe91a3223a00f405691c6a42b15a434490750b824a0c4b591310c0e4bcc268880d0cba05ec6e44f01a7be3f4c37e89950f8e229a757c3451c45106634482e3267a20a484d86e325e50cb63a4832d10f210645118a87151a3dcc51b44198e920cb441b8c310e3a10645498a5124b62ccc5a2847d245629ba20cc32d100604a43a4887710f220dca3085630b26183c961432d8e9230c438e832d08323abc51189f512f226d453e8a8714922a347808a67242a283416b88210ab2156c63b907f1ece045290ac78321b228dc1b08f8f85c62f02780c5c510860cf41b08b7b146e3c044ed4eaf88321d24618871d1d5e2a4c92d92151f1e365a757c71d0e920cb420c85631862177c75794232682289449d897d137229a453f86651e9a50749cd8a690cca12244fb89b912fa24ec4ee8f2308d638147b38bef0b4e4f9407288a4a683177c38e8749083230c475794230f061efc9a0946921b22d1451854698e3a1d243df9476a6832d1450e4eaf8b8a365c23e8b33171a35049a04419865a106453e8a8714b244e454644198e920cb4618871d083251c4a308a9314a2496c9438357160a4384a3481f11dbe264a20cc32d0e9230c438e8419145629845288eaf2402528664e8a6e9d5f27f47578a151fca38e44f14eaf94a2298471c835b2951106638e8749065a528420c8a4b2272291a20cc71d0e920cb46f694a11862167420c8a2513ee2e241b085cd1d5e3f9450794a99326528e0f88b049fcb0f9c7f254a194b652bca3bc36127b137b683e8ded14964d3455e4ded88da))) (q (q (ReplayFast.packedGroup 6 0x539e43d8b4aa9bf1b24a6ac821192e544aa69ca5929972974a608a409803156c60054c393fe27343328c80a9831ed439494d4a96f32ec52448a98e56082419f88a91979211e2ea8363108d430e2ea90c2a83b12243978b32a4c31dec3f4523583e20c4279bcb61146109a652b8a53145e29041d183d90cca443c40f95111ece14bc1348f36a1c3032c1854cf3a5d633cc3bb4f57a1f62762583c60f0af1230e46190e11eae15a4875847d0b922a347db8b0729cd3d5e8708a61151a230c7db8f57152e1c7c4464f5794de2a3443b8f5714a1438687094b7118548561b18844a1c3230c870887b2a05438690a9235242a43845448ff7146d43864618fb724c250741ab88450d661754870541d9f6e4bc61ab8840a4c3507490ad21506c2230c43b8fb724c2172441f52e9831a0712930d21506ae4854974921313fe0d8c9308a1ca5d3485419e92e9146e283453383d505ae2b4c1b189daa5d3230c90a92e906c6532a974d2f106c64ba416b8a0329a62792978c361143621dc7db883f0b9217541ab91dca5d31b2c74e521591863edc90a50fb87aa43ea90ac8771081477651789d325e2281452990fb85ae0d045694eff945e4bc477f8a049187230c87d836128f247741ab9350a3bb0d848899233067a0d5ca5294c2a1f7230c88990fb11065402889d1dd150943ee87d88c327353426684881b18f543ee461911321f628ac5308a6f152e1b2c2a78821183e2e5416b9214a227230ca71911329c20b8ca6f51138ad21a24461880d294e468c9a982e910524ba427b865d2302444a87dc8c315fd2cbe505895f13e5230e87d88c3165e0d5ca7054a58c4a2d846f88a011cba27a2a05d4c3143543ee461940b0fc651e487d8a5714422994365854f06ae479e6128a0aa1f743ec5158a6114de1b2c2a7882105ae0d5c50a50fb867a0d5c1b191e7263a1894a6148c3965e43ec46150e1a0d64382461d40b118629f43658a8514ae29942a78a470e46288441094c12949230ea0588c328f351e4546551984862322461cb2f21f6230aa8bc72316095456516914f147123568d7830b061a451446a5509850a019287dcfb7108a17347fcc56921c25382461d40b0bbe3fe45158947131227145308a6f240228fc96586cb0a9e20847158c1f0b420b5c16e82df20da03742478491142a2d8c5868891111e0aa4461889d080202841cf817f06f608ec3964ff9a816177c7fc931d0c4a18ac3148a2f074643643ca8f37924e26945f788bd145e4be433283d925f24edc9808489103e3cdc2d34ff9a8163fe2870c607235e4cf2835c2e30ae215bc83593c317b53fe67fc94b89eaf1b2c236872321c23d5c37887af21f5502e7db8b1ca35f02b40b580da9b6b0d5c8d74b2f9b6a21e4307940b165e4a82a05c60f28152cbea8a94692a2a20346da8879227e20ec5978a1b145628648a78d31144a1dec8d185690d122374174830b10524bcca0a92e8965f36d443c880d227e545441d85cd235e54245288723107621e45979286aa1336d443c880d227e545441d95090ad2183c5b09516aa270b5440f9512aa2f1b2c5168723229e34c451c877b0d12468c4a482e9297d46be171830b02f2036c00a91af020236f42508b0d0552020420055099b6a21e43079508aa0b3ac42d051e7aa2254148f39510aa2b36d443c94b90c1e3fe2a89cad906155446a848a1a9ff354247fc950d94de4804a5ecc9d14a136d63078fb72a06502c30787e3108252f441f85cd06ae15a4406950d143628ac50c914f1a6228943bd91a313fe20344f390c70d121ebc0fe88dd101e0ba427e8db4aa1b0d5ca86950f942a27f47f289e2aa1b2d8450089e92a173f944e754c3a5e251caa5ed40b06ae52f448d8999143a286c5158c17144152f6a5e92a0a3cf530c50a8a6f2402479aa61cb6129853bfe1a08efea98728c448f899d182d52f6a0595091ff21b2c9d84ff9a9863fe4a5e550994c2541e5b08a2eaa0b246c4cc95051439502e511940b1519541660b8a2aa843280ca108a06aa070d84a8050e793e629fc8738a0aa9ff1414a7f55019f6e2102a7fc4fd103152ce52386cb296547be90091eea9af214453054839086049c2eb4e3b8202426a6bbd2bf29ae1b4c6bb403f8afa00fc25b422b8fc62ee44378e3b0ef64afc760403f9d9e1a7405f803f045551ee436863b18ae217c7d784f909fe4c4ca3d52c7a9fe445c43687b504e628748708a1884e71ed4365946b27be4b1c37e86ff166209cca128a431406520c643427388da2c1498286f104e6073c16b88c9104153fea768a270d9653b4a375393a57e30c49c98ac301ba52e43be907727be4b1c37f8af51b1e01d411f8b03284a290c46485a2a9fb3a849f954fba46e31caa7cd4ed177221bc1b08ea9078e2e9c5669171015f0a1c89e80af06113ede3a48fb729da1d1aa7bca5b14d23b3c53f54f593ce289450b939585824e52a79c77d176153c64f9934f141553be19f8c128423444488b94ed05c6106441185710ade08444ab879d156e2164848830b03ba034c83554ed90d64744566917e815f02bc06d547d9b1e29229cdd47d151935be6b7939aa9d704a42c954e98262356aa73ca51029e435aa72d43f188a29348f690d6a9c753749428c4523c153862b486070c0a1a8494154df87ca15a430288290d421b942e091af00715376920884d23c1) (ReplayFast.packedGroup 6 0x3b3c06e8b631d3b30945064c91a9da51e2134c269004e197c9124269804e09a474e8ddd1a8a3cdc6488a6b19421ed40ff86ff0e52290a648c0271bba35145b180dd19213cde79b94c6a513281c4af89ee9e6f540c134854f221e4a9274ec02729da37746a2865f1d3a2d8c06e8f37183e2a1279bcb6301ba321c79b4e9daa1a3cdc74e82d714024e8c5b051dba1b2476c426426984d253b4a6542698bbe09a4530526fa97a29ba72dc81b1cb549ae8888c30a4a7182c8f9cc8b20bd4616006801123091ec63d89522a3870034008800f11fd4616007894ca2ef1ec452d51658502205279bc84925f23cda02dc72500b5423e7b0908e884f21b4213506b8ad241aa71dc0131c75447e179911ea2331a1488c40438116010a42ec85d1b05415e1e2905680a70bc40294f7989363de2619c3bb1865454e43891d11a8e45fa1d7d3f5075d021e045808682bf39040af405ba0ee016a752cf851d49368e6d18064a1fb053487e513b80be501a213c5cf084d3b5e2488ed69c770bbc71d512786a649aa464c0211191447e412937885170b9414550a78ac2470a800c0112001010e00e8042a11309648b2485d90ba4612832c06322a5415e02f913a80a709640294ddb8e5e376a7e1c2e51f853ff60088ffc8d5b1abc3564b6587e22d927fcc72527c92aae0318aaa8b2316449a24f798dbe4a727acc57524dd3b860ce8f58895f1ccc2574eb9802e449a70ec2171c393ac61aa94469c07017ca164d77a5122b52551caa307c931863708c609aa7158c88f4c3385c6429a461c42320ad21a610b8eb88f731b94701469390e650ba243c6411dc1113641192fe88270d4c9294387870e4c3215cc18b262109ce2269064845b0a2484440b9811602342094087834e1a4ca82403f8cce069c34c402791865484043947b007e15a488b868928d220ec10894e10c1e216c42b80b9004e286c50c88dd08da0ba456440279186021c888952128f600fc2b48689222e51a410894e1159a216c42b80b9004e0ae430785cd045a09ca15cd4f114f908b6a70860f28d220ec1168a4922ee11b44128ac8845b1ed413085df0d961c7c59892a5198a4f7c7c2846d0a6a2c1465d8487096e1fc4335822d10d109ce52b8a2f13a6162c5f940279186021ca90947b007e0844a3485cd2222289c52e802713bd08462b48418804f29342368a3b07b22a2484b86cb130224fca708a110c1e2b3416b83410af20984582895f004d02e62b486e307ca13648d18d6d0c8e02e201fd52123e608445118a5914fa299c8ff8a49057214d42a7873308da0d8c01f4211aa42230c04394b905720d8c10891f329721ed4139872929824b1c365846d197a4c12139c7b51406431c84b8272857354844618087222247cc41587b905722ec652c8a6723fe28342a7930a8f73230c043835704210ae63da8df123ba0ae449589a912da28c45328a0717864f2416b8d751d2a1b2c1cf83a11866208215cc7b52a5e0ae44e78ff914010ae6a98854f1ef21ed43328ecf20de189c72085a1046212442479481035e3dfc07086cb0e3e208416e8eb1111e0ae43dc889d04ea103a043c08717621734a344bb19186354c436886f2a4235dc95f8bb126ef29f45448a872a4629225d8d4c5257e2ec45348a652a46290a5d8d4c524a248342a793770e3e1df45d893929aef35dc5118a5914ce28342a7951985ae53d661888209aef230ca908d5310de21b484b8d76a9870d5c2eb88449ff343ec0738ecf14692b6e8d78606810f021c7fc8adaa92b116c3734adb810e2b6c1ab82e320d6181c3028829235e116c37381e306192b6e4618d5310da2b6ca61547da61628329e4ca3114ca281c4ea8341186939569138a6b13be47f472a4adb9aa65484461886f10da47e456d9494953713e43d440879186354c436886f2a423edc307885b010e0d8c9e48b47153653d451153c986c6216c56682e3108a0c2418581fb1b6b047c84d4a9b9862494454d8a67275e283254dc36315362b6e38f8d7695372a2452e9227151e544c58d40879aa6230c42d8acd0c1e21b44379521010e36d495f9525257e37c454d8adb279251f454353c9aa6a4f24a958a38a79330c41309519279154d653f952b9b1e4a92a8cc1af0d3e14d495253c99396243c4a889dd05ae431c3be8af50e3e2084a8c86f295b74afc52c8a5b0e3e1df49e44a9b98622a0449f89bd1512297451d89df151e28440d782d706823a8c0158699062e0fb43348ada810f216c323860f10da21bc415953529864afca958087153554d61ab82e320d620a41858ca301b5021e6f8952f14ce24ac4d4896d178629a45188a0713aa2344662877d1cb20b5c1a0820b0632038c06f820d010e14342208aaeaa5f54bca99ca352a633d5c505552f8a9e19947678c631c821a642d082310a5a52040d7952d99022802a40c9db13961c7ca4088d09537295c5298a2f1536274aa95ca811476277c8fe8cbeaa4b2884a928a26aa5328d451c9527aa4628b26a9c8c31f6e51ec978952711863edc6a9883f108215a41b185d6aa4f230c322860f2a4253e47d788610ef648fc5da808708da4a92a7aca270e3e53d2a92ca251432548e3be8ec0aa4353b44614ed39da62062a61ca21143a484ca61551f88da2862a8ec8bd027935e66bc8a52aa372a3452892870e5e27f2a81ca35165e29f2a80c72f1979)) (q (ReplayFast.packedGroup 6 0x4bfe10f882b04d20b948688ca3077a2b740a2933525da07f414386950c1e208c64d933ca5db28bc52e92e394b64b3ea7989eca58f53cc4f952bd8a9e168437991ed0e3e47563998a48a1a320ac13482e521a220ac13483bd043e0b9456e8145266a07f414386950bf234026fbca7d29e22a0256ec2e505160e64031805f11be151210fc82b04d2087c56e8ddf85ca1b9412c8b3d23aa1f34007814b073250f48494add843e53b4415826905ca377c56e92a71bba087c415826905ca53b46ef882308322b746fb8ac5254e0534201800d1aee3f141ca85150c1e08b4167839d102a204ca6b88391e43326c4bb4df7a54e0b946ce819d1e420e7469780bf1bee42ea953c14d104634ec94f860ca3af0fec07e8b629bbf20ac13482e51bbe43462b888289bf72a344fe90c7142937de3078c5d29ad377e4158269043e0b94a768adc967b1f3c12b91d495bb1f8c6b38dd300f601e456e421f905609a4172821f10461b8c37288352226220c9a992df029a2cf48b893511b4618946ef8df71a7633dc6ee8d9d080537de0a682e521260c0c26880bd1bee18326efcc9b238d368e46f81fd050a31fa41ac2e5077a20d4a25834f007601ec03c803921a120d656686950f3a368a10fc82b04d20b9441a8259120e220c6ef81ef167a087c15482ab0f4d377e4158269106a241c441825903f62cf4a1d91070ef6529c27c8af71bbe18240a590391a1e0e744279350920f096400982e5077a42841cc8145156e4cd4956943a906b20ac13482e525124a74953883506120c3c1b191af073233dc1288257080637ec04080791dc21f7c06791d700c920d684983b909a237ec9a98571029a2b9c306890710694a9e415826905ca07f446f8287050a4ab41c9529f89a2424a573c7ad294e2b9a6fdc4d90ade33ec3d694a70a060f9478e8dfb0d1933ee2b784d919f64a7c97592a720e94a761729289077a4a74823830906c646bc4148d6716e615c4905807908054a7617281fd050e4ab41a752899e6a359c01d94baa4df2a3499c94d4a4d71dfc3959372a4a717ec1cb50418e5241028f3cfc504b942c629a90b0a1c70bac19950b1996a1fc236ac48f0da941f6075888ea03f189c0d5c1ab0d313d0e0d3869c9e6f217c96788609e0313642f84e9d901a529a734c86b210619143239167170a21826f6ca7f0f7e437c5234dd389ae1f346b38af700f9021e04386989acf1b8c8714c9189ae4ffca364aff94a62964a578a410e4650ca56ed05b001a332c8c28011001e3ee48cd80851172305a4dac4d904b201e218fc0270cfa19ec4da94f906c221ec32f831f20022b7452c8a67151a2834544854f0f12320442789db073a070c21e829f086d2b76a7c943f0ab251042a786ad8d9630922acd2e314290c7e013867d0cf626d41b0887b063e29645338ccb0a9e1ab46188afe863f009c33e867b136a156418f49b586c221ec7cc82e3235a0ccc354901f06711566013867b29f20d8443d867d0bbe1564537919b14861c8c73486ad85961f3c356843d23024fac5d04559804e197c2ac4937a30210f22acc6cb19210c7e1b0887b230a0b2c18f8f99235a1aa421d431f9482294c32f831e86571754858431f940a122439186cb124e26946128f4d0ab22da456e85a6857f009c32f9225057e29645338a370a9e0c7c546863b10da359c88a951914190c7e52c802714ce153c33e867b199626d449b897916c24364307862d0c5e1dec3c487830f2a2fbc5448a8710ee504c9cb807b295202646608afe857f009c32f832b063e53b431d886d10be44543bd8c31257e359c648896d146229ac5348a070e3e357416b8b1b26fe2c0c6ba82bf1191359e436863b10c63ebc5719115004e19f41ab8f9f20d6494a18fc31f146229bc86c943f0f0621dc53494a925110c7e365832b0a9e009c33d867d0cbe359c6e98c9d14a24b841ab90010746482418f82a91e862c326e9d46f184a311450a4d678656009c32f85df10ee32441ab92f11f3e1c74a54899303e24af458294228657294c19594ed14ba359c662432ba8e2510443b94a924b909a6134832a863f0b8c19a8f17296a482c6e9426984d20c7c40d881d24d637b452c92ed00ba2a326f6c2690d960c7e013831f14b2299c2a794f915fe4e6c17194f9151a296443c8b2316421c7452485d708da415c1ac8f030d1a3cdc5434aff9d3a288a18fc0270cbe4894a7c831f1bda2bfc5428a97029e307c06e8b0d03fe1bfc39589fc95ff53e457f4ded863e53e4a1f8027063e197ca698c918a9e2fa46128a02863f52e443c94f9004e197c18f8c910d1a3c045918b210e3a175c82b8f371bda49ba780c02719221a342918515063e21e4a7c907d14ca29bc78090bd101d41f618f854f29663094a104c91863e21e4a7c8361004e06740cd819116c610dc1ce8c9114de4be44284c91a762153c7f991e6863f21e40138c910d1a0c7c5918b210e3a175c83e90571e6f1064411946c863f009c32f930124aa281416b8a5313da0e14392831f0b3e1c02648ca5714a606740cd8b6313da290439793b284d3009c32f826910363cdc4bc8a7d14b224dc4da8a67144628dc6488a891bba351476785a120de41b406e844716c6283407689f522be25bc447839f11393c3e3688cc1111e2fbc460839f1e1d3cde3658269804e09a453e8a5914ce288c2a78ddd1a8a) (ReplayFast.packedGroup 6 0x10c73485cd06c6211438e8f212a364d7c6048a37253a2802604cc0914fa44e45434c09a766439c6fb86251a621e0c4fb833f04123024a6a53b3949252c44f590c714053c8617285691662359c6e9897701964e2a197c56905ca0cbc1ab8993267a237c8d78f20a68b1cbc699531b81ea16f291fc1031d754106428884f0f06518a794c569250618326e9c2e51ace15a43448829254e374c03d8079202d37de5018e0b1a612cc61788f28864f27448a789dc858715a42dc85bb0d4248fa021d3451bee4ecc19380270cbe4ffc8fb87b527ca2e54952871f1f0a2cc474a86cb0a6a410465d846d160a09bc25b869d0522189c1108043058547de53e8a37263647da9ffd497144d4f961c28b94a793279c86389fea767028c9d8c747168f0d8c5a353178632340c98b539396de29229bcca2f13a60d045025373a45628e29a8c3e11c294d160518327004e1a14341930d262316c48d0d1a116194c361ab92578e8e21128eaca192086279a8d0cb9316c5084610880a2a1ab425c8ea8a8895cf0b1c943862524ad0c9e1938ae70f612c5630690d50c0d1ec6a7192bf26ed0c9e57392bf26ee0c9c9868df7176a4c2c86391a113f21ec44f5432795ce028c2b49429064e4afc9bb85cd05d633c45da92ed162a4c2c32f86830b6248ac5f881ff06764b341fc909da75a1b9a58acbb5014615a495f937718624c2c84e80dd1629427695f909d24a72a044f98a4714fe11b47dd509da342427452689df13f206bc1a58041023146865478a4b208627da84ec77d0f6235744f543298c0a1494322854a864f2b9c0518569268a0c9c1948685020a16f423e92bf213a28dc3ecd351150d0ca62b485bb24a633bc082860d0c0e020486a4327a68a2b9c3ec80a306520c9a1c4ca3717e228e2194d2bf014644641fc86830cbe15a467882eb18621d1c9858efd107e21142de9311065248ac8d08865077e0b4c15781ed071146863bd8859234148ae53f8a8f14962dbc4ee43278ad233c491584571bf207b42b485bb05d61d1c76f883f108a216c1938392a2331a0c342800f22314d4654489f50efa35729a2c74724294c369868a0ea6232b342fa885b04920e62986ca0d141628443d88a02a61754a451d5305941e1df450852ffa96e2a2292bccbb24ae292295eca37253b27a46998a38a4df283c5008a1126e627924cbc99710ca13348b352538ad216e42dd8453247f33bc3064ae7814615a417286891052359c41a935327fa05349538b5f0d0a47bc006903904ae31fc84983b909a22b9c3ba51ef87f20fec8004edf8ad216e435086049bdb140c23d4d05a89a3cda628cb93066d2fce01c803b066d212e2b482f105e637e426c884b156e215c7e3484ba72e509c66b432f8b9a15a476f80fb065e1a0c77e85bc84d314d45f9422ba4a64ae210fc43b086a05cc0e340a3843e299c52980a3105609a41158ae914de212c6dc8ddf1b46253c46f81fd0f362afa425c84b14d108ae10f8a6514ce028c535943f0456290a5e1c8df0725087e0518361105609a417283b1061602fc5e18ae9043e314452c421f814620ac13482e5076236e410f89ed11be1b2c1c983ef1a0a281210fc21f0d9637b441582690a9e028c6dc8bc31bbe07f45d98a4700c653328b8c6cb0e4652fa68ac879164534167ea8a40843f2f0c0518ae9043e199464e87e31342248c60b4bc381460d84415826905ca0ec418580bf29f22f0c96f8c51a67231725e1c0a329f24b7c8898361105609a417283b1061602fc62880a329f24b7c54b871f1a091b4e26b924f0c15087e2a791ee8147028c5338a53043e29a43698a6f10971e0c68a46d38146299c10f8a69105609a4a768a6b17864d843be83bd0da60b941ab8c930611087e0518a3114ce294c4b689a9125620ac134821f25f229bca1f86cb1096281c4f787251c0a0cfc104901d1826336c40f90d1920e227268acd311485241e410857908ce3bba425c82b04d2377c172928905c3208c20c421fa9da0b8494e86e3043d0b86a7686e5120d087e4a785711069028e415826905ca087c42594ed0146296452d8a6113da1c949af83571781028e42594ed0fc6087c051951b1a2a0b845434d15aa36439c312884d0f0624ec4dc8c168147212ca76821f0a9e30c4415826905ca0da41ab926f06ae0c4c2ef80a314fe2a144f9872517810b8699c8abc814743442a78c311a2a153c4a3920113122a4c92d8b1b1d9e16843ab80a3091e075c17050d1a1a229fc3c18a84a1a3153c6188d150a9e28fc4a39201138a2a4c92d8ed716361e1c3c28ecf0b4241b4051848f113a2fbc45188eb03ae2fea68ac62529a9301651c94911a290e2612e83892416182ca4a882895bb0b6c447484b843e2b7488992df24824afc61d8a3f10962a5a56ecadd105609a417283bd180a004c3238acd03f64cd2602cadd105609a41de8c051bee199410f923f002630c417286950ef6355c99a81f12579301656e882b04d20ef410f87d905ca0d5c6e583090a9a07ec0ef81dd159a441c8508399161a1a5427c92cd0bfe037427f8c050a492b7610f882b04d22b74920911311064b7c8688c3b26a143461728357213625dc8b890ab18d6237c790c30707312b7610f882b04d20b941de90d119462b740a2933503fa0a1c34a860f25da4bfc7908df725da153c1b191f928424afc863910f13d5)))) (q (q (q (ReplayFast.packedGroup 6 0x512c373896310461b9419d496399d64ab2373d0a52896343c3ff833a883f010c05181ed10f62b541f2935305e21b9c1f983f12002135c3048af70706145c36181c3083e22368d7830a8f6350fc53346e795aa0f949a983b11a1d116e4ed8c4513bd0f06852917a83db0f0402180a325be07b422d92412766435492f445b8646116c41188270ade15c49a982590dce40e420187792112180c56246e78ae215bc4118de91a1e180c1ce8ba326b1116e1918b3106760bcc56a88290c1e325c69d433ba6a61b8c26c83e50c7211ec4c1896b291612920f6c04312c6223402180a324820c8c1e08cf103da0fe41ab9209109a0e743078dcb0c0a2d0437341ed99e22234a14804301460bac191845b26a607b40f4839b06761ec4871445ba482116c5938604911b010c0518ae911192cbe9708a3695d3010c4b1c35720d61d1c861488d85d6359c5989353029a4fec30684d723dd1f7e63e8a2c8f630d746354493904e124c9669288892737a401c8962883b490442643c18086028c0a5832307823794904884d073a183c56a935d0c0e4f1c266882700c201e41cc81df26690f06040807f0fbe010c051814f04220f04a4e8639214a2cc41289353212631fa1e0c14f02962b5491b86071dc226d4413908907310c8e546909706450c9e2ac8a0c864722345464211829e052c9fd8de900f1053e03f80811e01028e436863b18ae3cdc60783c122ce13fc57186c30d7a4d742ea81c48087053c051841d0086177c108887915d238e43d88b1d0e3a124c19183272672518c312938c864f507c6fb83272846453c5128fe513ed239e4bb88291946464a3d8c0430422028c43c841d004e1a143419311164108460a7804329f21ec20a7c0430146107401386850d0615a4108814f10f238e41b086891a8216bc38088e7104a0ba403d84d912d637b497548e79ace25dc3e782cb00f6033c69f8e091dca0a9421d4701a23641e477b90711fca332a249ca8d2a1e28aa0a7c04322220844051841d004e197c2b4859d25be444c1b08689165e20a436490d512ee02fc0a78625273621444269233074e0e943128559184a154c588858127be4bf4277889b17de239c743820b1aea1c043e38e350925053e54689fd142a053c9014b2f904a0ba45979352843f0b2c1fa821e965f136467d8e9d26662b9e030805f0f59125ea578a58883b010c59791c9083a125c32f8ae710f2028c2b482e507620d845b288291b964272573d0d524f64a1c6a18ae70645314649d897d1372229a24bc04318a247240518b2f29c2203420e85692852125c178882903c636e26b5c39d2081125e43c8e390ad223ec6e98829092e0fcc1f8930e892f15a447d88792076405408294150b82183424b8387274d31468e4841d0f6123ee01e80390b8110768e48b2f0086028c2b48d6b18a210747608b31129a238c47f88fb08da36e480bc1f11df53b06342868327fa0fc40064c51814615a47608b3118a13b062b4901698a3028c62884d10f323ca4603803c9ad7472402180a30ad24b7c6b586830d0a2cc47604d6ba392028c2b48b311ad53146051856918a253828e4cb2f0146010c4378e3910ba0fcc2b49111285204141f88ae921aa472423e85c10d064eb400790791dee332c6998900a393010c57490d52222435e95f937721ae2ccc5254ec1a22640041f8825727fa4d4c37184d9157e1de43bd87af18762a5c7608a50a077020403f814b00f217c412e84f7277135ae051856920ea2cbc02194e11d3a35ac9a99017a7fa05341f983f116be405a6b5cdd32561314632e81450c1a505426c8038965f010c1f7885d05d60d6c0518e6d21c636f42b48cf103d22fcc10d8d67053a0a8c1cd8d6b087621e43d8485d90de2174607432f81f60d746288e6c80870cbc013865f0086028ca76903b008e4a94a3c91c9165e4de4a0551c98b9a0d8ca558e8f24ba1894a2c846d034247242c04e8f9d1e2882597d4ab165e285c51a8a01139e27a41a294a4965f52ac597862524b6510a597cb2f1441496e0d794589dff295c4e98a611dfe286a8a4ca8d0d96545a81dc04329da028c19780270d0a1a0c1ab8211186240ec4c981f1234216c4422871d28c2517ca04503b8b9a3ac2604d3c914452dfe2b482e510522cc401e814d254e1a148a4800d017a0c0c562d4350731107637184d9275a1f3c81d432f808639a45628c0901460cbc2b482e510521b245bf925b0cbe10745179515146d107620e93b2a4b7028c2b49429065e0b944148e6929c20b0c4068dd30dce078c0f68bdb220e20ec41e850509fa3c8640c880f05420b3a6e9c45b08ae3ca220ec41d1ba6296452d89ed268a281220eca7d13e61cbc20e4dd38c4a501c34c81af2922276c9a289ca96ff2a344fe8a5124b6540450a4ac59812028c197856905ca20a436480431cd22cc46b38dd30cbe1a0c3428f21158a295c51789d3140a4de48c2894d035e0f7c12b8b7f18fd2b169db8a37145a25245628c6ea76f4edca098a7d13b64ce465f54139b8e504c4ba89b113b227cc48680410e5e11b404c8efb282e3b546ed8114a827371c3129407282608246098fd3103e38d42bc5413927a41e4562cd31158a095c3bd8c7f253e1dd2a03ccbf13914ede52393b7253b32fc4e84f219bf624c482d87af04ae31fc849879909a21dd2604c0a3065e15a417288290d92) (ReplayFast.packedGroup 6 0x2f7c12e4ae1a7f615a410880090837004400788fa8653009c23d8ceb0ad219148b3841b093a17046328b410651106e322856908361b746728b4088372b343228569045633c46b68ce505e2447c57091bb083633ea675c56915aa181c5708b418dbe1b8447d4ae1905233c417891bb250511ee0138ae108f6209436f86e100fa05349fd8ad51f8a2b3223dcae1004e33ac3078e0d29ba0ca60138e0d010602043228acd08f61ffc41482f105e6447ca45849916820ca2706cda904563a72675cae1004e33ac70691e11ad62b2a760ccaf149538361de8aca99d72b543ea83e51c2e01f2570c02715c24fec59e8ae119d63a743078e0d29b9387e40d8c149c1b4fec0138211001200446fb4d738e2e1c4c15587dc99d733ac24f84531c1933ae2a48ae11c3e1e949fd9363004e447c9ba847710522ea43ee8d7319d611340a286030726141ca844e1fa7f6009c10883e51bed382670b87d7001d37de24f92f50fae46148e18fb92336416c6e9c62519492b860138ae11a771b7469b864519ca2cf269bc02715aa2cf2570cae10c8a459c5654cfb959a1ffc115845d0bf62b7c651c7dd2055301e52e87b314b52f0e69b8a4a95c3009c5708ad51a02209c2b7849f26ea2ea43ee8ceb21412ea638d92f503ca4e0a115c64522ce2b343238ab704a208aa570cae1104e47643ce84d110ca4e1c3044ae190524f74570879f10c92cf637086df0636006448693a511fd2bfe55b8cd691cf1c5c7e787129067147428c87128a431c542908716900b018c31c917a804f010c0f68679004e15a487582e51052115c0218679004e0b942b490eb0b923b7c35086390c7a42943069093029a4cd40fd803c8a8b116c4f144a5a07234ec2014339952e28fc4fe94f315250c7e518939d14010afe1798ba883db010c0f68027057e197c18f922483db010c0f68877094a0b946dc83b106c20c2c2a283ef06721eae8d786e791be0e6219cc047067115161d88ab5086e070c8d7442f90ee0b3485286c3085e2102252c1ed0086421443b854500fe0b9447384a50f9e0a9c15683932126150c31c8cfb0cbe1b9c38e8bc28dcf21dc42386e6894b010c0f6887711ce151484284a5053e0a943d5871d10662cf42a188052126441c95d81f118624ecc5828afe967b07b402190850a8a21dc47384a5054a0a7c3d588330e3a46cc3bd93b324be2bfa4b1d093070608b427c860890672cf46ef93eb0dc6424c63f807a8f572e844089093220e31fc02f8ca2894b020c25280431596424c2a189630cbe20cc38e87ab178749dc9d98aff08da4d847818e1e9067010c56590930a8621dc423883295970b9467b8393028a053446f93349067020c252804310ee205c407829b10661b9e37393b315fe2ecc2368f031e451eae12b93eb106611eca2e814d0f5520ce3cc8d3f08f6051441987aa936b0e74914496380fe21dc67d90a504920b2440a82af045a35fc1c982eb04391f86358883e8f57385c4b5807a8a8b07b4021908510ee258c3d582e511ce26d43fe87e108064fec67d86390c7a424c5e185448fc31fd409487fd0102374c25287e1031e377c9f5896b1222424c03c944b214926d602181ed10ee239c4b187ab0e3a2b2c2a18541100a26d4201800d0022003c8cd91c319964fb48748900936b424c172814b136a0e6431e90a511be0944672933495970b948428877180e2b2c20193fb1bee33ec40a86390c7a4294651c2870a892b2e172887701022b2c0c789110d8a18e431e90a50baa20f4672854503f64922565c14b05ca37dc67b8fc5073620541dd90a515964d72603cddf27d6328c84993ed102a301c20182cf289601e2473c2e500863e7ca54835720d6264c67881e311cd26d60a58ad526ba4f1c30389b510461dca6d6c783270933ee67d85d50d79328e89d8d3e92c7197c33d867d12c51eae0f68043210a21dc9788ca3080602040a587ab0fc2053c6ef84771dc201e49f090a52126512a3d5c2e5234e150c849839921e609f485293bd0f55328e02181ed10ee211c97882e5210a4fec6fb8e091ba6328c2a08dad0f9a33ec7ec90a501b62aaa704c2e51742204484993ed0f563f6414393349bef0b3c13b82810725374e04082110fc1363685292449ae733ac86286069a87150c35893c69a770a7c40b4cfb8d864f5c0e2860702e63632675cad504a60924922807a9947466c8e19185199641e47ef907092c746148cd91c3193a332a373ca6f151a2944549941d13f907b602181ed057e0c7ca7c8a23144e3114515432b86ca070c195441f82e210f219cc87b06ca5322191c87b1f320fbc1ad86a90876438c14e833883db010c0f6867d0cf6107c30785f50c7640041918851073a0b94562441f808607b432f841f12c6328c96f832723ea1ec42a786e6994707b432f8963083e010c4368ca324a24e449aa8d8f1486280c76289d099471754574c747107d258e0f6865f083e010c24992df06461ec42a783270dcf320422d83630baa495a20fc1ed0cbe0bac20f86e70f620c8c1ab90d51782387a373c04310da0ef4431441f85d6010c0f6867b1ace124c8f7841f1a5e1b946b9449390da341220fc04303da19f433d82eb19e23cd46b385ff092507b602180a325be0c8c0f690d51862490420f8be51491107e95f94e4867750c450341ed83da010c051841f0646183c31c90a522d2)) (q (ReplayFast.packedGroup 6 0xb24194874510ee1f442a08833102e203c14190a50d861af430485d5085e4f5a194c027039a0b2419480a30782005c47f87ff08ee1e942fc853d1b72077c0fd91068bf30bc431c90a50bf245a45cb47ff91fe0f041788017004e073416483290106020405184770f4a1ffc29e90931596100c67283570c120c2418581fb0fb514f6264853c8fff0bc485285f9049a1ffc1cc8403050a08549bd48ff9ad60f023f0c49d21d50f0601382c9249e073419480a307821e940948ab1223e20a21e0c0270592493c041852119e20862194c9a709ae1f54a43924f214a1812164c1cd004e0ca43a2887707820b2400b82f117aa003c0a58b150ad220fc6a1849f0e2e07941cc839b031e1b0c31c90928593073401383290e8a0f0469d82bb1d8a363470682c90be2114c47f42c990ee1d1416487e1178d23fe01383290e8a34ec38987170fa623ee41482eb03cd0f063a287cb1d2219741e08d8d0ad2127a32ec2510f361dca194c1cd004e0ca432e801711f615a447f887b093e261c5b2800e930f0bc400b801300fe0fcc3ee8ba891ff23ec2b4865d05e2005c1948027093e261c47f924300fe052c3ee9369073123fe17881dd03be23fc38d4987873a0734051832912c74904427833891ff328c1c948fb9ad61972402cc771d81197619489bf004d0ebe52687b314950ca601383290026005c9088569093e0ebc00787d725e90ebe01381cd0652197490880a3075e09641788e9c8cbb009c0e680a306520ebc12c82f119d6052c1cc8963280a424a245c49f0e250ebe1088e08865307340518369004e0ca438e8d010ade15c42b48987003224c404288b9129a253c47188ff0f5e1e24652862f0c5a213c6ae8ed920310e2e1ce8aca8653073405180271a7620141948ceb27f63b1426c80110fae260a194c0271a76053c9c08078839b009c1c58e69039a208c37086dd1dca053456a82bb0c1a203404184c90cb90aee0a688fb15a90736013838b0e8a0ca46328bd5039a0204290821503ba36e420141cd9bee009c1c5874518ca005c734832907a633ac96683f3029634042a68569093e0bc40e6874506d21c5c0f28399073a424c270904124022a145378947138a26245308a1513fa28fc60f906d0b420cfc20580ed056a0aec1d78bef09162b026fbcc6505e20e2c73480270e8a1f2c74882590f7211f43b981450ef60e64680839d0a9a15a46fb884d1e0137de97c884f24021682632c027071611ee3a28d3b1a010e2e013838b010611ec41186df0dc21b7403e814d15aa183427b8c65101a197632e825d02f631fa632c38b08f6208c01386e10dbe01f40a6860d0a32147456a84f70dba2094041808106522b348b38c7f1b2a09e46c1840309a6145e383912089a71c64192830888f70e2c01384d3002e0bc423d8c651bee269c23b87a515c236e40fd81dd03be0e6488386030bf2145a4d3c4d7134d37de2698d6b85e247ec0134d378d9a1ecc3aa4c6588f6134c1c5808301020ca4013840319ca269c92092ed23c2213499b94630c4a4b1c51a49a78faa2bda23dc4d305e220a44d3847b0bf231924d3c32909a6009c1788829134e35b41c580830102100c10a85210e3a339469b838f070617e40f7886310ca07c441c877b066e037437986cd29ed34de632860899cb147428c8c6098cb0bc43228acd22ce2e5e126839889a70ca41c5924f168220a4269807c8717009c1c588230dba319469b814d11f751d4672438b8716009c19488fb05e2005c0098b97194647846808569093e4bd438d814b03ca35ac1cc4b97804e2e5c47d82f1002e004c1c5832904b234042b48df71d3b052c1cc90890e1607bc142896328012e5e19488fb002e009c6808569172e009c675814b05e209641cc929f246e08b43bb48fb804e23ec4dfcd010ade15c49ba48fb871623ec2b785710ad201e44df48fb804e0e2c1948f23029605341c788fb07ca3a7455f4f23804e0e2c194860d0c0e13dc26c8e9d0cba48ec0bc90fd00f223ee47d8df69a7715bc2b88ec499d7239c5c98aef0e290e2e0138d3b0652009c5a0838b002e0bc48fd8d6d134e328c24f92f50e36052c0f283bd0731328e15687dc972f127c6b94aff8f6639624d3c2f122664b5412c88650732051455b438b9682269c1c588270ade482c01c9375007601e48888d05080620e419b438b968220a4678838d0c0e1834323838b26ea114c65182ad05521c6a1c5c38b22222bfc89a807920712d062b89380934f3b142b788291c1a0e34323860d15fe114c6b94329804e0ca43a28e6927f6269c2b48b41172e484467549a7865239a49fd80270e8a3b944d387d10a421c4c24c807d05e2385c6bf839d08fa20a4781c54d20823c0690085a114dd3b9636f86e1063624344a691391261269e013874519d6005c1788bd5001e052c1cd81e5134d3b7e08481cb033d33ae73493fb004e1d14762856f1c1a33ac22985f10c1a1f4c0a287150cba0a7428284fd10253b1601d803d0e2d383630286070296239c67dc453007933ae01387450e2e4d8c01d4bc394fe2f0c5474ab189322ac2632cb3d004d145e28385170a261c6a570cd6b23c126fe2b78df7004d11ee4378c0e8653009c23d856919d60ca49fd8e9d20ea2d045708da9137d2b86013847b0ad20ca49fd8b4120ea33ac74e8ae1137f26fc40693752376117427b865d0e4e) (ReplayFast.packedGroup 6 0x2b4c5185035aa662992816c14b1629406e40694a723453a3e7478a7ca0070b9c6b643d594160f5418c441b801a106a800cf612556423a7efc1e504313d5e50782d714490a6644e8bef111e3d5c07682989ddf1b844bb485582c2153c715885508ce224c44e88b51dde0c6456980ed01893f2e13c825c9ef308344684bc385c603dc5e14919806a00c448c896c9eaf229456080ed1db93cde5508a249e473a7451c4f03835e2742780c731152a2f4639b8a4c8e631cc45e84ec188da293a559cab314ad0f565108a0b07aa28d274ecd8f14592a866c78a188ccf199c80d434386862a821bac39f0816098c1ba4e69873e226a706c837231138263668c249bef39945104def8b1629726c6ca7d14ae291c6bbcc9d14c935ae9298a569a87295c62e8a648a3314643064d05845a454228cc51908a62c52675d3f31f5e454266ac4ed09ce1a5a645c6cd152531fe36f86e100f531965288b6b14dd316e86f8a6498af30044104c1f903e0de25e1c35506692ea6023812696ef035c1884b65950e29a45258fd513ed2d06645905f291e37ba59ecfcb10c52b8e36f86e100f12b8636f8ab100212b7e548878315312b2e39b873913d526fe89884dd162a018485449a785ca10241dc82790731265e2298dcc930f1b7c414496385da47ea47fc60f157923f63658fd491f3174c2b190ad01ae0d8c47c85d306c62a94094884491f7282c7ab8a2090bb3d6c3ba8f5b216e1de2425cbfd151e33545088fd513f1205e85b8128822f02fc08b47ff9faa122440d8d508e1f1f54a4246a5893e239a2ffc86d107d17d650c8a270e82279a269c83308a6239a252cded025110be8c98976863f0c7c51743c18fae1de21c5c03d007601ec76287190dba1f721beca3f14a22a145b789e2865728bc5208b6f13a50c8ea2281c8857f295c1be8a5c854f009c05183c10dbe1b8436e82a70296067429e42a7804e0a9c3a282bf1a2a0c8c15f82a71cd2009c3a283c10dba1b8436f882501460cac341838b001a0fe4885438b8dc21b7c8ca803b16190cae3468ddd1bb21454291814d1aee0ca440682cf206a08b44094323857e009c153874510ee4bc215fc027054e1d1458e82bf054e39a4013874507821b7437088251046028c772814d0c02020c3e98ddd158a0c8c38c8b930be90c8e2db85af09a50afe01382a70e8a2c7401380a3054e1d1416488770cf61294191800d057e0a6c5e34323854e009c051874507820b2443b84a51cd21b8436f831b12621e0c1c5884e854f0c8c153802707821b7441280a306561a0c59e814d001a0fc4562885d15c10cae0138323054e0f0436e86e10dbe028c6ee8dd91aee183ca6e8bb9076e365463f4323854e009c1e086e10146197c33c867b0646011c195842f0dc21b7c8e088fd129d0a9e15385ff0d4a0f04013851716791aae4ec89d1274a2772352c027078217fc59e814d0dba1b844128601158a0e7401383c10dba0ef44b1460188060ca22ffc0a30cf6009c153871d078220942fc814d001a2b1401383c10dba0e744b1886d0c76459c57190ba8bf31b8436f831b226e00649ca8948854f009c1e086e10dbe209441180a30bf20a9c387851f007a456c346814d0b6e16bc56284d3817a0c0c42242a78bf2009c1e086dd0dc21b7c41280a3054e020c291807d0e3205346bb832908060c946d188411106216c26945f9804e0f0436e86e10dbe028c33c867b093e0a9e1538b9319461c62153c2a722b61c6403d85f585460afa153d3ab054e0afc03d453d80fe01e4179832889272f54007447b82962ad21e0c1cd014634042ff88271b720ec437341cd8146009c0e687451cd208ac1e082f117aa003c33e8685029606746ce839b1bd20e740f2871708fa3c0c68043c1804e11ec0e64387947e0f7c50a422b8a3e148c38941cd8146009c0e68b410456005c17891fb1ada17fc2fc807f033a37a43ee849f175108ae013853d1682028c115856f0ad24dd42498dd88457009c29e8b41039a028c32f8cf1070e01fc33e86850296067403c822b0fba40ac23e845307823c72115c22b16ed0f063229167131608e41e0902d1786296a1e0ca6b244e16821c3c02710522d0405183c1070e124c682868d106e212a1c3c02701462d04414937524fa0e1c34691bb1ef22f7c2fa8adf072e2b3435291668beb2d042fa8601132e37b422e438790da18ec62b9167070e1a96266860a87833b141e088e710da18ec2298c57070e182a29ec1cd0146009c68088270ade15a42ff853d0bf201fc0ce839b1bd207943ee90028bf3003c129839b055a127c690453d9a0215a42b8856f039a028c013920b1a76376438e867d275200346378c5b20b63bdc00c87af1ffa31f21e0c68d2376239a194d1e707350a86150829d0e290b2635286ab107d0aee15182a70e290736051802701064df447d80830102209c92785ff042a4392051c027039a0b241948745163a21dc3a2883f0b92028c36e86e10dbe208c1e082bb093e0c6c01d89310e321ebc91143c190ee1d1404187d10a82469a194c1cd0146009c16486dd0dc21b7c4118329078201f4217cda31b710ca601382c90dba073405186e10dbe208c19483c185760c6c00c89311f4e488a194c1cd0146009c16486e10dbe208c040808300fa05349fd8ad50c1a100c28e85190a2e1c6419288410d662112164c1cd004e))) (q (q (ReplayFast.packedGroup 6 0x173c58e92f10146005c36f8d3908fa0bdc1538847167635446f883fd0592126422980150212210419e83050fa600449448131027e1fe41ce89a3266a273450e8a170c030b547c143059a7211f438a81ff23e90bde3a28b3b10ee4bc4420833d108e2c745e388770e8a211c59d92f1107e173c05180170dbe34e423e843f0ae6357c6a8925d05ee2914525861b15790bde236802b08d2472c317861b12e226b44f8927d022a1bda164c0a30e8a21dc97880170dbe34e424c845308fa211c59d80150212210419e883f0b9e2c7418082f7060a07f4a568287102220643e987cb05921ac435d801110ce18042f88d5f214635464f18a151aa229ba851cd5f24ba428c5318dc30b49428e30d9249157a292a5e3cbc70d9a283a5e3c81d178e1b34a494bc78d9a4e12300c3fd1be2067c09886011916482c82289a323dd18066f8860124162f1c822ca01214628525e3d1ef2266268e1d1903a8c0328bc5308a0514360e8c3fc40a38e8a21dc59d8b1d0692028c30086e1134518063a2887725e22c7459d883f0692028c3008841060a0bdc18088df1d220cf42e7884703fa34e403194ad050e1b2441194991032454c16486b10c0a357c5d08bc724ba494450c8a2b08da15e430d8a1e97430e641c981952071180638987190dc2086439e829d050e20421a4c49f231a020c8d340a38e8a21dc41f85cf25e22cec4238b1d1d22028c69c8823104a454c1a482a71abe2e843e887d3208a0ca4300819900f202f405f925d1d7e4a4693e925ea4bb28145298d79177e2952822d1af27ae0c3c92e822d209e065c3474ba18e32086414e82a905462e849d04349a2a61d1443b92f1014634e43648e9110820cf441f85cf1676211c58e8bc7208a0d24928cdf120760e8c50a9133a75e29ba822ca191436279c5158a250f0641125e3c7451d224a7c3a28b3b10ee20fc2e78e9125e22c742b9920b026234e441186c9184a494438c821901060a745e382c9162a357e6af913314a549463e887d324a228bc9cc8a60a4a3153c899919b0cfa2c52905c5730ff3356c94f4573940a283c4f28a03250e44aa051c7451d2221dc420833d107e173c9788b3b108e2c7400982e70dc21c4c38b87d11f9e07fc3fc92510ae619f4051920b1be337c496d520ba5224a0c905529f945622645125291a5064a1a944c67d0c121ad40cf52879c162852941ce2324960c722b9c74510ee20fc2e7801305ce2cec2b991faa4fb29ec3c18a74a4f7370c5314ebf92723afa93bc46d14a1497e52a89f114ea44ac522525d861e10241dc925aa4a3494418783cd1f5e496e2a18f20a4a30c0c7ecc0db02f2219a3fcc74510ee210419e883f0b9e4bc459d8847163a1dec3fc8fd9210a53b45c28651036e1b0c32f9251140a294c4e98d5f190149469288e63141e27948958a02a4a328644f38a2522571b34822c46d0e761bc27ecc77b05ce004c7ec9335073a213c4f18a1522564114537524f9486492623691caa48728241ef8a32a34f1f448d34d5fa266357a91dc9d514ca32fc5185225947e186c517520b9402285486c89fea3eb398c8f7c9cd143a484c6a84db79a06285a55dcb6113fd13b64a289d2836703dc0d980d3024d089641f887712822a145d68a0b108a0d8c4ec8a6501ce0d8451a83df13e626c44ba8933067a36dc3d787cb044a29fc3c186cd109a1d548af8ad320a622640b384ed08820b6c55d4db7907e21dc4228361175a282c1b1833d1b6d479e94885969b6f276453280e7146a0f7c6db42258f9629fc3c186cd1bce1bdc112831ca3b32c5c5d7808122592cf63258b3ca393282c3318a08918b15842de85b903362312463c8c7225946ce5138cc51445468e0cd912c9f53183c8454b9785e22e5a58bc5c50ac23ea457d48c78102066c5d78d96918b44b40828595002a194c23a42b38f162c5a135c8630f3e351a110c5cf0bfd06ae30b81aa836314d4797869d0306231c0d888c511361e3415987f280eb2c0c3f5807504d608847da5193904e15ac9e18308a313423453d8a850c2229821dfc86110be0efc6a350d3845a434a8c2d18523122a3c171835d0d22464c009801723463f7472580d7061a4f0c2148882a3471b94171859d0bbe2f9c4145195873a3f5a8c9d185152e1854171835d12ee02fc06b8c5d14b946168c9918516f5464e2ce917aa31316748bd8b7b05c60d74422871d17822a5c8c2c86f06ae0b8c3488047125a03745b1812d28fe0c8a8bdc5df0ba6293452e846d0c22472a6b4cd690af9455641984dc856b102c20682b52781453e412882708b944ee3c48d7ca26f141432b5131a26644c42bd51338aa2153c5315131a11a184453d511f83e233cc36486f48d8f217c27f86c6800f225406c8061000e3ebc41d830aa2170d84708510781b20d8c2e99155025d43f61e3886f10c143ce436886110be43963278fae883716ec07c841aa12b0b94185909501b2438e1438064979f2f3c3fb8864a18b17148458f5b26ad430ea4491a2a13b07fc38c47318e622f465e8882c848b09143ad47318e6220b2847cec114bd40ee50089cf05ae40ea6b7cd6f14b94226530871d2482322c5f28a509b771e6c6dd8810a027183c5b049018022003400789008f1f1e3c8095075873a090c1bb4cdf8102042476f819f00c205d466f4d6f9ade298282fd28f26694106229849ea077) (ReplayFast.packedGroup 6 0x12646e646018c02299246ac01b06ae30a43a28bad01462c748c488d50b9a25244a7c8230ade34ec10a8e569293462415382e306ae2eb499e811f066e2d8c4a48217032a10024a4d189054e0b8c1ab860f066e2d8c10b8d450c0d2356051801b06ae30a48c482a705c61d145d68b1d11aa227c2d886851c3a0cda46ac7450146183c00d835705c630a48c482a7163a23548358606921b25dc055842e913f0b8c1ab8ddd1a8a32845b18215296a00546e848139d22126c47846018c1e29bc30a8a63248a2b544a74229a4020bea112c66505f503264f18a85142a29ec8188a6e8037183c5fb8bc70e8a2c7400d8f6d067a0d8c064822513c627f451f8a15035e08a467680bf05432edc5284229835e0f7c53780e708220464114831c844b183c5fb801b019218ac3148615044a03247b68363067a1d1458e80a30aea0a842b185950b261804068881311e24e2c945859090271b7c6a846018ac60c8617391fa8543282453180a9146508963078bf700361d144a9832119da158406891fb1bf103263a28b1d01462f1c4f98a85044a254c67685612116034422f8df917aa291c7fa84750e76018c27d82cf10261f2c6f58a7e80371d1458e80a30c1e2fdc5e385d30b8a006c15082f5019228d450589d914ca1804663830f0b0a20a48fd86df1219032630a8cc70b8a174c06489cf140227a45188a33068a039c2b18db705ff0b9441491fb0dbe2522064c615198e174c6e380c913ca272c50491c10ac63dac68089fe819318a431585c50ba615d405489ef1dd2290c02081af1ed628741729321023502a61ef86651dce390417d89c912a227448af8ce71e9622745f788b3111e300406482db01da3b8c05442fb9b0a3e0a17ac9e313fa2a1451f8a1514de29440d7834100823062150cbf70b8a1d14051860f178e0a8400b86df0aca34e4225859905fe20a2150c60f0542208c36e86e103fa018c23a859901a224c46ec889f201d0a8672b873d03ba09fc1438d4d1a71006e5fb85c50e8a0a8441d801b060e0bec14289771dde1cf400b8e5680372fdc150883b12f60e742e285d30e8a2c74051860f178e0bd405f801b195a226418d4cad8e8a183c5fb82a1107625ec17a82fd0b0a20a21a4ca0913ae28cc1a08cac8037278c51f8a150682006a17ac30d238e209c17385991a72112c76242a1873a028c3a28b1d10820c0c17a834905423fd485b80171aa3112c69c42a18542018ca568ed286931d14420833d17ee171458e80a30c1e2f1c2cc90230a9a15947a783491d22354453f8899150935462e285d31aa218546564d5193c628546408a6e85433c8427d8ed321720a841674cad948a298c4eb8a3313e2370c4444bf78c1e00a45e3c86b22fd2c4681a8a2093470b5c6ac4109821200a4614833d0ae653b43a28b4701462c745888bc714ae29c42a889a2978f2f1c4e989d71a4627425e3c1af17ee0b266f8894512e224bc50489ad143e27c452282d70e7611b42bc8e2322be0fb474b8ec9040a3bb2014c74502122d1c0518b1d00522f1c8c48c8b014646243a28b1d05922c465178a330aa231ec51642c9814646243a28b471622274c4eb86630aa235f43bd878305922772588c745168e371c0519189035e2c448e48698962306bc5888bf7926a2952588c3df035e2c4466d884d0d321a7c788841109d62fdc33186690cd62fbc4b88cad13e1322e4f18a3f128a29ea5e3c0290e8a2c740518109168e254c2b482a711e251844e289471312278c4fe8a3f142a29845158c8b0682457c16b88211cc60fb47648205155a294493b852900821cec25b48f18e8a3a4436e8689178a00f2014c745163a028c0848b470fc627cc52b8a85178e0a9c4a0862d1416288416b89d9146a0d044d889751bee0fb41028a471566010439d84b3096e00a428588f0978f1d1458e80a3150a46244a049a394ae2acc2bc4941a4ce213455e877b14fe1b743e580090e2a3f7c3b94855909a1dec3c18a7f0593179c36e87cb1e3104260518109054e15cc8c482c914ca295c5598c74859304241538573014646246af82c90dcf38b452942c98e8a2c7408482a70146389c2b982c90dce21544a089ca90ab028c8c48d5f07be25044a8898d121e274c4f18dc718ea21542bd4941814646246af874506c6011c2d185a10d32037423e81a11d22049c05f92911d7e29843fccabd14b51b9e51f8a2f1462374c51642c982120a9c2b980a323121d1458e8e27021e0b2465f831e8ae70b944359083077a21845c2928f060b05bc37342c9814604241538d5f1c4e0c14532410981461d1458e82c902110c166408a0a859337c47ca8d5f29da0b2417bca650a9e295a164d2991abe177c909833b103e0b245178a5307460cfc2ad90d916c20ddc3c187950c56457c14783788593153ca2b410981461d1458e810906c630a4a2b82c913e6291c52b8ab31416288416b8a35067e26c44ba8933104215f46fb915f1a063b6c367809b040a223c077872c859319942d0847d1d2215cca308c8b184a28aa084c0a30e8a2c742eb8941044a515c084847d1d2215cc332922d1c124c22084c7651dfd028e8a9874510ee4bc405180170dbe34e422981090f961c5410c82bb0ef104263a28877107e173c420833d25e22cec4238b1d05ee0a9c2b9810924264a648ee92131be2153c81d8f7314d104263a28877107e)) (q (ReplayFast.packedGroup 6 0x2a142498a150ac2044460e87451eda254c1508594983b27f451f89e307be2a147968a969833147c1614111950a124c54685c50ac2546ca5582e516623754088893101a230062cb8bf78a0233b2088c5c50ac2424c59881111261254e54284930b8a21142b08bf712a6479a5fbc745054327f419e89e3017e028c58e8a85147e06bc1504bd589122e6e7e989fc89271a4417a40f581f203d4249803895c716dc0cd88e69593030c2bd41138c22154463d87e3176a18442a88ccf13a227ac33186990d2e06ac0d785330a5a28b41b08113140615ec05f8ac8846f0b8c1b08ca116860854486411392ca26844918345034a18442a885790af6119c0608113022a08dc11982bd056e3b0a564c2e308260c2c8ca8a50929300ec00d8357021125062e28363220e035c18d812b025e21bc6f948fb86c60b8c66c8e6d031e0c8a478ca5514f6462468448d59c3e31ea45fd1250e2d1d9e412909308121f6c1cc8ac50ece46f2443c6bd0d8a05d40e2483397de3e5c1ed82d9063a08147da48139dd6046a277c5511fae21342bc827502c613bc44988b5018a027c02e47298f6a138e39494d0863715842e9910711f2061485685010cb104f62e78f9082230b9400980d10ace04442cb85951bfa140402f8658815300ec1ab801b01461d1458e89410e8a2c7400d803b06ae212401480c9027a0d8c051831b01522f54370801705ca34042b08e5703ca122c040849f0e26325c5d0448b83ca0b942018d7f07360eec0a8431b8ace0c6c1a4c6dd1a010c6e424831b24fa213218dc663157a0d2434c40a98e8a2c74051801b00760d5c424802906c6032409e831b1a7246ec054431b8dbe0c6c44388da827b0b942b18d0123f621441ce8111157a0c6a088cda3198d032601d8357109200a4064856300361d1458e884d25861dec74886dd0f9623c42298770819300ec1ab8745163a0d8c19e801b0146499c06489cf16c22732064c0c90cc628cc5b08a1e8193212442892c3208a1b743e5871503fe398c34c81af142d00ee00d80a30e8a2c7461480c902224a8401d852f0cc628cc2718a1e8077122c4098745163a006c614803b0222028c06492a1168e544433586691066294493b8a93117e235451592cb1312271465b8579027a207c556824106ed23561ce8ac8917f006c01d82e3021121561d08e68827b22fc4f18a2b259626244a385df0182030c09e8579103e3b24121837e9067044424588130e8a2c7400d92c2902715a43a2881289c7006c5b0448b822230a405180c90e8a2c7400d803b25421994a2b4111819200ec6148f6d0036028c1538e27091604442718a8482230444426852f8cc629ea088c66324f9032601d87450036028c58e80c90222295c5178a53168e055665f89d28223032461487450036028c58e811102aa28d4532945109c7028c7b6801b09162af453f448b8e8a3a4436e85ab1a010d26a488a3882ab1d1458e80a3003630a401d80c902220554a2a82a7249d05563a28b1d0146006c61480c902222d1c0aa8581017e21441ce830b05ca0b9c17492c323763a420aac46d253a28b2088ca85147e29bc5a38cbf13c50326614803b00360324530927718e903263a28b1d003600ec06492c31d2211f40888b611cc228ba088c59d24261682064c745003630a401d8851073a028c06482e5061602fc06980cb1dca044462e87f882233a443e587b919f63802064c59d00763db405185d680773db42e28c850e8a30a400d80a3163a00ec71380a9019228d45428a6514e22d84510855705c625ec5df85a101ba11f45b18c5f07f62fcc4bb86df0aca134c2c7845c81931d1458e80a300363db464285c50076389c91d8745163a028c00d8f6d185232142e2803b01520b8c71380c9133a258451f89cf13d228b451980410e7614bc34c81ab18422efc06e80e102220cdc08a8b9a81931d14051801b1eda30a464285c50076389c34c81af13c627444eb89c90e76155c34c85a108fa38d47488deb292102a671380a9150a2994538855710a902a67138575069248ec71385570916371c06485e70bd21a6434b84e302aa06bc05489ca8917155ca9689ce845323ec51a403b9eda171464287451852006c0518b1d0076122c3e588330dbe47a417282e3264e08a455e8a6e84534b0ca218a3f04522852419c97b10661b8418d8abd126120ce2b1897b1065122e2b1897b09161c44419c3211d89122e2b185c5002e1b7c6e687150896126444a848b0d1a47a4172921e891725ec2e2807f04320b8c5fb858d28c900ee4bd8f6d0b8a1d1401d89970e2220cc24547118dc22b8c63f807d22b500ee7ad88950972158c4bd8f6d0b8a32143a28c2901462c743d787d10fa61f2c01d871107fa300405f90230bf618fc2f98cdf18391c4625c897b0ac60b948fd8d010d921b7c18d87550f0624c201dc7af1eb612e42b185c505c6519405f8c011d321c44680401b80360d5c17188d512f6252457191e9007530069938af113c627f45428a3f189629425fbd2c5246e2d8a01dc01b06ae23544bd894915c61d146428c2905c6028c58e8bf720a2085401d856510512fde171835719422d8c10a80dd12ee02fc5fb8c010c2a4872600ca3513e6353c4ec4bf793ae28cc6a789f0978f2994537861514c5252600d835711aa25ec3a28bad0b8a3214171810723420cdc3e882150076) (ReplayFast.packedGroup 6 0x15a498c2e5077a0a8c0f28d951bfa241606c8ab69203124c17283bd1076237c18447db8926001c25784570d2a21ac437886d04ba0b941de90a1073206543ed830b212a41cc3ce84f90a06158c302908b090e197c6ee868d106e100c9d5851f1b9620a45f98e991b9a1b240ff92bf11ee276c544939314f923de84b86fe8fb70b941cc819510761f6c2b2856320e63fd42cd47db8b26165428187da895f115c34a849305ca0ef4031805f04fa425417f883b0ac6121c85c882888af124c435886f10da097417283bd11c62f4c2578d490caa094413c824d06120c3c46d83570b0e23744148d9d08ae1b7c6cb88b9a3f22ecc86b936109124eca257d05f03be09e425780db1bf9124e1de88631172124c471c641054d22e61de886110c614141728013095e36640328fc3015a4192257c05f02f237f2249c3bd10c2218c28282e517a609f46a4806520be05e40ef8dfc84bb0b941de8363210e0c2418582a701a6032c17f827900ca0974430850510c5097617283bd06c60c2c0699087054e032c17f830903be09e443784af11ba01fc12e8ab70d2a183c43688b9017e350c17283bd06c60c2c0699087054e032c17f830903be09e443784af11ba01fc12e8ab70d2a183c43688b91abe389c24948dd85ca0544562840319ed236e03e807b00f2003245cc2e506c60c2c06580d3210e0a9c2e688b900fa01e449e48b985ca15ac4148d9b0dc603e40a8828a85ff0b941de82fe8c6b14d45c844af90da0d8c1de908710de0b94185826b10d6034c05f84af1a86183c34a8ab71ad512be1de886d10de0d8c135886b210e0a9c2578a77230a29aa257c363077a421c153886d10de09ac6af8e2709260b941de83630616034c84382a70c1e1a5455b84af14aa29d46c78a44895f0d8c1de9087095e18443998a40895f0b941de83630616034c435886d095e183c30886950ef62adc2fccc070a7737bc3f444af8cc60b941de83630616032c18481f1054e124c2a6881b0aa2357c2e686f31b9620a46c086e31bf1124e17283bd06c60c2c05f886b10da1a5c2bd8dee800f21ac437886d077a28d451d800706c6421c249400790de21ac51d886d146a273c24980071466198c257860f0d2a38642358357107628042fc853b0ace2c022fcc0d919da1654518854d190114ee437886d146a21ac1728ab7257a17e441490310ac228c2235c2e5077a0c24185897b11be036417fd16d2141001e437886d146a21ac51d84930c821a542b182e51c3214ec235883b000e25ec55b82ff241911ae32086950ac621bc1de8f51090e034406c850305fe2adc84a92bd08d514ee320869505ca35b485b908a895f21bc4368a350cc621ac79f8a3a89270a9c7a0446b86ae28021dfce5708aa1c5a1c5cd8f141d09ae02388fa83630f3443040c98efa292a042c0410a75004600883be807b1e74a46402d8a923a8200cc00d09263bd2008c90504d50036007800d0022032400c802d1f7200f4637808512623bdca79890112ae43ca042cef7007a31bc007800d0022032400c8ffd1f4e357201ec03d005a40147dc403d805a3ee401e919b001e00440068ebb0b9e17548388085107a3bdc8d0842f20f20b9407383451a062372042c0c90022003c006838b007a466c0078011001a00b47dc85cf129a153c8e18ccb004e3fa44d7402da386003c006801111c606c4020800f001a004406480190e6614d401e919b1172021401686651f4e3c2c74b846b04de1fc4797869d056e3cea0d8c00f0022003406480190e6614d401e919b117202143328fa7036201bc24284af1e5e270c821826f1c6106c601e919b0cca003c008800d11b6032400c8fa7001e003400880c900321ccc29a803d233622e4042802d208609bc74a87e91e5e1a5c0d88ffd11262efc47b863491b7003c0068011019200643998535007a466c45c8085005a153c23686651f4e3b6c7158e971d9e410c0d8403d801e003400880c9003230744a6803d0b9a17248e190711f7214d446d871d1dee11b474b48db807a17247dc91c3001e00440068c1d129a236c0138e81135d1a7e308869e91b70034007801101920e2a01ec00f001a00446fc854d183a25348e18ca7238600340078011007a3aec2df8df90ad2236c345499f867e08244cf8cbc91b70044006800f1bf215a44d7854d183a2534064801908da363c2bc89010c3624c443691148193470c6149079001a003c00880c9183a466c77b88fd199602a4498870190d6458a064c00f002200344a680c90e8a009c4d78ccb185241e477b8b6b18de3214498886b1a46183c841895f11b903260078011001a2534236870110d621dc82d92191eaa236c01382a701911c06008800f001a1c0446d88479292009a380c011001e00344a6846d0aa2314c0078011001a30a46458931210a028c42387009917003c008800d129a32162a890b496d70044007800d1dee21e4614907906c200ec58e91c316d6466c6678c1d0e020b942174b6b99961c741048b6a98a73ee4625c6110af130a675d8c53161930762e28c1c8953192c2544c1d8ac237e24a9c64b0b2924f63458c8e892720c449e849318dd24f6008800f001a238c008800f001a0d1c893893c892720c41a68ef6854321cc6d741119e163d2c557402982220a840138a8513c629844fe8029152e294493b8f3285432a148c48c8a8223)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b141c983f9055a33bc46e830f0616374c598882916fe07f465686e30b8a018c71082a709b5374e411856b0ad230663b9877909f2136a5bfc08305ca2cc441485bd03fa32b43718b7f00c6136c71048dd85ca2b1412b839307f233bc03f80ad02d646bc46e85610b8a375457d867916624e2a5d8c2e517620c2418588df07260e640ca8c1900312ec64dd82e506ae361446f8259061e370c41486e300f202b41ca8dd300323bf45d84dd38102100a60cc0ad02d646bc0a885610b8a1a0c20c912e93770b946dc83b106c2237c185839318aa0e641f783f1003202b40b591af19de05442b085c50b7a26ec60c4dc38ada15ac03c4db7904636be84983030b2a14042cb489787f2225a56dc5d306c6035c095489f86ae41ac003933d113e2b6a5f1c081010610020eac6cb08ce11bc0118551172a1ed4662882127be07547d085e71f0a029c286888f11a623b4262877d26fe2bd45f18af89b53075438f86cb0c32187403a8ff11f6a1bd203ac71f0f1a01d26d2cc7b14ad368e88a90e50889367605781b09b3729345288c45149123c64788a769b1b348c5264d8587320e4c0ca84029aff412c51b4d5185e2353e5f391fa9a9b355c430447994ba183c23c4d4394ae198c52a4d3b8c86009a1d9c395076605bc0324d39876e0e4a56ac3e515aa01e267dcd5f1b1a44c498043d185c64814185897703f60f424d5ca5714aa37bc4d54ce785c60d5c84d807f0332086c6504469a88a071a012c551127215e423480c30182009259fc56f167d338612c943697332e6454c40598d02016266fc6e10426381c38a4ae38dbe126c2dc867f0b7a2b8c2dc4cd981b219342ca4ccb8f662772663c01904324df265bc5230d1532b614381fc91cf08ac4734ca7904e3f32647c6dd01061f548664b018dba13e48868b009917198c5234c6f94ee23c45224c5587e60e4a629c7d518931f5c00c4c2987e6006260eca7b0cde29ba5f9c713291635ca5c9d1bb0e362ec45c94bd38ae215bc03c4bcd941218445054bb1833a33825b5c82505ce0ba49ba407d90de2d2a03dc7b3152901e603c807d00f6006258fc66f19192c063b0871295cb13cc3b8413f827e182a4e1c7990a86203a21cd16907e610e23e9c7d30fa200622ecc5d90d8126ee5af84d70d0615a4302816f0faa1b746d4896728da2adca5349af8dba3eaa4bdc73513e5255e39a89f092171cd44fe427784ee0b42387cf5b0c0a3c74346890b0a061c3a4a6c563211633b44148f5b127b0b949684931943a0b5c50343e386aa39b2149c2d70fd21fac295829307c62f34556490183ba0862474c0d70ba2254a471cc671459236e8ab944e90971dec5f54835977e28ca3edc53513751eae4368ae88ec71d0464a8da50965124e2e485fe888b218c3288d98851745dc52e427d86c22cd207fc5030b25001e1de82e50926115c0098015000e159c068830b1bfa20ec03180cf88ea165a01fc0830805001e2228493000e1bec2358457002621ac437886d04ba0b941de87ab017e46bc05880cf01560e64562828b04fa019455b869509ee13f4414876d007e1d8c20180811b3a3bf407f476384ba124c436845708d6001c3d580b1002646bc14586fb08310ffe23689d0807f1bec71386871abe00fc3b191d723422c7c292428b85ca0ef41cc828b00be09f2003c00705ca115c2b6882908d6004c249886d04ba0ef41ff87ab017e46bc067839904fa0a2c55b86dd0d2a2964539860f18a909f6031827d0cae1a523d5c46b08ae004c249886d05ca0ef46fe806300be195c67543ff888a115c2b6846b092621bc43682e5077a034466385c507fe4cf446f84030732020c0598c48800f11ac22b849310d621bc436825d000e29ac5188a67007e36fc36e8a6929e627ba01fca6314ca389c01f449586ae0c2a01fca530c2248ea003c49310da11ac22b886b10de09741de8007088a0f4c01f446b88ae0054009849310de0a9c2b188e315aa42ec9e688351aa9111622b801305ca0ef45b980ad155637f201fce2701320b941b4846b007e0d5c1858e9903fe111201fcd5f15ca357c01f89d714aa3b1c504446b802a004c172856701a2331c1858dfd06ae20ec031828704f2269c2ca8ba10262051c30784030106136c3ba846b092a29dc4ef8c8d14211256a7989f10aae17a2235c9dd14ea3234507444585ca357c22289d9150232045058357061227cc0f882c10e6a0d2c11744459abe0b941b4803f13ae29547638a0906ae1eaa01fc5a1007e274c52e8f2d13d900fe8368611172200fc2f485e70d32142c09d8445035e23044ef88e92016125222bc25d05ca0ef423584570f570c243cec7ab06151d8e5d88e271abe2b943b18a55140a1d9e6bc8bbe8ec71d8c504861118b91d8e76389d713be2e543658e51062a2efa257c56b0b75115e249846b054e115c34a877b10d621bc436825d05ca0ef419e8357107212bc1879335235e01840a9805f1aae0e6456287670ec6096410c88290e2a236c2a6856b176a2ec47138ee728d639546c69301172a38ac3da8074895f0b941de828711be07f4850839917420bfc00b81e3032a01846ab84030ef2020c26d446b895e115c34a87db120224c424986950ef621ac437886d04ba1e743d485032116121c2c988230aca11ac41c8bb5175a395c61891f9257e4d849d9884b21cd1e7655b879d01b2) (q (ReplayFast.packedGroup 6 0x21bc0438a3b147228d4756952689c72a3c5348a8714964afc2714bf380f21b7c2b1902517e6114c49e4e3b94ba38865178b21964229026e9ca031ba3472465d4c8b81f21a042df4bff8c36338a5edc03f1ba52cbe12c8d84964339044f64b0f810206f4340914290d72cbc51f41c5838a063c8a141c5a2863cfc0e242d3855e07bc13f82d28e03370c12a8dd28d3f14d40d7869e8ae7021c2e48a2d145e15cc0138a33146a18446858a3a8ae7172451a8a2d145e15cc7408a328d270b8c17491bb117d15ce51780871476109c6b682e7145e021c51d842705c60ba48dd88bf106e445c79144278dba3c8a212ca6b13aa2dbc532441f8dba0a9478d904107810b2604385cf084e210a043c573010e0d6c4358b2129da10942098701078e107c4338c4105921a4c39e8b0d2242047c76140878ae6021c21287450e3a21ac5878ebd06ae2e341718e3b0b8a17245ed8a4113da28bc4e98a5703e22ffa5e5ca571482295452c904d14a52c3e5e58087161e53b421287450e02295452c8fe914a52f2e043886b22c629022b9cbcb008e3ee42b94bcb979615cc043886b148227b450286cb1faa333c5294bcb97963eac2b94bcb810e10943a28a590ae6011c81945738ae610943a2886b010e458c52c457390d6458c003808713da28144e98a1b070a0d1492a8e22810f1094043886b1d6512465238a7d168a29921e4c33506663744009821a85931ad41e44087a9da0b245168a45010e27442488a471916184465f4491884a0b244f58a2d010e27441a594ed148a1d1452489a112462594587886b0d22421450c932509222f2c5c68e5d140512463658fe11042124424782df05ba223c7bf8ff90e59021e710842529da0b245228745161e21ac5238c8b0c2215cc5168a4714921b2c4f589231432333c52188210d2e3fe416f82dd010d0b2658794ed084a1d1443582c914e63f646678e2114c6443c5384fd9a9da001c212874514e627c423685751da60d5c6bbd01713250b262ba84250e8a21ac7ec8d7705920d5c5c682e3132638ec21781e303ba2c346d2c5ad10510b268a98fd9000e10943a282c913d2280451b950b142d0b2600394ed0aea3f64435846d161e371c16491150c1e312c6d24d77a9da10943a291531aed3f66a7684250e8a21ac6678e211aef389c7408d769c4321aca674d779aee29f2587d4ed084a1d1440f87011abe3ff48078b0f1c42154450482091fb230aca778a329fb338842a88b0f084a53b43a280071da5388658784250e8a53b4380900f10d638845178eb386c20f1c20f88609c43207c7104b0f884a1d14a76870120163ff46af871d10d63af47ec8041206a0d5c5c682e3132617240f88eb3145e295c1a581af161d40d6a76870110d6357c75e84250e8a0d6c71d8ec2a01f29cc2a88a58a01729142a88a409ffb27c42a889ec9fb3274c2a889d68d27018c02f86570d253b0e20982e3083e3b0c5ed4fcd81ca39c27dcd0331f5721ac66748c58b7216f4462819b225a165a7d3ca070aae28227cbc9eb13de2fa44fa4f9590363aac3668ec49e43155c70442c992923b4c79082c913953c86790951f1f290b265008a0b0c220b227cacf2118962882790c5512a313b4e4f889d7143e28247f28a72989715446254ec5a606283a212c86b084a45fa5deca3307b2287a05ec0bd00f103f623e909c807303f401c4b5797ce22fa212c86b10820cf421287a31a922b343cb8bbd170a1dec58e8357000e2d5c30789491d8a53d416a928f03e22ecc61886f29d8b4d7c2a88a3314e20b244eb48199d8a29ca358cba90bad1096435885f10c205ec41f842500ca0a0440c86b11da51096435884100c653fc27e84251e410a76155829d10213e1642a8aac9edb0b941de9047073202b40b582fe9e831df463e4f3fa28601840ba90f49e77070c43e843c843f01fc10f4b7585c60cd45ba818d08d13c663c189f68767141411683b28793351c1e491009e070b2c8e943ff87fe274a77fcca120d22c3277bca271432279c7998a20917f22fc38946d787b21b5a77ac34515a13bb61e3887510cd3b9e3d78ac69dcb218c89b88609a9b0f3c6a64ee3a22a111411690f29dbb198464e4ec78f663902762cad113e13b0e1838fd89d773c0c5164ea1997e28ea20fc3c7170a1e8c403841f1b913a6617382e900f1395e0698e569cd3032c72bc355061539063a090429c6303745df4e2d8a461a32710c9ed140a0e14a774e1fa096294a70ec1711c0f10dc21e829f05a137ee00b845922390bce17980789bf3147c0cd80189bef005c3708e56818f046408d809b018d37ce3e687cf003137ae4368f9e9bb321b442f483386821e245698edd1efe336c3c79053103a0b6416d889b1fe22ab441986f69ac7277c5088c3d963e29aa3facd6314ed00fe040803e8ec3370c2dd417d8f3234fc3cb87af0f9e1f343e58761003230f43fa8dfb0f961e5c69f87610f9e1f3400c8799187a1dec426818f033a0654307817d246e413c06c91889b670b941cc47f58fea1fdc1fb8db3031e06740ca877b109a183c0be9237209e03648464db3a5e228fc54c8e7f13f930f63fb87f50ef60e746d992f1109e2a6461e8a8c9b6746041dd83fc9763208c5bfc7730a3a1dda4ddc7d51b6523764dd82e511ba2ec436e88290ac2370c6708259235e0c2c1ab8d8491bb26ec172808304ae) (ReplayFast.packedGroup 6 0x1141158087054e18ec269809905a74bb416984cc813308ac013809909bb2094213c2e70d25026626e81330456011456683cd057e009c8fd80990106127410c8f290a3a1c6204cc0870456009c6b681ef01321b7c36484dd0266011456683cd057e18ec26980db054e26fc58a8427015a419441d8eee89bb04cc1158045159a0f3415f84d301b6009c153835705c64cf44b1842f1b7a46bc00a8be3162904ce115804509a6036c31d860f010e197c6b593730d3204cc51d81af13bd134e06d80450c8a18ec5668bb910de2ce41418361024710f421a818f2029036e0228645159a0d8c06d8bb910de2cd459c8283087a048c89e40db86c60114566822b004e0f3406d882521c207ba06dc045159a0f34043822b004e0d8c15f8dcb10522f145b5924701b617348dd85b90be6453a06dc0870456009c0228acd079a0afc41482d501b618ec15392ed099b177c055854f1c7e1332055ca4314ca02ac53442bf904e15bc2b8905f03f601e206dc2e3188239a40fd80da81574e945354045808a02ac079c86d299d02ae079822b008a02ac057835d010e009c1538823104e15bc2b88079042a0cdc19980f7057e33945f1937d10de3aa4a7d42bf893e328c97a40f3815601141158027054e258c68f835d104a1b7c0f780f3066a0cdc77087070552248420040af985609aa055c22b054e01140558c2b1be2021c5da80af026628ec4c089bd14ba289c5408a4d142227e4169846d0d9a20840158c2d0dea154c08a83a10c4e0de40ab858082672ed40998d81057504ce6c782be815f021c022822b01562ed402382a7185617345478a3914fe283c4fb8a5b14960b4c821846d0f761ef41b180af026620842be86c9017e35b47f5812e8267289449d89b912fa021c547881b0aa6155437886f50ef61e343c581f510ca223c1ce81331c2513364be89b9127628e453f8a25141e296c5258e6b14d219943b2846d184a1a5c24086270c4615f42d18ef31e1d0b4e7ab82d305ae2884513844da74a2862169ca1114164e9450140ab9fde021c11582a70155097e5128a21144e285c4f38ec7143102ae0558a25144e285ca7989e681574bb46f8825f057e02ac6c789f684bf2a3c50892271c1102ae5da82bf099a28e453f8a0f067e0b0482187e5187d0116055822b010e009c0228fef05a621b400a8b6b089a15c45e2809900260a9c269883b12ee4b448d786070a36137427c8865073a097c2eb85731b8e35ac61a86ab13bd134e11582a70d92021c213cbb504be134c4c089bd14ba2a3c54089df149a28444fc842705ae16ec410865f185a2c142a98ea10c4e0452269c2bf25da1aac26989f7274a27ca269c46d099a3ccc53f44cd8f6653cc98542bf945a02ce52594f313d502ae1158087004e01147f782d310da00545b5844d0ae22f1400982a701ba02cc055860b0c0e146c26e80631bfa0e7412f8eef067a340c15f846b94220e2c501444d802a004c1538357121a2d8c5868ee117490b4e043822b004e011400a8fef054e2dac2b8885f10c60a2454d92d1178a3bbc19e860b02624cf4364877b073a0b4c994842725da2ed49378d5b1e6d109ea378a2685a72ed436482bb05a62f9452642d3976a0aec12f84271ad6356c61a89ca857717e452e425f944a286c5508a26808b3fbc02241ef8dbe1b8403c4045810e0114057c0611aae4fca022c0af0456009c1539333008a036e03c856f130d0116057822b054e4ccc06d80270dc235b4022886306160c3c41c81dd1bed011611580db004e02bc153933323f645bc03286e11ada4b1400b82bb0e3a0114879947b0ef6197c33d867d093e468400c92f5089a07c47ca86f2808b08ac0438027002e0a9c99991fb22de019415d84770e3a1b846b680450396227c1698df104be084c283877b10b249bca41833d060207bc0ff9282857708ac00b847705750b4e03f8ddd18e50aee1158027054e4ccc3708d6d002e0aec27f885925e220fc235822b054e0b4c588446ba8f64c4c33d86a485a71a442eb42bb810e08ac1538dd90a0e084e2a480810a2a31ca057c0870456009c269846b0992133403c86e1015e376443282a717722dac6b691fb0c0617f4030839d0972227c1fe8edf00320aec10982d30f5e395472c8a391b8e3012269c4d3015e217c41c80870456009c432839d1bb22ee49f983cf099a132406d807916d63bbc18691fb1ada0774835849f0e361ebc9858dc71caa1df460244d3815e217c41c80870456009c38e88651bb212e49f983cf099a132406d807916d63bbc18691fb1ada0774835849f0e361ebc72a8d37279502be043822b004e13e423587a91aae0a244318839015d11ae23589970e224552243c49b1b9911ae28e87dd293201fc63f84d28457021c115848708d630bc41b86410b2221942b1902525a213e43d4828710762ed43bd84b9211621b443793cd2122372c6208bf31d1e0b1c69b84e28b2308ac24385d30c82158c235902525a230bc845886d10de021c42c93cd27e60bf4266882900f207a48fd8eff117108ae2358641239e158c0438f5b1e3a18145a086410ac611ac2c88f511eb61814617886d19da3c74346886f17c6473c2e98c6b107620dc098845f1cba021c11586c9104a42dc19a8865073a471c0f88eb3144a29a44ee90fb141d3ace7598a271ab62842759c77d0ded39762358c2f10da))) (q (q (ReplayFast.packedGroup 6 0x49a2647cf371456287c88b860f14321ccc23685750fc634446578a2303e232e4514886d144233e400b856f272e359c26c83e50f3e37b46478f1d0d1a126c8a74cf99d3215d423b9117143211b43488213156e216418780d319af3bdc4e64213a7e653f403084d104253336399878d03ee32ba63fc6dd1436153440d855110521bc450f8e990ef6136424d9397248e453a616c419008906ae51387b513ce1cd41608407123625747fc924d0fe206ac796878d26a130ae2a886112a3e15e260bd0b3109930163358f7697e71b7c37092f297bf1c1477e4bc58b862c4c33c8637262a49625dcc19b2351144e2a385130cfe12aa5d2c5cb1ce52e4e2e2868c8e0f1c1c10a8b6b82a220a25adca850a6a2a5a15ac0311e1d01d61a582b4809f013c03a4591909216425a0c57522612c56424946095df311460b47e58b3a1f92574c0d125a5236e2b188da8e6320ac39848f78d9623da571c3131cc52b8674c94b4927b209c49e494f8ad2253a29ec1470a79145e2b1851695630b8c72b4aa98ad62b8a550c56f15c12a6e2b78ab0937f158c835499799ae0bc244bc2eb112d0f8e17183e28acf4b545e942efa22201120a8c56505dd0346176815080f3034403c4141828201e20a3c14700f104060808078819b033403c40cb819601e20a6c14d00f102ee05d8078816302c403c42ef8ace01e2056c0ad00f105461778078802b00540a8401380260542082c0130209041e0098106851729641458d6e930f2a5c4fe8a3f16b62942490c9f10c3627b245cd225146522c653d8a850cc229ba0b9ca7714e629143948a6282d305cc0b48ce0915709744ef469393a227643498e82913f2b445394863817e0374095483b950a28fc0d789e28fbf2ff43ef47e5a8fa4c1c2d18be901ce27423eecdc7139e27a41a28a008f5328dc51889cf14021c667e88a2c8e2336fc6ea80788daf47dc54446ab85821b5a352c9f30cc627c2349c9d90cc6275a2fcca6f151a29ec8258a50853f10f414f84368b6f09742dacd6314ed164698e90d923b628ba2b9cbdf078115c679a8f2b00f1145626b8c8e89df1ed49008a6f14a2396c68342f3856e1faa0a1c14300f1003e007825507810bc617882f285ff05e46a4864101a209e417f44e38d2247f20f4c825066e07a484d448b81a6104a14fc29f20b109760868a89149a122c0138a7704ba17342ea851514d50976277825d14220d7459a810d0916009c53b8a4d1bd62a2413584e284bb13bc08683130ae221bc12e93fe8ae3043457444ef821a122c0138a7714ba2a5c30d8551021e26f449f84ef0af515b643d8e388a2f035432185948a2b413454044f98e3a3332271d04b14d5122e24584d3808e40cc197c561065e333a266c0d72409122e08685d306ba495a218c74707a30d94174c5d3108907367ad84731fea1dc20c8c6cb1ca20b6416d831d28ce2da2097c8630caa3662086c19114d6011c08688f915b638c453b410d86c610c42ea8047039a21b454b887b149a06445358a5d244e11b463a857d0c3602fc53b812f02560a9c0df81bb07a2043400982e912ed10c60e6848b106e06445408431244e29748fe8a4d14d6043c4c0893f08da45ec63a857d14ee189c94282a7008a289c36e876508fa1c4c38b8ecf1de61f540628fcf116205fc4558cc1184a03c2245c191150210c49138a5d149a0d8c0e68a6b008e11b463a857d250a02fc4378d2700be115e1e78dc88863064453588f9008e29dc8c290328847174c02286411ea20354a2441cd86c63be452e8a4d08da073454b88430baa2a046258a770663445c02241cd83223be452e8a4d08da29ac5bd85d5124a2a020c8c1910b9a29345bd8b4703de011c1978a5d039a11b44368a81189629dc8018d6d008a12945e29295237625aa197c3630b9a42b44a083238d7233a20e6cb47152e17340c881ef16f60afc5088a5d064628ec8a58883065e186c53b8679039a16e4513870905ae0e8c7899208865f2a5c680932a8647293452e9007266e17345a3846d008e1c745bd83630af2160440d80bf025e10b4a51831083df07bc382931a861b183c775419186c627e42b08a5d1b8615a42b6882710460afc2e6819101f216d4191871b1a4207740f29193061a05dc5638a8f0662401c59a832e866307fc5088a3b067e122c8a58e23144d0cbe54b913915010c8e06e8a4d0ac229742368bb513f215b44138a1123520c8c8038b35152e4cdc20e4323951e1b3451d833f178202548f58457144d0646526856114ba17342368047108621142b48a770ada209c095812d01a60cbc0c885bf093a1c2419883230376312c54043238ac229742b48a77104e0c8c380886d24822fac54b4331885a108c0dc8431266a006446f82ae832315a441186af03224df4345432f8ada1c348c985bf085a1abc7f142bf86ba03ec15f8827170e370a15fc35d0b9a39cc554849d057e06741988825065d0afe6de82be86631734554849d1ce606741978aef05da0bbc5c942d3a3560fdc38b88e70662465a15fd1bb0b6e34f2115c0d71a4d04ce9208c31257e366c5a28bfd1511036e23e8cc48133209467c81ee808b08ac0228acd079a0afc26980db0c76191c0438027054e026421782d3026613342dd85b919de1462266c3cd107a20dc6ce442f86ae0b8c4b1842f0a2e20a204cc0db0456011431d80992986) (ReplayFast.packedGroup 6 0x289c3c4871d0c1e15942c9845f109e0e7437c81f11881145603b80eb1436173c08b804f13ce2c24513860f2116117c7dd8a2505c6108e2b08ace822f013c0758a1b00ee173c58481170c1e158485685f5139a422c22f89ff084621ec50b89e7067e21b4515899912ba42cc7ad8bc5143e188430f86f10df22074367811501be4c5a226c68900f1045e50e89ff00ee108c43d8a1701d6286c2e789e7067e286426989cd249601045df8a1f022e3e42211c9ff009e03ac50d80770b9e2c24307884314320cf44f384d3200a2734020815324960f2c08b859a87970f2c2b2847500c213ec7de43cb8082045c2ca41538b9e40142b0908b19b23ef427d851280ef013c03b801b144d01de51080eb1436183c027815300ee18a43098a2b143e158c02286dd07961e7c21189ff1e5600dc28a83e509b24d5c78e8b92884728840a980770c26287c0758a1b0c5228ac61783cb10b2108c4e68045009e1b741778a170c1e08944a68a1c879728840a980770c5228ac270860f27e5054e0758a1b0c1e013c0a9862b0c2e28ac50f8563008a1b7455b8829272e3a6203bc91b142e01dc515886f1442183c1e5844d144901de51080eb1436183c30a8a1f0ac601dc2e985952692164a03bc9cd01d6286c5108615143e279c3f1860f143217d40208c0913fe0d1403b924b25022894387811720451c3e0758a1b009e288430a8a1f0ac61b7442487e30c1e1c3a03bc5350c1e01da604ca1901d6286c5108615143e158c3078c0919da4d248454c0981d6286c5108615143e158c307804f2502289436e85711e560f9426c8dff1e3d246e50c8a210a6a30245b6891b133225743f04c098fc628843dd85f523a903ae2ba80eb0d221844312931d010e323c5134b6d8cd63d0a3f0c7330a6a32d485887f30f7a229415940eb9442183c075887b0fc22e9c51547e194322884075887b009e0d8423689e7267e273405185f50aea401c9098a1d1696289c48d899912ba42cc76d8f370fc210bc4ff80e7068a288c5b686dd05aa20a25b6c6f11da20fb481347e18aea4d9c65340eb809e288407585c91432183c2368b6d181228ac30d8a1f0ad219e43f085b909362f7c74c8d6c9813013c4f380a3144e21b488a8fbb14492db60278a210b92279c0518a2709262aa45158e991f76186c5128a1f0dba35b25a4ce99105103ae50c804f1442028c2fa89e7143a15d49098a17009e28840518a27123626644ae846d169221b4515862f0c5a42cc76d8ccd0de2493444d8bef0f7a2ab4660867701d6168a5a4c9e7143a15d4909846d009e2884a6789cd1446028c513899912ba15f40b28041193e308474b85310229288e060857c846b07fc11a4909993e27323d5c5d312111c0e2d38b6d0e0506ae1348a18825f04bc8699114809f279c511804f13fe1eac50e86cb1faa2862027c7ab143a06ac511804f0d96246c4cc8b49001621e47228a2113ce2ecc4e68a190cca01042448f4d184202962d085a716d202947e64b498f562874511804f0d96246c4cc8b490b9e174c51089cd1432199439184891e9a16842d38f4b16d202940728e7113cd2d263d58a1d0356288c5c6887714422d2465c8a1e969306ac02787ab171a21dc04388f906ae0b8c5d6832d12e737746a283c88f5706ac043804f0b8a1eac50f897324e60d945158a210c2a198c50b826b197e27324b9ca2313ce1c9451189ff0412013c2e2856112e603742de847d16d125ce0d5804f0b8a350451189ff0412285c6f8833f06391eae02785c50356021c51187ab13fe279c392820916920cb4341868522362fc4512897326ae380c8ab4b498b8a1584422883f067a21e46f88b6915d311f42de80dd06391eae02781ab010e28ac51186cb13ce1c943d58a250f0623fc845845f0de11eae02785c503561eac37184d926ae34ec8ab8e011c0637cc88c810315f51eae02785611e561714574810115f61a0c25041ab809e288c51392330f6a28ac0d58a1f0ac630b460441ab944648cc51581ab1442288c51387b5009e1eac483c86d05911eae5118deb279106ae51192331456289c3da871f009e06ac4378e3d144a1df45fe8a188357198c5118a170f5606ac4e647ab944e288c33187b50f56185c50b91b308fa1c7c74a804f123626644ae89e7279249341608ff904062d243c687f1143a385444e892d0daa41f23d5ca1714461ed438f8e95123626644ae86990d2e06b40d3852d196a1fac4f3878d1ff23852027c027143e013c5108c2b1435075633186110aa21c7c0ea8578809f013c4ff80271446287c50d8a191fda28742e4836524661eac515436590ee2e32027ca23004e287c1b28a1b139a241c2a886cb123626644ae804f010e33e45158a170c36213466d90530f264342027c9cd14361544365891b13322574513871f0f6a4d3c410802b172a35d46d4857b0af2030c0278ff099f3401c67c49079442288c365891b12ba198c3088551120e00ac4608fa1203e301409d4365804e286c50f8d070b9a0d946908c2b1441348651189e7269e289c43b8b7a86cb341c2e68a23004e286c1b289ff1a4228ac9198e4910ee09aa690cdeb04d5341e51180271436287c67cca1d1fda28621b2ca1f06ca28647f68a1d0b9a2cd4515923310f2210a65cd04d1431323e3078a1f1e6e28ac50c87330aea1f8c88b8c8f0ef64e5c23b821310da)) (q (ReplayFast.packedGroup 6 0x2c2451281b5139a28643bd8be9082a155c4b1927d0f56174c0948aa4882b28646f2884903da2b7c5848a25036a12244e6810f082a383c9434415909207b456f8361161227346f2887914321dec5c6841505c60cd42e280dd1e8e06d2584c84903da2b7c4a683611442009c93e85510c3630c4a6a49cd909207b456f8a21139a009c93e86630cde087c80381b4939b21240f68adf143228846188b09043e002c94389cd1e312c2642481ed15be379433281b5144b17146a04a19943228864248de503da02a456f4a1f829a02f250ec67f0d020062444c0dd01f622244b14a1b8d0a1a0c00c4a198f062a1a50bc3570075273680381b51faa141a4d9c2cd2245257616c8f7c81eb126c24e80f484b71e0c3ca8c5083db096c78c411f83da3c6408f8adf04b7394c283421f8f0629fa0dac78314d1047e0f6821f036a0cf49208879007638e4283811f09a62534013927d0c3600ec0138d5f18f5047e43c8e39007649cc7cf8e4b0086096c5f3895d023e4cf24aec2e303d220a212dc2e31b6a096a4a6c78314b5141e3c18a4a83db27f410f81b5067a49040f69287068e2b7c269887900762ecc5308ccf0a0d22c617193d28b4b46b41f141ed94a2490419e81b5043e07b429fcc6715bd141e5468a5118ca088c8a441ed90f200ec5288ccf1c962a340f683c8843f06d419e9241043e27f451f834d067e2b7c943803b151a011c528832d14c2009c1e4841790ee2a1447d8e2529410f265308ccf299e29bc4588c9c843f3c640da833d24821e0c51c834d067e2b7c943803b008e292c10f8a5b065b035c2e98e4b220e21dc693421f8f062a1c9208575004e49f410f887711f63fb4534421f999e533c5348edd14fd06d61e48f1912c60d2c9b789b3250e0f244b18f1905c60d4456f833d24821dec43c8b2324e6393420a8ca116c603740da895d129a1cf410f83b113261e0c2e28a8714d20cb452541b580c60f0c0da85a4882b0fd41fb801910f2393493982e308290f264d99287067a49043bd89fd13c60d2c1a88a3f15be0b8c01d8879171a0f248d683f7082b16944e68c41082a485c4c984170a7e16342c7922f0a0d273617181fd0e7a078c5868da5020d169643c803b05c6018c1e182cd242e300c0fd84692136002c48643c993c627f41a58a3f24820d4456f8879067a0f241e1907a879326cc94389fd13c60d4456f8b6301ba3284920834b147e21e49788a51171a0cf401d8a8d05c625744a6873d043e0ec485585c514de0cb61e48489065a16942ab927c936726cc4fe834513c526ce78c834512c525760058ca10e7a264a4a6c95d1e32258c1a283511c16253456f49638f0627724aec9fd13c60d441a28adf250e2536650873d1881246e43e9181086e10d40e082cd00c922be1d882e518660d4c1f78b71066624241cb82a303ca3f2c45749099212064c0094909a63e064c00a48d594b62fac53a48718b8612742dc44a98d2e1a6427589b2839321c425441aba0a20cca075c5d10b35013e50c8909144e1ccc0758a1b08da06ac4ff891b009e17240e48c15145621b45c6404f81d6286c50c846d121206ac02789ff12360afc66b425f90da368a0e4c81b039106ae4a68909009e06ac46a825f01d6286c50c846d0e3a01dc63a857918fe287246ac909144e279c4a68a1705820cfc0758a1b143211b41898df11f76289446a8a2b10da347422248d59212289c0d580eb14362864236871d00ee23524a6c1ab039203ac50d8a1908da1c744848a271036154460a8a1f05de28aa0e4c0eb1436286423680770af106ae0d58a191212289c0758a1b00ee01f46848a2a835706ac5158909144e03ac50d80771a1228620d5ca17039227340d58a1d24960894510886d1dc601145df8a1e8357072424981aa839324245138077168e0d8c50e8845143217540e4491b81d6286c03b891a8bff17542ff491b9432329450e4909810e28ac054804e8e0f173c58445718dba15c2216c5cf16a107265768a2081d703ac2698707009e10b40518a2703920d8450b89e70c9621b488a94f314491c1e027842d014607241b08a2b00ee4caa1eec3dd0b13068c208442d83920d840d5ca17009e06ac5138087015228aa0d5c9cd144201dc0d541c9839210b402788430b8a287401d8a19144e288429a807718c510b64f381c9139a03ac027803b144e1624437842c8b13288450b85159be23cb2216c0770a290726027803b00ee173c421886d0a2903ae02780eb0392162421441c9809e045c075835724ea0b8c185828503fa005c2c38bf708e9045e1ab82e30ba6392c06b84cd1fba011c0958285220e33a407b8065085a0724436914481d70d5c02780eb0ba6392c06b8bad0b36045c2cb40eb809e0d5c50c803b144e01dc07585cf0b8a28845768a1c8beb0d5c1718333161a0664884458786ae0b8c10a890881d7013c1ab8bad171a03ac08b84290b2d145660b8a2a88530b8c4b188290dbe01e208bc2e302a2161c383830b24ea10a442d81fb227d03ae5d6835705c6422c2c9891b02a101de027860f01d6286c03b85cf022e2eb417183570a2a17d42c9859b02a2035c48dc70712130ccc586870f8332041a2fac5f5009e03ac50d80770b9e2c245138117171a21b450c82e313ce002c50b8475228a31047ee81f1121117d603b80eb1436173c08b8b8d10da28ac0278bad1612) (ReplayFast.packedGroup 6 0x1de9208077018e2a4c33089dd14ea23546fa884c91ab2a3c7cd8bff180d198653a8d7d14fe213430d8a5b001615b45078b1f14d1031e06393648b1319847978f3c818f01dc920871d0f66293453b80c71bce11b480285cf14b9031e9208d7d1d9501de03b93651d5a01dc9208589115629344fc8a77069601043e287c3115626f449f8981109a414c5f586210c3e224c44d88b5155a068c06345898f6601de9208a8f152627dc53a8a3905821eec3de884d1fee213c82988d50c42187c03b839d18a20b941f08fdd19960d2c2c4422b86c6174c883822a885310a499e4bdf86ae2f7a5fbcbc513f2011454b8a8f0ac60d5c99e842915122f7e3928f8e97b7455c0a6825107720e625e2c563178a15c420c4bc585c637525c9c2eb1ace158c6788f2b15aa053444b860b1fce00647708d2e970721b40084b518b9215ac87585bd0d02320a149c9f71cd6292c79289dc846f0a4c2e282370576297211bc5c5046e271c15d8a4091e302fc5a842bb927202fc8ca84948527172452288490b8a23c211bc5c915021e24426801b8b8a17342e4884900364a145c1936b0efe1ecc11b908d054e013c9a693a305761894317862d13b226c4499897513e60d143a082931ec2226a5c1c5c90b8a42345becb2f0085006e2e285c9211a006c02142bba11a010c9a689ed129229743a08b2f26d61dfc15d4b2f8dba35b474c842709b2126c252914e846f21242e485c5211a15a4021860f0b9a10bc1ab8043142e0b8c2b492f1110608dc8d582d3235a317c36f8eef0d062cba5a8c39d09292cbe056860695af2b5c56286070c16146c00c4ad782962b5a591c3c7053e0c22483c25d120d2aa65da8132954b47a415349218d121c4224ac2e309292446153804e8adb15840f785c90ada39e40a98b8d0c921d1c35187058e0a22e2351c5610b9243ac2de8681019f44b464180ce8adb17242b081ef0ada43ac2de867f0d021a8c00c8f81225a0d5c1718bad0e8e085c9a58bf314321c6a2b6c86d0b9240140f7856d175a2ed448889210c1e19245528aa91613424c46e4aa98b9221b48029241186224a419c4aa5809e49c45b0886a9243422c8ec8f80922317242b6856115523a6449089111f0124862e48aa91d32158432484750b2e24468fd80788adb17242b081ef0ada46fc2cb891108521d1a488c5c90ac23364897808117be1d1c2b088b989362d222b6c56103de3e4c225864909f63a642b6867f17be20a22b6c5c90ac233648028afb25d224420f7c5c916f60d8c0f78561215a035c35c8f3883df17245bd886d0ada07bc9d8892111720ce2490c2bf168e172455287d70faa1c24645801891734ec415f85c916f621b40f782e50ada09743c488b925da1b74552884f1a021f5c1ce8b2f1b8522e63c482a719c6248445c861b29e629d482a8aa58dba1abe6808dc304b22f6c70b41efa76217245a386af104607ba357cb47008e0afc2e48b7b10da013c38e83630ada09743578a2d13d2280451f8a2f0f1211b458486f11a06206c5524b09945e11b465786f10446206c87b8aa581ba2c4c09588b919511abe15f804710da013c12e86af154a3fdc50a4aa5867e2a92357c2bf009e21b412e85c90d5e0b04552cff713f91abe6f8840b0746411419c82d71826340c0ff80dd13762a9409686af037616fc384870095d31b749574aa5970616ea510c06522461af427d859294330ab495446c799061282090c1210d8d27364148977194e02c48c8909892c70b9c6a742d1837a10dc21d83c305a1009630d802492b3011c655494d8b923e62381c54f08da4004378857d018233022adc05b1a2a1d14618871d043e141e379884f03e2310a02dca0f043e141c4f28703015228345018a0b0d9a25644ca89290de241fc4268a072632118c315805b0ab62fa2381c7070d9a280c38189298de221343d5c45f1f511c0e50690e9140d141e4f2873b1405087e10f85068a7f1a047e4425b8a0242e210fc849023e14fa0dac3551fb5047e12d81b51092047c93e87030f5624a410f81ed26de4f9c4a6421f8ac22884307861519da422c10f91d9162e468c875494d90921c0c9438a191e3208240f6936f0f56258c1a087930f061e548638dad0f921f1c628894581c60c72494c849023e49f4642894c8f572124381811f24fa096c0da8de50b9a2dec2698877129a3a0410f47038f561c0a444c0610a8614047de47ab9092047c93e825b036a07b49b785c50b9a17244b1821f211a2512381c849023e49f412d81b503da4dbc6f28b8d10ee011c10f88fb0cc6185465f8962823f1dec6f2825b036a2884013811f167619b609494d8823f19b412d81b51442009c0f6936f1092087c78c811f0e06222458b4703909207b412d81b51442009c2e2866d023e3c6410f856926de165c05f8eb112c606bc5db466d83da21246d692871432096c0da8a21004e17142b48c311e32047c1048ae91fa5096e424825b250e28642448a2118623f4c78c425b94321224424825b043e19b4494927c8cdb096c10f866506ae0b8c50c8489144230c45be802711f2258c38189b90e463d3478c80a50082308212dca19091207b49b78a2118621e4c6f2884910ee533c5c689631e32047c5d985cf00822534013927d1daa1eac33686711e0a096a3d5cc9d143107b60f68506882b21e472584d283db379442481ed15be)))) (q (q (ReplayFast.packedGroup 6 0x71e4378361078e10d421e818f1186071a08dc34b00821d040d7853502363a5c13480bf187108861ae82e883e701e418540fd904a1b8436f80791ddd02ae51c8a4b14fe09a44ee40258ac21714676825b0b2d002e01288ab01562a5c022881d01fa284461e802501562a5c00584931d96011440e81f3180e184433188ab00fa3a820f9c02501562a5c022881d0016124c765866301fa284454787c30f8a22ac4de893f130239e45a7886f067a3ab400383af009e39bc16b897f07da3e1207ec02501562a5c022881d001603f41108ecb0cc62c9454787c30f8a22ac4de893f1302001c5d6804f0b8a3a8453583af0c2e184c2ab8bbf1efe03740708f4b114a2ab4586888b17de27e40ff86db047a0b740f981da81fb002c01280ab152e2c94022881d1156301c978886d1d9618443318ea081570094055884924822a3c3668c07075e2ed45f240ab804a097495f80fd001602ac756842d06c20f74508841d8b0e054421443dd804a22ac53591fd257e002c3d78e0f08fa1c4c6e688250dc20c3603c897681fb002c0558ead06c22d3a055c849004a002c20380ab107e220c07e856d14d508ce66f801881fb0094203800b01562eb49ad8a11257e211419e88ab0f5e039c119881d0aae19bc18e80fd0b5108ce4248407257e002c055883f1106211409e82f904660a4e0908aa48467002c0558025175a2844422833d03ef340c02740ab880e212401288ab001617142e78a6b1d96220c11292f1142101de6c98a6a804b009403b8c070ba607da03bc7b3015629a4012807703ef002c90a40ab804a002c5a340778aea00943d980770baa0ebc765946315d900963d989f700164afc3d980ab14fe539c75681f7180e332c4dc897d0f761ef437d834b004a0c4c5d685c9075e29a43a080410a9e3dfc1608071119e083a012c00b0f6602ac53f94e71d5a283c4be893b137201dc5498ccb03ee301c9c2915f0696252c882804f054e20740128a4a83ef1ecc0fb8077083a2a4a0fbc00b257e1ecc0558a7f0b9e211419e842d1d5a332c03b8a930f761ef41ab8a0f270a27dc160910508163efc1ee8c511a6a187c1728a75154a04f4090c6df0dc201e2055c7b313ee332c1d78741008202aa088c741057a1e4461f40ab8f6639ac1d7800b257e332c0558ead06c21ebc14984b508fa1c4c6e688250dc23bbc03c846d180d02ae34887b300ee002c203888313ee4bc49c28f2c80ef002c0228077015608847658111103a198c3d993728223002c055836305d102ae6038045103a002c05585ff1d9618443318cbb075d02ae022881d180e01dc75687b3015621b4765949118d902ae6658045103a301c2a887b3001621040558a690cde29a41ab8ec48157002c41f80771d5a011440e85c91d961a7c1d7407780fa002e03b88d501560444756886f1c8a002c66588aa80172354055807702223ab44378e45008a207409087b303ee29a4337823306b6002c063423394d221bc7228ec483ef01dc0888ead11aa26dc055412191aa02ac03b81111d5a26dc03b8045103a235405581111d5a04844378e4503ee0d6c06341f780ee011440e88d50156044475681f70243002c2b68a111ff629aa088c8d5015601dc09087b3120e04843d989f911560d2c1d7804104ba23540558077008a20747658663035e04445088225084a046c1868698822304843d98ecb144e29ac09087c50f6626044de88ab00ee011440e89f9075e01041a58bbf01ca038406e8663127e1c7408881f5171608ca513d2bf11aa02ac336c5610851048646a80ab00ee19b453f886d0b9e15b44218a69067a04840278363171a27748108a0e8243173c43688430c962cf47bd82c90b3604848b3466d880e23540558077008a011c348866c91ab01dc022881d008e15442ab8c0711aa29a42b68ecb136e19b6115866c936f171413e48d58f6601dc022881d0aa2301c2ab8a6b0ada3b2c33188ab0b8a27e44de89810aba157c40d871d04fa3a8430786170c26422c08a8d70903b29dc3d98a748157301c46a80ab103a26dc4ee481d980e235403b8007009e0b5c40e83af08da1c743d98a1106ae1bd66b486f4936f292c4fb8a8f103a01dc38e8007009e0b5c507835703d60e741e38ead2592432a46acc0700ee01140558e3f151e25f449d89b914ea27dc52589dd08da2084666857d0d9e1b44060888f0af2030c30c889c8cdb29d43319372815701dc022825d0f6629d4055886d1d96198c73589b6815709743d98077008a29d4a678ccf1d9602ac7358b908cc318446c641f7915629dc5408a6b20622842094c0e50311031e1718b7516460fdc2344077818e4d9436692410e3a1ecc526807714d6379c236892914b901de06387b3115601dc9b287a50e3a04a451382a70cda2fdc7658a11044a28ec63b81f11b7104a606387b3149a27e403b89bd127e26049b286cd24821e9438e81290cda3b2c86c8a3b06c231dc83f81f503ee1b347b38bc117de0b5462b41298d9a2f9460340c780ee49043d2871d151e2a4c0638a7f0cda301c153804f0252277499f90d9147104a6153804f149611b44fb89b9127625f4020870314d215a433c8fff21d5031e54780770f761ef45498a4b137224ec4be87a5025249043488e6b109a183c9b5908b0ac629a42c98665107a20dc2e98ccb24563ab4427839d0d3a3d8c0d082611c0d) (q (ReplayFast.packedGroup 6 0x456017801b022925e600d8f6892eb00bc00d8f6292e300bc764496d805e3a1a4b4c01b1d1525960178ed092c300bc75243e9803600bc1f44631803618c2002c02f000922460178890911f00bc4474955805e2b024a8c02f00362ab2396c02f00361cb2452c01b005e2292038c02f003601c2449c01b1125228600d88a080a3006c028489d8036227244dc01b1135246600d8bee8a8b444c43585450f61241632093f3120a3d422a2c2250a89241e9e28a34914f28b411289d091131cbc5a24841876231522c8c591109920be10f884c900f346c27b89068e7f201c157470f866e1c3c199470b8e16164a39cc027277e53642e7870b911211d2377cb0d19423e7c38746ad915629ac8178a808b4f4bdc51444b594522a2c3568a1289671de428d8c1889172a74416841f953a2a5454589fb14261ed490143bf937631221acce99061106c648485bc80630f1c7038031036109de14d827686a30f1c82b9448806b29dc30d8a5c80670ddc1bf8159014100c621e82831c0d00be4aa802f130a00c43a189648063122c017c96506a200cc4b6802f006a00c4337866512e225d4a6c845f096612d41ac4031806600c44b64359806625b41a8841f12f2260438383be86a300cc4b6835112d100ce017803512ca255439d85a70e162584377895112aa0d2c20f897906b2259439d8033005e17145c78c9513011c2e4b2802f006a255439d870b0b8a169a385c35917111bbe66783598dde021c1ac89808ddf26241ac8981083e02a44bc435992aa1cd41ac802f006a21dc4c089550e6a15b44b285a792d211b425944b58e822552245c82d1309107e0198035083e2da213dcac704b209ea20fc72312c90efe4ba8665006300c401a85a686b3390c4ba43518b3a24621a3c2d915b90cb61ab8827104610b4167c90d213508d65f18401055a107a05cc07f01020ba46c2408d90e61e5c668408994ee021c53c406ba21a260a00ec01b003a00bc45340698c923e8a033c823077d006e4c8801b01190136175916080970b8c1e3921a8093011c2e9822b23ca134a00dc06700d2012c0358049009a022473b801b138a021c7ce89bc8037006c4de806700d2012c0358049009a02247ce8e768037019c034804b00d6012402680891cee1c9405c899d10f22684a0d8b89200e006c78889b08173022420380b9067a0d2c19f898d132a2684023832d134a009c4d68fd7067e26541a5898d067a019c034804b00d6012402680891cee0e746208fed1352240c0ee899a8173022405c93f5073a0e8c1e98999068e084e1728c411942077410d808305460ba2047c8791c9902365f689c081170f1c96e408997da2704044808b137a021c05489c48117012c035804d00d201240338c510fc6002c046808f0efa1fba044c08b138a02241098235059e20b44e042cf86c2539c42289b125fa3c44332801b135108d61a882cf1381084e4ce823504250d463a189a0868f0f7c4ca423581162714046808f015226f411a82cf8116271405489bd0e822682150cd9f1211084e73f89c08117022436e8213138201f44ce808b067a0cfc420899505c6011c414894f16e9022e0448213138201f44ce808d0116001c4cc83d90821084e10989bd0e6a0a844ce82cf105e0d441a3898d132a122c1e38d98859f0a844ce86dd10ea0b3c19e8351068e26344ca848b05c6104c1e38ab7289220a406b83090ace237c32b84f70eed0b3e109873f13790a861098aa71379084e044808713821ce410988731a1a2672109c6dd0f961e5c3b987711022203c6dd829b09e60b3c59c82a0811312d404489c104be084a044c4b501120cf436e834d06a20d1c4ce898d132a0f1c209905705c60c2455b835911be1c2c59287092269084e25a8089067a1b743a28047000e1bbc4ca82e310522dd46b389bf0ac6159c88b847704262adc42c8ab096eb26c404789ad0fda26741a5898d04560afc4d28b9113511fb61e3885321fa21bc2098ee502f24202377c345067e26344ce9057156e43f225ac9c5096a309c4e044b58e3a02340478745137a08d63c487f281131c740468089046a39d44e08745137a1c7425a8eb6888b21b422244b593421b740468089011e3e9425a86ef08fa1c6c3d787ec967b1b7424d871b0b722ee42de4b258dba1c6c8d483368e171b743858215042e032c00c84d50ee101de03b8a76964729ec6c98a6e8d6f06f435b8df324712bb61af8f3a955f09441cc4a27944e188430f88a0944f214442683ab0f262282420c86d1081273626c82f09373117c2cd49b7930a250c557497f90ea38f232dc06300be196a481c2e31336240c736497da2ae375c7e28cef15f5252e6ea8078927f05341cc450f85c6486a0bdc50d0a1e179a09fcbd302f605dc09f84d9017924ee9a5932d0669244631b814b0cfa2f72483c0170dca0f7246ac64110c9233e51f89e3142a29bc0738bbf14f6230e87d89109117444c44586630a5e3114539488b94ee198c540481d93be28ec50890fb14d51e466d08a528d3f2f4c414468f85e220a22ffc5611b5e237208ec11d162d04660d7834b0231033e2b085c51b2e16f40cd80ce892703342ca442d86ae0b8c2c389cc884b065400943ed85ca1c4412c8ac719c10f763b987770a3a136a1d7c39317423614154871485d30e4c1fd83f90031096e041807f0d1d08f607280e1155d) (ReplayFast.packedGroup 6 0x29dc0578a550d2202a4539832f14ea00941158418804b28cc0578a551056047c0448a7b14ee02a4539832f14ea0094084432f93e21efc5ef90c714110096172882b023e022453d8a77015202bc52a86911baa08ac20c868f0d12282403c8225004a298a115c54d0ac23d3c5538a62823f02bc52a8691023e29ec6228a7318ae28cc5228047065e1fb411582e50dba275c4148f4f16dd315e08f8a7b188a29cc0578a5506c203f452287ed065e30b41d882e50e2231441cc910b08490cbe5228535008e047c53d878912ae02bc52a869113e224bc1978e2717fa0fac3dd8111022e25d44eb4117822e134a197c5350f12255c4f885610b8a0cbc4eb8041109a183c2c9845f096d2b463dd89508fdb1f8c3488c5f13e1047e0578a5513e2047c4298a750efa256c522411f800e047c5048bbd146602bc52a89f1022e3cb44eb411f862627c451983df015e2954796810989a6275a057c69113e220ac2ba80af1412042404487ed0c1e001c02783e7023e05d45198f2d12de275c1ce836310ca51243cf80d31b911fb64158109011202bc50485750d2227c4003804f1c6e15346af811f02ea28cc19f8c6d18ae17345a38a450e0a14d42dc865f0d2d05d6043886f06c20f1c018911502ea3b9208fc82b0112021c53a800b2a462912084c10914c629ec6948924821329ec2ba8691231202bc50489f1125e047c5199243067e1fb40848a730d961c9470290c7203a1efc4288a75073a0e8c1d5804f113a00ac46e88b315a2457c4d6810f018a207c2bf47ed94f615d434891890fd9047e53d85750d22462408f87ed98ca29da08fc691015e29ec2ba918910f2291471c810914e63b4c69883b111ba047a057c6910aea1fb40578a7b18fe27c4645835b18de023c5228a7308da35da478c8f110a1322e34885750fda02bc53d8c7f231228cc5b0804f06ae322c01d8c8f846e4a6a645c35713e229cc3928f8f14ea325c46e4c7f8b9a0afc7248a73188a29dc43c826a815f1fb434880af10560224636c9d713e22914577c46d1e651fb62ba89f11056298c522846d0e762bbc0448f7514ea298c415808920ce29cc36e869113e20b8c1ab842d0fda20a44b18a3312ee390406980b10f5e2adc22c877095df11b44928a7a95831dec68848c7a116231c67641738b3a1a447138aef158205ca632cd091489206653987b513e21cac5049243041233fc40c411981ba0462134c60f04d1317e53a8a7114ee002c3a092b498af0b5c1f3881898a30b9480848cd97ce1a221e7c179079e0c2a107c8cd041d0c8e19190ac98932a3453e89db13ea3dac51b40c7810e0d5c43780c6962f21bc722483581ce3e0c41a48c7918e2c5a4c3c98713c5252e344894a9887173c1b2470f85da1c3a61ec0d10202426a61cc07919ce4422617cf93019d3046676908b017e304458b4c2d85ca09645b54c2b9a82309e023822a982f23ac48c428390de39141414ba78ac23d4a141c1c7174e0a0c6a44c1585c606d2604c0790b29300e36e8bf697ff07fc695498b9316282a5fbc7d50ef1079e041882903ce14825eec77b26cd2f664ea8a3116de290a554c7dd1cc9262e5008a1113964c645b78a0292230f1c8044123970a219c6a482cd02451ec60a885610ed70854033458d94861d0453545198a32291a29eca4713e61d0454045198e5e29f223dc83f10ee00a21f9c19b17b101ee005807a8513424c562428182ce18c2066c56300fe052c48880cd002e0a0414482e5065206740cc83fb17ba4eec28c860f0c8218fc4d3858d01ae16fc41782f4851303342b1814f09b21b8c78e915704a24ae4144898a864f183c417428187e611ea09fd11315521ec2066c14b027e2f74320891105e24eec7e283f317ee220429e825101720a0411683fb0332158c3068b31105202f436e876b0b1a03343a488110b7615141934bf7829604fc5ee864127760bc47e283f30a7a094405c839d12220fec0cc860f0ac62cc405e858d019a2144014413f8a7a0bc42b1819d0336375c09f8f1c8a7b158c1788081205a06740a5839b271e14f203dc07b15212fbe44c8a98827f052c1ca8fc509a237a409f806497cb440c19b4bb997a605343054b8f81a207ec1aa926321352e2e6ef909304a205346d94b758bde17ac4c0861711392336466872c95af158c56b4b45835a069ca8e891895df29c41128a3295bb093c0324ac194e6291420a84891c1e275a556c8df0ee52a9e5398be91489229e4538a42953b41345164a278d9629624e2c6cb14cd26de4aa891891fb23f4522499f914a2462454c3df0f6a22a44cf89ee915326dc3da88a893830cfc1608bbf137b037409681a1082126de4f889eb1fda27b21a3c9ef13e227d482589ea805f00bc1a3401b8036289a4d8c01b136d13a600d84e8847b00bc00d823c895300bc00d84a88e07006c01787028b1300bc00d85888fc300bc00d87e0814b006c052419180360642419c01b005e20ca42ac01b10a90ace00d82b2935b00bc00d8ff080eb00bc00d8074810b00bc00d80849353006c7da4299805e006c14c4465805e006c23249a58036400215ac01b05692686017801b196918ce00d8632933b006c80c48c9805e23224ccc01b005e4fa22c1c01b005e160a4cac02f0036391a4c8c02f19812636017801b2051262600d8aee930b006c8ae4981805e39f20afc02f02bd))) (q (q (ReplayFast.packedGroup 6 0x1b7441480a923fa1e2474c8b2707c91fd6713848b0cbe47fc7db8c45163a47f22f8ce270916197c153917d0ac609442f891ff188a47f443c87f48be31b7434784d917ee0f042f8483386c203f46804819a3fa389c9ed87352566002c245865f28ed205e24583611092197c1538833102e206474c871d061250940f88caf1b9d20ce24583610cbe4acc0058bb527b120660218949054e0d8436e88171d320c24414869f03ba019a40bd01b07c90ae674c8aa3167e0ae421b448b8916389a271c16d1211124610f90d88917124402784e32632241c245884911064f6c054881889c7122c424888309c64acc50b87bf804e158c20c44e3920e12447b9804e8923122c4248883092202a48ff44918916212444182a709224acc2b1865f0f7e488a248c0cd0cbe45f46f98063281e2e2a245c65f0922138c9598e270916013c3fa82a68917122c97893db0922138c9599319120e122c19f88171033257c8ff4817935e07fc60544e389c64c649ed8491015247fc699872f2849138e24592f08923138c24889070fbf436402744e38922197c71382a70ac6138c9598b31164e2b52271ce2723fa1ecc15385630cbe488a248c4910f122a02248c78909c5122e245849109c61e2427186650e3a241c4f78cfd1485124624586651c4e197c3a28a671f6e009c4f787f514d22f7c9b0448b8e3a122c3ef874514fa1b2c32f8e27054e1fd476684908feb03342b1917d166237cc3cd8251281e265c3ba893f21f245923efc8492226389c3cec2e5054e2a942b18817024203f441e85968917241c32f804f1c4e3edc3a28ff723f911163ef8bfd13d509ee5aa885304f62adc06c841309150cbe1af8b76860f291c62d8a7c84f70f1c43288d5060e25fc4298b551cce183c416827b15290bfe1e3897f1c7a214c5aa82e5065e11148ef8d4904a20d3c7b6842105fe2eaa222c2e51c7a2adc70880d90842411c46f90a0865f158c3209449028a3f1c4e68ad6860f214c5aa8f0084f7293c6858a7884bf09e46a441939046165208fc18b032604b2057c8611aae3b92044c6e504f50096057802514e2097c53b83071466047c02789f1014629cc0448a551886257c504408984be29dc0128a71014629cc43b94cf148a022408f8ed305c60d5c8b8430784be29dc044802514e20c1c52a900706c2028c6af8a73148a1b2c0f54307804a45cc538425f804a29c4197825f22e60c1a197c089004a29c43c4877d14f6111453a4307860e275c044811f009e009453889f114662ef41a594f314ea11143ce4307823e045a12fc11f009e0094538825f13ae533c99f886d146629ec1d1832e84bf0c1c087811f009e009453889f1200e097c5198bbd10da0d2c3ceca7b074632c2183c30714c5097e08f87e3009e009453889f10b92401c5c68a33141237141608c7d1c36002c12f8a7a860f29545228089023e013c0128a71125e1c0c53d844524bd022608f804f004a29c4497808910f60c1c53d94cf29ce45cc80389d70e3a29545318a450f3a29dc3c4870285e71ef4179479d804a29c4044917314aa29148038a6310f6533c4eb89f1014641245394307878e02264f88a330112282419f811f009e0b5c5de839d004a29c46588a770146227a044c39d01120c1c3ce8ca1050a1cf2044c11f177a28cc0128a7113e220ac0448deb058243244eb4307823e2f8c519839d004a29c48a282e306ae1e7446f8307050a25dc39e8017161a136c50c87f510ee2e342e486ee8feb29ec4f88a770f5a255c3c48775001631f23ceca33023e2ef40128a7113e20a8453b8cb106960cbc4eb42a186ae21dc0518c43299e264a0e2c35b16e20fbc15091b4823f047c0038a7b004a29c4497821314661e741b1835713ae282492181c514aa206446e8a631abe49ec3fa883314ed20663ce8357004a29c4109924306c60cf40038a7b146627c41ce83bb212632c453b88770fea150c2e492291f7907163ce835706c60094538811f042628cc0038a7b13e2173c2ff87f514ee07144ab8789058236dc61687ec8feb298c504802514e227c405188fd14e507163ce811f004a29c42e783630bfe0d5c19e821305ca29dc40c86dd185a0ebc6c283931072020c12d81c48f3b0094538811f042628cc172800714f627c43ce85cf1086211443b871d14ee1e2462282c114e61b7461687ed061636cc05c90728fdb0eec77387ea8f3b0094538811f042628cc172800714f627c411583bb0f3a25dc372868904b22f9c56385c90f5e210c42288770e3a4cec53b479d823e0094538821304560eec1ce800714f627c4183832f13ae4264653868f0dba29cc4c98c45141229dc43b8843148a17243ff8a62865f29ec0128a71299e21dc3fa422b85ca0c2c18488df1b6602e48d7816b00260054065421385ca0d841d88db9267e45cc3ce411f800e0094538927d023e28cc8b9925e823f29d4003927d14f6009453889f1065e29cc0518a770213002c6ae40af821227c2012c11f14ee02bc52a8691004a275c2e98c2a804b20ac08f808914f6009402789f104263dac51942139056047c0448a7b14ee02a453989f10e4a1b2c0578a550d2224bc5128a4514c6389c020848902e73d34052cc2101490096415811f011229ec53b80af14aa009443c8e4513ae02a451283b114c605cc50483ef0425042639d8a44804b20ac08f808914f6) (ReplayFast.packedGroup 6 0x744368087149a3b8c0228a8f004a054c52e82b70b922e344d18a10856f021c4558045004a15445478a6b0cde3204508835725e21c7423686cd0de9054e4368ee3008a021c079864b0b9e054c5c685b68313001c00e408b8b92387a018c01d000e00740c482ef004a2454027808722e6539c8038361078e1c746af8031056e0b5416b808b140a280c98282f583e232ba018d00729ce40141b080f310da021c02587470062161c35a8cad1dd90ade38e82b714863aac0f58a52856f03cc3378e3f1d8906264368331009e21b47718a39010e009451d81891d3a28ba0c4c86d1dc628e436680870ada173c5188b8d0aae30945004157947228ec5008a37247a27a208cc1470729036e3d784b100150296237861918e900a630e857b02ae17a200ec02914c2251c5289277003a0294012855102320d744fe873b03122a5c06d81ef14de30746668c750c32187448c86f50afa08867798990831300740238119014a29440148a6112922a341e48879082d04665288029014a00740c48a1701b62ed411081f1023225344c34119803a0b8c0c483570052298405280250aa249dc08c4221803a00a4052802506ae29842a892771f1249d20c4c01d06ae29440148a61014a00942a89277151a1b2c39186f4814b00a4013801d142e2a5c530927713fa02945978fbb152502960148027003a0d5c1718a6124ee4a6405281198b0e3e244bb40a5808e029400e835705c600a40138a17054e175499f83390dba1a7c10a833328fe08d2052c01d06ae0b8c0148027142e298454291e10dba2cbc34f8a6f085a085458680f70eca11f4592401d8052298493b8a51142a02944fe81190baa173453792990312009c4a48edb0039062605281190baa1734900802914de29445308c9d151a252406d4119814a28544f181190b9229bc073889f0052278c50a89fd068a029408c85c914de039c15381f6823300a405285d70232009c597894923c10466528802914c200948c48d2281b714bc54b40a593fa036c0528a1500520d8c4a48845023229ec0c49299165e07bc8f0418980520a9c027894906c6011c530927714a242245978a6f1db600748028a3f067e15f44318094803b29bc54b873b150a2d6c90083eb199a38ac25b86671e5e007208cc0db0052252454b8a510bbe14bc05280db0052252454b8363008e285480281ef147e0e1c4e08a6e81b702940148027004a298493b836316f621143a3887718962a12052ca150052298493b8a5113c6029451f834101b62a3401380250aa2046416d89fd00823bec6ed8ed51ee2045208cc02914c2009c01285511a322a3206dca1513c6029451f8341070e29440148a6124ee251c4a48a97067227f448582c101b600940718a2b02322c7c53741199a3a2372071c55106820b5c81b8221023219cc0d180e3031108863dd852b184a327c37587e8823315444a88afd1446259206dc02912920ce459788ce814b29446a08a970e6600a4530927713fa01048028b5b096d00a652881190442171405280db056e231c51280290c921a8c23e8a8d142a1b2c5cd4119814a285415b8a8d0d962f5453740a581b602946218a84814b029453785c501b649cc4fe8a3f0442278c528804105ea197c08c8afa85eb08844f180db014a29bc2e29273147e1a444fe834b10760adc6bd8c10814b0adc54686cb0442278c4a3859d0cca294499887231e9a27f402080a4856f036c15b8a1714290ade06d874506262c7406d87070e8a088423d85c505e9036e15b85c50442036c2b680290b8a15b494d40db81b60adc33682b7044215b45288b5b152e242c4fe85c513c60d84191837d8ac212ac2de819b0fe90c8e23e8de0856f0adc8b98a97121627f406d822113c628fc1a583230b0e0b8c1ab897700f229442fa804103fe3252191ca6f01b608844f18a150672039c36e8bbf14f6158c6808a15147e08844f190fb009d0ade4fe9201152e08841be8a6f01b608844f1882b056e1ebc03d86dd0646158c20e8a15068a039c6818a2b019a1a3c26c84730ef2095c550432381b620ac53782b700f61b743d78a85004a1a1c1918a1506b62c8c496847d01ba31840a88405116201e426a84c724fd0c8e53780250442278c8188a84856f08844f182b7142a039c44f822113c60adc50a834501b6158c810883314550ade54b87350442278c54280db128e29445ad82b70ac62d6c54b8735150a278c74b8de317fa117c23e924112d615c215bc0250aae1fc476d82bd056e162206dcd9b13fa036c54b822113c617e42b68a8516b6222c3d540db952e2a3438f8e9301b6444c2b694da81b72a3434884ef0b8a036c3a38cdc81b72a3434884ef04422a5c463863f01b6033a110c221151a134c1ae88f905c6035c266802512ee07744cd8b0d14de307406e8557266216a2110c84709a6392c1ae82210ba61d14023888311f20b8c08b80d7099a2b6c8838ce9064625dc46f89090d7215941cd859b259a3fd45d88338913f2efc0124847a6e2045a41ec03f18312066718909a89df13bc54b452f950a46242978cba8f571d0474b87ab19750a8e1518fde902f077410d47f5820a320c57045f18e8e39e2245c5f10916211c713448b80864acc24583610be2023c9ed8bb323fe34cc2ad45f19032010e2f88e27008625248fe8e270f12359440b45f18be2389c32f85630fea)) (q (ReplayFast.packedGroup 6 0x3e0ac8035200e030400780f3804a186c2ba8d5f17d61e2463d8a4c801f00d406081590aea041443d8027054e401499f8361001e03cc14f81c10d520ae48679292801f0f0c8c083c5214a13449998829001e31cc03f923705a104162ba815910f6539c38e933f06c2030410f880503e23594079c311061203cc74c4035818215d40ac80350b9207bc0828025004e0a9c58986790ad2013c2dc8bb5165e126c74c821f01ba03042ba880503e242ac19e83571a0611aa082c61b0182056401a81ef1fae20bc995839d11b900d6060857504fe29342368105006a472a082c0c102b204142ba8027054e013c1108bb5043e078a13fc5750f122fac01282a701822ed42ba8027020a056402781e30443011c1ab81c5085a175419c41e386ae0b8c86c8bc11471071617182350d3e0854650410582b204140e285d506c6211438e81e30aea0a9c0278df104fe153c3c48ff7145a247c4f4846d194a3b6c179862f0c5a213c1d28919114a19dc110427f9462281c4f783a31f59078e012861b06c6030499585751fae0e7411541c58aea07140128d5f0c361b9c6598bbf01ce0ffc8e541c58aea0a9c0278105038a273c516891f14621e243998702838b15d4153804f1fee0416060857504ba277c51d8a110b6a230c53540c38aa215d42da81c50592299c4548a068183056443b94cf0146030441180c30b922e3410e81e3020a02043408efd21d5087641185bd0b7619fc77e41e382b2028c43b80c30b922e3415b80c1104a15d40138025299e212410e81e300fe44b48ca830e83c7172443b838b0a82078a10ec8770b922e34a678cef014608744218b3b104a009c18088df03fa0e6402f827f0cb60ff47de87fd0a820abc0f1cefd00322d4487f40c3818220940ac8877299e028c2ba81e301860d5c48681e88187056443b82d902b2028c43b8575004e00945f5877b0182186c15b836f0dc60e1c06180830f9e0fa440884db27e1078e0ac85750146009c012861b03c61b94150836e875b087c5f542b781821b242ba81590146009c012861b06c21544a6a40c18aea05640518027004a21dca6782b7075a2d2c1b09007018221dca6780a305420b8c1e443ad856e056443b94cf014615d41d685c9070e0a8417183570793205c58686ef12190e1e0ac80a30b9215d401380250c36154443b94cf10922fac3bd80c307d20f241c343e980c6496a1e4c2e50aa2424c6c288df081202fc75f42d985b220fa1d6c159014621dc5c6883f0aea009c01294cf018303045f5438b8716020434086c5031a12bc997438b803219fc44342b782b2028c2ba8027004a186c03f82b71be620ba15bc57502b2028c013802510ee0adc1b08d4105960e2c425881487171aec2a18936856f01fc041857502b2028c01380250c3621dca67838b0b922e341d68dc3056e197c87586c70b750ade2ba8027004a186c2a885e91a020adc02743ad80fe020c00b8105094216f4380882e871701fc041815910ee533c2ba838b05b20b8c1ab91a1020e243216cc1590aea028c013802517d6030e0ac80a310ee15d401394cf0183009430d85510aea2cdc2bd857907fe1ba423687950182030c4108a0305b226b21c5c57502b2028c01380250c3621dc978836f17d61dec408829b0ee50e1e0278b610f510dbe92493b286831dcc8788814867306ec07b812c859319bc3f2421b8e82467a0e2ca2d1afe28c2011c35b07de071419a8333076a24246f488970435007e011801f0afd0a76212839883cb280c5249207149505c675088aa82b305c42ba81e502b20b2468a8745004e00942a8835b0c4a53542bc86e9109908de5b0804e83cb08dc0f2815902e221242ba8625109a21443bd839d092a310405f857b168215347ac82a7218615c211bc1e50aea009c245815902e2212431288f119f507960ac857503ca009c11b930c83cb05c40f28341004907962ba8b2f043e30ec0b8415982e218941648339004a079414e81710cc615442038625109a21442f385e909ca056413a8d231246292445086cb11c230941d641e582e20ce401282c90c4a07941a0429d9a46280a0f2c8790e8a2134417877b0f9626bc407829d21f208640f28774868344ec33043398aea05c4312884d105e1e24013894904ba0c8c72a42c982e2189419c82c900490ce62ba8027054e252499542c98c4a348c5168b61009e15d431286630bbe21441ce8d23145a32fc0e589d0856f21441b4836f1a3250320e5c363045505c60e58171056e2a04164857516fa29942ba82a7009e291c3998ab31266167424582218a9e1e24378857d04422692191cb2f004d0b2692981cb02e30d842ba803b02e1072e2ba81cb02e3009c012908d02e1072e2ba8a3512922a040e58789004a0a9c3ef42b7804a072e30d81718aa231ec5234153874e0fa2079d09900be3872059c171039500c600e886d01e600c40c4815305920adc4368ee30165003e5e986dd0cf619f42fe800e856f0adc4368ee3008a2e342e48d5f25c621b49788b8d0b920b8c1ab808701e61d1c2c38977017e31c215bc86d1dc60114027840701e60c8c42185c91abe47741c582d710420adc41a8eaa864721b47718323141e53cc4f24323867a21b47718045004a021c02783d901e620ac04a8231176a0adc1918a5b13ee11b407143239b1e4b3a15bc9dd1b1e274a0a9c189009e) (ReplayFast.packedGroup 6 0x1340aa86dd0859086e003801d0436101c153804d02aa003c5298791004a0d741f083e914ba31e411543e98e8a3a441f2c47d1b210f861ae8007003a0a9c02681550792003c529802505d6206210dc2a7000e0074007821a82ab001c00e800f054e055410dc29f145d0556003801d001e05542e4836525be0554003801d0b920d94175800f009a07bc52e89ed06ae3d241608acf0dba0aec65388df0f121fb20aac407000e007402682a706ae028c05481550b9a0cc42d6841882ab001c00e82a7014602a41ab804d05d62eb45c6826b10061fec19880b51219028e647801c809b001c00e800f13da0a9c051804d02aa17241b2800f1482296c52e8c070435055600e800f2312350c0078a57080e09ac0aa404d800e0074051800f14b60a9c517894d06b601348c481ff19ea297468a808f0e3a4882051c2a7000e0f8400e800f14a6296c4f68025105e22bc051922514ba0b04520877f0e824dfa051c8771482296c05192f114b2125c27c43e1803a462441743db854e35421e4cbe71e550f0e3718c3c875b184465d8bbf1485069e007818881e7069c079429d853a0e4a1c3c47d23da365c53541d18d9a34dc57a86f30bc213040e8882115f200bc469436f809e28a219dc4c1097626da19ccd870eee1dcc6c2851d05d10cc617183370126426a196c89b11e50c063b9877121f2473205ac6e501690be610a89771b862d6406542758af2160440d8555018a22d4449827104ea1bda01ac03509850b661d882e51bf90b461a982e306650b266878de9032e05b400942bb85c61b741a48dc3042a09644dd82e8856b1b3c15a42b985d60ba4271839a855b0ab40ce852300310ade27f8ae4855f0fc461442a18f26226a14fc3ef168630cc4848ab4831b0d4c17191ad086611a40c688b0841f05445ae80e082e7070c2e8804719d104f62bc8581017e48d42bb4025804a29e44f8813d1059058e0b1899c827b1d0c522411b8eee1dcc972851d1f9d03860a88c08810b3a64388405b8236016c50a8031010e284404285c50591021602d8a15010e28440188a0b065a016c13e8a1480b7046c0708a0d1092156402d81730b9e21dc421820f010a04f439c82f91acd02160708a0d0542272c08d820f010a183c4638a0713ca3fe4702891714123e9c30f86211dae3dfc4cf420f82e645cc08d408581c2283442485590236016c50080850aca1b8c6808aba810b05cc0708a0d1092156443b873913ca03845068a011ff205cc42485590542046c2e788771406210c348805b188a1c9436589cb1e9a2d8402785ff140e3e9c2448f7f010905ce5018a0b0236038450688490ab2279415089cb122e05cc50385c5144a083c32f82c32391083e15089cb140206bc070811b1af6231a0b9c0410e4a1b2c244866502e5046e14f80e193ca0a844e58a03056e28440708a05001e00c45778a0a81c3280c4f282b71422083c50080e10542272c2b0856d0236282a107c0e1041e21bc43c8a151422003c15c8a04841f038410780870e8a285473c82ae841f038410782bb1422280c15c8a05001e363c50a8a0f05de05d215dcb530b9221ec3a28b0e81c30aec018800f140a1c1c2e7900501c10aee15d82d9142a0c0415082d114160cb60038a0113ca0a8428a89ca86030b6450a82bb05931f8c50589e50542280c164898a85b30aec505820f13ca1cd43c48a03001e28140bf891717fa35f43dd87bd004a2294066897913fd0aee15b8a10841f0adc508820f057628140078a1500620bbc5058bcd1ba50b462eb827c8577280c10782b7142227948b98a0b05762854164c86f1c7a283c982895a85770adc508820f22e6282c1b080fd0f120aec6be80250ac634044148321109a3a6430784d904ff24f413f42bb942227949408a0e857345cc50583610542171459a837d01fa285424d87891afa3a646b68024841f0adc15c8031001e28142b680e1940600c40078a05142203843c4820f0ac6536431b813d0f3a4d22107c2a11396281c4f287410082280416087dd0df63e9c63e8edb1efe1ef410740e18542272c503803113ca280416087dd057628243378c9f177e3d2c7df80e1022a1e2460d42bb854200c40078a0513ca272c0208a010fba536409e845f02421d8a15cc2b9140a0adc50889e51416280415089cb1406262c2b0811a85730adc5058a1113ca0a844e58aef14050ade04380a914290abe0078a048543134c1b182a1108617345018a05001e28540438a110062282c29a8a0717220cc401242a185420a7e14f8a02854328140078a15010e28440188a0b140614d41508bcd23921a5a150ca05001e280c50a886f1402021c5088031008a2cbc5058a050a6a245c98c8a0706763b6c34b86230c4e2db43f0429f940a003c50a8087142200c45058027179a374213fc4d90dba0f948118dff089615cc00c422185c62b3a106c20d07b60c5a0f1cddf15a905661a985430a8246b448d4105834603ce1f0840c8183161c196842e806b223c476400f806a0d8c00788250aea030401380c38dc21b7c0658eee8183056401a80c103de03ca01ac00f006a078c0128575054e013c36e80c3043e1b2408286f108da436451641e3801e00d436e83ac818703045da40358aea009c01282bb0aea009c012861b01823f5c4178035073a0d849958bb511ba030a01ac575004e00942a8861b29be))))) (q (q (q (ReplayFast.packedGroup 6 0x95c815806b056e05f43b894a70692370c22a8a53093e147c35e85d50ecd05f626584cf001a127c87f86810b921d8205dc0d50062003c0218023054e05ac52c81470dba2e0c3b9877915ce2b1c02182a705ca0d246d9829d08b202ea0a3c6dd0f9621dc3a289c30e26051c38a416b81aa00c4007804313da249c011805b054e2e0c01286fb070a5104392887702d628bc1ef90c71ff20cfca6781910f5e294c46e85c916120eec3cc85431f7a20541c5829b04e505ae10980d482d3003c5e54147854644343bc41418dba095c0048b010781035602180d5054e0b941d88db92526237c6d98393108246bc0b58015084a032a06ac007003a003c0218a2f14ae249c153802523121d34011805b06d2350c6be8851073a0ea41d582e501aa357c4668a530bd2179c818813109ca274c1ca8ac512320d8c20188bd11d60c2c0bf80cb027610fc07684c50a1a16a206ac007003a010c153918910a20e74067c043054e072c46e40ad945e184451a404d8aa23462021c04d015a15342b1802502a2343c6f4816d026203540218ab71e9e050468d404381aa013405681511bd2158c6878131073a00942a680cf003a2e8c68d8043028312e42f740d5809a02b40a88de90ac6343c0b68013031608b416485cf0d7e424c27f84f31a3502b60b4804d1662035415c82f10d1e0504056814d0eda0e4c0a3817d1556448a0bec60f073a05f4329835c82fb459c32c414782d22cc406a82b9028e37cc34786dd015a033c011805b05c216640c985cf08ea018c00382d90a8903560b4804d068d033e0b4804d00461584598817d019e050418340cf8ac217146e0805f00c2112c06785bd0b72145c06a918b01f232da0bec17d0ac22cc40b4804d0362019405882ad068f0ae4183c2f119a61a3a15cc2e51ba90ab60568dd50dc6133c9c441b1809a15842e2817d077209441c98397104a0bc495c8abf08a606c20bec56102d21d7c680416985ca05a207fc50501fd05a60268e171baa0c1c0708007009a385c6ea82ad02a205a422680bc82d3173c2e2801d0086013470b816902fa00940118dd5060e0b84156825101ba042c0cd8347189e180415c435d90a200721a3c04d15690c1e026816904a2352400e82ad136a0e52156c169009a385c5b586dd0ede05446ea817d04ae09440a080ad028e019400c80b1060e448c27e82ac860f013470b8b6b0dba05446ea80ad02d209440a080650162095c0a380190ede05f40c985990b9e13ec156c4a30d0e14920bec25704a203348be91570032146c7f38bb90722359a0b4c04d1c2e05a41728dd5015a0e6a0b4c16902fa09ce28284f70ee905f602681690e4e05f20b4c04d1c2e05440b4417d809a2aac032404d804605f401f804c82d321742cc404d82fa008c026838f071a37540b48151029a02b40a0819520722dac1c182730eea45348a8806484e7136c13984f70b3105f6026838d02d237540568383252505a6026838d1baa0e3c59886e50ac6109403083dd055a214c0b4817d15cd05a65988561055a158c0268425071a0abc0b78169004a15343728dd5071e04c457b84b3097214441948e270bdd0ab6026838f1662158c1c68dd50dca0654011903910790a966be9112845b0964116880681631714600404d85ca375402683b125263384058844c809b01340128007003a008c15288230a9a05442b08c2d19c20e7484983bb07da1ebc8d89039031e0ab44038d1b097213cc19480430bce18544278789150202a418343298b9e1afa156cba300390a961728dd500462cc4680844d017a06641529039055a09441c08dfc855b36cc3ba914d21250a963b78db3212613dc27a8598809b008c2b180cd1662013420182a51b66424c2688d52809b158c15786d309ae18fc8ab860d22d209441568399104a521a011c2eb009a008c2b183291baa2e4c7958bda86530d5c0118045003a0bac0268563105203341a386e10dbe053419483f9001a0c9c7f3432985d64d2c19443478046011400e8bb3043e0bac026856310521b24283402380460622170c1510ba6124a0aac8bd123104364f78a431c8229aa055c0ab003a021c005838923e22e543ec40ab803a021c86a40238156055402682eb062604342ad8879004504360558155021a212401291130c2a0d6c5b883ef009a0bac4178dd510a20e74687931f236902ae0aa810d1092009402680ab111621ac88988830c2a392c65f845a815704340aa804d01560b841a3829f00490d1e618821f14fa27cc392892885c3087c0128d7d1d9a0c1a15cc35d14c902ae0268357057202ac3cc909321290ae60aa82e0815701341758b6b105230b45d892cd05722d8a051c0250792185442488831c96028c0558a8e8147212405190d516660d1c343920d24d60e1a1e4ca81146a29fc53e926b13e50d76496923a859f14f44f9919f14690a7e30a882e84370bac5674155821a21240268357142e0a7c4418e4b169a107208dc7070ad9043602681550436046c383810d0839046e0aa88490436013417583571886097454490d502362f04547411ba1aa0d5c02682eb0832208c0a88c2d0e1e07fc08d81dd11a22b9c773830884371f8c0aa804d0b9e4c343c4804d0b9e0bac5d6841d0e3a06d426680d7077207c437c9123137105560268c430ad901361ae821b054e01340aa83c905d60d5c167435d8436) (q (ReplayFast.packedGroup 6 0x3451a811d010e14f409f89f31156299417b8a4714ae24cc55980a50582212463a857d02ca333431985311ebd02963378029199a02942be889d1de6316209fc11d001a01244ec411d801a276400e800f14ae042e0068c2681ab1f6c0124099800e1aac0274023810e0074007800d000e013c0118a2f14ae009c6c48b608047021c00e8047001a0c6c0118a3714fa27d44ed80071ed6013a011c087004615845d9801d08320262021cc0502bd008e011805a801b0034018800f13da001c0278a2f07460f64021810b13a60d2c06a800d0062003c4f68a2f0086042c4e9834b0b92001c02783d901520d94a398a58821707bc43b94ce80870034018800f13da28bc021833f0696016c4e98031001e00347cf887714ba001c0278ff7145d010e018800f001a27b4003804f145e0e8c1ec804301520352021c00d0062003c51789ed0086016c085835714a6009c1988e310049042e018800f000e013c1d183d902163e7a021c00d0062003c003804f145e0e8c1ec8043299e042e43b80d599622972021c31323b9003600385cf00861c1c43b8843067a310c1b1805b1be20034055c007009e016c16b90631a063a7c83040438062001c2b68bb5008602ac518891f145a27a43c482f3022e273c0858007009e155c76d8d93177e120406a410b8b9e001c01285631f2218dc9a494d8815702ac021c56d0b9e09740218bad083a1d1a06ac23d05ba1b4441040ab800e013c7fb803080af22ac1a589f88087001c40e804e801b21dc5a68707000e013c018831307ce003430784d3281a001c02782d710922d84021944280470c4c2698087000e0c4c463860f2886001c02783e705ae008c021cef513d1008e043801d000e08da006c5c50ac21654845811d118d001e0558023000e00c4007800d145e134c055800d139e010c51b80571462008c02d80d5004a155c38c40d5800e00c400780ab001a28bc2e782e51092010c2b1863729b220a4228886b10ee1c2a006c213000f001c06a8087003a010c0068db9163a07c4618821f0e3a1bca06ac057000e021c00e848b001e02ac021802300b628c451b8a2f01aa23e45169419139d03560558a35008628dc02b8a31153a0092003c00700ae010c006813e819b077c7e540ab819a0a9c01280571abe00340218c31080e008c02d935f26c219bc728800f01560c542d140cd80ae010c006802326c200340218023276603342448723001a010c61880570046016c5998b64819b00340218a87019a2a24a7989f4819b015c0218a67080e0034011805b019a173c43b884313ea0cf45bd93b313b6039c5df80250c6e0f2ca6c40cd801a010c5438087003a1e0c02b8a670046016c53e8d7d044a009447c89da80d7229c523405780862ecc00680570086021c00e806b0133087c618892880d7003402b8087003a003c02180231862016c24b8a5918d227b202bc189001a087c02b804318624354494405780ae003400581a714ba27b45178d811ab9015e006800b0086015c2e285c9176601ac00e9241001e14ec52e406b854e003403540578086003402b8849008a0edc43780310be202ba02bc043003a003c96f856d001a49043d2801d013200940668b2700ad033617280430046231c161897d0d060aba04cc00d003a087c02182a4811f03544ec40578ac6174ca7583d08087010c006800705ca007404785cf043e015c01282931f21015e00680070086023c8b987070046016c066801d0016213404c86210c3e0da40a0805705f622aa02bc02300b6023c1b4800d000e0074021870722e6002c426861f0c4205041ef8bb520ee177c307805709a61f740858c7d03a227da0a0ca390282226202bc007003a3594021808f0b9e015c090819280af008c047804322e61c1c2b6825b16f2173c67b8197198e41cc009806100ad05064f4891f1476386408dced91339042e3f784110a4e068419440cd8cde0266021808f22e61c1c006800b013228c44f78a6b0b1a31f204cc0430236023e003801d00860b9400680cd07620d840478099154a00940f68d7d14fe14f45e0801c819b001c00e80230086134c172800d0152002c4418147028200942b180cd0f3a2a949088e7902421b7c0858a1e828f29fc1678a808283001c00e800d053d03562458c8d14c902c62e28561016230bc2cb40cf8d2e1a6429a8eba81772f64535406b90de0edc0574043834e0034021806b003a00c40438a5714ba002c710406b9292010c517806b001a296c0058a5d0efe31f44f6406b93da02a452e87411481010e0358087003a010c1539189001a1fe2021c043161601ae0219007148237bc52b89ed14ba1d04006800b14b64adc00e92611b05010e011805b14a60a9c6af89ed001a296c52080071292007452e87912502295c99f8da6801b0354018800f00860a9c011805b13da05ac52c814714ba003443d8a2f07be0cfc658839d069208ac067883907b6050410c8066801b0354018800f008627b401182a702d629640a38a5d0e6a1e2436e806b0faa1f5c00680bb05ca084c51780b905821fb205dc04301aa00c4007816b14b21b74680802300860a9c06a8031001e05ac52c814704ee0a8c12c806b0fae1f5400687af13da297439a87891b86019c63e8a2f055e06f46b293b480d7008c02182a701aa00c4007816b14b2051c36e8b83004a016c05d825904a2) (ReplayFast.packedGroup 6 0x1ac04381170126003402280250cc62ed4222877d26e500f606092f0805b00b44f78a31012601ac0438a6b000e013c1ec803d1e5a275201ec099005a01ac5188093010e27bc2c68a43000e045c53582c1021a30fc3d7800b0ef61b743b9822111be02946208963007a3eba04cc007009e00b451883d900d6021c53589ef0582024c495805b12620cfc5fc9037013227541b18117148616345298e410f5e002c3dd86dd12a211b46258025007a3ebc2368ccd12d204f204cca310126021c04c8a6a80d700b4049800d000e0074007806b14a6122c08b815b017501ae0548007003a0034035932b0c1e036c5978b1481b7001c862406b800e024c0128615265500b60068007009e01ac01680db003a04fe8c4800f2a0d036e0358087005a0094049866501b62974308817081b701ac06d802d004a024c332812b8656184406740db810e0974016802500d6024c06d8a2d0c6a28ba06dc06b001a021c12e802d004a024c33280e3010e0974035802d004a024c0d080db176a002c5908635019231f44f540c3904a030a06dc0db16f601ac006859d010e09741b1802d004a024c33291150c1e1a5c5df858b01ba326c35840db80d600342ce808704ba0d8c0168d5f004a024c3328007009e036c02d8c251b262efc364847d01ba038c0d08e0d16ae04aa092c2d7024904ae035859d005a009400380db1b2611f46af804f00b6309436488291d723a62092cd5b06ee0764447899504761cb2071c69d0d3218442c540db810e0b8c06d8acf06c6001c0168025177e03745868b631b26085410b8be30802011c23e8ca328fe063c41b81271b9a032a06dc06b0b3a0d8c0438007005a00944118be7008e02945df80dd161a2d8c6c9821717c6100423e947f106e35ca052c82305c60d8c003897701a6032c55b84591bf633cc1e68c40805b01ac2ce800712920294071802d01b6011488b813f0dba253c0e28047106e51fc5e140db84ba003400380da805b01ac4a480e304ba001c006802d01b700743c48590805b024c332800d00d616740718949014a011488b81410a9a159c2b785a10b4611dc23e80dd008e2ed401688371e8a04ac04080d30a922adca7e402d97a601142b388270dba09740068093108a019c5eb80db0e26240422287d5024a1dec0164141808a1b742ce8949064220a474c84d90282167445f81e708fa461c73084788283011426c86dd094a25ac54d8709230e259c56640e380d62524052800d0b3a05040b080e31ca905864df813e828301ac4a480a50b3a00344418e32827f088402240e38b3a01ac2ef80930cca001c027805b23ba0c7c5b3854f190e41bc8368c2501da0ad2052c0930cca1674003804f10560cf41b1835700b637c416b8d03046235e407380ef0a9e39844e788ab13920584612906f22be25bc223839f053101ae0ad80a5001a158c0038117012619942ce804f01c61b7411083211052016c74c881d0212183c65d806a821313642b18f1d04fd038e0498007009e0114920800b003a2ed422293ce814b056c052805b004a155c0038117012619942ce804f103a40c479389cf121e229c7378edb0cce1f82052c0a50dba001c08b859d05c6161c38840a5800e045c2ce841d014a00942ab859d001a016c07389cf13ba056c35689c90fc61df408440a5804a24b4049c09306ae003400380a5021e2c44003804f01260d5c02d82d7001a27cc51a813f150202941a58165028214f40714165a28e304a0a0c09306ae0034003813f1502029408789f3146a013c55481ff0282057e2b085c50dba2cf45a4413f827e008c0adc087015302a400e413f801a02940038093021e29941ab822881270294087800d000e013c09f809314ca056c5408087003a122c0548e5f1891056e006897b146a27cc003804f0582024c53283d9014a0d2c087822908160e7424a8c4103e208bc0ff8b0d0bea1c3c9794093800e013c0068a3507b202944f9834b1266024c53e87251ff2008c5408e8d0582331423087f108224034159850b03462292049c00d000e013c51a89f3014a043c01d8a810a7a024c02d8aa929e607fc53f80e30b8a15840588b3d0899038e4f98007009e0f64a798a7f148e24cc52b8ab3165e038a049c00d00762a04052810f13e60b8c3368ab31f7629fc36e8d6d0442370c2b58ca70126237c4dd8ca1161a286460c414785c625dc61c909a827f003409f8a7d1036029451a89f3069624cc003804f028e2a04160872b07b23a3437e86ff08c21fc42058411040e142c2758855034625420a3c00d027e29f44f980a5148e14640118a650ffe155c244805b004a2ccc3df8a7e827f00ec0068a3513e62a04052834b000e013c09f871d028e056c00e83a31651056e36e871d001a2a042a680a5021e001c027882902b620dc1108e99155207fc59e8a6505ee155c012864109b24d5a0adc00d148e28d44f9854d014a24cc003804f07b204bc110911714ae2acc02d80e381c600920a3ca8114fe002c7a0413f801a28d44f98a81027e0506a798a7e827f00342a680a5021e001c36e814100b604fc0ff85210e2a1c5c3eb80192546126c58841418a9a088209fc00d014a28d44f9834b000e34ac027411d8f261e54318815b183e2fa2052c00d023a021c4558a3513e60b044ec8007009e0d8c02383d9014a173447d805b05ae0cfc4de83d4814b))) (q (q (ReplayFast.packedGroup 6 0x2894003804f13b627d47848a668063003c011802d001a10545129173006227bc4e489f3091249b2018c81b001e008c016800d082a28940188fd513a900c640f8007009e4d1c016c02d010e007400683610076003c02d87bf0ab500b60068d41163a1c740079173010e007451283610076008c012802d1036155c4958a6714ca2f1c774805f13dd00b6006800f144a0d8401d802522e6021c00e848b082a00c44ed8a7d14ce320402d81470e1e07740164031801a003c51283610076009458e871d22e6021c00e848b00461054003804f006224ac53289ef138a3094793805b1042051c702907f05ba0b7c387891903fe25542418b6880630094013d04b0045003e0068361006200f4007808710f200ec00e8ccf004e05a2007c00d001e0f1c43782ef00620122007c01d001e01ac52980310916008c01e825d0f121ccc6f78a57124e001c0278bfd0f7a1ecc3dd89ed0222213c4bc8c4d02a622b44528f4b0d3a06040c185830b460994744406b807a097400e800f0f12008c39980311bde295c3f4800b06463f0201ec031001a00f4007801d00fa0bbc0128551004609f42eb871d078e21bc1b081eb0d9a01ac089800d05de021c0188175151d01ae00682ef006205d453f403d804600c40068361124e295c4e9803d010e2c7401d801d144e1c744f6802714b2423402fcf4d20fe38147fc8007009e3d9c44d8c0512a100f60188def14ba003401e801d00fa071c38e82b10fe61dec87e403d806226ac01880231bde29744e98a57124e00341b08007009e25e401e848b14a6175c34e8845034a27b438e80411e160fac452403d8062295c011832314b64a044f64031801a001c0278031200e4cfc00789d313da00f402d925505ae35e41a28318807b003499f900710f600f4018800f001a4014011802714b2022c0124023801a008c520800f003a0bbc043803110de0f1c024c175015d008e0118a430b8a0034512827d1b36008c521800d008b0d845a785c50ac20124336870506f9008e006802322e6291a011c00d00461a440228b17018d011602280490046167420e4049800e045a022c00d008a391443c8d9a808b167400e800d00460d6c1898d9b0ab6051c3df870f03ba0094016d1a51881008e269805b13d627440738345000e07da00fc99500ad00360068007009e007c0118087003a011400780a8804700b4005802304ba007c0498045004e009402486111c41012600f8045004e008c02f8b470091017e00f871d008a009c012802d00460974049800d000e013c02f8a491482292c80581e504d6290c3328ac301ba0eb202fc01f008a009c012802304ba342c04940458216008e00f8bb3003e00b4022801d00d6008c006805f01320b8c0038bc1264d01ae022801d001e00b400f8093001a001c02790d50516220c03580a30b8a2d345c6833d00b637c416b831702ae082484f89c8814701ac00680451106007c003801d001e00b486a828b01320d5c17180a325e225cc7db406b803e003400386d6808b001c027806b00b60b5c3ee802d008a007c04390d50016024c0068df1058e0c5c0ab80c10dae026410488c7139209a44f5406b810e007c00680070dae00b402280250156007c04390d500d502ae016808700160114060406b805a002c1ab85df003e30c400680070dfe1bf40ff847d161a32845f181990d16365c0838146805b007c0358027004a00b4049800d0156021c00e9189001e13b451740ab803e01ac0168027004a024c00680ab0cc6184405689d314ba06bc07140ab8126009c0128663001a02ac0678660815729742c5869680d700b400f806b010e02ac2b086890e8e10640588b4f28b601e2055c06b005a007c04c808706ae1d1c20c8147108a161438781dd24e901ae05580bb003e01ac73c40bb803e003444180230157007c01680990f7e00740498025003e001c027800d0916312430a923b0aae41347cb89d11ed628b204cc0071be21f74055405f800e007c19e8357004637c40554049804a357c049866304ba4c0430881d525fd00b61b1801f001a001c04c802d0f7e02ec024805f0832233455b882310fe339c9a08ca081770034003804f003a042c09f402d800e013c006801f005a007400784d30153009c517918916c100b6003801f0132003404980870092097401380251c4e00b43088cbb2549026600f8b4700d7008c3a3402da7ca296200fc00700d6021c016801f0f5e002c36e809906c60afc6f880a9226a017e02f80d308ad02a6003804f00b60b5c11c82a311be0ddc8db839d06b10266035802d01aa02ec04c80250152024a060c093004a198c0068e3b0c221a4c0678ea080af2dd430985ea803f00b403580870126007c51d88ab035e293406085c50ac2015c4fc8041019200943318ea10c1e204a06ac5610b8a0c8421480b1118a126c03c40c9808a19044828321041d030600f80bb80d6021c0168a5d01260264330802481332cbc022401f805a01ac0498007009e026405d8b47057e1c7402d844501822cbc0128e210c22198c2a88fa1184a007c793813913220aca060c0451b02035406440bb80d602ec0228025010e0264049800d2616198c07180cf035e18444e940bb805a02640498b2f004a02a6331812a814b16e41f985bc813300b403580070b8a158408b809902be1b741108829118a1c342134099800e) (ReplayFast.packedGroup 6 0x50e0a18024842717cc01242118c7e0092103c643004907de323802483df17ec0124145828a00920a5c14b004907b6301802483d717f401241e78bee00920f2c6410049078e322802483bf1a1401241d98cfa00920eac67b0049074633c8024839718f401241c78c7600920e2c639004906c631b8024834f135c01241a18d0600920c9c4c90049064626c8024831f1344012418b97a600920c4c5690049061e2b1802483071b7c00b849b117d060630a8b608053154401441298ce204a20bfc5130a9505f61aa89028173315405c41758fce08f2010c021135105ce03189a680470bb4011417186be05ca0b5c6df236d05a636e83be82cb0bac17441618ac221c20afc3531161056e36e89ba82af1b741e041558c1200920a9c60d0049053e3128d08828f03648c74007800e3bc20a0c00723c504fe0038bee80e7001c039413d800e4bba09dc007083d04ce00385a68257001c78a4119800e26c208bc0070969044e0038f308223001c5cc410d800e1762085c007211d04260038ec0820f001c56f40f1800e4fda071c00725f50386003949a81b7001c9cf40d5800e176a067c0071b61032600390be818f001c1b340c1800e27ea05dc007150502c60038942815f001c51e40ad800e2212055c007152102a60038a128147001c54a4099800e2202049c0071531023e0038a4e8117001c5364087800e177203ec00714bd01de00389e080d7001c545405f800e1d2a02dc0070e9100760038a831532007402f402382062e1a00ec0071506198c012865f00b62a6452f862512862d84428836f07520b940f18ddf101a31344cc828d003a0064108814b029e008a02fc00714be189474d8943109a214465f869709d6423c13a405b800e2a0c54c8a5f0c4a1f8c53691e31d363fcc003862512860ea43b2892519aa1a5c253850b0659013e2f385ed030e43ba024c15100f2479c070404582aa04ea01ec0f1091e224445d4031897217aa016c00714263094514402785e20462011cbd3033a06643069403017900765e98a1b16be3244371814c801f001c4a18a29152204e409a833a801b0ee41248db28017001c6408a6c800f009c02d800d001e002c429801d008a00940038117007a45cc0478049004e016c016800d001e002c4298031003a011401280230c2a40c465d88aa809300b4006800f0016214c8b9801d008a009401e802314ca271c535400b804e017c02d8007007a008c024802d00160114012804f176a01ac9208bfd14d63c84547406b801e00348b9828319a1017e024802d008a0094006886f003a49046be4049801a003c8b98a7f007a2994024802700b501260228025000e3c840274027801e001c0138117007a1072022c00f000e045c01e802d001a45cc1b0804f05de007402289d914ca012453f853d13e63c247c7805a8093003c0069173008a00b454082ef00be183c94b4045805a001c01e804f009222ac535806b008a016c0738d03068a27e2035c049001e00b400682ef22e6002c547806b003a158c013803d06c22ed44178bc127b22bc430782e305ce377425c8f1d198d01ae013800f001a0d8407e405f801e158c00380270dba20a419081091d3101260118535001a0bbc00e802d001e158c00380270e661e2402486dd10520c8474c87e9021213643d7863f1305012600682ef003a1e240118733005a002c5fe4045978a003a013c00f004e00942b18044804f008c006800f22e6009c53e802d151214d43998049003a214c0058f87150d0126013802d151200340079173227629f2022c027005a0034177801d001e008c01e8a67151245cc53e80070e661e240998bfd0f5e1a240249157008a3d6c42e92e7230d0126007800d06c2503c74c830c808b003c44a800722f2236a01ec02d001a003c1b08b4f0e8e0034022800e80773d743ba4031801e00341b080070cbe00ec0188561169e365c33180250e0a3eda01dc00f0cbe00c457d80dd000e013c0069173004e29f408b866d00b627cc4ec83451a0500c6006800f22e6122c0188e26804f00b437d87470046009c39786fb005a0034007917306c201f45a7801d091600f401d8e8d1edd00ee011803d0e52008c01e8489001a003c8b9807d003a0d845a7848b0076009c39786fb005a3dbca0c807700161efc02d403d801a003c8b9807d003a0d845a7848b004e008c01d80410e5e00b4535892b14ca1ed429a83eb22523b644ba403b807600b4006800f22e60d8401188ab13b200f43948ee9108900f601686fb0e8d00ee37d802d001e10c40064027801a003c8b9803b004e3ba45c489ef1392011c4a04027807600b4455800d001e45cc0118027004a23e439489d88077008c006800f22e627cc01689f90a6a244c84b803b1036043c37d803d0f6a3d347b786ff00921fc4137801d052225d201dc03b0df600b4006800f06c227bc3a38b4e809300b4006800f22e60d84011885310de01f40e38b4d0e3a0ac45358a650a6a4b0201ec00d001e45cc1b0803d05de21bc5a68e26807b197c006800f22e60d84003801d09162d3c7db86a48077008c2ce800d001e45cc8258be9004a122c018c2ef003900b6006800f22e6008c512803b006200f401689ef221e27ca01ec03b0062003c011800d082a28948b989d9221e2752016c02d00760824003804f07ce3aba01dc02d001e00341b0803b082a)) (q (ReplayFast.packedGroup 6 0x1154250429d8002192c083429b838a072c032429985960aac40a400f80d6003c04542938a8207543614291838e1a52146c3e71dea0302145c0c101c602ba13fcfd5018109f6810836e84eb2c7c03b42439ca2022a120cc750115076e444808e82f3023c05d80b101163d2c737899482ef09ac057412b83ee04aa0a4c60f18c50336818808a801f412c047400d89720862000c77b020e003c000800d103e0dbc34a860f019a2b6482340cd81561b34066412b83c60192066c0c103e209f205ecdb3158a033204ac3bd21422dcc8d788df061d003600780950aa6155405586cd0002003403580071f161e1c05880c10e4a080c4688b9f111e234c476829515d614345fd40959c7e02aa006c00f0156356400780ab0d9a0384083800106de003c2ba877b03121a541728321105207dc0f186df00ca05340b9800d01962fcc141812a8003003c055825d020e1e1c3c2877b000202ec334866b0cc605dc05586cd016205b405783d9012a001c4108ea30aaa02f41208243023102f61bb8bfb0742305a04ac0af07b2050405d8663031219a4335865f0aea05e405480bd1d32126c2e080dd02921f4c07c87dd01290526054816b03fe096c71140bd8152062419080af0aea02c441486df03b604ac2e080cb017a04c40a4919d051a254442a8d5a83b7062441486df0642514c5f9813c82f30b8c13a40018ef602ac3c28787020e097400781770aea1b340ed800101c205e4057836901761dec060827f00ee0d2c65f860f22ea2192141c1df0342006213fc2e306aa0f8c124899b01f6351417c417990e60f1c025841304ee219c0bc822f00c607f439e899b285509f6742808e84df1544308826e84ef218442f81e3167109be63d808e800302a43c387850d9a1dec1378243184a00041f380bb016215440b680af06ee0dfc1ce88650c1e2d1434c426f8ef602ec058882112da05b448c906d015d076e3bd80ab0efa1e143c3810704ba003c0bb86cd017602c4035800704ee02a41f3882102da02bc863827d03b625c44b688d912320e840d6826f06ed076e12181da84fb1bb46ba88c883b7082c0ed4277820e02ac3c3800f0ef61e1412e8177000e01ac05d80b105c62c6c2aa855302da02bc13f83d900ee32fc80f860f1232219483a895482ef02ac13e816d05ba0da409982df103e0b5405586cd017602c40bb82770cbe05043358669031220a4141804507c617045f18efc850702ec03b82830c4e2b22141c06b016211947fc80c084ef02bc003806b017609dc13fc355008a2f94391808e808b037407d804484fb0da409982d50aea1b3405d80b102da05dc13a827d06aa030c41481890316022c10a93d5190d09f6057827780ee32fc3078865073a09ac61a42758cbe05040c488290642097e36f80c3020204aa0bbc81f0cc61844132416d90e63342022cecf0115003e12e810700fa2d54083807d04ba1dec007818703ca219412f819d008a16647ad8219004a065c8f94045815e0dbc1ec806b000e0e740c380bb04e605b42c98177042e01142e385b100ee023c61a8723067a1f7417e8be4808b0114045417782ee0dbc1ce8131246242a46ad8379032a02a416a8303066906761b781e510ca061c05d803702ee09cc0b68593033a085c91890a9032a09d20cec36f073a02bc05d851b033a1f4c34680190b8e16bc03b82770fba30d213bc1211e3506761b780bb0336067413ac0d7073a02bc03b8c35067a1f7417e833484e708645e4802482db35545fa9343042d00de05781e510ca0e740c385991eb60864012819702da263c01b426b8696030201bc18706de02ec13580a9006e030c07e90af00ed09ae0f2818729d2009212fc1e50d2904d6035800721bd0116035801f800e437c047400f815e041c05d877b0cc6003c00f8045026a32fc146801900fa0dbc03b8695077a0b9404b8d4904f202e209ac0bb0cc60dbc03e805700ee04d40dac2eb077a06d209ac07700fa00fc34a83bd05ca025c12f90a080af02bc65f80ba808b015c1b7401f820e003c1b780bb015e02ac3c387850ef6007c02b80ab0cc612fc03780b10bce17ac09a855f035a011209ac6630d3614a4047401f801e0dbc05d8663015e041c0558787003d015e3078694803f02c43bd86950c1e12a2007c0af07b202ec05587870f0a02c400786630f861f143a8874f026a185c44d8951026e17bc40f837e801f02bc1ec80bb0cc602ac3c387850d9a02c4007875d003e090c30b805706e60dc4135808e801f02bc1ec80bb0cc602ac3c386cd01621d4c1398f27001e178c1bf82df05ba0cea007c0bb0cc602bc1ec827306d217a4007882084e7207c2f2837e803f1d742f382430aba007a09ac7c30f8a1d3c2f58137026a267a137c40f04820b12135c7850f0e227444d86cd06ee0de43a98241048604dc4ca898112a2118c23f844884d30cf4205400f86de0b74007426584ca13042f3426590423e8416e899484bb02ac3be80a281870d5406140b78c36154405b425b868602a419f80c083571b8410a81aa8493266c15483e2847b1584462404f903e013a094c1a3025108ee0318cea83670d540d94237904a3bba0b0c67f02c108c62ef8658845f177c32b40138bbe004a00ac5df002908b62ef8be68457177c26f42298bbe136a012c60b004908663028024842f181c0124149829200920a6c14d0049) (ReplayFast.packedGroup 6 0x21643788caf0da207c408a802106220cf481f42058e62025c0e38031011e01f45da8109011609ac1b786dd222a08141ce88591f5e0ae40c782ef25d608e400c81d902aa04c41bd42058062023c03e8bb50212022c135828f0ef6017c10282210ed6062a102c36f0182153c76d80a904b61bc4368820484d7153c17283bd18ea15f430780bf10ca09ac1874323838e09cc0c793f285770ef415d409585d60ef404a8ab128910bd60ec801885cf154471442c9956e0b22152c14519c10a3e0e38864850b2f44051427383a2071c0c4821884d71dec17a426390ca351c3288012812f1cc404b424da85646bc7e1423f891a12f4224422b9f1a2bda0eec78b1845074e39b8a468393063c01281b585ce052c6f941ada0ce01aa0d4c5991eb600920d1cf5b21721dda0bfc1d1030e3d7410c40b9817216620bccb1f011505de205840d034606a2097cce5180502e60128d55042d004e1268b970172004a073c2a5093608ac28d84aa806300c40bb883080ff13ec0bf4037802e3f0c00a807f1b2a02e2018c177015e00c401b812f02f20e741de8faf10b6216409781ad039206d4045808f03a6061c82580e700d5074e110806b2096063c1398322836b0b8c2b0894b1a2d06b61b782e3017606b40458141186a01dc26680d706aa06d42a681510b4607749ea41b5811e08842cc806b08be3d6c391911e835b02ec1858c3500ed05e60188c1500ee00dc17180af011e06b405181790c96512406c830f03e2327c06041ad982a01dc0e48797017621940d7823e806f00dc32580bb015e00c46a483cd182a01dc0d781e50c1e198c34c80ba806f02bc01b806780f6028c0008072806f454c05580310176019c26680d7036a0d5460a8ba7050a3ebc045808f006e028c0cecbb51cf5039e02f87b0806f00c417187a1026a00dc5df80dd04d5025e0518001015e01ec039cd5d0181019e05d80af00ee05dc033839d077a30d41b740678062023c05d80af00ee06bc0bb8067017e2edc0604067811e00041718073061e030422f81f10e761be2018c0af02ee00c4051819d0c96036c03380d70ba223a42cd882701822ed422f82c108160e744328bdd012d019e03b8067025e067432580a9035a0364a2483bd1f5e074c04580e7177e061c0c7827283a715842e18689041d06b63258d170116039c5df818712a616643538f5b04310676018806702f302b409740ed9baa1134187403180ce04bc3a680a9015e05dc0e487970176036c0ce80d701da183c0f28d490caa216c33182610182457c018813306de038c36e87cb226a1dc411c837f1eb606140bc403185ca09440b98ba1026200c48ac40ed81ae02ec054869510ca2e9c099836f073a022c0a08d0301da0c5c6ad8377081a102c0e981ad04c605e4147419d80ce072405d8797015e05dc03b81af033a08fe307893503c9067634a886522ea0dba033c0ab015e019c05194f30181019e8a980a9015e044c05d80670c1e07946a48663033a022c11285571ca201dc2f4813301ae04c40b9419d800202ac0ce818508be03046f3873b011d067605780bb00ce0794331860f028f32fc03b4067815e02a405d81470116089403b917f033a2e1440188590fee022c0478135047e054403381dd22d508fe06b85991fea112c6e6419d815602bc0548147011605041ef80b102ee1a549f9886502660dbc270839d1826023c6ad8377026a3d2c0e9823f132a06720a3c0af02ee02ec05483df000202ac2b0830b00ee06bc206839d10ca50e45e78b85028e03642438599011e01ac22f87231bcd0c2e2b091c482ef05dc11dcacb105905de12d82e3067a08ec06e8177099a3054142826b8e7a0cda0bbc17700ed08ee11d808b04b602bc19f82e3067a49d418582851a922e9c135423b977e02bc11d833f81ae09ae13580768477061c0f2859d011e096c171833d061608ec2ca8599077a3ebc7ad8503004a086442f81970d4e38b46ee9183006e04d219ac8e3015d096e12d8a9f015d0cae36587b716550ca610a870e835306a44d04323830e16542cc86a709ea086218fc07d1a62023a18dc00122550c56060912b011d0c3622f8de6860f069c10c42fd87620b9418788df1b650bee00080ab011e44ac03e420587ce30943678e231a06081408c42f9838a0a6c8c082cd0f361adc21e41f3904a1b9437181f285ef483c413932285df063c3bb42ed804a08640cb8d2485d30ec415c8009055e00640a58cf685cf051417087b902990b860c886e30ee10b663e48f7885af2094371814d0731055e15c818f223a009410c819702ad0b1e0d382ae816b172c163402780121b7405a8771034e06440c782af003245a401342d58f7a2b4215cc6dd0faa0ae2164c2c90ee10b3e3b8865d0593063c03242c7943a106a162c10b0de1055e00c825502ad046607780ed0231015629580548587024c6be80ba857f13fc2a342b9834e1dc215bc065028a085a15ac29b0316077e0d381d5043106e60c78218823f03e40dc947f023e077c0cf425d828a0092000c00104b90ac62478954855b18742bc42ab86963bb405742a9a69648fc19a410780d6327404740018002041a14ec0190fa63c6a000c77b053a417400042a7811e31ec03e42658aa202c41328fa106de04c41cc429d853a0004083807d038e1544307810b0af10a9600b86df0936370c22e429f8b7e)))) (q (q (q (ReplayFast.packedGroup 6 0xf1c439920f1c22048a026c731176a001402581f1009a000408986f2809b1cc41718005009607c41a98413078e2ed405d80a3016601ac3da80bd01160294097833100fa243402681891e5502f636580bf000a0f1c0608ff904061b549fc81b7241e02f403b8175177d06de03e8b03186e31720d7c1bd07ee10ea0cfc00510e609dc3d18b8502562eea026c04d0c22544a0cec06b00020c7a0cac0a3033a023a059c35305c602b4059418d865e483c0f08cac82d31b74490414ba35a0aa20a1c8df019607f437180630eee08bc0c8412f8492205c4cd40ad815a03ce8d6893a817b00141e380d903ca5122059c35305c602b48d6818d26964162056c6dd11be2dfc0978cac8047370c0b4802318a5029613d8004814300141af83c7241e035c19781f304f63a646e488df00be3ae43cf877709ba3e3204fc1890506011204ec1890dba20a404dc05f09b902562b081211051021e00283b705ca056c01e81f703c60194128834f1b66108444640578322054a022c307042e052c00c403d800a0edc01e9449054a062a01ec005076e2194a24825d0322069c3b482f1055e34e2019c82909360292009c00510ea004c6074031800a071c48840138ca2001448a887500260492014c5c31a2e158432580051dda012c06c80ff21c500862e185610c96001477680ff0b2611d424d823c802345fc1de82e5024a2e14947816f017900160028031004201f42a8801101761844331809b0e9a1a5c014857b0af238ac7d085e700ae119c04e8509098a031445b88ee8043238c418834d000a026c3a680ad0fc6004401889ed13e6154433186110d2e20b462584e7095a179c2208509098a2ae429c4005812a02b404d8033036e0dbc18980af0f2e1f8c008803105c6073c03586cb00420cf4043804500c213840f1818f000a06240a1802510520a0c854928d1c9d0016035807d017602c404580e10a9e1d948878ed705be0b74247800511ea14e45b6869d035e00f2043c2e30282062441486890785008604a80ad013600cc0e7806b0d9602bc0db836f0626004405d87970062021c02281e310ca0e7461a80f300ee008404f803d80d601f405d80b1011603842a787650b460b7c16e803c808b0254056809b0066073c0db801105c600c403e80bb0f2e3ebc9f9860f03ee015c0328077008a0d540f48309171e06446794087839e0b8c32f8141031220a434486e3020216ec0be80868067096c04a80ad0136067c1b780b300d61b2c09980a901b600c403e8011017602bc058874d032a30942a9855515c6340c106906d0416223c46088d3006602841ba8246832b0254056809b033e0dbc059806b0d9604cc054803100fa004405d80b10cd219ac410898515c500860c781e30f2e00840aa8df3032a2f0a0e7c7970f961b74110877103d6079c010d3f300c2050c4118020836f1e5c0da81b703c6063c0e48d1b031506de44b82eb22ce33841ca839903160fec128801900ca069c0fb825c833f1e5c0da83bd0d2a36cc0fb81e327c502ce056809b0f2e00443e586dd05723a9c1708773031e3a647d793f303ee084c0f782c9059e093c13c824b07fa0c3c00c80cb25e602cc0cf41ad84de01f2084d12b0181026e04d8108813f0924141409b866a026c6338a4a813700c405681ad012a36ac58c85510fc61b3404d861118ce00a4410857b05ce179c34b809f097e14e406288b711e9026e00881ce812b026c19a80951632319c418882d067a1c7417181ab031620a406189d0835b06dc33181ac839f39fc4f941b781360cd40e7865f006200440c481b70129073e0088c67284906de19082e304be20a20d6c01103a620b20bbd17f23a204aa0a1c1e3037102b60a18731002200c403e80bb015a09bc0ad41698dba370c10a805f0e29056e88a81f703c63ebc6cc41438e62004405d807b014602bc0608e41011d04961de8860821300c4077c07d0156000418a4011a2a6004204dc7211059025e0a581d9042d02561a18830806f06240e885b880432adc164806327e5004e1de82e51a8e071c6828013006e032c126401180621cc40578097012a1cc404d806b0d96028c3da8021006201f40848bb5011e02bc058809700220dbc6888b0503ba23dc662832b0ef61e340f881cf03fe120c1918551104204cc16f899b24ca223c03b833d113a0e840bb401185ca0ef40088ac105221a541318d470d6609446d983390dc64c7c10e409b81360084398803100fa042405180af012e049407782211b8608544cd807702860e747d7864f01820b04155840a8287370c4328d470ca207ec7d840ef81de0dbc018807d015e02a40a18865073a25bc06041438aa22c1a092c0970042026c36e87310f3e2adc6a381250442370c10a805f02b61c5c38a82bf0b6616ac0b481b70d7d04963bd836f0dba2ed405180af0152017c060825b18fa1ebc5ff871481df071c0c4827303a20c8c19082170322050c55b409b812e008436e82e5077a0aec68086af1b8609645d040218e6200c40578097004202561e980db07b20dbc175834f1a8e0252010c731011e022c05181ad00621cc403e808f0116153c0848bb5014602bc04b826b1db60814156808b00fa2efc2a7857d013602fc63a860f05ce364c2409115004221941ce80ef04420b8c11680c112ee0b0413440ef86de02c409980a91ca203bc09240218ef6) (ReplayFast.packedGroup 6 0x330a0c9cf0d109a067c30f889a82970b8c5f181d5034e0ccc689812482730b8c4ac80ff02721f4424e867f18c2370c0cd413985c6052a091cc15099a04e4091410384920f8c2e58103080105566f98d3f1029049e0b882cb059a054c14d8127293e033a086c16f00c20b8c43e82cb059a054c14d8065021a06f42158019032622340aa416f82b221f40e18f0302a61b0c0e2829b23020b34576415383aa0bd2046c18910fa170c0d8808d173a2ebc2c9411f8312011c2e390ad030a415c08f860f04223d6c85c8065105e37cc4b3412582a608640b78e008107062404181a1034e054c183812502de34fc8c141e3a47e057a011c2e300be008a0e5c187044106ae1a982e30356062c5a1934b18d6085c0ec81ca833724341a982e3066e2d0c2e083f710d1066630781870aea1b346f3803108be1a4406a412790fa0d7c57681c305960b341498437003206640ec8127019e034c9e840e78ac20c842e1859300921924073416b830e035c82b920f0b323d6c17641578c42187c48c81e3038d04062b087cb0dba170c0b08cd90a7e34fc14e849b25ae0122011c6dd06a606ac01182d316860aa408087d5090d015e36e80570ee60b8446f8e9924f2036456e8078810b0d4c1718039057203ca031c1890f961b741108689010a05ac0c882a315e5015e0c386dd00c608440ab403986a60b8c15c91ad02be0b449a582a918d6085400c818b0072066c02b41cd830e07320dec87d037a076408641cb9bf2239a091c5d101ae3054991859b0246113c23a41c187ae3262040c08103aa32240aa406190fa0d4c03081c10396246c14991ac8167061c0d880b30322063c226891c83c70b7c4aa41639fae058c49c41e183a221f40e1835f0b960be436041d386a6074a0efc1cb1a7d07763bd821f1be620520e9c2f9032903fe43e85610b86336429f80ff235a0fd433f8b9d214e288432481fb242d03fe0ac83530ac2170c66c82d11236018c07f8a21053228720e7c12f099907361718f2b1baa01e420241c98316025a0e3c61f0c4224644ca88ad052d06e63a08cf526da0af40dc8d8a836b06240e8829b036a0ada0dcc781050106de0c481d11749025e04b81df003106d60c481b8834b2ccc055419f874e40f2034c681037a21f42e180690d8226cc21c410381021a0429f8103053d003642687550c1e00320cac18903a2077c10c86a1032217040819411020105fe000884c82ef081c0324175840e0844032416d8dc608a20b4c3ef1991016e2e1805a82b71dec0ad415d8ef600040adc7cb0dba00243b890f9068102964268d7d0c1e0292037c06f034a0cb434d4005800a0b0a0a1c00504610076002801c827f00145734089800a022209dc005027d04e60029140826f00140e64111800a0442095c005294d0496002880c819300140644123800a451204cc0050131024e0028092822b00143d640d19142235c05fcbf1052a1d5a05ec795054102ce0c381b1043102960c38021014a0b1c01240a5814600848b493b9072a094417880650322081c01240a384221e640e440a180420e5456282af0506069c0a9409b84e21bca01ec5c31a7e19340e083b5007a2022046c5c3006d016e0d8817e805b016c43e8df3101e20442a0802c810f246419d88ad048901363bd821f0dba1f2c180404b83221de2013c77b004e087a01ec87d27de2872017c7570eaa0a54260802f182500c60b386f309e209c4318402d85960062014c9890115009e3e580268043051469f81b48027186c7aa401185720b8424f80d118c2062c567400b83a206242dd4005800a002c43a83c71b4600c411d80c10156044c01e80a30026192c17b8c0f002202a4099923d00d600841214011800a0f1c3258eed05ee00a40258353050e0042009c23b000a002c43a8da30062044c009807d0aa200b4005823b007a001443a8da3176a044c0008c93009500f68a9800a802332b439e870e80170014026800b00222d543988087007a01da043c00516aa028201ec00b000a00445aa873105fe0dbc02680a902760f9c0608133068a2b4c045836b013605a2008c011015602ec0ca800516aa002a01ac0df02290046005800516aa1cc2005c0a500fa02ec060804d015202c40028011011a028c5da803502660dbc01e80871a3201ac04e8141009a029403e8011000a023401a836f016202a406080bb01462ed401e8087080e04ec005810f06a2183c095857b0d3209840ae8e2f013a022a005c0a900ee02740054087800a02345da80a3018202a440d854f0116027403587b5197900f630885510cc6309479385e9027204dc4b2899105aa0acc3f582bd12c100d6008800505ca00d40ad803d010e215c09581f706be3ecc0fd8143175500d6052807d017618442a88ad9000a198c03e861105fa04c47d04011814a044c055800100fa02ec060804d015202c400880a3176a01ec05980bd0266303457f852d0a661bcc751802b03ea00d205ecbb5000a0f1c17286f303e23ecc184830f235e2dcc2108d4d049a0492059c0a50022028c03e80bb018200141e3804d0c221544331802d26fe3dd417282bd08de43b41324011814a01f4026819f0022154401640a5800a01343988011011a067c5f689f713ca27b44d189e68023001404688730021013602682e3000a0d4c052800510e605dc696816d079e141411740a5800a)) (q (ReplayFast.packedGroup 6 0xda403586cb013e02ac00080070106024c05886210c3e034204fc56105ca027a059c6210bc220844ae82db20a60cea046d3e7012502262e18561224633642c98d3f00ca13d468d81a2801b08ec006803d8476024c00780af017600f430a86630086051a01ec0930476003c05780c100d6381439280bb00520da401e806f8476024c0038001015601ac365882f012602c4315862901a100f601e801c808708ec05880930052003c057806b0d96010c2e580c10e4a38147fc806f00fa407404680890152096c06d8209218e1ebc00387c7016619cc4a88cdb113502ce04980b7063a037410e40898476172c172806b06aa092407d83e302fa04bc0238a1d025a16fc6a58309037e11f404481a4811b08ec021800d805201ac365800c80df08ec06082e500d604ac06b85610616073c8c5864901520ee46828409218e237c3d7800717020ce401fc775007e05b2006c23b012607440c4802501560004003800c8087024c11d802905ca003c05780bb00861854041801d01ae0c2c0c285012126050c18284088087024c11d80bb0052003c057804300fa016e00e91390155010e11d80c100d6073c01e80a9000e431a014c23b012602c400780af00d61b2c1b780c10e4a38147fc80b300ee00a4045804321b22d843c986210252226c9fc8950808708ec01480c10086003c057836f008201ac046806f00f900a611d80c1001e02bc1b780e30476024c059806b001e02bc060804306de01041d1805b00fa3f5c11d800f015e0dbc0208043019a1dec0148194819b4364049405b847602bc03b874d06de170c2b0805b022202c4049834b1c0a0f641d186cb0c1e188430f8593113a117c77d81c103ea01d44c0823f02ad02ce11d80c100860dbc00780b30206048c03e808d847602bc1b781110476024c058806b0e4a1b2c80e808b1ff23814317889b011a19dc33a8950816708ec145408d812608ec058808b00d61b2c86c8b610f2a1e4c31780e11232398416f82dd056101be11d805b011615d4348808f00de197c059406f812602c41ec83a321b204745b040438476024c00780af06de010405d801d0182010c7b580768087024c11d806b01821c941b780bb0302061c02080d721b22d843bd860f0b32038c7ad845f223e1332020c23b005b024c00090d88053183c088400f805201bc11d80290082010c007823b00d60304392802d01fe056c05540438052010c037c093047601f42a8861b054d010e11d8029001e08ec020817100ee0dbc03580ff015204cc1464041812602c411d8029080e01ac05d86150106010c1b4804100fa30ec626879502c5010611d80bb26e205a403b80a901821c941a28209019a08ec060937100ee0ec41728561011e03b402090da808708ec01480bb035a08ec1b7802900d61f8c0608043015204cc08b93470aae01dc04581850616415c2808142808708ec04980c1017601ac0218077234a3052021c23b012602c4392836f0cc6185436580431afa21443ca8793073a0e9c287889d1ff2080c37e81f1130205ec77d8e3500dd010e11d80b101260dbc33186150f8e1f24046879500de010c596408d9afa024a037c09301621e543c98f6700de05da041c23b02fe024a014c029011a020c11d80250339020e11d808d00fa00a403586cb06de057c05481330182038411d806b0e4a020c11d81e11fca01da0afc23b011a00a4077835302de0564030887d05f234fc0e981bd021a05520adcd330151023611d8029011a056c054808b00d61b2c13f808e82b708ec046808b011e073409a4029816208ec049806b017600a40ad807d0c4a262404580a1105d056e11d802900d605a405480c10e4a056c041cd33015500a611d80bb00d60dbc01480a9010608ec04980b100fa1894365808f02161c8c6988f4d189a31ec7f982d90f2a15541d3889b113a25444598581180a031208fc093189a024c0588f651e1a2462041c23b005204cc054836f00d603043928209268e01dc041808b022e43dc2cf8b688107024c1af811e8053024c058823b017601ac0f7807d005208ec04980bb03de01f4312882f06a60b8c04185a503c646b40af8f171219020e3e6808283df08ec049806b01821c941a982e3039a07ae5e080aa816308ec05840938476024a0dac6df0299051684982e519ee0e4c0a293e282cb1b7417281b500be0ee4128819f02ca0eba012c025077207ba0eac6dd03aa0b940f582e9012e0ecc14d819f055d07be1728021155e009204ac0951f0107b61728ac502a6085a0f5c3b1031609646708d0f03da300c15740b9830e347c19081210dbe053405c41e985ca108c36e8711045631820f3c353027107962b082e50342025419086df029a05d20adc18705ca0ec40d080ed11be056a0bbc0bd12a1028e1728187014600848498db311be03b204fcf2b1baa012201ec56105ca028c0109093158a36cc04f825102ed00b601e8069005905a61d8816911be143a0d1c20f00ca09440d141d587e2095c62841a981ae2e9c2b08349064d05d60b98175030e06a20e1c3fb1785068617281871051056e37282d6804b0a6c012412b8362061c991402585ca00840958024827f21340ad882e804b062c0128097031e0a22095c02104b2338437290930f320bba050c18907620b940504081810a069c0cf813f0256020415a419f8faa069c4b3419b8386) (ReplayFast.packedGroup 6 0x34c1e28310800f08ec0078077005200540548179012608ec00f8017003200540078007001a0b9400185610b862ba400d401f847600540548029001e01dc0bc8151002a001c00780030b86012424d80270d0212aa00ac23b00520034001801f011600540178e311a7900be001821507f6364c23e91b8802b08ec0498003001a054410d80ab11fe08ec006800302a2086c00080ab011e030439d802f0476003400c8029003e022c0478003001e030439d8151043602ac0198007000200c401f85570cde036401a803d02624f5c00a81970bde00ec2c7844b0d7e202c36088010e2500fe11d809300060b9407887d109321c6c1928bc0807b08ec00080ab0e760e5c11c803d061a00ea01ec23b022600043ad80aa807719bc25c83e508b900d604982e506062f02018c079006100ce11d8093001a000c0a8821b000202ac04780c10e76048447f803182a200be1868598803f000c0148007001a0b94080801e8053024c11d8019000e0034172800f00060094016801b8156023c06080c70e762f0200cc23b000e0034007807710fa006c00c808b0cde155c0148c81015100a61d8800f00060d4c1f7850f065210d416681fc8033001c001800d001e079c0b085610b8601a41578019004e01241298c50804f126c64185bc803f158407380951052192485c401b800e000c00683b1030e06c40f6818703420c840da40078476024c006800f00ee000c05d80070152006c0578099044a007c045401b8476001c05480bb001e01dc00d808b206208ec0498407017600341b48003004e029405581130182023c39d8c4d0476024c058884d027618ac04d899c8037024c11d800d0176000c2b083490002006a003c23b012602ec006800f000605a40578029005a1854003402d830e072c0d083210172048436f8211040e05340b98064805308ec04980bb001a05a404c8003003f057400dcd7d03c9003611d800f00ee0dbc006801f015e00a40548133003608ec04980af07b20e8c00185610b8643642488b6106ee1dec3e5860f047200ea014c23b012602c41b7801f015e0f641d180c1001e01dc001808f0052022c02081cb177e364c0728b61090a414c30f8074805308ec001800d003e02bc1b781010059007e11d80c106de003c03b801f015204cc1f3834500522b4c0454029803e0034001800f0ac2170c19080490dbe00ca00fc00d001e000c1a9813901fa0ca40a88d1e803743ec045400d8476024c1b7800f00ee02ec060800d1ed602ba006c23b018202ec1b7800f00ee006c0548133068a007c00690210115007e04980b1068a0f9c18b8c47189a3c347b3820101be246444e898113223092006c23b0126003c03b80c101520dbc0998003001a018c0558113011e1cec6268093068a0f9c7b3882118ee379c62384430069006e11d80c1001e000c1a9801b0652054404782210476024c39d835305c607aa00dc00306a603f4048400f8476024c058800f015e030400f812b00520da401880a904b600fc045915f20a6006c46b803d01560004089882f1ca2188430f82db113a2464043802f00da263201ec029003e04ac00780030f9600f201fc093005206a400140318476174406b8003182a13340e1808f212607c43e9873b0c9207a42cd800108be1be2014c23b012602c400f812b001e02bc1b783a3005204cc018808b1ca22d8486c86cd0d9e1b443ca81c68063024c809830a8053007c0078122803f08ec04980bb0052185400f800f013204fc00140298476024c058801f001e0264060800303ca0134051808f01561cec4268199109d007e11d809306de003c04c80af0006013486c400f8476024c0b880bb06be035c0018237001e18546be8851105e1dec1ce87cb155a0cba007c09326e20034427839d109a183c0b5400d8476000c3bd80010f96015a003c23b0282051c05d40038476001c001808b001a19bc083807c800f08ec04980b10006022c006855700520da400780af00d61b2c2ba801f0156000400380831636188430f813520a6006c3ab875500a2232c46b81d70982239405f84710e4a07e437b401f8476022c36580c103b608ec00f80af0f5e00c401ec2e501ae00f489186490772341432e82511556305401f403d8ba2035c991859b02a2096442e401f847602bc0608ff90116007c05d40318476024c829808b0aae1f1c3e48021109a21441d580308043024c05886210c3e226c11d80770116155c01040318476024c0588077011602f4010cf7f12a1007e04985571dae18543378d7d012602c43ca84a8803b024c058862d0c5e226a006c23b00d6003c0578029001a0074001801f0115007611d802500390036049823b016200a4001808b06d2003c057806b0d9615d400680770182028c3928e051ff20d2c0558001000e01bc01081050062020a010c0bf11ae1f04038400d8476035c0ba808f004204d2001c23b012602c40148369001e02bc03586cb008601dc00680c10e4a38147fc834b007a01f42a8861b203a022400183df0412023444d894512a1000e05880930d961c942a8861b011240747fc8e05011a226c48c889d12a222f4475867310423e8402780a71146000c55e84c481131f1c0bd86fc807b024c11d800f00d603047028725001a00f4021802905ca170c2b08cd9013e02a486387af000e1ee4044813d00f21b8c32e409f8476))) (q (q (ReplayFast.packedGroup 5 0x1b3c3688caf023243dc11183188023000400386dd05c60d4c04091ad01e606aa005c001013a001a002c093000608ec1b7800b00060004049823b0022011c047836f0f122ed40608013011619bc2ab805505e600140548c250d9e1b4408c8c4e800b000c11d809301621e24002808b06de0d4c0cd8077177e03940c989508027000c11d80930002001c008805f0f122ed401185610306137400780bb0b860584024884d0c1e164c22f807f0df201640f882328023000c0008007012608ec02f808f06de1e240e58133002200540098017a1b202ba00ac0070476000402f80110116072c05483e7018204ac7838076802700040038093000602c411d8789176a01541b780c105e602ec0a08bfd109e1ebc1ce83a500ae06344ba80768023001c26e8422801f000c89d8092801b001c36e819f0569002e7fb80ae800f000411d80c880070a14000c23b000e042c11d8093000e01f4009823b000e01f4007800b00ee0054001808f000208ec0458025003e0302001c23b000e030417d823b01260034057800f002a00941b7801b00061f2c00840158476001c005800f00fa023c00a80c1002e000c0c486dd1172006200ac23b000e023c0c4807d002a00060558001021100561108002801708ec049800f001a02bc0038003021e002c045810b002a036c01386dd0f9600941b780290472006c3b94029812608ec057836f074604cc1bb40278476024c03e80af0226020c316862f20a608ec05880a900fa153c44e88b3005603142be401b8ef6436200ac23b0016001c007800d01de000c061835505c61f2c012814b008e24ec11a80f7037606cc5d483371a7e085417080ca801708ec007800d000e000c0db81890b96023c08580c1006e002c39d849d093603e407a9453016a1c3400a80ab0002379a00ac0030fa6009496c825507fa1cfa007c09304760034057800700fa016c05d400d8476001c006800f002a022c00d80770182007c01282fa803f08ec054834504f9006e049823b002a003c43e80070182023c023873b024e2bb41e291810a86071406781d903ba055408982c48033000c3e586dd031207442e0871b19de0a8c10b81df0ee5005611d800f011e0304003807d002a005e18d80aa802b000c0c481d10dba1f2c09281911691003e11d8093000e01f405d86250216090411d80930162001c05d807d011e189400680c1227202ac050836f0266017475a811f0aa615540fa8954801b08ec003800306a6003443e80610272056408680c1035e055417d400d8476024c003807d000602ec0069139015642f401c400d812608ec00380bb06a60b8c03e8003227202ac0428d3f015a) (ReplayFast.packedGroup 4 0xe9c7b0884d0aea023c060895b0e8213a43f4400b8476002c057800504760004033400b8126000400482e306a62ed45e04009800a08ec0554007800a087c04940058476024c0478009001a001c11d800301260004004800f0176023c00282e50f122ed406086dd0846015400580af18fa213442787af0f7a183c1d481370042035c075400b800e08ec00282e50846022c00580a900124dc413a400b812608ec000800900be023c002800b001b321403e400b800e1ec41a440098002001c11d8003011e001417280c10022075405781650016022c1e9801300fa3294307800d01e2096c658839d001236140a9804504b2062a006c0070faa069c57b800c802708ec003800303aa02bc00583d3018200b40c381b104b6025c658839d00110046003823b00060004049808f000a1e245da86dd0176053c29a807d03ca061c0458bfd0f5e04dc0a480d48013001c3eb800700020b9436e800904ae2b140258779029a063c02981148017000411d8003012603041608bb500161ebc6b0400b800e05140e282e50dba1e9c70b82570391001611d809300061e24002807d17d60004001823b0126001403e808f029e02ec02f836f0f12002c0458ca50c1e004c00880168027024c001800104760dbc5da878901820bcc047805500fa02a409983e7058a)) (q (ReplayFast.packedGroup 3 0x1cc057400d8476000c060800d0e820042006c001000a08ec04980b10012000c003800f00fa00341b4840700f6362c67a90c10f1e059c4ce826704da1d643ab86d90fde14245f0853680230004002823b0162024c0018009001e01f400680c106d2101c03d8d8b19ea1e3c0b3811a801f02c400080050476001c049800300120304047874100f62ff42ba81b8801b0004002823b0126000c00380090162002c054807b06de04cc4268f611b160e9c006807d003a3a8c31689a5113a23ac060808f0e821fa417991990a56130c4a887550db6223c07490f7044e340a006c001000a024c11d80090162000c003807b1b16) (ReplayFast.packedGroup 2 0x2823b000e000c04980b10012003400580a902260004057884d01662bfa000c001080e2ed411d8009000a000405880030126003c006807b157a4824310861f21ba2672007c0010476001400380930012000c089800d00f60db442685e115fd003600280010476001c001807b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473764 : (runProg 6 (evenMask 217) (s2473764,get4 s2473764 0) p2473764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h44 h50 h58 h59 h61 h63 h64 h84 h90 h100 h114 h122 h123 h125 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2473764 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2893,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z900,Z4064,Z900,Z900⟩,(R Z1584 u127 127),Z2317⟩,⟨⟨(R u71 Z312 71),(R Z3313 u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1097 70),Z4143,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,Z2415⟩,⟨⟨Z516,Z3866,Z516,Z516⟩,(R u90 Z1306 90),(R u70 Z1949 70),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z688 7),Z3971,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1456,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2756⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z952,Z4082,Z952,Z952⟩,Z1620,Z2339⟩,⟨⟨(R u1 Z379 1),Z3378,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1146 71),(R Z1795 u100 100),Z2462⟩,⟨⟨Z565,Z3914,Z565,Z565⟩,Z1350,(R u71 Z2003 71),(R u50 Z2649 50)⟩,⟨⟨Z739,(R Z3991 u100 100),Z739,Z739⟩,Z1484,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2793⟩⟩,⟨⟨⟨Z161,(R (R Z3100 u122 122) u123 123),Z161,Z161⟩,⟨Z1019,(R Z4102 u100 100),Z1019,Z1019⟩,(R u1 Z1647 1),Z2361⟩,⟨⟨Z425,Z3445,Z425,Z425⟩,Z1181,Z1869,Z2484⟩,⟨⟨Z612,Z3932,Z612,Z612⟩,Z1381,Z2045,Z2666⟩,⟨⟨Z781,Z4009,Z781,Z781⟩,Z1517,(R Z2222 u123 123),Z2818⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3206 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1057,Z4121,Z1057,Z1057⟩,Z1695,Z2383⟩,⟨⟨Z478,Z3603,Z478,Z478⟩,(R Z1237 u26 26),Z1905,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z648 6),Z3953,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u90 Z1414 90),(R u121 Z2093 121),Z2729⟩,⟨⟨(R u65 Z826 65),Z4029,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u63 Z1544 63),Z2281,(R Z2858 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2899,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z4068,Z907,Z907⟩,(R Z1608 u160 160),(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3318,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1103 70),Z4154,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1754,(R Z2431 u127 127)⟩,⟨⟨Z524,Z3900,Z524,Z524⟩,(R (R u90 Z1317 90) u122 122),(R u7 Z1962 7),Z2626⟩,⟨⟨(R Z709 u143 143),Z3975,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1462,Z2152,(R u50 Z2764 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z957,Z4087,Z957,Z957⟩,Z1626,Z2343⟩,⟨⟨(R Z391 u137 137),Z3385,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1153 71),Z1802,Z2468⟩,⟨⟨Z575,Z3918,Z575,Z575⟩,Z1356,Z2016,Z2653⟩,⟨⟨Z751,Z3995,Z751,Z751⟩,Z1496,(R (R Z2196 u59 59) u171 171),(R Z2802 u114 114)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3158,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1032,(R Z4107 u100 100),Z1032,Z1032⟩,(R Z1661 u161 161),Z2366⟩,⟨⟨(R Z447 u26 26),Z3488,(R Z447 u26 26),(R Z447 u26 26)⟩,Z1193,Z1880,Z2488⟩,⟨⟨Z619,Z3936,Z619,Z619⟩,Z1385,(R Z2062 u100 100),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨⟨Z789,(R Z4015 u84 84),Z789,Z789⟩,Z1522,Z2255,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u63 Z3231 63),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1067 6),Z4127,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1704,(R u63 Z2390 63)⟩,⟨⟨Z486,Z3645,Z486,Z486⟩,(R u121 (R u90 Z1252 90) 121),(R u6 Z1920 6),(R u50 Z2547 50)⟩,⟨⟨(R u70 Z661 70),Z3957,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R u121 Z2102 121),Z2736⟩,⟨⟨(R u65 Z834 65),(R Z4035 u84 84),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u63 Z1549 63),(R (R Z2299 u61 61) u173 173),(R (R Z2880 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2907,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z4073,Z935,Z935⟩,(R (R Z1612 u64 64) u160 160),Z2330⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3323,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4159,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2435⟩,⟨⟨Z533,Z3904,Z533,Z533⟩,(R (R u90 Z1321 90) u122 122),(R u71 Z1988 71),Z2633⟩,⟨⟨(R u71 Z721 71),(R Z3981 u84 84),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1471,Z2161,Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z974 u148 148),Z4092,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1633,Z2351⟩,⟨⟨(R u65 Z403 65),Z3412,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1163,(R (R Z1821 u44 44) u164 164),Z2472⟩,⟨⟨Z580,Z3922,Z580,Z580⟩,Z1365,Z2023,(R u50 Z2658 50)⟩,⟨⟨Z760,Z3999,Z760,Z760⟩,(R u90 Z1508 90),Z2203,Z2807⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1039,(R Z4111 u100 100),Z1039,Z1039⟩,(R u65 Z1676 65),Z2371⟩,⟨⟨(R u90 Z457 90),Z3517,(R u90 Z457 90),(R u90 Z457 90)⟩,(R Z1212 u84 84),Z1886,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R Z628 u69 69),Z3943,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,(R u57 Z2070 57),Z2704⟩,⟨⟨(R u1 Z798 1),(R Z4020 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1531,Z2262,Z2838⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3304,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1074 6),Z4132,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1715,Z2395⟩,⟨⟨Z495,Z3689,Z495,Z495⟩,(R u121 Z1260 121),(R u6 Z1925 6),(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3961,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1436,(R u121 Z2109 121),(R Z2747 u125 125)⟩,⟨⟨Z845,(R Z4039 u84 84),Z845,Z845⟩,Z1562,Z2303,(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2911,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z945 u84 84),(R Z4078 u100 100),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1616,Z2334⟩,⟨⟨Z368,Z3372,Z368,Z368⟩,⟨(R u7 Z1127 7),Z4165,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1784,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3910,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1997 71),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z729 71),Z3987,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1479 u125 125),(R Z2168 u122 122),Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3096,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1004,Z4097,Z1004,Z1004⟩,Z1637,Z2357⟩,⟨⟨(R u65 Z411 65),Z3422,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1172,Z1852,Z2477⟩,⟨⟨Z599,Z3928,Z599,Z599⟩,(R Z1373 u123 123),Z2034,(R u50 Z2662 50)⟩,⟨⟨Z771,Z4005,Z771,Z771⟩,(R u90 Z1512 90),(R Z2217 u123 123),Z2813⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3199,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1048,Z4117,Z1048,Z1048⟩,(R u65 Z1684 65),Z2379⟩,⟨⟨(R u90 Z466 90),Z3546,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u57 Z1231 57),Z1895,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z641 6),Z3949,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1407,(R u57 Z2078 57),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u1 Z811 1),Z4024,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 Z1538 63),(R Z2273 u100 100),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3308,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1089 70),Z4137,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1744 u114 114),Z2409⟩,⟨⟨Z507,Z3749,Z507,Z507⟩,(R u90 Z1298 90),(R u70 Z1941 70),(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨(R u70 Z677 70),Z3967,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2752 u125 125)⟩,⟨⟨(R Z866 u26 26),(R Z4044 u84 84),(R Z866 u26 26),(R Z866 u26 26)⟩,Z1571,Z2309,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2896,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,(R Z4065 u100 100),Z902,Z902⟩,(R Z1585 u127 127),Z2320⟩,⟨⟨(R u71 Z313 71),(R Z3314 u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1099 70),Z4144,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1749,Z2419⟩,⟨⟨Z519,Z3868,Z519,Z519⟩,(R u90 Z1307 90),(R u70 Z1950 70),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),Z3972,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,Z2144,(R u50 Z2758 50)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2942 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z953,Z4084,Z953,Z953⟩,Z1623,Z2340⟩,⟨⟨(R u1 Z382 1),Z3380,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1148 71),(R Z1796 u100 100),Z2464⟩,⟨⟨Z566,(R Z3915 u100 100),Z566,Z566⟩,Z1351,(R u71 Z2004 71),(R u50 Z2650 50)⟩,⟨⟨Z745,(R Z3992 u100 100),Z745,Z745⟩,Z1485,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2794⟩⟩,⟨⟨⟨Z162,(R (R Z3101 u122 122) u123 123),Z162,Z162⟩,⟨Z1022,(R Z4103 u100 100),Z1022,Z1022⟩,(R u1 Z1649 1),Z2362⟩,⟨⟨Z434,Z3446,Z434,Z434⟩,Z1184,(R Z1874 u5 5),Z2485⟩,⟨⟨Z613,Z3933,Z613,Z613⟩,Z1382,Z2051,Z2667⟩,⟨⟨Z784,Z4010,Z784,Z784⟩,(R u90 Z1518 90),Z2250,(R u63 Z2820 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3207 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1060 6),Z4123,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u50 Z1696 50),(R u63 Z2385 63)⟩,⟨⟨Z480,Z3613,Z480,Z480⟩,(R u121 (R u90 Z1246 90) 121),(R u6 Z1909 6),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z650 6),Z3954,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u90 Z1417 90),(R u121 Z2096 121),Z2730⟩,⟨⟨(R u65 Z828 65),Z4030,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1545,Z2285,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2902,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z4069,Z913,Z913⟩,(R (R Z1609 u64 64) u160 160),(R Z2327 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3319,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1105,Z4155,Z1105,Z1105⟩,Z1757,(R Z2432 u127 127)⟩,⟨⟨Z525,Z3901,Z525,Z525⟩,(R (R u90 Z1318 90) u122 122),(R u7 Z1965 7),Z2627⟩,⟨⟨(R u71 Z714 71),Z3976,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1465,Z2154,(R u50 Z2765 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3052,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z958,Z4088,Z958,Z958⟩,Z1627,Z2345⟩,⟨⟨(R u65 Z396 65),Z3386,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1155 71),Z1805,Z2469⟩,⟨⟨Z577,Z3919,Z577,Z577⟩,Z1359,Z2017,Z2654⟩,⟨⟨Z752,Z3996,Z752,Z752⟩,Z1497,Z2198,(R Z2804 u114 114)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3178,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1034,(R Z4108 u100 100),Z1034,Z1034⟩,(R u65 Z1670 65),Z2367⟩,⟨⟨(R u90 Z450 90),Z3495,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1198,Z1881,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z622,Z3940,Z622,Z622⟩,Z1392,(R Z2063 u100 100),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨⟨Z791,Z4017,Z791,Z791⟩,Z1523,Z2256,Z2833⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3301,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1069 6),Z4128,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u50 Z1705 50),(R u63 Z2392 63)⟩,⟨⟨Z487,Z3661,Z487,Z487⟩,(R u121 Z1255 121),(R u6 Z1921 6),(R u50 Z2548 50)⟩,⟨⟨(R u70 Z664 70),Z3958,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1431,(R u121 Z2104 121),Z2738⟩,⟨⟨(R u65 Z835 65),(R (R Z4036 u84 84) u100 100),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u63 Z1550 63),(R (R Z2300 u61 61) u173 173),(R (R Z2881 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2908,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z4074,Z937,Z937⟩,(R (R Z1613 u64 64) u160 160),Z2331⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3327,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4160,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1768,Z2444⟩,⟨⟨Z538,(R Z3905 u84 84),Z538,Z538⟩,Z1322,(R u71 Z1991 71),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z723 71),(R Z3982 u84 84),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1476 u125 125),(R Z2164 u122 122),(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z975 u148 148),Z4093,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1634,Z2353⟩,⟨⟨(R u65 Z405 65),Z3415,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1167,(R (R Z1823 u44 44) u164 164),Z2473⟩,⟨⟨Z583,Z3923,Z583,Z583⟩,(R Z1370 u123 123),Z2025,(R u50 Z2659 50)⟩,⟨⟨Z766,Z4000,Z766,Z766⟩,Z1509,Z2207,(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,Z4113,Z1041,Z1041⟩,(R u65 Z1679 65),Z2372⟩,⟨⟨(R u90 Z459 90),Z3521,(R u90 Z459 90),(R u90 Z459 90)⟩,(R Z1215 u84 84),Z1889,(R u57 Z2499 57)⟩,⟨⟨Z633,Z3944,Z633,Z633⟩,(R u90 Z1402 90),(R u57 Z2072 57),Z2710⟩,⟨⟨(R u1 Z804 1),Z4021,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1534,Z2265,Z2839⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3305,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1076 6),Z4134,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1724,(R u63 Z2398 63)⟩,⟨⟨Z503,Z3690,Z503,Z503⟩,(R u121 Z1261 121),(R u70 Z1935 70),(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),Z3962,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1445,Z2112,(R Z2748 u125 125)⟩,⟨⟨Z846,(R Z4040 u84 84),Z846,Z846⟩,Z1563,Z2304,(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z2926 57),Z35,Z35⟩,⟨(R Z947 u84 84),Z4079,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1617,Z2335⟩,⟨⟨(R u1 Z370 1),Z3373,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1139 71),Z1786,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3911,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1999 71),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z730 71),Z3988,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1480 u125 125),(R Z2169 u122 122),Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3097,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1006,Z4098,Z1006,Z1006⟩,Z1638,Z2358⟩,⟨⟨(R u65 Z412 65),Z3427,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1174,Z1860,Z2479⟩,⟨⟨(R Z601 u5 5),Z3929,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1374 u123 123),Z2035,(R u50 Z2663 50)⟩,⟨⟨Z772,Z4006,Z772,Z772⟩,(R u90 Z1513 90),(R Z2219 u123 123),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3200,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1051 u69 69),Z4118,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1685 65),Z2380⟩,⟨⟨Z469,Z3557,Z469,Z469⟩,(R u57 Z1232 57),(R Z1900 u69 69),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z642 6),Z3950,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1408,(R u57 Z2080 57),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z814 u145 145),Z4026,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1539,(R Z2274 u100 100),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3309,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1091 70),Z4138,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1745 u100 100) u114 114),Z2410⟩,⟨⟨Z510,Z3756,Z510,Z510⟩,(R u90 Z1300 90),(R u70 Z1944 70),Z2594⟩,⟨⟨(R u70 Z679 70),Z3968,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2753⟩,⟨⟨(R u90 Z876 90),(R Z4045 u84 84),(R u90 Z876 90),(R u90 Z876 90)⟩,Z1572,Z2311,Z2890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2897,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z4066,Z903,Z903⟩,(R Z1586 u127 127),(R Z2323 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3315 u127 127),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1100 70),Z4145,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1751,Z2421⟩,⟨⟨Z521,Z3896,Z521,Z521⟩,(R u90 Z1309 90),(R u70 Z1951 70),Z2623⟩,⟨⟨(R u7 Z697 7),Z3973,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1459,Z2147,(R u50 Z2759 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z2943 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z955,Z4085,Z955,Z955⟩,Z1624,Z2341⟩,⟨⟨(R u1 Z383 1),Z3382,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1150 71),(R Z1797 u100 100),Z2466⟩,⟨⟨Z569,(R Z3916 u100 100),Z569,Z569⟩,Z1353,Z2005,(R u50 Z2651 50)⟩,⟨⟨Z746,Z3993,Z746,Z746⟩,Z1490,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z2800 u114 114)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z3102 u122 122) u123 123),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1025 u5 5),(R Z4104 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1653 1),Z2363⟩,⟨⟨(R Z442 u26 26),Z3470,(R Z442 u26 26),(R Z442 u26 26)⟩,Z1186,(R Z1875 u5 5),Z2486⟩,⟨⟨Z616,Z3934,Z616,Z616⟩,Z1383,(R Z2059 u100 100),Z2678⟩,⟨⟨Z786,Z4011,Z786,Z786⟩,(R u90 Z1519 90),Z2252,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3209 u122 122) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1063 6),Z4124,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1698,(R u63 Z2388 63)⟩,⟨⟨Z481,Z3641,Z481,Z481⟩,(R u121 (R u90 Z1249 90) 121),(R u6 Z1915 6),(R u121 Z2532 121)⟩,⟨⟨(R u6 Z651 6),(R Z3955 u100 100),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1420,(R u121 Z2098 121),Z2732⟩,⟨⟨(R u65 Z830 65),(R Z4033 u84 84),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1546,Z2294,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2903,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z4071,Z916,Z916⟩,(R (R Z1610 u64 64) u160 160),(R Z2328 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3320,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z4156,Z1110,Z1110⟩,Z1758,(R Z2433 u127 127)⟩,⟨⟨Z526,Z3902,Z526,Z526⟩,(R (R u90 Z1319 90) u122 122),(R u7 Z1971 7),Z2630⟩,⟨⟨(R u71 Z717 71),Z3979,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1466,Z2156,(R u50 Z2766 50)⟩⟩,⟨⟨⟨Z88,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),Z88,Z88⟩,⟨Z963,(R Z4090 u100 100),Z963,Z963⟩,Z1629,Z2346⟩,⟨⟨(R u65 Z399 65),Z3388,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1156 71),Z1811,Z2470⟩,⟨⟨Z578,Z3920,Z578,Z578⟩,Z1360,Z2019,Z2656⟩,⟨⟨Z755,Z3997,Z755,Z755⟩,(R Z1502 u26 26),Z2200,(R Z2805 u114 114)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1035,(R Z4109 u100 100),Z1035,Z1035⟩,(R u65 Z1673 65),Z2368⟩,⟨⟨Z451,Z3501,Z451,Z451⟩,Z1204,Z1883,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z625,Z3941,Z625,Z625⟩,Z1393,Z2064,Z2700⟩,⟨⟨Z792,Z4018,Z792,Z792⟩,(R u90 Z1525 90),Z2259,Z2835⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3302,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1071 6),Z4129,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u50 Z1707 50),Z2393⟩,⟨⟨Z490,Z3665,Z490,Z490⟩,(R u121 Z1257 121),(R u6 Z1923 6),(R u50 Z2554 50)⟩,⟨⟨(R u70 Z667 70),Z3959,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1433,(R u121 Z2106 121),Z2739⟩,⟨⟨(R u65 Z837 65),(R Z4037 u84 84),(R u65 Z837 65),(R u65 Z837 65)⟩,(R u63 Z1553 63),(R (R Z2301 u61 61) u173 173),(R Z2882 u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2909,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z4075,Z939,Z939⟩,Z1614,Z2332⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3328,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1122 7),Z4162,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1769,Z2450⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z3906 u84 84),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1336,(R u71 Z1993 71),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z726 71),Z3985,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1477 u125 125),(R Z2166 u122 122),(R u50 Z2771 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z976 u148 148),Z4094,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1635,Z2354⟩,⟨⟨(R u65 Z408 65),Z3417,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1168,(R (R Z1824 u44 44) u164 164),Z2474⟩,⟨⟨Z590,Z3924,Z590,Z590⟩,(R Z1371 u123 123),Z2028,(R u50 Z2660 50)⟩,⟨⟨Z768,Z4003,Z768,Z768⟩,Z1510,Z2211,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1043,Z4114,Z1043,Z1043⟩,(R u65 Z1681 65),Z2374⟩,⟨⟨Z460,Z3522,Z460,Z460⟩,Z1216,Z1890,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z635 6),(R Z3945 u84 84),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u90 Z1404 90),(R u57 Z2074 57),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u1 Z806 1),Z4022,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1535,Z2268,Z2844⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3306,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1077 6),Z4135,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1742 u100 100) u114 114),(R u63 Z2399 63)⟩,⟨⟨Z504,Z3696,Z504,Z504⟩,(R u90 Z1296 90),(R u70 Z1938 70),(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨(R u70 Z674 70),Z3963,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1449 u157 157),Z2117,(R Z2750 u125 125)⟩,⟨⟨(R u50 Z849 50),(R Z4042 u84 84),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1565,Z2306,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z948 u84 84),Z4080,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1618,Z2336⟩,⟨⟨(R u1 Z373 1),Z3375,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1142 71),Z1789,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z556,Z3912,Z556,Z556⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2000 71),Z2647⟩,⟨⟨(R u71 Z732 71),Z3989,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2170,Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3098,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1011,Z4099,Z1011,Z1011⟩,Z1639,Z2359⟩,⟨⟨Z417,Z3441,Z417,Z417⟩,Z1176,Z1863,Z2482⟩,⟨⟨(R Z602 u5 5),Z3930,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,Z2039,Z2664⟩,⟨⟨Z775,Z4007,Z775,Z775⟩,(R u90 Z1514 90),(R Z2220 u123 123),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3204,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1053 u69 69),Z4119,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1687,Z2381⟩,⟨⟨Z474,Z3559,Z474,Z474⟩,(R u57 Z1234 57),(R Z1901 u69 69),(R u121 Z2525 121)⟩,⟨⟨(R u6 Z644 6),Z3951,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1411,(R u57 Z2081 57),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u65 Z821 65),Z4027,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1540,(R Z2275 u100 100),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3310,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1093 70),Z4141,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,Z2412⟩,⟨⟨Z512,Z3823,Z512,Z512⟩,(R u90 Z1301 90),(R u70 Z1946 70),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z682,Z3969,Z682,Z682⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u50 Z2754 50)⟩,⟨⟨(R (R Z894 u84 84) u114 114),(R Z4046 u84 84),(R (R Z894 u84 84) u114 114),(R (R Z894 u84 84) u114 114)⟩,(R Z1582 u127 127),Z2313,Z2891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2898,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z4067,Z905,Z905⟩,Z1587,(R Z2325 u125 125)⟩,⟨⟨Z315,Z3317,Z315,Z315⟩,⟨(R u70 Z1102 70),Z4153,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1752,(R Z2429 u127 127)⟩,⟨⟨Z522,Z3897,Z522,Z522⟩,(R u90 Z1312 90),Z1952,Z2624⟩,⟨⟨(R u7 Z701 7),Z3974,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,Z2150,(R u50 Z2760 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z2944 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z956,Z4086,Z956,Z956⟩,Z1625,Z2342⟩,⟨⟨(R u1 Z385 1),Z3384,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1152 71),Z1800,Z2467⟩,⟨⟨Z574,Z3917,Z574,Z574⟩,Z1354,Z2011,Z2652⟩,⟨⟨Z749,Z3994,Z749,Z749⟩,Z1491,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z2801 u114 114)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z3104 u122 122),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1027 u5 5),(R Z4105 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1656 1),Z2365⟩,⟨⟨(R Z446 u26 26),Z3472,(R Z446 u26 26),(R Z446 u26 26)⟩,Z1191,Z1879,Z2487⟩,⟨⟨Z618,Z3935,Z618,Z618⟩,Z1384,(R Z2060 u100 100),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨⟨Z787,Z4012,Z787,Z787⟩,(R u90 Z1520 90),Z2253,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3210 u122 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1065 6),Z4126,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u50 Z1701 50),Z2389⟩,⟨⟨Z484,Z3644,Z484,Z484⟩,(R u121 (R u90 Z1251 90) 121),(R u6 Z1918 6),(R Z2537 u114 114)⟩,⟨⟨(R u6 Z653 6),(R Z3956 u100 100),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1426 u84 84),(R u121 Z2100 121),Z2733⟩,⟨⟨(R u65 Z832 65),(R Z4034 u84 84),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u63 Z1547 63),(R (R Z2297 u61 61) u173 173),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2906,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z4072,Z924,Z924⟩,(R (R Z1611 u64 64) u160 160),Z2329⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3321,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),Z4158,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,(R Z2434 u127 127)⟩,⟨⟨Z527,Z3903,Z527,Z527⟩,(R (R u90 Z1320 90) u122 122),(R u7 Z1976 7),Z2632⟩,⟨⟨(R u71 Z720 71),Z3980,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,Z2158,Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z973 u148 148),Z4091,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1630,Z2348⟩,⟨⟨(R u65 Z402 65),Z3390,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1158,(R (R Z1820 u44 44) u164 164),Z2471⟩,⟨⟨Z579,Z3921,Z579,Z579⟩,Z1362,Z2022,Z2657⟩,⟨⟨Z758,Z3998,Z758,Z758⟩,(R Z1506 u26 26),Z2201,Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1037,(R Z4110 u100 100),Z1037,Z1037⟩,(R u65 Z1675 65),Z2369⟩,⟨⟨(R u90 Z453 90),Z3505,(R u90 Z453 90),(R u90 Z453 90)⟩,(R Z1210 u84 84),Z1884,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R Z627 u69 69),Z3942,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1394,(R u57 Z2067 57),Z2703⟩,⟨⟨(R u1 Z795 1),Z4019,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u90 Z1526 90),Z2261,Z2836⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3303,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1073 6),Z4130,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u50 Z1710 50),(R u63 Z2394 63)⟩,⟨⟨Z493,Z3670,Z493,Z493⟩,(R u121 Z1258 121),(R u6 Z1924 6),(R u50 Z2560 50)⟩,⟨⟨(R u70 Z668 70),Z3960,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1434,(R u121 Z2107 121),Z2745⟩,⟨⟨Z840,(R Z4038 u84 84),Z840,Z840⟩,Z1561,(R (R Z2302 u61 61) u173 173),(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2910,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z4077,Z942,Z942⟩,Z1615,Z2333⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3353,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1124 7),Z4163,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1783,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3909,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1994 71),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3986,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R Z2167 u122 122),Z2781⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3095,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z977 u148 148),Z4096,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1636,Z2356⟩,⟨⟨(R u65 Z409 65),Z3420,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1170,(R (R Z1825 u44 44) u164 164),Z2476⟩,⟨⟨Z596,Z3927,Z596,Z596⟩,(R Z1372 u123 123),Z2033,(R u50 Z2661 50)⟩,⟨⟨Z769,Z4004,Z769,Z769⟩,Z1511,Z2214,Z2812⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3198,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1045,Z4115,Z1045,Z1045⟩,(R u65 Z1682 65),Z2377⟩,⟨⟨(R u90 Z463 90),Z3524,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u57 Z1229 57),Z1892,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z638 6),(R Z3946 u84 84),(R u6 Z638 6),(R u6 Z638 6)⟩,(R u90 Z1405 90),(R u57 Z2076 57),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u1 Z809 1),Z4023,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1537,(R Z2271 u100 100),Z2845⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3307,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1086 70),Z4136,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1743 u100 100) u114 114),(R u63 Z2401 63)⟩,⟨⟨Z506,Z3746,Z506,Z506⟩,(R u90 Z1297 90),(R u70 Z1940 70),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨(R u70 Z676 70),Z3964,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1450 u61 61) u157 157),Z2126,(R Z2751 u125 125)⟩,⟨⟨(R u50 Z858 50),(R Z4043 u84 84),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1566,Z2307,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z949 u84 84),Z4081,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1619,Z2337⟩,⟨⟨(R u1 Z376 1),Z3376,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1144 71),(R Z1794 u100 100),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z557,Z3913,Z557,Z557⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z2002 71),(R u50 Z2648 50)⟩,⟨⟨Z735,Z3990,Z735,Z735⟩,Z1483,Z2185,Z2788⟩⟩,⟨⟨⟨Z141,(R (R Z3099 u122 122) u123 123),Z141,Z141⟩,⟨Z1013,Z4100,Z1013,Z1013⟩,Z1640,Z2360⟩,⟨⟨Z421,Z3443,Z421,Z421⟩,Z1178,Z1866,Z2483⟩,⟨⟨Z610,Z3931,Z610,Z610⟩,Z1380,Z2040,Z2665⟩,⟨⟨Z778,Z4008,Z778,Z778⟩,Z1516,(R Z2221 u123 123),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3205 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1054 u69 69),Z4120,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1693,Z2382⟩,⟨⟨Z477,Z3602,Z477,Z477⟩,(R u57 Z1235 57),(R Z1902 u69 69),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z647 6),Z3952,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1413 90),(R u57 Z2083 57),Z2727⟩,⟨⟨(R u65 Z824 65),Z4028,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1541 63),Z2276,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3311 u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1095 70),Z4142,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1747,Z2413⟩,⟨⟨Z513,Z3854,Z513,Z513⟩,(R u90 Z1303 90),(R u70 Z1947 70),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z686,Z3970,Z686,Z686⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2142 u58 58) u170 170),Z2755⟩,⟨⟨Z898,Z4063,Z898,Z898⟩,(R Z1583 u127 127),Z2315,Z2892⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473764 ok2473764)
